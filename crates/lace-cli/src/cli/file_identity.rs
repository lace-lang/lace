//! Filesystem identity for paths supplied to the compiler command.
//!
//! A path lookup follows symbolic links and obtains metadata for the target.
//! Comparing two observations requires a file ID with a known scope. Some
//! Windows providers report only partial evidence, so a comparison can be
//! inconclusive even when both lookups succeed.
//! On Windows, opening a named pipe even for metadata connects to its server.
//! We recognize pipe namespaces before opening the target and inspect the
//! share root when WSL and SMB can both resolve the same UNC spelling.

#[cfg(windows)]
#[path = "file_identity/windows.rs"]
mod windows;

use std::io;
use std::path::Path;

/// Identity evidence for the filesystem object reached by a path.
#[cfg_attr(not(windows), derive(Eq, PartialEq))]
pub(super) struct FileIdentity {
    #[cfg(unix)]
    filesystem: u64,
    #[cfg(unix)]
    inode: u64,
    #[cfg(windows)]
    windows: windows::WindowsFileIdentity,
}

impl FileIdentity {
    /// Determines whether the observations identify the same file.
    ///
    /// Returns a reason if the evidence establishes neither outcome.
    pub(super) fn is_same_file(&self, other: &Self) -> Result<bool, &'static str> {
        #[cfg(windows)]
        {
            self.windows.is_same_file(&other.windows)
        }
        #[cfg(not(windows))]
        {
            Ok(self == other)
        }
    }

    /// Reads the identity of a regular file reached through `path`.
    ///
    /// Returns `None` for a missing or non-regular target.
    #[cfg(unix)]
    pub(super) fn read(path: &Path) -> io::Result<Option<Self>> {
        use std::os::unix::fs::MetadataExt;

        // The guard protects regular source files from truncation. Metadata
        // follows descriptor paths, including those redirected to regular files.
        let target = existing_target(std::fs::metadata(path))?;
        Ok(target
            .filter(|metadata| metadata.is_file())
            .map(|metadata| Self {
                filesystem: metadata.dev(),
                inode: metadata.ino(),
            }))
    }

    /// Reads identity evidence for a disk file without opening it for data.
    ///
    /// Returns `None` for an absent target, a character device, or a pipe.
    #[cfg(windows)]
    pub(super) fn read(path: &Path) -> io::Result<Option<Self>> {
        use std::os::windows::io::AsRawHandle;
        use windows_sys::Win32::Storage::FileSystem::{
            GetFileType, FILE_TYPE_CHAR, FILE_TYPE_PIPE,
        };

        if is_named_pipe_path(path, share_root_is_pipe_namespace)? {
            return Ok(None);
        }

        let Some(file) = existing_target(open_windows_metadata(path))? else {
            return Ok(None);
        };
        let handle = file.as_raw_handle();

        // Devices such as NUL and pipes can be destinations but have no disk
        // file ID. SAFETY: `file` holds the handle open for the query.
        let file_type = unsafe { GetFileType(handle) };
        if matches!(file_type, FILE_TYPE_CHAR | FILE_TYPE_PIPE) {
            return Ok(None);
        }

        Ok(Some(Self {
            windows: windows::WindowsFileIdentity::read(&file)?,
        }))
    }

    /// Reports that identity is unsupported when the target exists.
    #[cfg(not(any(unix, windows)))]
    pub(super) fn read(path: &Path) -> io::Result<Option<Self>> {
        if existing_target(std::fs::metadata(path))?.is_none() {
            return Ok(None);
        }
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "file identity is unavailable on this host",
        ))
    }
}

/// Opens a file or directory for metadata queries without requesting data access.
#[cfg(windows)]
fn open_windows_metadata(path: &Path) -> io::Result<std::fs::File> {
    use std::fs::OpenOptions;
    use std::os::windows::fs::OpenOptionsExt;
    use windows_sys::Win32::Storage::FileSystem::FILE_FLAG_BACKUP_SEMANTICS;

    OpenOptions::new()
        .access_mode(0)
        .custom_flags(FILE_FLAG_BACKUP_SEMANTICS)
        .open(path)
}

/// Distinguishes an absent target from a failed lookup by path.
///
/// Run this only on the initial lookup. A later query on an open handle can
/// report a missing volume name even though the destination exists.
fn existing_target<T>(lookup: io::Result<T>) -> io::Result<Option<T>> {
    match lookup {
        Ok(target) => Ok(Some(target)),
        Err(error)
            if matches!(
                error.kind(),
                io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
            ) =>
        {
            Ok(None)
        }
        Err(error) => Err(error),
    }
}

/// What a Windows path establishes about its target before it is opened.
#[cfg(windows)]
enum PipePath {
    FileLookup,
    Pipe,
    ProbeShare(std::path::PathBuf),
}

/// Identifies pipe destinations before opening their endpoint. The share
/// lookup receives only the root, which cannot name a pipe instance.
#[cfg(windows)]
fn is_named_pipe_path(
    path: &Path,
    share_is_pipe: impl FnOnce(&Path) -> io::Result<bool>,
) -> io::Result<bool> {
    match classify_pipe_path(path)? {
        PipePath::FileLookup => Ok(false),
        PipePath::Pipe => Ok(true),
        PipePath::ProbeShare(root) => share_is_pipe(&root),
    }
}

/// Determines whether the spelling alone establishes the namespace.
#[cfg(windows)]
fn classify_pipe_path(path: &Path) -> io::Result<PipePath> {
    // The native NT prefix is passed directly to the OS by OpenOptions.
    // Other spellings use Win32 path normalization before namespace matching.
    // Namespace names and separators are ASCII, so the rest of the path can
    // stay in the operating system's encoding.
    let original = path.as_os_str().as_encoded_bytes();
    if let Some(device_path) = original.strip_prefix(br"\??\") {
        return Ok(classify_pipe_device_path(device_path));
    }

    let absolute = std::path::absolute(path)?;
    let path = absolute.as_os_str().as_encoded_bytes();
    if let Some(device_path) = path
        .strip_prefix(br"\\?\")
        .or_else(|| path.strip_prefix(br"\\.\"))
    {
        return Ok(classify_pipe_device_path(device_path));
    }

    Ok(path
        .strip_prefix(br"\\")
        .map_or(PipePath::FileLookup, |unc| {
            classify_pipe_share(unc.split(|&byte| byte == b'\\'))
        }))
}

/// Checks the components after a Win32 or NT device prefix.
#[cfg(windows)]
fn classify_pipe_device_path(path: &[u8]) -> PipePath {
    // Global selects the system-wide DOS-device directory. It can appear
    // more than once before the device or UNC name.
    let mut names = path
        .split(|&byte| byte == b'\\')
        .skip_while(|name| name.eq_ignore_ascii_case(b"Global"));
    let first_name = names.next().unwrap_or_default();

    // GLOBALROOT exposes the NT object namespace. NamedPipe can be reached
    // through the Device directory or through a DOS device namespace.
    let device = if first_name.eq_ignore_ascii_case(b"GLOBALROOT") {
        let directory = names.next().unwrap_or_default();
        if directory.eq_ignore_ascii_case(b"Device") {
            let device = names.next().unwrap_or_default();
            if device.eq_ignore_ascii_case(b"NamedPipe") {
                return PipePath::Pipe;
            }
            // Mup selects a UNC provider. The explicit SMB redirector does
            // not make that selection, so its pipe shares are unambiguous.
            if device.eq_ignore_ascii_case(b"Mup") {
                return classify_pipe_share(names);
            }
            if device.eq_ignore_ascii_case(b"LanmanRedirector")
                && names.nth(1).and_then(pipe_share_name).is_some()
            {
                return PipePath::Pipe;
            }
            return PipePath::FileLookup;
        }
        let dos_device_directories: [&[u8]; 3] = [b"??", b"DosDevices", b"GLOBAL??"];
        if !dos_device_directories
            .iter()
            .any(|name| name.eq_ignore_ascii_case(directory))
        {
            return PipePath::FileLookup;
        }
        names
            .find(|name| !name.eq_ignore_ascii_case(b"Global"))
            .unwrap_or_default()
    } else {
        first_name
    };

    if device.eq_ignore_ascii_case(b"pipe") {
        PipePath::Pipe
    } else if device.eq_ignore_ascii_case(b"UNC") {
        classify_pipe_share(names)
    } else {
        PipePath::FileLookup
    }
}

/// Resolves the lexical part of UNC pipe classification. On a WSL server
/// spelling the share names a distribution if WSL claims the root, and SMB
/// can serve a genuine pipe if WSL does not claim it.
#[cfg(windows)]
fn classify_pipe_share<'a>(mut names: impl Iterator<Item = &'a [u8]>) -> PipePath {
    let Some(server) = names.next() else {
        return PipePath::FileLookup;
    };
    let Some(share) = names.next().and_then(pipe_share_name) else {
        return PipePath::FileLookup;
    };
    match wsl_server_name(server) {
        Some(server) => PipePath::ProbeShare(format!(r"\\{server}\{share}\").into()),
        None => PipePath::Pipe,
    }
}

#[cfg(windows)]
fn pipe_share_name(share: &[u8]) -> Option<&'static str> {
    ["pipe", "IPC$"]
        .into_iter()
        .find(|name| share.eq_ignore_ascii_case(name.as_bytes()))
}

/// The server names registered by the WSL Plan 9 redirector, in canonical case.
#[cfg(windows)]
fn wsl_server_name(server: &[u8]) -> Option<&'static str> {
    ["wsl.localhost", "wsl$"]
        .into_iter()
        .find(|name| server.eq_ignore_ascii_case(name.as_bytes()))
}

/// Classifies the UNC share root selected by pipe path routing.
///
/// A disk file type identifies a disk share. Some SMB IPC roots expose a
/// protocol but no file type, so we use the protocol to resolve those
/// reserved share names. Unresolved roots yield a lookup error.
#[cfg(windows)]
pub(super) fn share_root_is_pipe_namespace(root: &Path) -> io::Result<bool> {
    use std::mem::size_of;
    use std::os::windows::io::AsRawHandle;
    use std::ptr;
    use windows_sys::Win32::Foundation::{
        GetLastError, SetLastError, ERROR_INVALID_PARAMETER, ERROR_SUCCESS,
    };
    use windows_sys::Win32::Storage::FileSystem::{
        FileRemoteProtocolInfo, GetFileInformationByHandleEx, GetFileType,
        FILE_REMOTE_PROTOCOL_INFO, FILE_TYPE_DISK, FILE_TYPE_PIPE, FILE_TYPE_UNKNOWN,
    };

    let share = open_windows_metadata(root)?;
    let handle = share.as_raw_handle();
    // SAFETY: share owns the handle. Clearing the thread's error lets us
    // distinguish an unknown type from a failed type query.
    let file_type = unsafe {
        SetLastError(ERROR_SUCCESS);
        GetFileType(handle)
    };
    match file_type {
        FILE_TYPE_DISK => return Ok(false),
        FILE_TYPE_PIPE => return Ok(true),
        FILE_TYPE_UNKNOWN => {
            // SMB IPC roots can reject the file-type query with error 87.
            // The protocol must still confirm SMB before we skip the target.
            let error = unsafe { GetLastError() };
            if !matches!(error, ERROR_SUCCESS | ERROR_INVALID_PARAMETER) {
                return Err(io::Error::from_raw_os_error(error as i32));
            }
        }
        _ => {
            return Err(io::Error::other(
                "the UNC share root has an unexpected file type",
            ))
        }
    }

    // The kernel requires eight-byte alignment for FileRemoteProtocolInfo,
    // even though the Win32 structure's fields need only four.
    #[repr(C, align(8))]
    struct AlignedProtocolInfo(FILE_REMOTE_PROTOCOL_INFO);
    let mut protocol = AlignedProtocolInfo(FILE_REMOTE_PROTOCOL_INFO::default());
    // SAFETY: the handle remains open and the inner structure has the layout,
    // alignment, and size required by FileRemoteProtocolInfo.
    let success = unsafe {
        GetFileInformationByHandleEx(
            handle,
            FileRemoteProtocolInfo,
            ptr::from_mut(&mut protocol.0).cast(),
            size_of::<FILE_REMOTE_PROTOCOL_INFO>() as u32,
        )
    };
    if success == 0 {
        return Err(io::Error::last_os_error());
    }
    // WNNC_NET_SMB in the Win32 FILE_REMOTE_PROTOCOL_INFO contract.
    const SMB: u32 = 0x0002_0000;
    if protocol.0.Protocol == SMB {
        Ok(true)
    } else {
        Err(io::Error::other(
            "the UNC share root could not be verified as a disk or pipe namespace",
        ))
    }
}

#[cfg(all(test, windows))]
mod tests {
    use super::*;

    #[test]
    fn distinguishes_named_pipe_paths_from_disk_paths() {
        let pipe_paths = [
            r"\\.\pipe\artifact",
            r"//./PIPE/artifact",
            r"\\.\ignored\..\Pipe.\artifact",
            r"\\?\pipe\artifact",
            r"\\.\Global\pipe\artifact",
            r"\\?\Global\pipe\artifact",
            r"\??\Global\pipe\artifact",
            r"\\?\Global\gLoBaL\pipe\artifact",
            r"\\server\pipe\artifact",
            r"\\server\IPC$\artifact",
            r"\\.\Global\UNC\server\IPC$\artifact",
            r"\\?\unc\server\pipe\artifact",
            r"\\.\UNC\server\pipe\artifact",
            r"\??\pipe\artifact",
            r"\??\UNC\server\pipe\artifact",
            r"\\?\GLOBALROOT\Device\NamedPipe\artifact",
            r"\\.\GLOBALROOT\Device\NamedPipe\artifact",
            r"\??\GLOBALROOT\Device\NamedPipe\artifact",
            r"\\?\GLOBALROOT\??\pipe\artifact",
            r"\\?\GLOBALROOT\??\Global\pipe\artifact",
            r"\\?\GLOBALROOT\DosDevices\pipe\artifact",
            r"\\?\GLOBALROOT\DosDevices\Global\pipe\artifact",
            r"\\?\GLOBALROOT\GLOBAL??\pipe\artifact",
            r"\\?\GLOBALROOT\GLOBAL??\Global\pipe\artifact",
            r"\\?\GLOBALROOT\Device\Mup\server\pipe\artifact",
            r"\\?\GLOBALROOT\Device\LanmanRedirector\wsl.localhost\pipe\artifact",
        ];
        for path in pipe_paths {
            assert!(
                is_named_pipe_path(Path::new(path), |_| panic!("unexpected share lookup")).unwrap(),
                "{path}"
            );
        }

        let disk_paths = [
            r"pipe\artifact",
            r"Global\pipe\artifact",
            r"\\?\C:\pipe\artifact",
            r"\\?\Global\C:\pipe\artifact",
            r"\\server\share\pipe\artifact",
            r"\\?\Global\UNC\server\share\pipe\artifact",
            r"\\?\GLOBALROOT\Device\HarddiskVolume1\pipe\artifact",
            r"\\?\GLOBALROOT\Device\P9Rdr\wsl.localhost\pipe\artifact",
        ];
        for path in disk_paths {
            assert!(
                !is_named_pipe_path(Path::new(path), |_| panic!("unexpected share lookup"))
                    .unwrap(),
                "{path}"
            );
        }
    }

    #[test]
    fn pipe_named_wsl_shares_are_resolved_before_opening_the_target() {
        let paths = [
            (r"\\wsl.localhost\pipe\artifact", r"\\wsl.localhost\pipe\"),
            (r"//WSL.LOCALHOST/PIPE/artifact", r"\\wsl.localhost\pipe\"),
            (r"\\?\UNC\wsl$\PiPe\artifact", r"\\wsl$\pipe\"),
            (
                r"\\.\UNC\wsl.localhost\pipe\artifact",
                r"\\wsl.localhost\pipe\",
            ),
            (r"\??\UNC\wsl$\pipe\artifact", r"\\wsl$\pipe\"),
            (r"\??\Global\UNC\wsl$\pipe\artifact", r"\\wsl$\pipe\"),
            (
                r"\\?\GLOBALROOT\GLOBAL??\UNC\wsl$\pipe\artifact",
                r"\\wsl$\pipe\",
            ),
            (
                r"\\?\GLOBALROOT\Device\Mup\wsl.localhost\pipe\artifact",
                r"\\wsl.localhost\pipe\",
            ),
            (r"\\wsl.localhost\IPC$\artifact", r"\\wsl.localhost\IPC$\"),
            (r"\\?\unc\WSL$\ipc$\artifact", r"\\wsl$\IPC$\"),
        ];
        for (path, expected_root) in paths {
            // The same spelling can reach a disk or a genuine pipe. Neither
            // outcome permits the lookup to connect to a named endpoint.
            for is_pipe in [false, true] {
                let mut inspected_root = false;
                let actual = is_named_pipe_path(Path::new(path), |root| {
                    assert_eq!(root.as_os_str(), expected_root, "{path}");
                    inspected_root = true;
                    Ok(is_pipe)
                });
                assert!(inspected_root, "{path}");
                assert_eq!(actual.unwrap(), is_pipe, "{path}");
            }
        }
    }

    #[test]
    fn a_failed_wsl_share_lookup_keeps_pipe_classification_inconclusive() {
        let path = Path::new(r"\\wsl.localhost\pipe\artifact");
        let error = is_named_pipe_path(path, |_| Err(io::ErrorKind::NotFound.into())).unwrap_err();
        assert_eq!(error.kind(), io::ErrorKind::NotFound);
    }
}
