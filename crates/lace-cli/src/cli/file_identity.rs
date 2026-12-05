//! Filesystem identity for paths supplied to the compiler command.
//!
//! A path lookup follows symbolic links and obtains metadata for the target.
//! Comparing two observations requires a file ID with a known scope. Some
//! Windows providers report only partial evidence, so a comparison can be
//! inconclusive even when both lookups succeed.
//! On Windows, named pipes are identified from their namespace because
//! opening a pipe, even for metadata, connects to its server.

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

    /// Reads the target's identity, or returns `None` for a missing target.
    #[cfg(unix)]
    pub(super) fn read(path: &Path) -> io::Result<Option<Self>> {
        use std::os::unix::fs::MetadataExt;

        let target = existing_target(std::fs::metadata(path))?;
        Ok(target.map(|metadata| Self {
            filesystem: metadata.dev(),
            inode: metadata.ino(),
        }))
    }

    /// Reads identity evidence for a disk file without opening it for data.
    ///
    /// Returns `None` for an absent target, a character device, or a pipe.
    #[cfg(windows)]
    pub(super) fn read(path: &Path) -> io::Result<Option<Self>> {
        use std::fs::OpenOptions;
        use std::os::windows::fs::OpenOptionsExt;
        use std::os::windows::io::AsRawHandle;
        use windows_sys::Win32::Storage::FileSystem::{
            GetFileType, FILE_FLAG_BACKUP_SEMANTICS, FILE_TYPE_CHAR, FILE_TYPE_PIPE,
        };

        if is_named_pipe_path(path)? {
            return Ok(None);
        }

        // Zero desired access allows metadata queries without requesting data
        // access. Backup semantics also allows opening directories for queries.
        let open = OpenOptions::new()
            .access_mode(0)
            .custom_flags(FILE_FLAG_BACKUP_SEMANTICS)
            .open(path);
        let Some(file) = existing_target(open)? else {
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

/// Identifies Windows named-pipe namespaces without connecting to a pipe.
#[cfg(windows)]
fn is_named_pipe_path(path: &Path) -> io::Result<bool> {
    // The native NT prefix is passed directly to the OS by OpenOptions.
    // Other spellings use Win32 path normalization before namespace matching.
    // Namespace names and separators are ASCII, so the rest of the path can
    // stay in the operating system's encoding.
    let original = path.as_os_str().as_encoded_bytes();
    if let Some(device_path) = original.strip_prefix(br"\??\") {
        return Ok(is_named_pipe_device_path(device_path));
    }

    let absolute = std::path::absolute(path)?;
    let path = absolute.as_os_str().as_encoded_bytes();
    if let Some(device_path) = path
        .strip_prefix(br"\\?\")
        .or_else(|| path.strip_prefix(br"\\.\"))
    {
        return Ok(is_named_pipe_device_path(device_path));
    }

    // A plain UNC path consists of a server name followed by a share name.
    let share = path
        .strip_prefix(br"\\")
        .and_then(|unc| unc.split(|&byte| byte == b'\\').nth(1));
    Ok(share.is_some_and(is_named_pipe_share))
}

/// Checks the components after a Win32 or NT device prefix.
#[cfg(windows)]
fn is_named_pipe_device_path(path: &[u8]) -> bool {
    let mut names = path.split(|&byte| byte == b'\\');
    let first_name = names.next().unwrap_or_default();

    // GLOBALROOT exposes the NT object namespace. NamedPipe can be reached
    // through the Device directory or through a DOS device namespace.
    let device = if first_name.eq_ignore_ascii_case(b"GLOBALROOT") {
        let directory = names.next().unwrap_or_default();
        if directory.eq_ignore_ascii_case(b"Device") {
            return names
                .next()
                .is_some_and(|name| name.eq_ignore_ascii_case(b"NamedPipe"));
        }
        let dos_device_directories: [&[u8]; 3] = [b"??", b"DosDevices", b"GLOBAL??"];
        if !dos_device_directories
            .iter()
            .any(|name| name.eq_ignore_ascii_case(directory))
        {
            return false;
        }
        names.next().unwrap_or_default()
    } else {
        first_name
    };

    device.eq_ignore_ascii_case(b"pipe")
        || (device.eq_ignore_ascii_case(b"UNC") && names.nth(1).is_some_and(is_named_pipe_share))
}

#[cfg(windows)]
fn is_named_pipe_share(share: &[u8]) -> bool {
    share.eq_ignore_ascii_case(b"pipe") || share.eq_ignore_ascii_case(b"IPC$")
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
            r"\\server\pipe\artifact",
            r"\\server\IPC$\artifact",
            r"\\?\unc\server\pipe\artifact",
            r"\\.\UNC\server\pipe\artifact",
            r"\??\pipe\artifact",
            r"\??\UNC\server\pipe\artifact",
            r"\\?\GLOBALROOT\Device\NamedPipe\artifact",
            r"\\.\GLOBALROOT\Device\NamedPipe\artifact",
            r"\??\GLOBALROOT\Device\NamedPipe\artifact",
            r"\\?\GLOBALROOT\??\pipe\artifact",
            r"\\?\GLOBALROOT\DosDevices\pipe\artifact",
            r"\\?\GLOBALROOT\GLOBAL??\pipe\artifact",
        ];
        for path in pipe_paths {
            assert!(is_named_pipe_path(Path::new(path)).unwrap(), "{path}");
        }

        let disk_paths = [
            r"pipe\artifact",
            r"\\?\C:\pipe\artifact",
            r"\\server\share\pipe\artifact",
            r"\\?\GLOBALROOT\Device\HarddiskVolume1\pipe\artifact",
        ];
        for path in disk_paths {
            assert!(!is_named_pipe_path(Path::new(path)).unwrap(), "{path}");
        }
    }
}
