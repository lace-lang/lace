//! Filesystem identity for paths supplied to the compiler command.
//!
//! A path lookup follows symbolic links so every spelling that reaches the
//! same file yields the same identity. Each identity pairs a filesystem ID
//! with a file ID within that filesystem. Obtaining those IDs requires only
//! metadata access, so a destination need not permit reading its contents.
//! On Windows, named pipes are identified from their namespace because
//! opening a pipe, even for metadata, connects to its server.

use std::io;
use std::path::Path;

/// The identity of the filesystem object reached by a path.
#[derive(Eq, PartialEq)]
pub(super) struct FileIdentity {
    #[cfg(any(unix, windows))]
    filesystem: u64,
    #[cfg(unix)]
    inode: u64,
    #[cfg(windows)]
    file_id: [u8; 16],
}

impl FileIdentity {
    /// Reads the identity of the filesystem object reached through `path`.
    ///
    /// Returns `None` for an absent target or a Windows character device or pipe.
    /// Returns an error if the lookup cannot determine the identity.
    pub(super) fn read(path: &Path) -> io::Result<Option<Self>> {
        match Self::read_existing(path) {
            Err(error)
                if matches!(
                    error.kind(),
                    io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
                ) =>
            {
                Ok(None)
            }
            result => result,
        }
    }

    #[cfg(unix)]
    fn read_existing(path: &Path) -> io::Result<Option<Self>> {
        use std::os::unix::fs::MetadataExt;

        let metadata = std::fs::metadata(path)?;
        Ok(Some(Self {
            filesystem: metadata.dev(),
            inode: metadata.ino(),
        }))
    }

    #[cfg(windows)]
    fn read_existing(path: &Path) -> io::Result<Option<Self>> {
        use std::fs::OpenOptions;
        use std::mem::size_of;
        use std::os::windows::fs::OpenOptionsExt;
        use std::os::windows::io::AsRawHandle;
        use std::ptr;
        use windows_sys::Win32::Storage::FileSystem::{
            FileIdInfo, GetFileInformationByHandleEx, GetFileType, FILE_FLAG_BACKUP_SEMANTICS,
            FILE_ID_INFO, FILE_TYPE_CHAR, FILE_TYPE_PIPE,
        };

        if is_named_pipe_path(path)? {
            return Ok(None);
        }

        // Zero desired access allows metadata queries without requesting data
        // access. Backup semantics also allows opening directories for queries.
        let file = OpenOptions::new()
            .access_mode(0)
            .custom_flags(FILE_FLAG_BACKUP_SEMANTICS)
            .open(path)?;
        let handle = file.as_raw_handle();

        // Devices such as NUL and pipes can be destinations but have no disk
        // file ID. SAFETY: `file` holds the handle open for the query.
        let file_type = unsafe { GetFileType(handle) };
        if matches!(file_type, FILE_TYPE_CHAR | FILE_TYPE_PIPE) {
            return Ok(None);
        }

        // The full ID is needed on filesystems such as ReFS with 128-bit IDs.
        let mut information = FILE_ID_INFO::default();
        // SAFETY: `file` holds the handle open. The writable buffer has the
        // layout and byte length required by the FileIdInfo request.
        let success = unsafe {
            GetFileInformationByHandleEx(
                handle,
                FileIdInfo,
                ptr::from_mut(&mut information).cast(),
                size_of::<FILE_ID_INFO>() as u32,
            )
        };
        if success == 0 {
            return Err(io::Error::last_os_error());
        }

        Ok(Some(Self {
            filesystem: information.VolumeSerialNumber,
            file_id: information.FileId.Identifier,
        }))
    }

    #[cfg(not(any(unix, windows)))]
    fn read_existing(path: &Path) -> io::Result<Option<Self>> {
        std::fs::metadata(path)?;
        Err(io::Error::new(
            io::ErrorKind::Unsupported,
            "file identity is unavailable on this host",
        ))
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
