//! File identity evidence from a Windows metadata handle.
//!
//! A full file identity pairs a volume serial with a 128-bit file ID. If the
//! provider only exposes a legacy file index, the comparison needs separate
//! evidence of its scope.
//! Local NTFS and UDF offer unique indexes within a volume. WSL exports
//! inodes across multiple mounted filesystems, so matching indexes only
//! establish an alias when both handles also resolve to the same path.
//! A WSL export can expose Windows-backed files. A full Windows ID and a
//! legacy WSL index therefore cannot establish distinctness by themselves.

use std::ffi::{OsStr, OsString};
use std::fs::File;
use std::io;
use std::mem::size_of;
use std::os::windows::{ffi::OsStringExt, io::AsRawHandle};
use std::path::{Component, PathBuf, Prefix};
use std::ptr;

use super::wsl_server_name;
use windows_sys::Win32::Foundation::{ERROR_INVALID_FUNCTION, ERROR_NOT_SUPPORTED};
use windows_sys::Win32::Storage::FileSystem::{
    FileIdInfo, GetFileInformationByHandle, GetFileInformationByHandleEx,
    GetFinalPathNameByHandleW, GetVolumeInformationByHandleW, BY_HANDLE_FILE_INFORMATION,
    FILE_ID_INFO, FILE_NAME_NORMALIZED, FILE_NAME_OPENED, VOLUME_NAME_DOS, VOLUME_NAME_GUID,
};

/// An observation and the scope in which it can be compared.
pub(super) enum WindowsFileIdentity {
    Full {
        volume_serial: u64,
        file_id: [u8; 16],
    },
    LocalLegacy {
        volume_guid: OsString,
        index: u64,
    },
    Wsl {
        distribution: OsString,
        resolved_path: PathBuf,
        index: u64,
    },
}

impl WindowsFileIdentity {
    /// Obtains the strongest identity evidence available from an open file.
    pub(super) fn read(file: &File) -> io::Result<Self> {
        let mut information = FILE_ID_INFO::default();
        // SAFETY: file owns a live handle. The buffer has the layout and size
        // required for FileIdInfo.
        let success = unsafe {
            GetFileInformationByHandleEx(
                file.as_raw_handle(),
                FileIdInfo,
                ptr::from_mut(&mut information).cast(),
                size_of::<FILE_ID_INFO>() as u32,
            )
        };
        if success != 0 {
            // MS-FSCC FileIdInformation defines a zero ID for providers that
            // return the record without a 128-bit file ID.
            if information.FileId.Identifier == [0; 16] {
                return Self::read_legacy(file);
            }
            return Ok(Self::Full {
                volume_serial: information.VolumeSerialNumber,
                file_id: information.FileId.Identifier,
            });
        }
        let error = io::Error::last_os_error();
        if matches!(
            error.raw_os_error().map(|code| code as u32),
            Some(ERROR_NOT_SUPPORTED | ERROR_INVALID_FUNCTION)
        ) {
            Self::read_legacy(file)
        } else {
            Err(error)
        }
    }

    /// Determines whether two observations identify the same file.
    ///
    /// Returns a reason when the evidence does not establish either outcome.
    pub(super) fn is_same_file(&self, other: &Self) -> Result<bool, &'static str> {
        match (self, other) {
            (
                Self::Full {
                    volume_serial,
                    file_id,
                },
                Self::Full {
                    volume_serial: other_volume,
                    file_id: other_id,
                },
            ) => Ok(volume_serial == other_volume && file_id == other_id),
            (
                Self::LocalLegacy { volume_guid, index },
                Self::LocalLegacy {
                    volume_guid: other_volume,
                    index: other_index,
                },
            ) if volume_guid.eq_ignore_ascii_case(other_volume) => Ok(index == other_index),
            (
                Self::Wsl {
                    distribution,
                    resolved_path,
                    index,
                },
                Self::Wsl {
                    distribution: other_distribution,
                    resolved_path: other_path,
                    index: other_index,
                },
            ) if distribution.eq_ignore_ascii_case(other_distribution) => {
                // The two documented UNC server names reach the same distro.
                // Its Linux path remains case-sensitive. A matching inode
                // alone is inconclusive because the distro can export mounts.
                if index != other_index {
                    Ok(false)
                } else if resolved_path.as_os_str() == other_path.as_os_str() {
                    Ok(true)
                } else {
                    Err("matching WSL file indexes are ambiguous across mounted filesystems")
                }
            }
            (Self::Full { .. }, Self::Wsl { .. }) | (Self::Wsl { .. }, Self::Full { .. }) => Err(
                "a Windows file ID and a WSL file index cannot establish distinctness because a WSL export can expose Windows-backed files",
            ),
            // One volume can have multiple GUID paths. A different GUID or
            // identity representation alone cannot rule out an alias.
            _ => Err("the paths have no verified common file identity domain"),
        }
    }

    /// Reads the legacy index and establishes the scope of that observation.
    fn read_legacy(file: &File) -> io::Result<Self> {
        let mut information = BY_HANDLE_FILE_INFORMATION::default();
        // SAFETY: file owns the handle, and information is writable storage for
        // exactly the structure expected by GetFileInformationByHandle.
        let success = unsafe { GetFileInformationByHandle(file.as_raw_handle(), &mut information) };
        if success == 0 {
            return Err(io::Error::last_os_error());
        }
        let index =
            (u64::from(information.nFileIndexHigh) << 32) | u64::from(information.nFileIndexLow);
        if matches!(index, 0 | u64::MAX) {
            return Err(unsupported_identity(
                "the filesystem did not supply a legacy file index",
            ));
        }

        let filesystem = filesystem_name(file)?;
        if filesystem.eq_ignore_ascii_case(OsStr::new("9P")) {
            return Self::read_wsl_scope(file, index);
        }
        // MS-FSCC section 2.1.9 documents stable, unique 64-bit IDs on NTFS and
        // UDF. A local volume GUID establishes their scope without relying on
        // the legacy volume serial or any volume name supplied by the caller.
        if ["NTFS", "UDF", "UDFS"]
            .into_iter()
            .any(|name| filesystem.eq_ignore_ascii_case(OsStr::new(name)))
        {
            let final_path = final_path(file, VOLUME_NAME_GUID | FILE_NAME_OPENED)?;
            if let Some(Component::Prefix(prefix)) = final_path.components().next() {
                if let Prefix::Verbatim(volume) = prefix.kind() {
                    return Ok(Self::LocalLegacy {
                        volume_guid: volume.to_owned(),
                        index,
                    });
                }
            }
            return Err(unsupported_identity(
                "the open file did not identify a local volume GUID",
            ));
        }
        Err(unsupported_identity(
            "the filesystem has no verified legacy file identity",
        ))
    }

    /// Identifies a WSL distribution and the resolved path inside its export.
    fn read_wsl_scope(file: &File, index: u64) -> io::Result<Self> {
        let final_path = final_path(file, VOLUME_NAME_DOS | FILE_NAME_NORMALIZED)?;
        let mut components = final_path.components();
        if let Some(Component::Prefix(prefix)) = components.next() {
            if let Prefix::VerbatimUNC(server, distribution) = prefix.kind() {
                if wsl_server_name(server.as_encoded_bytes()).is_some() {
                    return Ok(Self::Wsl {
                        distribution: distribution.to_owned(),
                        resolved_path: components.as_path().to_owned(),
                        index,
                    });
                }
            }
        }
        Err(unsupported_identity(
            "the open 9P file is outside a recognized WSL share",
        ))
    }
}

fn unsupported_identity(message: &'static str) -> io::Error {
    io::Error::new(io::ErrorKind::Unsupported, message)
}

/// Reads the filesystem name from the provider that owns the open handle.
fn filesystem_name(file: &File) -> io::Result<OsString> {
    let mut name = [0; 261];
    // SAFETY: file owns the handle and name is writable for the specified
    // number of UTF-16 code units. The other outputs are optional.
    let success = unsafe {
        GetVolumeInformationByHandleW(
            file.as_raw_handle(),
            ptr::null_mut(),
            0,
            ptr::null_mut(),
            ptr::null_mut(),
            ptr::null_mut(),
            name.as_mut_ptr(),
            name.len() as u32,
        )
    };
    if success == 0 {
        return Err(io::Error::last_os_error());
    }
    let length = name
        .iter()
        .position(|&unit| unit == 0)
        .unwrap_or(name.len());
    Ok(OsString::from_wide(&name[..length]))
}

/// Reads a final handle path in the requested Win32 volume and name format.
fn final_path(file: &File, flags: u32) -> io::Result<PathBuf> {
    let mut path = vec![0; 260];
    loop {
        // SAFETY: file owns the handle and path is writable for the specified
        // number of UTF-16 code units.
        let length = unsafe {
            GetFinalPathNameByHandleW(
                file.as_raw_handle(),
                path.as_mut_ptr(),
                path.len() as u32,
                flags,
            )
        } as usize;
        if length == 0 {
            return Err(io::Error::last_os_error());
        }
        if length < path.len() {
            return Ok(OsString::from_wide(&path[..length]).into());
        }
        // With insufficient space, the reported size includes the terminator.
        path.resize(length, 0);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compares_legacy_indexes_in_the_same_local_volume() {
        let local = |volume: &str, index| WindowsFileIdentity::LocalLegacy {
            volume_guid: volume.into(),
            index,
        };
        let source = local("Volume{a}", 700);
        assert_eq!(source.is_same_file(&local("Volume{A}", 700)), Ok(true));
        assert_eq!(source.is_same_file(&local("Volume{a}", 701)), Ok(false));
        assert!(source.is_same_file(&local("Volume{b}", 700)).is_err());
    }

    #[test]
    fn compares_wsl_observations_within_their_distribution() {
        let wsl = |distribution: &str, path: &str, index| WindowsFileIdentity::Wsl {
            distribution: distribution.into(),
            resolved_path: path.into(),
            index,
        };
        let source = wsl("Ubuntu", r"\home\source.lace", 700);
        assert_eq!(
            source.is_same_file(&wsl("ubuntu", r"\home\source.lace", 700)),
            Ok(true)
        );
        assert_eq!(
            source.is_same_file(&wsl("Ubuntu", r"\home\artifact.hir", 701)),
            Ok(false)
        );
        assert!(source
            .is_same_file(&wsl("Ubuntu", r"\run\artifact.hir", 700))
            .is_err());
        assert!(source
            .is_same_file(&wsl("Ubuntu", r"\home\Source.lace", 700))
            .is_err());
        assert!(source
            .is_same_file(&wsl("Other", r"\home\artifact.hir", 701))
            .is_err());
    }

    #[test]
    fn full_and_legacy_ids_have_no_common_comparison_domain() {
        let full = WindowsFileIdentity::Full {
            volume_serial: 0,
            file_id: [1; 16],
        };
        let legacy = WindowsFileIdentity::LocalLegacy {
            volume_guid: "Volume{a}".into(),
            index: 42,
        };

        assert!(full.is_same_file(&legacy).is_err());
        assert!(legacy.is_same_file(&full).is_err());
    }

    #[test]
    fn mixed_windows_and_wsl_ids_remain_inconclusive() {
        let full = WindowsFileIdentity::Full {
            volume_serial: 17,
            file_id: [42; 16],
        };
        let wsl = WindowsFileIdentity::Wsl {
            distribution: "Ubuntu".into(),
            resolved_path: "source.lace".into(),
            index: 9,
        };

        for comparison in [full.is_same_file(&wsl), wsl.is_same_file(&full)] {
            let reason = comparison.expect_err("the two providers can expose the same file");
            assert!(reason.contains("Windows-backed files"));
        }
    }
}
