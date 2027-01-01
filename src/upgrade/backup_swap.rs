//! The swap a platform needs when it can rename a running executable but not rename over it

use super::replace::{SwapError, dest_exists};
use std::{
    io,
    path::{Path, PathBuf},
};

/// Moves `dest` to `backup_path` before renaming `staged` into `dest`, as Windows requires for
/// a running executable. If the second rename fails, tries to move the backup back and reports
/// both errors and the backup path when restoration fails too
pub(super) fn swap_with(
    staged: &Path,
    dest: &Path,
    backup_path: PathBuf,
    mut rename: impl FnMut(&Path, &Path) -> io::Result<()>,
) -> Result<Option<PathBuf>, SwapError> {
    let backup = if dest_exists(dest)? {
        rename(dest, &backup_path).map_err(|e| SwapError {
            message: format!("move {} aside: {e}", dest.display()),
            intact: true,
        })?;
        Some(backup_path)
    } else {
        None
    };
    if let Err(e) = rename(staged, dest) {
        if let Some(b) = &backup
            && let Err(restore_err) = rename(b, dest)
        {
            return Err(SwapError {
                message: format!(
                    "replace {}: {e}; also failed to restore {} from {}: {restore_err}",
                    dest.display(),
                    dest.display(),
                    b.display()
                ),
                intact: false,
            });
        }
        return Err(SwapError {
            message: format!("replace {}: {e}", dest.display()),
            intact: true,
        });
    }
    Ok(backup)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Windows move-aside swap reports both the swap error and any restore error with the exact
    /// backup path, and never claims nothing was replaced when restoration failed
    #[test]
    fn windows_swap_reports_restore_failure_and_backup_path() {
        let t = tempfile::tempdir().unwrap();
        let dest = t.path().join("warpspec.exe");
        let staged = t.path().join(".warpspec.exe.upgrade-99");
        let backup = t.path().join(".warpspec.exe.previous-99");
        std::fs::write(&dest, "old").unwrap();

        // second rename fails, restore succeeds -> intact
        let mut step = 0;
        let err = swap_with(&staged, &dest, backup.clone(), |_, _| {
            step += 1;
            match step {
                1 => Ok(()),
                2 => Err(std::io::Error::new(
                    std::io::ErrorKind::PermissionDenied,
                    "swap denied",
                )),
                3 => Ok(()),
                _ => unreachable!(),
            }
        })
        .unwrap_err();
        assert!(err.intact);
        assert!(err.message.contains("swap denied"), "{}", err.message);
        let msg = err.into_message();
        assert!(msg.contains("nothing was replaced"), "{msg}");

        // second rename fails, restore ALSO fails -> not intact, names backup path and both errors
        let mut step = 0;
        let err = swap_with(&staged, &dest, backup.clone(), |_, _| {
            step += 1;
            match step {
                1 => Ok(()),
                2 => Err(std::io::Error::new(
                    std::io::ErrorKind::PermissionDenied,
                    "swap denied",
                )),
                3 => Err(std::io::Error::new(
                    std::io::ErrorKind::PermissionDenied,
                    "restore denied",
                )),
                _ => unreachable!(),
            }
        })
        .unwrap_err();
        assert!(!err.intact);
        assert!(err.message.contains("swap denied"), "{}", err.message);
        assert!(err.message.contains("restore denied"), "{}", err.message);
        assert!(
            err.message.contains(&backup.display().to_string()),
            "{}",
            err.message
        );
        let msg = err.into_message();
        assert!(!msg.contains("nothing was replaced"), "{msg}");
    }
}
