//! A file written beside its destination and put in place whole
//!
//! A rename puts the finished sibling at the destination at once, so a write that fails or a
//! check that is killed leaves the destination as it was. A destination that is no regular
//! file, such as a pipe or `/dev/stdout`, takes the finished file's bytes instead

use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

use tempfile::{Builder, NamedTempFile, TempDir};

/// The file a destination takes once it is whole, removed if it never does
pub(crate) struct AtomicFile {
    file: NamedTempFile,
    target: Target,
}

enum Target {
    /// Renamed over this file, a symbolic link's own target
    Rename(PathBuf),
    /// Copied into what is at this path
    Copy(PathBuf),
}

impl AtomicFile {
    /// An empty file for `path`, refused where `path` could not take it
    pub(crate) fn new(path: &Path) -> io::Result<Self> {
        let mut builder = Builder::new();
        builder.prefix(".warpspec-dump-").suffix(".part");
        // the sibling's own path would only hide which directory is missing
        fs::metadata(parent(path))?;
        let (file, target) = match fs::metadata(path) {
            Ok(m) if m.is_dir() => return Err(io::ErrorKind::IsADirectory.into()),
            Ok(m) if m.is_file() => {
                // a file this user may not write stays as it is
                OpenOptions::new().write(true).open(path)?;
                let real = fs::canonicalize(path)?;
                let file = builder
                    .permissions(m.permissions())
                    .tempfile_in(parent(&real))?;
                (file, Target::Rename(real))
            }
            Ok(_) => (builder.tempfile()?, Target::Copy(path.to_path_buf())),
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                // links that lead nowhere would be replaced, not followed. A cycle of them is
                // another error, so this ends
                let mut real = path.to_path_buf();
                while let Ok(to) = fs::read_link(&real) {
                    real = parent(&real).join(to);
                }
                #[cfg(unix)]
                {
                    use std::os::unix::fs::PermissionsExt;
                    builder.permissions(fs::Permissions::from_mode(0o666));
                }
                (builder.tempfile_in(parent(&real))?, Target::Rename(real))
            }
            Err(e) => return Err(e),
        };
        Ok(Self { file, target })
    }

    /// Where to write what the destination is to hold
    pub(crate) fn path(&self) -> &Path {
        self.file.path()
    }

    /// Puts the finished file at its destination, keeping what was there until the
    /// [`Installed`] is dropped
    pub(crate) fn install(self) -> io::Result<Installed> {
        match self.target {
            Target::Rename(real) => {
                let previous = if real.try_exists()? {
                    let dir = tempfile::tempdir_in(parent(&real))?;
                    back_up(&real, &previous(&dir), |real, previous| {
                        fs::hard_link(real, previous)
                    })?;
                    Some(dir)
                } else {
                    None
                };
                self.file.persist(&real).map_err(|e| e.error)?;
                Ok(Installed::File { real, previous })
            }
            Target::Copy(path) => {
                let mut out = OpenOptions::new().write(true).open(path)?;
                io::copy(&mut File::open(self.file.path())?, &mut out)?;
                out.flush()?;
                Ok(Installed::Copied)
            }
        }
    }
}

/// A file in place, which the failure of a later output can still take back
#[must_use = "a later failure has to undo it"]
pub(crate) enum Installed {
    File {
        real: PathBuf,
        /// Holds the file that was there, if any
        previous: Option<TempDir>,
    },
    /// A pipe or a device, which keeps every byte it took
    Copied,
}

impl Installed {
    /// Puts back what was there before because of `error`, which it returns, saying so where
    /// that fails too
    pub(crate) fn undo(self, error: io::Error) -> io::Error {
        let Self::File {
            real,
            previous: dir,
        } = self
        else {
            return error;
        };
        let restored = match &dir {
            Some(dir) => fs::rename(previous(dir), &real),
            None => fs::remove_file(&real),
        };
        match restored {
            Ok(()) => error,
            Err(e) => io::Error::other(format!("{error}; cannot restore {}: {e}", real.display())),
        }
    }
}

/// Where `dir` keeps the file a destination held
fn previous(dir: &TempDir) -> PathBuf {
    dir.path().join("previous")
}

/// Keeps the file at `real` as `previous` too, by `link`, or as a copy on a file system
/// without hard links
fn back_up(
    real: &Path,
    previous: &Path,
    link: impl FnOnce(&Path, &Path) -> io::Result<()>,
) -> io::Result<()> {
    link(real, previous).or_else(|_| fs::copy(real, previous).map(drop))
}

/// The directory `path` is in
fn parent(path: &Path) -> &Path {
    match path.parent() {
        Some(dir) if !dir.as_os_str().is_empty() => dir,
        _ => Path::new("."),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn install(path: &Path, text: &str) -> Installed {
        let file = AtomicFile::new(path).unwrap();
        fs::write(file.path(), text).unwrap();
        file.install().unwrap()
    }

    #[test]
    fn an_undone_file_gives_back_what_was_there() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("trace.json");
        let failed = || io::Error::other("full");
        let entries = || fs::read_dir(dir.path()).unwrap().count();

        let installed = install(&path, "new");
        assert_eq!(fs::read_to_string(&path).unwrap(), "new");
        assert_eq!(installed.undo(failed()).to_string(), "full");
        assert_eq!(entries(), 0);

        fs::write(&path, "before").unwrap();
        let installed = install(&path, "new");
        assert_eq!(fs::read_to_string(&path).unwrap(), "new");
        assert_eq!(installed.undo(failed()).to_string(), "full");
        assert_eq!(fs::read_to_string(&path).unwrap(), "before");
        assert_eq!(entries(), 1);
    }

    #[test]
    fn a_file_system_without_hard_links_keeps_a_copy() {
        let dir = tempfile::tempdir().unwrap();
        let (real, previous) = (dir.path().join("real"), dir.path().join("previous"));
        let no_links = |_: &Path, _: &Path| Err(io::ErrorKind::Unsupported.into());
        assert!(back_up(&real, &previous, no_links).is_err());
        fs::write(&real, "before").unwrap();
        back_up(&real, &previous, no_links).unwrap();
        fs::write(&real, "after").unwrap();
        assert_eq!(fs::read_to_string(&previous).unwrap(), "before");
    }

    #[cfg(unix)]
    #[test]
    fn a_chain_of_links_to_a_missing_file_stays_in_place() {
        let dir = tempfile::tempdir().unwrap();
        let at = |name| dir.path().join(name);
        std::os::unix::fs::symlink("middle", at("link")).unwrap();
        std::os::unix::fs::symlink("real", at("middle")).unwrap();
        drop(install(&at("link"), "new"));
        assert_eq!(fs::read_to_string(at("real")).unwrap(), "new");
        for link in ["link", "middle"] {
            assert!(fs::symlink_metadata(at(link)).unwrap().is_symlink());
        }
    }
}
