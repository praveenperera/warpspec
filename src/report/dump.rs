//! A state dump beside its destination until the check's answer stands
//!
//! The search writes a sibling file, which a rename puts in place at once, so a check that
//! stops, faults or is killed leaves the destination as it was. A destination that is no
//! regular file, such as a pipe or `/dev/stdout`, takes the finished dump's bytes instead

use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

use tempfile::{Builder, NamedTempFile};
use warpspec_interp::DumpFormat;

use crate::request::dumps::StateDump;

pub(crate) struct Staged {
    pub(crate) dump: StateDump,
    file: NamedTempFile,
    target: Target,
}

/// Turns a write past the file size limit into an error the check reports, where SIGXFSZ
/// would end the process without a word, until it drops. The check's [`super::Output`] owns
/// the only one, as each puts back the disposition it found
pub(super) struct LimitErrors {
    #[cfg(unix)]
    saved: libc::sighandler_t,
}

impl LimitErrors {
    pub(super) fn new() -> Self {
        Self {
            // SAFETY: signal only replaces the disposition, which dropping puts back
            #[cfg(unix)]
            saved: unsafe { libc::signal(libc::SIGXFSZ, libc::SIG_IGN) },
        }
    }
}

impl Drop for LimitErrors {
    fn drop(&mut self) {
        // SAFETY: `saved` is the disposition `new` replaced
        #[cfg(unix)]
        unsafe {
            libc::signal(libc::SIGXFSZ, self.saved)
        };
    }
}

enum Target {
    /// Renamed over this file, a symbolic link's own target
    Rename(PathBuf),
    /// Copied into what is there
    Copy,
}

impl Staged {
    /// A stage for `dump`, refused where its destination could not take the finished file
    pub(crate) fn new(dump: StateDump) -> io::Result<Self> {
        let open = || {
            let mut builder = Builder::new();
            builder.prefix(".warpspec-dump-").suffix(".part");
            // the staged file's own path would only hide which directory is missing
            fs::metadata(parent(&dump.path))?;
            match fs::metadata(&dump.path) {
                Ok(m) if m.is_dir() => Err(io::ErrorKind::IsADirectory.into()),
                Ok(m) if m.is_file() => {
                    // a file this user may not write stays as it is
                    OpenOptions::new().write(true).open(&dump.path)?;
                    let real = fs::canonicalize(&dump.path)?;
                    let file = builder
                        .permissions(m.permissions())
                        .tempfile_in(parent(&real))?;
                    Ok((file, Target::Rename(real)))
                }
                Ok(_) => Ok((builder.tempfile()?, Target::Copy)),
                Err(e) if e.kind() == io::ErrorKind::NotFound => {
                    // a link that leads nowhere would be replaced, not followed
                    let real = match fs::read_link(&dump.path) {
                        Ok(to) => parent(&dump.path).join(to),
                        Err(_) => dump.path.clone(),
                    };
                    #[cfg(unix)]
                    {
                        use std::os::unix::fs::PermissionsExt;
                        builder.permissions(fs::Permissions::from_mode(0o666));
                    }
                    let file = builder.tempfile_in(parent(&real))?;
                    Ok((file, Target::Rename(real)))
                }
                Err(e) => Err(e),
            }
        };
        let (file, target) = open()
            .map_err(|e| io::Error::new(e.kind(), format!("{}: {e}", dump.path.display())))?;
        Ok(Self { dump, file, target })
    }

    /// Where the search writes
    pub(crate) fn path(&self) -> &Path {
        self.file.path()
    }

    /// Writes the dump of a check that ended before its search met a state
    pub(crate) fn empty(&self) -> io::Result<()> {
        fs::write(self.path(), self.dump.format.empty())
    }

    /// Keep the old inode until the other outputs succeed. A device must take the
    /// complete dump before any held writes can run
    pub(crate) fn commit(self, finish: impl FnOnce() -> io::Result<()>) -> io::Result<()> {
        let path = self.dump.path;
        let failed = |e: io::Error| {
            io::Error::new(
                e.kind(),
                format!("cannot write the state dump: {}: {e}", path.display()),
            )
        };
        match self.target {
            Target::Rename(real) => {
                let backup = if real.try_exists().map_err(failed)? {
                    let dir = tempfile::tempdir_in(parent(&real)).map_err(failed)?;
                    let previous = dir.path().join("previous");
                    back_up(&real, &previous, |real, previous| {
                        fs::hard_link(real, previous)
                    })
                    .map_err(failed)?;
                    Some(dir)
                } else {
                    None
                };
                self.file.persist(&real).map_err(|e| failed(e.error))?;
                if let Err(error) = finish() {
                    match backup {
                        Some(dir) => fs::rename(dir.path().join("previous"), &real),
                        None => fs::remove_file(&real),
                    }
                    .map_err(|e| {
                        io::Error::other(format!("{error}; cannot restore {}: {e}", real.display()))
                    })?;
                    return Err(error);
                }
                Ok(())
            }
            Target::Copy => {
                let mut out = OpenOptions::new().write(true).open(&path).map_err(failed)?;
                io::copy(&mut File::open(self.file.path()).map_err(failed)?, &mut out)
                    .map_err(failed)?;
                out.flush().map_err(failed)?;
                finish()
            }
        }
    }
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

/// How a report names a dump's format
pub(super) fn field(format: DumpFormat) -> &'static str {
    match format {
        DumpFormat::Dot { .. } => "dump_dot",
        DumpFormat::States => "dump_states",
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn dump(path: PathBuf) -> StateDump {
        StateDump {
            path,
            format: DumpFormat::States,
        }
    }

    #[test]
    fn a_dump_replaces_its_destination_only_when_committed() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("states.dump");
        fs::write(&path, "before").unwrap();
        let entries = || fs::read_dir(dir.path()).unwrap().count();

        let staged = Staged::new(dump(path.clone())).unwrap();
        fs::write(staged.path(), "partial").unwrap();
        assert_eq!(
            (fs::read_to_string(&path).unwrap().as_str(), entries()),
            ("before", 2)
        );
        drop(staged);
        assert_eq!(
            (fs::read_to_string(&path).unwrap().as_str(), entries()),
            ("before", 1)
        );

        let staged = Staged::new(dump(path.clone())).unwrap();
        fs::write(staged.path(), "after").unwrap();
        staged.commit(|| Ok(())).unwrap();
        assert_eq!(
            (fs::read_to_string(&path).unwrap().as_str(), entries()),
            ("after", 1)
        );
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

    #[test]
    fn a_destination_no_file_can_take_is_refused_before_the_search() {
        let dir = tempfile::tempdir().unwrap();
        for bad in [dir.path().to_path_buf(), dir.path().join("missing/x.dump")] {
            assert!(Staged::new(dump(bad)).is_err());
        }
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 0);
    }

    #[cfg(unix)]
    #[test]
    fn a_dump_through_a_link_or_into_a_device_leaves_it_in_place() {
        let dir = tempfile::tempdir().unwrap();
        let (real, link) = (dir.path().join("real"), dir.path().join("link"));
        std::os::unix::fs::symlink("real", &link).unwrap();
        for text in ["new", "replaced"] {
            let staged = Staged::new(dump(link.clone())).unwrap();
            fs::write(staged.path(), text).unwrap();
            staged.commit(|| Ok(())).unwrap();
            assert_eq!(fs::read_to_string(&real).unwrap(), text);
            assert!(fs::symlink_metadata(&link).unwrap().is_symlink());
        }
        let staged = Staged::new(dump("/dev/null".into())).unwrap();
        fs::write(staged.path(), "gone").unwrap();
        staged.commit(|| Ok(())).unwrap();
        assert!(!fs::metadata("/dev/null").unwrap().is_file());
    }
}
