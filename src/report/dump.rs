//! A state dump beside its destination until the check's answer stands
//!
//! The search writes an [`AtomicFile`], so a check that stops, faults or is killed leaves the
//! destination as it was

use std::fs;
use std::io;
use std::path::Path;

use warpspec_interp::DumpFormat;

use crate::atomic::AtomicFile;
use crate::request::dumps::StateDump;

pub(crate) struct Staged {
    pub(crate) dump: StateDump,
    file: AtomicFile,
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

impl Staged {
    /// A stage for `dump`, refused where its destination could not take the finished file
    pub(crate) fn new(dump: StateDump) -> io::Result<Self> {
        let file = AtomicFile::new(&dump.path)
            .map_err(|e| io::Error::new(e.kind(), format!("{}: {e}", dump.path.display())))?;
        Ok(Self { dump, file })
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
        let installed = self.file.install().map_err(failed)?;
        finish().map_err(|error| installed.undo(error))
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
    use std::path::PathBuf;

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
