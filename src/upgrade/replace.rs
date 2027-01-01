//! Replacing the installed binary: the lock that serializes upgrades, the staging directory
//! beside the binary, and the swap itself
//!
//! Each step takes the one before it: an [`InstallLock`] to create a [`Staging`] directory, that
//! to write a [`Staged`] binary, and [`Staged::install`] consumes the binary it moves into place.
//! What differs by operating system is in `platform`

use super::{platform, private_dir};
use crate::install::UPGRADE_LOCK;
use std::{
    fs,
    path::{Path, PathBuf},
};

/// An exclusive lock on the install directory's upgrade lock file, held until dropped; the
/// functions that change the install take it as proof. A check or generation holds the same
/// file shared while it runs (`install::Pinned`), so an upgrade waits for running checks too.
/// The file stays: removing it would let a waiting upgrade and a new one each hold a lock
pub(super) struct InstallLock {
    _file: fs::File,
}

impl InstallLock {
    pub(super) fn acquire(dir: &Path) -> Result<Self, String> {
        let path = dir.join(UPGRADE_LOCK);
        let file = fs::OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(&path)
            .map_err(|e| format!("open {}: {e}", path.display()))?;
        match file.try_lock() {
            Ok(()) => {}
            Err(fs::TryLockError::WouldBlock) => {
                eprintln!(
                    "warpspec: waiting for running checks and other upgrades in {} to finish",
                    dir.display()
                );
                file.lock()
                    .map_err(|e| format!("lock {}: {e}", path.display()))?;
            }
            Err(fs::TryLockError::Error(e)) => {
                return Err(format!("lock {}: {e}", path.display()));
            }
        }
        Ok(Self { _file: file })
    }
}

/// The start of a staging directory's name in the install directory
const STAGING_PREFIX: &str = ".warpspec-staging-";

/// The file an upgrade creates first in its staging directory, which marks the directory as
/// one an upgrade made
const STAGING_MARKER: &str = "warpspec-staging";

/// A file an upgrade keeps in its staging directory, named `<binary>.<kind>`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Spare {
    /// The new binary, written before the swap
    Staged,
    /// The old binary, which Windows moves aside before the swap
    Previous,
}

impl Spare {
    const ALL: [Self; 2] = [Self::Staged, Self::Previous];

    fn kind(self) -> &'static str {
        match self {
            Self::Staged => "new",
            Self::Previous => "previous",
        }
    }

    /// This spare's name for the binary that replaces or is replaced at `dest`
    fn name(self, dest: &Path) -> String {
        let binary = dest.file_name().unwrap_or_default().to_string_lossy();
        format!("{binary}.{}", self.kind())
    }
}

/// A directory one upgrade creates exclusively in the install directory, only this user can
/// enter, and marks as its own: the new binary waits there before the swap, and on Windows the
/// old one goes there during it. The upgrade only ever removes files it names there, so nothing
/// the user owns is touched. Dropped, the directory goes once it holds nothing but its marker;
/// an old binary Windows still runs, or the backup a failed restore names, keeps it for a later
/// upgrade to clear once that one has installed a working binary
pub(super) struct Staging {
    dir: PathBuf,
}

impl Staging {
    pub(super) fn create(_lock: &InstallLock, install_dir: &Path) -> Result<Self, String> {
        let dir = private_dir::create(install_dir, STAGING_PREFIX)?;
        let marker = dir.join(STAGING_MARKER);
        if let Err(e) = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&marker)
        {
            let _ = fs::remove_dir(&dir);
            return Err(format!("create {}: {e}", marker.display()));
        }
        Ok(Self { dir })
    }

    /// Where this upgrade keeps `spare` of the binary at `dest`
    fn path(&self, spare: Spare, dest: &Path) -> PathBuf {
        self.dir.join(spare.name(dest))
    }
}

impl Drop for Staging {
    fn drop(&mut self) {
        remove_if_only_marker(&self.dir);
    }
}

/// Removes the staging directory `dir` and its marker when nothing else is in it
fn remove_if_only_marker(dir: &Path) {
    let Ok(entries) = fs::read_dir(dir) else {
        return;
    };
    let only_marker = entries
        .map(|e| e.map(|e| e.file_name()))
        .all(|name| name.is_ok_and(|n| n == STAGING_MARKER));
    if only_marker {
        let _ = fs::remove_file(dir.join(STAGING_MARKER));
        let _ = fs::remove_dir(dir);
    }
}

/// Clears what earlier upgrades left in their staging directories in `install_dir`: a killed
/// one's files, or on Windows an old binary that was still running when it was replaced. Only
/// a directory with an upgrade's name and marker is read, only the spares of `dest` in it are
/// removed, and the directory goes only once nothing else is left. Called after this upgrade
/// installed a working binary, so a recovery backup stays until something replaced it
pub(super) fn remove_stale_staging(
    _lock: &InstallLock,
    install_dir: &Path,
    dest: &Path,
    current: &Staging,
) {
    let Ok(entries) = fs::read_dir(install_dir) else {
        return;
    };
    for entry in entries.flatten() {
        let dir = entry.path();
        let named = entry
            .file_name()
            .to_str()
            .is_some_and(|n| n.starts_with(STAGING_PREFIX));
        // a link is never followed, so a directory elsewhere is never read
        let is_dir = fs::symlink_metadata(&dir).is_ok_and(|m| m.file_type().is_dir());
        let marked =
            fs::symlink_metadata(dir.join(STAGING_MARKER)).is_ok_and(|m| m.file_type().is_file());
        if !named || !is_dir || !marked || dir == current.dir {
            continue;
        }
        for spare in Spare::ALL {
            let file = dir.join(spare.name(dest));
            if fs::symlink_metadata(&file).is_ok_and(|m| m.file_type().is_file()) {
                let _ = fs::remove_file(&file);
            }
        }
        remove_if_only_marker(&dir);
    }
}

/// A new binary written, made executable and synced in the upgrade's staging directory; removed
/// when dropped, which after a successful swap finds nothing left to remove
pub(super) struct Staged {
    path: PathBuf,
    dest: PathBuf,
    /// Where the old binary waits while the new one takes its name, on a platform that cannot
    /// rename over a running executable
    backup: PathBuf,
}

impl Staged {
    pub(super) fn write(staging: &Staging, new: &Path, dest: &Path) -> Result<Self, String> {
        let path = staging.path(Spare::Staged, dest);
        copy_new(new, &path).map_err(|e| format!("write {}: {e}", path.display()))?;
        // owned, and so removed when dropped, only once this upgrade created it
        let staged = Self {
            path,
            dest: dest.to_path_buf(),
            backup: staging.path(Spare::Previous, dest),
        };
        platform::make_executable(&staged.path)
            .map_err(|e| format!("make {} executable: {e}", staged.path.display()))?;
        Ok(staged)
    }

    /// Moves the new binary into the old one's place
    pub(super) fn install(self) -> Result<(), SwapError> {
        platform::swap(&self.path, &self.dest, &self.backup)
    }
}

impl Drop for Staged {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.path);
    }
}

/// Copies `from` into a file this call creates at `to` and syncs it. An existing file or link
/// at `to` is an error, never written through or removed; on Unix the file starts readable
/// only by this user until its mode is set. A copy that fails after creating `to` removes it
fn copy_new(from: &Path, to: &Path) -> std::io::Result<()> {
    let mut source = fs::File::open(from)?;
    let mut dest = platform::create_private_file(to)?;
    let copied = std::io::copy(&mut source, &mut dest).and_then(|_| dest.sync_all());
    if copied.is_err() {
        drop(dest);
        let _ = fs::remove_file(to);
    }
    copied
}

/// How moving a staged binary into place failed
#[derive(Debug)]
pub(super) struct SwapError {
    pub(super) message: String,
    /// Whether the original binary is still at its destination (or did not exist)
    pub(super) intact: bool,
}

impl SwapError {
    /// The error for the user, saying so when the old binary is untouched
    pub(super) fn into_message(self) -> String {
        if self.intact {
            format!("{}; nothing was replaced", self.message)
        } else {
            self.message
        }
    }
}

/// Whether `dest` holds a file or a link, which may dangle, to replace. Anything else there is
/// an error
pub(super) fn dest_exists(dest: &Path) -> Result<bool, SwapError> {
    let refused = |message| SwapError {
        message,
        intact: true,
    };
    match fs::symlink_metadata(dest) {
        Ok(meta) if meta.is_file() || meta.is_symlink() => Ok(true),
        Ok(_) => Err(refused(format!(
            "{} is not a regular file or symlink",
            dest.display()
        ))),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(refused(format!("inspect {}: {e}", dest.display()))),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A failure moving warpspec into place leaves what was there and removes the new binary
    #[cfg(unix)]
    #[test]
    fn failed_swap_leaves_the_install_alone() {
        let t = tempfile::tempdir().unwrap();
        let new = t.path().join("new");
        fs::write(&new, "new warpspec").unwrap();
        let dir = t.path().join("bin");
        // a directory where warpspec goes, which no file can replace
        let dest = dir.join("warpspec");
        fs::create_dir_all(&dest).unwrap();
        fs::write(dest.join("keep"), "old warpspec").unwrap();

        let lock = InstallLock::acquire(&dir).unwrap();
        let staging = Staging::create(&lock, &dir).unwrap();
        let staged = Staged::write(&staging, &new, &dest).unwrap();
        let err = staged.install().unwrap_err().into_message();
        assert!(err.contains("nothing was replaced"), "{err}");
        // nothing is left in the staging directory, so it goes
        drop(staging);

        let mut names: Vec<_> = fs::read_dir(&dir)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        names.sort();
        assert_eq!(names, [UPGRADE_LOCK, "warpspec"]);
        assert_eq!(
            fs::read_to_string(dest.join("keep")).unwrap(),
            "old warpspec"
        );
    }

    /// Cleanup takes only what an upgrade wrote: the spares in a marked staging directory of
    /// its own. Files with an upgrade-like name, an unmarked directory with the staging name and
    /// anything else in a marked one stay
    #[test]
    fn stale_staging_cleanup_removes_only_owned_files() {
        let t = tempfile::tempdir().unwrap();
        let bin = t.path().join("warpspec");
        let user_files = [
            ".warpspec.previous-12345",
            ".warpspec.upgrade-12345",
            "warpspec.old",
        ];
        for f in user_files {
            fs::write(t.path().join(f), f).unwrap();
        }
        // a directory named like a staging directory, with no marker: the user's
        let unmarked = t.path().join(format!("{STAGING_PREFIX}1-2-3"));
        fs::create_dir(&unmarked).unwrap();
        fs::write(unmarked.join("warpspec.previous"), "user's").unwrap();
        // a killed upgrade's staging directory, holding a note the upgrade never wrote
        let shared = t.path().join(format!("{STAGING_PREFIX}4-5-6"));
        fs::create_dir(&shared).unwrap();
        for f in [STAGING_MARKER, "warpspec.previous", "warpspec.new", "note"] {
            fs::write(shared.join(f), f).unwrap();
        }
        // one holding only an upgrade's spares
        let owned = t.path().join(format!("{STAGING_PREFIX}7-8-9"));
        fs::create_dir(&owned).unwrap();
        for f in [STAGING_MARKER, "warpspec.previous"] {
            fs::write(owned.join(f), f).unwrap();
        }

        let lock = InstallLock::acquire(t.path()).unwrap();
        let staging = Staging::create(&lock, t.path()).unwrap();
        let current = staging.dir.clone();
        fs::write(staging.path(Spare::Previous, &bin), "running").unwrap();
        remove_stale_staging(&lock, t.path(), &bin, &staging);
        // this upgrade's own backup stays
        assert!(staging.path(Spare::Previous, &bin).is_file());
        fs::remove_file(staging.path(Spare::Previous, &bin)).unwrap();
        drop(staging);
        assert!(!current.exists());

        for f in user_files {
            assert_eq!(fs::read_to_string(t.path().join(f)).unwrap(), f);
        }
        assert_eq!(
            fs::read_to_string(unmarked.join("warpspec.previous")).unwrap(),
            "user's"
        );
        let mut left: Vec<_> = fs::read_dir(&shared)
            .unwrap()
            .map(|e| e.unwrap().file_name().into_string().unwrap())
            .collect();
        left.sort();
        assert_eq!(left, ["note", STAGING_MARKER]);
        assert!(!owned.exists());
    }

    /// The upgrade's scratch directory is created fresh and private, and staged files never
    /// write through a path that already exists
    #[cfg(unix)]
    #[test]
    fn scratch_is_private_and_staging_is_exclusive() {
        use std::os::unix::fs::PermissionsExt;
        let t = tempfile::tempdir().unwrap();
        let scratch = private_dir::create(t.path(), "scratch-").unwrap();
        let mode = fs::metadata(&scratch).unwrap().permissions().mode();
        assert_eq!(mode & 0o777, 0o700);
        let other = private_dir::create(t.path(), "scratch-").unwrap();
        assert_ne!(scratch, other);

        let new = t.path().join("new");
        fs::write(&new, "new").unwrap();
        let victim = t.path().join("victim");
        fs::write(&victim, "keep").unwrap();
        let dest = t.path().join("warpspec");
        let lock = InstallLock::acquire(t.path()).unwrap();
        let staging = Staging::create(&lock, t.path()).unwrap();
        let mode = fs::metadata(&staging.dir).unwrap().permissions().mode();
        assert_eq!(mode & 0o777, 0o700);
        std::os::unix::fs::symlink(&victim, staging.path(Spare::Staged, &dest)).unwrap();
        assert!(Staged::write(&staging, &new, &dest).is_err());
        assert_eq!(fs::read_to_string(&victim).unwrap(), "keep");
        // the refused path is not the upgrade's, so it stays
        assert!(staging.path(Spare::Staged, &dest).is_symlink());

        fs::remove_file(staging.path(Spare::Staged, &dest)).unwrap();
        let staged = Staged::write(&staging, &new, &dest).unwrap();
        let mode = fs::metadata(&staged.path).unwrap().permissions().mode();
        assert_eq!(mode & 0o777, 0o755);
    }
}
