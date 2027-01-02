//! Advisory locks on cache files, held until dropped

use crate::{CacheDir, platform};
use std::{
    fs::{File, TryLockError},
    io,
    path::Path,
};

/// A locked file. Closing it alone would leave the lock with any child forked meanwhile until
/// that child execs, so the drop unlocks first
struct Held(File);

impl Drop for Held {
    fn drop(&mut self) {
        // closing the file releases the lock where unlocking fails
        let _ = self.0.unlock();
    }
}

/// A lock other shared holders may hold too, released when dropped
pub struct SharedLock {
    _held: Held,
}

/// A lock nobody else holds, released when dropped
pub struct ExclusiveLock {
    _held: Held,
}

/// What taking a lock that may not exist gave
pub enum ExistingHold {
    /// No lock file is there, so nobody holds it. A foreign path, which no holder could have
    /// opened, is no lock either
    NoLock,
    Busy,
    Held(ExclusiveLock),
}

/// What stands at a lock path beneath a cache root
#[derive(Debug)]
pub(crate) enum ExistingLock {
    /// The cache root or some component of the path does not exist, so there is no lock to honor
    Absent,
    /// The lock, a regular file opened for reading and writing
    Opened(File),
    /// A symlink, reparse point, non-directory or special file stands at the lock or at one
    /// of its parent directories, so the path is not one warpspec manages and holds no lock;
    /// nothing at or behind it was opened
    Foreign,
}

impl CacheDir {
    /// Holds the lock file `name` in this directory shared, creating the file if missing and
    /// waiting for an exclusive holder to finish
    pub fn lock_shared(&self, name: impl AsRef<Path>) -> io::Result<SharedLock> {
        let file = self.open_or_create_lock(name.as_ref())?;
        file.lock_shared()?;
        Ok(SharedLock { _held: Held(file) })
    }

    /// Holds the lock file `name` in this directory exclusively, creating the file if missing
    /// and waiting for every other holder to finish
    pub fn lock_exclusive(&self, name: impl AsRef<Path>) -> io::Result<ExclusiveLock> {
        let file = self.open_or_create_lock(name.as_ref())?;
        file.lock()?;
        Ok(ExclusiveLock { _held: Held(file) })
    }

    /// As [`Self::lock_exclusive`], giving none rather than waiting while anyone holds the lock
    pub fn try_lock_exclusive(&self, name: impl AsRef<Path>) -> io::Result<Option<ExclusiveLock>> {
        try_lock(self.open_or_create_lock(name.as_ref())?)
    }

    /// Whether anyone holds the lock file `name` in this directory, without creating it. A
    /// missing lock is not held, nor is a foreign path, which no holder could have opened
    pub fn is_locked(&self, name: impl AsRef<Path>) -> io::Result<bool> {
        Ok(matches!(self.try_lock_existing(name)?, ExistingHold::Busy))
    }

    /// Holds the lock file `name` in this directory exclusively if there is one, without
    /// creating it or waiting
    pub fn try_lock_existing(&self, name: impl AsRef<Path>) -> io::Result<ExistingHold> {
        Ok(match self.open_existing_lock(name.as_ref())? {
            ExistingLock::Absent | ExistingLock::Foreign => ExistingHold::NoLock,
            ExistingLock::Opened(file) => match try_lock(file)? {
                Some(lock) => ExistingHold::Held(lock),
                None => ExistingHold::Busy,
            },
        })
    }

    pub(crate) fn open_or_create_lock(&self, name: &Path) -> io::Result<File> {
        self.at_leaf(name, platform::open_or_create_lock)
    }

    /// The lock file `name` opened without creating it. A foreign path is told apart from an
    /// I/O failure the same way on every platform, so a caller can skip it and still fail on a
    /// real error
    pub(crate) fn open_existing_lock(&self, name: &Path) -> io::Result<ExistingLock> {
        self.at_leaf(name, platform::open_existing_lock)
    }
}

fn try_lock(file: File) -> io::Result<Option<ExclusiveLock>> {
    match file.try_lock() {
        Ok(()) => Ok(Some(ExclusiveLock { _held: Held(file) })),
        Err(TryLockError::WouldBlock) => Ok(None),
        Err(TryLockError::Error(e)) => Err(e),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A child forked while a lock is held shares its open file until the child execs, so
    /// closing the file alone would leave the lock with the child
    #[test]
    fn a_dropped_lock_is_released_while_a_child_still_holds_its_file() {
        let t = tempfile::tempdir().unwrap();
        let dir = CacheDir::root(t.path());
        let held = dir.lock_shared("cache.lock").unwrap();
        let inherited = held._held.0.try_clone().unwrap();
        assert!(dir.try_lock_exclusive("cache.lock").unwrap().is_none());
        drop(held);
        assert!(dir.try_lock_exclusive("cache.lock").unwrap().is_some());
        drop(inherited);
    }
}
