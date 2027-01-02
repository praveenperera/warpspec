//! Who may read, publish, run and remove cache entries, each right held as a value
//!
//! - [`SharedLayout`]: entries may be read, and nothing is removed meanwhile
//! - [`PublishPermit`]: one entry may be staged, and nobody else publishes meanwhile
//! - [`StagedEntry`]: that entry is written, unseen, and may be published
//! - [`ArtifactLease`]: a complete runner entry stays in place while it runs, though the layout
//!   is free for others to trim
//! - [`Released`]: a writer gave up its hold, so the cache it wrote to may be trimmed
//! - [`ExclusiveLayout`]: entries may be removed, except a leased one

use super::{
    entry::{Encoded, StagedEntryFile},
    inventory::is_lower_hex,
    runner::CompleteRunner,
};
use color_eyre::eyre::Result;
use std::{
    io,
    path::{Path, PathBuf},
};
use warpspec_cachefile::{CacheDir, ExclusiveLock, ExistingHold, Replace, SharedLock, StagedFile};

/// The directory under the cache root that every check of this layout works in
pub(crate) const LAYOUT: &str = "v1";
const LAYOUT_LOCK: &str = "cache.lock";
const PUBLISH_LOCK: &str = "publish.lock";
const TARGETS_LOCK: &str = "targets.lock";
/// The locks a check of this release takes in [`LAYOUT`]
pub(super) const CHECK_LOCKS: [&str; 3] = [LAYOUT_LOCK, PUBLISH_LOCK, TARGETS_LOCK];
/// The file in an entry's own directory whose shared lock is the lease
const LEASE: &str = ".warpspec-lease";

/// A shared hold on the cache layout: no entry is removed until it is dropped
pub(crate) struct SharedLayout {
    root: PathBuf,
    _hold: SharedLock,
}

impl SharedLayout {
    /// Waits for a trim or cleanup under way to finish
    pub(crate) fn hold(root: &Path) -> Result<Self> {
        Ok(Self {
            root: root.to_owned(),
            _hold: CacheDir::under(root, LAYOUT).lock_shared(LAYOUT_LOCK)?,
        })
    }

    /// The cache root this holds
    pub(crate) fn root(&self) -> &Path {
        &self.root
    }

    /// Waits for every other publication to finish. An entry seen before this must be looked at
    /// again under the permit, since another check may have published it meanwhile
    pub(super) fn publish_permit(&self) -> Result<PublishPermit<'_>> {
        Ok(PublishPermit {
            _hold: CacheDir::under(&self.root, LAYOUT).lock_exclusive(PUBLISH_LOCK)?,
            layout: self,
        })
    }

    /// Waits for every other check that is creating a build directory, and keeps them waiting
    pub(super) fn creating_target(&self) -> Result<ExclusiveLock> {
        Ok(CacheDir::under(&self.root, LAYOUT).lock_exclusive(TARGETS_LOCK)?)
    }

    pub(super) fn release(self) -> Released {
        let Self { root, _hold } = self;
        drop(_hold);
        Released { root }
    }
}

/// The right to publish one entry, consumed by staging it. Dropped unused, on a failed compile
/// or a lost race, it publishes nothing and lets the next writer in
#[must_use = "a permit publishes nothing until an entry is staged with it"]
pub(super) struct PublishPermit<'l> {
    _hold: ExclusiveLock,
    layout: &'l SharedLayout,
}

impl<'l> PublishPermit<'l> {
    /// Writes an entry that is one file
    pub(super) fn stage(self, entry: &Encoded<'_>) -> io::Result<StagedEntry<'l>> {
        Ok(StagedEntry {
            files: StagedFiles::One(entry.stage(&self.layout.root)?),
            permit: self,
        })
    }

    /// Writes a code image and the metadata a warm check uses it by, if it has any. The image
    /// is staged alone when its metadata cannot be written
    pub(super) fn stage_image(
        self,
        image: &Encoded<'_>,
        meta: Option<&Encoded<'_>>,
    ) -> io::Result<StagedEntry<'l>> {
        let root = &self.layout.root;
        Ok(StagedEntry {
            files: StagedFiles::Image {
                image: image.stage(root)?,
                meta: meta.and_then(|meta| meta.stage(root).ok()),
            },
            permit: self,
        })
    }

    /// Takes the files of a runner entry, already written beside where they belong
    pub(super) fn stage_runner(self, files: RunnerFiles) -> StagedEntry<'l> {
        StagedEntry {
            files: StagedFiles::Runner(files),
            permit: self,
        }
    }
}

pub(super) struct RunnerFiles {
    pub(super) exe: StagedFile,
    /// Names the bytes of `exe`, so a runner without its stamp is never run
    pub(super) stamp: StagedFile,
}

enum StagedFiles {
    One(StagedEntryFile),
    Image {
        image: StagedEntryFile,
        meta: Option<StagedEntryFile>,
    },
    Runner(RunnerFiles),
}

/// A whole entry written but not yet visible to any reader, with the permit to publish it.
/// Dropping it instead removes what was written and then lets the next writer in
#[must_use = "a staged entry is removed when dropped unpublished"]
pub(super) struct StagedEntry<'l> {
    files: StagedFiles,
    permit: PublishPermit<'l>,
}

/// How much of a staged entry a publication made visible
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Published {
    Whole,
    /// The code image alone, which every reader checks without its metadata
    ImageOnly,
}

impl StagedEntry<'_> {
    /// Renames each file into place, the one that completes the entry last. A file warpspec did
    /// not write stays where it is, and the publication fails. A runner's files go into a
    /// directory the caller proved is warpspec's
    pub(super) fn publish(self) -> io::Result<Published> {
        let Self {
            files,
            permit: _permit,
        } = self;
        match files {
            StagedFiles::One(file) => {
                file.publish()?;
                Ok(Published::Whole)
            }
            StagedFiles::Image { image, meta } => {
                image.publish()?;
                // metadata names the image it describes, so an earlier image's is never used
                Ok(match meta.map(|m| m.publish()) {
                    Some(Ok(())) => Published::Whole,
                    Some(Err(_)) | None => Published::ImageOnly,
                })
            }
            StagedFiles::Runner(RunnerFiles { exe, stamp }) => {
                exe.publish(Replace::Any)?;
                stamp.publish(Replace::Any)?;
                Ok(Published::Whole)
            }
        }
    }
}

/// A hold on one runner entry, kept while the runner runs. Eviction skips the entry until every
/// lease on it is released or dropped
pub(crate) struct ArtifactLease {
    root: PathBuf,
    _hold: SharedLock,
}

impl ArtifactLease {
    /// `runner` borrows the layout hold it was found complete under, which keeps eviction from
    /// removing it before the lease, and may be dropped after
    pub(super) fn take(runner: &CompleteRunner<'_>) -> Result<Self> {
        Ok(Self {
            root: runner.layout().root.clone(),
            _hold: runner.dir().lock_shared(LEASE)?,
        })
    }

    /// Whether anyone leases `entry`
    pub(super) fn is_held(entry: &CacheDir) -> io::Result<bool> {
        entry.is_locked(LEASE)
    }

    pub(super) fn release(self) -> Released {
        let Self { root, _hold } = self;
        drop(_hold);
        Released { root }
    }
}

/// A cache this check wrote to and now holds nothing of, which is what a trim needs: it skips a
/// leased entry, and the whole cache while anyone holds the layout
#[must_use = "a cache that was written to is trimmed"]
pub(super) struct Released {
    root: PathBuf,
}

impl Released {
    pub(super) fn root(&self) -> &Path {
        &self.root
    }
}

/// The only hold on the cache layout: nobody reads or writes entries until it is dropped, so a
/// staged file found under it was abandoned
pub(crate) struct ExclusiveLayout {
    root: PathBuf,
    _hold: ExclusiveLock,
}

impl ExclusiveLayout {
    /// None rather than wait when any check holds the layout
    pub(crate) fn try_hold(root: &Path) -> io::Result<Option<Self>> {
        let hold = CacheDir::under(root, LAYOUT).try_lock_exclusive(LAYOUT_LOCK)?;
        Ok(hold.map(|hold| Self {
            root: root.to_owned(),
            _hold: hold,
        }))
    }

    /// The cache root this holds
    pub(super) fn root(&self) -> &Path {
        &self.root
    }

    /// Takes, without waiting, the locks `locks` names, none when somebody holds one
    pub(super) fn try_hold_older(&self, locks: OlderLocks) -> io::Result<Option<OlderHold>> {
        let mut held = vec![];
        for (dir, name) in locks.files(&self.root)? {
            match dir.try_lock_existing(name)? {
                ExistingHold::Busy => return Ok(None),
                ExistingHold::NoLock => {}
                ExistingHold::Held(lock) => held.push(lock),
            }
        }
        Ok(Some(OlderHold { _held: held }))
    }

    /// Removes an entry, never what a symlink points at
    pub(super) fn remove(&self, entry: &Path) -> io::Result<()> {
        let found = std::fs::symlink_metadata(entry)?;
        if found.is_dir() {
            std::fs::remove_dir_all(entry)
        } else if found.is_file() {
            std::fs::remove_file(entry)
        } else {
            Err(io::Error::other("no longer a file or directory"))
        }
    }
}

/// Locks an older release holds while it writes what [`ExclusiveLayout`] does not cover
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum OlderLocks {
    /// Those of the releases that wrote directly under the cache root
    BeforeLayout,
    /// That of an NVRTC install, which needs no check running
    NvrtcInstall,
}

impl OlderLocks {
    /// The directory and name of each lock file
    fn files(self, root: &Path) -> io::Result<Vec<(CacheDir, String)>> {
        let root_dir = CacheDir::root(root);
        if self == Self::NvrtcInstall {
            let dir = CacheDir::under(root, "nvrtc");
            return Ok(vec![(dir, "install.lock".to_owned())]);
        }
        let mut files = vec![(CacheDir::under(root, "code"), "write.lock".to_owned())];
        for item in std::fs::read_dir(root)? {
            if let Ok(name) = item?.file_name().into_string()
                && is_lock(&name)
            {
                files.push((root_dir.clone(), name));
            }
        }
        Ok(files)
    }
}

/// The name of a lock file this release or an older one makes in the cache
pub(super) fn is_lock(name: &str) -> bool {
    let runtime = name
        .strip_prefix("runtime-")
        .and_then(|n| n.strip_suffix(".lock"));
    matches!(
        name,
        LAYOUT_LOCK | PUBLISH_LOCK | TARGETS_LOCK | "build.lock" | "write.lock" | "install.lock"
    ) || runtime.is_some_and(|hash| is_lower_hex(hash, 16))
}

/// [`OlderLocks`] held: no older release starts to write what they cover until it is dropped
pub(super) struct OlderHold {
    _held: Vec<ExclusiveLock>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cache::{entry::EntryFile, key::Key};

    #[test]
    fn a_dropped_permit_publishes_nothing_and_lets_the_next_writer_in() {
        let t = tempfile::tempdir().unwrap();
        let key = Key::parse(&"a".repeat(64)).unwrap();
        let encoded = EntryFile::Warm.encoded(&key, b"entry".to_vec()).unwrap();
        let layout = SharedLayout::hold(t.path()).unwrap();
        let warm = t.path().join("v1/warm");

        drop(layout.publish_permit().unwrap());
        let staged = layout.publish_permit().unwrap().stage(&encoded).unwrap();
        assert_eq!(std::fs::read_dir(&warm).unwrap().count(), 1);
        assert!(EntryFile::Warm.read(t.path(), &key).is_err());
        drop(staged);
        assert_eq!(std::fs::read_dir(&warm).unwrap().count(), 0);

        let staged = layout.publish_permit().unwrap().stage(&encoded).unwrap();
        assert_eq!(staged.publish().unwrap(), Published::Whole);
        assert_eq!(EntryFile::Warm.read(t.path(), &key).unwrap(), b"entry");
        assert_eq!(std::fs::read_dir(&warm).unwrap().count(), 1);
    }

    #[test]
    fn the_layout_is_exclusive_only_once_every_shared_hold_is_dropped() {
        let t = tempfile::tempdir().unwrap();
        let first = SharedLayout::hold(t.path()).unwrap();
        let second = SharedLayout::hold(t.path()).unwrap();
        drop(first);
        assert!(ExclusiveLayout::try_hold(t.path()).unwrap().is_none());
        drop(second);
        assert!(ExclusiveLayout::try_hold(t.path()).unwrap().is_some());
    }
}
