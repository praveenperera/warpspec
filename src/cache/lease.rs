//! Who may read, publish, run and remove cache entries, each right held as a value
//!
//! - [`SharedLayout`]: entries may be read and staged, and nothing is removed meanwhile
//! - [`PublishPermit`]: one staged entry may be published, and nobody else publishes meanwhile
//! - [`ArtifactLease`]: one entry directory stays in place while a program in it runs, though
//!   the layout is free for others to trim
//! - [`ExclusiveLayout`]: entries may be removed, except a leased one

use super::entry::StagedEntry;
use color_eyre::eyre::{Result, eyre};
use std::{
    io,
    marker::PhantomData,
    path::{Path, PathBuf},
};
use warpspec_cachefile::{CacheDir, ExclusiveLock, SharedLock};

const LAYOUT: &str = "v1";
const LAYOUT_LOCK: &str = "cache.lock";
const PUBLISH_LOCK: &str = "publish.lock";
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
    pub(crate) fn publish_permit(&self) -> Result<PublishPermit<'_>> {
        Ok(PublishPermit {
            _hold: CacheDir::under(&self.root, LAYOUT).lock_exclusive(PUBLISH_LOCK)?,
            _layout: PhantomData,
        })
    }
}

/// The right to publish one entry, consumed by doing so. Dropped unused, on a failed compile or
/// a lost race, it publishes nothing and lets the next writer in
#[must_use = "a permit publishes nothing until it is spent"]
pub(crate) struct PublishPermit<'l> {
    _hold: ExclusiveLock,
    _layout: PhantomData<&'l SharedLayout>,
}

/// How much of a staged entry a publication made visible
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Published {
    Whole,
    /// The code image alone, which every reader checks without its metadata
    ImageOnly,
}

impl PublishPermit<'_> {
    pub(crate) fn publish(self, entry: StagedEntry) -> io::Result<Published> {
        entry.commit()
    }
}

/// A hold on one entry directory, kept while a program in it runs. Eviction skips the entry
/// until every lease on it is dropped
pub(crate) struct ArtifactLease {
    _hold: SharedLock,
}

impl ArtifactLease {
    /// Leases `entry`, a complete one seen under `layout`: the layout hold keeps eviction from
    /// removing the entry between that look and the lease, and may be dropped after
    pub(crate) fn take(_layout: &SharedLayout, entry: &CacheDir) -> Result<Self> {
        Ok(Self {
            _hold: entry.lock_shared(LEASE)?,
        })
    }

    /// Whether anyone leases `entry`
    pub(super) fn is_held(entry: &CacheDir) -> io::Result<bool> {
        entry.is_locked(LEASE)
    }
}

/// The only hold on the cache layout: nobody reads or writes entries until it is dropped, so a
/// staged file found under it was abandoned
pub(crate) struct ExclusiveLayout {
    _hold: ExclusiveLock,
}

impl ExclusiveLayout {
    /// Fails rather than wait when any check holds the layout
    pub(crate) fn try_hold(root: &Path) -> Result<Self> {
        let hold = CacheDir::under(root, LAYOUT)
            .try_lock_exclusive(LAYOUT_LOCK)?
            .ok_or_else(|| eyre!("the cache {} is in use", root.display()))?;
        Ok(Self { _hold: hold })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cache::{entry::EntryFile, key::Key};

    fn staged(layout: &SharedLayout, key: &Key) -> StagedEntry {
        StagedEntry::Warm(EntryFile::Warm.stage(layout, key, b"entry").unwrap())
    }

    #[test]
    fn a_dropped_permit_publishes_nothing_and_lets_the_next_writer_in() {
        let t = tempfile::tempdir().unwrap();
        let key = Key::parse(&"a".repeat(64)).unwrap();
        let layout = SharedLayout::hold(t.path()).unwrap();
        let warm = t.path().join("v1/warm");

        let permit = layout.publish_permit().unwrap();
        let entry = staged(&layout, &key);
        assert!(EntryFile::Warm.read(t.path(), &key).is_err());
        drop((permit, entry));
        assert_eq!(std::fs::read_dir(&warm).unwrap().count(), 0);

        let permit = layout.publish_permit().unwrap();
        let published = permit.publish(staged(&layout, &key)).unwrap();
        assert_eq!(published, Published::Whole);
        assert_eq!(EntryFile::Warm.read(t.path(), &key).unwrap(), b"entry");
        assert_eq!(std::fs::read_dir(&warm).unwrap().count(), 1);
    }

    #[test]
    fn the_layout_is_exclusive_only_once_every_shared_hold_is_dropped() {
        let t = tempfile::tempdir().unwrap();
        let first = SharedLayout::hold(t.path()).unwrap();
        let second = SharedLayout::hold(t.path()).unwrap();
        drop(first);
        let busy = ExclusiveLayout::try_hold(t.path()).err().unwrap();
        assert_eq!(
            busy.to_string(),
            format!("the cache {} is in use", t.path().display())
        );
        drop(second);
        assert!(ExclusiveLayout::try_hold(t.path()).is_ok());
    }

    #[test]
    fn a_lease_outlives_the_layout_hold_it_was_taken_under() {
        let t = tempfile::tempdir().unwrap();
        let entry = CacheDir::under(t.path(), "v1/models/entry");
        assert!(!ArtifactLease::is_held(&entry).unwrap());
        assert!(!entry.path().exists());

        let layout = SharedLayout::hold(t.path()).unwrap();
        let lease = ArtifactLease::take(&layout, &entry).unwrap();
        drop(layout);
        let _exclusive = ExclusiveLayout::try_hold(t.path()).unwrap();
        assert!(ArtifactLease::is_held(&entry).unwrap());
        drop(lease);
        assert!(!ArtifactLease::is_held(&entry).unwrap());
    }
}
