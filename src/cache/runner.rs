//! Rustc runners: the shared directory they are built in, their cache entries, and the handle a
//! check runs one through

use super::{
    Store,
    entry::{Marker, StagedEntry},
    key::Key,
    lease::{ArtifactLease, SharedLayout},
    lookup::{CodeUse, Keyed},
};
use crate::runner::{
    runtime::Tree,
    rustc::{self, Built, Source},
};
use color_eyre::eyre::{Result, WrapErr, ensure, eyre};
use sha2::{Digest, Sha256};
use std::{
    io::Read,
    path::{Path, PathBuf},
};
use warpspec_cachefile::{CacheDir, ExistingDir, Replace, touch_if_stale};

/// What a complete runner entry holds beside its runner: its key, its model's label and the
/// runner's bytes, hashed, so a runner cut short, damaged or built from other code is built
/// again rather than run
const RUNNER_STAMP: &str = ".warpspec-runner";

fn executable_name() -> String {
    format!("runner{}", std::env::consts::EXE_SUFFIX)
}

fn foreign(dir: &CacheDir) -> String {
    format!(
        "{} is not a warpspec runner directory",
        dir.path().display()
    )
}

/// An entry directory whose marker proves it is warpspec's. A new one is removed again when it
/// is dropped before [`Self::keep`], so a failed write leaves no entry behind
struct ClaimedDir<'d> {
    dir: &'d CacheDir,
    abandoned: bool,
}

impl<'d> ClaimedDir<'d> {
    /// Creates and marks `dir`, or confirms that the one there carries `marker`. The caller
    /// holds the lock that keeps others from claiming it at once
    fn open(dir: &'d CacheDir, marker: &Marker) -> Result<Self> {
        let claimed = Self {
            dir,
            abandoned: dir.create_dir()?,
        };
        if claimed.abandoned {
            dir.write_atomic(marker.file, marker.text.as_bytes(), Replace::Any)?;
        } else {
            ensure!(marker.marks(dir), foreign(dir));
        }
        Ok(claimed)
    }

    fn keep(mut self) {
        self.abandoned = false;
    }
}

impl Drop for ClaimedDir<'_> {
    fn drop(&mut self) {
        if self.abandoned {
            let _ = std::fs::remove_dir_all(self.dir.path());
        }
    }
}

/// What stands where a runner's entry belongs
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum EntryState {
    Absent,
    /// Marked as this key's, with a stamp naming exactly the runner's bytes
    Complete,
    /// Marked as this key's, but the runner is missing, cut short or damaged
    Incomplete,
    /// Not a directory warpspec marked for this key
    Foreign,
}

/// The entry of one model's runner under `v1/models`. It borrows the layout hold, so what
/// [`Self::state`] found still stands when the entry is published or leased
struct RunnerEntry<'a> {
    layout: &'a SharedLayout,
    key: &'a Key,
    label: &'a str,
    dir: CacheDir,
    marker: Marker,
}

impl<'a> RunnerEntry<'a> {
    fn of(layout: &'a SharedLayout, key: &'a Key, label: &'a str) -> Self {
        let name = key.to_string();
        Self {
            layout,
            key,
            label,
            dir: CacheDir::under(layout.root(), Path::new("v1/models").join(&name)),
            marker: Marker::model(&name),
        }
    }

    fn executable(&self) -> PathBuf {
        self.dir.path().join(executable_name())
    }

    fn state(&self) -> Result<EntryState> {
        match self.dir.probe()? {
            ExistingDir::Absent => return Ok(EntryState::Absent),
            ExistingDir::Foreign => return Ok(EntryState::Foreign),
            ExistingDir::Real => {}
        }
        Ok(if !self.marker.marks(&self.dir) {
            EntryState::Foreign
        } else if self.is_stamped() {
            EntryState::Complete
        } else {
            EntryState::Incomplete
        })
    }

    fn is_stamped(&self) -> bool {
        let read = |name: &str| {
            let mut bytes = vec![];
            self.dir
                .open_regular(name)
                .and_then(|mut file| file.read_to_end(&mut bytes))
                .ok()
                .map(|_| bytes)
        };
        let Some((stamp, exe)) = read(RUNNER_STAMP).zip(read(&executable_name())) else {
            return false;
        };
        stamp == self.stamp(&exe).as_bytes()
    }

    fn stamp(&self, exe: &[u8]) -> String {
        let mut hash = Sha256::new();
        for part in [self.key.bytes(), self.label.as_bytes(), exe] {
            hash.update((part.len() as u64).to_le_bytes());
            hash.update(part);
        }
        format!("warpspec-runner\n{:x}\n", hash.finalize())
    }

    fn touch(&self) {
        if let Ok(exe) = self.dir.open_regular(executable_name()) {
            touch_if_stale(&exe);
        }
    }

    /// Publishes the runner cargo wrote at `built`, claiming the directory only now, so a
    /// failed build leaves no entry. The caller holds the build lock
    fn publish(&self, built: &Path) -> Result<()> {
        let bytes = std::fs::read(built).wrap_err("read the built runner")?;
        let like = std::fs::metadata(built).wrap_err("read the built runner")?;
        let claimed = ClaimedDir::open(&self.dir, &self.marker)?;
        let entry = StagedEntry::Runner {
            exe: self.dir.stage_like(executable_name(), &bytes, &like)?,
            stamp: self
                .dir
                .stage(RUNNER_STAMP, self.stamp(&bytes).as_bytes())?,
        };
        self.layout.publish_permit()?.publish(entry)?;
        claimed.keep();
        Ok(())
    }

    fn lease(&self) -> Result<ArtifactLease> {
        ArtifactLease::take(self.layout, &self.dir)
    }

    fn code(&self, hit: bool) -> CodeUse {
        CodeUse {
            key: self.key.clone(),
            hit,
            dir: self.dir.path(),
        }
    }
}

impl Keyed<'_> {
    /// The runner of `source`, from the cache or built under the cache's shared target
    /// directory and kept in the entry. The entry is leased until the runner is dropped, so no
    /// trim removes it while it runs
    pub(crate) fn runner(&self, source: &Source) -> Result<HeldRunner<'_>> {
        let store = self.store;
        let layout = SharedLayout::hold(&store.root)?;
        let entry = RunnerEntry::of(&layout, &self.runner_key, source.label());
        if entry.state()? == EntryState::Complete {
            entry.touch();
            return Ok(HeldRunner {
                runner: source.runner_at(entry.executable()),
                code: entry.code(true),
                written: None,
                lease: Some(entry.lease()?),
            });
        }
        let work = RunnerDir::open(Some(store))?;
        // every check building this key shares the build lock, which spans looking at the entry,
        // building and publishing, so a check that lost the race reuses the winner's runner
        // rather than replace it under a running check
        let built = source.build_or_reuse(
            work.path(),
            || match entry.state()? {
                EntryState::Complete => Ok(Some(entry.executable())),
                EntryState::Absent | EntryState::Incomplete => Ok(None),
                EntryState::Foreign => Err(eyre!(foreign(&entry.dir))),
            },
            |built, _| {
                entry.publish(built)?;
                Ok(entry.executable())
            },
        )?;
        let (runner, hit) = match built {
            Built::Reused(runner) => (runner, true),
            Built::Compiled(runner) => (runner, false),
        };
        Ok(HeldRunner {
            runner,
            code: entry.code(hit),
            written: (!hit).then_some(store),
            lease: Some(entry.lease()?),
        })
    }
}

/// A rustc runner a check runs from the cache, which leases the runner's entry until dropped
/// and then trims the cache when the check wrote it
pub(crate) struct HeldRunner<'s> {
    pub(crate) runner: rustc::Runner,
    pub(crate) code: CodeUse,
    /// The store to trim once the runner is done, when this check wrote it
    written: Option<&'s Store>,
    lease: Option<ArtifactLease>,
}

impl Drop for HeldRunner<'_> {
    fn drop(&mut self) {
        // a trim skips a leased entry, so it must see this one released
        drop(self.lease.take());
        if let Some(store) = self.written {
            store.limits.trim(&store.root);
        }
    }
}

/// Keep cleanup out of a running build, or own its temporary directory until exit
pub(crate) enum RunnerDir {
    Managed {
        path: PathBuf,
        _layout: SharedLayout,
    },
    Temporary(tempfile::TempDir),
}

impl RunnerDir {
    /// The shared build directory of `store`, or a temporary one when there is no store or
    /// it keeps no runners ([`Store::keeps_runners`])
    pub(crate) fn open(store: Option<&Store>) -> Result<Self> {
        let Some(store) = store.filter(|s| s.keeps_runners()) else {
            return Ok(Self::Temporary(tempfile::tempdir()?));
        };
        let layout = SharedLayout::hold(&store.root)?;
        let name = Tree::hash();
        let dir = CacheDir::under(&store.root, Path::new("v1/targets").join(name));
        // creating the directory and marking it is one step to every other check, so none
        // finds it created but not yet marked and refuses it as not warpspec's
        let _creating = CacheDir::under(&store.root, "v1").lock_exclusive("targets.lock")?;
        ClaimedDir::open(&dir, &Marker::target(name))?.keep();
        Ok(Self::Managed {
            path: dir.path(),
            _layout: layout,
        })
    }

    pub(crate) fn path(&self) -> &Path {
        match self {
            Self::Managed { path, .. } => path,
            Self::Temporary(dir) => dir.path(),
        }
    }

    /// Builds `source` in a runner directory for `store` and copies the executable into a
    /// private scratch directory so no concurrent build can remove or replace it while it runs
    pub(crate) fn build_scratch(store: Option<&Store>, source: &Source) -> Result<ScratchRunner> {
        let work = Self::open(store)?;
        let scratch = tempfile::tempdir()?;
        let runner = source.build_into(work.path(), |built, _| {
            let exe = scratch.path().join(executable_name());
            std::fs::copy(built, &exe)?;
            Ok(exe)
        })?;
        Ok(ScratchRunner {
            runner,
            _scratch: scratch,
        })
    }
}

/// An uncached rustc runner kept in a private temporary directory until dropped
pub(crate) struct ScratchRunner {
    pub(crate) runner: rustc::Runner,
    _scratch: tempfile::TempDir,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cache::{
        eviction::{self, Limit, Removal},
        lease::ExclusiveLayout,
    };

    fn key() -> Key {
        Key::parse(&"a".repeat(64)).unwrap()
    }

    /// Publishes `bytes` as the built runner of `entry`
    fn publish(entry: &RunnerEntry<'_>, bytes: &[u8]) -> Result<()> {
        let built = entry.layout.root().join("built");
        std::fs::write(&built, bytes).unwrap();
        entry.publish(&built)
    }

    #[test]
    fn a_runner_is_complete_only_while_its_stamp_names_its_bytes() {
        let t = tempfile::tempdir().unwrap();
        let key = key();
        let layout = SharedLayout::hold(t.path()).unwrap();
        let entry = RunnerEntry::of(&layout, &key, "A:1");
        assert_eq!(entry.state().unwrap(), EntryState::Absent);
        assert!(!entry.dir.path().exists());

        publish(&entry, b"runner").unwrap();
        assert_eq!(entry.state().unwrap(), EntryState::Complete);
        assert_eq!(std::fs::read(entry.executable()).unwrap(), b"runner");
        // the same bytes under another model's label are another runner
        let other = RunnerEntry::of(&layout, &key, "B:1");
        assert_eq!(other.state().unwrap(), EntryState::Incomplete);

        std::fs::write(entry.executable(), b"runne").unwrap();
        assert_eq!(entry.state().unwrap(), EntryState::Incomplete);
        publish(&entry, b"runner").unwrap();
        assert_eq!(entry.state().unwrap(), EntryState::Complete);
        std::fs::remove_file(entry.dir.path().join(RUNNER_STAMP)).unwrap();
        assert_eq!(entry.state().unwrap(), EntryState::Incomplete);
    }

    #[test]
    fn a_failed_publication_leaves_no_entry_and_never_takes_a_foreign_directory() {
        let t = tempfile::tempdir().unwrap();
        let key = key();
        let layout = SharedLayout::hold(t.path()).unwrap();
        let entry = RunnerEntry::of(&layout, &key, "A:1");
        assert!(entry.publish(&t.path().join("missing")).is_err());
        assert_eq!(entry.state().unwrap(), EntryState::Absent);

        let claimed = ClaimedDir::open(&entry.dir, &entry.marker).unwrap();
        assert_eq!(entry.state().unwrap(), EntryState::Incomplete);
        drop(claimed);
        assert_eq!(entry.state().unwrap(), EntryState::Absent);

        std::fs::create_dir_all(entry.dir.path()).unwrap();
        std::fs::write(entry.dir.path().join("notes"), "mine").unwrap();
        assert_eq!(entry.state().unwrap(), EntryState::Foreign);
        let refused = publish(&entry, b"runner").unwrap_err();
        assert_eq!(refused.to_string(), foreign(&entry.dir));
        let kept: Vec<_> = std::fs::read_dir(entry.dir.path())
            .unwrap()
            .map(|e| e.unwrap().file_name())
            .collect();
        assert_eq!(kept, ["notes"]);
    }

    #[test]
    fn eviction_skips_a_leased_runner_and_reclaims_it_once_released() {
        let t = tempfile::tempdir().unwrap();
        let root = t.path();
        let (used, unused) = (key(), Key::parse(&"b".repeat(64)).unwrap());
        let hold = || SharedLayout::hold(root).unwrap();
        let state = |key: &Key, label: &str| RunnerEntry::of(&hold(), key, label).state().unwrap();
        let lease = {
            let layout = hold();
            publish(&RunnerEntry::of(&layout, &unused, "B:1"), b"free").unwrap();
            let leased = RunnerEntry::of(&layout, &used, "A:1");
            publish(&leased, b"leased").unwrap();
            leased.lease().unwrap()
        };
        let clean = |removal: Removal<'_>| {
            let trimmed =
                eviction::trim(eviction::scan(root).unwrap(), Limit::Clean, removal).unwrap();
            (trimmed.entries, trimmed.leased)
        };
        let clean_alone = || clean(Removal::Under(&ExclusiveLayout::try_hold(root).unwrap()));

        assert_eq!(clean(Removal::DryRun), (1, 1));
        assert_eq!(state(&unused, "B:1"), EntryState::Complete);

        assert_eq!(clean_alone(), (1, 1));
        assert_eq!(state(&used, "A:1"), EntryState::Complete);
        assert_eq!(state(&unused, "B:1"), EntryState::Absent);

        drop(lease);
        assert_eq!(clean_alone(), (1, 0));
        assert_eq!(state(&used, "A:1"), EntryState::Absent);
    }
}
