//! Rustc runners: the shared directory they are built in, their cache entries, and the handle a
//! check runs one through

use super::{
    Store,
    entry::{EntryTree, MarkedDir},
    key::Key,
    lease::{ArtifactLease, RunnerFiles, SharedLayout},
    lookup::{CodeUse, Keyed},
    policy::Limits,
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
    /// Creates and marks the directory `own` belongs in, or confirms that the one there carries
    /// its marker. The caller holds the lock that keeps others from claiming it at once
    fn open(MarkedDir { dir, marker }: &'d MarkedDir) -> Result<Self> {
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
enum EntryState<'e> {
    Absent,
    /// Marked as this key's, with a stamp naming exactly the runner's bytes
    Complete(CompleteRunner<'e>),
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
    own: MarkedDir,
}

/// An entry found or published whole while the layout is held. Only this is run or leased
pub(super) struct CompleteRunner<'e> {
    entry: &'e RunnerEntry<'e>,
}

impl CompleteRunner<'_> {
    pub(super) fn layout(&self) -> &SharedLayout {
        self.entry.layout
    }

    pub(super) fn dir(&self) -> &CacheDir {
        &self.entry.own.dir
    }

    fn executable(&self) -> PathBuf {
        self.dir().path().join(executable_name())
    }

    /// Marks the runner as used
    fn touch(&self) {
        if let Ok(exe) = self.dir().open_regular(executable_name()) {
            touch_if_stale(&exe);
        }
    }
}

impl<'a> RunnerEntry<'a> {
    fn of(layout: &'a SharedLayout, key: &'a Key, label: &'a str) -> Self {
        Self {
            layout,
            key,
            label,
            own: EntryTree::Runner.entry(layout.root(), &key.to_string()),
        }
    }

    fn state(&self) -> Result<EntryState<'_>> {
        match self.own.dir.probe()? {
            ExistingDir::Absent => return Ok(EntryState::Absent),
            ExistingDir::Foreign => return Ok(EntryState::Foreign),
            ExistingDir::Real => {}
        }
        Ok(if !self.own.marker.marks(&self.own.dir) {
            EntryState::Foreign
        } else if self.is_stamped() {
            EntryState::Complete(CompleteRunner { entry: self })
        } else {
            EntryState::Incomplete
        })
    }

    fn is_stamped(&self) -> bool {
        let read = |name: &str| {
            let mut bytes = vec![];
            self.own
                .dir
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

    /// Publishes the runner cargo wrote at `built`, claiming the directory only now, so a
    /// failed build leaves no entry. The caller holds the build lock
    fn publish(&self, built: &Path) -> Result<CompleteRunner<'_>> {
        let bytes = std::fs::read(built).wrap_err("read the built runner")?;
        let like = std::fs::metadata(built).wrap_err("read the built runner")?;
        let claimed = ClaimedDir::open(&self.own)?;
        let dir = &self.own.dir;
        let files = RunnerFiles {
            exe: dir.stage_like(executable_name(), &bytes, &like)?,
            stamp: dir.stage(RUNNER_STAMP, self.stamp(&bytes).as_bytes())?,
        };
        self.layout
            .publish_permit()?
            .stage_runner(files)
            .publish()?;
        claimed.keep();
        Ok(CompleteRunner { entry: self })
    }
}

impl Keyed<'_> {
    /// The runner of `source`, from the cache or built under the cache's shared target
    /// directory and kept in the entry. The entry is leased until the runner is dropped, so no
    /// trim removes it while it runs
    pub(crate) fn runner(&self, source: &Source) -> Result<HeldRunner> {
        let store = self.store;
        let layout = SharedLayout::hold(&store.root)?;
        let entry = RunnerEntry::of(&layout, &self.runner_key, source.label());
        if let EntryState::Complete(found) = entry.state()? {
            found.touch();
            return HeldRunner::reused(source, &found);
        }
        let work = RunnerDir::open(Some(store))?;
        // every check building this key shares the build lock, which spans looking at the entry,
        // building and publishing, so a check that lost the race reuses the winner's runner
        // rather than replace it under a running check
        let built = source.build_or_reuse(
            work.path(),
            || match entry.state()? {
                EntryState::Complete(found) => Ok(Some(found)),
                EntryState::Absent | EntryState::Incomplete => Ok(None),
                EntryState::Foreign => Err(eyre!(foreign(&entry.own.dir))),
            },
            |built, _| entry.publish(built),
        )?;
        match built {
            Built::Reused(found) => HeldRunner::reused(source, &found),
            Built::Compiled(made) => HeldRunner::written(source, &made, store.limits),
        }
    }
}

/// A rustc runner a check runs from the cache, which leases the runner's entry until dropped
/// and then trims the cache when the check wrote it
pub(crate) struct HeldRunner {
    pub(crate) runner: rustc::Runner,
    pub(crate) code: CodeUse,
    hold: RunnerHold,
}

enum RunnerHold {
    Reused(ArtifactLease),
    /// This check wrote the entry, so it trims the cache to these limits once it is done
    Written(ArtifactLease, Limits),
    Released,
}

impl HeldRunner {
    fn reused(source: &Source, runner: &CompleteRunner<'_>) -> Result<Self> {
        let hold = RunnerHold::Reused(ArtifactLease::take(runner)?);
        Ok(Self::of(source, runner, true, hold))
    }

    fn written(source: &Source, runner: &CompleteRunner<'_>, limits: Limits) -> Result<Self> {
        let hold = RunnerHold::Written(ArtifactLease::take(runner)?, limits);
        Ok(Self::of(source, runner, false, hold))
    }

    fn of(source: &Source, runner: &CompleteRunner<'_>, hit: bool, hold: RunnerHold) -> Self {
        Self {
            runner: source.runner_at(runner.executable()),
            code: CodeUse {
                key: runner.entry.key.clone(),
                hit,
                dir: runner.dir().path(),
            },
            hold,
        }
    }
}

impl Drop for HeldRunner {
    fn drop(&mut self) {
        match std::mem::replace(&mut self.hold, RunnerHold::Released) {
            RunnerHold::Written(lease, limits) => limits.trim(lease.release()),
            RunnerHold::Reused(lease) => drop(lease),
            RunnerHold::Released => {}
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
        let own = EntryTree::Target.entry(layout.root(), Tree::hash());
        {
            // creating the directory and marking it is one step to every other check, so none
            // finds it created but not yet marked and refuses it as not warpspec's
            let _creating = layout.creating_target()?;
            ClaimedDir::open(&own)?.keep();
        }
        Ok(Self::Managed {
            path: own.dir.path(),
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
    fn publish<'e>(entry: &'e RunnerEntry<'_>, bytes: &[u8]) -> Result<CompleteRunner<'e>> {
        let built = entry.layout.root().join("built");
        std::fs::write(&built, bytes).unwrap();
        entry.publish(&built)
    }

    fn state(entry: &RunnerEntry<'_>) -> &'static str {
        match entry.state().unwrap() {
            EntryState::Absent => "absent",
            EntryState::Complete(_) => "complete",
            EntryState::Incomplete => "incomplete",
            EntryState::Foreign => "foreign",
        }
    }

    #[test]
    fn a_runner_is_complete_only_while_its_stamp_names_its_bytes() {
        let t = tempfile::tempdir().unwrap();
        let key = key();
        let layout = SharedLayout::hold(t.path()).unwrap();
        let entry = RunnerEntry::of(&layout, &key, "A:1");
        assert_eq!(state(&entry), "absent");
        assert!(!entry.own.dir.path().exists());

        let exe = publish(&entry, b"runner").unwrap().executable();
        assert_eq!(state(&entry), "complete");
        assert_eq!(std::fs::read(&exe).unwrap(), b"runner");
        // the same bytes under another model's label are another runner
        assert_eq!(state(&RunnerEntry::of(&layout, &key, "B:1")), "incomplete");

        std::fs::write(&exe, b"runne").unwrap();
        assert_eq!(state(&entry), "incomplete");
        publish(&entry, b"runner").unwrap();
        assert_eq!(state(&entry), "complete");
        std::fs::remove_file(entry.own.dir.path().join(RUNNER_STAMP)).unwrap();
        assert_eq!(state(&entry), "incomplete");
    }

    #[test]
    fn a_failed_publication_leaves_no_entry_and_never_takes_a_foreign_directory() {
        let t = tempfile::tempdir().unwrap();
        let key = key();
        let layout = SharedLayout::hold(t.path()).unwrap();
        let entry = RunnerEntry::of(&layout, &key, "A:1");
        assert!(entry.publish(&t.path().join("missing")).is_err());
        assert_eq!(state(&entry), "absent");

        let claimed = ClaimedDir::open(&entry.own).unwrap();
        assert_eq!(state(&entry), "incomplete");
        drop(claimed);
        assert_eq!(state(&entry), "absent");

        let dir = entry.own.dir.path();
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join("notes"), "mine").unwrap();
        assert_eq!(state(&entry), "foreign");
        let refused = publish(&entry, b"runner").err().unwrap();
        assert_eq!(refused.to_string(), foreign(&entry.own.dir));
        let kept: Vec<_> = std::fs::read_dir(&dir)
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
        let state_of = |key: &Key, label: &str| state(&RunnerEntry::of(&hold(), key, label));
        let lease = {
            let layout = hold();
            publish(&RunnerEntry::of(&layout, &unused, "B:1"), b"free").unwrap();
            let entry = RunnerEntry::of(&layout, &used, "A:1");
            ArtifactLease::take(&publish(&entry, b"leased").unwrap()).unwrap()
        };
        let clean = |removal: Removal<'_>| {
            let trimmed = eviction::trim(eviction::scan(root).unwrap(), Limit::Clean, removal);
            assert!(trimmed.failed.is_empty());
            (trimmed.removed.len(), trimmed.leased)
        };
        // the lease outlives the layout hold it was taken under, which others may then take
        let clean_alone = || {
            clean(Removal::Under(
                &ExclusiveLayout::try_hold(root).unwrap().unwrap(),
            ))
        };

        assert_eq!(clean(Removal::DryRun), (1, 1));
        assert_eq!(state_of(&unused, "B:1"), "complete");

        assert_eq!(clean_alone(), (1, 1));
        assert_eq!(state_of(&used, "A:1"), "complete");
        assert_eq!(state_of(&unused, "B:1"), "absent");

        assert_eq!(lease.release().root(), root);
        assert_eq!(clean_alone(), (1, 0));
        assert_eq!(state_of(&used, "A:1"), "absent");
    }
}
