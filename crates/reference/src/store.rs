//! The runners every test and fuzz run of a checkout shares: one directory under cargo's target
//! directory, where each model is built once for everything that decides its code
//!
//! Runners are built one at a time in one cargo target directory, so only the model recompiles.
//! A runner appears under its key by one rename, complete. The store keeps what was used lately
//! and removes the oldest runners beyond [`KEPT`] bytes

use std::{
    fs::{self, File, FileTimes},
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, SystemTime},
};

use color_eyre::eyre::{Result, WrapErr, ensure, eyre};
use sha2::{Digest, Sha256};

use crate::{
    config,
    rustc::{Runner, Source, cargo, host_dir},
    sources,
};

/// The bytes of runners the store keeps
const KEPT: u64 = 4 << 30;
/// How long after its last use a runner may still be running, so it is never removed
const RESTING: Duration = Duration::from_secs(3600);

/// The digest of the sources this build of the reference was made from
const SOURCES: &str = env!("WARPSPEC_RUNNER_SOURCES");

/// A runner from the store, and the entry that holds it
pub struct Stored {
    pub runner: Runner,
    pub key: String,
    pub dir: PathBuf,
    /// The store already held it, so nothing was built
    pub hit: bool,
}

pub struct Store {
    root: PathBuf,
}

impl Store {
    /// The store beside this executable's profile directory, which `cargo clean` removes
    pub fn of_checkout() -> Result<Self> {
        let exe = std::env::current_exe().wrap_err("find this executable")?;
        let target = exe
            .ancestors()
            .nth(2)
            .ok_or_else(|| eyre!("{} is in no target directory", exe.display()))?;
        Ok(Self::at(target.join("reference")))
    }

    pub fn at(root: PathBuf) -> Self {
        Self { root }
    }

    /// The runner of `source`, built unless the store already holds it
    pub fn runner(&self, source: &Source) -> Result<Stored> {
        let key = key(source)?;
        let runners = self.root.join("runners");
        let dir = runners.join(&key);
        let stored = |hit| Stored {
            runner: source.runner_at(dir.join(executable())),
            key: key.clone(),
            dir: dir.clone(),
            hit,
        };
        if used(&dir) {
            return Ok(stored(true));
        }
        fs::create_dir_all(&runners).wrap_err("create the runner store")?;
        let lock = fs::OpenOptions::new()
            .write(true)
            .create(true)
            .truncate(false)
            .open(self.root.join("build.lock"))
            .wrap_err("open the build lock")?;
        lock.lock().wrap_err("take the build lock")?;
        // another run may have built it while this one waited
        if used(&dir) {
            return Ok(stored(true));
        }
        let sources = sources::digest(&host_dir().join("../..")).wrap_err("read the sources")?;
        ensure!(
            sources == SOURCES,
            "the checkout's sources are not the ones this reference was built from; build it again"
        );
        trim(&runners, KEPT, SystemTime::now());
        let staged = tempfile::tempdir_in(&runners)?;
        source.build_into(&self.root.join("build"), |built| {
            fs::copy(built, staged.path().join(executable())).wrap_err("copy the runner")?;
            fs::rename(staged.path(), &dir).wrap_err("store the runner")
        })?;
        Ok(stored(false))
    }
}

pub fn executable() -> String {
    format!("runner{}", std::env::consts::EXE_SUFFIX)
}

/// Whether the store holds the runner in `dir`, which then counts as used now
fn used(dir: &Path) -> bool {
    let Ok(exe) = File::open(dir.join(executable())) else {
        return false;
    };
    // a runner whose time cannot be set is only removed sooner
    let _ = exe.set_times(
        FileTimes::new()
            .set_accessed(SystemTime::now())
            .set_modified(SystemTime::now()),
    );
    true
}

/// Everything that decides the runner built from `source`: its own code and model, the sources
/// it is built beside, the compiler, and cargo's configuration
fn key(source: &Source) -> Result<String> {
    let cmd = cargo();
    let rustc = Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
        .arg("-vV")
        .current_dir(host_dir())
        .output()
        .wrap_err("run rustc -vV")?;
    ensure!(
        rustc.status.success(),
        "rustc -vV failed ({})",
        rustc.status
    );
    let home = config::cargo_home();
    let settings = config::parts(&host_dir(), config::child_env(&cmd), home.as_deref());
    let mut hash = Sha256::new();
    for part in [source.label().as_bytes(), SOURCES.as_bytes(), &rustc.stdout]
        .into_iter()
        .chain(settings.iter().map(Vec::as_slice))
    {
        hash.update((part.len() as u64).to_le_bytes());
        hash.update(part);
    }
    Ok(format!("{:x}", hash.finalize()))
}

/// Removes the longest unused entries of `runners` until at most `keep` bytes are left, and no
/// entry used less than [`RESTING`] before `now`. What cannot be read or removed stays
fn trim(runners: &Path, keep: u64, now: SystemTime) {
    let Ok(entries) = fs::read_dir(runners) else {
        return;
    };
    let mut entries: Vec<_> = entries
        .filter_map(|entry| {
            let dir = entry.ok()?.path();
            // a staged directory a killed build left holds no runner yet, or a whole one
            let meta = fs::metadata(dir.join(executable()))
                .or_else(|_| fs::metadata(&dir))
                .ok()?;
            Some((meta.modified().ok()?, meta.len(), dir))
        })
        .collect();
    entries.sort();
    let mut held: u64 = entries.iter().map(|(_, bytes, _)| bytes).sum();
    for (used, bytes, dir) in entries {
        let rested = now.duration_since(used).is_ok_and(|idle| idle > RESTING);
        if held <= keep || !rested {
            return;
        }
        if fs::remove_dir_all(dir).is_ok() {
            held -= bytes;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_trim_removes_the_longest_unused_runners_alone() {
        let root = tempfile::tempdir().unwrap();
        let now = SystemTime::now();
        let add = |name: &str, minutes: u64| {
            let dir = root.path().join(name);
            fs::create_dir(&dir).unwrap();
            fs::write(dir.join(executable()), [0; 100]).unwrap();
            let used = now - Duration::from_secs(60 * minutes);
            File::options()
                .write(true)
                .open(dir.join(executable()))
                .unwrap()
                .set_modified(used)
                .unwrap();
        };
        let left = || {
            let mut left: Vec<_> = fs::read_dir(root.path())
                .unwrap()
                .map(|e| e.unwrap().file_name().into_string().unwrap())
                .collect();
            left.sort();
            left
        };
        add("a", 300);
        add("b", 200);
        add("c", 100);
        add("d", 10);
        trim(root.path(), 400, now);
        assert_eq!(left(), ["a", "b", "c", "d"]);
        trim(root.path(), 250, now);
        assert_eq!(left(), ["c", "d"]);
        // one used lately may still be running
        trim(root.path(), 0, now);
        assert_eq!(left(), ["d"]);
    }

    #[test]
    fn a_runner_in_the_store_counts_as_used_when_it_is_found() {
        let root = tempfile::tempdir().unwrap();
        assert!(!used(root.path()));
        let exe = root.path().join(executable());
        fs::write(&exe, "runner").unwrap();
        let old = SystemTime::now() - 2 * RESTING;
        File::options()
            .write(true)
            .open(&exe)
            .unwrap()
            .set_modified(old)
            .unwrap();
        assert!(used(root.path()));
        let now = fs::metadata(&exe).unwrap().modified().unwrap();
        assert!(now > old + RESTING);
    }
}
