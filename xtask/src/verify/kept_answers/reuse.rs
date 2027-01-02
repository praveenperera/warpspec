//! Work one job did that another may rely on: a build of the checked commit, and a pass of the
//! previous release's own run
//!
//! Each is accepted for what it holds, never for its name or its age alone

use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

use color_eyre::eyre::{Report, Result, WrapErr, ensure, eyre};
use serde::{Deserialize, Serialize};

use super::gpu::GpuBackend;
use super::judge::Shards;
use super::record::{Record, Scope, sha256};
use crate::util;
use crate::verify::release_record::collect::git;
use crate::verify::release_record::{CommitSha, Sha256Digest};

const BINARY: &str = "warpspec";
const BUILT: &str = "built.json";

/// What `build` says of the binary beside it
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Built {
    commit: CommitSha,
    binary_sha256: Sha256Digest,
}

/// Copies `bin`, just built from `commit`, to `dir` with what proves it
pub(super) fn save(bin: &Path, commit: CommitSha, dir: &Path) -> Result<()> {
    fs::create_dir_all(dir)?;
    let built = Built {
        commit,
        binary_sha256: digest(bin)?,
    };
    fs::copy(bin, dir.join(BINARY)).wrap_err_with(|| format!("copying {}", bin.display()))?;
    write(&dir.join(BUILT), &built)
}

/// The absolute path of the binary `save` put in `dir`, if it is that one and a build of `commit`
///
/// A check runs it in the directory of each spec
pub(super) fn saved(dir: &Path, commit: &CommitSha) -> Result<PathBuf> {
    let built: Built = read(&dir.join(BUILT))?;
    ensure!(
        built.commit == *commit,
        "the build in {} is of {}, not {commit}",
        dir.display(),
        built.commit
    );
    // each run starts it in a directory of its own
    let bin = util::absolute(&dir.join(BINARY))?;
    ensure!(
        digest(&bin)? == built.binary_sha256,
        "{} is not the binary that was built",
        bin.display()
    );
    runnable(&bin)?;
    Ok(bin)
}

/// Artifacts lose the permission to run
#[cfg(unix)]
fn runnable(bin: &Path) -> Result<()> {
    use std::os::unix::fs::PermissionsExt as _;
    Ok(fs::set_permissions(bin, fs::Permissions::from_mode(0o755))?)
}

#[cfg(not(unix))]
fn runnable(_bin: &Path) -> Result<()> {
    Ok(())
}

/// Everything `baseline` reads
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Inputs {
    /// Every row and every model only a GPU is asked about, with the digests of the files it loads.
    /// `Record::load` has compared a row's with the files
    pub record: Sha256Digest,
    /// The previous release's archive
    pub release: Sha256Digest,
    /// The GPU that the release's program for this machine is for
    pub gpu: GpuBackend,
    /// Git's trees of xtask and the crates it is built from
    pub verifier: Vec<String>,
}

impl Inputs {
    pub fn of(root: &Path, record: &Record) -> Result<Self> {
        let lock = root.join("xtask/Cargo.lock");
        let crates = local_crates(&fs::read_to_string(&lock)?)
            .wrap_err_with(|| format!("reading {}", lock.display()))?;
        let verifier = (crates.iter())
            .map(|dir| {
                let tree = git(root, &["rev-parse", &format!("HEAD:{dir}")])?;
                Ok(format!("{dir} {}", tree.trim()))
            })
            .collect::<Result<_>>()?;
        Ok(Self {
            record: record.digest()?,
            release: record.panel.baseline.archive_sha256.clone(),
            gpu: GpuBackend::HOST,
            verifier,
        })
    }

    /// The parts of `now` that are not these
    fn changed(&self, now: &Self) -> Vec<String> {
        let Self {
            record,
            release,
            gpu,
            verifier,
        } = self;
        let mut changed = Vec::new();
        if *record != now.record {
            changed.push("the record or a model it names".to_owned());
        }
        if *release != now.release {
            changed.push("the previous release's archive".to_owned());
        }
        if *gpu != now.gpu {
            changed.push("the GPU its program is for".to_owned());
        }
        let sources = (now.verifier.iter().filter(|tree| !verifier.contains(tree)))
            .chain(verifier.iter().filter(|tree| !now.verifier.contains(tree)))
            .filter_map(|tree| tree.split(' ').next());
        for dir in sources {
            if !changed.iter().any(|name| name == dir) {
                changed.push(dir.to_owned());
            }
        }
        changed
    }
}

/// The directories of the packages a lock file takes from this repository
pub(super) fn local_crates(lock: &str) -> Result<Vec<String>> {
    #[derive(Deserialize)]
    struct Lock {
        package: Vec<Package>,
    }
    #[derive(Deserialize)]
    struct Package {
        name: String,
        source: Option<String>,
    }
    let lock: Lock = toml::from_str(lock)?;
    (lock.package.into_iter())
        .filter(|package| package.source.is_none())
        .map(
            |Package { name, .. }| match name.strip_prefix("warpspec-") {
                Some(part) => Ok(format!("crates/{part}")),
                None if name == "xtask" => Ok(name),
                None => Err(eyre!("no directory is known for package {name}")),
            },
        )
        .collect()
}

/// A time in seconds since 1970
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub(super) struct Seconds(pub u64);

impl Seconds {
    pub fn now() -> Result<Self> {
        let since = std::time::SystemTime::UNIX_EPOCH.elapsed()?;
        Ok(Self(since.as_secs()))
    }
}

/// How long a pass counts
const A_WEEK: u64 = 7 * 24 * 60 * 60;

/// A `baseline` that found nothing wrong
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Passed {
    pub commit: CommitSha,
    pub scope: Scope,
    pub shard: Shards,
    pub at: Seconds,
    pub inputs: Inputs,
}

/// Why `baseline` must run
#[derive(Debug, PartialEq, Eq)]
pub(super) enum MustRun {
    Asked,
    /// No pass is saved, or nobody can read it
    NoPass(String),
    OtherPart {
        scope: Scope,
        shard: Shards,
    },
    Old,
    Changed(Vec<String>),
}

impl fmt::Display for MustRun {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Asked => f.write_str("--always asks for it"),
            Self::NoPass(why) => write!(f, "no earlier pass can be compared: {why}"),
            Self::OtherPart { scope, shard } => {
                write!(f, "the last pass was part {shard} of --scope {scope}")
            }
            Self::Old => f.write_str("the last pass is over a week old"),
            Self::Changed(what) => write!(f, "changed since the last pass: {}", what.join(", ")),
        }
    }
}

impl Passed {
    pub fn read(path: &Path) -> Result<Self, MustRun> {
        read(path).map_err(|e: Report| MustRun::NoPass(format!("{e:#}")))
    }

    pub fn save(&self, path: &Path) -> Result<()> {
        write(path, self)
    }

    /// Whether this pass shows what `wanted` would, if it passed now
    pub fn stands_for(&self, wanted: &Self) -> Result<(), MustRun> {
        let covers = match (self.scope, wanted.scope) {
            (Scope::Full | Scope::Release, _)
            | (Scope::Engines, Scope::Engines | Scope::Gpu)
            | (Scope::Gpu, Scope::Gpu) => true,
            (Scope::Engines, Scope::Full | Scope::Release)
            | (Scope::Gpu, Scope::Engines | Scope::Full | Scope::Release) => false,
        };
        if !covers || self.shard != wanted.shard {
            return Err(MustRun::OtherPart {
                scope: self.scope,
                shard: self.shard,
            });
        }
        let age = wanted.at.0.checked_sub(self.at.0);
        if age.is_none_or(|age| age >= A_WEEK) {
            return Err(MustRun::Old);
        }
        match self.inputs.changed(&wanted.inputs) {
            changed if changed.is_empty() => Ok(()),
            changed => Err(MustRun::Changed(changed)),
        }
    }
}

fn digest(path: &Path) -> Result<Sha256Digest> {
    let bytes = fs::read(path).wrap_err_with(|| format!("reading {}", path.display()))?;
    Ok(sha256(&bytes))
}

fn read<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T> {
    let text = fs::read_to_string(path).wrap_err_with(|| format!("reading {}", path.display()))?;
    serde_json::from_str(&text).wrap_err_with(|| format!("parsing {}", path.display()))
}

fn write(path: &Path, value: &impl Serialize) -> Result<()> {
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir)?;
    }
    fs::write(path, serde_json::to_vec_pretty(value)?)
        .wrap_err_with(|| format!("writing {}", path.display()))
}
