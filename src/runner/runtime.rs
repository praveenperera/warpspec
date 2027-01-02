//! Effect-free checks and the runtime sources build.rs embeds, written out so a runner
//! builds against them and their pinned Cargo.lock with no repository checkout
//!
//! The tree lives at `<base>/runtime/<hash>/`, where the hash covers every embedded path and
//! its contents. A tree is written beside its final place and renamed into it, so a reader
//! never sees one half written, and an existing tree is used only when it holds exactly the
//! embedded files with the embedded contents

use std::collections::BTreeSet;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use color_eyre::eyre::{Result, WrapErr, bail, ensure};
use warpspec_abi::effect_gate::LiveGrant;
use warpspec_abi::{EffectGate, EffectGateError, ProbeLedger, SpeculativeReuseProof};
use warpspec_interp::{NoEffects, ProbeAnswer, ProbeFailure, Probed, RunConfig, SourceDeps};

/// A completed probe whose answer stays private until this check selects it
#[derive(Debug)]
pub struct Probe {
    proof: SpeculativeReuseProof,
    answer: ProbeAnswer,
    sources: Arc<SourceDeps>,
}

impl Probe {
    /// Evaluate without a live host or private writes, reporting refusals to `ledger`, which
    /// the check's gate issued for one kind of speculative run. A refusal leaves no candidate
    pub fn run(
        ledger: ProbeLedger,
        spec: &Path,
        cfg: &Path,
        config: RunConfig<NoEffects>,
    ) -> Result<Self, ProbeFailure> {
        let Probed {
            proof,
            answer,
            sources,
        } = warpspec_interp::probe(ledger, spec, cfg, config)?;
        Ok(Self {
            proof,
            answer,
            sources,
        })
    }

    /// The sources the probe loaded, which its answer is for
    pub fn sources(&self) -> &Arc<SourceDeps> {
        &self.sources
    }

    /// Read-only view of the probe's verdict, search totals, and postconditions for cross-engine
    /// comparison. Never releases the probe's answer or writes for publication.
    pub fn answer_summary(
        &self,
    ) -> (
        &warpspec_interp::Verdict,
        Option<&warpspec_interp::Stats>,
        &warpspec_interp::Postconditions,
    ) {
        match &self.answer {
            ProbeAnswer::Settled(done) => (
                &done.verdict,
                None,
                &warpspec_interp::Postconditions::NotRun,
            ),
            ProbeAnswer::Finished(done) => (
                &done.report.verdict,
                Some(&done.report.stats),
                &done.finalized.postconditions,
            ),
        }
    }

    /// Release the answer once, only to the issuing gate and only while it has no winner
    pub fn adopt(self, gate: &mut EffectGate) -> Result<(LiveGrant, ProbeAnswer), EffectGateError> {
        let grant = gate.adopt_speculative(self.proof).map_err(|r| r.error)?;
        Ok((grant, self.answer))
    }
}

// build.rs describes the whole embedded tree, of which a CPU runner reads only part
#[allow(dead_code)]
mod embedded {
    include!(concat!(env!("OUT_DIR"), "/runtime_files.rs"));
}

/// Why this build cannot build a runner: its build script found no runtime sources to embed
pub const NOT_EMBEDDED: &str = "this warpspec was built without the runtime sources, as its build script warned, so it cannot build a runner";

/// The embedded runtime tree written out on disk
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tree {
    root: PathBuf,
}

impl Tree {
    /// The hash naming the embedded sources
    pub fn hash() -> &'static str {
        embedded::HASH
    }

    /// Whether this binary includes the standalone runner sources
    pub fn embedded() -> bool {
        embedded::EMBEDDED
    }

    /// The tree under `base`, written there unless an identical one already is; refuses a
    /// directory under the tree's name that holds anything else
    pub fn extract(base: &Path) -> Result<Self> {
        ensure!(Self::embedded(), NOT_EMBEDDED);
        let files = files()?;
        let parent = std::path::absolute(base)
            .wrap_err("resolve the runtime directory")?
            .join("runtime");
        let root = parent.join(embedded::HASH);
        if !root.exists() {
            fs::create_dir_all(&parent).wrap_err_with(|| format!("create {}", parent.display()))?;
            let staging = parent.join(format!(".{}-{}", embedded::HASH, unique()));
            let written = write(&staging, &files).and_then(|()| {
                fs::rename(&staging, &root)
                    .wrap_err_with(|| format!("move the runtime into {}", root.display()))
            });
            if let Err(e) = written {
                let _ = fs::remove_dir_all(&staging);
                // another process may have placed the same tree first, which is checked below
                if !root.exists() {
                    return Err(e);
                }
            }
        }
        check(&root, &files)?;
        Ok(Self { root })
    }

    /// The directory of the tree's root
    pub fn root(&self) -> &Path {
        &self.root
    }

    /// The host driver package, which a runner build starts from
    pub fn host_dir(&self) -> PathBuf {
        self.root.join("host")
    }
}

/// A runtime file: its relative path, as components, and its contents
struct File {
    rel: PathBuf,
    contents: &'static str,
}

/// The embedded files a CPU runner builds from, each path parsed into plain relative components
fn files() -> Result<Vec<File>> {
    embedded::FILES
        .iter()
        .map(|&(rel, contents)| {
            let path = Path::new(rel);
            ensure!(
                !rel.is_empty() && path.components().all(|c| matches!(c, Component::Normal(_))),
                "embedded runtime path {rel:?} is not a plain relative path"
            );
            Ok(File {
                rel: path.to_path_buf(),
                contents,
            })
        })
        .collect()
}

/// A name no other writer of a staging directory uses at the same time
fn unique() -> String {
    static NEXT: AtomicU64 = AtomicU64::new(0);
    let seq = NEXT.fetch_add(1, Ordering::Relaxed);
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    format!("{}-{nanos}-{seq}", std::process::id())
}

fn write(dir: &Path, files: &[File]) -> Result<()> {
    for file in files {
        let path = dir.join(&file.rel);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).wrap_err_with(|| format!("create {}", parent.display()))?;
        }
        fs::write(&path, file.contents).wrap_err_with(|| format!("write {}", path.display()))?;
    }
    Ok(())
}

/// Whether `root` holds exactly `files`: no file missing, changed or added, no stray
/// directory, and no symlink, since a stray file such as a `.cargo/config.toml` would change
/// what the build does
fn check(root: &Path, files: &[File]) -> Result<()> {
    let root_meta =
        fs::symlink_metadata(root).wrap_err_with(|| format!("stat {}", root.display()))?;
    ensure!(
        root_meta.file_type().is_dir(),
        "the runtime tree {} is not a directory",
        root.display()
    );
    let expected: BTreeSet<&Path> = files.iter().map(|f| f.rel.as_path()).collect();
    let expected_dirs: BTreeSet<&Path> = files
        .iter()
        .flat_map(|f| {
            f.rel
                .ancestors()
                .skip(1)
                .filter(|dir| !dir.as_os_str().is_empty())
        })
        .collect();
    let mut found = BTreeSet::new();
    let mut found_dirs = BTreeSet::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        for entry in fs::read_dir(&dir).wrap_err_with(|| format!("read {}", dir.display()))? {
            let entry = entry?;
            let kind = entry.file_type()?;
            let path = entry.path();
            let rel = path.strip_prefix(root)?.to_path_buf();
            if kind.is_dir() {
                found_dirs.insert(rel);
                stack.push(path);
            } else {
                ensure!(
                    kind.is_file(),
                    "the runtime tree {} holds {}, which is not a regular file",
                    root.display(),
                    rel.display()
                );
                found.insert(rel);
            }
        }
    }
    if !found
        .iter()
        .map(PathBuf::as_path)
        .eq(expected.iter().copied())
        || !found_dirs
            .iter()
            .map(PathBuf::as_path)
            .eq(expected_dirs.iter().copied())
    {
        bail!(
            "the runtime tree {} holds other files than this warpspec embeds",
            root.display()
        );
    }
    for file in files {
        let path = root.join(&file.rel);
        let on_disk = fs::read(&path).wrap_err_with(|| format!("read {}", path.display()))?;
        ensure!(
            on_disk == file.contents.as_bytes(),
            "{} differs from the source this warpspec embeds",
            path.display()
        );
    }
    Ok(())
}
