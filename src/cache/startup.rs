//! Warm startup entries, which let a check of unchanged sources run its cached model without
//! parsing them again

use super::{
    Store,
    entry::{Encoded, EntryFile},
    frame::{self, Frame},
    key::{self, Key},
    lease::{Published, SharedLayout},
    lookup::{WarmLookup, load_warm_jit},
    meta::{StoredRunConstant, cached_request},
    model::WarmJit,
    policy, resolve,
};
use crate::{install::Pinned, request::Cache};
use color_eyre::eyre::Result;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::path::{Path, PathBuf};
use warpspec_abi::wire::claim::StartupId;
use warpspec_gen::pipeline::{CompileOptions, types::StartupIdentity};
use warpspec_interp::{Options, SourceDeps};
use warpspec_syntax::ReadPolicy;

/// Verified pure-startup metadata persisted alongside a `.wscode`/`.wsmeta` pair so warm JIT
/// runs on unchanged sources can run the cached model directly without repeating syntax checking
/// and interpreter startup
#[derive(Clone, Serialize, Deserialize)]
pub(crate) struct WarmStartupMeta {
    pub(crate) code_key: String,
    pub(crate) name: String,
    /// Non-root on-disk modules reached by startup, each paired with its SHA-256
    pub(crate) modules: Vec<(PathBuf, [u8; 32])>,
    /// Candidate search-path locations for built-in modules that must stay absent on disk
    pub(crate) absent_shadows: Vec<PathBuf>,
    /// On-disk module paths recorded in startup `CheckMessages` (for stale PlusCal warnings)
    pub(crate) message_modules: Vec<PathBuf>,
    pub(crate) constant_invariants: Vec<String>,
    pub(crate) state_properties: Vec<String>,
    pub(crate) temporal: Option<usize>,
    pub(crate) notes: Vec<String>,
    pub(crate) under_symmetry: Option<Vec<String>>,
    pub(crate) bounded_by_slots: bool,
    pub(crate) deadlock: bool,
    pub(crate) liveness: bool,
    pub(crate) walk_actions: Option<u32>,
    pub(crate) init_generated: u64,
    pub(crate) run_constants: Vec<StoredRunConstant>,
}

/// A validated pre-startup warm entry together with its loaded JIT image and metadata
pub(crate) struct LoadedWarmStartup {
    pub(crate) warm: WarmStartupMeta,
    pub(crate) jit: WarmJit,
}

impl WarmStartupMeta {
    /// None when the entry is too large to keep
    fn encode<'k>(&self, source_key: &'k Key, code_key: &Key) -> Option<Encoded<'k>> {
        let payload = serde_json::to_vec(self).ok()?;
        let framed = Frame::Warm(code_key).encode(source_key, &payload).ok()?;
        EntryFile::Warm.encoded(source_key, framed)
    }

    /// The entry and the key of its code image, none when `bytes` are damaged or name another
    fn decode(source_key: &Key, bytes: &[u8]) -> Option<(Self, Key)> {
        let code_key = frame::paired_code_key(bytes)?;
        let payload = Frame::Warm(&code_key).payload(source_key, bytes)?;
        let meta: Self = serde_json::from_slice(payload).ok()?;
        (meta.code_key.as_bytes() == code_key.bytes()).then_some((meta, code_key))
    }

    /// Whether every module startup loaded still has the text it loaded, and no new file would
    /// be loaded before a built-in module
    fn sources_are_unchanged(&self) -> bool {
        let same_text = |(path, expected): &(PathBuf, [u8; 32])| {
            ReadPolicy::RereadableOnly
                .read(path)
                .is_ok_and(|bytes| <[u8; 32]>::from(Sha256::digest(&bytes)) == *expected)
        };
        let is_absent = |path: &PathBuf| {
            std::fs::symlink_metadata(path).is_err_and(|e| e.kind() == std::io::ErrorKind::NotFound)
        };
        self.modules.iter().all(same_text) && self.absent_shadows.iter().all(is_absent)
    }

    /// Whether every run constant folded into the cached model still resolves to the same outcome
    /// under `options` and `walk_plan`.
    pub(crate) fn run_constants_match(
        &self,
        options: &Options,
        walk_plan: Option<&warpspec_interp::WalkPlan>,
    ) -> bool {
        if self.run_constants.is_empty() {
            return true;
        }
        use warpspec_gen::pipeline::types::{
            CheckerOptions, ConfigWalkKind, ExpansionPolicy, RunConstants, StateAdmission,
            WalkOptions,
        };
        let walk = walk_plan.map(|wp| WalkOptions {
            kind: match wp.kind {
                warpspec_interp::WalkKind::Simulate => ConfigWalkKind::Simulate,
                warpspec_interp::WalkKind::Generate => ConfigWalkKind::Generate,
            },
            traces: wp.configured_traces,
            depth: wp.options.depth,
            seed: options.seed,
        });
        let config = CheckerOptions {
            admission: if walk_plan.is_some() || options.simulate_mode {
                StateAdmission::RandomWalk
            } else {
                StateAdmission::Fingerprint
            },
            expansion: if options.continue_search {
                ExpansionPolicy::Continue
            } else {
                ExpansionPolicy::StopOnViolation
            },
            integers: options.integers,
            after_assigned: options.after_assigned,
            workers: options.tlc_workers(),
            fp: options.fp,
            seed: options.seed,
            check_deadlock: self.deadlock && !options.no_deadlock,
            max_set_size: options.max_set_size,
            walk,
        };
        let rc = RunConstants::new(&options.jvm, &config);
        self.run_constants.iter().all(|entry| entry.matches(&rc))
    }
}

impl Store {
    /// Persists verified pure-startup metadata from the loader's recorded [`SourceDeps`] so a
    /// later warm run on unchanged sources can load the cached JIT model without repeating
    /// syntax checking and interpreter startup
    pub(crate) fn write_warm_startup(
        &self,
        flags: CompileOptions,
        code_key: &Key,
        deps: &SourceDeps,
        mut meta: WarmStartupMeta,
    ) {
        if !self.limits.keeps_images() {
            return;
        }
        let Ok(source_key) = key::pre_startup_key_from_bytes(
            &self.spec,
            &deps.root_bytes,
            &self.cfg,
            &deps.cfg_bytes,
            &self.options,
            flags,
        ) else {
            return;
        };
        meta.code_key = code_key.to_string();
        meta.modules = deps
            .files
            .iter()
            .map(|(path, bytes)| (path.clone(), Sha256::digest(bytes).into()))
            .collect();
        meta.absent_shadows = deps.absent_paths.clone();
        let Some(encoded) = meta.encode(&source_key, code_key) else {
            return;
        };
        let Ok(layout) = SharedLayout::hold(&self.root) else {
            return;
        };
        let holds_it = EntryFile::Warm
            .read(&self.root, &source_key)
            .is_ok_and(|existing| existing == encoded.bytes());
        if holds_it {
            EntryFile::Warm.touch(&layout, &source_key);
        } else if publish(&layout, &encoded).is_ok() {
            self.limits.trim(layout.release());
        }
    }
}

fn publish(layout: &SharedLayout, encoded: &Encoded<'_>) -> Result<Published> {
    Ok(layout.publish_permit()?.stage(encoded)?.publish()?)
}

/// Probes `v1/warm/` for a verified pure-startup entry matching `spec`, `cfg`, `options`, and
/// `flags` using only plain file reads and SHA-256 verification (never invoking `warpspec-syntax`
/// or `warpspec-interp`), then loads and validates its paired `.wscode` and `.wsmeta`
pub(crate) fn load_warm_startup(
    spec: &Path,
    cfg: &Path,
    options: &Options,
    flags: CompileOptions,
    cache: &Cache,
    _pinned: &Pinned,
    require_traced_for_walk: bool,
) -> Option<LoadedWarmStartup> {
    let (dir, limits) = policy::configured(cache)?;
    if !limits.serves_images(flags) {
        return None;
    }
    let root = resolve(dir).ok()?;
    let source_key = key::pre_startup_key(spec, cfg, options, flags).ok()?;
    let layout = SharedLayout::hold(&root).ok()?;
    let bytes = EntryFile::Warm.read(&root, &source_key).ok()?;
    let (warm, code_key) = WarmStartupMeta::decode(&source_key, &bytes)?;
    if !warm.sources_are_unchanged() {
        return None;
    }
    let startup = StartupIdentity {
        id: StartupId::fresh(),
        name: warm.name.clone(),
    };
    let WarmLookup::Hit(jit) = load_warm_jit(&layout, &code_key, startup, cached_request(), flags)
    else {
        return None;
    };
    if require_traced_for_walk && !jit.ready_for_walk() {
        return None;
    }
    EntryFile::Warm.touch(&layout, &source_key);
    Some(LoadedWarmStartup { warm, jit: *jit })
}
