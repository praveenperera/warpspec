//! Warm startup entries, which let a check of unchanged sources run its cached model without
//! parsing them again

use super::{
    Store,
    entry::{EntryFile, StagedEntry},
    frame::{self, Frame},
    key::{self, Key},
    lease::SharedLayout,
    lookup::{WarmLookup, load_warm_jit},
    meta::cached_request,
    model::WarmJit,
    policy, resolve,
};
use crate::{install::Pinned, request::Cache};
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
}

/// A validated pre-startup warm entry together with its loaded JIT image and metadata
pub(crate) struct LoadedWarmStartup {
    pub(crate) warm: WarmStartupMeta,
    pub(crate) jit: WarmJit,
}

impl WarmStartupMeta {
    /// None when the entry is too large to keep
    fn encode(&self, source_key: &Key, code_key: &Key) -> Option<Vec<u8>> {
        let payload = serde_json::to_vec(self).ok()?;
        let encoded = Frame::Warm(code_key).encode(source_key, &payload).ok()?;
        EntryFile::Warm.admits(&encoded).then_some(encoded)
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
        meta.modules = deps
            .files
            .iter()
            .map(|(path, bytes)| (path.clone(), Sha256::digest(bytes).into()))
            .collect();
        meta.absent_shadows = deps.absent_paths.clone();
        let Some(encoded) = meta.encode(&source_key, code_key) else {
            return;
        };
        if publish(&self.root, &source_key, &encoded) {
            self.limits.trim(&self.root);
        }
    }
}

/// Publishes `encoded` unless the cache holds exactly it already. Whether this wrote it
fn publish(root: &Path, source_key: &Key, encoded: &[u8]) -> bool {
    let Ok(layout) = SharedLayout::hold(root) else {
        return false;
    };
    if EntryFile::Warm
        .read(root, source_key)
        .is_ok_and(|existing| existing == encoded)
    {
        EntryFile::Warm.touch(&layout, source_key);
        return false;
    }
    let Ok(staged) = EntryFile::Warm.stage(&layout, source_key, encoded) else {
        return false;
    };
    layout
        .publish_permit()
        .is_ok_and(|permit| permit.publish(StagedEntry::Warm(staged)).is_ok())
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
    if flags.max_code_bytes.is_some() || !limits.keeps_images() {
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
