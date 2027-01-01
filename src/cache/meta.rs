//! The `.wsmeta` metadata that lets a warm check run a cached code image without compiling

use super::{
    entry::EntryFile,
    frame::Frame,
    key::Key,
    lease::{PublishPermit, SharedLayout},
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::path::Path;
use warpspec_abi::wire::claim::UnkeyedInit;
use warpspec_gen::pipeline::{
    CompileOptions, CompileRequest, CompileTarget, CompiledPackage, EffectGrant,
    types::GenerationLimit,
};
use warpspec_lir::{
    cpu::lower_cpu_module,
    ir::{InitStop, Intern},
    meta::ModelMeta,
};
use warpspec_trace::Layout;
use warpspec_value::canon::MadeStrings;

/// The one request a code image is kept for: a CPU verdict that grants no effect
pub(super) fn cached_request() -> CompileRequest {
    CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied))
}

#[derive(Serialize, Deserialize)]
#[serde(remote = "MadeStrings")]
enum StoredStrings {
    None,
    Some,
}

/// The exact model metadata, arena seeds and claim binding of one code image, bound to that
/// image by its SHA-256
#[derive(Serialize, Deserialize)]
pub(super) struct JitMeta {
    #[serde(with = "StoredStrings")]
    pub(super) made_strings: MadeStrings,
    wscode_sha256: [u8; 32],
    pub(super) module_digest: String,
    pub(super) meta: ModelMeta,
    pub(super) layout: Layout,
    pub(super) intern: Option<Intern>,
    pub(super) init_stop: Option<InitStop>,
    pub(super) unkeyed_init: Vec<UnkeyedInit>,
    pub(super) checks_liveness: bool,
    pub(super) slot_famw: Option<u64>,
    temps: usize,
}

impl JitMeta {
    /// The metadata of `package` compiled to the encoded `image`, none when a warm check could
    /// not use it
    pub(super) fn of(package: &CompiledPackage, image: &[u8]) -> Option<Self> {
        if package.request() != cached_request() {
            return None;
        }
        let m = package.lir()?;
        let lowered = lower_cpu_module(m.clone(), package.name()).ok()?;
        Some(Self {
            made_strings: package.compiled_strings(),
            wscode_sha256: Sha256::digest(image).into(),
            module_digest: warpspec_lir::wire::module_digest(m.module()).ok()?,
            meta: lowered.meta,
            layout: package.layout().clone(),
            intern: m.intern.clone(),
            init_stop: m.meta.init_stop.clone(),
            unkeyed_init: m.meta.unkeyed_init.clone(),
            checks_liveness: package.checks_liveness(),
            slot_famw: m.shape().map(|s| s.famw),
            temps: package.temps(),
        })
    }

    /// The same model's metadata for its re-encoded `image`
    pub(super) fn for_image(self, image: &[u8]) -> Self {
        Self {
            wscode_sha256: Sha256::digest(image).into(),
            ..self
        }
    }

    /// Whether this is the metadata of exactly the encoded `image`
    pub(super) fn describes(&self, image: &[u8]) -> bool {
        self.wscode_sha256 == <[u8; 32]>::from(Sha256::digest(image))
    }

    /// Whether the cached model has more temporaries than `opts` allows
    pub(super) fn exceeds_temp_budget(&self, opts: CompileOptions) -> bool {
        opts.max_temps.is_some_and(|limit| {
            let (GenerationLimit::Automatic(max) | GenerationLimit::Requested(max)) = limit;
            self.temps as u64 > max.get()
        })
    }

    /// None when the metadata is too large to keep
    pub(super) fn encode(&self, key: &Key) -> Option<Vec<u8>> {
        let payload = serde_json::to_vec(self).ok()?;
        let encoded = Frame::Meta.encode(key, &payload).ok()?;
        EntryFile::Meta.admits(&encoded).then_some(encoded)
    }

    pub(super) fn decode(key: &Key, bytes: &[u8]) -> Option<Self> {
        serde_json::from_slice(Frame::Meta.payload(key, bytes)?).ok()
    }

    /// The intact metadata the cache holds under `key`
    pub(super) fn read(root: &Path, key: &Key) -> Option<Self> {
        Self::decode(key, &EntryFile::Meta.read(root, key).ok()?)
    }
}

/// Whether the cache holds the metadata of exactly `image`, marking it as used when so
pub(super) fn is_current(layout: &SharedLayout, key: &Key, image: &[u8]) -> bool {
    let current = JitMeta::read(layout.root(), key).is_some_and(|meta| meta.describes(image));
    if current {
        EntryFile::Meta.touch(layout, key);
    }
    current
}

/// Publishes metadata for `image`, the code image the cache holds under `key`, unless it is
/// there already. Whether this wrote any
pub(super) fn repair(
    layout: &SharedLayout,
    permit: PublishPermit<'_>,
    key: &Key,
    package: &CompiledPackage,
    image: &[u8],
) -> bool {
    if is_current(layout, key, image) {
        return false;
    }
    JitMeta::of(package, image)
        .and_then(|meta| meta.encode(key))
        .and_then(|bytes| EntryFile::Meta.stage(layout, key, &bytes).ok())
        .is_some_and(|staged| {
            permit
                .publish(super::entry::StagedEntry::Meta(staged))
                .is_ok()
        })
}
