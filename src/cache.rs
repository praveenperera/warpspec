pub(crate) mod eviction;
pub(crate) mod key;
use color_eyre::eyre::{Result, ensure, eyre};
use key::Key;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    env,
    io::Read,
    path::{Path, PathBuf},
    sync::Arc,
};
use warpspec_abi::wire::claim::{ArtifactId, ExitClaim, StartupId, UnkeyedInit};
use warpspec_cachefile::{CacheDir, Replace};
use warpspec_cranelift::{
    LiveImage, ModelImage,
    wscode::{Artifact, Compatibility},
};
use warpspec_gen::pipeline::{
    CompileOptions, CompilePlan, CompileRequest, CompileTarget, CompiledPackage, EffectGrant,
    SuccessorSink, types::StartupIdentity,
};
use warpspec_interp::{CompilerInput, PackedModel};
use warpspec_lir::{
    VerifiedModule,
    cpu::lower_cpu_module,
    ir::{InitReplay, InitStop, Intern, LayoutId},
    meta::{Liveness, ModelMeta, Pruned},
};
use warpspec_trace::{Layout, Val};
use warpspec_value::canon::{CanonValue, Tree};

pub(crate) fn root(dir: Option<PathBuf>) -> Result<PathBuf> {
    let dir =
        crate::request::cache_directory(dir, &|key| env::var_os(key)).map_err(|e| eyre!(e))?;
    resolve(dir.map(|(path, _)| path))
}

fn resolve(dir: Option<PathBuf>) -> Result<PathBuf> {
    if let Some(dir) = dir {
        return Ok(dir);
    }
    Ok(env::var_os("XDG_CACHE_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| env::home_dir().map(|p| p.join(".cache")))
        .ok_or_else(|| eyre!("no cache directory"))?
        .join("warpspec"))
}

/// A hold on the cache layout, released when dropped. Closing the file alone would leave the
/// hold with any child forked meanwhile until it execs, and the trim that follows a shared
/// hold would find the layout still locked and skip
pub(crate) struct LayoutLock(std::fs::File);

impl Drop for LayoutLock {
    fn drop(&mut self) {
        // closing the file releases the hold where unlocking fails
        let _ = self.0.unlock();
    }
}

pub(crate) fn lock(root: &Path, exclusive: bool) -> Result<LayoutLock> {
    let layout = CacheDir::under(root, "v1");
    layout.ensure_dir()?;
    let lock = layout.open_or_create_lock("cache.lock")?;
    if exclusive {
        lock.try_lock()?
    } else {
        lock.lock_shared()?
    }
    Ok(LayoutLock(lock))
}

fn lock_publish(root: &Path) -> Result<LayoutLock> {
    let layout = CacheDir::under(root, "v1");
    layout.ensure_dir()?;
    let lock = layout.open_or_create_lock("publish.lock")?;
    lock.lock()?;
    Ok(LayoutLock(lock))
}

/// Magic header for warm JIT metadata files in `v1/meta/{key}.wsmeta`
pub(super) const META_MAGIC: &[u8; 8] = b"WSMETA\0\n";
/// Wire format version for `v1/meta/{key}.wsmeta`
const META_FORMAT: u32 = 1;
/// Maximum encoded size of a single `.wsmeta` file; anything larger is neither written nor read
const MAX_META_BYTES: usize = 64 << 20;
/// Framing header size: magic (8) + format (4) + wscode_format (4) + host_version (8)
/// + contract_hash (8) + payload_len (8) + sha256 (32)
const META_HEADER_LEN: usize = 8 + 4 + 4 + 8 + 8 + 8 + 32;

/// Magic header for pre-startup warm JIT files in `v1/warm/{source_key}.wswarm`
pub(super) const WARM_MAGIC: &[u8; 8] = b"WSWARM\0\n";
/// Wire format version for `v1/warm/{source_key}.wswarm`
const WARM_FORMAT: u32 = 1;
/// Maximum encoded size of a single `.wswarm` file
const MAX_WARM_BYTES: usize = 4 << 20;
/// Framing header size: magic (8) + format (4) + wscode_format (4) + host_version (8)
/// + contract_hash (8) + payload_len (8) + sha256 (32) + paired code_key hex (64)
pub(super) const WARM_HEADER_LEN: usize = 8 + 4 + 4 + 8 + 8 + 8 + 32 + 64;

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

/// Validated metadata persisted alongside a `.wscode` image so warm JIT runs skip
/// `pipeline::compile` while keeping exact model metadata, arena seeds, and claim binding
#[derive(Serialize, Deserialize)]
struct CachedJitMeta {
    wscode_sha256: [u8; 32],
    module_digest: String,
    meta: ModelMeta,
    layout: Layout,
    intern: Option<Intern>,
    init_stop: Option<InitStop>,
    unkeyed_init: Vec<UnkeyedInit>,
    checks_liveness: bool,
    slot_famw: Option<u64>,
    temps: usize,
}

warpspec_intern::arena_reader!(cached_arena_val, Val, '_, str::to_owned);

/// A validated warm-cached JIT model bound to the current run's startup identity
pub(crate) struct CachedModel {
    startup: StartupIdentity,
    request: CompileRequest,
    artifact_id: ArtifactId,
    pub(crate) meta: ModelMeta,
    pub(crate) layout: Layout,
    pub(crate) intern: Option<Intern>,
    pub(crate) init_stop: Option<InitStop>,
    pub(crate) init_replay: InitReplay,
    pub(crate) unkeyed_init: Vec<UnkeyedInit>,
    pub(crate) checks_liveness: bool,
    pub(crate) module_digest: String,
    slot_famw: Option<u64>,
    arena: Option<Arc<warpspec_intern::gm::Model>>,
}

impl CachedModel {
    pub(crate) fn install_arena(
        &mut self,
        bytes: Option<&[u8]>,
    ) -> std::result::Result<(), String> {
        match (self.intern.as_ref(), bytes) {
            (None, None) => Ok(()),
            (Some(seed), Some(bytes)) if self.arena.is_none() => {
                let model = warpspec_intern::gm::Model::new(
                    seed.order.clone(),
                    seed.seed.clone(),
                    seed.seed_strs.clone(),
                    Default::default(),
                );
                model.install(bytes).map_err(|e| e.to_string())?;
                self.arena = Some(Arc::new(model));
                Ok(())
            }
            _ => Err("runner arena does not match the compiled model".into()),
        }
    }

    pub(crate) fn resolve_handle(&self, id: u32) -> Option<Val> {
        cached_arena_val(self.arena.as_ref()?.get(), id).ok()
    }

    pub(crate) fn name(&self) -> &str {
        &self.startup.name
    }

    pub(crate) fn has_slots(&self) -> bool {
        self.slot_famw.is_some()
    }
}

impl PackedModel for CachedModel {
    fn startup(&self) -> &StartupIdentity {
        &self.startup
    }

    fn projection(&self) -> CompileRequest {
        self.request
    }

    fn artifact_id(&self) -> ArtifactId {
        self.artifact_id
    }

    fn matches_slots(&self, claim: &ExitClaim) -> bool {
        self.slot_famw
            .is_some_and(|famw| claim.matches_slots(&self.meta.tlc_action_ids, famw))
    }

    fn words(&self) -> u64 {
        self.meta.words as u64
    }

    fn decode(&self, tree: &Tree, state: &[u64]) -> std::result::Result<Vec<CanonValue>, String> {
        self.layout
            .try_decode_with(state, Some(&|id| self.resolve_handle(id)))?
            .into_iter()
            .map(|(_, v)| canon_val(v, tree))
            .collect()
    }
}

/// A value of the compiled layout as a canonical value of the projection's `tree`
fn canon_val(v: Val, tree: &Tree) -> std::result::Result<CanonValue, String> {
    let ranked = |s: &str| {
        tree.names()
            .get(s)
            .ok_or_else(|| format!("unranked compiled name {s:?}"))
    };
    let err = |e: &dyn std::fmt::Display| e.to_string();
    match v {
        Val::Int(i) => Ok(tree.int(i.try_into().map_err(|e| err(&e))?)),
        Val::Bool(b) => Ok(tree.bool(b)),
        Val::Str(s) => tree.str(ranked(&s)?).map_err(|e| err(&e)),
        Val::Model(s) => tree.model(ranked(&s)?).map_err(|e| err(&e)),
        Val::Set(xs) => {
            let members = xs
                .into_iter()
                .map(|x| canon_val(x, tree))
                .collect::<std::result::Result<Vec<_>, _>>()?;
            tree.set(members).map_err(|e| err(&e))
        }
        Val::Seq(xs) => {
            let elems = xs
                .into_iter()
                .map(|x| canon_val(x, tree))
                .collect::<std::result::Result<Vec<_>, _>>()?;
            tree.seq(elems).map_err(|e| err(&e))
        }
        Val::Rec(fs) => {
            let fields = fs
                .into_iter()
                .map(|(k, x)| Ok((ranked(&k)?, canon_val(x, tree)?)))
                .collect::<std::result::Result<Vec<_>, String>>()?;
            tree.record(fields).map_err(|e| err(&e))
        }
        Val::Fun(kvs) => {
            let graph = kvs
                .into_iter()
                .map(|(k, x)| Ok((canon_val(k, tree)?, canon_val(x, tree)?)))
                .collect::<std::result::Result<Vec<_>, String>>()?;
            tree.function(graph).map_err(|e| err(&e))
        }
    }
}

/// Everything a warm JIT check needs to skip `pipeline::compile`
pub(crate) struct WarmJit {
    pub(crate) artifact: Artifact,
    pub(crate) model: CachedModel,
    pub(crate) code: CodeUse,
}

fn meta_checksum(key: &Key, target_id: &str, payload: &[u8]) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(b"warpspec-jit-meta-v1");
    hash.update(META_FORMAT.to_le_bytes());
    hash.update(warpspec_cranelift::wscode::FORMAT.to_le_bytes());
    hash.update(warpspec_host::HOST_VERSION.to_le_bytes());
    hash.update(warpspec_trace::GENERATOR_CONTRACT_HASH.to_le_bytes());
    for part in [
        key::code_build().as_bytes(),
        target_id.as_bytes(),
        key.bytes(),
        payload,
    ] {
        hash.update((part.len() as u64).to_le_bytes());
        hash.update(part);
    }
    hash.finalize().into()
}

fn encode_meta(key: &Key, meta: &CachedJitMeta) -> Result<Vec<u8>> {
    let target = warpspec_cranelift::target_id().map_err(|e| eyre!(e))?;
    let payload = serde_json::to_vec(meta)?;
    let sum = meta_checksum(key, &target, &payload);
    let mut out = Vec::with_capacity(META_HEADER_LEN + payload.len());
    out.extend_from_slice(META_MAGIC);
    out.extend_from_slice(&META_FORMAT.to_le_bytes());
    out.extend_from_slice(&warpspec_cranelift::wscode::FORMAT.to_le_bytes());
    out.extend_from_slice(&warpspec_host::HOST_VERSION.to_le_bytes());
    out.extend_from_slice(&warpspec_trace::GENERATOR_CONTRACT_HASH.to_le_bytes());
    out.extend_from_slice(&(payload.len() as u64).to_le_bytes());
    out.extend_from_slice(&sum);
    out.extend_from_slice(&payload);
    Ok(out)
}

fn decode_meta(key: &Key, bytes: &[u8]) -> Option<CachedJitMeta> {
    if bytes.len() < META_HEADER_LEN || &bytes[..8] != META_MAGIC {
        return None;
    }
    let format = u32::from_le_bytes(bytes[8..12].try_into().ok()?);
    let wscode_format = u32::from_le_bytes(bytes[12..16].try_into().ok()?);
    let host_version = u64::from_le_bytes(bytes[16..24].try_into().ok()?);
    let contract_hash = u64::from_le_bytes(bytes[24..32].try_into().ok()?);
    if format != META_FORMAT
        || wscode_format != warpspec_cranelift::wscode::FORMAT
        || host_version != warpspec_host::HOST_VERSION
        || contract_hash != warpspec_trace::GENERATOR_CONTRACT_HASH
    {
        return None;
    }
    let payload_len = u64::from_le_bytes(bytes[32..40].try_into().ok()?) as usize;
    let payload = bytes.get(META_HEADER_LEN..)?;
    if payload.len() != payload_len {
        return None;
    }
    let target = warpspec_cranelift::target_id().ok()?;
    let expected = meta_checksum(key, &target, payload);
    if bytes[40..72] != expected {
        return None;
    }
    serde_json::from_slice(payload).ok()
}

fn read_meta_bytes(root: &Path, key: &Key) -> Result<Vec<u8>> {
    let file = CacheDir::under(root, "v1/meta").open_regular(format!("{key}.wsmeta"))?;
    ensure!(
        file.metadata()?.len() <= MAX_META_BYTES as u64,
        "oversized jit metadata"
    );
    let mut bytes = vec![];
    (&file).read_to_end(&mut bytes)?;
    Ok(bytes)
}

fn warm_checksum(source_key: &Key, code_key: &Key, target_id: &str, payload: &[u8]) -> [u8; 32] {
    let mut hash = Sha256::new();
    hash.update(b"warpspec-warm-startup-v1");
    hash.update(WARM_FORMAT.to_le_bytes());
    hash.update(warpspec_cranelift::wscode::FORMAT.to_le_bytes());
    hash.update(warpspec_host::HOST_VERSION.to_le_bytes());
    hash.update(warpspec_trace::GENERATOR_CONTRACT_HASH.to_le_bytes());
    for part in [
        key::code_build().as_bytes(),
        target_id.as_bytes(),
        source_key.bytes(),
        code_key.bytes(),
        payload,
    ] {
        hash.update((part.len() as u64).to_le_bytes());
        hash.update(part);
    }
    hash.finalize().into()
}

fn encode_warm(source_key: &Key, code_key: &Key, meta: &WarmStartupMeta) -> Result<Vec<u8>> {
    let target = warpspec_cranelift::target_id().map_err(|e| eyre!(e))?;
    let payload = serde_json::to_vec(meta)?;
    let sum = warm_checksum(source_key, code_key, &target, &payload);
    let mut out = Vec::with_capacity(WARM_HEADER_LEN + payload.len());
    out.extend_from_slice(WARM_MAGIC);
    out.extend_from_slice(&WARM_FORMAT.to_le_bytes());
    out.extend_from_slice(&warpspec_cranelift::wscode::FORMAT.to_le_bytes());
    out.extend_from_slice(&warpspec_host::HOST_VERSION.to_le_bytes());
    out.extend_from_slice(&warpspec_trace::GENERATOR_CONTRACT_HASH.to_le_bytes());
    out.extend_from_slice(&(payload.len() as u64).to_le_bytes());
    out.extend_from_slice(&sum);
    out.extend_from_slice(code_key.bytes());
    out.extend_from_slice(&payload);
    Ok(out)
}

fn decode_warm(source_key: &Key, bytes: &[u8]) -> Option<WarmStartupMeta> {
    if bytes.len() < WARM_HEADER_LEN || &bytes[..8] != WARM_MAGIC {
        return None;
    }
    let format = u32::from_le_bytes(bytes[8..12].try_into().ok()?);
    let wscode_format = u32::from_le_bytes(bytes[12..16].try_into().ok()?);
    let host_version = u64::from_le_bytes(bytes[16..24].try_into().ok()?);
    let contract_hash = u64::from_le_bytes(bytes[24..32].try_into().ok()?);
    if format != WARM_FORMAT
        || wscode_format != warpspec_cranelift::wscode::FORMAT
        || host_version != warpspec_host::HOST_VERSION
        || contract_hash != warpspec_trace::GENERATOR_CONTRACT_HASH
    {
        return None;
    }
    let payload_len = u64::from_le_bytes(bytes[32..40].try_into().ok()?) as usize;
    let code_hex = std::str::from_utf8(&bytes[72..136]).ok()?;
    let code_key = Key::parse(code_hex)?;
    let payload = bytes.get(WARM_HEADER_LEN..)?;
    if payload.len() != payload_len {
        return None;
    }
    let target = warpspec_cranelift::target_id().ok()?;
    let expected = warm_checksum(source_key, &code_key, &target, payload);
    if bytes[40..72] != expected {
        return None;
    }
    let meta: WarmStartupMeta = serde_json::from_slice(payload).ok()?;
    if meta.code_key != code_hex {
        return None;
    }
    Some(meta)
}

fn read_warm_bytes(root: &Path, key: &Key) -> Result<Vec<u8>> {
    let file = CacheDir::under(root, "v1/warm").open_regular(format!("{key}.wswarm"))?;
    ensure!(
        file.metadata()?.len() <= MAX_WARM_BYTES as u64,
        "oversized warm startup metadata"
    );
    let mut bytes = vec![];
    (&file).read_to_end(&mut bytes)?;
    Ok(bytes)
}

fn build_jit_meta(key: &Key, package: &CompiledPackage, wscode_bytes: &[u8]) -> Option<Vec<u8>> {
    if package.request() != CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied)) {
        return None;
    }
    let m = package.lir()?;
    let lowered = lower_cpu_module(m.clone(), package.name()).ok()?;
    let module_digest = warpspec_lir::wire::module_digest(m.module()).ok()?;
    let wscode_sha256: [u8; 32] = Sha256::digest(wscode_bytes).into();
    let cached = CachedJitMeta {
        wscode_sha256,
        module_digest,
        meta: lowered.meta,
        layout: package.layout().clone(),
        intern: m.intern.clone(),
        init_stop: m.meta.init_stop.clone(),
        unkeyed_init: m.meta.unkeyed_init.clone(),
        checks_liveness: package.checks_liveness(),
        slot_famw: m.shape().map(|s| s.famw),
        temps: package.temps(),
    };
    let encoded = encode_meta(key, &cached).ok()?;
    (encoded.len() <= MAX_META_BYTES).then_some(encoded)
}

fn write_meta_bytes(root: &Path, key: &Key, encoded: &[u8]) -> bool {
    let dir = CacheDir::under(root, "v1/meta");
    if dir.ensure_dir().is_err() {
        return false;
    }
    dir.write_atomic(format!("{key}.wsmeta"), encoded, Replace::Any)
        .is_ok()
}

fn write_jit_meta(root: &Path, key: &Key, package: &CompiledPackage, wscode_bytes: &[u8]) -> bool {
    let Some(encoded) = build_jit_meta(key, package, wscode_bytes) else {
        return false;
    };
    let dir = CacheDir::under(root, "v1/meta");
    let name = format!("{key}.wsmeta");
    // skip rewriting and trimming when matching metadata is already on disk
    if read_meta_bytes(root, key).is_ok_and(|existing| existing == encoded) {
        if let Ok(file) = dir.open_regular(&name) {
            warpspec_cachefile::touch_if_stale(&file);
        }
        return false;
    }
    write_meta_bytes(root, key, &encoded)
}

fn build_refreshed_jit_meta(
    root: &Path,
    key: &Key,
    old_wscode_sha256: [u8; 32],
    new_wscode_bytes: &[u8],
) -> Option<Vec<u8>> {
    let meta_bytes = read_meta_bytes(root, key).ok()?;
    let mut cached = decode_meta(key, &meta_bytes)?;
    if cached.wscode_sha256 != old_wscode_sha256 {
        return None;
    }
    cached.wscode_sha256 = Sha256::digest(new_wscode_bytes).into();
    let encoded = encode_meta(key, &cached).ok()?;
    (encoded.len() <= MAX_META_BYTES).then_some(encoded)
}

pub(crate) fn read(root: &Path, key: &Key) -> Result<Vec<u8>> {
    let file = CacheDir::under(root, "v1/code").open_regular(format!("{key}.wscode"))?;
    ensure!(file.metadata()?.len() <= 512 << 20, "oversized code image");
    let mut bytes = vec![];
    (&file).read_to_end(&mut bytes)?;
    Ok(bytes)
}

enum Lookup {
    Hit {
        artifact: Artifact,
        wrote_meta: bool,
    },
    Written(Artifact),
}

/// The native image of `package`, with the same warm metadata as a JIT check
pub(crate) fn image(
    _pinned: &Pinned,
    root: &Path,
    key: &Key,
    package: &CompiledPackage,
    limits: Limits,
) -> Result<Artifact> {
    Ok(cached_image(root, key, package, limits, false)?.0)
}

/// The code image of `package` under `key`, and whether the cache already held it
fn cached_image(
    root: &Path,
    key: &Key,
    package: &CompiledPackage,
    limits: Limits,
    include_traced: bool,
) -> Result<(Artifact, bool)> {
    let m = package
        .lir()
        .ok_or_else(|| eyre!("missing verdict module"))?;
    if !limits.keeps_images() {
        return Ok((compile(m, include_traced)?, false));
    }
    match lookup(root, key, m, package, include_traced)? {
        Lookup::Hit {
            artifact,
            wrote_meta,
        } => {
            if wrote_meta {
                limits.trim(root);
            }
            Ok((artifact, true))
        }
        Lookup::Written(a) => {
            limits.trim(root);
            Ok((a, false))
        }
    }
}

fn compile(m: &VerifiedModule, include_traced: bool) -> Result<Artifact> {
    let model = if include_traced {
        ModelImage::compile_with_traced(m, m.meta.runtime)?
    } else {
        ModelImage::compile(m, m.meta.runtime)?
    };
    Ok(Artifact {
        model,
        live: LiveImage::compile(m)?,
    })
}

/// The cached image of `m` under `key` and its raw bytes, none on a miss, without compiling one
fn hit(
    root: &Path,
    key: &Key,
    m: &VerifiedModule,
    require_traced: bool,
) -> Result<Option<(Artifact, Vec<u8>)>> {
    let _lock = lock(root, false)?;
    let code = CacheDir::under(root, "v1/code");
    code.ensure_dir()?;
    if let Ok(bytes) = read(root, key)
        // SAFETY: only load this user’s compiler cache for the freshly computed key
        && let Ok(image) = unsafe { Artifact::decode(&bytes, key.bytes()) }
        && image.matches_module(m)
        && (!require_traced || m.shape().is_none() || image.model.has_traced())
    {
        warpspec_cachefile::touch_if_stale(&code.open_regular(format!("{key}.wscode"))?);
        return Ok(Some((image, bytes)));
    }
    Ok(None)
}

/// Backfills `.wsmeta` for the current on-disk `.wscode` under the shared publication lock when
/// metadata is missing or does not match `loaded_wscode_bytes`. Skips `publish.lock` and a second
/// `.wscode` read/decode on the common warm-hit path where `.wsmeta` already matches the loaded
/// image
fn sync_jit_meta(
    root: &Path,
    key: &Key,
    m: &VerifiedModule,
    package: &CompiledPackage,
    loaded_wscode_bytes: &[u8],
) -> bool {
    let Ok(_lock) = lock(root, false) else {
        return false;
    };
    let loaded_sha: [u8; 32] = Sha256::digest(loaded_wscode_bytes).into();
    if let Ok(meta_bytes) = read_meta_bytes(root, key)
        && let Some(cached) = decode_meta(key, &meta_bytes)
        && cached.wscode_sha256 == loaded_sha
    {
        let dir = CacheDir::under(root, "v1/meta");
        if let Ok(file) = dir.open_regular(format!("{key}.wsmeta")) {
            warpspec_cachefile::touch_if_stale(&file);
        }
        return false;
    }
    let Ok(_publish) = lock_publish(root) else {
        return false;
    };
    let Ok(bytes) = read(root, key) else {
        return false;
    };
    // SAFETY: only load this user's compiler cache for the freshly computed key
    let Ok(artifact) = (unsafe { Artifact::decode(&bytes, key.bytes()) }) else {
        return false;
    };
    if !artifact.matches_module(m) {
        return false;
    }
    write_jit_meta(root, key, package, &bytes)
}

/// Publishes a freshly compiled `.wscode` image and its paired `.wsmeta` under the publication
/// lock, rechecking the current entry first so a concurrent non-traced publish never downgrades an
/// already-upgraded traced image or binds metadata to an earlier checksum
fn publish_compiled_image(
    root: &Path,
    key: &Key,
    m: &VerifiedModule,
    package: &CompiledPackage,
    include_traced: bool,
    image: Artifact,
    encoded: &[u8],
) -> Result<Artifact> {
    let _lock = lock(root, false)?;
    let _publish = lock_publish(root)?;
    let code = CacheDir::under(root, "v1/code");
    code.ensure_dir()?;
    let name = format!("{key}.wscode");
    if let Ok(existing_bytes) = read(root, key)
        // SAFETY: only load this user's compiler cache for the freshly computed key
        && let Ok(existing) = unsafe { Artifact::decode(&existing_bytes, key.bytes()) }
        && existing.matches_module(m)
        && (existing.model.has_traced() || !include_traced)
    {
        if let Ok(file) = code.open_regular(&name) {
            warpspec_cachefile::touch_if_stale(&file);
        }
        let _ = write_jit_meta(root, key, package, &existing_bytes);
        return Ok(existing);
    }
    code.write_atomic(name, encoded, Replace::Any)?;
    let _ = write_jit_meta(root, key, package, encoded);
    Ok(image)
}

fn lookup(
    root: &Path,
    key: &Key,
    m: &VerifiedModule,
    package: &CompiledPackage,
    include_traced: bool,
) -> Result<Lookup> {
    if let Some((artifact, bytes)) = hit(root, key, m, include_traced)? {
        let wrote_meta = sync_jit_meta(root, key, m, package, &bytes);
        return Ok(Lookup::Hit {
            artifact,
            wrote_meta,
        });
    }
    let image = compile(m, include_traced)?;
    let encoded = image.encode(key.bytes()).map_err(|e| eyre!(e))?;
    let published = publish_compiled_image(root, key, m, package, include_traced, image, &encoded)?;
    Ok(Lookup::Written(published))
}

use crate::{
    device::{CudaCompiler, cuda::KernelCache},
    install::Pinned,
    request::{CacheLimit, CachePolicy, Request},
    runner::rustc,
};

pub(crate) const DEFAULT_LIMIT: CacheLimit = CacheLimit::Bytes(128 << 20);
pub(crate) struct Store {
    root: PathBuf,
    spec: PathBuf,
    cfg: PathBuf,
    options: warpspec_interp::Options,
    /// Digest of every source file snapshotted before startup, so mid-run edits on disk disable
    /// cache reads and writes instead of keying stale artifacts under edited sources
    initial_digest: Option<[u8; 32]>,
    limits: Limits,
}

#[derive(Clone, Copy)]
pub(crate) struct Limits {
    limit: Option<CacheLimit>,
    code: CacheLimit,
}

struct CudaSession<'a> {
    store: &'a Store,
    dir: CacheDir,
    guard: LayoutLock,
}

impl KernelCache for CudaSession<'_> {
    fn directory(&self) -> &CacheDir {
        &self.dir
    }

    fn written(self) {
        drop(self.guard);
        self.store.limits.trim(&self.store.root);
    }
}

fn kernel_dir(root: &Path, compiler: CudaCompiler) -> CacheDir {
    let area = match compiler {
        CudaCompiler::DirectPtx => "v1/ptx",
        CudaCompiler::Nvrtc => "v1/cuda",
    };
    CacheDir::under(root, area)
}

impl Store {
    /// Bypass the cache if disabled or if the layout cannot be locked
    pub(crate) fn cuda_session(&self, compiler: CudaCompiler) -> Option<impl KernelCache + '_> {
        if !self.limits.enabled() {
            return None;
        }
        Some(CudaSession {
            store: self,
            dir: kernel_dir(&self.root, compiler),
            guard: lock(&self.root, false).ok()?,
        })
    }

    /// Whether JIT `.wscode` images may be read from or written to this cache
    pub(crate) fn keeps_images(&self) -> bool {
        self.limits.keeps_images()
    }

    /// Whether the `.wscode` directory already exists under this cache root
    pub(crate) fn has_code_dir(&self) -> bool {
        self.root.join("v1/code").is_dir()
    }

    /// Whether rustc runners and their shared build directory may be kept: a cache limit of
    /// 0 keeps nothing under the cache directory
    pub(crate) fn keeps_runners(&self) -> bool {
        self.limits.enabled()
    }

    /// Whether `request` may read or write any cached code or runner artifact, so a pre-startup
    /// source digest is needed before startup runs
    pub(crate) fn wants_digest(request: &Request) -> bool {
        let Some((_, limits)) = cache_policy_parts(&request.effects.cache) else {
            return false;
        };
        needs_code_key(request.backend, limits)
    }

    /// The cache a check reads and writes, none under `--no-cache`; the pin keeps an upgrade
    /// from replacing this warpspec while the check writes there
    pub(crate) fn for_check(
        request: &Request,
        digest: SourceDigest,
        pinned: &Pinned,
    ) -> Result<Option<Self>> {
        let digest = if Self::wants_digest(request) {
            digest
        } else {
            SourceDigest::Known(None)
        };
        Self::for_model_with_digest(
            &request.spec,
            &request.cfg,
            &request.options,
            &request.effects.cache,
            digest,
            pinned,
        )
    }

    /// The cache a run of the model `spec` and `cfg` name reads and writes under `cache`'s
    /// policy, none under `--no-cache`; the pin keeps an upgrade from replacing this warpspec
    /// while the run writes there
    pub(crate) fn for_model(
        spec: &Path,
        cfg: &Path,
        options: &warpspec_interp::Options,
        cache: &crate::request::Cache,
        pinned: &Pinned,
    ) -> Result<Option<Self>> {
        Self::for_model_with_digest(spec, cfg, options, cache, SourceDigest::ReadNow, pinned)
    }

    fn for_model_with_digest(
        spec: &Path,
        cfg: &Path,
        options: &warpspec_interp::Options,
        cache: &crate::request::Cache,
        digest: SourceDigest,
        _pinned: &Pinned,
    ) -> Result<Option<Self>> {
        Self::for_model_unpinned(spec, cfg, options, cache, digest)
    }

    fn for_model_unpinned(
        spec: &Path,
        cfg: &Path,
        options: &warpspec_interp::Options,
        cache: &crate::request::Cache,
        digest: SourceDigest,
    ) -> Result<Option<Self>> {
        let Some((dir, limits)) = cache_policy_parts(cache) else {
            return Ok(None);
        };
        let initial_digest = if !limits.enabled() {
            None
        } else {
            match digest {
                SourceDigest::Known(known) => known,
                SourceDigest::ReadNow => key::Sources::read_rereadable(spec, cfg, options)
                    .ok()
                    .map(|sources| sources.digest()),
            }
        };
        Ok(Some(Self {
            root: resolve(dir)?,
            spec: spec.to_owned(),
            cfg: cfg.to_owned(),
            options: options.clone(),
            initial_digest,
            limits,
        }))
    }

    /// This check's pre-compile cache key for `input` and `plan`, none when its key cannot be
    /// computed or when any source file changed on disk since startup began, which leaves the
    /// check uncached
    pub(crate) fn input_key(
        &self,
        input: &CompilerInput<'_>,
        plan: CompilePlan,
    ) -> Option<InputKey<'_>> {
        let initial = self.initial_digest?;
        let sources = key::Sources::read_rereadable(&self.spec, &self.cfg, &self.options).ok()?;
        if sources.digest() != initial {
            return None;
        }
        let key = sources.input_key(input, plan).ok()?;
        // feed_compiler_input hashes CheckerOptions, including expansion policy
        // bind this lookup to that snapshot, not another run of the same sources
        Some(InputKey {
            store: self,
            key,
            startup: input.identity.id,
            successor_sink: plan.successor_sink,
        })
    }

    /// This check's entry for `package`, none when its key cannot be computed or when any source
    /// file changed on disk since startup began, which leaves the check uncached
    pub(crate) fn keyed<'s>(
        &'s self,
        input: &CompilerInput<'_>,
        plan: CompilePlan,
        package: &'s CompiledPackage,
    ) -> Option<Keyed<'s>> {
        self.input_key(input, plan)?.bind(input, package)
    }

    /// Persists a lazily compiled `traced` image into the existing cached `.wscode` entry under
    /// `key` and refreshes its paired `.wsmeta` checksum, respecting cache limits, source
    /// immutability, and atomic replacement. Returns `true` when the on-disk `.wscode` entry now
    /// carries compiled trace walks (whether newly upgraded or already present)
    pub(crate) fn persist_traced(
        &self,
        key: &Key,
        traced: warpspec_cranelift::TracedImage,
        package: Option<&CompiledPackage>,
    ) -> bool {
        if !self.limits.keeps_images() || self.initial_digest.is_none() {
            return false;
        }
        let Ok(sources) = key::Sources::read_rereadable(&self.spec, &self.cfg, &self.options)
        else {
            return false;
        };
        if Some(sources.digest()) != self.initial_digest {
            return false;
        }
        let upgraded = {
            let Ok(_lock) = lock(&self.root, false) else {
                return false;
            };
            let Ok(_publish_lock) = lock_publish(&self.root) else {
                return false;
            };
            let Ok(bytes) = read(&self.root, key) else {
                return false;
            };
            // SAFETY: only load this user's compiler cache for the freshly computed key
            let Ok(mut artifact) = (unsafe { Artifact::decode(&bytes, key.bytes()) }) else {
                return false;
            };
            if let Some(m) = package.and_then(CompiledPackage::lir)
                && !artifact.matches_module(m)
            {
                return false;
            }
            let old_sha: [u8; 32] = Sha256::digest(&bytes).into();
            if artifact.model.has_traced() {
                let meta_matches = read_meta_bytes(&self.root, key)
                    .ok()
                    .and_then(|meta| decode_meta(key, &meta))
                    .is_some_and(|cached| cached.wscode_sha256 == old_sha);
                if meta_matches {
                    return true;
                }
                let Some(encoded_meta) = package.and_then(|pkg| build_jit_meta(key, pkg, &bytes))
                else {
                    return false;
                };
                let pair_bytes = (bytes.len() as u64).saturating_add(encoded_meta.len() as u64);
                if !self.limits.fits_budget(pair_bytes) {
                    return false;
                }
                return write_meta_bytes(&self.root, key, &encoded_meta);
            }
            let Ok(model) = artifact.model.with_traced(traced) else {
                return false;
            };
            artifact.model = model;
            let Ok(encoded) = artifact.encode(key.bytes()) else {
                return false;
            };
            if encoded.len() > (512 << 20) {
                return false;
            }
            let Some(encoded_meta) = build_refreshed_jit_meta(&self.root, key, old_sha, &encoded)
                .or_else(|| package.and_then(|pkg| build_jit_meta(key, pkg, &encoded)))
            else {
                return false;
            };
            let pair_bytes = (encoded.len() as u64).saturating_add(encoded_meta.len() as u64);
            if !self.limits.fits_budget(pair_bytes) {
                return false;
            }
            let code = CacheDir::under(&self.root, "v1/code");
            if code.ensure_dir().is_err() {
                return false;
            }
            if code
                .write_atomic(format!("{key}.wscode"), &encoded, Replace::Any)
                .is_err()
            {
                return false;
            }
            write_meta_bytes(&self.root, key, &encoded_meta)
        };
        if !upgraded {
            return false;
        }
        self.limits.trim(&self.root);
        let Ok(_lock) = lock(&self.root, false) else {
            return false;
        };
        CacheDir::under(&self.root, "v1/code")
            .open_regular(format!("{key}.wscode"))
            .is_ok()
            && CacheDir::under(&self.root, "v1/meta")
                .open_regular(format!("{key}.wsmeta"))
                .is_ok()
    }

    /// Persists verified pure-startup metadata from the loader's recorded [`SourceDeps`] so a
    /// later warm run on unchanged sources can load the cached JIT model without repeating
    /// syntax checking and interpreter startup
    pub(crate) fn write_warm_startup(
        &self,
        flags: CompileOptions,
        code_key: &Key,
        deps: &warpspec_interp::SourceDeps,
        mut meta: WarmStartupMeta,
    ) {
        if !self.limits.keeps_images() || self.initial_digest.is_none() {
            return;
        }
        let Ok(sources) = key::Sources::read_rereadable(&self.spec, &self.cfg, &self.options)
        else {
            return;
        };
        if Some(sources.digest()) != self.initial_digest {
            return;
        }
        // bind the pre-startup key to the exact bytes startup loaded, and require them to match
        // the verified rereadable snapshot so no mid-run edit can key an old pass under new bytes
        let root_digest: [u8; 32] = Sha256::digest(&deps.root_bytes).into();
        let cfg_digest: [u8; 32] = Sha256::digest(&deps.cfg_bytes).into();
        if root_digest != sources.spec_digest() || cfg_digest != sources.cfg_digest() {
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
        let Ok(encoded) = encode_warm(&source_key, code_key, &meta) else {
            return;
        };
        if encoded.len() > MAX_WARM_BYTES {
            return;
        }
        let wrote = {
            let Ok(_lock) = lock(&self.root, false) else {
                return;
            };
            let dir = CacheDir::under(&self.root, "v1/warm");
            let name = format!("{source_key}.wswarm");
            if read_warm_bytes(&self.root, &source_key).is_ok_and(|existing| existing == encoded) {
                if let Ok(file) = dir.open_regular(&name) {
                    warpspec_cachefile::touch_if_stale(&file);
                }
                false
            } else if dir.ensure_dir().is_ok() {
                dir.write_atomic(name, &encoded, Replace::Any).is_ok()
            } else {
                false
            }
        };
        if wrote {
            self.limits.trim(&self.root);
        }
    }
}

/// Probes `v1/warm/` for a verified pure-startup entry matching `spec`, `cfg`, `options`, and
/// `flags` using only plain file reads and SHA-256 verification (never invoking `warpspec-syntax`
/// or `warpspec-interp`), then loads and validates its paired `.wscode` and `.wsmeta`
pub(crate) fn load_warm_startup(
    spec: &Path,
    cfg: &Path,
    options: &warpspec_interp::Options,
    flags: CompileOptions,
    cache: &crate::request::Cache,
    _pinned: &Pinned,
    require_traced_for_walk: bool,
) -> Option<LoadedWarmStartup> {
    if flags.max_code_bytes.is_some() {
        return None;
    }
    let (dir, limits) = cache_policy_parts(cache)?;
    if !limits.keeps_images() {
        return None;
    }
    let root = resolve(dir).ok()?;
    let source_key = key::pre_startup_key(spec, cfg, options, flags).ok()?;
    let _lock = lock(&root, false).ok()?;
    let warm_bytes = read_warm_bytes(&root, &source_key).ok()?;
    let warm = decode_warm(&source_key, &warm_bytes)?;
    for (path, expected_sha) in &warm.modules {
        let bytes = std::fs::read(path).ok()?;
        let actual: [u8; 32] = Sha256::digest(&bytes).into();
        if actual != *expected_sha {
            return None;
        }
    }
    for shadow in &warm.absent_shadows {
        match std::fs::symlink_metadata(shadow) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            _ => return None,
        }
    }
    let code_key = Key::parse(&warm.code_key)?;
    let startup = StartupIdentity {
        id: warpspec_abi::wire::claim::StartupId::fresh(),
        name: warm.name.clone(),
    };
    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let WarmLookup::Hit(jit) = load_warm_jit_locked(&root, &code_key, startup, request, flags)
    else {
        return None;
    };
    if require_traced_for_walk
        && jit.model.meta.tlc_action_ids.len() > 1
        && jit.model.has_slots()
        && !jit.artifact.model.has_traced()
    {
        return None;
    }
    let warm_dir = CacheDir::under(&root, "v1/warm");
    if let Ok(file) = warm_dir.open_regular(format!("{source_key}.wswarm")) {
        warpspec_cachefile::touch_if_stale(&file);
    }
    Some(LoadedWarmStartup { warm, jit: *jit })
}

/// Directory and limits configured by `cache`, none when caching is bypassed
fn cache_policy_parts(cache: &crate::request::Cache) -> Option<(Option<PathBuf>, Limits)> {
    let (dir, limit) = match &cache.policy {
        CachePolicy::Bypass => return None,
        CachePolicy::Default => (None, None),
        CachePolicy::Directory { dir, limit, .. } => (Some(dir.clone()), limit.map(|v| v.0)),
        CachePolicy::Limit { limit, .. } => (None, Some(*limit)),
    };
    Some((dir, Limits::new(limit, cache.code_limit)))
}

/// Whether `backend` may read or write a code or runner cache entry under `limits`, so a
/// pre-startup source digest is needed before startup runs
fn needs_code_key(backend: crate::request::Backend, limits: Limits) -> bool {
    use crate::request::{Backend, Cpu};
    match backend {
        Backend::Cpu(Cpu::Interp)
        | Backend::Automatic {
            cpu: Cpu::Interp, ..
        }
        | Backend::Gpu { .. } => false,
        Backend::Cpu(Cpu::Auto | Cpu::Jit)
        | Backend::Automatic {
            cpu: Cpu::Auto | Cpu::Jit,
            ..
        } => limits.keeps_images(),
        Backend::Cpu(Cpu::Rustc)
        | Backend::Automatic {
            cpu: Cpu::Rustc, ..
        } => limits.enabled(),
    }
}

/// How a [`Store`] receives its pre-startup source digest
pub(crate) enum SourceDigest {
    /// Reuse a digest already snapshotted before startup (or skip when none is available)
    Known(Option<[u8; 32]>),
    /// Read the sources once on demand if the cache keeps images or runners
    ReadNow,
}

/// One check's pre-compile cache key, computed once from its verified pre-startup sources and
/// startup input so a warm JIT cache hit can skip racing tier 0 and later bind the compiled
/// package without rereading the source files
pub(crate) struct InputKey<'s> {
    store: &'s Store,
    key: Key,
    startup: StartupId,
    successor_sink: SuccessorSink,
}

/// Outcome of probing the warm JIT cache for an input key
pub(crate) enum WarmLookup {
    /// Both `.wscode` and `.wsmeta` validated and fit the requested compile budgets
    Hit(Box<WarmJit>),
    /// Validated cached metadata requires more temporaries than `opts.max_temps` allows, so
    /// the caller must compile under `opts` (preserving automatic fallback or requested limits)
    BudgetExceeded,
    /// Missing, corrupt, incompatible, or disabled warm entry; fall back to compiling
    Miss,
}

impl<'s> InputKey<'s> {
    /// The pre-compile cache key
    pub(crate) fn key(&self) -> &Key {
        &self.key
    }

    /// Whether a cached model's temporary count exceeds `opts.max_temps`
    fn exceeds_temp_budget(temps: usize, opts: CompileOptions) -> bool {
        opts.max_temps.is_some_and(|limit| {
            let ceiling = match limit {
                warpspec_gen::pipeline::types::GenerationLimit::Automatic(n)
                | warpspec_gen::pipeline::types::GenerationLimit::Requested(n) => n.get(),
            };
            temps as u64 > ceiling
        })
    }

    /// Whether the code cache already holds a valid current-target `.wscode` image for this key
    /// that fits within `opts` (with no `max_code_bytes` limit, and when `opts.max_temps` is set,
    /// with paired validated `.wsmeta` proving the cached temporary count fits the budget)
    pub(crate) fn has_cached_image(&self, opts: CompileOptions) -> bool {
        if !self.store.limits.keeps_images() || opts.max_code_bytes.is_some() {
            return false;
        }
        let Ok(_lock) = lock(&self.store.root, false) else {
            return false;
        };
        let Ok(bytes) = read(&self.store.root, &self.key) else {
            return false;
        };
        if !matches!(
            Artifact::inspect(&bytes, self.key.bytes()),
            Ok(Compatibility::Native)
        ) {
            return false;
        }
        // when `opts.max_temps` is set, require paired validated metadata proving the cached
        // image fits the budget; missing, corrupt, or mismatched metadata keeps tier 0 alive
        if opts.max_temps.is_some() {
            let Ok(meta_bytes) = read_meta_bytes(&self.store.root, &self.key) else {
                return false;
            };
            let Some(cached) = decode_meta(&self.key, &meta_bytes) else {
                return false;
            };
            if cached.wscode_sha256 != <[u8; 32]>::from(Sha256::digest(&bytes))
                || Self::exceeds_temp_budget(cached.temps, opts)
            {
                return false;
            }
        }
        true
    }

    /// Loads a validated warm JIT `.wscode` image and its paired metadata for `input`, returning
    /// [`WarmLookup::BudgetExceeded`] when the cached model exceeds `opts.max_temps`, or
    /// [`WarmLookup::Miss`] when either file is missing, corrupt, mismatched, or incompatible so
    /// the caller cleanly falls back to compiling
    pub(crate) fn warm_jit(&self, input: &CompilerInput<'_>, opts: CompileOptions) -> WarmLookup {
        if !self.store.limits.keeps_images() || opts.max_code_bytes.is_some() {
            return WarmLookup::Miss;
        }
        if self.successor_sink
            != crate::dispatch::Engine::Jit
                .compilation(opts)
                .successor_sink
            || input.identity.id != self.startup
            || input.request != CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied))
        {
            return WarmLookup::Miss;
        }
        let Ok(_lock) = lock(&self.store.root, false) else {
            return WarmLookup::Miss;
        };
        load_warm_jit_locked(
            &self.store.root,
            &self.key,
            input.identity.clone(),
            input.request,
            opts,
        )
    }

    /// Binds this pre-compile key to `package` once it is verified against `input`, reusing
    /// the key without rereading source files
    pub(crate) fn bind<'p>(
        self,
        input: &CompilerInput<'_>,
        package: &'p CompiledPackage,
    ) -> Option<Keyed<'p>>
    where
        's: 'p,
    {
        if self.successor_sink != package.successor_sink()
            || input.identity.id != self.startup
            || package.startup() != input.identity
        {
            return None;
        }
        let module = package.lir()?;
        let runner_key = key::package_key(&self.key, package);
        Some(Keyed {
            store: self.store,
            code_key: self.key,
            runner_key,
            module,
            package,
        })
    }
}

fn load_warm_jit_locked(
    root: &Path,
    key: &Key,
    startup: StartupIdentity,
    request: CompileRequest,
    opts: CompileOptions,
) -> WarmLookup {
    let Ok(wscode_bytes) = read(root, key) else {
        return WarmLookup::Miss;
    };
    let Ok(meta_bytes) = read_meta_bytes(root, key) else {
        return WarmLookup::Miss;
    };
    let Some(cached) = decode_meta(key, &meta_bytes) else {
        return WarmLookup::Miss;
    };
    let actual_sha: [u8; 32] = Sha256::digest(&wscode_bytes).into();
    if cached.wscode_sha256 != actual_sha {
        return WarmLookup::Miss;
    }
    if InputKey::exceeds_temp_budget(cached.temps, opts) {
        return WarmLookup::BudgetExceeded;
    }
    if cached.meta.name != startup.name
        || cached.meta.words != cached.layout.words()
        || cached.meta.tlc_action_ids.len() != cached.layout.slot_names().len()
        || cached.meta.uses_intern != cached.intern.is_some()
        || (cached.layout.uses_intern() && cached.intern.is_none())
        || cached.meta.inv_eval_error != warpspec_abi::INV_EVAL_ERROR
        || cached.meta.inv_overflow != warpspec_abi::INV_OVERFLOW
        || cached.meta.dropped_checks
        || matches!(cached.meta.pruned, Pruned::Skipped)
        || cached.meta.runtime.is_some()
    {
        return WarmLookup::Miss;
    }
    match &cached.meta.liveness {
        Some(Liveness::Lowered(live)) => {
            if live.check().is_err() {
                return WarmLookup::Miss;
            }
        }
        Some(Liveness::Unsupported(_)) => return WarmLookup::Miss,
        None => {}
    }
    let Ok(artifact_id) = ArtifactId::from_hex(&cached.module_digest) else {
        return WarmLookup::Miss;
    };
    // SAFETY: only load this user's compiler cache for the freshly computed key after
    // verifying the paired metadata checksum and `.wscode` SHA-256
    let Ok(artifact) = (unsafe { Artifact::decode(&wscode_bytes, key.bytes()) }) else {
        return WarmLookup::Miss;
    };
    let img_meta = artifact.model.meta();
    let expected_layout_id = LayoutId::for_model(&cached.layout, cached.intern.as_ref());
    if img_meta.words as usize != cached.meta.words
        || img_meta.check_deadlock != cached.meta.check_deadlock
        || img_meta.view != cached.meta.view
        || img_meta.symmetry != cached.meta.symmetry
        || img_meta.init != cached.meta.init
        || img_meta.init_generated != cached.meta.init_generated
        || img_meta.init_at != cached.meta.init_at
        || img_meta.view_init_error() != cached.meta.view_init_error
        || img_meta.pruned_checks != cached.meta.pruned.codes().is_some()
        || cached.meta.pruned.codes().is_some_and(|codes| {
            !img_meta.pruned_lowered
                || img_meta.init_pruned != codes.init
                || img_meta.pruned_property != codes.property
                || img_meta.pruned_truncated != codes.truncated
        })
        || img_meta.tlc_action_ids != cached.meta.tlc_action_ids
        || img_meta.init_stop != cached.init_stop
        || img_meta.unkeyed_init != cached.unkeyed_init
        || img_meta.runtime
        || img_meta.layout != Some(expected_layout_id)
        || artifact.live.is_some() != matches!(cached.meta.liveness, Some(Liveness::Lowered(_)))
    {
        return WarmLookup::Miss;
    }
    let code_dir = CacheDir::under(root, "v1/code");
    if let Ok(file) = code_dir.open_regular(format!("{key}.wscode")) {
        warpspec_cachefile::touch_if_stale(&file);
    }
    let meta_dir = CacheDir::under(root, "v1/meta");
    if let Ok(file) = meta_dir.open_regular(format!("{key}.wsmeta")) {
        warpspec_cachefile::touch_if_stale(&file);
    }
    let model = CachedModel {
        startup,
        request,
        artifact_id,
        meta: cached.meta,
        layout: cached.layout,
        intern: cached.intern,
        init_stop: cached.init_stop,
        init_replay: img_meta.init_replay,
        unkeyed_init: cached.unkeyed_init,
        checks_liveness: cached.checks_liveness,
        module_digest: cached.module_digest,
        slot_famw: cached.slot_famw,
        arena: None,
    };
    let code = CodeUse {
        key: key.clone(),
        hit: true,
        dir: code_dir.path(),
    };
    WarmLookup::Hit(Box::new(WarmJit {
        artifact,
        model,
        code,
    }))
}

/// The entry a check's compiled code came from, as its report names it
#[derive(Clone)]
pub(crate) struct CodeUse {
    pub(crate) key: Key,
    /// The cache already held the code, so nothing was compiled
    pub(crate) hit: bool,
    /// The code image area for a JIT image, or a runner's own entry directory
    pub(crate) dir: PathBuf,
}

/// One check's compiled package under its cache keys
pub(crate) struct Keyed<'s> {
    module: &'s VerifiedModule,
    package: &'s CompiledPackage,
    store: &'s Store,
    /// Pre-compile key for JIT `.wscode` images (verified against `module` on decode)
    code_key: Key,
    /// Package-bound key for cached rustc runners
    runner_key: Key,
}

/// The area cached rustc runners live in, one directory per key
const MODELS: &str = "v1/models";
/// The ownership stamp of a runner's entry directory, as [`eviction::scan`] reads it
const MODEL_MARKER: &str = ".warpspec-model";
/// What a complete runner entry holds beside its runner: its key, its model's label and the
/// runner's bytes, hashed, so a runner cut short, damaged or built from other code is built
/// again rather than run
const RUNNER_STAMP: &str = ".warpspec-runner";

impl Keyed<'_> {
    /// The compiled package bound to this cache key
    pub(crate) fn package(&self) -> &CompiledPackage {
        self.package
    }

    /// The JIT code image the cache already holds, none on a miss: a warm check starts its
    /// search without compiling native code
    pub(crate) fn cached(&self) -> Option<(Artifact, CodeUse)> {
        self.cached_inner(false)
    }

    /// As [`Self::cached`], requiring precompiled trace walks when the module defines slot
    /// functions
    pub(crate) fn cached_with_traced(&self) -> Option<(Artifact, CodeUse)> {
        self.cached_inner(true)
    }

    fn cached_inner(&self, require_traced: bool) -> Option<(Artifact, CodeUse)> {
        let store = self.store;
        if !store.limits.keeps_images() {
            return None;
        }
        let (artifact, wscode_bytes) =
            hit(&store.root, &self.code_key, self.module, require_traced).ok()??;
        let wrote_meta = sync_jit_meta(
            &store.root,
            &self.code_key,
            self.module,
            self.package,
            &wscode_bytes,
        );
        if wrote_meta {
            store.limits.trim(&store.root);
        }
        Some((artifact, self.image_use(true)))
    }

    fn image_use(&self, hit: bool) -> CodeUse {
        CodeUse {
            key: self.code_key.clone(),
            hit,
            dir: CacheDir::under(&self.store.root, "v1/code").path(),
        }
    }

    /// The JIT code image of `package`, from the cache or compiled and written there; none
    /// when the code cache is off or cannot be used, which leaves the JIT to compile it
    pub(crate) fn image(&self) -> Option<(Artifact, CodeUse)> {
        self.image_inner(false)
    }

    /// As [`Self::image`], compiling and persisting trace walks alongside the model image so
    /// warm walks skip recompiling `TraceWalk::Ordered`
    pub(crate) fn image_with_traced(&self) -> Option<(Artifact, CodeUse)> {
        self.image_inner(true)
    }

    fn image_inner(&self, include_traced: bool) -> Option<(Artifact, CodeUse)> {
        let store = self.store;
        if !store.limits.keeps_images() {
            return None;
        }
        let (artifact, hit) = cached_image(
            &store.root,
            &self.code_key,
            self.package,
            store.limits,
            include_traced,
        )
        .ok()?;
        Some((artifact, self.image_use(hit)))
    }

    /// Whether rustc runners may be kept ([`Store::keeps_runners`])
    pub(crate) fn keeps_runners(&self) -> bool {
        self.store.keeps_runners()
    }

    /// The runner of `source`, from the cache or built under the cache's shared target
    /// directory and kept in the entry; the layout stays locked shared until the runner is
    /// dropped, so no trim removes it while it runs
    pub(crate) fn runner(&self, source: &rustc::Source) -> Result<HeldRunner<'_>> {
        let store = self.store;
        let guard = lock(&store.root, false)?;
        let name = self.runner_key.to_string();
        let dir = CacheDir::under(&store.root, Path::new(MODELS).join(&name));
        let exe = format!("runner{}", std::env::consts::EXE_SUFFIX);
        let marker = format!("warpspec-model\n{name}\n");
        let code = |hit| CodeUse {
            key: self.runner_key.clone(),
            hit,
            dir: dir.path(),
        };
        let held = |runner, hit| HeldRunner {
            runner,
            code: code(hit),
            written: (!hit).then_some(store),
            guard: Some(guard),
        };
        let path = dir.path().join(&exe);
        // a complete entry is one whose stamp names this key, this model and the runner's bytes
        let stamped = || {
            read_text(&dir, MODEL_MARKER).is_some_and(|m| m == marker)
                && read_bytes(&dir, &exe).is_some_and(|bytes| {
                    read_text(&dir, RUNNER_STAMP).is_some_and(|s| {
                        s == runner_stamp(&self.runner_key, source.label(), &bytes)
                    })
                })
        };
        if stamped() {
            warpspec_cachefile::touch_if_stale(&dir.open_regular(&exe)?);
            return Ok(held(source.runner_at(path), true));
        }
        let work = RunnerDir::open(Some(store))?;
        // every check building this key shares the build lock, which spans claiming the entry,
        // building and stamping, so a check that lost the race reuses the winner's runner
        // rather than replace it under a running check or stamp bytes it did not write
        let built = source.build_or_reuse(
            work.path(),
            || {
                // claim a new directory under the build lock before publishing any runner
                if dir.create_dir()? {
                    dir.write_atomic(MODEL_MARKER, marker.as_bytes(), Replace::Any)?;
                } else if read_text(&dir, MODEL_MARKER).is_none_or(|m| m != marker) {
                    return Err(eyre!(
                        "{} is not a warpspec runner directory",
                        dir.path().display()
                    ));
                }
                Ok(stamped().then(|| path.clone()))
            },
            |built, _| {
                dir.copy_atomic(built, &exe, Replace::Any)?;
                // the stamp hashes the bytes the entry holds, not the ones cargo wrote
                let bytes =
                    read_bytes(&dir, &exe).ok_or_else(|| eyre!("read the cached runner"))?;
                dir.write_atomic(
                    RUNNER_STAMP,
                    runner_stamp(&self.runner_key, source.label(), &bytes).as_bytes(),
                    Replace::Any,
                )?;
                Ok(path.clone())
            },
        )?;
        Ok(match built {
            rustc::Built::Reused(runner) => held(runner, true),
            rustc::Built::Compiled(runner) => held(runner, false),
        })
    }
}

/// A rustc runner a check runs from the cache, which keeps the layout locked shared until
/// dropped and then trims the cache when the check wrote it
pub(crate) struct HeldRunner<'s> {
    pub(crate) runner: rustc::Runner,
    pub(crate) code: CodeUse,
    /// The store to trim once the runner is done, when this check wrote it
    written: Option<&'s Store>,
    guard: Option<LayoutLock>,
}

impl Drop for HeldRunner<'_> {
    fn drop(&mut self) {
        // the shared hold goes first, or the trim could never lock the layout
        drop(self.guard.take());
        if let Some(store) = self.written {
            store.limits.trim(&store.root);
        }
    }
}

fn read_text(dir: &CacheDir, name: &str) -> Option<String> {
    let mut text = String::new();
    dir.open_regular(name)
        .ok()?
        .take(1 << 10)
        .read_to_string(&mut text)
        .ok()?;
    Some(text)
}

fn read_bytes(dir: &CacheDir, name: &str) -> Option<Vec<u8>> {
    let mut bytes = vec![];
    (&dir.open_regular(name).ok()?)
        .read_to_end(&mut bytes)
        .ok()?;
    Some(bytes)
}

/// The stamp of a complete runner entry under `key` for the model labelled `label`
fn runner_stamp(key: &Key, label: &str, runner: &[u8]) -> String {
    use sha2::{Digest, Sha256};
    let mut hash = Sha256::new();
    for part in [key.bytes(), label.as_bytes(), runner] {
        hash.update((part.len() as u64).to_le_bytes());
        hash.update(part);
    }
    format!("warpspec-runner\n{:x}\n", hash.finalize())
}

impl Limits {
    fn enabled(self) -> bool {
        self.limit != Some(CacheLimit::Bytes(0))
    }

    fn keeps_images(self) -> bool {
        self.enabled() && self.code != CacheLimit::Bytes(0)
    }

    fn fits_budget(self, bytes: u64) -> bool {
        let fits = |limit| match limit {
            CacheLimit::Bytes(max) => bytes <= max,
            CacheLimit::Unlimited => true,
        };
        fits(self.code) && fits(self.limit.unwrap_or(DEFAULT_LIMIT))
    }

    fn new(limit: Option<CacheLimit>, code: Option<CacheLimit>) -> Self {
        Self {
            limit,
            code: code.unwrap_or(CacheLimit::Unlimited),
        }
    }

    pub(crate) fn environment() -> Result<Self> {
        let get =
            |key| crate::request::env_cache_limit(&|k| env::var_os(k), key).map_err(|e| eyre!(e));
        Ok(Self::new(
            get("WARPSPEC_CACHE_MAX")?,
            get("WARPSPEC_CODE_CACHE_MAX")?,
        ))
    }

    fn trim(self, root: &Path) {
        if let Ok(_lock) = lock(root, true) {
            for (limit, only_jit) in [
                (self.code, true),
                (self.limit.unwrap_or(DEFAULT_LIMIT), false),
            ] {
                if let CacheLimit::Bytes(bytes) = limit
                    && let Ok(mut entries) = eviction::scan(root)
                {
                    entries.retain(|e| {
                        !e.old
                            && if only_jit {
                                e.key.is_some() || e.meta_key.is_some() || e.warm_key.is_some()
                            } else {
                                e.area != eviction::Area::Nvrtc
                                    && (self.limit.is_some() || e.area != eviction::Area::Target)
                            }
                    });
                    let _ = eviction::trim(entries, eviction::Limit::Bytes(bytes), false);
                }
            }
        }
    }
}

/// Keep cleanup out of a running build, or own its temporary directory until exit
pub(crate) enum RunnerDir {
    Managed { path: PathBuf, _lock: LayoutLock },
    Temporary(tempfile::TempDir),
}

impl RunnerDir {
    /// The shared build directory of `store`, or a temporary one when there is no store or
    /// it keeps no runners ([`Store::keeps_runners`])
    pub(crate) fn open(store: Option<&Store>) -> Result<Self> {
        let Some(store) = store.filter(|s| s.keeps_runners()) else {
            return Ok(Self::Temporary(tempfile::tempdir()?));
        };
        let root = &store.root;
        let guard = lock(root, false)?;
        let name = crate::runner::runtime::Tree::hash();
        let dir = CacheDir::under(root, Path::new("v1/targets").join(name));
        let (marker, stamp) = eviction::target_stamp(name);
        // creating the directory and stamping it is one step to every other check, so none
        // finds it created but not yet stamped and refuses it as not warpspec's
        let creating = CacheDir::under(root, "v1").open_or_create_lock("targets.lock")?;
        creating.lock()?;
        if dir.create_dir()? {
            dir.write_atomic(marker, stamp.as_bytes(), Replace::Any)?;
        } else {
            let mut actual = String::new();
            dir.open_regular(marker)?.read_to_string(&mut actual)?;
            ensure!(actual == stamp, "not a warpspec runner directory");
        }
        Ok(Self::Managed {
            path: dir.path(),
            _lock: guard,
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
    pub(crate) fn build_scratch(
        store: Option<&Store>,
        source: &rustc::Source,
    ) -> Result<ScratchRunner> {
        let work = Self::open(store)?;
        let scratch = tempfile::tempdir()?;
        let runner = source.build_into(work.path(), |built, _| {
            let exe = scratch
                .path()
                .join(format!("runner{}", std::env::consts::EXE_SUFFIX));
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
pub(crate) mod test_support {
    use super::{Result, SourceDigest, Store};
    use crate::request::Request;
    use std::path::Path;

    /// Constructs a cache store for unit tests without holding the process-wide upgrade lock
    /// on the test binary directory, which `install::tests` acquires exclusively
    pub(crate) fn store_for_check(
        request: &Request,
        digest: SourceDigest,
    ) -> Result<Option<Store>> {
        let digest = if Store::wants_digest(request) {
            digest
        } else {
            SourceDigest::Known(None)
        };
        Store::for_model_unpinned(
            &request.spec,
            &request.cfg,
            &request.options,
            &request.effects.cache,
            digest,
        )
    }

    pub(crate) fn store_for_model(
        spec: &Path,
        cfg: &Path,
        options: &warpspec_interp::Options,
        cache: &crate::request::Cache,
    ) -> Result<Option<Store>> {
        Store::for_model_unpinned(spec, cfg, options, cache, SourceDigest::ReadNow)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn probing_cuda_caches_creates_no_directories() {
        let dir = tempfile::tempdir().unwrap();
        for (compiler, area) in [
            (CudaCompiler::DirectPtx, "v1/ptx"),
            (CudaCompiler::Nvrtc, "v1/cuda"),
        ] {
            let cache = kernel_dir(dir.path(), compiler);
            assert_eq!(cache.path(), dir.path().join(area));
            assert_eq!(
                cache.open_regular("missing.cubin").unwrap_err().kind(),
                std::io::ErrorKind::NotFound
            );
        }
        assert!(!dir.path().join("v1").exists());
    }

    #[test]
    fn a_dropped_lock_is_released_while_a_child_still_holds_its_file() {
        let dir = tempfile::tempdir().unwrap();
        let held = lock(dir.path(), false).unwrap();
        // a forked child shares the open file, as this duplicate does
        let child = held.0.try_clone().unwrap();
        assert!(lock(dir.path(), true).is_err());
        drop(held);
        let exclusive = lock(dir.path(), true).unwrap();
        drop((exclusive, child));
    }

    #[test]
    fn default_limit_evicts_an_oversized_kernel() {
        use std::{fs::File, io::Write};
        let dir = tempfile::tempdir().unwrap();
        let cache = kernel_dir(dir.path(), CudaCompiler::DirectPtx);
        cache.ensure_dir().unwrap();
        let path = cache.path().join(format!("{}.cubin", "c".repeat(64)));
        let mut file = File::create(&path).unwrap();
        file.write_all(b"WSCUBIN1\x7fELF").unwrap();
        file.set_len((128 << 20) + 1).unwrap();
        drop(file);
        let limits = Limits::new(None, None);
        let shared = lock(dir.path(), false).unwrap();
        limits.trim(dir.path());
        assert!(path.exists());
        drop(shared);
        limits.trim(dir.path());
        assert!(!path.exists());
    }

    #[test]
    fn cuda_writes_release_the_layout_before_trimming_both_compilers() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let mut store = Store {
            root: root.to_owned(),
            spec: PathBuf::new(),
            cfg: PathBuf::new(),
            options: Default::default(),
            initial_digest: None,
            limits: Limits::new(Some(CacheLimit::Bytes(0)), None),
        };
        assert!(store.cuda_session(CudaCompiler::DirectPtx).is_none());
        assert!(!root.join("v1").exists());
        store.limits = Limits::new(None, Some(CacheLimit::Bytes(0)));
        for compiler in [CudaCompiler::DirectPtx, CudaCompiler::Nvrtc] {
            let session = store.cuda_session(compiler).unwrap();
            assert!(lock(root, true).is_err());
            let dir = session.directory();
            dir.ensure_dir().unwrap();
            let name = format!("{}.cubin", "a".repeat(64));
            dir.write_atomic(name, b"WSCUBIN1\x7fELF", Replace::Any)
                .unwrap();
            session.written();
        }
        let entries = eviction::scan(root).unwrap();
        assert_eq!(entries.len(), 2);
        assert!(entries.iter().all(|e| e.key.is_none() && !e.old));

        store.limits = Limits::new(Some(CacheLimit::Bytes(1)), None);
        let session = store.cuda_session(CudaCompiler::Nvrtc).unwrap();
        drop(session);
        assert_eq!(eviction::scan(root).unwrap().len(), 2);
        let session = store.cuda_session(CudaCompiler::Nvrtc).unwrap();
        session
            .directory()
            .write_atomic(
                format!("{}.ptx", "b".repeat(64)),
                b"// warpspec-ptx-v1\n.version 8.0\n",
                Replace::Any,
            )
            .unwrap();
        session.written();
        assert!(eviction::scan(root).unwrap().is_empty());
    }

    #[test]
    fn mid_run_source_edit_disables_cache_keys_without_failing_in_memory_compile() {
        use warpspec_gen::pipeline::{CompileRequest, CompileTarget};
        use warpspec_interp::{EffectGrant, Options, RunConfig, StartupOutcome, startup};

        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let tla = root.join("M.tla");
        let cfg = root.join("M.cfg");
        let original = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 2) % 10\nInv == x # 5\n====\n";
        let edited = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 5) % 10\nInv == x # 5\n====\n";
        std::fs::write(&tla, original).unwrap();
        std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();

        let cache = crate::request::Cache {
            policy: CachePolicy::Directory {
                dir: root.join("cache"),
                dir_origin: crate::request::CacheOrigin::Flag,
                limit: None,
            },
            code_limit: None,
        };
        let store = test_support::store_for_model(&tla, &cfg, &Options::default(), &cache)
            .unwrap()
            .expect("cache enabled");
        let effects = crate::dispatch::CheckEffects::new().unwrap();
        startup(
            &tla,
            &cfg,
            RunConfig {
                grant: effects.grant(),
                limits: Default::default(),
                options: Options::default(),
            },
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("expected ready run");
                };
                let snap = ready.snapshot().unwrap().clone();
                let input = snap
                    .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                        EffectGrant::Denied,
                    )))
                    .unwrap();
                let plan = CompilePlan::default();
                let package = plan.compile(&input).unwrap();

                // unchanged sources produce both pre-compile and package-bound keys
                assert!(store.input_key(&input, plan).is_some());
                assert!(store.keyed(&input, plan, &package).is_some());
                let streaming = CompilePlan {
                    successor_sink: SuccessorSink::Streaming,
                    ..Default::default()
                };
                assert!(store.keyed(&input, streaming, &package).is_none());
                let streamed = streaming.compile(&input).unwrap();
                assert!(store.keyed(&input, streaming, &streamed).is_some());
                assert!(store.keyed(&input, plan, &streamed).is_none());

                // modifying the spec mid-run disables cache reads and writes for this run
                std::fs::write(&tla, edited).unwrap();
                assert!(store.input_key(&input, plan).is_none());
                assert!(store.keyed(&input, plan, &package).is_none());
                Ok(())
            },
        )
        .unwrap();
    }

    #[test]
    fn has_cached_image_requires_a_valid_native_wscode_artifact() {
        use warpspec_gen::pipeline::{CompileRequest, CompileTarget};
        use warpspec_interp::{EffectGrant, Options, RunConfig, StartupOutcome, startup};

        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let tla = root.join("M.tla");
        let cfg = root.join("M.cfg");
        std::fs::write(
            &tla,
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 3\n====\n",
        )
        .unwrap();
        std::fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();

        let cache = crate::request::Cache {
            policy: CachePolicy::Directory {
                dir: root.join("cache"),
                dir_origin: crate::request::CacheOrigin::Flag,
                limit: None,
            },
            code_limit: None,
        };
        let store = test_support::store_for_model(&tla, &cfg, &Options::default(), &cache)
            .unwrap()
            .expect("cache enabled");
        let effects = crate::dispatch::CheckEffects::new().unwrap();
        startup(
            &tla,
            &cfg,
            RunConfig {
                grant: effects.grant(),
                limits: Default::default(),
                options: Options::default(),
            },
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("expected ready run");
                };
                let snap = ready.snapshot().unwrap().clone();
                let input = snap
                    .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                        EffectGrant::Denied,
                    )))
                    .unwrap();
                let plan = crate::dispatch::Engine::Jit.compilation(CompileOptions::default());
                let package = plan.compile(&input).unwrap();
                let key = store.input_key(&input, plan).unwrap();
                assert!(!key.has_cached_image(CompileOptions::default()));

                // a corrupt or truncated .wscode file must not report as a valid warm image
                let code_dir = root.join("cache/v1/code");
                std::fs::create_dir_all(&code_dir).unwrap();
                let path = code_dir.join(format!("{}.wscode", key.key));
                std::fs::write(&path, b"corrupt truncated bytes").unwrap();
                assert!(!key.has_cached_image(CompileOptions::default()));

                // writing a real image makes has_cached_image() return true
                let keyed = key.bind(&input, &package).unwrap();
                let (_, used) = keyed.image().unwrap();
                assert!(!used.hit);
                let key2 = store.input_key(&input, plan).unwrap();
                assert!(key2.has_cached_image(CompileOptions::default()));
                Ok(())
            },
        )
        .unwrap();
    }

    #[test]
    fn has_cached_image_requires_valid_wsmeta_when_max_temps_is_set() {
        use std::num::NonZeroU64;
        use warpspec_gen::pipeline::{CompileRequest, CompileTarget, types::GenerationLimit};
        use warpspec_interp::{EffectGrant, Options, RunConfig, StartupOutcome, startup};

        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let tla = root.join("M.tla");
        let cfg = root.join("M.cfg");
        std::fs::write(
            &tla,
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 4\n====\n",
        )
        .unwrap();
        std::fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();

        let cache = crate::request::Cache {
            policy: CachePolicy::Directory {
                dir: root.join("cache"),
                dir_origin: crate::request::CacheOrigin::Flag,
                limit: None,
            },
            code_limit: None,
        };
        let store = test_support::store_for_model(&tla, &cfg, &Options::default(), &cache)
            .unwrap()
            .expect("cache enabled");
        let effects = crate::dispatch::CheckEffects::new().unwrap();
        startup(
            &tla,
            &cfg,
            RunConfig {
                grant: effects.grant(),
                limits: Default::default(),
                options: Options::default(),
            },
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("expected ready run");
                };
                let snap = ready.snapshot().unwrap().clone();
                let input = snap
                    .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                        EffectGrant::Denied,
                    )))
                    .unwrap();
                let plan = crate::dispatch::Engine::Jit.compilation(CompileOptions::default());
                let package = plan.compile(&input).unwrap();
                let key = store.input_key(&input, plan).unwrap();
                let key_hex = key.key.to_string();
                let keyed = key.bind(&input, &package).unwrap();
                let (_, used) = keyed.image().unwrap();
                assert!(!used.hit);

                let meta_path = root.join(format!("cache/v1/meta/{key_hex}.wsmeta"));
                let good_meta = std::fs::read(&meta_path).unwrap();
                let ceiling = NonZeroU64::new((package.temps() as u64).max(1)).unwrap();
                let within_auto = CompileOptions {
                    max_temps: Some(GenerationLimit::Automatic(ceiling)),
                    ..CompileOptions::default()
                };
                let within_requested = CompileOptions {
                    max_temps: Some(GenerationLimit::Requested(ceiling)),
                    ..CompileOptions::default()
                };
                let unbounded = CompileOptions {
                    max_temps: None,
                    ..CompileOptions::default()
                };

                let key2 = store.input_key(&input, plan).unwrap();

                // valid .wscode + valid .wsmeta within budget returns true
                assert!(key2.has_cached_image(within_auto));
                assert!(key2.has_cached_image(within_requested));
                assert!(key2.has_cached_image(unbounded));

                // missing .wsmeta with max_temps = Some(_) returns false (keeps tier 0 alive),
                // while max_temps = None still returns true
                std::fs::remove_file(&meta_path).unwrap();
                assert!(!key2.has_cached_image(within_auto));
                assert!(!key2.has_cached_image(within_requested));
                assert!(key2.has_cached_image(unbounded));

                // corrupt .wsmeta with max_temps = Some(_) also returns false, while
                // max_temps = None still returns true
                std::fs::write(&meta_path, b"corrupt wsmeta").unwrap();
                assert!(!key2.has_cached_image(within_auto));
                assert!(!key2.has_cached_image(within_requested));
                assert!(key2.has_cached_image(unbounded));

                // restoring valid .wsmeta restores the within-budget hit
                std::fs::write(&meta_path, &good_meta).unwrap();
                assert!(key2.has_cached_image(within_auto));
                assert!(key2.has_cached_image(within_requested));
                Ok(())
            },
        )
        .unwrap();
    }

    #[test]
    fn disabled_cache_skips_pre_startup_source_parsing() {
        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let pinned = crate::install::Pinned::acquire().unwrap();
        let zero = crate::request::Cache {
            policy: CachePolicy::Directory {
                dir: root.join("cache"),
                dir_origin: crate::request::CacheOrigin::Flag,
                limit: Some((CacheLimit::Bytes(0), crate::request::CacheOrigin::Flag)),
            },
            code_limit: None,
        };
        let store = Store::for_model(
            &root.join("Missing.tla"),
            &root.join("Missing.cfg"),
            &warpspec_interp::Options::default(),
            &zero,
            &pinned,
        )
        .unwrap()
        .expect("store constructed");
        assert!(store.initial_digest.is_none());
    }

    #[test]
    fn wants_digest_and_for_check_skip_backends_and_limits_without_code_keys() {
        use crate::request::{Backend, CacheOrigin, Cpu};
        use clap::Parser;

        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let pinned = crate::install::Pinned::acquire().unwrap();
        let make_request = |args: &[&str], vars: &[(&str, &str)]| {
            let cli = crate::request::Cli::try_parse_from(
                ["warpspec", "check", "Missing.tla"]
                    .into_iter()
                    .chain(args.iter().copied()),
            )
            .unwrap();
            let crate::request::Cmd::Check(c) = cli.cmd else {
                panic!("expected check");
            };
            let mut req = c
                .try_into_request_with(|key| {
                    vars.iter()
                        .find(|(k, _)| *k == key)
                        .map(|(_, v)| std::ffi::OsString::from(*v))
                })
                .unwrap();
            req.spec = root.join("Missing.tla");
            req.cfg = root.join("Missing.cfg");
            req.effects.cache.policy = match req.effects.cache.policy {
                CachePolicy::Bypass => CachePolicy::Bypass,
                CachePolicy::Default => CachePolicy::Directory {
                    dir: root.join("cache"),
                    dir_origin: CacheOrigin::Flag,
                    limit: None,
                },
                CachePolicy::Limit { limit, origin } => CachePolicy::Directory {
                    dir: root.join("cache"),
                    dir_origin: CacheOrigin::Flag,
                    limit: Some((limit, origin)),
                },
                other => other,
            };
            req
        };

        // Backend::Cpu(Cpu::Interp) and Backend::Automatic { cpu: Cpu::Interp, .. }
        for req in [
            make_request(&["--cpu", "--cpu-backend", "interp"], &[]),
            make_request(&["--cpu-backend", "interp"], &[]),
            make_request(&[], &[("WARPSPEC_CPU_BACKEND", "interp")]),
        ] {
            assert!(!Store::wants_digest(&req), "{:?}", req.backend);
            let store = Store::for_check(&req, SourceDigest::ReadNow, &pinned)
                .unwrap()
                .expect("store constructed");
            assert!(store.initial_digest.is_none());
        }

        // forced Backend::Gpu never calls Store::input_key, though it still builds a Store for
        // cuda_session
        let gpu_req = make_request(&["--gpu"], &[]);
        assert!(matches!(gpu_req.backend, Backend::Gpu { .. }));
        assert!(!Store::wants_digest(&gpu_req));
        let gpu_store = Store::for_check(&gpu_req, SourceDigest::ReadNow, &pinned)
            .unwrap()
            .expect("gpu store constructed");
        assert!(gpu_store.initial_digest.is_none());

        // JIT and Automatic(Auto/Jit) with WARPSPEC_CODE_CACHE_MAX=0 skip code keys
        for args in [
            &["--cpu", "--cpu-backend", "jit"][..],
            &["--cpu-backend", "jit"][..],
            &["--cpu"][..],
            &[][..],
        ] {
            let req = make_request(args, &[("WARPSPEC_CODE_CACHE_MAX", "0")]);
            assert!(!Store::wants_digest(&req), "{args:?}");
            let store = Store::for_check(&req, SourceDigest::ReadNow, &pinned)
                .unwrap()
                .expect("store constructed");
            assert!(store.initial_digest.is_none());
        }

        // rustc still needs a code key when only WARPSPEC_CODE_CACHE_MAX=0 disables JIT images
        let rustc_req = make_request(
            &["--cpu", "--cpu-backend", "rustc"],
            &[("WARPSPEC_CODE_CACHE_MAX", "0")],
        );
        assert!(matches!(rustc_req.backend, Backend::Cpu(Cpu::Rustc)));
        assert!(Store::wants_digest(&rustc_req));

        // disabled caches and zero cache limits never want a digest
        let bypass = make_request(&["--no-cache"], &[]);
        assert!(!Store::wants_digest(&bypass));
        assert!(
            Store::for_check(&bypass, SourceDigest::ReadNow, &pinned)
                .unwrap()
                .is_none()
        );
        let zero_limit = make_request(
            &["--cpu", "--cpu-backend", "rustc", "--cache-max", "0"],
            &[],
        );
        assert!(!Store::wants_digest(&zero_limit));

        // default JIT / Automatic(Auto) with cache enabled wants a digest
        let default_req = make_request(&[], &[]);
        assert!(Store::wants_digest(&default_req));
    }

    #[test]
    fn warm_jit_validates_metadata_checksum_and_wscode_hash() {
        use warpspec_gen::pipeline::{CompileRequest, CompileTarget};
        use warpspec_interp::{EffectGrant, Options, RunConfig, StartupOutcome, startup};

        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let tla = root.join("M.tla");
        let cfg = root.join("M.cfg");
        std::fs::write(
            &tla,
            r"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == (x = 0) \/ (x = 1) \/ (x = 2) \/ (x = 1 \div 0)
Next == x' = (x + 1) % 4
Keep == x % 2 = 0
Inv == x # 1
====
",
        )
        .unwrap();
        std::fs::write(
            &cfg,
            "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\n",
        )
        .unwrap();

        let cache = crate::request::Cache {
            policy: CachePolicy::Directory {
                dir: root.join("cache"),
                dir_origin: crate::request::CacheOrigin::Flag,
                limit: None,
            },
            code_limit: None,
        };
        let store = test_support::store_for_model(&tla, &cfg, &Options::default(), &cache)
            .unwrap()
            .expect("cache enabled");
        let effects = crate::dispatch::CheckEffects::new().unwrap();
        startup(
            &tla,
            &cfg,
            RunConfig {
                grant: effects.grant(),
                limits: Default::default(),
                options: Options::default(),
            },
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("expected ready run");
                };
                let snap = ready.snapshot().unwrap().clone();
                let input = snap
                    .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                        EffectGrant::Denied,
                    )))
                    .unwrap();
                let plan = crate::dispatch::Engine::Jit.compilation(CompileOptions::default());
                let package = plan.compile(&input).unwrap();
                let key = store.input_key(&input, plan).unwrap();
                let key_hex = key.key.to_string();
                assert!(matches!(
                    key.warm_jit(&input, CompileOptions::default()),
                    WarmLookup::Miss
                ));

                // writing the JIT image also writes its paired validated metadata
                let keyed = key.bind(&input, &package).unwrap();
                let (_, used) = keyed.image().unwrap();
                assert!(!used.hit);
                let meta_path = root.join(format!("cache/v1/meta/{key_hex}.wsmeta"));
                let code_path = root.join(format!("cache/v1/code/{key_hex}.wscode"));
                assert!(meta_path.is_file());
                assert!(code_path.is_file());

                let key2 = store.input_key(&input, plan).unwrap();
                let WarmLookup::Hit(warm) = key2.warm_jit(&input, CompileOptions::default()) else {
                    panic!("expected warm JIT cache hit");
                };
                assert!(warm.code.hit);
                assert_eq!(warm.model.words(), package.words());
                assert_eq!(warm.model.artifact_id(), package.artifact_id());

                // a tighter --max-temps limit than the cached model's temporaries refuses the warm hit
                // and keeps `has_cached_image` false so tier 0 is not cancelled on automatic paths
                if package.temps() > 1 {
                    let tighter = CompileOptions {
                        max_temps: Some(warpspec_gen::pipeline::types::GenerationLimit::Automatic(
                            std::num::NonZeroU64::new(1).unwrap(),
                        )),
                        ..CompileOptions::default()
                    };
                    assert!(matches!(
                        key2.warm_jit(&input, tighter),
                        WarmLookup::BudgetExceeded
                    ));
                    assert!(
                        !key2.has_cached_image(tighter),
                        "tighter max_temps must not treat cached image as a warm hit"
                    );
                    assert!(key2.has_cached_image(CompileOptions::default()));
                }

                let good_meta = std::fs::read(&meta_path).unwrap();
                // a valid checksum does not prove the two files describe the same Init
                let mut altered = decode_meta(key2.key(), &good_meta).unwrap();
                let Pruned::Checked(codes) = &mut altered.meta.pruned else {
                    panic!("missing pruned checks");
                };
                assert_eq!(codes.init, [1]);
                codes.init.clear();
                std::fs::write(&meta_path, encode_meta(key2.key(), &altered).unwrap()).unwrap();
                assert!(matches!(
                    key2.warm_jit(&input, CompileOptions::default()),
                    WarmLookup::Miss
                ));

                // corrupting the metadata bytes makes warm_jit return Miss
                let mut bad_meta = good_meta.clone();
                let last = bad_meta.len() - 1;
                bad_meta[last] ^= 0xff;
                std::fs::write(&meta_path, &bad_meta).unwrap();
                assert!(matches!(
                    key2.warm_jit(&input, CompileOptions::default()),
                    WarmLookup::Miss
                ));

                // removing metadata makes warm_jit return Miss; restoring it restores the hit
                std::fs::remove_file(&meta_path).unwrap();
                assert!(matches!(
                    key2.warm_jit(&input, CompileOptions::default()),
                    WarmLookup::Miss
                ));
                std::fs::write(&meta_path, &good_meta).unwrap();
                assert!(matches!(
                    key2.warm_jit(&input, CompileOptions::default()),
                    WarmLookup::Hit(_)
                ));

                // corrupting .wscode breaks the wscode_sha256 binding
                let good_code = std::fs::read(&code_path).unwrap();
                std::fs::write(&code_path, b"corrupt").unwrap();
                assert!(matches!(
                    key2.warm_jit(&input, CompileOptions::default()),
                    WarmLookup::Miss
                ));
                std::fs::write(&code_path, &good_code).unwrap();
                assert!(matches!(
                    key2.warm_jit(&input, CompileOptions::default()),
                    WarmLookup::Hit(_)
                ));

                // eviction::scan tracks v1/meta/*.wsmeta under Area::Code with meta_key = Some
                // and key = None so doctor skips it while clean/prune/trim manage it
                let entries = eviction::scan(&root.join("cache")).unwrap();
                let meta_entry = entries
                    .iter()
                    .find(|e| e.path == meta_path)
                    .expect("meta file scanned");
                assert_eq!(meta_entry.area, eviction::Area::Code);
                assert!(meta_entry.meta_key.is_some());
                assert!(meta_entry.key.is_none());

                // orphaned .wsmeta is evicted before live pairs, and evicting a .wscode also
                // evicts its paired .wsmeta
                let orphan_key = "a".repeat(64);
                let orphan_path = root.join(format!("cache/v1/meta/{orphan_key}.wsmeta"));
                std::fs::write(&orphan_path, &good_meta).unwrap();
                let entries = eviction::scan(&root.join("cache")).unwrap();
                let live_size: u64 = entries
                    .iter()
                    .filter(|e| e.path != orphan_path)
                    .map(|e| e.size)
                    .sum();
                let (evicted, _) =
                    eviction::trim(entries, eviction::Limit::Bytes(live_size), false).unwrap();
                assert_eq!(evicted, 1);
                assert!(
                    !orphan_path.exists(),
                    "orphan .wsmeta must be evicted first"
                );
                assert!(code_path.is_file() && meta_path.is_file());

                // a budget strictly between S (.wscode size) and S + M (.wscode + .wsmeta size)
                // drops optional .wsmeta and preserves the live .wscode image
                let entries = eviction::scan(&root.join("cache")).unwrap();
                let code_size = entries
                    .iter()
                    .find(|e| e.path == code_path)
                    .expect("code file scanned")
                    .size;
                let (evicted, _) =
                    eviction::trim(entries, eviction::Limit::Bytes(code_size), false).unwrap();
                assert_eq!(evicted, 1);
                assert!(
                    !meta_path.exists(),
                    "optional .wsmeta must be evicted first when budget fits .wscode alone"
                );
                assert!(
                    code_path.is_file(),
                    ".wscode image must survive when dropping .wsmeta brings total within budget"
                );

                // restore .wsmeta and verify cap 0 evicts both files
                std::fs::write(&meta_path, &good_meta).unwrap();
                let entries = eviction::scan(&root.join("cache")).unwrap();
                let (evicted, _) =
                    eviction::trim(entries, eviction::Limit::Bytes(0), false).unwrap();
                assert_eq!(evicted, 2);
                assert!(!code_path.exists() && !meta_path.exists());
                Ok(())
            },
        )
        .unwrap();
    }

    #[test]
    fn persist_traced_upgrades_cache_atomically_and_respects_budget_and_edits() {
        use warpspec_gen::pipeline::{CompileRequest, CompileTarget};
        use warpspec_interp::{EffectGrant, Options, RunConfig, StartupOutcome, startup};

        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let tla = root.join("M.tla");
        let cfg = root.join("M.cfg");
        let body = "\
---- MODULE M ----
EXTENDS Naturals, Sequences
VARIABLE x
Init == x = [tag |-> \"num\", v |-> 0]
Next == \\/ (x.tag = \"num\" /\\ x' = [tag |-> \"seq\", v |-> <<1, 2>>])
        \\/ (x.tag = \"seq\" /\\ x' = [tag |-> \"num\", v |-> 0])
====
";
        std::fs::write(&tla, body).unwrap();
        std::fs::write(&cfg, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();

        let make_store = |code_limit: Option<CacheLimit>| {
            let cache = crate::request::Cache {
                policy: CachePolicy::Directory {
                    dir: root.join("cache"),
                    dir_origin: crate::request::CacheOrigin::Flag,
                    limit: None,
                },
                code_limit,
            };
            test_support::store_for_model(&tla, &cfg, &Options::default(), &cache)
                .unwrap()
                .expect("cache enabled")
        };

        let store = make_store(None);
        let effects = crate::dispatch::CheckEffects::new().unwrap();
        startup(
            &tla,
            &cfg,
            RunConfig {
                grant: effects.grant(),
                limits: Default::default(),
                options: Options::default(),
            },
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("expected ready run");
                };
                let snap = ready.snapshot().unwrap().clone();
                let input = snap
                    .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                        EffectGrant::Denied,
                    )))
                    .unwrap();
                let plan = crate::dispatch::Engine::Jit.compilation(CompileOptions::default());
                let package = plan.compile(&input).unwrap();
                let module = package.lir().expect("verdict LIR");
                let input_key = store.input_key(&input, plan).unwrap();
                let key = input_key.key().clone();
                let keyed = input_key.bind(&input, &package).unwrap();
                let (bare, used) = keyed.image().unwrap();
                assert!(!used.hit);
                assert!(!bare.model.has_traced());

                let code_path = root.join(format!("cache/v1/code/{key}.wscode"));
                let meta_path = root.join(format!("cache/v1/meta/{key}.wsmeta"));
                let bare_bytes = std::fs::read(&code_path).unwrap();
                let bare_meta_bytes = std::fs::read(&meta_path).unwrap();
                let traced =
                    warpspec_cranelift::TracedImage::compile(module, module.meta.runtime).unwrap();

                // compute the exact upgraded image + metadata pair size (metadata encodes the new
                // SHA-256 as JSON integers, so its byte length can differ from bare_meta_bytes)
                let upgraded_probe = bare.model.with_traced(traced.clone()).unwrap();
                let upgraded_probe_bytes = Artifact {
                    model: upgraded_probe,
                    live: bare.live,
                }
                .encode(key.bytes())
                .unwrap();
                let upgraded_probe_len = upgraded_probe_bytes.len();
                let upgraded_meta_probe_len = build_jit_meta(&key, &package, &upgraded_probe_bytes)
                    .expect("upgraded metadata")
                    .len();
                let exact_pair_bytes = (upgraded_probe_len + upgraded_meta_probe_len) as u64;

                // both an image-only budget and a budget 1 byte short of the combined upgraded
                // pair must refuse the upgrade without touching the usable original pair
                for limit in [upgraded_probe_len as u64, exact_pair_bytes - 1] {
                    let tight = make_store(Some(CacheLimit::Bytes(limit)));
                    assert!(!tight.persist_traced(&key, traced.clone(), Some(&package)));
                    assert_eq!(std::fs::read(&code_path).unwrap(), bare_bytes);
                    assert_eq!(std::fs::read(&meta_path).unwrap(), bare_meta_bytes);
                    assert!(matches!(
                        tight
                            .input_key(&input, plan)
                            .unwrap()
                            .warm_jit(&input, CompileOptions::default()),
                        WarmLookup::Hit(_)
                    ));
                }

                // corrupting .wscode makes persist_traced fail cleanly without panicking
                std::fs::write(&code_path, b"truncated").unwrap();
                assert!(!store.persist_traced(&key, traced.clone(), Some(&package)));
                std::fs::write(&code_path, &bare_bytes).unwrap();

                // a budget equal to the exact combined upgraded pair (image + upgraded metadata)
                // succeeds and keeps both files after trim
                let exact_pair_store = make_store(Some(CacheLimit::Bytes(exact_pair_bytes)));
                assert!(exact_pair_store.persist_traced(&key, traced.clone(), Some(&package)));
                let upgraded_bytes = std::fs::read(&code_path).unwrap();
                let upgraded_meta_bytes = std::fs::read(&meta_path).unwrap();
                assert!(upgraded_bytes.len() > bare_bytes.len());
                let WarmLookup::Hit(warm) = store
                    .input_key(&input, plan)
                    .unwrap()
                    .warm_jit(&input, CompileOptions::default())
                else {
                    panic!("expected warm_jit hit after persist_traced");
                };
                assert!(warm.artifact.model.has_traced());

                // a stale non-traced publish (such as a concurrent --build-only that missed before
                // the upgrade finished) must neither downgrade the traced .wscode nor replace
                // .wsmeta with the earlier checksum
                let stale_bare = compile(module, false).unwrap();
                let published = publish_compiled_image(
                    &store.root,
                    &key,
                    module,
                    &package,
                    false,
                    stale_bare,
                    &bare_bytes,
                )
                .unwrap();
                assert!(published.model.has_traced());
                assert_eq!(std::fs::read(&code_path).unwrap(), upgraded_bytes);
                assert_eq!(std::fs::read(&meta_path).unwrap(), upgraded_meta_bytes);

                // if .wsmeta was missing, a concurrent non-traced publish repairs .wsmeta against
                // the current traced .wscode rather than the stale bare bytes
                std::fs::remove_file(&meta_path).unwrap();
                let stale_bare_2 = compile(module, false).unwrap();
                let published_2 = publish_compiled_image(
                    &store.root,
                    &key,
                    module,
                    &package,
                    false,
                    stale_bare_2,
                    &bare_bytes,
                )
                .unwrap();
                assert!(published_2.model.has_traced());
                assert_eq!(std::fs::read(&code_path).unwrap(), upgraded_bytes);
                assert_eq!(std::fs::read(&meta_path).unwrap(), upgraded_meta_bytes);

                // calling persist_traced again when already upgraded is a no-op returning true
                assert!(store.persist_traced(&key, traced.clone(), None));
                assert_eq!(std::fs::read(&code_path).unwrap(), upgraded_bytes);

                // when .wsmeta is missing on an already-upgraded .wscode, persist_traced without a
                // package reports false (cannot verify/rebuild meta), while passing package repairs
                // .wsmeta without rewriting .wscode
                std::fs::remove_file(&meta_path).unwrap();
                assert!(!store.persist_traced(&key, traced.clone(), None));
                assert!(store.persist_traced(&key, traced.clone(), Some(&package)));
                assert!(meta_path.is_file());
                assert_eq!(std::fs::read(&code_path).unwrap(), upgraded_bytes);

                // editing the source file mid-run disables persist_traced
                std::fs::write(&tla, format!("{body}\n(* edited *)\n")).unwrap();
                assert!(!store.persist_traced(&key, traced, Some(&package)));
                Ok(())
            },
        )
        .unwrap();
    }
}
