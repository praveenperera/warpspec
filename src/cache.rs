pub(crate) mod eviction;
pub(crate) mod key;
use color_eyre::eyre::{Result, ensure, eyre};
use key::Key;
use std::{
    env,
    io::Read,
    path::{Path, PathBuf},
};
use warpspec_cachefile::{CacheDir, Replace};
use warpspec_cranelift::{
    LiveImage, ModelImage,
    wscode::{Artifact, Compatibility},
};
use warpspec_interp::PackedModel;
use warpspec_lir::VerifiedModule;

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

pub(crate) fn read(root: &Path, key: &Key) -> Result<Vec<u8>> {
    let file = CacheDir::under(root, "v1/code").open_regular(format!("{key}.wscode"))?;
    ensure!(file.metadata()?.len() <= 512 << 20, "oversized code image");
    let mut bytes = vec![];
    (&file).read_to_end(&mut bytes)?;
    Ok(bytes)
}

enum Lookup {
    Hit(Artifact),
    Written(Artifact),
}

/// The code image of `m` under `key`, read from the cache or compiled and written there; the
/// pin keeps an upgrade from replacing this warpspec while it writes
pub(crate) fn image(
    _pinned: &Pinned,
    root: &Path,
    key: &Key,
    m: &VerifiedModule,
    limits: Limits,
) -> Result<Artifact> {
    if !limits.keeps_images() {
        return compile(m);
    }
    Ok(cached_image(root, key, m, limits)?.0)
}

/// The code image of `m` under `key`, and whether the cache already held it
fn cached_image(
    root: &Path,
    key: &Key,
    m: &VerifiedModule,
    limits: Limits,
) -> Result<(Artifact, bool)> {
    match lookup(root, key, m)? {
        Lookup::Hit(a) => Ok((a, true)),
        Lookup::Written(a) => {
            limits.trim(root);
            Ok((a, false))
        }
    }
}

fn compile(m: &VerifiedModule) -> Result<Artifact> {
    Ok(Artifact {
        model: ModelImage::compile(m, m.meta.runtime)?,
        live: LiveImage::compile(m)?,
    })
}

/// The cached image of `m` under `key`, none on a miss, without compiling one
fn hit(root: &Path, key: &Key, m: &VerifiedModule) -> Result<Option<Artifact>> {
    let _lock = lock(root, false)?;
    let code = CacheDir::under(root, "v1/code");
    code.ensure_dir()?;
    if let Ok(bytes) = read(root, key)
        // SAFETY: only load this user’s compiler cache for the freshly computed key
        && let Ok(image) = unsafe { Artifact::decode(&bytes, key.bytes()) }
        && image.matches_module(m)
    {
        warpspec_cachefile::touch_if_stale(&code.open_regular(format!("{key}.wscode"))?);
        return Ok(Some(image));
    }
    Ok(None)
}

fn lookup(root: &Path, key: &Key, m: &VerifiedModule) -> Result<Lookup> {
    if let Some(image) = hit(root, key, m)? {
        return Ok(Lookup::Hit(image));
    }
    let _lock = lock(root, false)?;
    let code = CacheDir::under(root, "v1/code");
    let name = format!("{key}.wscode");
    let image = compile(m)?;
    code.write_atomic(
        name,
        &image.encode(key.bytes()).map_err(|e| eyre!(e))?,
        Replace::Any,
    )?;
    Ok(Lookup::Written(image))
}

use crate::{
    device::{CudaCompiler, cuda::KernelCache},
    install::Pinned,
    request::{CacheLimit, CachePolicy, Request},
    runner::rustc,
};
use warpspec_gen::pipeline::{CompileOptions, CompiledPackage};
use warpspec_interp::CompilerInput;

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

    /// This check's pre-compile cache key for `input` and `flags`, none when its key cannot be
    /// computed or when any source file changed on disk since startup began, which leaves the
    /// check uncached
    pub(crate) fn input_key(
        &self,
        input: &CompilerInput<'_>,
        flags: CompileOptions,
    ) -> Option<InputKey<'_>> {
        let initial = self.initial_digest?;
        let sources = key::Sources::read_rereadable(&self.spec, &self.cfg, &self.options).ok()?;
        if sources.digest() != initial {
            return None;
        }
        let key = sources.input_key(input, flags).ok()?;
        Some(InputKey { store: self, key })
    }

    /// This check's entry for `package`, none when its key cannot be computed or when any source
    /// file changed on disk since startup began, which leaves the check uncached
    pub(crate) fn keyed<'s>(
        &'s self,
        input: &CompilerInput<'_>,
        flags: CompileOptions,
        package: &'s CompiledPackage,
    ) -> Option<Keyed<'s>> {
        self.input_key(input, flags)?.bind(input, package)
    }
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
}

impl<'s> InputKey<'s> {
    /// Whether the code cache already holds a valid current-target `.wscode` image for this key
    pub(crate) fn has_cached_image(&self) -> bool {
        if !self.store.limits.keeps_images() {
            return false;
        }
        let Ok(_lock) = lock(&self.store.root, false) else {
            return false;
        };
        let Ok(bytes) = read(&self.store.root, &self.key) else {
            return false;
        };
        matches!(
            Artifact::inspect(&bytes, self.key.bytes()),
            Ok(Compatibility::Native)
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
        if package.startup() != input.identity {
            return None;
        }
        let module = package.lir()?;
        let runner_key = key::package_key(&self.key, package);
        Some(Keyed {
            store: self.store,
            code_key: self.key,
            runner_key,
            module,
        })
    }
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
    /// The JIT code image the cache already holds, none on a miss: a warm check starts its
    /// search without compiling native code
    pub(crate) fn cached(&self) -> Option<(Artifact, CodeUse)> {
        let store = self.store;
        if !store.limits.keeps_images() {
            return None;
        }
        let artifact = hit(&store.root, &self.code_key, self.module).ok()??;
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
        let store = self.store;
        if !store.limits.keeps_images() {
            return None;
        }
        let (artifact, hit) =
            cached_image(&store.root, &self.code_key, self.module, store.limits).ok()?;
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
                                e.key.is_some()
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
        use warpspec_gen::pipeline::{self, CompileRequest, CompileTarget};
        use warpspec_interp::{EffectGrant, Options, RunConfig, StartupOutcome, startup};

        let dir = tempfile::tempdir().unwrap();
        let root = dir.path();
        let tla = root.join("M.tla");
        let cfg = root.join("M.cfg");
        let original = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 2) % 10\nInv == x # 5\n====\n";
        let edited = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 5) % 10\nInv == x # 5\n====\n";
        std::fs::write(&tla, original).unwrap();
        std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();

        let pinned = crate::install::Pinned::acquire().unwrap();
        let cache = crate::request::Cache {
            policy: CachePolicy::Directory {
                dir: root.join("cache"),
                dir_origin: crate::request::CacheOrigin::Flag,
                limit: None,
            },
            code_limit: None,
        };
        let store = Store::for_model(&tla, &cfg, &Options::default(), &cache, &pinned)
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
                let package = pipeline::compile(&input, CompileOptions::default()).unwrap();

                // unchanged sources produce both pre-compile and package-bound keys
                assert!(store.input_key(&input, CompileOptions::default()).is_some());
                assert!(
                    store
                        .keyed(&input, CompileOptions::default(), &package)
                        .is_some()
                );

                // modifying the spec mid-run disables cache reads and writes for this run
                std::fs::write(&tla, edited).unwrap();
                assert!(store.input_key(&input, CompileOptions::default()).is_none());
                assert!(
                    store
                        .keyed(&input, CompileOptions::default(), &package)
                        .is_none()
                );
                Ok(())
            },
        )
        .unwrap();
    }

    #[test]
    fn has_cached_image_requires_a_valid_native_wscode_artifact() {
        use warpspec_gen::pipeline::{self, CompileRequest, CompileTarget};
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

        let pinned = crate::install::Pinned::acquire().unwrap();
        let cache = crate::request::Cache {
            policy: CachePolicy::Directory {
                dir: root.join("cache"),
                dir_origin: crate::request::CacheOrigin::Flag,
                limit: None,
            },
            code_limit: None,
        };
        let store = Store::for_model(&tla, &cfg, &Options::default(), &cache, &pinned)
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
                let package = pipeline::compile(&input, CompileOptions::default()).unwrap();
                let key = store.input_key(&input, CompileOptions::default()).unwrap();
                assert!(!key.has_cached_image());

                // a corrupt or truncated .wscode file must not report as a valid warm image
                let code_dir = root.join("cache/v1/code");
                std::fs::create_dir_all(&code_dir).unwrap();
                let path = code_dir.join(format!("{}.wscode", key.key));
                std::fs::write(&path, b"corrupt truncated bytes").unwrap();
                assert!(!key.has_cached_image());

                // writing a real image makes has_cached_image() return true
                let keyed = key.bind(&input, &package).unwrap();
                let (_, used) = keyed.image().unwrap();
                assert!(!used.hit);
                let key2 = store.input_key(&input, CompileOptions::default()).unwrap();
                assert!(key2.has_cached_image());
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
}
