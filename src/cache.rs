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
use warpspec_cranelift::{LiveImage, ModelImage, wscode::Artifact};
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

pub(crate) fn lock(root: &Path, exclusive: bool) -> Result<std::fs::File> {
    let layout = CacheDir::under(root, "v1");
    layout.ensure_dir()?;
    let lock = layout.open_or_create_lock("cache.lock")?;
    if exclusive {
        lock.try_lock()?
    } else {
        lock.lock_shared()?
    }
    Ok(lock)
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

pub(crate) fn image(
    root: &Path,
    key: &Key,
    m: &VerifiedModule,
    limits: Limits,
) -> Result<Artifact> {
    if limits.code == CacheLimit::Bytes(0) {
        return compile(m);
    }
    match lookup(root, key, m)? {
        Lookup::Hit(a) => Ok(a),
        Lookup::Written(a) => {
            limits.trim(root);
            Ok(a)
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

use crate::request::{CacheLimit, CachePolicy, Request};
use warpspec_gen::pipeline::{CompileOptions, CompiledPackage};
use warpspec_interp::CompilerInput;

pub(crate) const DEFAULT_LIMIT: CacheLimit = CacheLimit::Bytes(128 << 20);
pub(crate) struct Store {
    root: PathBuf,
    spec: PathBuf,
    cfg: PathBuf,
    options: warpspec_interp::Options,
    limits: Limits,
}

#[derive(Clone, Copy)]
pub(crate) struct Limits {
    limit: CacheLimit,
    code: CacheLimit,
}

impl Store {
    pub(crate) fn for_check(request: &Request) -> Result<Option<Self>> {
        let cache = &request.effects.cache;
        let (dir, limit) = match &cache.policy {
            CachePolicy::Bypass => return Ok(None),
            CachePolicy::Default => (None, None),
            CachePolicy::Directory { dir, limit, .. } => (Some(dir.clone()), limit.map(|v| v.0)),
            CachePolicy::Limit { limit, .. } => (None, Some(*limit)),
        };
        Ok(Some(Self {
            root: resolve(dir)?,
            spec: request.spec.clone(),
            cfg: request.cfg.clone(),
            options: request.options.clone(),
            limits: Limits::new(limit, cache.code_limit),
        }))
    }

    pub(crate) fn artifact(
        &self,
        input: &CompilerInput<'_>,
        flags: CompileOptions,
        package: &CompiledPackage,
    ) -> Option<Artifact> {
        let key = self.key(input, flags, package)?;
        image(&self.root, &key, package.lir()?, self.limits).ok()
    }

    /// The image this check's cache already holds for `package`, none on a miss: a warm check
    /// starts its search without compiling native code
    pub(crate) fn cached(
        &self,
        input: &CompilerInput<'_>,
        flags: CompileOptions,
        package: &CompiledPackage,
    ) -> Option<Artifact> {
        let key = self.key(input, flags, package)?;
        hit(&self.root, &key, package.lir()?).ok().flatten()
    }

    fn key(
        &self,
        input: &CompilerInput<'_>,
        flags: CompileOptions,
        package: &CompiledPackage,
    ) -> Option<Key> {
        if self.limits.code == CacheLimit::Bytes(0) {
            return None;
        }
        key::Sources::read(&self.spec, &self.cfg, &self.options)
            .ok()?
            .key(input, flags, package)
            .ok()
    }
}

impl Limits {
    fn new(limit: Option<CacheLimit>, code: Option<CacheLimit>) -> Self {
        Self {
            limit: limit.unwrap_or(DEFAULT_LIMIT),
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
            for (limit, only_code) in [(self.code, true), (self.limit, false)] {
                if let CacheLimit::Bytes(bytes) = limit
                    && let Ok(mut entries) = eviction::scan(root)
                {
                    entries.retain(|e| {
                        !e.old
                            && if only_code {
                                e.area == eviction::Area::Code
                            } else {
                                e.area != eviction::Area::Nvrtc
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
    Managed { path: PathBuf, _lock: std::fs::File },
    Temporary(tempfile::TempDir),
}

impl RunnerDir {
    pub(crate) fn open(store: Option<&Store>) -> Result<Self> {
        let Some(store) = store else {
            return Ok(Self::Temporary(tempfile::tempdir()?));
        };
        let root = &store.root;
        let guard = lock(root, false)?;
        let name = crate::runner::runtime::Tree::hash();
        let dir = CacheDir::under(root, Path::new("v1/targets").join(name));
        let (marker, stamp) = eviction::target_stamp(name);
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
}
