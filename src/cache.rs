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
    if let Some(dir) = dir.or_else(|| env::var_os("WARPSPEC_CACHE_DIR").map(PathBuf::from)) {
        ensure!(
            !dir.as_os_str().to_string_lossy().trim().is_empty(),
            "WARPSPEC_CACHE_DIR or --cache-dir must not be blank"
        );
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

pub(crate) fn read(root: &Path, key: &Key) -> Result<Artifact> {
    let file = CacheDir::under(root, "v1/code").open_regular(format!("{key}.wscode"))?;
    ensure!(file.metadata()?.len() <= 512 << 20, "oversized code image");
    let mut bytes = vec![];
    (&file).read_to_end(&mut bytes)?;
    // SAFETY: only read this user's compiler cache, never a model-supplied image
    unsafe { Artifact::decode(&bytes, key.bytes()) }.map_err(|e| eyre!(e))
}

enum Lookup {
    Hit(Artifact),
    Written(Artifact),
}

pub(crate) fn image(root: &Path, key: &Key, m: &VerifiedModule) -> Result<Artifact> {
    match lookup(root, key, m)? {
        Lookup::Hit(a) | Lookup::Written(a) => Ok(a),
    }
}

fn lookup(root: &Path, key: &Key, m: &VerifiedModule) -> Result<Lookup> {
    let _lock = lock(root, false)?;
    let code = CacheDir::under(root, "v1/code");
    code.ensure_dir()?;
    let name = format!("{key}.wscode");
    if let Ok(image) = read(root, key)
        && image.matches_module(m)
    {
        warpspec_cachefile::touch_if_stale(&code.open_regular(&name)?);
        return Ok(Lookup::Hit(image));
    }
    let image = Artifact {
        model: ModelImage::compile(m, m.meta.runtime)?,
        live: LiveImage::compile(m)?,
    };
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
    limit: CacheLimit,
    code: CacheLimit,
}

impl Store {
    pub(crate) fn for_check(request: &Request) -> Option<Self> {
        let cache = &request.effects.cache;
        if cache.code_limit == Some(CacheLimit::Bytes(0)) {
            return None;
        }
        let (dir, limit) = match &cache.policy {
            CachePolicy::Bypass => return None,
            CachePolicy::Default => (None, None),
            CachePolicy::Directory { dir, limit, .. } => (Some(dir.clone()), limit.map(|v| v.0)),
            CachePolicy::Limit { limit, .. } => (None, Some(*limit)),
        };
        Some(Self {
            root: root(dir).ok()?,
            spec: request.spec.clone(),
            cfg: request.cfg.clone(),
            options: request.options.clone(),
            limit: limit.unwrap_or(DEFAULT_LIMIT),
            code: cache.code_limit.unwrap_or(CacheLimit::Unlimited),
        })
    }

    pub(crate) fn artifact(
        &self,
        input: &CompilerInput<'_>,
        flags: CompileOptions,
        package: &CompiledPackage,
    ) -> Option<Artifact> {
        let key = key::Sources::read(&self.spec, &self.cfg, &self.options)
            .ok()?
            .key(input, flags, package)
            .ok()?;
        let artifact = match lookup(&self.root, &key, package.lir()?).ok()? {
            Lookup::Hit(a) => return Some(a),
            Lookup::Written(a) => a,
        };
        if let Ok(_lock) = lock(&self.root, true) {
            for (limit, only_code) in [(self.code, true), (self.limit, false)] {
                if let CacheLimit::Bytes(bytes) = limit
                    && let Ok(mut entries) = eviction::scan(&self.root)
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
        Some(artifact)
    }
}
