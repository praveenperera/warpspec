//! How much the cache keeps, and the trim that holds it to that

use super::{
    eviction::{self, Area, Removal},
    lease::ExclusiveLayout,
};
use crate::request::{Cache, CacheLimit, CachePolicy};
use color_eyre::eyre::{Result, eyre};
use std::{
    env,
    path::{Path, PathBuf},
};

pub(crate) const DEFAULT_LIMIT: CacheLimit = CacheLimit::Bytes(128 << 20);

#[derive(Clone, Copy)]
pub(crate) struct Limits {
    limit: Option<CacheLimit>,
    code: CacheLimit,
}

/// Directory and limits configured by `cache`, none when caching is bypassed
pub(super) fn configured(cache: &Cache) -> Option<(Option<PathBuf>, Limits)> {
    let (dir, limit) = match &cache.policy {
        CachePolicy::Bypass => return None,
        CachePolicy::Default => (None, None),
        CachePolicy::Directory { dir, limit, .. } => (Some(dir.clone()), limit.map(|v| v.0)),
        CachePolicy::Limit { limit, .. } => (None, Some(*limit)),
    };
    Some((dir, Limits::new(limit, cache.code_limit)))
}

impl Limits {
    pub(super) fn new(limit: Option<CacheLimit>, code: Option<CacheLimit>) -> Self {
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

    /// Whether anything is kept at all: a limit of 0 keeps nothing under the cache directory
    pub(super) fn enabled(self) -> bool {
        self.limit != Some(CacheLimit::Bytes(0))
    }

    pub(super) fn keeps_images(self) -> bool {
        self.enabled() && self.code != CacheLimit::Bytes(0)
    }

    pub(super) fn fits_budget(self, bytes: u64) -> bool {
        let fits = |limit| match limit {
            CacheLimit::Bytes(max) => bytes <= max,
            CacheLimit::Unlimited => true,
        };
        fits(self.code) && fits(self.limit.unwrap_or(DEFAULT_LIMIT))
    }

    /// Removes the least recently used entries past each limit, skipping the trim when any
    /// check holds the layout. The next one to write trims instead
    pub(super) fn trim(self, root: &Path) {
        let Ok(layout) = ExclusiveLayout::try_hold(root) else {
            return;
        };
        let counts_builds = self.limit.is_some();
        trim_to(&layout, root, self.code, |e| e.is_jit());
        trim_to(
            &layout,
            root,
            self.limit.unwrap_or(DEFAULT_LIMIT),
            |e| match e.area {
                Area::Nvrtc => false,
                Area::Target => counts_builds,
                Area::Models | Area::Code => true,
            },
        );
    }
}

fn trim_to(
    layout: &ExclusiveLayout,
    root: &Path,
    limit: CacheLimit,
    counts: impl Fn(&eviction::Entry) -> bool,
) {
    let CacheLimit::Bytes(bytes) = limit else {
        return;
    };
    if let Ok(mut entries) = eviction::scan(root) {
        entries.retain(|e| !e.old && counts(e));
        let _ = eviction::trim(
            entries,
            eviction::Limit::Bytes(bytes),
            Removal::Under(layout),
        );
    }
}
