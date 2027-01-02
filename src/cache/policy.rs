//! How much the cache keeps, and the trim that holds it to that

use super::{
    eviction::{self, Area, Removal},
    lease::{ExclusiveLayout, Released},
};
use crate::request::{Cache, CacheLimit, CachePolicy};
use color_eyre::eyre::{Result, eyre};
use std::{env, path::PathBuf};
use warpspec_gen::pipeline::CompileOptions;

pub(crate) const DEFAULT_LIMIT: CacheLimit = CacheLimit::Bytes(128 << 20);

#[derive(Clone, Copy)]
pub(crate) struct Limits {
    total: CacheLimit,
    counted: TrimScope,
    /// What code images and all that belongs to them may take of `total`
    code: CacheLimit,
}

/// What the total limit counts and an automatic trim may remove
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum TrimScope {
    /// Under the default limit: code and runners. A shared build directory alone can pass that
    /// limit, and removing it would make every later rustc build start over
    Entries,
    /// Under a limit the user set: the shared build directories too
    EntriesAndBuilds,
}

impl TrimScope {
    fn counts(self, area: Area) -> bool {
        match area {
            Area::Models | Area::Code => true,
            Area::Target => match self {
                Self::Entries => false,
                Self::EntriesAndBuilds => true,
            },
            // installed by the user, and removed only by name
            Area::Nvrtc => false,
        }
    }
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
        let (total, counted) = match limit {
            None => (DEFAULT_LIMIT, TrimScope::Entries),
            Some(limit) => (limit, TrimScope::EntriesAndBuilds),
        };
        Self {
            total,
            counted,
            code: code.unwrap_or(CacheLimit::Unlimited),
        }
    }

    pub(crate) fn environment() -> Result<Self> {
        use crate::request::settings::{Setting, read_cache_limit};

        let get = |setting| {
            read_cache_limit(setting, &|k| env::var_os(k)).map_err(|e| eyre!(e.to_string()))
        };
        Ok(Self::new(
            get(Setting::CacheMax)?,
            get(Setting::CodeCacheMax)?,
        ))
    }

    /// Whether anything is kept at all: a limit of 0 keeps nothing under the cache directory
    pub(super) fn enabled(self) -> bool {
        self.total != CacheLimit::Bytes(0)
    }

    pub(super) fn keeps_images(self) -> bool {
        self.enabled() && self.code != CacheLimit::Bytes(0)
    }

    /// Whether a check under `opts` may run a kept image, which one that limits the size of its
    /// code never does
    pub(super) fn serves_images(self, opts: CompileOptions) -> bool {
        self.keeps_images() && opts.max_code_bytes.is_none()
    }

    pub(super) fn fits_budget(self, bytes: u64) -> bool {
        let fits = |limit| match limit {
            CacheLimit::Bytes(max) => bytes <= max,
            CacheLimit::Unlimited => true,
        };
        fits(self.code) && fits(self.total)
    }

    /// Removes the least recently used entries past each limit, skipping the trim when any
    /// check holds the layout. The next one to write trims instead
    pub(super) fn trim(self, written: Released) {
        let Ok(layout) = ExclusiveLayout::try_hold(written.root()) else {
            return;
        };
        trim_to(&layout, self.code, eviction::Entry::is_jit);
        trim_to(&layout, self.total, |e| self.counted.counts(e.area));
    }
}

fn trim_to(layout: &ExclusiveLayout, limit: CacheLimit, counts: impl Fn(&eviction::Entry) -> bool) {
    let CacheLimit::Bytes(bytes) = limit else {
        return;
    };
    if let Ok(mut entries) = eviction::scan(layout.root()) {
        entries.retain(|e| !e.old && counts(e));
        let _ = eviction::trim(
            entries,
            eviction::Limit::Bytes(bytes),
            Removal::Under(layout),
        );
    }
}
