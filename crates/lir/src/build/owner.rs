//! The function and module a handle belongs to, so none is used in another

use std::sync::atomic::{AtomicU64, Ordering};

use super::error::{BuildError, BuildResult};

/// Ownership tag for a single ID domain (function-local or module-constant).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum IdOwner {
    None,
    Id(u64),
    Conflict,
}

impl IdOwner {
    fn merge(self, other: Self) -> Self {
        match (self, other) {
            (Self::None, x) | (x, Self::None) => x,
            (Self::Id(a), Self::Id(b)) if a == b => Self::Id(a),
            _ => Self::Conflict,
        }
    }
}

/// Tracks which [`FnBuilder`](super::FnBuilder) owns embedded locals and which [`ModuleBuilder`](super::ModuleBuilder) owns embedded
/// `ConstRef` handles in an expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct ValOwner {
    pub(super) fn_id: IdOwner,
    pub(super) mod_id: IdOwner,
}

impl ValOwner {
    pub(super) const NONE: Self = Self {
        fn_id: IdOwner::None,
        mod_id: IdOwner::None,
    };
    pub(super) const CONFLICT: Self = Self {
        fn_id: IdOwner::Conflict,
        mod_id: IdOwner::None,
    };

    pub(super) const fn for_fn(id: u64) -> Self {
        Self {
            fn_id: IdOwner::Id(id),
            mod_id: IdOwner::None,
        }
    }

    pub(super) const fn for_mod(id: u64) -> Self {
        Self {
            fn_id: IdOwner::None,
            mod_id: IdOwner::Id(id),
        }
    }

    pub(super) fn merge(self, other: Self) -> Self {
        Self {
            fn_id: self.fn_id.merge(other.fn_id),
            mod_id: self.mod_id.merge(other.mod_id),
        }
    }
}

static NEXT_FN_ID: AtomicU64 = AtomicU64::new(1);

static NEXT_MOD_ID: AtomicU64 = AtomicU64::new(1);

pub(super) fn alloc_fn_id() -> BuildResult<u64> {
    let id = NEXT_FN_ID.fetch_add(1, Ordering::Relaxed);
    if id == 0 || id == u64::MAX {
        return Err(BuildError::CapacityOverflow(
            "function builder IDs exhausted",
        ));
    }
    Ok(id)
}

pub(super) fn alloc_mod_id() -> u64 {
    NEXT_MOD_ID.fetch_add(1, Ordering::Relaxed)
}
