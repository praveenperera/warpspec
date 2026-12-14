//! Canonical TLC value representation, ordering, equality, membership, and lazy sets
//! re-exported from [`warpspec_value`] and [`warpspec_sema`].

pub use warpspec_sema::{Atom, Interner};
pub use warpspec_value::{
    Budget, Cancel, Cutoff, Dom, Items, LIST_LIMIT, Lazy, LazyEval, LazyFilterId, LazyFunId,
    Listed, Origin, TICKS_PER_CLOCK, TICKS_PER_MEMORY, Value, Walk, cmp, definitely_non_enumerable,
    eq, failed_filter_error, fingerprinted, finite, finite_val, fun_sorted,
    holds_multi_field_record, holds_unlisted_union, holds_unsorted, is_empty_reducible,
    is_reducible, is_set_enum, is_unlisted, lazy_len, materialize, member, model_type, same,
    set_enum_items, strictly_sorted, subset_at, subseteq, tlc_is_empty, tlc_size, union_member,
    union_walk_refused, unsorted_enum, unsorted_error, walkable,
};

use crate::error::{DeferredFault, R};
use warpspec_value::{Carried, Obligation, ObligationSet, Site, Unmet};

/// A lazy function and the work TLC postpones until it converts the whole function
#[derive(Clone)]
pub(crate) struct PendingFunction<T> {
    site: Site,
    entry: Carried<T>,
}

impl<T> PendingFunction<T> {
    pub(crate) fn new(entry: T) -> Self {
        let site = Site::new("lazy function materialization");
        Self {
            entry: Carried::new(entry, ObligationSet::one(Obligation::Forced(site.clone()))),
            site,
        }
    }

    /// Selection can read one entry without forcing unrelated keys
    pub(crate) fn entry(&self) -> &T {
        self.entry.value()
    }

    pub(crate) fn update(self, f: impl FnOnce(&mut T)) -> Self {
        Self {
            site: self.site,
            entry: self.entry.map(|mut entry| {
                f(&mut entry);
                entry
            }),
        }
    }

    pub(crate) fn materialize(self, build: impl FnOnce(T) -> R<Value>) -> R<Value> {
        self.entry
            .map(build)
            .force(&self.site)?
            .finish()
            .map_err(Unmet::into_fault)?
    }
}

/// The members a lazy filter yields before the first predicate error
#[derive(Clone)]
pub(crate) struct FilterPrefix {
    site: Site,
    passed: Carried<Items<Value>>,
}

impl FilterPrefix {
    pub(crate) fn new(passed: Items<Value>, fault: DeferredFault) -> Self {
        let site = Site::new("lazy filter predicate");
        Self {
            passed: Carried::pure(passed).with_obligation(Obligation::Deferred {
                site: site.clone(),
                fault,
            }),
            site,
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.passed.value().len()
    }

    pub(crate) fn get(&self, index: usize) -> R<Value> {
        if let Some(v) = self.passed.value().get(index) {
            return Ok(v.clone());
        }
        Err(self
            .passed
            .obligations()
            .clone()
            .force(&self.site)
            .expect_err("a filter prefix ends at its deferred fault"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn forcing_a_copy_preserves_the_original_site_and_fault() {
        let function = PendingFunction::new(41);
        let updated = function.clone().update(|x| *x += 1);
        assert!(matches!(
            updated.materialize(|x| Ok(Value::Int(x))),
            Ok(Value::Int(42))
        ));
        assert!(matches!(
            function.materialize(|x| Ok(Value::Int(x))),
            Ok(Value::Int(41))
        ));

        let fault = DeferredFault::Assert("reached the second member".into());
        let prefix = FilterPrefix::new(Items::small(vec![Value::Int(7)]), fault.clone());
        assert!(matches!(prefix.get(0), Ok(Value::Int(7))));
        let Err(error) = prefix.clone().get(1) else {
            panic!("predicate must fail")
        };
        assert_eq!(DeferredFault::of(&error), Some(fault));
    }
}
