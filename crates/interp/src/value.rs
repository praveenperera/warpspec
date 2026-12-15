//! Canonical TLC value representation, ordering, equality, membership, and lazy sets
//! re-exported from [`warpspec_value`] and [`warpspec_sema`].

pub use warpspec_sema::{Atom, Interner};
pub use warpspec_value::{
    Budget, Cancel, Cutoff, Dom, Items, LIST_LIMIT, Lazy, LazyEval, LazyFilterId, LazyFunId,
    LazySet, Listed, Origin, TICKS_PER_CLOCK, TICKS_PER_MEMORY, Value, Walk, cmp,
    definitely_non_enumerable, eq, failed_filter_error, fingerprinted, finite, finite_val,
    fun_sorted, holds_multi_field_record, holds_unlisted_union, holds_unsorted, is_empty_reducible,
    is_reducible, is_set_enum, is_unlisted, lazy_len, materialize, member, model_type, same,
    set_enum_items, strictly_sorted, subset_at, subseteq, tlc_is_empty, tlc_size,
    union_walk_refused, unprintable_initial, unsorted_enum, unsorted_error, walkable,
};
/// Visits every `Value::Lazy` handle reachable from `v` in deterministic pre-order that
/// matches wire encoding/decoding order, so coordinator and worker traversals assign
/// identical indices to every nested `LazySet`.
pub(crate) fn visit_lazy_values(v: &Value, f: &mut impl FnMut(&LazySet)) {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => {}
        Value::Set(xs) | Value::Seq(xs, _) => {
            for x in xs.iter() {
                visit_lazy_values(x, f);
            }
        }
        Value::Rec(fs, _) => {
            for (_, x) in fs.iter() {
                visit_lazy_values(x, f);
            }
        }
        Value::Fun(kv, _) => {
            for (k, x) in kv.iter() {
                visit_lazy_values(k, f);
                visit_lazy_values(x, f);
            }
        }
        Value::LazyFun(_) => {}
        Value::Lazy(l) => {
            f(l);
            match &**l {
                Lazy::Any
                | Lazy::Interval(..)
                | Lazy::Nat
                | Lazy::Int
                | Lazy::Strings
                | Lazy::Filter(_) => {}
                Lazy::Held(xs, held) => {
                    for x in xs.iter() {
                        visit_lazy_values(x, f);
                    }
                    visit_lazy_values(held, f);
                }
                Lazy::Perms(s) | Lazy::Subset(s) | Lazy::Seq(s) | Lazy::Union(s) => {
                    visit_lazy_values(s, f)
                }
                Lazy::FailedFilter(s, passed, _) => {
                    visit_lazy_values(s, f);
                    for x in passed.iter() {
                        visit_lazy_values(x, f);
                    }
                }
                Lazy::FunSet(d, r) => {
                    visit_lazy_values(d, f);
                    visit_lazy_values(r, f);
                }
                Lazy::RecSet(fs) => {
                    for (_, s) in fs {
                        visit_lazy_values(s, f);
                    }
                }
                Lazy::Product(ss) => {
                    for s in ss {
                        visit_lazy_values(s, f);
                    }
                }
                Lazy::Cup(a, b, _) | Lazy::Cap(a, b) | Lazy::Diff(a, b) => {
                    visit_lazy_values(a, f);
                    visit_lazy_values(b, f);
                }
                Lazy::Unreduced(xs, _, origin) => {
                    for x in xs.iter() {
                        visit_lazy_values(x, f);
                    }
                    match origin {
                        Origin::Filter(s, _) => visit_lazy_values(s, f),
                        Origin::Cap(a, b) | Origin::Diff(a, b) => {
                            visit_lazy_values(a, f);
                            visit_lazy_values(b, f);
                        }
                        Origin::Enum => {}
                    }
                }
            }
        }
    }
}

/// Clear sources in a value with no handles into the closure arenas
pub(crate) fn clear_inline_sources(v: &Value) {
    // the cached flag includes every lazy set except integer intervals
    if v.has_model() {
        visit_lazy_values(v, &mut LazySet::clear_source);
    }
}
