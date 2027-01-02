//! Canonical TLC value representation, ordering, equality, membership, and lazy sets
//! re-exported from [`warpspec_value`] and [`warpspec_sema`].

use std::cell::{Cell, OnceCell};

pub use warpspec_sema::{Atom, Interner};
pub use warpspec_tlc_value::{
    Budget, Cancel, Cutoff, Dom, FilterFailure, Items, KeyWalk, Lazy, LazyEval, LazyFilterId,
    LazyFunId, LazySet, Listed, Origin, RecordForm, SetCount, TICKS_PER_CLOCK, TICKS_PER_MEMORY,
    Value, Walk, always_one_object, any_lazy_filter, check_diagnostic, check_interval_size, cmp,
    contains_failed_filter, definitely_non_enumerable, eq, failed_filter_error, filter_failure,
    fingerprinted, fun_sorted, holds_unsized, holds_unsorted, is_empty_reducible, is_reducible,
    is_unlisted, is_user_value, lazy_count, lazy_len, listing_size, member, model_type, same,
    shares, still_holds, strictly_sorted, subset_at, subseteq, tlc_is_empty, tlc_prints, tlc_size,
    to_set_enum, union_walk_refused, unprintable, unsorted_enum, unsorted_error, walkable,
};
pub use warpspec_value::LIST_LIMIT;

/// Visits every `Value::Lazy` handle reachable from `v` in deterministic pre-order that
/// matches wire encoding/decoding order, so coordinator and worker traversals assign
/// identical indices to every nested `LazySet`.
pub(crate) fn visit_lazy_values(v: &Value, f: &mut impl FnMut(&LazySet)) {
    visit_values(v, &mut |v| {
        if let Value::Lazy(l) = v {
            f(l);
        }
    });
}

/// Check the original fields before TLC's unquoted record syntax loses their boundaries
pub(crate) fn check_replay_text(v: &Value) -> crate::error::R<()> {
    let mut result = Ok(());
    visit_values(v, &mut |v| {
        if let Value::Rec(fs, RecordForm::Record) = v {
            for (name, _) in fs.stored() {
                let key = name.as_str();
                if key.contains("|->") || key.contains([']', ',']) || key.trim() != key {
                    result = Err(crate::error::Fault::unsupported(format!(
                        "replaying the unquoted record field {key:?} in TLC text"
                    )));
                    break;
                }
            }
        }
    });
    result
}

/// A fresh evaluation must own its listing, source and normalization cells.
/// Cloning a container shares those cells even when they are nested
pub(crate) fn can_reuse(v: &Value) -> bool {
    let mut stable = true;
    visit_values(v, &mut |x| {
        stable &= !x.has_mutable_order() && !matches!(x, Value::Lazy(_) | Value::LazyFun(_));
    });
    stable
}

/// Whether listing this set can change the order or multiplicity of its keys
pub(crate) fn unstable_walk(set: &Lazy) -> bool {
    matches!(
        set,
        Lazy::Union(_)
            | Lazy::Perms(_)
            | Lazy::Cup(..)
            | Lazy::Filter(_)
            | Lazy::FailedFilter(..)
            | Lazy::Unreduced(..)
    )
}

/// Only reuse a completed walk with stable enumeration order and no lazy
/// objects in its output. A union can lose duplicates when TLC lists it
pub(crate) fn can_reuse_filter(base: &Value, xs: &Items<Value>) -> bool {
    let mut reusable = true;
    visit_values(base, &mut |v| {
        reusable &= !v.has_mutable_order()
            && match v {
                Value::LazyFun(_) => false,
                Value::Lazy(l) => match &**l {
                    // listing a singleton cannot change its walk. Larger literals
                    // must have completed their comparisons before we reuse a walk
                    Lazy::Unreduced(items, _, Origin::Enum) => {
                        items.len() <= 1 || l.sorted_literal().is_some()
                    }
                    set => !unstable_walk(set),
                },
                _ => true,
            };
    });
    reusable && xs.iter().all(can_reuse)
}

fn visit_values(v: &Value, f: &mut impl FnMut(&Value)) {
    f(v);
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => {}
        Value::Misread(m) => m.both().into_iter().for_each(|x| visit_values(x, f)),
        Value::Set(xs) | Value::Seq(xs, _) => {
            for x in xs.stored() {
                visit_values(x, f);
            }
        }
        Value::Rec(fs, _) => {
            for (_, x) in fs.stored() {
                visit_values(x, f);
            }
        }
        Value::Fun(kv, _) => {
            for (k, x) in kv.stored() {
                visit_values(k, f);
                visit_values(x, f);
            }
        }
        Value::LazyFun(_) => {}
        Value::Lazy(l) => match &**l {
            Lazy::Any
            | Lazy::Interval(..)
            | Lazy::Nat
            | Lazy::Int
            | Lazy::Strings
            | Lazy::Filter(_) => {}
            Lazy::Held(xs, held) => {
                for x in xs.iter() {
                    visit_values(x, f);
                }
                visit_values(held, f);
            }
            Lazy::Perms(s) | Lazy::Subset(s) | Lazy::Seq(s) | Lazy::Union(s) => visit_values(s, f),
            Lazy::FailedFilter(s, passed, _) => {
                visit_values(s, f);
                for x in passed.iter() {
                    visit_values(x, f);
                }
            }
            Lazy::FunSet(d, r) => {
                visit_values(d, f);
                visit_values(r, f);
            }
            Lazy::RecSet(fs) => {
                for (_, s) in fs {
                    visit_values(s, f);
                }
            }
            Lazy::Product(ss) => {
                for s in ss {
                    visit_values(s, f);
                }
            }
            Lazy::Cup(a, b, _) | Lazy::Cap(a, b) | Lazy::Diff(a, b) => {
                visit_values(a, f);
                visit_values(b, f);
            }
            Lazy::Unreduced(xs, _, origin) => {
                for x in xs.iter() {
                    visit_values(x, f);
                }
                match origin {
                    Origin::Filter(s, _) => visit_values(s, f),
                    Origin::Cap(a, b) | Origin::Diff(a, b) => {
                        visit_values(a, f);
                        visit_values(b, f);
                    }
                    Origin::Enum => {}
                }
            }
        },
    }
}

/// Whether `v` holds a value TLC's state queue changes as it writes a state and reads it back
/// ([`warpspec_tlc_value::order::read_back`])
pub(crate) fn changes_when_read_back(v: &Value) -> bool {
    // every value holding one is flagged as if it held a model value
    v.has_model()
        && match v {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => false,
            // whatever looks into one is refused, in whichever form the state holds it
            Value::Misread(_) => false,
            Value::Set(xs) | Value::Seq(xs, _) => xs.stored().iter().any(changes_when_read_back),
            Value::Rec(fs, _) => fs.stored().iter().any(|(_, x)| changes_when_read_back(x)),
            Value::Fun(kv, _) => (kv.stored().iter())
                .any(|(k, x)| changes_when_read_back(k) || changes_when_read_back(x)),
            Value::LazyFun(_) | Value::Lazy(_) => true,
        }
}

/// Whether `v` holds a filter kept as its predicate, as listing it may fail or have effects
pub(crate) fn holds_filter_closure(v: &Value) -> bool {
    let mut found = false;
    if v.has_model() {
        visit_lazy_values(v, &mut |l| {
            found |= matches!(&**l, Lazy::Filter(_) | Lazy::FailedFilter(..));
        });
    }
    found
}

/// The functions `v` holds unbuilt or built from their entries
pub(crate) fn lazy_functions(v: &Value) -> Vec<LazyFunId> {
    let mut ids = Vec::new();
    // every value holding one is flagged as if it held a model value
    if v.has_model() {
        visit_values(v, &mut |v| {
            if let Value::LazyFun(id) = v {
                ids.push(*id);
            }
        });
    }
    ids
}

/// Clear sources in a value with no handles into the closure arenas
pub(crate) fn clear_inline_sources(v: &Value) {
    // the cached flag includes every lazy set except integer intervals
    if v.has_model() {
        visit_lazy_values(v, &mut LazySet::clear_source);
    }
}

use crate::error::{Fault, R};
use warpspec_tlc_value::{Carried, Obligation, ObligationSet, Site, Unmet};

/// A lazy function and the work TLC postpones until it converts the whole function
#[derive(Clone)]
pub(crate) struct PendingFunction<T> {
    site: Site,
    entry: Carried<T>,
    conversion: OnceCell<Conversion>,
    /// Why TLC may have built the function already, where its spec does not decide
    undecided: Cell<Option<Undecided>>,
}

/// What may or may not have converted a function TLC shares
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Undecided {
    /// TLC's state queue writes a full page of states to disk on a thread of its own, which
    /// converts the functions they hold while the search goes on
    QueueWriter,
}

impl Undecided {
    /// The refusal of an action the two forms answer differently
    fn refusal(self) -> Fault {
        Fault::unsupported(match self {
            Self::QueueWriter => {
                "an action through a stored function another state shares, where whether TLC \
                 built it depends on when its state queue writes that state to disk"
            }
        })
    }
}

/// How an action enters a stored function, as `Tool.getNextStates` tests the object it finds
pub(crate) enum ActionForm<'a, T> {
    /// TLC holds it unbuilt, so the action walks the body of the entry
    Walked(&'a T),
    /// TLC built it, so the action tests the value of the entry
    Tested,
}

/// A whole-function comparison does not prove that normalization preserved the key walk
#[derive(Clone)]
pub(crate) enum Conversion {
    Indexed(Value),
    WholeOnly(Value),
}

impl Conversion {
    pub(crate) fn graph(&self) -> &Value {
        match self {
            Self::Indexed(v) | Self::WholeOnly(v) => v,
        }
    }
}

/// Evidence for a use that observes the function's keys rather than the whole graph
pub(crate) enum FunctionView<'a, T> {
    Lambda(&'a T),
    Graph(&'a Value),
}

impl<T> PendingFunction<T> {
    pub(crate) fn new(entry: T) -> Self {
        let site = Site::new("lazy function materialization");
        Self {
            entry: Carried::new(entry, ObligationSet::one(Obligation::Forced(site.clone()))),
            site,
            conversion: OnceCell::new(),
            undecided: Cell::new(None),
        }
    }

    /// Records that TLC may have converted the function or be about to
    pub(crate) fn leave_undecided(&self, why: Undecided) {
        self.undecided.set(Some(why));
    }

    /// The one answer to whether TLC still holds the function unbuilt where an action applies
    /// it. `same` tells whether walking an entry and testing its value step alike, which is
    /// all an undecided conversion may leave open
    pub(crate) fn action_form(&self, same: impl FnOnce(&T) -> bool) -> R<ActionForm<'_, T>> {
        if self.conversion.get().is_some() {
            return Ok(ActionForm::Tested);
        }
        let entry = self.entry();
        match self.undecided.get() {
            Some(why) if !same(entry) => Err(why.refusal()),
            _ => Ok(ActionForm::Walked(entry)),
        }
    }

    pub(crate) fn view(&self) -> R<FunctionView<'_, T>> {
        match self.conversion.get() {
            None => Ok(FunctionView::Lambda(self.entry.value())),
            Some(Conversion::Indexed(v)) => Ok(FunctionView::Graph(v)),
            Some(Conversion::WholeOnly(_)) => Err(Fault::unsupported(
                "using converted function keys whose walk may reorder or repeat",
            )),
        }
    }

    pub(crate) fn entry(&self) -> &T {
        self.entry.value()
    }

    pub(crate) fn graph(&self) -> Option<&Value> {
        self.conversion.get().map(Conversion::graph)
    }

    /// The graph every later use reads, where TLC is known to have built the function. An
    /// empty graph has lost how many parameters the function took, which a conversion to a
    /// tuple still asks
    pub(crate) fn built(&self) -> Option<&Value> {
        match self.conversion.get()? {
            Conversion::WholeOnly(_) => None,
            Conversion::Indexed(Value::Seq(xs, _)) if xs.is_empty() => None,
            Conversion::Indexed(graph) => Some(graph),
        }
    }

    pub(crate) fn converted(&self, conversion: Conversion) -> R<()> {
        self.conversion
            .set(conversion)
            .map_err(|_| Fault::Internal("recursive function conversion".into()))
    }

    /// The same function, and what TLC built of it, with its entry given by `f`
    pub(crate) fn with_entry(self, f: impl FnOnce(T) -> T) -> Self {
        Self {
            entry: self.entry.map(f),
            ..self
        }
    }

    /// Drops a conversion the search made to read the function where TLC reads nothing of it
    pub(crate) fn leave_unconverted(&mut self) {
        self.conversion.take();
    }

    pub(crate) fn update(self, f: impl FnOnce(&mut T)) -> R<Self> {
        if let FunctionView::Graph(_) = self.view()? {
            return Err(Fault::Internal("lazy update of a converted graph".into()));
        }
        Ok(Self {
            site: self.site,
            conversion: OnceCell::new(),
            undecided: self.undecided,
            entry: self.entry.map(|mut entry| {
                f(&mut entry);
                entry
            }),
        })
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
    failure: FilterFailure,
}

impl FilterPrefix {
    pub(crate) fn new(passed: Items<Value>, failure: FilterFailure) -> Self {
        let site = Site::new("lazy filter predicate");
        Self {
            passed: Carried::pure(passed).with_obligation(Obligation::Deferred {
                site: site.clone(),
                fault: failure.error().clone(),
            }),
            site,
            failure,
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.passed.value().len()
    }

    pub(crate) fn get(&self, index: usize, budget: Budget<'_>) -> R<Value> {
        if let Some(v) = self.passed.value().get(index) {
            return Ok(v.clone());
        }
        let deferred = self
            .passed
            .obligations()
            .clone()
            .force(&self.site)
            .expect_err("a filter prefix ends at its deferred fault");
        Err(match self.failure.met_again_by_use() {
            true => self.failure.raise(budget),
            false => deferred,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::TlcError;

    #[test]
    fn a_filter_reuses_only_a_stable_literal_walk_and_concrete_output() {
        let items = Items::small(vec![Value::Int(2), Value::Int(1)]);
        let base = Value::unreduced_walk(items, false, Origin::Enum);
        let passed = Items::small(vec![Value::Int(1)]);
        assert!(!can_reuse_filter(&base, &passed));
        let sorted = base.members(Budget::TLC32_TEST).unwrap();
        assert_eq!(&*sorted, &[Value::Int(1), Value::Int(2)]);
        assert!(can_reuse_filter(&base, &passed));
        let singleton = Value::unreduced_walk(passed.clone(), false, Origin::Enum);
        assert!(can_reuse_filter(&singleton, &passed));
        assert!(!can_reuse_filter(&base, &Items::small(vec![singleton])));
        let union = Value::Lazy(LazySet::new(Lazy::Union(base.clone())));
        assert!(!can_reuse_filter(&union, &passed));
        let f = Value::insertion_function(
            vec![(Value::Int(2), Value::TRUE), (Value::Int(1), Value::TRUE)],
            Budget::TLC32_TEST,
        )
        .unwrap();
        let nested = Value::tuple(Items::small(vec![f.clone()]));
        assert!(!can_reuse_filter(&nested, &passed));
        assert!(!can_reuse_filter(
            &base,
            &Items::small(vec![nested.clone()])
        ));
        f.normalize_order_in(Budget::TLC32_TEST).unwrap();
        assert!(!can_reuse(&nested));
    }

    #[test]
    fn conversion_proves_whole_and_indexed_uses_separately() {
        let function = PendingFunction::new(41);
        let copy = function.clone();
        function
            .converted(Conversion::WholeOnly(Value::Int(42)))
            .unwrap();
        assert!(matches!(function.graph(), Some(Value::Int(42))));
        assert!(matches!(function.view(), Err(Fault::Unsupported(_))));
        assert!(matches!(copy.view(), Ok(FunctionView::Lambda(41))));
        copy.converted(Conversion::Indexed(Value::Int(43))).unwrap();
        assert!(matches!(
            copy.view(),
            Ok(FunctionView::Graph(Value::Int(43)))
        ));
    }

    #[test]
    fn forcing_a_copy_preserves_the_original_site_and_fault() {
        let function = PendingFunction::new(41);
        let updated = function.clone().update(|x| *x += 1).unwrap();
        assert!(matches!(
            updated.materialize(|x| Ok(Value::Int(x))),
            Ok(Value::Int(42))
        ));
        assert!(matches!(
            function.materialize(|x| Ok(Value::Int(x))),
            Ok(Value::Int(41))
        ));

        let fault = TlcError::Assert("reached the second member".into());
        let failure = FilterFailure::new(fault.clone());
        let prefix = FilterPrefix::new(Items::small(vec![Value::Int(7)]), failure);
        let budget = Budget::TLC32_TEST;
        assert!(matches!(prefix.get(0, budget), Ok(Value::Int(7))));
        let Err(error) = prefix.clone().get(1, budget) else {
            panic!("predicate must fail")
        };
        assert_eq!(TlcError::of(&error), Some(fault));
    }
}
