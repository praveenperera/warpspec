//! Values whose printing or fingerprinting raises what TLC deferred

use warpspec_value::error::Fault;
use warpspec_value::error::R;

use super::Value;
use super::budget::Budget;
use super::classify::is_unlisted;
use super::closure::FilterFailure;
use super::compare::cmp;
use super::convert::materialize;
use super::lazy::{Lazy, LazySet, Origin};

impl Value {
    /// Whether formatting `self` with [`Self::write_tla`] or [`Self::to_json`] would emit a
    /// placeholder (`<function>` or `<filter>`) instead of TLC's value text
    pub fn has_opaque_lazy(&self) -> bool {
        contains_lazy(self, LazyQuery::Opaque)
    }
}

/// Whether `v`, a value whose sets are all listed, equals one TLC prints otherwise. A listing
/// does not tell an interval `1..3`, a `SUBSET S` or a `Permutations(S)` from the same members
/// given one by one
pub fn may_print_described(v: &Value) -> bool {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => false,
        Value::LazyFun(_) | Value::Lazy(_) => true,
        Value::Misread(m) => may_print_described(m.look()),
        Value::Set(xs) => {
            is_consecutive(xs)
                || is_power_set(xs)
                || are_permutations(xs)
                || xs.iter().any(may_print_described)
        }
        Value::Seq(xs, _) => xs.iter().any(may_print_described),
        Value::Rec(fs, _) => fs.iter().any(|(_, x)| may_print_described(x)),
        Value::Fun(kv, _) => kv
            .iter()
            .any(|(k, x)| may_print_described(k) || may_print_described(x)),
    }
}

/// An empty interval prints as the empty set does
fn is_consecutive(xs: &[Value]) -> bool {
    let ints: Option<Vec<i64>> = xs
        .iter()
        .map(|x| match x {
            Value::Int(n) => Some(*n),
            _ => None,
        })
        .collect();
    ints.and_then(|ints| Some((*ints.iter().min()?, *ints.iter().max()?)))
        .is_some_and(|(low, high)| high.abs_diff(low) == xs.len() as u64 - 1)
}

/// Sets that are as many as their largest has subsets
fn is_power_set(xs: &[Value]) -> bool {
    let sizes: Option<Vec<usize>> = xs
        .iter()
        .map(|x| match x {
            Value::Set(members) => Some(members.len()),
            _ => None,
        })
        .collect();
    sizes
        .and_then(|sizes| sizes.into_iter().max())
        .and_then(|largest| 1usize.checked_shl(u32::try_from(largest).ok()?))
        == Some(xs.len())
}

/// Functions from some keys onto the same ones, as many as those have orders
fn are_permutations(xs: &[Value]) -> bool {
    let orders = |x: &Value| {
        let (keys, values): (Vec<Value>, Vec<&Value>) = match x {
            Value::Seq(entries, _) => (1..).map(Value::Int).zip(entries.iter()).unzip(),
            Value::Fun(entries, _) => entries.iter().map(|(k, x)| (k.clone(), x)).unzip(),
            Value::Rec(entries, _) => entries
                .iter()
                .map(|(n, x)| (Value::Str(n.clone()), x))
                .unzip(),
            _ => return None,
        };
        let alike = |a: &Value, b: &Value| a.to_string() == b.to_string();
        keys.iter()
            .all(|k| values.iter().any(|x| alike(k, x)))
            .then(|| (1..=keys.len()).try_fold(1usize, |n, k| n.checked_mul(k)))?
    };
    xs.first().and_then(orders) == Some(xs.len())
}

/// Whether `v` holds a non-enumerable [`Lazy::Union`], whose `UnionValue.toString` ignores
/// `swallow` in TLC and throws an uncaught `RuntimeException` when TLC formats an initial
/// state error (exit 255)
pub fn holds_unlisted_union(v: &Value) -> bool {
    contains_lazy(v, LazyQuery::UnlistedUnion)
}

#[derive(Clone, Copy)]
enum LazyQuery {
    Opaque,
    UnlistedUnion,
    FailedFilter,
}

fn contains_lazy(v: &Value, query: LazyQuery) -> bool {
    let contains = |x: &Value| contains_lazy(x, query);
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => false,
        Value::LazyFun(_) => matches!(query, LazyQuery::Opaque),
        Value::Misread(m) => m.either(contains),
        Value::Set(xs) | Value::Seq(xs, _) => xs.stored().iter().any(contains),
        Value::Rec(fs, _) => fs.stored().iter().any(|(_, x)| contains(x)),
        Value::Fun(kv, _) => (kv.stored().iter()).any(|(k, x)| contains(k) || contains(x)),
        Value::Lazy(l) => match &**l {
            Lazy::Union(_) if matches!(query, LazyQuery::UnlistedUnion) && is_unlisted(l) => true,
            Lazy::Union(s) | Lazy::Subset(s) | Lazy::Seq(s) | Lazy::Perms(s) => contains(s),
            Lazy::FunSet(a, b) | Lazy::Cup(a, b, _) | Lazy::Cap(a, b) | Lazy::Diff(a, b) => {
                contains(a) || contains(b)
            }
            Lazy::RecSet(fs) => fs.iter().any(|(_, s)| contains(s)),
            Lazy::Product(ss) => ss.iter().any(contains),
            Lazy::Unreduced(xs, _, origin) => {
                xs.iter().any(contains)
                    || matches!(query, LazyQuery::Opaque)
                        && match origin {
                            Origin::Filter(s, _) => contains(s),
                            Origin::Cap(a, b) | Origin::Diff(a, b) => contains(a) || contains(b),
                            Origin::Enum => false,
                        }
            }
            Lazy::Held(xs, held) => {
                xs.iter().any(contains)
                    || matches!(query, LazyQuery::UnlistedUnion | LazyQuery::Opaque)
                        && contains(held)
            }
            Lazy::FailedFilter(base, passed, _) => match query {
                LazyQuery::FailedFilter => true,
                LazyQuery::UnlistedUnion | LazyQuery::Opaque => {
                    contains(base) || passed.iter().any(contains)
                }
            },
            Lazy::Filter(_) => matches!(query, LazyQuery::Opaque),
            Lazy::Any | Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => false,
        },
    }
}

impl Value {
    /// The module error TLC raises about this argument, or the error printing the argument
    /// raises first, as Java prints the argument before it throws
    pub fn module_fault(&self, message: impl Into<String>) -> Fault {
        match check_diagnostic(self) {
            Ok(()) => Fault::module(message),
            Err(fault) => fault,
        }
    }
}

/// Checks the value a Java override prints before throwing a module exception.
/// Binary set operations can fall back to printing their operands. UnionValue
/// always lists and normalizes the result. Opaque closures need the evaluator,
/// so their diagnostic cannot establish an exception class here
pub fn check_diagnostic(v: &Value) -> R<()> {
    let opaque = || Fault::unsupported("printing a deferred function or filter in a module error");
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => Ok(()),
        Value::LazyFun(_) => Err(opaque()),
        Value::Misread(m) => check_diagnostic(m.look()),
        Value::Set(xs) => {
            // staged sets may have been ordered structurally, without TLC's
            // type checks. Printing them forces comparisons, even inside Seq
            for pair in xs.windows(2) {
                cmp(&pair[0], &pair[1], Budget::DIAGNOSTIC)?;
            }
            xs.iter().try_for_each(check_diagnostic)
        }
        Value::Seq(xs, _) => xs.iter().try_for_each(check_diagnostic),
        Value::Rec(fs, _) => fs.iter().try_for_each(|(_, x)| check_diagnostic(x)),
        Value::Fun(kv, _) => kv.iter().try_for_each(|(k, x)| {
            check_diagnostic(k)?;
            check_diagnostic(x)
        }),
        Value::Lazy(l) => match &**l {
            Lazy::Any | Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => Ok(()),
            Lazy::Filter(_) => Err(opaque()),
            Lazy::FailedFilter(_, _, err) => Err(err.error().to_fault()),
            Lazy::Unreduced(xs, _, Origin::Enum) => l
                .normalize_literal(xs, Budget::DIAGNOSTIC)?
                .iter()
                .try_for_each(check_diagnostic),
            Lazy::Union(_) | Lazy::Unreduced(_, _, Origin::Filter(..)) => {
                if v.has_opaque_lazy() {
                    return Err(opaque());
                }
                if let Lazy::Unreduced(_, _, Origin::Filter(base, _)) = &**l {
                    check_diagnostic(base)?;
                }
                v.members(Budget::DIAGNOSTIC)?
                    .iter()
                    .try_for_each(check_diagnostic)
            }
            Lazy::Held(xs, _) => xs.iter().try_for_each(check_diagnostic),
            Lazy::Perms(s) | Lazy::Subset(s) | Lazy::Seq(s) => check_diagnostic(s),
            Lazy::FunSet(a, b)
            | Lazy::Cup(a, b, _)
            | Lazy::Cap(a, b)
            | Lazy::Diff(a, b)
            | Lazy::Unreduced(_, _, Origin::Cap(a, b) | Origin::Diff(a, b)) => {
                check_diagnostic(a)?;
                check_diagnostic(b)
            }
            Lazy::RecSet(fs) => fs.iter().try_for_each(|(_, s)| check_diagnostic(s)),
            Lazy::Product(ss) => ss.iter().try_for_each(check_diagnostic),
        },
    }
}

/// Whether TLC's `Value.toString()` (with `swallow = true` and `TLCGlobals.expand = true`) is
/// known to print `v` without raising an error. Normalizes set enumerations and lists unions
/// using `compareTo` without fingerprinting members, mutating caches/orders, or evaluating
/// opaque closures
pub fn tlc_prints(v: &Value, budget: Budget<'_>) -> bool {
    if budget.tick().is_err() {
        return false;
    }
    let all = |xs: &[&Value]| xs.iter().all(|x| tlc_prints(x, budget));
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => true,
        Value::Misread(m) => tlc_prints(m.look(), budget),
        // `FcnLambdaValue.toString` catches any failure in `toFcnRcd().toString()` and falls
        // back to `params.toString()`, which prints each domain set
        Value::LazyFun(id) => budget
            .lazy_eval()
            .and_then(|eval| eval.fun_domain(*id))
            .is_ok_and(|domain| tlc_prints(&domain, budget)),
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().all(|x| tlc_prints(x, budget)),
        Value::Rec(fs, _) => fs.stored().iter().all(|(_, x)| tlc_prints(x, budget)),
        Value::Fun(kv, _) => kv.iter().all(|(k, x)| all(&[k, x])),
        Value::Lazy(l) => match &**l {
            Lazy::Any | Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => true,
            // TLC prints one of these as written where it is too large to list or infinite
            Lazy::Seq(s) | Lazy::Perms(s) => tlc_prints(s, budget),
            // `SubsetValue.toString` sizes its base first, which a function answers with its
            // length, and then lists the set with nothing to catch the failure
            Lazy::Subset(s) => !s.is_fcn() && tlc_prints(s, budget),
            Lazy::FunSet(s, t) => all(&[s, t]),
            Lazy::RecSet(fs) => fs.iter().all(|(_, s)| tlc_prints(s, budget)),
            Lazy::Product(sets) => sets.iter().all(|s| tlc_prints(s, budget)),
            Lazy::Held(xs, _) => xs.iter().all(|x| tlc_prints(x, budget)),
            // where listing one of these fails, TLC catches Throwable (swallow = true) and
            // prints what it was built from
            Lazy::Cup(s, t, _)
            | Lazy::Cap(s, t)
            | Lazy::Diff(s, t)
            | Lazy::Unreduced(_, _, Origin::Cap(s, t) | Origin::Diff(s, t)) => all(&[s, t]),
            Lazy::FailedFilter(s, ..) | Lazy::Unreduced(_, _, Origin::Filter(s, _)) => {
                tlc_prints(s, budget)
            }
            // `SetPredValue.toString` catches any failure in `toSetEnum().toString()` and falls
            // back to printing `inVal`
            Lazy::Filter(id) => budget
                .lazy_eval()
                .and_then(|eval| eval.filter_base(*id))
                .is_ok_and(|base| tlc_prints(&base, budget)),
            // `SetEnumValue.toString` normalizes via `ValueVec.sort(true)` (comparing members
            // with `compareTo` without fingerprinting; zero comparisons for at most one member),
            // then prints each resulting member
            Lazy::Unreduced(xs, _, Origin::Enum) => l
                .normalize_literal(xs, budget.pure_check())
                .is_ok_and(|sorted| sorted.iter().all(|x| tlc_prints(x, budget))),
            // `UnionValue.toString` has no try/catch around `toSetEnum().toString()`: it lists
            // into a `SetEnumValue` (without fingerprinting), normalizes with `compareTo`, and
            // prints each resulting member
            Lazy::Union(_) => materialize(l, budget.pure_check())
                .ok()
                .and_then(|v| match v {
                    Value::Set(xs) => Some(xs),
                    _ => None,
                })
                .is_some_and(|xs| xs.iter().all(|x| tlc_prints(x, budget))),
        },
    }
}

/// Whether `v` holds a literal that TLC has yet to sort ([`Origin::Enum`])
pub fn holds_unsorted(v: &Value) -> bool {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::LazyFun(_) => {
            false
        }
        Value::Misread(m) => m.either(holds_unsorted),
        Value::Set(xs) | Value::Seq(xs, _) => xs.stored().iter().any(holds_unsorted),
        Value::Rec(fs, _) => fs.stored().iter().any(|(_, x)| holds_unsorted(x)),
        Value::Fun(kv, _) => {
            (kv.stored().iter()).any(|(k, x)| holds_unsorted(k) || holds_unsorted(x))
        }
        Value::Lazy(l) => match &**l {
            Lazy::Unreduced(_, _, Origin::Enum) => l
                .sorted_literal()
                .is_none_or(|xs| xs.iter().any(holds_unsorted)),
            Lazy::Union(s) => holds_unsorted(s),
            Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => xs.iter().any(holds_unsorted),
            Lazy::FailedFilter(base, _, _) => holds_unsorted(base),
            _ => false,
        },
    }
}

/// The comparison error TLC raises sorting an unsorted set enumeration ([`Origin::Enum`])
/// inside `v`, when `v` holds one
pub fn unsorted_error(v: &Value, budget: Budget<'_>) -> Option<Fault> {
    sort_failure(v, budget).map(|(set, fault)| set.caught(fault, budget))
}

/// An incompatible comparison that fails again when TLC prints the initial state
pub fn unprintable_initial(v: &Value, budget: Budget<'_>) -> Option<Fault> {
    let (_, fault) = sort_failure(v, budget)?;
    matches!(fault, Fault::Eval(_)).then_some(fault)
}

// Fingerprinting visits concrete children in order. A model union hides its source,
// a literal sorts after its children, and a failed filter precedes its base.
fn listing_failure<'a, T>(v: &'a Value, check: &impl Fn(&'a LazySet) -> Option<T>) -> Option<T> {
    let visit = |x| listing_failure(x, check);
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::LazyFun(_) => {
            None
        }
        Value::Misread(m) => visit(m.look()),
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().find_map(visit),
        Value::Rec(fs, _) => fs.stored().iter().find_map(|(_, x)| visit(x)),
        Value::Fun(kv, _) => kv.iter().find_map(|(k, x)| visit(k).or_else(|| visit(x))),
        Value::Lazy(l) if l.is_model_union() => None,
        Value::Lazy(l) => match &**l {
            Lazy::Union(s) => visit(s),
            Lazy::Unreduced(xs, ..) => xs.iter().find_map(visit).or_else(|| check(l)),
            Lazy::Held(xs, _) => xs.iter().find_map(visit),
            Lazy::FailedFilter(base, _, _) => check(l).or_else(|| visit(base)),
            _ => None,
        },
    }
}

fn sort_failure<'a>(v: &'a Value, budget: Budget<'_>) -> Option<(&'a LazySet, Fault)> {
    listing_failure(v, &|l| match &**l {
        Lazy::Unreduced(xs, _, Origin::Enum) => l
            .normalize_literal(xs, budget.for_storage())
            .err()
            .map(|f| (l, f)),
        _ => None,
    })
}

/// The deferred error TLC raises fingerprinting `v` when `v` holds a lazy filter whose
/// predicate failed ([`Lazy::FailedFilter`])
pub fn failed_filter_error(v: &Value, budget: Budget<'_>) -> Option<Fault> {
    filter_failure(v).map(|failure| failure.raise(budget))
}

/// The failure [`failed_filter_error`] raises
pub fn filter_failure(v: &Value) -> Option<&FilterFailure> {
    listing_failure(v, &|l| match &**l {
        Lazy::FailedFilter(_, _, err) => Some(err),
        _ => None,
    })
}

/// Whether `v` contains any [`Lazy::FailedFilter`] at any depth, including inside lazy set
/// combinators (`\cup`, `\cap`, `\`, etc.) whose listing would hit the deferred predicate error
pub fn contains_failed_filter(v: &Value) -> bool {
    contains_lazy(v, LazyQuery::FailedFilter)
}
