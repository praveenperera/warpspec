//! How many members a set has, by listing and by TLC's `size()` and `isEmpty()`

use warpspec_sema::Atom;
use warpspec_value::error::Fault;
use warpspec_value::error::R;

use super::Value;
use super::budget::Budget;
use super::classify::{
    definitely_non_enumerable, finite_val, is_empty, is_unlisted, nonempty, unlisted_error,
};
use super::convert::{materialize, materialize_inner};
use super::identity::{interval_len, oversized_interval};
use super::iterate::{has_element_after_init, walks_sorted};
use super::lazy::{Lazy, LazySet, Origin, Walk};
use super::member::member;
use super::receiver::{Raised, raise, unrecorded};
use super::report::filter_failure;

/// Exact cardinality of a set when countable without walking it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SetCount {
    /// Exact cardinality that fits in `u64`
    Exact(u64),
    /// Known finite set whose cardinality exceeds `u64::MAX` (and therefore every `-maxSetSize`)
    OverU64,
    /// Infinite, non-enumerable, or uncountable without walking (e.g. a filter, intersection, or difference)
    Unknown,
}

impl SetCount {
    pub fn exact(self) -> Option<u64> {
        match self {
            Self::Exact(n) => Some(n),
            Self::OverU64 | Self::Unknown => None,
        }
    }

    fn checked_mul_exact(self, k: u64) -> Self {
        match self {
            Self::Exact(a) => a.checked_mul(k).map_or(Self::OverU64, Self::Exact),
            Self::OverU64 => Self::OverU64,
            Self::Unknown => Self::Unknown,
        }
    }

    fn mul_over(self) -> Self {
        match self {
            Self::Exact(_) | Self::OverU64 => Self::OverU64,
            Self::Unknown => Self::Unknown,
        }
    }
}

/// How many members `v` has, distinguishing finite sets above `u64::MAX` from uncountable sets;
/// raises TLC's evaluation error when `v` is not a set
pub fn set_count(v: &Value, budget: Budget<'_>) -> R<SetCount> {
    match v {
        Value::Set(xs) => Ok(SetCount::Exact(xs.len() as u64)),
        Value::Lazy(l) => lazy_count(l, budget),
        _ => Err(Fault::eval(format!(
            "Attempted to enumerate {} {v}, which is not a set",
            v.describe()
        ))),
    }
}

/// How many members `v` has, or `None` when infinite or too many to count; raises TLC's
/// evaluation error when `v` is not a set
pub fn set_len(v: &Value, budget: Budget<'_>) -> R<Option<u64>> {
    set_count(v, budget).map(SetCount::exact)
}

/// How many members TLC's `size()` counts in the set `v`, raising the errors it raises: an
/// interval of more than 2^31 - 1 members, a count past TLC's 32-bit integers, a set TLC
/// cannot list (`Nat`, `Seq(S)`, `Nat \ {0}`) and a value that is not a set. This is what TLC
/// observes, which differs from the mathematical size [`lazy_len`] gives: TLC asks the size
/// or emptiness of each part of a set of functions, records or tuples in its own order, so
/// `Cardinality([0..2147483647 -> {0}])` fails on the domain's size although it is 1
pub fn tlc_size(v: &Value, budget: Budget<'_>) -> R<u64> {
    v.receive(budget, unrecorded, || size_inner(v, budget))
}

fn size_inner(v: &Value, budget: Budget<'_>) -> Raised<u64> {
    let max = *budget.integers.range().end() as u64;
    let over = || {
        if budget.integers == warpspec_sema::IntegerPolicy::Math {
            return Fault::unsupported("set size exceeds the signed 64-bit range");
        }
        Fault::eval(format!(
            "Overflow when computing the number of elements in {v}: TLC's integers are 32-bit"
        ))
    };
    let l = match v {
        Value::Set(xs) => return Ok(xs.len() as u64),
        Value::Lazy(l) => l,
        _ => {
            return raise(Fault::eval(format!(
                "Attempted to compute the number of elements of {} {v}, which is not a set",
                v.describe()
            )));
        }
    };
    match &**l {
        Lazy::Any => raise(Fault::eval("ANY has no size")),
        Lazy::Perms(_) => {
            let n = lazy_len(l, budget)?
                .filter(|n| *n <= max)
                .ok_or_else(over)?;
            l.list_permutations(budget);
            Ok(n)
        }
        Lazy::Interval(a, b) => {
            check_interval_size(*a, *b, budget)?;
            let n = interval_len(*a, *b);
            if n > max {
                return raise(over());
            }
            Ok(n)
        }
        Lazy::Cup(..) => {
            if is_unlisted(l) {
                let error = Fault::eval(format!(
                    "Attempted to compute the number of elements in {v}, which TLC cannot list"
                ));
                raise(unlisted_error(v, error, budget))
            } else {
                let len = materialize(l, budget)?.members(budget)?.len() as u64;
                budget.convert(v);
                Ok(len)
            }
        }
        // a literal already owns its vector. size forces its deferred comparison errors
        Lazy::Unreduced(_, Walk::Elements, Origin::Enum) => Ok(v.members(budget)?.len() as u64),
        // TLC normalizes the set to size it, which -maxSetSize bounds
        Lazy::Unreduced(..) => {
            let n = v.members(budget)?.len() as u64;
            budget.convert(v);
            Ok(n)
        }
        Lazy::Held(xs, _) => {
            l.list_permutations(budget);
            budget.convert(v);
            Ok(xs.len() as u64)
        }
        Lazy::FailedFilter(_, _, err) => raise(err.raise(budget)),
        Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => raise(Fault::eval(format!(
            "Attempted to compute the number of elements in the overridden value {v}."
        ))),
        // TLC lists the left side, testing each member it meets against the right one, until
        // the filter there fails
        Lazy::Diff(Value::Lazy(left), right)
            if let Lazy::FailedFilter(base, passed, failure) = &**left =>
        {
            for x in passed.iter() {
                budget.tick()?;
                member(x, right, budget).map_err(|f| match walks_sorted(base) {
                    true => f,
                    false => Fault::maybe_eval(format!(
                        "the number of elements in {v}, whose error depends on the order TLC walks its members in"
                    )),
                })?;
            }
            raise(failure.raise(budget))
        }
        // which error TLC meets first is unknown, and only a source gives them all one exit
        Lazy::Diff(left, _)
            if !budget.sources.tracks_expressions() && filter_failure(left).is_some() =>
        {
            raise(Fault::maybe_eval(format!(
                "the number of elements in {v}, which contains a filter whose predicate fails"
            )))
        }
        Lazy::Union(_) => {
            if definitely_non_enumerable(v, budget)? {
                let error = Fault::eval(format!(
                    "Attempted to compute the number of elements in {v}, which TLC cannot list"
                ));
                raise(unlisted_error(v, error, budget))
            } else {
                let n = materialize(l, budget)?.members(budget)?.len() as u64;
                budget.convert(v);
                Ok(n)
            }
        }
        Lazy::Cap(..) | Lazy::Diff(..) => {
            if is_unlisted(l) {
                let error = Fault::eval(format!(
                    "Attempted to compute the number of elements in {v}, which TLC cannot list"
                ));
                raise(unlisted_error(v, error, budget))
            } else {
                let n = materialize(l, budget)?.members(budget)?.len() as u64;
                budget.convert(v);
                Ok(n)
            }
        }
        Lazy::Filter(id) => Ok(budget
            .lazy_eval()?
            .filter_materialize(*id)?
            .members(budget)?
            .len() as u64),
        Lazy::Subset(s) => match tlc_size(s, budget)? {
            n if n > u64::from(max.ilog2()) => raise(over()),
            n => Ok(1 << n),
        },
        Lazy::FunSet(d, r) => {
            if tlc_is_empty(d, budget)? {
                return Ok(1);
            }
            if tlc_is_empty(r, budget)? {
                return Ok(0);
            }
            let rn = tlc_size(r, budget)?;
            if rn == 1 {
                return Ok(1);
            }
            let dn = tlc_size(d, budget)?;
            // rn is at least 2 here, so this stops within 64 rounds
            let mut n = 1u64;
            for _ in 0..dn {
                n = n.checked_mul(rn).ok_or_else(over)?;
                if n > max {
                    return raise(over());
                }
            }
            Ok(n)
        }
        Lazy::RecSet(fs) => {
            let mut ordered: Vec<&(Atom, Value)> = fs.iter().collect();
            ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
            Ok(tlc_product_size(
                ordered.iter().map(|(_, s)| s),
                &over,
                budget,
            )?)
        }
        Lazy::Product(ss) => Ok(tlc_product_size(ss.iter(), &over, budget)?),
    }
}

/// The `size()` TLC asks of a set it is about to hold in full: `toSetEnum` and `fingerPrint` of
/// an interval or a `SUBSET`, and the domain of a function it builds. A count past TLC's 32-bit
/// integers is its error under either integer policy, as it bounds what a check can hold and
/// not an integer the model computes, which [`tlc_size`] counts
pub fn listing_size(v: &Value, budget: Budget<'_>) -> R<u64> {
    tlc_size(v, budget.tlc_sizes())
}

/// Whether `v` holds an infinite set, an interval or a `SUBSET` that TLC fails to list by its
/// size, so that no state TLC stores holds it
pub fn holds_unsized(v: &Value, budget: Budget<'_>) -> bool {
    let holds = |x: &Value| holds_unsized(x, budget);
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::LazyFun(_) => {
            false
        }
        Value::Misread(m) => holds(m.look()),
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().any(holds),
        Value::Rec(fs, _) => fs.iter().any(|(_, x)| holds(x)),
        Value::Fun(kv, _) => kv.iter().any(|(k, x)| holds(k) || holds(x)),
        Value::Lazy(l) => match &**l {
            Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => true,
            Lazy::Interval(a, b) => oversized_interval(*a, *b),
            Lazy::Subset(s) => holds(s) || listing_size(v, budget).is_err_and(|f| f.is_tlc_error()),
            Lazy::Unreduced(xs, _, Origin::Enum) => xs.iter().any(holds),
            Lazy::Any
            | Lazy::Perms(_)
            | Lazy::FunSet(..)
            | Lazy::RecSet(_)
            | Lazy::Product(_)
            | Lazy::Cup(..)
            | Lazy::Cap(..)
            | Lazy::Diff(..)
            | Lazy::Union(_)
            | Lazy::Filter(_)
            | Lazy::Unreduced(..)
            | Lazy::Held(..)
            | Lazy::FailedFilter(..) => false,
        },
    }
}

/// The size TLC's `IntervalValue.toSetEnum()` asks before it lists `a..b`, which fails past
/// 2^31 - 1 members under TLC's integers. Signed 64-bit checks have no such limit
pub fn check_interval_size(a: i64, b: i64, budget: Budget<'_>) -> R<()> {
    match budget.integers {
        warpspec_sema::IntegerPolicy::Tlc32 if oversized_interval(a, b) => {
            Err(Fault::eval(format!(
                "Size of interval value exceeds the maximum representable size (32bits): {a}..{b}."
            )))
        }
        warpspec_sema::IntegerPolicy::Tlc32 | warpspec_sema::IntegerPolicy::Math => Ok(()),
    }
}

/// TLC's `size()` of a set of records or tuples with parts `parts`: 0 when one is empty, asked
/// of each in order until one is, and otherwise their product within the selected range
fn tlc_product_size<'a>(
    parts: impl Iterator<Item = &'a Value> + Clone,
    over: &dyn Fn() -> Fault,
    budget: Budget<'_>,
) -> R<u64> {
    for s in parts.clone() {
        if tlc_is_empty(s, budget)? {
            return Ok(0);
        }
    }
    let mut n = 1u64;
    for s in parts {
        n = n.checked_mul(tlc_size(s, budget)?).ok_or_else(over)?;
        if n > *budget.integers.range().end() as u64 {
            return Err(over());
        }
    }
    Ok(n)
}

/// Whether the set `v` is empty as TLC's `isEmpty()` tells it, raising the errors it raises:
/// it asks an interval its size, which fails past 2^31 - 1 members, and fails on a value
/// that is not a set
pub fn tlc_is_empty(v: &Value, budget: Budget<'_>) -> R<bool> {
    let l = match v {
        Value::Set(xs) => return Ok(xs.is_empty()),
        Value::Lazy(l) => l,
        _ => {
            return Err(Fault::eval(format!(
                "Attempted to check whether {} {v} is empty, which is not a set",
                v.describe()
            )));
        }
    };
    match &**l {
        // TLC's IntervalValue.isEmpty() checks size() == 0 (enforcing the 32-bit bound),
        // while SetEnumValue / SetPredValue / SetCapValue / SetDiffValue / UnionValue
        // check elements().nextElement() == null without sorting or checking -maxSetSize
        // TLC's `UserObj.isEmpty` refuses with its own message
        Lazy::Any => Err(Fault::eval("Shouldn't call isEmpty() on value ANY")),
        Lazy::Perms(_) => Ok(false),
        Lazy::Interval(..) => Ok(tlc_size(v, budget)? == 0),
        Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => Ok(xs.is_empty()),
        Lazy::FailedFilter(_, passed, err) => {
            if !passed.is_empty() {
                Ok(false)
            } else {
                Err(err.raise(budget))
            }
        }
        // `Seq(S)` holds `<<>>`, and TLC's Sequences answers by its bound, which `Seq` sets to
        // 2^31 - 1, so never empty
        Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) | Lazy::Subset(_) => Ok(false),
        Lazy::FunSet(d, r) => Ok(!tlc_is_empty(d, budget)? && tlc_is_empty(r, budget)?),
        Lazy::RecSet(fs) => {
            let mut ordered: Vec<&(Atom, Value)> = fs.iter().collect();
            ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
            for (_, s) in ordered {
                if tlc_is_empty(s, budget)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Lazy::Product(ss) => {
            for s in ss {
                if tlc_is_empty(s, budget)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Lazy::Filter(id) => budget.lazy_eval()?.filter_is_empty(*id),
        // TLC's `SetCupValue`, `SetCapValue`, `SetDiffValue`, and `UnionValue` inherit
        // `EnumerableValue.isEmpty()`, which calls `this.elements().nextElement() == null`;
        // `SetCupValue$Enumerator.<init>` checks both operands are enumerable and opens both
        // enumerators before `nextElement()` pulls from the left and short-circuits on a hit
        Lazy::Cup(..) | Lazy::Cap(..) | Lazy::Diff(..) | Lazy::Union(_) => {
            Ok(!has_element_after_init(v, budget)
                .map_err(budget.on_source(Fault::demote_module))?)
        }
    }
}

/// How many members a lazy set has, or None when infinite or too many to count
pub fn lazy_len(l: &LazySet, budget: Budget<'_>) -> R<Option<u64>> {
    lazy_count(l, budget).map(SetCount::exact)
}

/// How many members a lazy set has, distinguishing finite counts above `u64::MAX` from
/// infinite or uncountable sets
pub fn lazy_count(l: &LazySet, budget: Budget<'_>) -> R<SetCount> {
    Ok(match &**l {
        Lazy::Any => SetCount::Unknown,
        Lazy::Perms(base) => (1..=tlc_size(base, budget)?)
            .try_fold(1u64, u64::checked_mul)
            .map_or(SetCount::OverU64, SetCount::Exact),
        Lazy::Interval(a, b) if *a == i64::MIN && *b == i64::MAX => SetCount::OverU64,
        Lazy::Interval(a, b) => SetCount::Exact(interval_len(*a, *b)),
        Lazy::Cup(..) => {
            if is_unlisted(l) {
                SetCount::Unknown
            } else {
                SetCount::Exact(materialize(l, budget)?.members(budget)?.len() as u64)
            }
        }
        Lazy::Unreduced(xs, Walk::Sorted, _) | Lazy::Held(xs, _) => {
            SetCount::Exact(xs.len() as u64)
        }
        Lazy::Unreduced(_, Walk::Elements, _) => SetCount::Exact(
            materialize_inner(l, budget, false)?
                .members_for_enum(budget)?
                .len() as u64,
        ),
        Lazy::Union(_) => {
            if is_unlisted(l) {
                SetCount::Unknown
            } else {
                match materialize_inner(l, budget, false) {
                    Ok(v) => SetCount::Exact(v.members_for_enum(budget)?.len() as u64),
                    Err(Fault::Unsupported(_)) => SetCount::Unknown,
                    Err(f) => return Err(f),
                }
            }
        }
        Lazy::Nat
        | Lazy::Int
        | Lazy::Strings
        | Lazy::Seq(_)
        | Lazy::Cap(..)
        | Lazy::Diff(..)
        | Lazy::Filter(_) => SetCount::Unknown,
        Lazy::FailedFilter(_, _, err) => return Err(err.raise(budget)),
        Lazy::Subset(s) => match set_count(s, budget)? {
            SetCount::Exact(n) if n < 63 => SetCount::Exact(1u64 << n),
            SetCount::Exact(_) | SetCount::OverU64 => SetCount::OverU64,
            SetCount::Unknown => SetCount::Unknown,
        },
        Lazy::FunSet(d, r) => {
            // TLC's SetOfFcnsValue.elements() checks isEmpty() on domain then range before
            // enumerating, so an invalid domain like `[1 -> {0}]` still raises an error
            if is_empty(r) && !tlc_is_empty(d, budget)? && tlc_is_empty(r, budget)? {
                return Ok(SetCount::Exact(0));
            }
            match set_count(d, budget)? {
                // empty domain has one function regardless of range, matching TLC's short-circuit
                SetCount::Exact(0) => SetCount::Exact(1),
                SetCount::Exact(n) => match set_count(r, budget)? {
                    SetCount::Exact(0) => SetCount::Exact(0),
                    SetCount::Exact(1) => SetCount::Exact(1),
                    SetCount::Exact(m) => u32::try_from(n)
                        .ok()
                        .and_then(|n| m.checked_pow(n))
                        .map_or(SetCount::OverU64, SetCount::Exact),
                    SetCount::OverU64 => SetCount::OverU64,
                    SetCount::Unknown => SetCount::Unknown,
                },
                SetCount::OverU64 => match set_count(r, budget)? {
                    SetCount::Exact(0) => SetCount::Exact(0),
                    SetCount::Exact(1) => SetCount::Exact(1),
                    SetCount::Exact(_) | SetCount::OverU64 => SetCount::OverU64,
                    SetCount::Unknown => SetCount::Unknown,
                },
                SetCount::Unknown => {
                    // TLC checks domain finiteness/enumerability first (e.g. `Nat \ Nat` fails)
                    let _ = finite_val(d, budget)?;
                    match set_count(r, budget)? {
                        SetCount::Exact(0) if nonempty(d) => SetCount::Exact(0),
                        SetCount::Exact(1) => SetCount::Exact(1),
                        _ => SetCount::Unknown,
                    }
                }
            }
        }
        Lazy::RecSet(fs) => {
            // TLC's SetOfRcdsValue.elements() checks isEmpty() in field order before enumerating
            if fs.iter().any(|(_, s)| is_empty(s)) {
                let mut ordered: Vec<&(Atom, Value)> = fs.iter().collect();
                ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
                for (_, s) in ordered {
                    if tlc_is_empty(s, budget)? {
                        return Ok(SetCount::Exact(0));
                    }
                }
            }
            let mut n = SetCount::Exact(1);
            for (_, s) in fs {
                match set_count(s, budget)? {
                    SetCount::Exact(0) => return Ok(SetCount::Exact(0)),
                    SetCount::Exact(k) => n = n.checked_mul_exact(k),
                    SetCount::OverU64 => n = n.mul_over(),
                    SetCount::Unknown => n = SetCount::Unknown,
                }
            }
            n
        }
        Lazy::Product(ss) => {
            // TLC's SetOfTuplesValue.elements() checks isEmpty() left-to-right before enumerating
            if ss.iter().any(is_empty) {
                for s in ss {
                    if tlc_is_empty(s, budget)? {
                        return Ok(SetCount::Exact(0));
                    }
                }
            }
            let mut n = SetCount::Exact(1);
            for s in ss {
                match set_count(s, budget)? {
                    SetCount::Exact(0) => return Ok(SetCount::Exact(0)),
                    SetCount::Exact(k) => n = n.checked_mul_exact(k),
                    SetCount::OverU64 => n = n.mul_over(),
                    SetCount::Unknown => n = SetCount::Unknown,
                }
            }
            n
        }
    })
}
