//! What TLC can tell about a set without listing it: its class, finiteness and emptiness

use warpspec_sema::Atom;
use warpspec_value::error::Fault;
use warpspec_value::error::R;

use super::Value;
use super::budget::Budget;
use super::closure::LazyFilterId;
use super::items::Items;
use super::lazy::{Lazy, LazySet, Origin};
use super::member::union_finite;
use super::report::contains_failed_filter;
use super::size::{tlc_is_empty, tlc_size};

/// Whether TLC holds `v` as a `Reducible` set (`SetEnumValue` or `IntervalValue`)
pub fn is_reducible(v: &Value) -> bool {
    is_set_enum(v) || matches!(v, Value::Lazy(l) if matches!(&**l, Lazy::Interval(..)))
}

/// Whether `v` is an empty `Reducible` set (`{}` or `a..b` with `b < a`)
pub fn is_empty_reducible(v: &Value) -> bool {
    match v {
        Value::Set(xs) => xs.is_empty(),
        Value::Lazy(l) => matches!(&**l, Lazy::Interval(a, b) if b < a),
        _ => false,
    }
}

/// Whether TLC holds the set `v` as a `UserValue`: `ANY`, `Nat`, `Int`, `STRING` or `Seq(S)`
pub(super) fn is_user_value(v: &Value) -> bool {
    matches!(
        v,
        Value::Lazy(l) if matches!(
            **l,
            Lazy::Any | Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_)
        )
    )
}

/// Whether TLC's class for `v` implements `Enumerable`: every set except those TLC holds as
/// `UserValue`s
pub fn tlc_enumerable(v: &Value) -> bool {
    v.is_set() && !is_user_value(v)
}

/// Whether TLC holds `v` as a `SetEnumValue` (sorted or unsorted)
pub fn is_set_enum(v: &Value) -> bool {
    if matches!(v, Value::Lazy(l) if matches!(**l, Lazy::Perms(_))) {
        return true;
    }
    set_enum_items(v).is_some()
}

/// Stored elements of a TLC `SetEnumValue`, in sorted or written order
///
/// A symbolic [`Lazy::Perms`] satisfies [`is_set_enum`] before it has stored items.
/// Use [`Value::members`] to list it when this returns `None`
pub fn set_enum_items(v: &Value) -> Option<&Items<Value>> {
    match v {
        Value::Set(xs) => Some(xs),
        Value::Lazy(l) => match &**l {
            Lazy::Unreduced(xs, _, Origin::Enum) => Some(l.sorted_literal().unwrap_or(xs)),
            Lazy::Held(xs, Value::Lazy(base)) if matches!(**base, Lazy::Perms(_)) => Some(xs),
            _ => None,
        },
        _ => None,
    }
}

/// Whether TLC keeps `l` non-enumerable: infinite sets, `Seq(S)` (which TLC never enumerates
/// even when `S` is empty), and set unions, intersections, differences, or `UNION`s built over
/// them or a non-set (following `SetCapValue$Enumerator`, which picks `a` whenever `a` is
/// `Enumerable`)
pub fn is_unlisted(l: &Lazy) -> bool {
    let unlisted = |v: &Value| matches!(v, Value::Lazy(l) if is_unlisted(l));
    match l {
        Lazy::Any => true,
        Lazy::Perms(_) => false,
        Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => true,
        Lazy::Interval(..) => false,
        Lazy::Subset(s) => !s.is_set() || unlisted(s),
        Lazy::FunSet(d, r) => (unlisted(d) && !is_empty(r)) || (unlisted(r) && !is_empty(d)),
        Lazy::RecSet(fs) => {
            fs.iter().any(|(_, s)| unlisted(s)) && !fs.iter().any(|(_, s)| is_empty(s))
        }
        Lazy::Product(ss) => ss.iter().any(unlisted) && !ss.iter().any(is_empty),
        Lazy::Cup(a, b, _) => !a.is_set() || !b.is_set() || unlisted(a) || unlisted(b),
        Lazy::Cap(a, b) => {
            !a.is_set()
                || !b.is_set()
                || if tlc_enumerable(a) {
                    unlisted(a)
                } else if tlc_enumerable(b) {
                    unlisted(b)
                } else {
                    true
                }
        }
        Lazy::Union(s) => union_is_unlisted(s),
        Lazy::Diff(a, _) => !a.is_set() || unlisted(a),
        Lazy::Filter(_) => true,
        Lazy::Unreduced(..) | Lazy::Held(..) | Lazy::FailedFilter(..) => false,
    }
}

/// Whether listing `set` tests members one at a time where a test may raise after the walk
/// gave others: it reaches a filter, or an intersection or difference the evaluator could not
/// list as it built it
pub fn walks_on_demand(set: &Value) -> bool {
    let Value::Lazy(l) = set else { return false };
    match &**l {
        Lazy::Cap(a, b) | Lazy::Diff(a, b)
            if !contains_failed_filter(a) && !contains_failed_filter(b) =>
        {
            true
        }
        Lazy::Cup(_, _, listed) if listed.known() => false,
        Lazy::Cup(a, b, _) => walks_on_demand(a) || walks_on_demand(b),
        _ => any_lazy_filter(set, &mut |_| true),
    }
}

/// Whether `found` holds of a filter the evaluator keeps lazy that enumerating `set` walks, or
/// that its walk asks about members
pub fn any_lazy_filter(set: &Value, found: &mut dyn FnMut(LazyFilterId) -> bool) -> bool {
    let Value::Lazy(l) = set else { return false };
    match &**l {
        Lazy::Filter(id) => found(*id),
        Lazy::Subset(s) => any_lazy_filter(s, found),
        Lazy::Cup(_, _, listed) if listed.known() => false,
        Lazy::FunSet(a, b) | Lazy::Cup(a, b, _) | Lazy::Cap(a, b) | Lazy::Diff(a, b) => {
            any_lazy_filter(a, found) || any_lazy_filter(b, found)
        }
        Lazy::RecSet(fs) => fs.iter().any(|(_, s)| any_lazy_filter(s, found)),
        Lazy::Product(ss) => ss.iter().any(|s| any_lazy_filter(s, found)),
        Lazy::Union(sets) => {
            let written = match sets {
                Value::Set(xs) => Some(xs),
                Value::Lazy(l) => match &**l {
                    Lazy::Unreduced(xs, ..) => Some(xs),
                    _ => None,
                },
                _ => None,
            };
            any_lazy_filter(sets, found)
                || written.is_some_and(|xs| xs.iter().any(|s| any_lazy_filter(s, found)))
        }
        Lazy::Any
        | Lazy::Perms(_)
        | Lazy::Nat
        | Lazy::Int
        | Lazy::Strings
        | Lazy::Seq(_)
        | Lazy::Interval(..)
        | Lazy::Unreduced(..)
        | Lazy::Held(..)
        | Lazy::FailedFilter(..) => false,
    }
}

/// `error`, which TLC raises listing the unlisted `set`, or a refusal where TLC may list it: a
/// set over a filter the evaluator keeps lazy is listed only by the evaluator
pub(super) fn unlisted_error(set: &Value, error: Fault, budget: Budget<'_>) -> Fault {
    if !any_lazy_filter(set, &mut |_| true) {
        return error;
    }
    match definitely_non_enumerable(set, budget) {
        Ok(true) => error,
        Ok(false) => Fault::unsupported(format!("listing {set}, which holds a lazy filter")),
        Err(f) => f,
    }
}

/// Whether `UNION s` is non-enumerable (either `s` is not enumerable, or `s` holds a non-set
/// or non-enumerable set)
fn union_is_unlisted(s: &Value) -> bool {
    let unlisted = |v: &Value| matches!(v, Value::Lazy(l) if is_unlisted(l));
    match s {
        Value::Set(xs) => xs.iter().any(|m| !m.is_set() || unlisted(m)),
        Value::Lazy(l) => {
            if is_unlisted(l) {
                return true;
            }
            match &**l {
                Lazy::Interval(a, b) => a <= b,
                Lazy::Subset(_) => false,
                Lazy::FunSet(..) | Lazy::RecSet(..) | Lazy::Product(..) => nonempty(s),
                Lazy::Cup(a, b, _) => union_is_unlisted(a) || union_is_unlisted(b),
                Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => {
                    xs.iter().any(|m| !m.is_set() || unlisted(m))
                }
                Lazy::Cap(..) | Lazy::Union(_) | Lazy::FailedFilter(..) => false,
                _ => true,
            }
        }
        _ => true,
    }
}

/// Whether `v` is a finite set, raising TLC's evaluation error if `v` is not a set
pub fn finite_val(v: &Value, budget: Budget<'_>) -> R<bool> {
    match v {
        Value::Set(_) => Ok(true),
        Value::Lazy(l) => finite(l, budget),
        Value::LazyFun(_) => Err(Fault::eval(format!(
            "Attempted to check if the function:\n{}\nis a finite set.",
            crate::formats::ppr(&v.argument_text(budget)?)
        ))),
        _ => Err(Fault::eval(format!(
            "Attempted to check if {} {v} is a finite set",
            v.describe()
        ))),
    }
}

/// Whether a lazy set is finite, as TLC's `IsFiniteSet` tells it: `S \ T` is finite when
/// S is, infinite when only T is, and TLC fails when neither is; `S \cup T` asks S first
/// and answers infinite without asking T; `[S -> T]` checks S first and is finite when S
/// is empty or T has at most one element
pub fn finite(l: &Lazy, budget: Budget<'_>) -> R<bool> {
    Ok(match l {
        Lazy::Any => false,
        Lazy::Perms(base) => finite_val(base, budget)?,
        Lazy::Nat | Lazy::Int | Lazy::Strings => false,
        Lazy::Interval(..) => true,
        Lazy::Seq(s) => finite_val(s, budget)? && tlc_is_empty(s, budget)?,
        Lazy::Subset(s) => finite_val(s, budget)?,
        Lazy::FunSet(d, r) => {
            let fd = finite_val(d, budget)?;
            if fd && tlc_is_empty(d, budget)? {
                return Ok(true);
            }
            let fr = finite_val(r, budget)?;
            if fr && tlc_is_empty(r, budget)? {
                return Ok(true);
            }
            if fd && fr {
                return Ok(true);
            }
            fr && tlc_size(r, budget)? == 1
        }
        Lazy::RecSet(fs) => {
            // TLC normalizes SetOfRcdsValue by UniqueString token rank before checking each
            // field's finiteness and emptiness
            let mut ordered: Vec<&(Atom, Value)> = fs.iter().collect();
            ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
            let mut every = true;
            for (_, s) in ordered {
                if finite_val(s, budget)? {
                    if tlc_is_empty(s, budget)? {
                        return Ok(true);
                    }
                } else {
                    every = false;
                }
            }
            every
        }
        Lazy::Product(ss) => {
            let mut every = true;
            for s in ss {
                if finite_val(s, budget)? {
                    if tlc_is_empty(s, budget)? {
                        return Ok(true);
                    }
                } else {
                    every = false;
                }
            }
            every
        }
        Lazy::Cup(a, b, _) => finite_val(a, budget)? && finite_val(b, budget)?,
        Lazy::Cap(a, b) => {
            if !finite_val(a, budget)? && !finite_val(b, budget)? {
                return Err(Fault::eval(format!(
                    "Attempted to check if the set {} is finite.",
                    Value::Lazy(LazySet::new(l.clone()))
                )));
            }
            true
        }
        Lazy::Filter(id) => {
            let base = budget.lazy_eval()?.filter_base(*id)?;
            if !finite_val(&base, budget)? {
                return Err(Fault::eval(format!(
                    "Attempted to check if expression of form {{x \\in S : p(x)}} is a finite set, but cannot check if S:\n{base}\nis finite."
                )));
            }
            true
        }
        Lazy::Unreduced(..) | Lazy::Held(..) => true,
        Lazy::Union(sets) => union_finite(sets, budget)?,
        Lazy::FailedFilter(base, _, _) => {
            if !finite_val(base, budget)? {
                return Err(Fault::eval(format!(
                    "Attempted to check if expression of form {{x \\in S : p(x)}} is a finite set, but cannot check if S:\n{base}\nis finite."
                )));
            }
            true
        }
        Lazy::Diff(a, b) => {
            if finite_val(a, budget)? {
                true
            } else if finite_val(b, budget)? {
                false
            } else {
                return Err(Fault::eval(format!(
                    "Attempted to check if the set {} is finite.",
                    Value::Lazy(LazySet::new(l.clone()))
                )));
            }
        }
    })
}

/// Whether a set value has no members, told without listing a lazy one; a difference with
/// an infinite side counts as holding some
pub(super) fn is_empty(v: &Value) -> bool {
    match v {
        Value::Set(xs) => xs.is_empty(),
        Value::Lazy(l) => match &**l {
            Lazy::Any | Lazy::Perms(_) => false,
            Lazy::Interval(a, b) => b < a,
            Lazy::Product(ss) => ss.iter().any(is_empty),
            Lazy::RecSet(fs) => fs.iter().any(|(_, s)| is_empty(s)),
            Lazy::FunSet(d, r) => nonempty(d) && is_empty(r),
            Lazy::Cup(a, b, _) => is_empty(a) && is_empty(b),
            Lazy::Union(s) => match s {
                s if let Some(xs) = set_enum_items(s) => xs.iter().all(is_empty),
                Value::Lazy(sl) => match &**sl {
                    Lazy::Interval(a, b) => b < a,
                    _ => is_empty(s),
                },
                _ => false,
            },
            Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => xs.is_empty(),
            Lazy::Nat
            | Lazy::Int
            | Lazy::Strings
            | Lazy::Subset(_)
            | Lazy::Seq(_)
            | Lazy::Cap(..)
            | Lazy::Diff(..)
            | Lazy::Filter(_)
            | Lazy::FailedFilter(..) => false,
        },
        _ => false,
    }
}

/// Whether the set `v` is known to have a member, without listing it; `[{} -> R]` holds the
/// empty function even when R is empty
pub(super) fn nonempty(v: &Value) -> bool {
    match v {
        Value::Set(xs) => !xs.is_empty(),
        Value::Lazy(l) => match &**l {
            Lazy::Any | Lazy::Perms(_) => true,
            Lazy::Interval(a, b) => a <= b,
            Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Subset(_) | Lazy::Seq(_) => true,
            Lazy::Product(ss) => ss.iter().all(nonempty),
            Lazy::RecSet(fs) => fs.iter().all(|(_, s)| nonempty(s)),
            Lazy::FunSet(d, r) => is_empty(d) || nonempty(r),
            Lazy::Cup(a, b, _) => nonempty(a) || nonempty(b),
            Lazy::Cap(..) | Lazy::Diff(..) | Lazy::Union(_) | Lazy::Filter(_) => false,
            Lazy::FailedFilter(_, passed, _) => !passed.is_empty(),
            Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => !xs.is_empty(),
        },
        _ => false,
    }
}

/// Whether TLC's `elements()` / `toSetEnum()` definitely fails with a runtime error on `v`
/// (as opposed to being a huge finite set that exceeds `LIST_LIMIT`)
pub fn definitely_non_enumerable(v: &Value, budget: Budget<'_>) -> R<bool> {
    match v {
        Value::Set(_) => Ok(false),
        Value::Lazy(l) => match &**l {
            Lazy::Any => Ok(true),
            Lazy::Perms(_) => Ok(false),
            Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => Ok(true),
            Lazy::Interval(..) | Lazy::Unreduced(..) | Lazy::Held(..) => Ok(false),
            Lazy::Filter(id) => {
                let base = budget.lazy_eval()?.filter_base(*id)?;
                definitely_non_enumerable(&base, budget)
            }
            Lazy::Subset(s) => definitely_non_enumerable(s, budget),
            Lazy::FunSet(d, r) => {
                if is_empty(d) {
                    return Ok(false);
                }
                if is_empty(r) && nonempty(d) {
                    return Ok(false);
                }
                Ok(definitely_non_enumerable(d, budget)? || definitely_non_enumerable(r, budget)?)
            }
            Lazy::RecSet(fs) => {
                if fs.iter().any(|(_, s)| is_empty(s)) {
                    return Ok(false);
                }
                for (_, s) in fs {
                    if definitely_non_enumerable(s, budget)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Lazy::Product(ss) => {
                if ss.iter().any(is_empty) {
                    return Ok(false);
                }
                for s in ss {
                    if definitely_non_enumerable(s, budget)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Lazy::Cup(a, b, _) => {
                Ok(definitely_non_enumerable(a, budget)? || definitely_non_enumerable(b, budget)?)
            }
            Lazy::Cap(a, b) => {
                if tlc_enumerable(a) {
                    definitely_non_enumerable(a, budget)
                } else if tlc_enumerable(b) {
                    definitely_non_enumerable(b, budget)
                } else {
                    Ok(true)
                }
            }
            Lazy::Diff(a, _) => definitely_non_enumerable(a, budget),
            Lazy::Union(s) => definitely_non_enumerable_union(s, budget),
            Lazy::FailedFilter(base, _, _) => definitely_non_enumerable(base, budget),
        },
        _ => Ok(true),
    }
}

fn definitely_non_enumerable_union(s: &Value, budget: Budget<'_>) -> R<bool> {
    if !s.is_set() || definitely_non_enumerable(s, budget)? {
        return Ok(true);
    }
    match s {
        Value::Set(xs) => {
            for m in xs.iter() {
                if definitely_non_enumerable(m, budget)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Value::Lazy(l) => match &**l {
            Lazy::Interval(a, b) => Ok(a <= b),
            Lazy::FunSet(..) | Lazy::RecSet(..) | Lazy::Product(..) => Ok(nonempty(s)),
            Lazy::Cup(a, b, _) => Ok(definitely_non_enumerable_union(a, budget)?
                || definitely_non_enumerable_union(b, budget)?),
            Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => {
                for m in xs.iter() {
                    if definitely_non_enumerable(m, budget)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Lazy::Subset(_) => Ok(false),
            _ => Ok(false),
        },
        _ => Ok(true),
    }
}

/// The refusal of walking or keeping `v`, a lazy `UNION` whose walk has repeats or is out of
/// order: TLC walks a `UnionValue` member by member until it converts it in place to its
/// sorted listing, after which a walk follows the listing, and the interpreter does not
/// track when TLC converts it
pub fn union_walk_refused(v: &Value) -> Fault {
    Fault::unsupported(format!(
        "walking {v}, which TLC walks with repeats or out of order until it converts it in place to its sorted listing"
    ))
}

/// The members of `v` in the order written for an unnormalized enumeration
/// ([`Origin::Enum`]), a `SetEnumValue` TLC holds unsorted and walks in that order
/// as a `Reducible` operand of `\cap` or `\`
pub fn unsorted_enum(v: &Value) -> Option<&Items<Value>> {
    match v {
        Value::Lazy(l) => match &**l {
            Lazy::Unreduced(xs, _, Origin::Enum) if l.sorted_literal().is_none() => Some(xs),
            _ => None,
        },
        _ => None,
    }
}
