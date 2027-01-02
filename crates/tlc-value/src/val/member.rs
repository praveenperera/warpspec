//! Membership and subset tests

use std::cmp::Ordering;
use warpspec_sema::Atom;
use warpspec_value::error::Fault;
use warpspec_value::error::R;

use super::budget::Budget;
use super::classify::{finite_val, tlc_enumerable};
use super::compare::{cmp, eq, same};
use super::items::Items;
use super::iterate::union_walk;
use super::lazy::{Lazy, Listed, Origin, Walk};
use super::receiver::{Raised, raise};
use super::sort::untyped_model;
use super::{Dom, Value};

/// Looks up a value in an already normalized TLC set enumeration, comparing
/// the incoming value against the midpoint as ValueVec.search does.
pub fn search_set(x: &Value, xs: &[Value], budget: Budget<'_>) -> R<Result<usize, usize>> {
    let mut lo = 0;
    let mut hi = xs.len();
    while lo < hi {
        let mid = (lo + hi) / 2;
        match cmp(x, &xs[mid], budget).map_err(budget.on_source(Fault::wrapped))? {
            Ordering::Less => hi = mid,
            Ordering::Greater => lo = mid + 1,
            Ordering::Equal => return Ok(Ok(mid)),
        }
    }
    Ok(Err(lo))
}

/// `x \in s`, as TLC decides it
pub fn member(x: &Value, s: &Value, budget: Budget<'_>) -> R<bool> {
    match s {
        Value::Set(xs) => Ok(search_set(x, xs, budget)?.is_ok()),
        Value::LazyFun(_) => Err(Fault::eval(format!(
            "Attempted to check if the value:\n{}\nis an element of the function {}",
            crate::formats::ppr(&x.argument_text(budget)?),
            crate::formats::ppr(&s.argument_text(budget)?),
        ))),
        Value::Lazy(l)
            if let Lazy::Perms(base) = &**l
                && l.permutation_listing().is_some_and(Listed::known) =>
        {
            crate::stdlib::search_permutations(x, base, budget)
                .map_err(budget.on_source(Fault::wrapped))
        }
        Value::Lazy(l) => l.receive(budget, || match l.sorted_literal() {
            Some(xs) => Ok(member(x, &Value::Set(xs.clone()), budget)?),
            None => lazy_member(x, l, s, budget),
        }),
        v => Err(Fault::eval(format!(
            "Attempted to check if {} {x} is in {} {v}, which is not a set",
            x.describe(),
            v.describe()
        ))),
    }
}

fn lazy_member(x: &Value, l: &Lazy, s: &Value, budget: Budget<'_>) -> Raised<bool> {
    let wrong = || -> Raised<bool> {
        if untyped_model(x) {
            Ok(false)
        } else {
            raise(Fault::eval(format!(
                "Attempted to check if the value {x} is in {s}, which TLC cannot decide"
            )))
        }
    };
    // Nat, Int, STRING and Seq(S) are UserObj module sets whose member() throws EvalException
    // directly (exit 255 in Next), whereas composite set values wrap inner exceptions in
    // FingerprintException (exit 75 in Next)
    let wrong_module = || -> Raised<bool> {
        if untyped_model(x) {
            Ok(false)
        } else {
            let value = crate::formats::ppr(&x.to_tla_string(budget)?);
            let set = s.to_tla_string(budget)?;
            raise(Fault::module(format!(
                "Attempted to check if the value:\n{value}\nis an element of {set}."
            )))
        }
    };
    match l {
        Lazy::Any => Ok(true),
        Lazy::Perms(base) => {
            if let Value::LazyFun(id) = x {
                return lazy_member(&budget.lazy_eval()?.fun_materialize(*id)?, l, s, budget);
            }
            budget.compare_function(x)?;
            match x.graph(budget)? {
                Some(kv) => Ok(crate::stdlib::is_permutation(x, kv, base, budget)?),
                None => wrong(),
            }
        }
        Lazy::Interval(a, b) => match x {
            Value::Int(i) => Ok(a <= i && i <= b),
            // IntervalValue.member answers FALSE for an empty interval before it asks what
            // the value is
            _ if b < a => Ok(false),
            _ => wrong(),
        },
        Lazy::Nat => match x {
            Value::Int(i) => Ok(*i >= 0),
            _ => wrong_module(),
        },
        Lazy::Int => match x {
            Value::Int(_) => Ok(true),
            _ => wrong_module(),
        },
        Lazy::Strings => match x {
            Value::Str(_) => Ok(true),
            _ => wrong_module(),
        },
        Lazy::Subset(base) => {
            // TLC's SubsetValue fails any value that is no set, an untyped model value too
            if !x.is_set() {
                return raise(Fault::eval(format!(
                    "Attempted to check if the non-enumerable value {x} is element of {s}"
                )));
            }
            // SubsetValue.member walks the candidate's `elements()`, a lazy union left then
            // right, until the first member outside the base
            let outside = union_walk(x, "x \\in SUBSET S", budget, &|m| {
                Ok(!member(m, base, budget)?)
            })?;
            Ok(!outside)
        }
        Lazy::FunSet(d, r) => {
            if let Value::LazyFun(id) = x {
                let mat = budget.lazy_eval()?.fun_materialize(*id)?;
                return lazy_member(&mat, l, s, budget);
            }
            if !x.is_fcn() {
                return wrong();
            }
            // toFcnRcd normalizes even a record whose domain will fail the comparison
            budget.compare_function(x)?;
            let dom = x.domain(budget)?;
            // SetOfFcnsValue.member asks the function's interval whether it equals the
            // required domain, but asks the required domain whether it equals a listed one, so
            // `(F :> 1) \in [{R} -> {1}]` makes the record the receiver and fails where
            // `(R :> 1) \in [{F} -> {1}]` is FALSE
            let same = match x.domain_form() {
                Some(Dom::Tuple | Dom::Interval) => eq(&dom, d, budget)?,
                Some(Dom::Listed | Dom::Unbuilt) | None => eq(d, &dom, budget)?,
            };
            if !same {
                return Ok(false);
            }
            for (_, v) in x.graph(budget)?.unwrap_or_default() {
                if !member(&v, r, budget)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Lazy::RecSet(fs) => match x {
            Value::LazyFun(id) => {
                let mat = budget.lazy_eval()?.fun_materialize(*id)?;
                lazy_member(&mat, l, s, budget)
            }
            Value::Rec(xs, _) => {
                budget.compare_function(x)?;
                if xs.len() != fs.len() {
                    return Ok(false);
                }
                // TLC normalizes both the record and the record set by UniqueString token
                // rank, then walks them together stopping at the first differing field name
                // or value outside its set
                let mut want: Vec<&(Atom, Value)> = fs.iter().collect();
                want.sort_by(|(a, _), (b, _)| a.cmp(b));
                for ((a, v), (n, s)) in xs.iter().zip(want) {
                    if a != n || !member(v, s, budget)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            // TLC asks a function or tuple for its record form, which it has only on strings:
            // the empty tuple and an empty function on a listed set are the empty record, and
            // an interval function has no record form even when empty (FcnRcdValue.toRcd)
            Value::Seq(xs, Dom::Tuple | Dom::Listed | Dom::Unbuilt) if xs.is_empty() => Ok(false),
            _ if x.is_fcn() => raise(Fault::eval(format!(
                "Attempted to check if non-record\n{x}\nis in the set of records:\n{s}"
            ))),
            _ => wrong(),
        },
        Lazy::Cup(a, b, _) => Ok(member(x, a, budget)? || member(x, b, budget)?),
        Lazy::Cap(a, b) => Ok(member(x, a, budget)? && member(x, b, budget)?),
        Lazy::Diff(a, b) => Ok(member(x, a, budget)? && !member(x, b, budget)?),
        Lazy::Filter(id) => Ok(budget.lazy_eval()?.filter_member(*id, x)?),
        Lazy::Unreduced(xs, walk, origin) => Ok(unreduced_member(x, xs, *walk, origin, s, budget)?),
        Lazy::Union(sets) => Ok(union_member(x, sets, budget)?),
        // TLC tests a member against the set it holds, never against the listing
        Lazy::Held(_, held) => Ok(member(x, held, budget)?),
        Lazy::FailedFilter(base, _, failure) => {
            if let Some(filter) = failure.filter() {
                return Ok(budget.lazy_eval()?.filter_member(filter, x)?);
            }
            // SetPredValue catches EvalException even when FastTool gives it no source
            if !member(x, base, budget).map_err(Fault::demote_eval)? {
                return Ok(false);
            }
            raise(Fault::unsupported(format!(
                "testing membership in {{x \\in {base} : P}}, whose predicate fails on a member"
            )))
        }
        Lazy::Product(ss) => {
            let Some(xs) = x.tuple_items(budget)? else {
                // SetOfTuplesValue, unlike Seq, tries toFcnRcd after toTuple fails.
                // An integer-only graph is a miss, not a second attempt at a tuple.
                return match x.to_fcn_rcd(budget)? {
                    None => wrong(),
                    Some(Value::Seq(..)) => Ok(false),
                    Some(Value::Fun(kv, _))
                        if kv.iter().all(|(k, _)| matches!(k, Value::Int(_))) =>
                    {
                        Ok(false)
                    }
                    Some(_) => raise(Fault::eval(format!(
                        "Attempted to check if non-tuple\n{x}\nis in the set of tuples:\n{s}"
                    ))),
                };
            };
            if xs.len() != ss.len() {
                return Ok(false);
            }
            for (v, s) in xs.iter().zip(ss) {
                if !member(v, s, budget)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        Lazy::Seq(base) => {
            if let Some(xs) = x.tuple_items(budget)? {
                for v in xs.iter() {
                    if !member(v, base, budget)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            } else {
                wrong_module()
            }
        }
    }
}

/// `x \in UNION sets` as TLC's `UnionValue.member` decides it, without listing the union:
/// it fails on a `sets` it cannot walk (no set, or `Nat`, `Int`, `STRING` or `Seq(S)`), and
/// asks each member of `sets` in turn whether it holds `x`, stopping at the first that does.
/// A member that is no set, or one whose test fails, raises its error only where the walk
/// reaches it
fn union_member(x: &Value, sets: &Value, budget: Budget<'_>) -> R<bool> {
    if !walkable(sets) {
        return Err(Fault::eval(format!(
            "Attempted to check if {x} is an element of the non-enumerable set UNION {sets}"
        )));
    }
    union_walk(sets, "x \\in UNION S", budget, &|m| member(x, m, budget))
}

/// Whether `UNION sets` is finite, as TLC's `UnionValue.isFinite` tells it: it fails on a
/// `sets` it cannot walk, and asks each member of `sets` in turn whether it is finite,
/// answering infinite at the first that is not; a member that is no set raises TLC's error
/// where the walk reaches it
pub fn union_finite(sets: &Value, budget: Budget<'_>) -> R<bool> {
    if !walkable(sets) {
        return Err(Fault::eval(format!(
            "Attempted to check if the nonenumerable set UNION {sets} is a finite set"
        )));
    }
    let infinite = union_walk(sets, "IsFiniteSet(UNION S)", budget, &|m| {
        Ok(!finite_val(m, budget).map_err(budget.on_source(Fault::demote_module))?)
    })
    .map_err(budget.on_source(Fault::demote_module))?;
    Ok(!infinite)
}

/// `x \in s`, a set TLC keeps lazy, built from `origin`, whose members the interpreter met
/// as `xs` in the order `walk` says, tested as TLC tests it: against the sets it was built
/// from, which may raise an error where the listing holds no member like `x`
fn unreduced_member(
    x: &Value,
    xs: &Items<Value>,
    walk: Walk,
    origin: &Origin,
    s: &Value,
    budget: Budget<'_>,
) -> R<bool> {
    let inside = |set: &Value| member(x, set, budget);
    match origin {
        // SetEnumValue.member searches an unsorted set in turn, asking each member
        Origin::Enum => {
            for m in xs.iter() {
                budget.tick()?;
                if eq(m, x, budget)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Origin::Cap(a, b) => Ok(inside(a)? && inside(b)?),
        Origin::Diff(a, b) => Ok(inside(a)? && !inside(b)?),
        Origin::Filter(base, listed) => {
            let listing = || -> R<bool> {
                match walk {
                    Walk::Sorted => member(x, &Value::Set(xs.clone()), budget),
                    Walk::Elements => {
                        let listed = Value::set_unsized(budget.vec_of(xs)?, budget, false)?;
                        member(x, &listed, budget)
                    }
                }
            };
            if listed.known() {
                return listing();
            }
            // TLC tests `x \in S` and then `P(x)` until it lists the filter, and the listing
            // after; the interpreter met `P` on each member of `S` building it, so where `x`
            // is in `S`, `P(x)` holds when `x` is among the members met. It answers where both
            // tests agree, as TLC may have listed this filter in ways the interpreter does not
            // follow
            let tested = match inside(base) {
                Ok(true) => {
                    let mut met = false;
                    for m in xs.iter() {
                        budget.tick()?;
                        if same(m, x, budget) {
                            met = true;
                            break;
                        }
                    }
                    Ok(met)
                }
                Ok(false) => Ok(false),
                Err(f) => Err(f),
            };
            match (tested, listing()) {
                (Ok(a), Ok(b)) if a == b => Ok(a),
                // TLC raises an evaluation error either way, the test's until it lists the
                // filter
                (Err(f @ Fault::Eval(_)), Err(Fault::Eval(_))) => Err(f),
                (Err(f), _) if f.is_refusal() => Err(f),
                _ => Err(Fault::unsupported(format!(
                    "testing {x} for membership in the filter {s}, which TLC answers by \
                     whether it has listed the filter"
                ))),
            }
        }
    }
}

/// `a \subseteq b`, enumerating `a` first so an empty `a` accepts any `b` as TLC's
/// `EnumerableValue.isSubsetEq` does
pub fn subseteq(a: &Value, b: &Value, budget: Budget<'_>) -> R<bool> {
    // EnumerableValue.isSubsetEq catches failures both opening and walking the enumeration
    subseteq_inner(a, b, budget).map_err(|f| match a {
        Value::Lazy(l) => l.caught(f, budget),
        _ => budget.on_source(Fault::wrapped)(f),
    })
}

fn subseteq_inner(a: &Value, b: &Value, budget: Budget<'_>) -> R<bool> {
    // TLC's SubsetValue.isSubsetEq tests `SUBSET S \subseteq SUBSET T` as `S \subseteq T`
    // without listing either powerset, where S is a set TLC can walk (any but `Nat`, `Int`,
    // `STRING` and `Seq(S)`); a set held inside a value is the SubsetValue TLC built
    let built_subset = |v: &Value| -> Option<Value> {
        let Value::Lazy(l) = v else { return None };
        match &**l {
            Lazy::Subset(s) => Some(s.clone()),
            Lazy::Held(_, Value::Lazy(h)) => match &**h {
                Lazy::Subset(s) => Some(s.clone()),
                _ => None,
            },
            _ => None,
        }
    };
    if let (Some(s), Some(t)) = (built_subset(a), built_subset(b))
        && walkable(&s)
    {
        return subseteq(&s, &t, budget);
    }
    if let Value::Lazy(l) = a
        && let Lazy::Interval(p, q) = **l
    {
        if q < p {
            return Ok(true);
        }
        if let Some(within) = interval_within(p, q, b) {
            return Ok(within);
        }
        for i in p..=q {
            budget.tick()?;
            if !member(&Value::Int(i), b, budget)? {
                return Ok(false);
            }
        }
        return Ok(true);
    }
    // EnumerableValue.isSubsetEq walks `a`'s `elements()`, a lazy union left then right,
    // until the first member outside `b`
    let outside = union_walk(a, "S \\subseteq T", budget, &|x| Ok(!member(x, b, budget)?))?;
    Ok(!outside)
}

/// Whether TLC holds `v` as an `Enumerable` set, one it can walk: any set but the
/// `UserValue`s `Nat`, `Int`, `STRING` and `Seq(S)`
pub fn walkable(v: &Value) -> bool {
    tlc_enumerable(v)
}

/// Whether each member of the nonempty interval `p..q` is in `s`, told from `s`'s
/// description where TLC's test of each member answers with no error: `None` where the
/// members must be tested one by one. A union tests its first operand first, so it is told
/// only from that operand, and only where that operand holds every member
fn interval_within(p: i64, q: i64, s: &Value) -> Option<bool> {
    let Value::Lazy(l) = s else {
        return None;
    };
    match &**l {
        Lazy::Interval(r, t) => Some(*r <= p && q <= *t),
        Lazy::Nat => Some(p >= 0),
        Lazy::Any | Lazy::Int => Some(true),
        Lazy::Cup(first, _, _) => interval_within(p, q, first).filter(|within| *within),
        _ => None,
    }
}
