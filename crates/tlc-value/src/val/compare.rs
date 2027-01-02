//! TLC's `equals` and `compareTo`, which can fail and can sort or list their operands

use std::cmp::Ordering;
use warpspec_sema::Atom;
use warpspec_value::error::Fault;
use warpspec_value::error::R;
use warpspec_value::kind::LIST_LIMIT;

use super::budget::Budget;
use super::classify::{
    definitely_non_enumerable, is_empty, is_set_enum, is_user_value, tlc_enumerable,
};
use super::closure::LazyFunId;
use super::convert::materialize;
use super::graph::IntervalCheck;
use super::identity::interval_len;
use super::items::Items;
use super::lazy::{Lazy, LazySet, Origin};
use super::receiver::{Raised, raise, unrecorded};
use super::size::{tlc_is_empty, tlc_size};
use super::{Dom, RecordForm, Value};

/// Whether `a` and `b` are equal as TLC's `equals` finds them, the same where TLC cannot
/// compare them being unequal
pub fn same(a: &Value, b: &Value, budget: Budget<'_>) -> bool {
    if matches!(a, Value::Lazy(l) if matches!(**l, Lazy::Any)) {
        return false;
    }
    let shared = match (a, b) {
        (Value::Set(x), Value::Set(y)) | (Value::Seq(x, _), Value::Seq(y, _)) => {
            Items::ptr_eq(x, y)
        }
        (Value::Rec(x, _), Value::Rec(y, _)) => Items::ptr_eq(x, y),
        (Value::Fun(x, _), Value::Fun(y, _)) => Items::ptr_eq(x, y),
        (Value::Lazy(x), Value::Lazy(y)) => LazySet::ptr_eq(x, y),
        _ => false,
    };
    shared || eq(a, b, budget).unwrap_or(false)
}

/// The type TLC gives a model value named like `a_1`: its first letter
#[inline]
pub fn model_type(m: &Atom) -> Option<char> {
    m.model_type()
}

fn clash(op: &str, a: &Value, b: &Value) -> Fault {
    Fault::eval(format!(
        "Attempted to {op} {} {a} with {} {b}",
        a.describe(),
        b.describe()
    ))
}

/// The error `UserValue.compareTo` raises for `b`, no `UserValue` like `a` and no model value
fn non_overridden(a: &Value, b: &Value, budget: Budget<'_>) -> R<Fault> {
    Ok(Fault::eval(format!(
        "Attempted to compare overridden value {} with non-overridden value:\n{}",
        crate::formats::ppr(&a.argument_text(budget)?),
        crate::formats::ppr(&b.argument_text(budget)?)
    )))
}

/// Both equals and compareTo convert the receiver before inspecting a model value.
/// In the reverse direction an untyped model value can skip conversion entirely.
fn comparison_receiver(a: &Value, b: &Value, budget: Budget<'_>) -> R<Option<Value>> {
    let l = match a {
        Value::LazyFun(id) => return budget.lazy_eval()?.fun_materialize(*id).map(Some),
        Value::Lazy(l) if !b.is_set() => &**l,
        _ => return Ok(None),
    };
    match l {
        Lazy::Filter(id) => budget.lazy_eval()?.filter_materialize(*id).map(Some),
        _ if !matches!(b, Value::Model(_)) => Ok(None),
        Lazy::Any | Lazy::Perms(_) => Ok(None),
        Lazy::Interval(..) => {
            // TLC's `IntervalValue.toSetEnum` sizes the interval first, failing past 2^31 - 1
            let _ = tlc_size(a, budget)?;
            Ok(None)
        }
        Lazy::FailedFilter(_, _, err) => Err(err.raise(budget)),
        Lazy::Subset(_) => {
            let _ = tlc_size(a, budget)?;
            materialize(l, budget).map(Some)
        }
        Lazy::Cap(..)
        | Lazy::Cup(..)
        | Lazy::Diff(..)
        | Lazy::Union(_)
        | Lazy::FunSet(..)
        | Lazy::RecSet(_)
        | Lazy::Product(_) => {
            if definitely_non_enumerable(a, budget)? {
                return Err(Fault::eval(format!(
                    "Attempted to enumerate {a}, which is not enumerable"
                )));
            }
            let out = materialize(l, budget)?;
            budget.convert(a);
            Ok(Some(out))
        }
        Lazy::Nat
        | Lazy::Int
        | Lazy::Strings
        | Lazy::Seq(_)
        | Lazy::Unreduced(..)
        | Lazy::Held(..) => Ok(None),
    }
}

// only TupleValue tries toTuple first. A FcnRcdValue on 1..n also uses Seq storage
// but its comparison requires the other function's graph
fn comparison_operand(receiver: &Value, id: LazyFunId, b: Budget<'_>) -> R<Value> {
    let eval = b.lazy_eval()?;
    if matches!(receiver, Value::Seq(_, Dom::Tuple))
        && let Some(items) = eval.fun_tuple(id, b)?
    {
        return Ok(Value::tuple(items));
    }
    eval.fun_materialize(id)
}

/// TLC's `compareTo`: the order it sorts sets in, an error where it cannot compare
pub fn cmp(a: &Value, b: &Value, budget: Budget<'_>) -> R<Ordering> {
    if a.is_fcn() && b.is_fcn() {
        budget.compare_function(a)?;
        budget.compare_function(b)?
    }
    cmp_prepared(a, b, budget)
}

// concrete sorts have already checked every domain. Keep the common paths
// small so comparisons can skip repeated normalization checks
#[inline]
pub(super) fn cmp_prepared(a: &Value, b: &Value, budget: Budget<'_>) -> R<Ordering> {
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => Ok(x.cmp(y)),
        (Value::Int(x), Value::Int(y)) => Ok(x.cmp(y)),
        (Value::Str(x), Value::Str(y)) => Ok(x.cmp(y)),
        (Value::Seq(x, _), Value::Seq(y, _)) => cmp_list(x, y, budget),
        (Value::Rec(x, _), Value::Rec(y, _)) => {
            match x.len().cmp(&y.len()) {
                Ordering::Equal => {}
                o => return Ok(o),
            }
            for ((p, _), (q, _)) in x.iter().zip(y.iter()) {
                match p.cmp(q) {
                    Ordering::Equal => {}
                    o => return Ok(o),
                }
            }
            for ((_, p), (_, q)) in x.iter().zip(y.iter()) {
                match cmp(p, q, budget)? {
                    Ordering::Equal => {}
                    o => return Ok(o),
                }
            }
            Ok(Ordering::Equal)
        }
        _ => cmp_other(a, b, budget),
    }
}

fn cmp_other(a: &Value, b: &Value, budget: Budget<'_>) -> R<Ordering> {
    a.receive(budget, unrecorded, || received_cmp(a, b, budget))
}

/// `a.compareTo(b)` inside `a`
fn received_cmp(a: &Value, b: &Value, budget: Budget<'_>) -> Raised<Ordering> {
    match (a, b) {
        (Value::Model(x), Value::Model(y)) => {
            if x == y {
                return Ok(Ordering::Equal);
            }
            match (model_type(x), model_type(y)) {
                (Some(s), Some(t)) if s != t => raise(clash("compare", a, b)),
                _ => Ok(x.cmp(y)),
            }
        }
        (Value::Lazy(l), Value::Model(_)) if matches!(**l, Lazy::Any) => Ok(Ordering::Greater),
        (Value::LazyFun(_) | Value::Lazy(_), _)
            if let Some(mat) = comparison_receiver(a, b, budget)? =>
        {
            Ok(cmp(&mat, b, budget)?)
        }
        (Value::Model(m), _) if model_type(m).is_none() => Ok(Ordering::Less),
        (_, Value::Model(m)) if model_type(m).is_none() => Ok(Ordering::Greater),
        // TLC's `SetEnumValue.compareTo` sorts both sets before sizing them
        (Value::Set(x), Value::Set(y)) => Ok(cmp_list(x, y, budget)?),
        // TLC's IntervalValue.compareTo sizes both intervals, which stops it past 2^31 - 1
        // members, then orders them by size and then by their lower bounds, empty ones equal
        (Value::Lazy(x), Value::Lazy(y))
            if let (Lazy::Interval(lo, _), Lazy::Interval(c, _)) = (&**x, &**y) =>
        {
            let (n, m) = (tlc_size(a, budget)?, tlc_size(b, budget)?);
            Ok(match n.cmp(&m) {
                Ordering::Equal if n == 0 => Ordering::Equal,
                Ordering::Equal => lo.cmp(c),
                o => o,
            })
        }
        // TLC's UserValue.compareTo orders Nat < Int, equal same-kind UserValues, and Seq(S) by S
        (Value::Lazy(x), Value::Lazy(y)) if is_user_value(a) && is_user_value(b) => {
            match (&**x, &**y) {
                (Lazy::Nat, Lazy::Nat)
                | (Lazy::Int, Lazy::Int)
                | (Lazy::Strings, Lazy::Strings) => Ok(Ordering::Equal),
                (Lazy::Nat, Lazy::Int) => Ok(Ordering::Less),
                (Lazy::Int, Lazy::Nat) => Ok(Ordering::Greater),
                (Lazy::Seq(s), Lazy::Seq(t)) => Ok(cmp(s, t, budget)?),
                _ => raise(Fault::module(format!(
                    "Attempted to compare {a} with the value\n{}",
                    crate::formats::ppr(&b.argument_text(budget)?)
                ))),
            }
        }
        // TLC's SubsetValue.compareTo(SubsetValue) compares the bases directly without
        // enumerating either powerset, even when the base is not a set (`SUBSET 1`)
        (Value::Lazy(x), Value::Lazy(y))
            if let (Lazy::Subset(s), Lazy::Subset(t)) = (&**x, &**y) =>
        {
            Ok(cmp(s, t, budget)?)
        }
        (Value::Lazy(_), _) | (_, Value::Lazy(_))
            if let (Some(n), Some(m)) = (listed_len(a, budget), listed_len(b, budget))
                && n != m =>
        {
            budget.convert(a);
            Ok(n.cmp(&m))
        }
        (Value::Lazy(_), _) | (_, Value::Lazy(_)) if a.is_set() && b.is_set() => {
            let (x, y) = (a.to_set_enum(budget)?, b.to_set_enum(budget)?);
            // TLC dispatches `a.compareTo(b)` on `a`, calling `convertAndCache()` only on `a`
            // and `toSetEnum()` (which does not cache) on `b`
            budget.convert(a);
            // a listed operand is the set its caller holds, which compares as TLC sorts it
            received_cmp(&Value::Set(x), &Value::Set(y), budget)
        }
        (_, Value::LazyFun(id)) if a.is_fcn() => {
            let mat = comparison_operand(a, *id, budget)?;
            Ok(cmp(a, &mat, budget)?)
        }
        _ if a.is_fcn() && b.is_fcn() => {
            check_record_conversion(a, b, "compare")?;
            let (g, h) = (a.comparison_graph(budget)?, b.comparison_graph(budget)?);
            // TLC's `FcnRcdValue.compareTo` compares cardinality before inspecting domains
            match g.len().cmp(&h.len()) {
                Ordering::Equal => {}
                o => return Ok(o),
            }
            for ((p, _), (q, _)) in g.iter().zip(h.iter()) {
                budget.tick()?;
                a.check_interval_key(q, IntervalCheck::Left, budget)?;
                b.check_interval_key(p, IntervalCheck::Right, budget)?;
                match cmp(p, q, budget)? {
                    Ordering::Equal => {}
                    o => return Ok(o),
                }
            }
            for ((_, p), (_, q)) in g.iter().zip(h.iter()) {
                budget.tick()?;
                match cmp(p, q, budget)? {
                    Ordering::Equal => {}
                    o => return Ok(o),
                }
            }
            Ok(Ordering::Equal)
        }
        (Value::Str(_) | Value::Int(_) | Value::Bool(_), _) => {
            let kind = a.describe();
            raise(Fault::eval(format!(
                "Attempted to compare {kind} {a} with non-{kind}:\n{}",
                crate::formats::ppr(&b.argument_text(budget)?)
            )))
        }
        _ => raise(clash("compare", a, b)),
    }
}

/// RecordValue converts the right operand before comparing sizes. Tuples and
/// functions use their function graphs when tuple conversion fails
fn check_record_conversion(a: &Value, b: &Value, operation: &str) -> R<()> {
    if let Value::Rec(fields, RecordForm::Record) = a {
        let converts = match b {
            Value::Rec(..) => true,
            Value::Seq(xs, dom) => xs.is_empty() && *dom != Dom::Interval,
            Value::Fun(kv, dom) => {
                *dom != Dom::Interval && kv.iter().all(|(k, _)| matches!(k, Value::Str(_)))
            }
            _ => false,
        };
        if !converts {
            let fault = clash(operation, a, b);
            return Err(if fields.0.record_source().get() {
                fault.sourced()
            } else {
                fault
            });
        }
    }
    Ok(())
}

/// How many members TLC lists in `v`, a sorted set or a set of functions between sets of
/// scalars, where that listing cannot fail. `SetEnumValue.compareTo` orders sets of different
/// sizes by size alone, so those two listings need not be built
pub(super) fn listed_len(v: &Value, budget: Budget<'_>) -> Option<u64> {
    let scalars = |v: &Value| match v {
        Value::Set(xs)
            if xs.iter().all(|x| {
                matches!(
                    x,
                    Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_)
                )
            }) =>
        {
            Some(xs.len() as u64)
        }
        Value::Lazy(l) if let Lazy::Interval(lo, hi) = **l => Some(interval_len(lo, hi)),
        _ => None,
    };
    let listable = |n: &u64| *n <= LIST_LIMIT && budget.check_set_size(*n).is_ok();
    match v {
        Value::Set(xs) => Some(xs.len() as u64),
        // one entry is sorted however it is written
        Value::Lazy(l)
            if let Lazy::Unreduced(xs, _, Origin::Enum) = &**l
                && xs.len() <= 1 =>
        {
            Some(xs.len() as u64)
        }
        Value::Lazy(l) if let Lazy::FunSet(domain, range) = &**l => {
            let domain = scalars(domain).filter(listable)?;
            let range = scalars(range).filter(listable)?;
            range
                .checked_pow(u32::try_from(domain).ok()?)
                .filter(listable)
        }
        _ => None,
    }
}

fn cmp_list(a: &[Value], b: &[Value], budget: Budget<'_>) -> R<Ordering> {
    if a.len() != b.len() {
        return Ok(a.len().cmp(&b.len()));
    }
    for (x, y) in a.iter().zip(b) {
        budget.tick()?;
        match cmp(x, y, budget)? {
            Ordering::Equal => {}
            o => return Ok(o),
        }
    }
    Ok(Ordering::Equal)
}

/// TLC's `equals`: values of one kind compared part by part, an untyped model value unequal
/// to anything else, and an error for any other pair of kinds
pub fn eq(a: &Value, b: &Value, budget: Budget<'_>) -> R<bool> {
    a.receive(budget, unrecorded, || received_eq(a, b, budget))
}

fn equal_parts<'a>(
    pairs: impl Iterator<Item = (&'a Value, &'a Value)>,
    budget: Budget<'_>,
) -> R<bool> {
    for (p, q) in pairs {
        budget.tick()?;
        if !eq(p, q, budget)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `a.equals(b)` inside `a`
fn received_eq(a: &Value, b: &Value, budget: Budget<'_>) -> Raised<bool> {
    if a.is_fcn() && b.is_fcn() {
        budget.compare_function(a)?;
        budget.compare_function(b)?
    }
    if matches!(a, Value::Lazy(l) if matches!(**l, Lazy::Any)) && matches!(b, Value::Model(_)) {
        return Ok(false);
    }
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => Ok(x == y),
        (Value::Int(x), Value::Int(y)) => Ok(x == y),
        (Value::Str(x), Value::Str(y)) => Ok(x == y),
        (Value::Model(x), Value::Model(y)) => {
            if x == y {
                return Ok(true);
            }
            match (model_type(x), model_type(y)) {
                (Some(s), Some(t)) if s != t => raise(clash("check equality of", a, b)),
                _ => Ok(false),
            }
        }
        (Value::LazyFun(_) | Value::Lazy(_), _)
            if let Some(mat) = comparison_receiver(a, b, budget)? =>
        {
            Ok(eq(&mat, b, budget)?)
        }
        (Value::Model(m), _) | (_, Value::Model(m)) => {
            if model_type(m).is_none() {
                Ok(false)
            } else {
                raise(clash("check equality of", a, b))
            }
        }
        // TLC's `SetEnumValue.equals` sorts both sets before sizing them and then compares
        // every pair of members, even of one set compared with itself, whose members can
        // still fail to compare
        (Value::Set(x), Value::Set(y)) | (Value::Seq(x, _), Value::Seq(y, _)) => {
            Ok(x.len() == y.len() && equal_parts(x.iter().zip(y.iter()), budget)?)
        }
        _ if a.is_set() && b.is_set() => lazy_eq(a, b, budget),
        (Value::Rec(x, _), Value::Rec(y, _)) => {
            if x.len() != y.len() || x.iter().zip(y.iter()).any(|(p, q)| p.0 != q.0) {
                return Ok(false);
            }
            Ok(equal_parts(
                x.iter().zip(y.iter()).map(|(p, q)| (&p.1, &q.1)),
                budget,
            )?)
        }
        (_, Value::LazyFun(id)) if a.is_fcn() => {
            let mat = comparison_operand(a, *id, budget)?;
            Ok(eq(a, &mat, budget)?)
        }
        _ if a.is_fcn() && b.is_fcn() => {
            check_record_conversion(a, b, "check equality of")?;
            let (g, h) = (a.comparison_graph(budget)?, b.comparison_graph(budget)?);
            if g.len() != h.len() {
                return Ok(false);
            }
            for ((p, _), (q, _)) in g.iter().zip(h.iter()) {
                budget.tick()?;
                a.check_interval_key(q, IntervalCheck::Equality, budget)?;
                b.check_interval_key(p, IntervalCheck::Equality, budget)?;
                if !eq(p, q, budget)? {
                    return Ok(false);
                }
            }
            Ok(equal_parts(
                g.iter().zip(h.iter()).map(|(p, q)| (&p.1, &q.1)),
                budget,
            )?)
        }
        _ if is_user_value(a) => raise(non_overridden(a, b, budget)?),
        _ => raise(clash("check equality of", a, b)),
    }
}

/// Equality of two sets, one of them lazy
fn lazy_eq(a: &Value, b: &Value, budget: Budget<'_>) -> Raised<bool> {
    // TLC's IntervalValue.equals takes its own size first, which stops it past 2^31 - 1
    // members whatever the other set is, and answers another interval by its bounds, sizing
    // that one only when its own is empty: `(0..5) = (0..2147483647)` is FALSE while the
    // reverse stops TLC
    if let Value::Lazy(x) = a
        && let Lazy::Interval(lo, hi) = **x
    {
        let n = tlc_size(a, budget)?;
        if let Value::Lazy(y) = b
            && let Lazy::Interval(c, d) = **y
        {
            return Ok(if n == 0 {
                tlc_size(b, budget)? == 0
            } else {
                (lo, hi) == (c, d)
            });
        }
    }
    // a set held inside a value is the object TLC built, which it compares as built
    let built = |v: &Value| -> Option<LazySet> {
        match v {
            Value::Lazy(l) => match &**l {
                Lazy::Held(_, Value::Lazy(h)) => Some(h.clone()),
                _ => Some(l.clone()),
            },
            _ => None,
        }
    };
    if let (Some(x), Some(y)) = (built(a), built(b))
        && let Some(r) = same_kind_eq(&x, &y, budget)
    {
        return Ok(r?);
    }
    if let Value::Lazy(x) = a
        && let Lazy::Filter(id) = **x
    {
        let ma = budget.lazy_eval()?.filter_materialize(id)?;
        return Ok(eq(&ma, b, budget)?);
    }
    if let Value::Lazy(y) = b
        && let Lazy::Filter(id) = **y
    {
        let mb = budget.lazy_eval()?.filter_materialize(id)?;
        return Ok(eq(a, &mb, budget)?);
    }
    match (a, b) {
        (Value::Lazy(x), Value::Lazy(y)) if is_user_value(a) && is_user_value(b) => {
            match (&**x, &**y) {
                (Lazy::Nat, Lazy::Nat)
                | (Lazy::Int, Lazy::Int)
                | (Lazy::Strings, Lazy::Strings) => Ok(true),
                (Lazy::Nat, Lazy::Int) | (Lazy::Int, Lazy::Nat) => Ok(false),
                (Lazy::Seq(s), Lazy::Seq(t)) => Ok(eq(s, t, budget)?),
                // each module's `compareTo` refuses a set of another module, and `ANY` one of its own
                _ => raise(Fault::module(format!(
                    "Attempted to compare {a} with the value\n{}",
                    crate::formats::ppr(&b.argument_text(budget)?)
                ))),
            }
        }
        // `UserValue.compareTo` refuses every set that is not one, without listing it
        (a, b) if is_user_value(a) && !is_user_value(b) => raise(non_overridden(a, b, budget)?),
        // TLC lists the left set, then fails to list the other
        (a, b) if is_user_value(b) => {
            if is_user_unlisted(a, budget)? {
                return raise(unlisted_eq(a, b));
            }
            let a = match a {
                Value::Lazy(_) if !is_set_enum(a) => &Value::Set(a.to_set_enum(budget)?),
                _ => a,
            };
            raise(Fault::eval(format!(
                "Attempted to check equality of the set {} with the value:\n{}",
                crate::formats::ppr(&a.argument_text(budget)?),
                crate::formats::ppr(&b.argument_text(budget)?)
            )))
        }
        _ => {
            // TLC compares sets of different kinds by listing `a` first, then `b`.
            // Only sets non-enumerable due to an infinite `UserValue` stay unsettled;
            // sets over non-sets fail listing with TLC's own evaluation error.
            if is_user_unlisted(a, budget)? {
                return raise(unlisted_eq(a, b));
            }
            let x = a.to_set_enum(budget)?;
            if is_user_unlisted(b, budget)? {
                return raise(unlisted_eq(a, b));
            }
            let y = b.to_set_enum(budget)?;
            // TLC dispatches `a.equals(b)` on `a`, calling `convertAndCache()` only on `a`
            // and `toSetEnum()` (which does not cache) on `b`
            budget.convert(a);
            Ok(eq(&Value::Set(x), &Value::Set(y), budget)?)
        }
    }
}

/// Whether `v` is non-enumerable specifically because of an infinite `UserValue` (`Nat`, `Int`,
/// `STRING`, `Seq(S)`, or `ANY`), rather than a non-set operand
fn is_user_unlisted(v: &Value, budget: Budget<'_>) -> R<bool> {
    let Value::Lazy(l) = v else { return Ok(false) };
    match &**l {
        Lazy::Any | Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => Ok(true),
        Lazy::Perms(_)
        | Lazy::Interval(..)
        | Lazy::Unreduced(..)
        | Lazy::Held(..)
        | Lazy::FailedFilter(..) => Ok(false),
        Lazy::Subset(s) | Lazy::Diff(s, _) => is_user_unlisted(s, budget),
        Lazy::Filter(id) => {
            let base = budget.lazy_eval()?.filter_base(*id)?;
            is_user_unlisted(&base, budget)
        }
        // listing the functions asks the domain, then the range, whether it is empty
        Lazy::FunSet(d, r) => {
            if !is_user_unlisted(d, budget)? && !is_user_unlisted(r, budget)? {
                return Ok(false);
            }
            Ok(!tlc_is_empty(d, budget)? && !tlc_is_empty(r, budget)?)
        }
        Lazy::RecSet(fs) => {
            if fs.iter().any(|(_, s)| is_empty(s)) {
                return Ok(false);
            }
            for (_, s) in fs {
                if is_user_unlisted(s, budget)? {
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
                if is_user_unlisted(s, budget)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Lazy::Cup(a, b, _) => Ok(is_user_unlisted(a, budget)? || is_user_unlisted(b, budget)?),
        Lazy::Cap(a, b) => {
            if tlc_enumerable(a) {
                is_user_unlisted(a, budget)
            } else if tlc_enumerable(b) {
                is_user_unlisted(b, budget)
            } else {
                Ok(is_user_unlisted(a, budget)? || is_user_unlisted(b, budget)?)
            }
        }
        Lazy::Union(s) => union_user_unlisted(s, budget),
    }
}

fn union_user_unlisted(s: &Value, budget: Budget<'_>) -> R<bool> {
    if is_user_unlisted(s, budget)? {
        return Ok(true);
    }
    match s {
        Value::Set(xs) => {
            for m in xs.iter() {
                if is_user_unlisted(m, budget)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Value::Lazy(l) => match &**l {
            Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => {
                for m in xs.iter() {
                    if is_user_unlisted(m, budget)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Lazy::Cup(a, b, _) => {
                Ok(union_user_unlisted(a, budget)? || union_user_unlisted(b, budget)?)
            }
            _ => Ok(false),
        },
        _ => Ok(false),
    }
}

/// Equality of two lazy sets TLC holds as objects of one class that compares them by how they
/// were built rather than by their members: `SUBSET S` by S, `[S -> T]` by whether either
/// domain, then either range, is empty, else by domains and ranges, and record sets and
/// products by emptiness, then field by field. A comparison of the parts can raise an error
/// listing the members would not, as `[1..2 -> {0}] = [BOOLEAN -> BOOLEAN]` does. `None` for
/// sets of different classes, which TLC lists to compare
fn same_kind_eq(x: &Lazy, y: &Lazy, budget: Budget<'_>) -> Option<R<bool>> {
    let empty = |s: &Value| tlc_is_empty(s, budget);
    let both = |l: &Lazy, r: &Lazy| -> R<Option<bool>> {
        let e = tlc_is_empty(&Value::Lazy(LazySet::new(l.clone())), budget)?;
        if e {
            return tlc_is_empty(&Value::Lazy(LazySet::new(r.clone())), budget).map(Some);
        }
        if tlc_is_empty(&Value::Lazy(LazySet::new(r.clone())), budget)? {
            return Ok(Some(false));
        }
        Ok(None)
    };
    let all = |pairs: &mut dyn Iterator<Item = (&Value, &Value)>| -> R<bool> {
        for (s, t) in pairs {
            if !eq(s, t, budget)? {
                return Ok(false);
            }
        }
        Ok(true)
    };
    Some(match (x, y) {
        (Lazy::Subset(s), Lazy::Subset(t)) => eq(s, t, budget),
        (Lazy::FunSet(d, r), Lazy::FunSet(e, s)) => (|| {
            let (u, v) = (empty(d)?, empty(e)?);
            if u || v {
                return Ok(u == v);
            }
            let (u, v) = (empty(r)?, empty(s)?);
            if u || v {
                return Ok(u == v);
            }
            Ok(eq(d, e, budget)? && eq(r, s, budget)?)
        })(),
        (Lazy::RecSet(fs), Lazy::RecSet(gs)) => (|| {
            if let Some(e) = both(x, y)? {
                return Ok(e);
            }
            if fs.len() != gs.len() {
                return Ok(false);
            }
            // TLC holds a record set's fields sorted by name
            let sorted = |fs: &[(Atom, Value)]| {
                let mut v: Vec<(Atom, Value)> = fs.to_vec();
                v.sort_by(|(a, _), (b, _)| a.cmp(b));
                v
            };
            let (fs, gs) = (sorted(fs), sorted(gs));
            for ((a, s), (b, t)) in fs.iter().zip(&gs) {
                if a != b || !eq(s, t, budget)? {
                    return Ok(false);
                }
            }
            Ok(true)
        })(),
        (Lazy::Product(ss), Lazy::Product(ts)) => (|| {
            if let Some(e) = both(x, y)? {
                return Ok(e);
            }
            if ss.len() != ts.len() {
                return Ok(false);
            }
            all(&mut ss.iter().zip(ts.iter()))
        })(),
        _ => return None,
    })
}

/// Comparing sets one of which is non-enumerable or a difference or union TLC lists to compare:
/// TLC compares `Nat`, `Int`, `STRING` and `Seq(S)` only with one another, and fails to list
/// the rest (`Nat = {}`, `Seq({}) = {<<>>}`, `(Nat \ Nat) # {}` and `[{1} -> Nat] = {}` are
/// TLC's errors), with messages that depend on how TLC built each set
fn unlisted_eq(a: &Value, b: &Value) -> Fault {
    Fault::maybe_eval(format!(
        "comparing the set {a} with {b}, which TLC fails to compare or list"
    ))
}
