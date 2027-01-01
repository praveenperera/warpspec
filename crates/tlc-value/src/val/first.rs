//! The first member an enumerator yields, found without walking the rest

use warpspec_sema::Atom;
use warpspec_value::error::Fault;
use warpspec_value::error::R;

use super::budget::Budget;
use super::convert::fun_sorted;
use super::iterate::{
    check_enumerator_init, check_walk_start, has_element_after_init, union_walk, walks_sorted,
};
use super::lazy::{Lazy, Origin, Walk};
use super::member::{member, walkable};
use super::{Dom, Value};

/// First member returned by TLC's `((Enumerable)v).elements().nextElement()`, or `None` when
/// `v` is empty, advancing lazy filters only as far as TLC does to produce that first member
pub(super) fn first_element_of(v: &Value, budget: Budget<'_>) -> R<Option<Value>> {
    if !walkable(v) {
        return Err(Fault::eval(format!(
            "Attempted to enumerate the non-enumerable set {v}"
        )));
    }
    match v {
        Value::Set(xs) => Ok(xs.first().cloned()),
        Value::Lazy(l) => match &**l {
            Lazy::Any => Err(Fault::eval("cannot enumerate ANY")),
            Lazy::Perms(base) => Ok(Some(Value::fun(
                budget.collect(base.members(budget)?.iter().map(|k| (k.clone(), k.clone())))?,
                Dom::Listed,
                budget,
            )?)),
            Lazy::Interval(lo, hi) => Ok((*lo <= *hi).then_some(Value::Int(*lo))),
            Lazy::Held(_, held) if !walks_sorted(held) => first_element_of(held, budget),
            Lazy::Held(xs, _) => Ok(xs.first().cloned()),
            Lazy::Unreduced(_, Walk::Elements, Origin::Enum) => {
                Ok(v.members_for_enum(budget)?.first().cloned())
            }
            Lazy::Unreduced(xs, ..) => Ok(xs.first().cloned()),
            Lazy::FailedFilter(base, passed, err) => {
                check_enumerator_init(base, budget)?;
                if passed.is_empty() {
                    return Err(err.raise(budget));
                }
                if walks_sorted(base) {
                    Ok(Some(passed[0].clone()))
                } else {
                    Err(Fault::maybe_eval(format!(
                        "first member of {v} depends on the order TLC walks its members in"
                    )))
                }
            }
            // a full listing would run the predicate past its first hit
            Lazy::Filter(_) => Err(Fault::maybe_eval("first member of a lazy filter")),
            Lazy::Cup(a, b, listed) => {
                if listed.known() {
                    return Ok(v.members(budget)?.first().cloned());
                }
                if !walkable(a) || !walkable(b) {
                    return Err(Fault::eval(format!(
                        "Attempted to enumerate the non-enumerable set {v}"
                    )));
                }
                check_enumerator_init(a, budget)?;
                check_enumerator_init(b, budget)?;
                if let Some(x) = first_element_of(a, budget)? {
                    return Ok(Some(x));
                }
                first_element_of(b, budget)
            }
            Lazy::Subset(s) => {
                s.members(budget)?;
                Ok(Some(Value::empty_set()))
            }
            Lazy::Union(inner) => {
                check_walk_start(inner, budget)?;
                let found = std::cell::RefCell::new(None);
                union_walk(inner, "enumeration", budget, &|m| {
                    if let Some(x) = first_element_of(m, budget)? {
                        *found.borrow_mut() = Some(x);
                        return Ok(true);
                    }
                    Ok(false)
                })?;
                Ok(found.into_inner())
            }
            Lazy::FunSet(dom, range) => {
                if !has_element_after_init(v, budget)? {
                    return Ok(None);
                }
                let ds = dom.members(budget)?;
                if ds.is_empty() {
                    return Ok(Some(fun_sorted(Vec::new(), Dom::of(dom), budget)?));
                }
                let Some(r0) = first_element_of(range, budget)? else {
                    return Ok(None);
                };
                let kv = ds.iter().map(|d| (d.clone(), r0.clone())).collect();
                Value::fun(kv, Dom::Listed, budget).map(Some)
            }
            Lazy::RecSet(fs) => {
                if !has_element_after_init(v, budget)? {
                    return Ok(None);
                }
                let mut ordered: Vec<&(Atom, Value)> = fs.iter().collect();
                ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
                let mut pairs = Vec::with_capacity(ordered.len());
                for (k, s) in ordered {
                    let Some(val) = first_element_of(s, budget)? else {
                        return Ok(None);
                    };
                    pairs.push((k.clone(), val));
                }
                Value::rec(pairs, budget).map(Some)
            }
            Lazy::Product(ss) => {
                if !has_element_after_init(v, budget)? {
                    return Ok(None);
                }
                let mut elems = Vec::with_capacity(ss.len());
                for s in ss {
                    let Some(val) = first_element_of(s, budget)? else {
                        return Ok(None);
                    };
                    elems.push(val);
                }
                Ok(Some(Value::tuple(budget.items(elems)?)))
            }
            Lazy::Cap(a, b) => {
                let (walk, other) = if walkable(a) {
                    (a, b)
                } else if walkable(b) {
                    (b, a)
                } else {
                    return Err(Fault::eval(format!(
                        "Attempted to enumerate the non-enumerable set {v}"
                    )));
                };
                check_walk_start(walk, budget)?;
                let found = std::cell::RefCell::new(None);
                union_walk(walk, "enumeration", budget, &|x| {
                    if member(x, other, budget).map_err(budget.on_source(Fault::demote_module))? {
                        *found.borrow_mut() = Some(x.clone());
                        return Ok(true);
                    }
                    Ok(false)
                })?;
                Ok(found.into_inner())
            }
            Lazy::Diff(a, b) => {
                check_walk_start(a, budget)?;
                let found = std::cell::RefCell::new(None);
                union_walk(a, "enumeration", budget, &|x| {
                    if !member(x, b, budget).map_err(budget.on_source(Fault::demote_module))? {
                        *found.borrow_mut() = Some(x.clone());
                        return Ok(true);
                    }
                    Ok(false)
                })?;
                Ok(found.into_inner())
            }
            Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => {
                unreachable!("filtered by !walkable(v)")
            }
        },
        _ => unreachable!("filtered by !walkable(v)"),
    }
}
