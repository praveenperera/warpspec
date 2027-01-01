//! TLC's `elements()`: whether an enumerator opens, and the members it walks in order

use warpspec_sema::Atom;
use warpspec_value::error::Fault;
use warpspec_value::error::R;
use warpspec_value::error::TlcError;
use warpspec_value::kind::LIST_LIMIT;

use super::budget::Budget;
use super::classify::{is_empty, is_unlisted, set_enum_items, tlc_enumerable};
use super::convert::{fun_sorted, normalized};
use super::first::first_element_of;
use super::items::{Items, no_values};
use super::lazy::{Lazy, LazySet, Listed, Origin, Walk};
use super::member::{member, walkable};
use super::size::{tlc_is_empty, tlc_size};
use super::{Dom, RecordForm, Value};

/// Validates that TLC's `((Enumerable)v).elements()` constructor succeeds without advancing
/// any lazy filter predicate (`SetPredValue$Enumerator.<init>` only initializes its base
/// enumerator, whereas `SetEnumValue.elements()` normalizes eagerly, `SubsetValue.elements()`
/// lists its operand, `UnionValue.elements()` pulls its first member and initializes it, and
/// function/record/tuple set enumerators pull the first element of their components)
pub(super) fn check_enumerator_init(v: &Value, budget: Budget<'_>) -> R<()> {
    if !walkable(v) {
        return Err(Fault::eval(format!(
            "Attempted to enumerate the non-enumerable set {v}"
        )));
    }
    let Value::Lazy(l) = v else {
        return Ok(());
    };
    match &**l {
        Lazy::Any => Err(Fault::eval("cannot enumerate ANY")),
        Lazy::Perms(base) => base.members(budget).map(drop),
        Lazy::Interval(..) | Lazy::Held(..) => Ok(()),
        Lazy::Unreduced(_, Walk::Elements, Origin::Enum) => v.members_for_enum(budget).map(drop),
        Lazy::Unreduced(..) => Ok(()),
        Lazy::FailedFilter(base, _, _) => check_enumerator_init(base, budget),
        Lazy::Filter(id) => {
            let base = budget.lazy_eval()?.filter_base(*id)?;
            check_enumerator_init(&base, budget)
        }
        Lazy::Cup(a, b, listed) => {
            if listed.known() {
                return Ok(());
            }
            if !walkable(a) || !walkable(b) {
                return Err(Fault::eval(format!(
                    "Attempted to enumerate the non-enumerable set {v}"
                )));
            }
            check_enumerator_init(a, budget)?;
            check_enumerator_init(b, budget)
        }
        // `SubsetValue$Enumerator.<init>` calls `this.set.toSetEnum()` and `normalize()`
        Lazy::Subset(s) => s.members(budget).map(drop),
        // `UnionValue$Enumerator.<init>` initializes `set.elements()`, pulls its first member
        // with `nextElement()`, and initializes that member's enumerator
        Lazy::Union(s) => {
            if let Value::Lazy(sl) = s
                && let Lazy::Unreduced(xs, Walk::Elements, origin) = &**sl
                && !matches!(origin, Origin::Enum)
                && xs.len() > 1
            {
                let (mut ok, mut fault) = (false, None);
                for m in xs.iter() {
                    budget.tick()?;
                    match check_enumerator_init(m, budget) {
                        Ok(()) => ok = true,
                        Err(f) if TlcError::of(&f).is_none() => return Err(f),
                        Err(f) => {
                            fault.get_or_insert(f);
                        }
                    }
                }
                return match fault {
                    None => Ok(()),
                    Some(f) if !ok => Err(f),
                    Some(_) => Err(Fault::maybe_eval(format!(
                        "enumeration of {v} depends on the order TLC walks {s}"
                    ))),
                };
            }
            if let Some(first) = first_element_of(s, budget)? {
                check_enumerator_init(&first, budget)?;
            }
            Ok(())
        }
        Lazy::FunSet(..) | Lazy::RecSet(_) | Lazy::Product(_) => {
            Odometer::open(v, budget).map(drop)
        }
        // `SetCapValue$Enumerator.<init>` initializes `set1.elements()` if enumerable, else
        // `set2.elements()`, without touching the other side
        Lazy::Cap(a, b) => {
            if walkable(a) {
                check_enumerator_init(a, budget)
            } else if walkable(b) {
                check_enumerator_init(b, budget)
            } else {
                Err(Fault::eval(format!(
                    "Attempted to enumerate the non-enumerable set {v}"
                )))
            }
        }
        // `SetDiffValue$Enumerator.<init>` initializes `set1.elements()` without touching `set2`
        Lazy::Diff(a, _) => check_enumerator_init(a, budget),
        Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => {
            unreachable!("filtered by !walkable(v)")
        }
    }
}

/// The first step after TLC has opened every component and pulled its first member
enum FirstStep {
    Empty,
    Ready,
    Unsettled(&'static str),
}

/// An interval domain uses DomIVEnumerator. All other domains normalize before sizing
fn funset_domain_len(dom: &Value, budget: Budget<'_>) -> R<u64> {
    if matches!(dom, Value::Lazy(l) if matches!(**l, Lazy::Interval(..))) {
        return tlc_size(dom, budget);
    }
    Ok(dom.members(budget)?.len() as u64)
}

/// Whether no later `nextElement()` or `reset()` of `set`'s open enumerator can raise an error
/// or run a predicate. `SetEnumValue`, `IntervalValue` and `SubsetValue` enumerators step over
/// members their constructor already normalized, and an odometer or union only steps the
/// enumerators of its parts. The interpreter has met every member an [`Lazy::Unreduced`] set
/// stands for, and keeps a filter whose predicate has effects as [`Lazy::Filter`]
fn steps_cannot_fail(set: &Value, budget: Budget<'_>) -> R<bool> {
    let l = match set {
        Value::Set(_) => return Ok(true),
        Value::Lazy(l) => l,
        _ => return Ok(false),
    };
    budget.tick()?;
    match &**l {
        Lazy::Interval(..) | Lazy::Subset(_) | Lazy::Perms(_) | Lazy::Unreduced(..) => Ok(true),
        Lazy::Held(_, held) => steps_cannot_fail(held, budget),
        Lazy::Product(factors) => all_of(factors, |s| steps_cannot_fail(s, budget)),
        Lazy::RecSet(fields) => all_of(fields.iter().map(|(_, s)| s), |s| {
            steps_cannot_fail(s, budget)
        }),
        Lazy::FunSet(_, range) => steps_cannot_fail(range, budget),
        Lazy::Cup(a, b, _) => all_of([a, b], |s| steps_cannot_fail(s, budget)),
        Lazy::Union(sets) => {
            Ok(steps_cannot_fail(sets, budget)? && members_open_cleanly(sets, budget)?)
        }
        Lazy::Any
        | Lazy::Nat
        | Lazy::Int
        | Lazy::Strings
        | Lazy::Seq(_)
        | Lazy::Cap(..)
        | Lazy::Diff(..)
        | Lazy::Filter(_)
        | Lazy::FailedFilter(..) => Ok(false),
    }
}

/// Whether `UnionValue$Enumerator` can open and step every member of `sets` without an error
fn members_open_cleanly(sets: &Value, budget: Budget<'_>) -> R<bool> {
    let opens = |m: &Value| -> R<bool> {
        if !steps_cannot_fail(m, budget)? {
            return Ok(false);
        }
        match has_element_after_init(m, budget) {
            Ok(_) => Ok(true),
            Err(f) if TlcError::of(&f).is_some() || matches!(f, Fault::MaybeEval(_)) => Ok(false),
            Err(f) => Err(f),
        }
    };
    match sets {
        Value::Set(xs) => all_of(xs.iter(), opens),
        Value::Lazy(l) => match &**l {
            Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => all_of(xs.iter(), opens),
            // every member is a normalized set enumeration
            Lazy::Subset(_) => Ok(true),
            Lazy::Cup(a, b, _) => all_of([a, b], |s| members_open_cleanly(s, budget)),
            Lazy::Union(inner) if let Some(xs) = set_enum_items(inner) => {
                all_of(xs.iter(), |s| members_open_cleanly(s, budget))
            }
            _ => Ok(false),
        },
        _ => Ok(false),
    }
}

fn all_of<'a>(
    sets: impl IntoIterator<Item = &'a Value>,
    holds: impl Fn(&Value) -> R<bool>,
) -> R<bool> {
    for s in sets {
        if !holds(s)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether `set`'s enumerator is known to have a second member, whether or not TLC has
/// converted the set to its listing
fn has_second_member(set: &Value, budget: Budget<'_>) -> R<bool> {
    match set {
        Value::Set(xs) => Ok(xs.len() > 1),
        Value::Lazy(l) => match &**l {
            Lazy::Interval(lo, hi) => Ok(lo < hi),
            Lazy::Subset(base) => Ok(!base.members(budget)?.is_empty()),
            Lazy::Unreduced(xs, Walk::Sorted, _) => Ok(xs.len() > 1),
            Lazy::Unreduced(_, Walk::Elements, Origin::Enum) => {
                Ok(set.members_for_enum(budget)?.len() > 1)
            }
            _ => match Odometer::of(set, budget)? {
                Some(odometer) => odometer.has_second_member(budget),
                None => Ok(false),
            },
        },
        _ => Ok(false),
    }
}

/// The enumerators a product, record set or function set steps in turn, in TLC's order
struct Odometer<'a> {
    parts: Vec<&'a Value>,
    unsettled: &'static str,
}

impl<'a> Odometer<'a> {
    fn of(set: &'a Value, budget: Budget<'_>) -> R<Option<Self>> {
        let Value::Lazy(l) = set else {
            return Ok(None);
        };
        Ok(Some(match &**l {
            Lazy::Product(factors) => Odometer {
                parts: factors.iter().collect(),
                unsettled: "lazy product enumerator read-ahead",
            },
            Lazy::RecSet(fields) => {
                let mut ordered: Vec<_> = fields.iter().collect();
                ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
                Odometer {
                    parts: ordered.into_iter().map(|(_, s)| s).collect(),
                    unsettled: "lazy record-set enumerator read-ahead",
                }
            }
            // both enumerators yield the empty function without opening the range
            Lazy::FunSet(dom, range) => Odometer {
                parts: match funset_domain_len(dom, budget)? {
                    0 => Vec::new(),
                    _ => vec![range],
                },
                unsettled: "lazy function-set enumerator read-ahead",
            },
            _ => return Ok(None),
        }))
    }

    /// TLC checks isEmpty before opening the enumerator. Its constructor pulls one member per
    /// component in order. Only nextElement advances the odometer, so a union can open its
    /// right operand without ever reaching an uncertain step
    fn open(set: &'a Value, budget: Budget<'_>) -> R<FirstStep> {
        if tlc_is_empty(set, budget)? {
            return Ok(FirstStep::Empty);
        }
        let Some(odometer) = Self::of(set, budget)? else {
            unreachable!("only tuples, records and functions advance an odometer")
        };
        for s in &odometer.parts {
            if !has_element_after_init(s, budget)? {
                return Ok(FirstStep::Empty);
            }
        }
        if odometer.first_step_is_settled(budget)? {
            Ok(FirstStep::Ready)
        } else {
            Ok(FirstStep::Unsettled(odometer.unsettled))
        }
    }

    /// Whether it can return its first member. `nextElement()` steps the last part before it
    /// returns, and reaches an earlier part only once every later one is exhausted, so no part
    /// before one with a second member matters
    fn first_step_is_settled(&self, budget: Budget<'_>) -> R<bool> {
        for s in self.parts.iter().rev() {
            if !steps_cannot_fail(s, budget)? {
                return Ok(false);
            }
            if has_second_member(s, budget)? {
                return Ok(true);
            }
        }
        Ok(true)
    }

    /// Whether it is known to return a second member, by [`has_second_member`]'s rule
    fn has_second_member(&self, budget: Budget<'_>) -> R<bool> {
        let mut second = false;
        for s in &self.parts {
            if !has_element_after_init(s, budget)? {
                return Ok(false);
            }
            second = second || has_second_member(s, budget)?;
        }
        Ok(second)
    }

    /// Whether it can return every member
    fn every_step_is_settled(&self, budget: Budget<'_>) -> R<bool> {
        all_of(self.parts.iter().copied(), |s| steps_cannot_fail(s, budget))
    }
}

/// A union, intersection or difference pulls its input before testing membership.
/// Check that step before a full listing can run past the first match
pub(super) fn check_walk_start(v: &Value, budget: Budget<'_>) -> R<()> {
    if !is_odometer(v) {
        return check_enumerator_init(v, budget);
    }
    if has_element_after_init(v, budget)?
        && let Some(odometer) = Odometer::of(v, budget)?
        && !odometer.every_step_is_settled(budget)?
    {
        return Err(Fault::maybe_eval(odometer.unsettled));
    }
    Ok(())
}

fn is_odometer(v: &Value) -> bool {
    matches!(v, Value::Lazy(l) if matches!(**l, Lazy::Product(_) | Lazy::RecSet(_) | Lazy::FunSet(..)))
}

/// Whether `((Enumerable)v).elements().nextElement()` produces a value without constructing
/// intermediate tuples/records/functions or materializing lazy filters past their first hit
pub(super) fn has_element_after_init(v: &Value, budget: Budget<'_>) -> R<bool> {
    if !walkable(v) {
        return Err(Fault::eval(format!(
            "Attempted to enumerate the non-enumerable set {v}"
        )));
    }
    match v {
        Value::Set(xs) => Ok(!xs.is_empty()),
        Value::Lazy(l) => match &**l {
            Lazy::Any => Err(Fault::eval("cannot enumerate ANY")),
            Lazy::Perms(base) => {
                base.members(budget)?;
                Ok(true)
            }
            Lazy::Interval(lo, hi) => Ok(*lo <= *hi),
            Lazy::Held(_, held) if !walks_sorted(held) => has_element_after_init(held, budget),
            Lazy::Held(xs, _) => Ok(!xs.is_empty()),
            Lazy::Unreduced(_, Walk::Elements, Origin::Enum) => {
                Ok(!v.members_for_enum(budget)?.is_empty())
            }
            Lazy::Unreduced(xs, ..) => Ok(!xs.is_empty()),
            Lazy::FailedFilter(base, passed, err) => {
                check_enumerator_init(base, budget)?;
                if passed.is_empty() {
                    return Err(err.raise(budget));
                }
                if walks_sorted(base) {
                    Ok(true)
                } else {
                    Err(Fault::maybe_eval(format!(
                        "first member of {v} depends on the order TLC walks its members in"
                    )))
                }
            }
            Lazy::Filter(id) => {
                let base = budget.lazy_eval()?.filter_base(*id)?;
                check_enumerator_init(&base, budget)?;
                Ok(!budget.lazy_eval()?.filter_is_empty(*id)?)
            }
            Lazy::Cup(a, b, listed) => {
                if listed.known() {
                    return Ok(!v.members(budget)?.is_empty());
                }
                if !walkable(a) || !walkable(b) {
                    return Err(Fault::eval(format!(
                        "Attempted to enumerate the non-enumerable set {v}"
                    )));
                }
                check_enumerator_init(a, budget)?;
                check_enumerator_init(b, budget)?;
                if has_element_after_init(a, budget)? {
                    return Ok(true);
                }
                has_element_after_init(b, budget)
            }
            Lazy::Subset(s) => {
                s.members(budget)?;
                Ok(true)
            }
            Lazy::Union(inner) => {
                check_walk_start(inner, budget)?;
                union_walk(inner, "checking whether UNION S is empty", budget, &|m| {
                    check_enumerator_init(m, budget)
                        .map_err(budget.on_source(Fault::demote_module))?;
                    has_element_after_init(m, budget)
                        .map_err(budget.on_source(Fault::demote_module))
                })
            }
            Lazy::FunSet(..) | Lazy::RecSet(..) | Lazy::Product(..) => {
                match Odometer::open(v, budget)? {
                    FirstStep::Empty => Ok(false),
                    FirstStep::Ready => Ok(true),
                    FirstStep::Unsettled(why) => Err(Fault::maybe_eval(why)),
                }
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
                union_walk(walk, "enumeration", budget, &|x| {
                    member(x, other, budget).map_err(budget.on_source(Fault::demote_module))
                })
            }
            Lazy::Diff(a, b) => {
                if !walkable(a) {
                    return Err(Fault::eval(format!(
                        "Attempted to enumerate the non-enumerable set {v}"
                    )));
                }
                check_walk_start(a, budget)?;
                union_walk(a, "enumeration", budget, &|x| {
                    Ok(!member(x, b, budget).map_err(budget.on_source(Fault::demote_module))?)
                })
            }
            Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => {
                unreachable!("filtered by !walkable(v)")
            }
        },
        _ => unreachable!("filtered by !walkable(v)"),
    }
}

/// Whether `hit` holds for some member of `sets`, asked of each in the order TLC's
/// `elements()` walks `sets` and stopping at the first that holds, raising the error of a
/// member the walk reaches first. That order is the sorted listing for a set enumeration, an
/// interval or `SUBSET S`, and left-then-right for a fresh `\cup` or nested `UNION`; where
/// TLC's order is not known here, every member is asked and a walk where one member holds and
/// another raises an error is refused
pub(super) fn union_walk(
    sets: &Value,
    what: &str,
    budget: Budget<'_>,
    hit: &dyn Fn(&Value) -> R<bool>,
) -> R<bool> {
    if let Value::Lazy(l) = sets {
        match &**l {
            // `SetCupValue$Enumerator` checks both operands can be enumerated in its
            // constructor, then walks `a` before `b` without eagerly advancing `b`, until
            // something converts the union in place and it walks that sorted listing
            Lazy::Cup(a, b, listed) if !listed.known() => {
                check_enumerator_init(a, budget)?;
                check_enumerator_init(b, budget)?;
                if union_walk(a, what, budget, hit)? {
                    return Ok(true);
                }
                return union_walk(b, what, budget, hit);
            }
            Lazy::Union(inner) if !l.union_listing().is_some_and(Listed::known) => {
                check_enumerator_init(inner, budget)?;
                return union_walk(inner, what, budget, &|m| {
                    if !walkable(m) {
                        return Err(Fault::eval(format!(
                            "Attempted to enumerate {sets}, but member {m} is non-enumerable"
                        )));
                    }
                    union_walk(m, what, budget, hit)
                });
            }
            // TLC holds the union it was given inside a value and walks that object, which
            // the interpreter listed only to keep it
            Lazy::Held(_, held @ Value::Lazy(h))
                if matches!(&**h, Lazy::Cup(..) | Lazy::Union(_)) && !walks_sorted(held) =>
            {
                return union_walk(held, what, budget, hit);
            }
            Lazy::FailedFilter(base, passed, err) => {
                check_enumerator_init(base, budget)?;
                let sorted = walks_sorted(base);
                let mut held = false;
                for m in passed.iter() {
                    budget.tick()?;
                    match hit(m) {
                        Ok(true) if sorted => return Ok(true),
                        Ok(true) => held = true,
                        Ok(false) => {}
                        Err(f) if sorted || TlcError::of(&f).is_none() => return Err(f),
                        Err(_) => {}
                    }
                }
                if held {
                    return Err(Fault::maybe_eval(format!(
                        "{what} over {sets}, whose answer depends on the order TLC walks its members in"
                    )));
                }
                return Err(err.raise(budget));
            }
            _ => {}
        }
    }
    let sorted = walks_sorted(sets);
    let (mut held, mut fault) = (false, None);
    let ms = match union_outer_members(sets, budget) {
        Ok(ms) => ms,
        // TLC steps an odometer member by member, so a hit can come before an error that its
        // constructor does not raise
        Err(f) if is_odometer(sets) && TlcError::of(&f).is_some() => {
            has_element_after_init(sets, budget)?;
            return Err(Fault::maybe_eval(format!(
                "{what} over {sets}, whose listing fails past the members TLC may stop at"
            )));
        }
        Err(f) => return Err(f),
    };
    for m in ms.iter() {
        budget.tick()?;
        match hit(m) {
            Ok(true) if sorted => return Ok(true),
            Ok(true) => held = true,
            Ok(false) => {}
            Err(f) if sorted || TlcError::of(&f).is_none() => return Err(f),
            Err(f) => {
                fault.get_or_insert(f);
            }
        }
    }
    match fault {
        None => Ok(held),
        Some(f) if !held => Err(f),
        Some(_) => Err(Fault::maybe_eval(format!(
            "{what} over {sets}, whose answer depends on the order TLC walks its members in"
        ))),
    }
}

pub(super) fn union_outer_members(sets: &Value, budget: Budget<'_>) -> R<Items<Value>> {
    walk(sets, Parts::Listed, budget)
}

/// How a walk meets a part TLC walks with an enumerator of its own (a product's or record
/// set's factor, a function set's range, a held set or a powerset's base)
#[derive(Clone, Copy)]
pub(super) enum Parts {
    /// By the part's sorted listing, which holds none of the repeats its own walk meets
    Listed,
    /// By the part's own walk, as `toSetEnum` meets it
    Walked,
}

/// The entries TLC's `elements()` of `sets` meets, in its order, with each part `parts` says
pub(super) fn walk(sets: &Value, parts: Parts, budget: Budget<'_>) -> R<Items<Value>> {
    let Value::Lazy(l) = sets else {
        return sets.members_for_enum(budget);
    };
    if l.union_listing().is_some_and(Listed::known) {
        return sets.members_for_enum(budget);
    }
    match &**l {
        // `SetCupValue$Enumerator` checks both operands are enumerable and walks left then right
        Lazy::Cup(a, b, _) => {
            if !walkable(a) || !walkable(b) {
                return Err(Fault::eval(format!(
                    "Attempted to enumerate {sets}, whose sides are not both enumerable"
                )));
            }
            let ma = walk(a, parts, budget)?;
            let mb = walk(b, parts, budget)?;
            let total = (ma.len() as u64).saturating_add(mb.len() as u64);
            if total > LIST_LIMIT {
                return Err(Fault::unsupported(format!(
                    "listing a set of {total} members, more than the interpreter lists"
                )));
            }
            let mut out = budget.vec(total as usize)?;
            for x in ma.iter().chain(mb.iter()) {
                budget.tick()?;
                out.push(x.clone());
            }
            budget.items(out)
        }
        Lazy::Union(inner) => {
            if !walkable(inner) {
                return Err(Fault::eval(format!(
                    "Attempted to enumerate the non-enumerable set {sets}"
                )));
            }
            let outer = walk(inner, parts, budget)?;
            let mut out = Vec::new();
            for m in outer.iter() {
                budget.tick()?;
                if !walkable(m) {
                    return Err(Fault::eval(format!(
                        "Attempted to enumerate {sets}, but member {m} is non-enumerable"
                    )));
                }
                let mm = walk(m, parts, budget)?;
                let total = (out.len() as u64).saturating_add(mm.len() as u64);
                if total > LIST_LIMIT {
                    return Err(Fault::unsupported(format!(
                        "listing a set of {total} members, more than the interpreter lists"
                    )));
                }
                for x in mm.iter() {
                    budget.tick()?;
                    budget.push(&mut out, x.clone())?;
                }
            }
            budget.items(out)
        }
        // a lazy `\cap`, `\` or filter the interpreter met as TLC's enumerator walks it
        // (`SetCapValue`, `SetDiffValue`, `SetPredValue` elements()), repeats included; a
        // set enumeration normalizes before it lists
        Lazy::Unreduced(xs, Walk::Elements, origin) if !matches!(origin, Origin::Enum) => {
            Ok(xs.clone())
        }
        Lazy::Filter(id) => budget.lazy_eval()?.filter_elements(*id),
        Lazy::RecSet(_)
        | Lazy::Product(_)
        | Lazy::FunSet(..)
        | Lazy::Held(..)
        | Lazy::Subset(_)
        | Lazy::Cap(..)
        | Lazy::Diff(..)
            if matches!(parts, Parts::Walked) =>
        {
            walk_parts(sets, l, budget)
        }
        Lazy::Any
        | Lazy::Perms(_)
        | Lazy::Interval(..)
        | Lazy::Nat
        | Lazy::Int
        | Lazy::Strings
        | Lazy::Subset(_)
        | Lazy::FunSet(..)
        | Lazy::RecSet(_)
        | Lazy::Product(_)
        | Lazy::Seq(_)
        | Lazy::Cap(..)
        | Lazy::Diff(..)
        | Lazy::Unreduced(..)
        | Lazy::Held(..)
        | Lazy::FailedFilter(..) => sets.members_for_enum(budget),
    }
}

/// The walk of a set built from parts TLC walks with enumerators of their own, each part
/// walked as `toSetEnum` meets it: a product's or record set's factors (`elements()` each,
/// the last changing fastest), a function set's domain normalized and its range walked once
/// per key, a powerset over its normalized base, the set a held set stands for, and an
/// intersection's or difference's walked operand with each entry the other keeps
fn walk_parts(sets: &Value, l: &Lazy, budget: Budget<'_>) -> R<Items<Value>> {
    let walked = |s: &Value| walk(s, Parts::Walked, budget);
    match l {
        Lazy::RecSet(fs) => {
            // TLC's SetOfRcdsValue sorts field names by UniqueString token rank before walking
            let mut ordered: Vec<&(Atom, Value)> = fs.iter().collect();
            ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
            if ordered.iter().any(|(_, s)| is_empty(s))
                && first_empty(ordered.iter().map(|(_, s)| s), budget)?
            {
                return Ok(no_values());
            }
            let parts = ordered
                .iter()
                .map(|(_, s)| walked(s))
                .collect::<R<Vec<_>>>()?;
            odometer(&parts, budget, |idx| {
                let rec = budget.collect(
                    ordered
                        .iter()
                        .zip(idx)
                        .zip(&parts)
                        .map(|(((a, _), &i), s)| (a.clone(), s[i].clone())),
                )?;
                Ok(Value::Rec(budget.items(rec)?, RecordForm::Record))
            })
        }
        Lazy::Product(ss) => {
            if ss.iter().any(is_empty) && first_empty(ss.iter(), budget)? {
                return Ok(no_values());
            }
            let parts = ss.iter().map(walked).collect::<R<Vec<_>>>()?;
            odometer(&parts, budget, |idx| {
                Ok(Value::tuple(budget.items_from(
                    idx.len(),
                    idx.iter().zip(&parts).map(|(&i, s)| s[i].clone()),
                )?))
            })
        }
        // `SetOfFcnsValue$Enumerator` normalizes the domain's `toSetEnum` and walks the range's
        // elements(), repeats included, once per key
        Lazy::FunSet(d, r) => {
            let dom = normalized(d, budget)?;
            if dom.is_empty() {
                return budget.items(vec![fun_sorted(Vec::new(), Dom::of(d), budget)?]);
            }
            let rng = walked(r)?;
            let parts = budget.collect(std::iter::repeat_n(rng, dom.len()))?;
            odometer(&parts, budget, |idx| {
                let kv = budget.collect(
                    dom.iter()
                        .zip(idx)
                        .zip(&parts)
                        .map(|((k, &i), s)| (k.clone(), s[i].clone())),
                )?;
                fun_sorted(kv, Dom::of(d), budget)
            })
        }
        // `SubsetValue` walks the subsets of its base's normalized `toSetEnum`
        Lazy::Subset(s) if s.is_set() => {
            let base = Value::Set(normalized(s, budget)?);
            Value::Lazy(LazySet::new(Lazy::Subset(base))).members_for_enum(budget)
        }
        // TLC walks the set it holds, not the interpreter's listing of it
        Lazy::Held(_, held) => walked(held),
        // `SetCapValue$Enumerator` walks the first enumerable side, keeping each entry the
        // other holds
        Lazy::Cap(a, b) if !is_unlisted(l) => {
            let (small, other) = if tlc_enumerable(a) || !tlc_enumerable(b) {
                (a, b)
            } else {
                (b, a)
            };
            kept(&walked(small)?, |x| member(x, other, budget), budget)
        }
        // `SetDiffValue$Enumerator` walks its left side, keeping each entry the right lacks
        Lazy::Diff(a, b) if tlc_enumerable(a) => kept(
            &walked(a)?,
            |x| member(x, b, budget).map(|inside| !inside),
            budget,
        ),
        _ => sets.members_for_enum(budget),
    }
}

/// The entries of `xs` that `keep` holds of, in order, with TLC's membership errors
pub(super) fn kept(
    xs: &Items<Value>,
    keep: impl Fn(&Value) -> R<bool>,
    budget: Budget<'_>,
) -> R<Items<Value>> {
    let mut out = Vec::new();
    for x in xs.iter() {
        budget.tick()?;
        if keep(x).map_err(budget.on_source(Fault::demote_module))? {
            budget.push(&mut out, x.clone())?;
        }
    }
    budget.items(out)
}

/// Advances a mixed-radix counter in place (last digit fastest), returning `false` on overflow
pub(super) fn step_odometer(idx: &mut [usize], bound: impl Fn(usize) -> usize) -> bool {
    for j in (0..idx.len()).rev() {
        idx[j] += 1;
        if idx[j] < bound(j) {
            return true;
        }
        idx[j] = 0;
    }
    false
}

/// Every combination of one entry from each of `parts`, built by `build` from the entries'
/// indices, the last part changing fastest as TLC's product enumerators step
fn odometer(
    parts: &[Items<Value>],
    budget: Budget<'_>,
    mut build: impl FnMut(&[usize]) -> R<Value>,
) -> R<Items<Value>> {
    if parts.iter().any(|p| p.is_empty()) {
        return Ok(no_values());
    }
    let total = parts
        .iter()
        .try_fold(1u64, |n, p| n.checked_mul(p.len() as u64));
    let total = match total {
        Some(n) if n <= LIST_LIMIT => n,
        _ => {
            return Err(Fault::unsupported(
                "listing a product of more members than the interpreter lists",
            ));
        }
    };
    let mut out = budget.vec(total as usize)?;
    let mut idx = budget.collect(std::iter::repeat_n(0usize, parts.len()))?;
    loop {
        budget.tick()?;
        out.push(build(&idx)?);
        if !step_odometer(&mut idx, |j| parts[j].len()) {
            return budget.items(out);
        }
    }
}

/// Whether TLC finds one of `factors` empty before it walks any, testing them in turn
pub(super) fn first_empty<'a>(
    factors: impl Iterator<Item = &'a Value>,
    budget: Budget<'_>,
) -> R<bool> {
    for s in factors {
        if tlc_is_empty(s, budget)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether TLC's `elements()` walks `v` in its sorted listing's order: a set enumeration
/// (which it normalizes to walk), an interval, `SUBSET S` (`elementsNormalized`), and a set
/// whose walk the interpreter met sorted or holds the one TLC built
pub(super) fn walks_sorted(v: &Value) -> bool {
    match v {
        Value::Set(_) => true,
        Value::Lazy(l) => match &**l {
            Lazy::Interval(..)
            | Lazy::Subset(_)
            | Lazy::Unreduced(_, Walk::Sorted, _)
            // written out of order, and still normalized before it is walked
            | Lazy::Unreduced(_, Walk::Elements, Origin::Enum) => true,
            Lazy::Cup(..) | Lazy::Union(_) => l.union_listing().is_some_and(Listed::known),
            Lazy::Held(_, held) => walks_sorted(held),
            _ => false,
        },
        _ => false,
    }
}
