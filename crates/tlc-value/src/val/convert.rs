//! Turning a value into the form TLC keeps: listing a set, building a function, normalizing

use crate::order::Order;
use warpspec_sema::Atom;
use warpspec_value::error::Fault;
use warpspec_value::error::R;
use warpspec_value::kind::LIST_LIMIT;
use warpspec_value::kind::value_vec_limit;

use super::budget::Budget;
use super::classify::{
    definitely_non_enumerable, is_empty, is_unlisted, tlc_enumerable, unlisted_error,
};
use super::identity::interval_len;
use super::items::{Items, no_values};
use super::iterate::{check_enumerator_init, first_empty, step_odometer, steps_cannot_fail, walk};
use super::lazy::{Lazy, LazySet, Origin, Walk};
use super::member::{member, walkable};
use super::receiver::Raised;
use super::report::{contains_failed_filter, filter_failure};
use super::size::{SetCount, lazy_count, lazy_len, listing_size, set_count, tlc_is_empty};
use super::{Dom, RecordForm, Value};

/// Which elements of the left interval to retain in [`narrow_interval_pair`]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IntervalNarrow {
    /// Keep elements inside the right interval (`\cap`)
    Inside,
    /// Keep elements outside the right interval (`\`)
    Outside,
}

/// The sorted elements of `(a..b) \cap (c..d)` or `(a..b) \ (c..d)`, computed from interval
/// endpoints in O(1) before materializing only the retained elements under `budget`
pub fn narrow_interval_pair(
    (a, b): (i64, i64),
    (c, d): (i64, i64),
    mode: IntervalNarrow,
    check_bound: bool,
    budget: Budget<'_>,
) -> R<Vec<Value>> {
    let mut ranges: [(i64, i64); 2] = [(0, -1); 2];
    let mut len = 0usize;
    if a <= b {
        match mode {
            IntervalNarrow::Inside => {
                if c <= d {
                    let lo = a.max(c);
                    let hi = b.min(d);
                    if lo <= hi {
                        ranges[0] = (lo, hi);
                        len = 1;
                    }
                }
            }
            IntervalNarrow::Outside => {
                if c > d || d < a || c > b {
                    ranges[0] = (a, b);
                    len = 1;
                } else {
                    if c > a {
                        ranges[len] = (a, c - 1);
                        len += 1;
                    }
                    if d < b {
                        ranges[len] = (d + 1, b);
                        len += 1;
                    }
                }
            }
        }
    }
    let total: u128 = ranges[..len]
        .iter()
        .map(|&(lo, hi)| u128::from(hi.abs_diff(lo)) + 1)
        .sum();
    if check_bound && total > 0 {
        budget.check_set_size(total.min(u64::MAX as u128) as u64)?;
    }
    let mut kept = Vec::new();
    for &(lo, hi) in &ranges[..len] {
        for x in lo..=hi {
            budget.tick()?;
            budget.push(&mut kept, Value::Int(x))?;
            if check_bound {
                budget.check_set_size(kept.len() as u64)?;
            }
        }
    }
    Ok(kept)
}

impl Value {
    /// The members of a set, listed under `budget` as `toSetEnum` does: it enforces TLC's
    /// `ValueVec` set bound and leaves a fault to whichever operation called it
    pub fn members(&self, budget: Budget<'_>) -> R<Items<Value>> {
        self.members_inner(budget, Listing::Normalized)
    }

    /// [`Value::members`] where TLC is known to call `toSetEnum`, which asks an interval or a
    /// `SUBSET` its `size()` to allocate an array for it. Any other set grows its list
    pub fn set_enum(&self, budget: Budget<'_>) -> R<Items<Value>> {
        self.listed_by_size(self.members(budget), budget)
    }

    /// `listed`, this set's members, or the error TLC's `toSetEnum` raises asking the size of
    /// an interval or a `SUBSET` the interpreter refused to list
    fn listed_by_size(&self, listed: R<Items<Value>>, budget: Budget<'_>) -> R<Items<Value>> {
        // only a set past the interpreter's own limit can be past TLC's
        if let (Err(Fault::Unsupported(_)), Value::Lazy(l)) = (&listed, self)
            && let Lazy::Interval(..) | Lazy::Subset(_) = &**l
        {
            listing_size(self, budget)?;
        }
        listed
    }

    /// [`Value::set_enum`] for an operand of the operation a receiver is running
    pub(super) fn to_set_enum(&self, budget: Budget<'_>) -> Raised<Items<Value>> {
        Ok(self.set_enum(budget)?)
    }

    /// The members of a set for lazy iteration (`.elements()` in TLC), which does not grow a
    /// `ValueVec` and therefore does not trigger `-maxSetSize`
    pub fn members_for_enum(&self, budget: Budget<'_>) -> R<Items<Value>> {
        self.members_inner(budget, Listing::Elements)
    }

    fn members_inner(&self, budget: Budget<'_>, listing: Listing) -> R<Items<Value>> {
        match self {
            Value::Set(xs) => Ok(xs.clone()),
            Value::Lazy(l) => match listing.list(l, budget)? {
                Value::Set(xs) => Ok(xs),
                _ => unreachable!("a lazy set lists to a set"),
            },
            v => Err(Fault::eval(format!(
                "Attempted to enumerate {} {}, which is not a set",
                v.describe(),
                v
            ))),
        }
    }
}

impl Value {
    /// The value as TLC keeps it in a state or inside another value: an interval as it is,
    /// which TLC prints as written (`1..2`), and any other lazy set listed
    pub fn normalized(mut self, budget: Budget<'_>) -> R<Value> {
        normalize_in_place(&mut self, budget)?;
        Ok(self)
    }
}

/// A function's canonical form from its graph sorted by key, keys distinct, its domain in
/// form `dom`, which is kept as an interval only when the keys are consecutive integers. TLC
/// holds it sorted, or unbuilt where `dom` says so
pub fn fun_sorted(kv: Vec<(Value, Value)>, dom: Dom, budget: Budget<'_>) -> R<Value> {
    fun_in_order(kv, dom, Order::Sorted, budget)
}

/// [`fun_sorted`] of a graph TLC holds in `order`
pub(crate) fn fun_in_order(
    kv: Vec<(Value, Value)>,
    dom: Dom,
    order: Order,
    budget: Budget<'_>,
) -> R<Value> {
    // an empty function keeps the form it was built in, as `DOMAIN` gives TLC's: the
    // interval it was built on, the empty set it lists, or the set it holds unbuilt
    if kv.is_empty() {
        return Ok(Value::Seq(no_values(), dom));
    }
    let consecutive_from = |lo: i64| {
        kv.iter()
            .enumerate()
            .all(|(i, (k, _))| matches!(k, Value::Int(n) if Some(*n) == lo.checked_add(i as i64)))
    };
    // the canonical form copies the graph once more
    let n = kv.len();
    if consecutive_from(1) {
        return Ok(Value::Seq(
            budget
                .entries_from(n, kv.into_iter().map(|(_, v)| v), order)?
                .noting_misread(),
            dom,
        ));
    }
    if kv.iter().all(|(k, _)| matches!(k, Value::Str(_))) {
        // a function on strings keeps its unbuilt domain in its order, as it has no `Dom`
        let order = match (dom, order) {
            (Dom::Unbuilt, Order::Sorted) => Order::Unbuilt,
            (_, order) => order,
        };
        let fields = budget.entries_from(
            n,
            kv.into_iter().map(|(k, v)| match k {
                Value::Str(a) => (a, v),
                _ => unreachable!("every key is a string"),
            }),
            order,
        )?;
        return Ok(Value::Rec(fields.noting_misread(), RecordForm::Function));
    }
    let dom = match (dom, &kv[0].0) {
        (Dom::Interval, Value::Int(lo)) if consecutive_from(*lo) => Dom::Interval,
        (Dom::Unbuilt, _) => Dom::Unbuilt,
        _ => Dom::Listed,
    };
    Ok(Value::Fun(budget.entries(kv, order)?.noting_misread(), dom))
}

/// `v` as TLC keeps it inside a value or a state: see [`Value::normalized`]. An interval is
/// kept by its ends, whatever its size, which only its fingerprint asks. Any other lazy set is
/// listed into a [`Lazy::Held`] that keeps the set TLC holds. TLC keeps
/// the set unlisted there and lists it only when it must (to compare, print or fingerprint
/// it), so an error listing it here, such as passing `-maxSetSize`, is one TLC raises later
/// or never: the set stays as it was built, and whatever lists it later raises the error
pub(super) fn normalize_in_place(v: &mut Value, budget: Budget<'_>) -> R<()> {
    let Value::Lazy(l) = v else {
        return Ok(());
    };
    match &**l {
        Lazy::Any | Lazy::Interval(..) => return Ok(()),
        // TLC holds an unsorted set enumeration or a lazy SetPredValue inside a value without
        // forcing it: SetEnumValue sorts only when listed/deepNormalized, and SetPredValue's
        // deepNormalize only normalizes its base set
        Lazy::Held(..) | Lazy::Unreduced(_, _, Origin::Enum) => return Ok(()),
        // Keep infinite, non-enumerable, and opaque lazy sets lazy inside containers until
        // fingerprint time, matching TLC's lazy value representation
        Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) | Lazy::Filter(_) | Lazy::Diff(..) => {
            return Ok(());
        }
        Lazy::Union(s) if is_unlisted(l) || filter_failure(s).is_some() => return Ok(()),
        Lazy::FailedFilter(base, passed, err) => {
            let mut b = base.clone();
            normalize_in_place(&mut b, budget)?;
            let passed = passed.clone();
            let err = err.clone();
            *v = Value::Lazy(l.normalized(Lazy::FailedFilter(b, passed, err)));
            return Ok(());
        }
        _ if is_unlisted(l) => return Ok(()),
        _ => {}
    }
    if !matches!(&**l, Lazy::Unreduced(..) | Lazy::Cup(..) | Lazy::Union(_)) {
        match lazy_len(l, budget) {
            Ok(Some(n)) if n > LIST_LIMIT => return Ok(()),
            Ok(None) => return Ok(()),
            Ok(Some(_)) => {}
            Err(_) => {}
        }
    }
    let listed = match materialize(l, budget) {
        Ok(v) => v,
        // Keep huge finite `UNION` sets and lazy products or record sets whose repeat walk
        // passes `-maxSetSize` lazy inside containers until forced or fingerprinted
        Err(Fault::Unsupported(_))
            if matches!(&**l, Lazy::Union(_) | Lazy::Product(_) | Lazy::RecSet(_)) =>
        {
            return Ok(());
        }
        // TLC keeps the set unlisted here, so the error belongs to whatever lists it later (a
        // comparison, a count, a fingerprint), or to nothing: keep it as it was built
        Err(
            Fault::Eval(_)
            | Fault::Method(_)
            | Fault::Sourced(_)
            | Fault::Undefined(_)
            | Fault::Module(_)
            | Fault::Arithmetic(..)
            | Fault::EmptySequence(_)
            | Fault::Overflow(_)
            | Fault::Assert(_)
            | Fault::MaybeEval(_),
        ) => return Ok(()),
        Err(u) => return Err(u),
    };
    let Value::Set(xs) = listed else {
        unreachable!("a lazy set lists to a set")
    };
    let held = Value::Lazy(l.clone());
    *v = Value::Lazy(l.normalized(Lazy::Held(xs, held)));
    Ok(())
}

/// The `i`th subset of `base`, a listed set, in TLC's order on sets: by size, then by members in
/// order, so `SUBSET S` is walked without listing it
pub fn subset_at(base: &[Value], mut i: u128) -> Value {
    let n = base.len();
    // `count * by / of`, exact for the counts of any rank a walk reaches: one that saturates
    // stays far above it
    let scaled = |count: u128, by: usize, of: usize| count.saturating_mul(by as u128) / of as u128;
    // the subsets of `left` members, C(n, left) of them, which hold the `i`th
    let mut left = 0;
    let mut subsets = 1;
    while i >= subsets {
        i -= subsets;
        subsets = scaled(subsets, n - left, left + 1);
        left += 1;
    }
    let mut out = Vec::with_capacity(left);
    let mut at = 0;
    while left > 1 {
        // those that hold the member at `at` come before those that do not
        let with = scaled(subsets, left, n - at);
        if i < with {
            out.push(base[at].clone());
            subsets = with;
            left -= 1;
        } else {
            i -= with;
            subsets -= with;
        }
        at += 1;
    }
    if left == 1 {
        out.push(base[at + i as usize].clone());
    }
    Value::set_sorted(Items::small(out))
}

const UNION_UNLISTABLE: &str =
    "Attempted to enumerate UNION(s), but some element of s is nonenumerable.";

/// A lazy set listed under `budget` (enforcing TLC's `ValueVec` set bound), or Unsupported
/// when it is infinite or too large
pub fn materialize(set: &LazySet, budget: Budget<'_>) -> R<Value> {
    materialize_inner(set, budget, true)
}

#[derive(Clone, Copy)]
pub(crate) enum Listing {
    /// `elements`, which grows no `ValueVec`
    Elements,
    /// `toSetEnum`, called from outside the set's own operations
    Normalized,
    /// `toSetEnum` inside the set's own operation, such as `fingerPrint`
    ValueOperation,
}

impl Listing {
    pub(crate) fn list(self, l: &LazySet, budget: Budget<'_>) -> R<Value> {
        // SetEnumValue.elements normalizes inside its own handler. In
        // particular UNION must open its outer enumeration before walking it
        if let Lazy::Unreduced(xs, Walk::Elements, Origin::Enum) = &**l {
            return l
                .normalize_literal(xs, budget)
                .map(Value::Set)
                .map_err(|f| l.caught(f, budget));
        }
        let listed = match self {
            Self::Elements => materialize_inner(l, budget, false),
            Self::Normalized => materialize_inner(l, budget, true),
            Self::ValueOperation => l.receive(budget, || Ok(materialize_inner(l, budget, true)?)),
        }?;
        l.list_permutations(budget);
        Ok(listed)
    }
}

/// Refuses to list a product or set of records `what` of the factors `factors` where a factor
/// TLC walks with repeats (an unbuilt union, intersection, difference or filter) takes the walk
/// past the growing vector's bound though the distinct members fit: TLC's own listing of it
/// then meets its set-size error where it classifies the error by the phase that lists the
/// product (exit 255 once a state holds it), which the interpreter does not follow
fn product_repeats<'a>(
    factors: impl Iterator<Item = &'a Value>,
    what: &str,
    budget: Budget<'_>,
) -> R<()> {
    let mut raw: u128 = 1;
    let mut distinct: u128 = 1;
    for s in factors {
        let walked = walk(s, budget)?.len() as u128;
        let listed = s.members_for_enum(budget)?.len() as u128;
        raw = raw.saturating_mul(walked);
        distinct = distinct.saturating_mul(listed);
    }
    let cap = u128::from(value_vec_limit(budget.max_set_size));
    if raw != distinct && raw > cap {
        return Err(Fault::unsupported(format!(
            "listing {what} whose factors TLC walks with repeats past -maxSetSize, an error TLC \
             classifies by the phase that lists it"
        )));
    }
    Ok(())
}

/// Raises the size error of TLC's growing `ValueVec` for a set of `n` members that `set` lists
/// one by one. Opening the enumerator comes first in `toSetEnum()`, with its own errors
fn check_growing_list(set: &LazySet, n: u64, budget: Budget<'_>) -> R<()> {
    if n > value_vec_limit(budget.max_set_size) {
        check_enumerator_init(&Value::Lazy(set.clone()), budget)?;
    }
    budget.check_set_size(n)
}

/// Checks whether walking `set` alone adds enough elements to exceed `-maxSetSize` after
/// `already` entries, when `set` is known to yield all its elements without raising an error
fn check_added_bound(already: u64, set: &Value, budget: Budget<'_>) -> R<()> {
    if !steps_cannot_fail(set, budget)? {
        return Ok(());
    }
    match set_count(set, budget)? {
        SetCount::Exact(n) => budget.check_set_size(already.saturating_add(n)),
        SetCount::OverU64 => budget.check_set_size(u64::MAX),
        SetCount::Unknown => Ok(()),
    }
}

pub(super) fn materialize_inner(set: &LazySet, budget: Budget<'_>, check_bound: bool) -> R<Value> {
    let l: &Lazy = set;
    // `elements()` catches what making its enumerator raises
    let unlistable = |why: String| set.caught(Fault::eval(why), budget);
    if matches!(l, Lazy::Any) {
        return Err(Fault::eval("cannot enumerate ANY"));
    }
    if let Lazy::Held(xs, _) = l {
        return Ok(Value::Set(xs.clone()));
    }
    if let Lazy::Filter(id) = l {
        return budget.lazy_eval()?.filter_materialize(*id);
    }
    if let Lazy::FailedFilter(_, _, err) = l {
        return Err(err.raise(budget));
    }
    if let Lazy::Cap(a, b) = l {
        if !a.is_set() || !b.is_set() {
            let _ = a.members_for_enum(budget)?;
            let _ = b.members_for_enum(budget)?;
        }
        if is_unlisted(l) {
            let mut s = String::new();
            l.write_unlisted(&mut s);
            let target = if tlc_enumerable(a) {
                Some(a)
            } else if tlc_enumerable(b) {
                Some(b)
            } else {
                None
            };
            if target.is_none_or(|t| definitely_non_enumerable(t, budget).unwrap_or(false)) {
                return Err(unlistable(format!(
                    "Attempted to enumerate the non-enumerable set {s}"
                )));
            }
            return Err(Fault::unsupported(format!(
                "listing the non-enumerable or very large set {s}"
            )));
        }
        if let (Value::Lazy(lhs), Value::Lazy(rhs)) = (a, b)
            && let (Lazy::Interval(a_lo, a_hi), Lazy::Interval(b_lo, b_hi)) = (&**lhs, &**rhs)
        {
            let out = narrow_interval_pair(
                (*a_lo, *a_hi),
                (*b_lo, *b_hi),
                IntervalNarrow::Inside,
                check_bound,
                budget,
            )?;
            return Ok(Value::set_sorted(budget.items(out)?));
        }
        let (small, other) = if tlc_enumerable(a) || !tlc_enumerable(b) {
            (a, b)
        } else {
            (b, a)
        };
        if contains_failed_filter(small) {
            return Err(Fault::maybe_eval(format!(
                "listing {a} \\cap {b}, which walks a lazy filtered set whose predicate fails"
            )));
        }
        // SetCapValue.toSetEnum walks one side's elements(), repeats included
        let ms = walk(small, budget)?;
        let mut out = Vec::new();
        for x in ms.iter() {
            budget.tick()?;
            if member(x, other, budget).map_err(budget.on_source(Fault::demote_module))? {
                budget.push(&mut out, x.clone())?;
                if check_bound {
                    budget.check_set_size(out.len() as u64)?;
                }
            }
        }
        return Value::set_unsized(out, budget, check_bound);
    }
    if let Lazy::Diff(a, b) = l {
        if !a.is_set() || !b.is_set() {
            let _ = a.members_for_enum(budget)?;
            let _ = b.members_for_enum(budget)?;
        }
        if is_unlisted(l) {
            let mut s = String::new();
            l.write_unlisted(&mut s);
            if definitely_non_enumerable(a, budget).unwrap_or(false) {
                return Err(unlistable(format!(
                    "Attempted to enumerate the non-enumerable set {s}"
                )));
            }
            return Err(Fault::unsupported(format!(
                "listing the non-enumerable or very large set {s}"
            )));
        }
        if contains_failed_filter(a) {
            return Err(Fault::maybe_eval(format!(
                "listing {a} \\ {b}, which contains a lazy filtered set whose predicate fails"
            )));
        }
        if let (Value::Lazy(lhs), Value::Lazy(rhs)) = (a, b)
            && let (Lazy::Interval(a_lo, a_hi), Lazy::Interval(b_lo, b_hi)) = (&**lhs, &**rhs)
        {
            let out = narrow_interval_pair(
                (*a_lo, *a_hi),
                (*b_lo, *b_hi),
                IntervalNarrow::Outside,
                check_bound,
                budget,
            )?;
            return Ok(Value::set_sorted(budget.items(out)?));
        }
        let ms = walk(a, budget)?;
        let mut out = Vec::new();
        for x in ms.iter() {
            budget.tick()?;
            if !member(x, b, budget).map_err(budget.on_source(Fault::demote_module))? {
                budget.push(&mut out, x.clone())?;
                if check_bound {
                    budget.check_set_size(out.len() as u64)?;
                }
            }
        }
        return Value::set_unsized(out, budget, check_bound);
    }
    if let Lazy::Unreduced(xs, walk, origin) = l {
        // TLC's toSetEnum lists each member its walk meets into a ValueVec, which
        // -maxSetSize bounds, then sorts them; a set enumeration is its own listing, which
        // it sorts in place
        if check_bound && !matches!(origin, Origin::Enum) {
            budget.check_set_size(xs.len() as u64)?;
        }
        return match walk {
            Walk::Sorted => Ok(Value::Set(xs.clone())),
            Walk::Elements => Value::set_unsized(
                budget.vec_of(xs)?,
                budget,
                check_bound || matches!(origin, Origin::Enum),
            ),
        };
    }
    if let Lazy::Cup(a, b, _) = l {
        if !a.is_set() || !b.is_set() {
            // TLC's SetCupValue.Enumerator fails when either side is not enumerable
            let _ = a.members_for_enum(budget)?;
            let _ = b.members_for_enum(budget)?;
        }
        if is_unlisted(l) {
            let mut s = String::new();
            l.write_unlisted(&mut s);
            let error = unlistable(format!("Attempted to enumerate the non-enumerable set {s}"));
            return Err(unlisted_error(&Value::Lazy(set.clone()), error, budget));
        }
        // SetCupValue.toSetEnum opens both enumerators, then adds every entry each side's
        // walk meets (nested union repeats included) into a -maxSetSize-bounded ValueVec
        if check_bound {
            check_enumerator_init(a, budget)?;
            check_enumerator_init(b, budget)?;
            check_added_bound(0, a, budget)?;
        }
        let ma = walk(a, budget)?;
        if check_bound {
            budget.check_set_size(ma.len() as u64)?;
            check_added_bound(ma.len() as u64, b, budget)?;
        }
        let mb = walk(b, budget)?;
        let total = (ma.len() as u64).saturating_add(mb.len() as u64);
        if check_bound {
            budget.check_set_size(total)?;
        }
        if total > LIST_LIMIT {
            return Err(Fault::unsupported(format!(
                "listing a set of {total} members, more than the interpreter lists"
            )));
        }
        let mut xs = budget.vec(total as usize)?;
        for x in ma.iter() {
            budget.tick()?;
            xs.push(x.clone());
        }
        for x in mb.iter() {
            budget.tick()?;
            xs.push(x.clone());
        }
        return Value::set_unsized(xs, budget, check_bound);
    }
    if let Lazy::Union(s) = l {
        if !walkable(s) {
            return Err(unlistable(format!(
                "Attempted to enumerate the non-enumerable set UNION {s}"
            )));
        }
        // `UNION (SUBSET B)` walks `|B| * 2^(|B| - 1)` raw entries into ValueVec without needing
        // to materialize all 2^|B| subsets when that count already exceeds `-maxSetSize`
        if check_bound
            && let Value::Lazy(sl) = s
            && let Lazy::Subset(base) = &**sl
            && steps_cannot_fail(base, budget)?
        {
            let base_items = base.members(budget).map_err(|f| sl.caught(f, budget))?;
            let k = base_items.len() as u64;
            let raw = if k == 0 {
                0u128
            } else if k >= 64 {
                u128::MAX
            } else {
                u128::from(k).saturating_mul(1u128 << (k - 1))
            };
            budget.check_set_size(raw.min(u64::MAX as u128) as u64)?;
        }
        let ms = walk(s, budget)?;
        let mut xs = Vec::new();
        for (at, m) in ms.iter().enumerate() {
            budget.tick()?;
            if !walkable(m) {
                // the enumerator opens the first member as it is made, and any other as it steps
                return Err(match at {
                    0 => unlistable(UNION_UNLISTABLE.into()),
                    _ => Fault::eval(UNION_UNLISTABLE),
                });
            }
            if check_bound {
                check_enumerator_init(m, budget)?;
                check_added_bound(xs.len() as u64, m, budget)?;
            }
            let mm = walk(m, budget)?;
            let next_total = (xs.len() as u64).saturating_add(mm.len() as u64);
            if check_bound {
                budget.check_set_size(next_total)?;
            }
            if next_total > LIST_LIMIT {
                return Err(Fault::unsupported(format!(
                    "listing a set of {next_total} members, more than the interpreter lists"
                )));
            }
            for x in mm.iter() {
                budget.tick()?;
                budget.push(&mut xs, x.clone())?;
            }
        }
        return Value::set_unsized(xs, budget, check_bound);
    }
    // SetOfFcnsValue.elements tests the domain before asking for any range
    // information, including the estimate used for the allocation bound
    if let Lazy::FunSet(d, r) = l {
        if tlc_is_empty(d, budget)? {
            return Value::set_unsized(
                vec![fun_sorted(Vec::new(), Dom::of(d), budget)?],
                budget,
                check_bound,
            );
        }
        if tlc_is_empty(r, budget)? {
            return Ok(Value::empty_set());
        }
    }
    if let Lazy::Product(factors) = l
        && first_empty(factors.iter(), budget)?
    {
        return Ok(Value::empty_set());
    }
    match lazy_count(set, budget)? {
        SetCount::Exact(n) => {
            // TLC's IntervalValue.toSetEnum and SubsetValue.toSetEnum pre-allocate their
            // exact size, bypassing ValueVec.ensureCapacity and therefore -maxSetSize
            if check_bound && !matches!(l, Lazy::Interval(..) | Lazy::Subset(_) | Lazy::Perms(_)) {
                check_growing_list(set, n, budget)?;
            }
            if n > LIST_LIMIT {
                return Err(Fault::unsupported(format!(
                    "listing a set of {n} members, more than the interpreter lists"
                )));
            }
        }
        SetCount::OverU64 => {
            if check_bound && !matches!(l, Lazy::Interval(..) | Lazy::Subset(_) | Lazy::Perms(_)) {
                check_growing_list(set, u64::MAX, budget)?;
            }
            let mut s = String::new();
            l.write_unlisted(&mut s);
            return Err(Fault::unsupported(format!(
                "listing the non-enumerable or very large set {s}"
            )));
        }
        SetCount::Unknown => {
            // written unlisted, as writing it listed would list it again
            let mut s = String::new();
            l.write_unlisted(&mut s);
            if matches!(l, Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_)) {
                return Err(Fault::eval(format!(
                    "TLC encountered the non-enumerable set {s}"
                )));
            }
            if let Lazy::Diff(a, _) = l
                && filter_failure(a).is_some()
            {
                return Err(Fault::maybe_eval(format!(
                    "listing {s}, whose left side is a lazy filtered set whose predicate fails"
                )));
            }
            if is_unlisted(l) {
                let error =
                    unlistable(format!("Attempted to enumerate the non-enumerable set {s}"));
                return Err(unlisted_error(&Value::Lazy(set.clone()), error, budget));
            }
            return Err(Fault::unsupported(format!(
                "listing the non-enumerable or very large set {s}"
            )));
        }
    }
    match l {
        Lazy::Perms(base) => crate::stdlib::permutations(base, false, budget),
        Lazy::Interval(a, b) => {
            let mut out = budget.vec(interval_len(*a, *b) as usize)?;
            for i in *a..=*b {
                budget.tick()?;
                out.push(Value::Int(i));
            }
            Ok(Value::Set(budget.items(out)?))
        }
        Lazy::Subset(s) => {
            // `SubsetValue.size` and `elementsNormalized` list the base with `toSetEnum`
            let base = if check_bound {
                s.members(budget)?
            } else {
                s.members_for_enum(budget)?
            };
            let n = 1u64 << base.len();
            let mut out = budget.vec(n as usize)?;
            for i in 0..n {
                budget.tick()?;
                out.push(subset_at(&base, u128::from(i)));
            }
            Ok(Value::Set(budget.items(out)?))
        }
        Lazy::FunSet(d, r) => {
            // `SetOfFcnsValue$Enumerator` lists the domain with `toSetEnum` and walks the range's
            // elements(), repeats included, once per key
            let dom = if check_bound {
                d.members(budget)?
            } else {
                d.members_for_enum(budget)?
            };
            let rng = walk(r, budget)?;
            let mut out = Vec::new();
            let mut idx = budget.collect(std::iter::repeat_n(0usize, dom.len()))?;
            loop {
                budget.tick()?;
                let kv = budget.collect(
                    dom.iter()
                        .zip(&idx)
                        .map(|(k, &i)| (k.clone(), rng[i].clone())),
                )?;
                // TLC builds each function on the domain as the set of functions holds it
                budget.push(&mut out, fun_sorted(kv, Dom::of(d), budget)?)?;
                // `toSetEnum` adds each function the walk meets to its growing vector
                if check_bound {
                    budget.check_set_size(out.len() as u64)?;
                }
                // the last key changes fastest
                if !step_odometer(&mut idx, |_| rng.len()) {
                    return Value::set_unsized(out, budget, check_bound);
                }
            }
        }
        Lazy::RecSet(fs) => {
            if fs.iter().any(|(_, s)| is_empty(s)) {
                let mut ordered: Vec<&(Atom, Value)> = fs.iter().collect();
                ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
                for (_, s) in ordered {
                    if tlc_is_empty(s, budget)? {
                        return Ok(Value::empty_set());
                    }
                }
            }
            if check_bound {
                product_repeats(fs.iter().map(|(_, s)| s), "a set of records", budget)?;
            }
            let mut sets: Vec<Items<Value>> = Vec::with_capacity(fs.len());
            for (_, s) in fs {
                let m = s.members_for_enum(budget)?;
                if m.is_empty() {
                    return Ok(Value::empty_set());
                }
                sets.push(m);
            }
            let mut out = Vec::new();
            let mut idx = vec![0usize; fs.len()];
            loop {
                budget.tick()?;
                let mut rec = budget.collect(
                    fs.iter()
                        .zip(&idx)
                        .zip(&sets)
                        .map(|(((a, _), &i), s)| (a.clone(), s[i].clone())),
                )?;
                rec.sort_by(|a, b| a.0.cmp(&b.0));
                budget.push(&mut out, Value::Rec(budget.items(rec)?, RecordForm::Record))?;
                if !step_odometer(&mut idx, |j| sets[j].len()) {
                    return Value::set_unsized(out, budget, check_bound);
                }
            }
        }
        Lazy::Product(ss) => {
            if check_bound {
                product_repeats(ss.iter(), "a Cartesian product", budget)?;
            }
            let mut sets: Vec<Items<Value>> = Vec::with_capacity(ss.len());
            for s in ss {
                let m = s.members_for_enum(budget)?;
                if m.is_empty() {
                    return Ok(Value::empty_set());
                }
                sets.push(m);
            }
            let mut out = Vec::new();
            let mut idx = vec![0usize; ss.len()];
            loop {
                budget.tick()?;
                let tuple = Value::tuple(
                    budget
                        .items_from(idx.len(), idx.iter().zip(&sets).map(|(&i, s)| s[i].clone()))?,
                );
                budget.push(&mut out, tuple)?;
                if !step_odometer(&mut idx, |j| sets[j].len()) {
                    return Value::set_unsized(out, budget, check_bound);
                }
            }
        }
        Lazy::Nat
        | Lazy::Int
        | Lazy::Strings
        | Lazy::Seq(_)
        | Lazy::Cup(..)
        | Lazy::Cap(..)
        | Lazy::Diff(..)
        | Lazy::Union(_)
        | Lazy::Filter(_) => {
            unreachable!("lazy_len counts no unlisted set")
        }
        Lazy::Any | Lazy::Unreduced(..) | Lazy::Held(..) | Lazy::FailedFilter(..) => {
            unreachable!("ANY, unreduced, held and failed-filter sets are handled above")
        }
    }
}

/// The members of the set `v` as TLC's `toSetEnum().normalize()` lists them: walked, then
/// sorted, a comparison that fails being TLC's error
pub(super) fn normalized(v: &Value, budget: Budget<'_>) -> R<Items<Value>> {
    match v {
        Value::Set(xs) => Ok(xs.clone()),
        Value::Lazy(l) => {
            let walked = walk(v, budget)?;
            if lists_into_vector(l) {
                budget.check_set_size(walked.len() as u64)?;
            }
            match Value::set_unsized(budget.vec_of(&walked)?, budget, true)? {
                Value::Set(xs) => Ok(xs),
                _ => unreachable!("a set lists to a set"),
            }
        }
        _ => v.members_for_enum(budget),
    }
}

/// Whether TLC's `toSetEnum()` of a set held as `l` grows a vector that `-maxSetSize`
/// bounds: every set but an interval and a powerset, which size it first, a permutation set
/// and a set enumeration, which is its own listing
fn lists_into_vector(l: &Lazy) -> bool {
    match l {
        Lazy::Interval(..) | Lazy::Subset(_) | Lazy::Perms(_) => false,
        Lazy::Unreduced(_, _, Origin::Enum) => false,
        Lazy::Held(_, Value::Lazy(held)) => lists_into_vector(held),
        Lazy::Held(..)
        | Lazy::Any
        | Lazy::Nat
        | Lazy::Int
        | Lazy::Strings
        | Lazy::Seq(_)
        | Lazy::FunSet(..)
        | Lazy::RecSet(_)
        | Lazy::Product(_)
        | Lazy::Cup(..)
        | Lazy::Cap(..)
        | Lazy::Diff(..)
        | Lazy::Union(_)
        | Lazy::Filter(_)
        | Lazy::Unreduced(..)
        | Lazy::FailedFilter(..) => true,
    }
}

/// `TLCEval(v)`'s conversion of the set `v` (`TLCEval.convert`), its `toSetEnum()`: a set TLC
/// holds lazily is walked into a set enumeration that keeps every entry the walk meets, in
/// order and unsorted, bounded by `-maxSetSize` as it grows, while `Nat`, `Int`, `STRING`
/// and `Seq(S)`, which TLC never lists, and a set enumeration stay as they are. Listing any
/// other infinite set is TLC's error. Where TLC caches the call (`tlcEvalConst`, `cached`)
/// it then runs `deepNormalize()` on the result, so a comparison that fails sorting it is
/// TLC's error there
pub fn to_set_enum(v: Value, cached: bool, budget: Budget<'_>) -> R<Value> {
    let Value::Lazy(l) = &v else {
        if cached {
            v.deep_normalize(budget)?;
        }
        return Ok(v);
    };
    match &**l {
        Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => return Ok(v),
        _ if is_unlisted(l) && definitely_non_enumerable(&v, budget)? => {
            return Err(Fault::eval(format!(
                "Attempted to enumerate the non-enumerable set {v} computing TLCEval"
            )));
        }
        Lazy::FailedFilter(_, _, err) => return Err(err.raise(budget)),
        // `SetEnumValue.toSetEnum` is the enumeration itself, unsorted, repeats and all
        Lazy::Unreduced(_, Walk::Elements, Origin::Enum) if !cached => return Ok(v),
        _ => {}
    }
    let walked = match walk(&v, budget) {
        // the vector of a set too large to walk passes `-maxSetSize` first
        Err(Fault::Unsupported(_)) if lists_into_vector(l) => v.members(budget),
        walked => v.listed_by_size(walked, budget),
    }?;
    if lists_into_vector(l) {
        budget.check_set_size(walked.len() as u64)?;
    }
    if !cached {
        // TLC normalizes the enumeration where something first walks or compares it, so a
        // walk that sorts as TLC sorts and repeats nothing is that sorted set; a walk whose
        // members do not compare, or that repeats one, keeps its entries as walked
        match Value::set_unsized(budget.vec_of(&walked)?, budget, true) {
            Ok(Value::Set(xs)) if xs.len() == walked.len() => return Ok(Value::Set(xs)),
            Ok(_) => {}
            Err(f) if f.is_refusal() => return Err(f),
            Err(_) => {}
        }
        return Value::enumeration(budget.vec_of(&walked)?, budget);
    }
    let out = budget.vec_of(&walked)?;
    // `deepNormalize()` normalizes each member before the enumeration itself
    for x in &out {
        x.deep_normalize(budget)?;
    }
    Value::set_unsized(out, budget, true)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ints(xs: &[i64]) -> Value {
        Value::set_sorted(Items::small(xs.iter().map(|&x| Value::Int(x)).collect()))
    }

    #[test]
    fn subsets_come_by_size_then_by_members() {
        let base: Vec<Value> = (0..4).map(Value::Int).collect();
        let want: [&[i64]; 16] = [
            &[],
            &[0],
            &[1],
            &[2],
            &[3],
            &[0, 1],
            &[0, 2],
            &[0, 3],
            &[1, 2],
            &[1, 3],
            &[2, 3],
            &[0, 1, 2],
            &[0, 1, 3],
            &[0, 2, 3],
            &[1, 2, 3],
            &[0, 1, 2, 3],
        ];
        for (i, xs) in want.into_iter().enumerate() {
            assert_eq!(subset_at(&base, i as u128), ints(xs), "subset {i}");
        }
        // 1 empty set, 360 singletons and 64,620 pairs come before the triples, the last of
        // which is followed by the first set of 4
        let base: Vec<Value> = (0..360).map(Value::Int).collect();
        let triples = 360 * 359 * 358 / 6;
        for (i, xs) in [
            (360, &[359][..]),
            (361, &[0, 1]),
            (64_980, &[358, 359]),
            (64_981, &[0, 1, 2]),
            (64_980 + triples, &[357, 358, 359]),
            (64_981 + triples, &[0, 1, 2, 3]),
        ] {
            assert_eq!(subset_at(&base, i), ints(xs), "subset {i}");
        }
    }

    #[test]
    fn narrow_interval_pair_handles_extreme_endpoints_and_bounds() {
        let b = Budget::outside_eval(warpspec_sema::IntegerPolicy::Math);
        let lo = i64::from(i32::MIN);
        let hi = i64::from(i32::MAX);
        assert_eq!(
            narrow_interval_pair((lo, hi), (lo + 1, hi - 1), IntervalNarrow::Outside, true, b)
                .unwrap(),
            vec![Value::Int(lo), Value::Int(hi)]
        );
        assert_eq!(
            narrow_interval_pair(
                (i64::MIN, i64::MAX),
                (i64::MIN + 1, i64::MAX - 1),
                IntervalNarrow::Outside,
                true,
                b,
            )
            .unwrap(),
            vec![Value::Int(i64::MIN), Value::Int(i64::MAX)]
        );
        assert!(
            narrow_interval_pair(
                (lo, lo + 1_000_005),
                (lo, lo + 1_000_005),
                IntervalNarrow::Outside,
                true,
                b,
            )
            .unwrap()
            .is_empty()
        );
        assert_eq!(
            narrow_interval_pair((1, 5), (3, 7), IntervalNarrow::Inside, true, b).unwrap(),
            vec![Value::Int(3), Value::Int(4), Value::Int(5)]
        );
        assert_eq!(
            narrow_interval_pair((1, 5), (3, 7), IntervalNarrow::Outside, true, b).unwrap(),
            vec![Value::Int(1), Value::Int(2)]
        );
        assert_eq!(
            narrow_interval_pair((1, 5), (10, 2), IntervalNarrow::Outside, true, b).unwrap(),
            vec![
                Value::Int(1),
                Value::Int(2),
                Value::Int(3),
                Value::Int(4),
                Value::Int(5)
            ]
        );
        assert!(
            narrow_interval_pair((5, 1), (1, 5), IntervalNarrow::Outside, true, b)
                .unwrap()
                .is_empty()
        );
        let mut tight = b;
        tight.max_set_size = 10;
        assert!(
            narrow_interval_pair((0, 100), (50, 60), IntervalNarrow::Outside, true, tight).is_err()
        );
        // matches naive enumeration for all small endpoint pairs
        let expected = |a: i64, b_end: i64, c: i64, d: i64, mode: IntervalNarrow| -> Vec<Value> {
            (a..=b_end)
                .filter(|&x| {
                    let inside = c <= d && c <= x && x <= d;
                    matches!(mode, IntervalNarrow::Inside) == inside
                })
                .map(Value::Int)
                .collect()
        };
        for a in -3..=3 {
            for b_end in -3..=3 {
                for c in -3..=3 {
                    for d in -3..=3 {
                        for mode in [IntervalNarrow::Inside, IntervalNarrow::Outside] {
                            let got =
                                narrow_interval_pair((a, b_end), (c, d), mode, false, b).unwrap();
                            assert_eq!(
                                got,
                                expected(a, b_end, c, d, mode),
                                "({a}..{b_end}) {mode:?} ({c}..{d})"
                            );
                        }
                    }
                }
            }
        }
    }
}
