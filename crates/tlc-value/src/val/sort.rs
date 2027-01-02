//! Sorting in TLC's order by comparisons that can fail

use std::cmp::Ordering;
use warpspec_value::error::Fault;
use warpspec_value::error::R;

use super::Value;
use super::budget::Budget;
use super::compare::{cmp, cmp_prepared, model_type};
use super::lazy::LazySet;

/// Whether `xs` is in TLC's order without repeats, false where TLC cannot compare two of them
pub fn strictly_sorted(xs: &[Value], budget: Budget<'_>) -> R<bool> {
    for w in xs.windows(2) {
        budget.tick()?;
        match cmp(&w[0], &w[1], budget) {
            Ok(Ordering::Less) => {}
            Ok(_) => return Ok(false),
            Err(f @ (Fault::EffectRequired | Fault::Unsupported(_))) => return Err(f),
            Err(_) => return Ok(false),
        }
    }
    Ok(true)
}

/// Sort and deduplicate in TLC order, preserving comparison order where observable
pub fn sort_dedup_with(xs: &mut Vec<Value>, budget: Budget<'_>) -> R<()> {
    // a forced listing may order model values even though a literal must
    // retain their written order for membership until this point
    if !xs.is_empty() && xs.iter().all(untyped_model) {
        try_sort_by(xs, budget, |x, y| Ok(x.cmp(y)))?;
        xs.dedup();
        return Ok(());
    }
    if sort_concrete(xs, budget)? {
        return Ok(());
    }
    // compareTo may force only its receiver. Both the midpoint and the first
    // equal comparison are observable, so a general sort followed by equals is unsafe
    let mut placed = 0;
    'incoming: for read in 0..xs.len() {
        let (mut lo, mut hi) = (0, placed);
        while lo < hi {
            budget.tick()?;
            let mid = lo + (hi - lo) / 2;
            match cmp(&xs[read], &xs[mid], budget)? {
                Ordering::Less => hi = mid,
                Ordering::Greater => lo = mid + 1,
                Ordering::Equal => continue 'incoming,
            }
        }
        // skipped duplicates occupy the gap between the prefix and the unread tail
        xs.swap(placed, read);
        xs[lo..=placed].rotate_right(1);
        placed += 1;
    }
    xs.truncate(placed);
    Ok(())
}

pub(crate) fn untyped_model(x: &Value) -> bool {
    matches!(x, Value::Model(m) if model_type(m).is_none())
}

/// A singleton operation on an already listed model set
pub enum ModelUpdate {
    /// Union creates an unnormalized enumeration even for a duplicate
    Add,
    /// Difference preserves the left operand's normalization
    Remove,
}

impl ModelUpdate {
    /// Apply a singleton update without allocating the right set when all
    /// members are untyped model values. Other operands need TLC dispatch
    pub fn apply(&self, set: &Value, x: &Value, b: Budget<'_>) -> R<Option<Value>> {
        let Value::Set(xs) = set else { return Ok(None) };
        if !untyped_model(x) {
            return Ok(None);
        }
        for v in xs.iter() {
            b.tick()?;
            if !untyped_model(v) {
                return Ok(None);
            }
        }
        let at = xs.binary_search(x);
        Ok(Some(match self {
            Self::Add => {
                let n = xs.len() + usize::from(at.is_err());
                b.check_set_size(n as u64)?;
                let written = if at.is_ok() {
                    xs.clone()
                } else {
                    b.items_from(n, xs.iter().cloned().chain(std::iter::once(x.clone())))?
                };
                // the prefix is sorted and distinct. A duplicate leaves it intact
                let position = match at {
                    Ok(_) => n - 1,
                    Err(slot) => slot,
                };
                Value::Lazy(LazySet::model_union(written, position))
            }
            Self::Remove => {
                let n = xs.len() - usize::from(at.is_ok());
                b.check_set_size(n as u64)?;
                match at {
                    Ok(i) => Value::set_sorted(
                        b.items_from(n, xs[..i].iter().chain(&xs[i + 1..]).cloned())?,
                    ),
                    Err(_) => set.clone(),
                }
            }
        }))
    }
}

// only concrete values with symmetric comparisons can be probed without
// publishing a listing or changing the receiver of a later membership check
pub(crate) fn concrete(v: &Value) -> bool {
    match v {
        Value::Int(_) | Value::Bool(_) | Value::Str(_) => true,
        Value::Model(m) => model_type(m).is_some(),
        Value::Lazy(_) | Value::LazyFun(_) | Value::Misread(_) => false,
        Value::Set(xs) => xs.iter().all(concrete),
        // a literal asks member.equals(probe), a listed set asks probe.compareTo(member)
        Value::Seq(..) | Value::Rec(..) | Value::Fun(..) => false,
    }
}

/// How values sort in TLC's order, found without moving them
pub(super) enum ConcreteOrder {
    /// Some value is not concrete, or two of them do not compare
    Incomparable,
    /// The values sort: by the stable permutation `order` (none where they are in order
    /// already), equal ones beside each other where `repeats`
    Sorted {
        order: Option<Vec<usize>>,
        repeats: bool,
    },
}

pub(super) fn concrete_order(xs: &[Value], budget: Budget<'_>) -> R<ConcreteOrder> {
    let b = budget.for_storage();
    let mut ordered = true;
    for (i, x) in xs.iter().enumerate() {
        b.tick()?;
        if !concrete(x) {
            return Ok(ConcreteOrder::Incomparable);
        }
        if ordered && i > 0 {
            match cmp_prepared(x, &xs[i - 1], b) {
                Ok(order) => ordered = !order.is_lt(),
                Err(_) => return Ok(ConcreteOrder::Incomparable),
            }
        }
    }
    if ordered {
        let repeats = xs.windows(2).any(|w| w[0] == w[1]);
        return Ok(ConcreteOrder::Sorted {
            order: None,
            repeats,
        });
    }
    // sort indices so a clash can restart TLC's insertion sequence on the original
    // vector. The stable order keeps the first equal representative
    let mut order = b.collect(0..xs.len())?;
    if try_sort_by(&mut order, b, |&i, &j| cmp_prepared(&xs[i], &xs[j], b)).is_err() {
        return Ok(ConcreteOrder::Incomparable);
    }
    let repeats = order.windows(2).any(|w| xs[w[0]] == xs[w[1]]);
    Ok(ConcreteOrder::Sorted {
        order: Some(order),
        repeats,
    })
}

/// Moves `xs` into the order the stable permutation `order` gives, in place
pub(super) fn permute(xs: &mut [Value], order: Option<Vec<usize>>, b: Budget<'_>) -> R<()> {
    let Some(mut order) = order else {
        return Ok(());
    };
    for start in 0..order.len() {
        b.tick()?;
        let mut at = start;
        while order[at] != start {
            let next = order[at];
            xs.swap(at, next);
            order[at] = at;
            at = next;
        }
        order[at] = at;
    }
    Ok(())
}

fn sort_concrete(xs: &mut Vec<Value>, budget: Budget<'_>) -> R<bool> {
    match concrete_order(xs, budget)? {
        ConcreteOrder::Incomparable => Ok(false),
        ConcreteOrder::Sorted { order, .. } => {
            permute(xs, order, budget.for_storage())?;
            xs.dedup();
            Ok(true)
        }
    }
}

/// A stable sort by a fallible comparison, stopping at the first that fails, checking
/// `budget` periodically while scanning and sorting
pub fn try_sort_by<T>(
    v: &mut [T],
    budget: Budget<'_>,
    mut f: impl FnMut(&T, &T) -> R<Ordering>,
) -> R<()> {
    // most sets are built in order already
    let mut sorted = true;
    for w in v.windows(2) {
        budget.tick()?;
        if f(&w[0], &w[1])? == Ordering::Greater {
            sorted = false;
            break;
        }
    }
    if sorted {
        return Ok(());
    }
    // the stable sort takes a scratch buffer of up to `v`'s length
    budget.admit_items::<T>(v.len())?;
    let mut err = None;
    v.sort_by(|a, b| {
        if err.is_some() {
            return Ordering::Equal;
        }
        if let Err(e) = budget.tick() {
            err.get_or_insert(e);
            return Ordering::Equal;
        }
        match f(a, b) {
            Ok(o) => o,
            Err(e) => {
                err.get_or_insert(e);
                Ordering::Equal
            }
        }
    });
    match err {
        Some(e) => Err(e),
        None => Ok(()),
    }
}

/// `r`, sorting `what`, which TLC sorts only when it must, searching a set it built in the
/// order written until then: a comparison that fails sorting may be one TLC never makes
pub(crate) fn unsorted(r: R<()>, what: &str) -> R<()> {
    r.map_err(|f| match f {
        Fault::Eval(why)
        | Fault::Method(why)
        | Fault::Sourced(why)
        | Fault::Undefined(why)
        | Fault::Module(why)
        | Fault::Arithmetic(_, why)
        | Fault::EmptySequence(why)
        | Fault::Overflow(why)
        | Fault::Assert(why) => Fault::maybe_eval(format!(
            "sorting {what}, which TLC sorts only when it must: {why}"
        )),
        u => u,
    })
}
