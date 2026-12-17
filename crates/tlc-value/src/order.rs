//! The order TLC holds a record, sequence or function in, which only its printers observe
//!
//! TLC keeps a `RecordValue` or `FcnRcdValue` as it was built until something normalizes it
//! (`equals`, `compareTo`, `fingerPrint`, `deepNormalize`), which sorts it in place under a
//! `volatile boolean isNorm` that every holder of the Java object sees. The interpreter stores
//! every compound value's entries sorted, so equality and hashing never depend on that
//! history, and keeps the history beside them as one [`Order`], fixed when the entries are
//! built. A list TLC holds as written shares one [`NormFlag`] with every holder of the same
//! object, and only a [`Normalizer`] sets it.
//!
//! Every reader goes through this module: the printers read [`fields_in_tlc_order`] and
//! [`Items::snapshot_iter`], kept states are [`Settled`] by [`settle`], memo keys compare an
//! [`OrderStamp`], and the wire codec is [`encode_order`] and [`decode_order`].

#![deny(clippy::wildcard_enum_match_arm)]

use std::cell::{Cell, RefCell};
use std::hash::Hash;
use std::rc::{Rc, Weak};

use warpspec_sema::Atom;
use warpspec_value::{Fault, R, TlcError};

use crate::{Budget, Items, Lazy, LazySet, Origin, Value};
use warpspec_value::LIST_LIMIT;

/// The canonical slot of each entry in the order TLC visits a list's entries: the `i`th entry
/// TLC visits is at storage position `slots[i]`. Always a permutation of `0..len`
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Slots(Box<[usize]>);

impl Slots {
    /// The slots of entries built in the order `indices` sorts them into: `indices[k]` is the
    /// construction position of the entry stored at canonical slot `k`
    pub(crate) fn invert(indices: &[usize], b: Budget<'_>) -> R<Self> {
        let mut slots = b.vec(indices.len())?;
        slots.resize(indices.len(), usize::MAX);
        for (slot, &index) in indices.iter().enumerate() {
            let Some(target) = slots.get_mut(index).filter(|p| **p == usize::MAX) else {
                return Err(Fault::unsupported("invalid insertion order"));
            };
            *target = slot;
        }
        Ok(Self(slots.into_boxed_slice()))
    }

    /// The slots TLC visits in, checked to be a permutation of `0..slots.len()`
    pub fn visiting(slots: Vec<usize>) -> R<Self> {
        let mut seen = vec![false; slots.len()];
        for &s in &slots {
            match seen.get_mut(s) {
                Some(hit @ false) => *hit = true,
                Some(true) | None => return Err(Fault::unsupported("invalid insertion order")),
            }
        }
        Ok(Self(slots.into_boxed_slice()))
    }

    /// The slots of `len` entries visited in storage order
    pub(crate) fn identity(len: usize) -> Self {
        Self((0..len).collect())
    }

    /// Whether TLC visits the entries in storage order
    pub fn is_identity(&self) -> bool {
        self.0.iter().enumerate().all(|(i, &slot)| i == slot)
    }

    /// The slots, in the order TLC visits them
    pub fn as_slice(&self) -> &[usize] {
        &self.0
    }
}

/// Whether TLC has normalized a list it holds as written: Java's `isNorm`, shared by every
/// holder of the one object. Only a [`Normalizer`] sets it, and only an [`OrderLog`] scope
/// that did clears it again
#[derive(Debug)]
pub struct NormFlag(Cell<bool>);

/// A list TLC holds as written until something normalizes it in place
#[derive(Debug)]
pub struct Written {
    slots: Slots,
    flag: Rc<NormFlag>,
}

impl Written {
    /// The order the list was built in
    pub fn slots(&self) -> &Slots {
        &self.slots
    }

    /// Whether TLC has normalized the list
    pub fn normalized(&self) -> bool {
        self.flag.0.get()
    }

    // a copy is a new Java object, normalized as its source is now
    fn copied(&self) -> Self {
        Self {
            slots: self.slots.clone(),
            flag: Rc::new(NormFlag(Cell::new(self.normalized()))),
        }
    }
}

/// The order TLC holds a compound value's entries in, beside the sorted entries the
/// interpreter stores. Every list a record, sequence or function holds is built with one
pub enum Order {
    /// TLC holds the entries normalized, or they were built sorted: a record set's members,
    /// a domain TLC listed, a value TLC rebuilt from a normalized one
    Sorted,
    /// TLC holds the entries as built until something normalizes the object in place
    Written(Written),
    /// The order a trace or another search observed TLC holding the entries in, which
    /// nothing here normalizes again
    Observed(Slots),
    /// A function on strings TLC holds unbuilt (`FcnLambdaValue`), which it lists in the
    /// order of the set it was built on whenever it builds it
    Unbuilt,
    /// A function whose normalization raises, stored in construction order with the error
    Unsortable(TlcError),
}

/// The [`Order`] every list without its own history has
const SORTED: &Order = &Order::Sorted;

impl Order {
    /// A list TLC holds as built, in the order `slots` gives
    pub fn written(slots: Slots) -> Self {
        Order::Written(Written {
            slots,
            flag: Rc::new(NormFlag(Cell::new(false))),
        })
    }

    /// A list TLC built in sorted order and has normalized, which keeps the evidence that a
    /// comparison checked its order
    pub(crate) fn written_normalized(len: usize) -> Self {
        Order::Written(Written {
            slots: Slots::identity(len),
            flag: Rc::new(NormFlag(Cell::new(true))),
        })
    }

    /// The order of a copy with changed entries, such as an `EXCEPT`: TLC builds a new object
    /// with the same order and normalization state, which no longer shares the source's flag
    pub fn copied(&self) -> Self {
        match self {
            Order::Sorted => Order::Sorted,
            Order::Written(w) => Order::Written(w.copied()),
            Order::Observed(s) => Order::Observed(s.clone()),
            Order::Unbuilt => Order::Unbuilt,
            Order::Unsortable(f) => Order::Unsortable(f.clone()),
        }
    }

    /// The order of a list rebuilt from one TLC has normalized for good: a written order is
    /// sorted from then on and no comparison can revert it, while an observed order and an
    /// unbuilt domain keep what normalization does not erase
    pub fn settled(&self) -> Self {
        match self {
            Order::Sorted | Order::Written(_) => Order::Sorted,
            Order::Observed(s) => Order::Observed(s.clone()),
            Order::Unbuilt => Order::Unbuilt,
            Order::Unsortable(f) => Order::Unsortable(f.clone()),
        }
    }

    /// The slots TLC visits the entries in now, None where it visits them in storage order
    pub fn visiting(&self) -> Option<&[usize]> {
        match self {
            Order::Written(w) if !w.normalized() => Some(w.slots.as_slice()),
            Order::Observed(s) => Some(s.as_slice()),
            Order::Written(_) | Order::Sorted | Order::Unbuilt | Order::Unsortable(_) => None,
        }
    }

    /// Whether TLC holds the entries as built, normalized since or not
    pub fn is_written(&self) -> bool {
        match self {
            Order::Written(_) => true,
            Order::Sorted | Order::Observed(_) | Order::Unbuilt | Order::Unsortable(_) => false,
        }
    }

    /// Whether TLC still holds the entries as built, so a comparison can normalize them
    pub fn is_pending(&self) -> bool {
        match self {
            Order::Written(w) => !w.normalized(),
            Order::Sorted | Order::Observed(_) | Order::Unbuilt | Order::Unsortable(_) => false,
        }
    }

    /// The error TLC raises normalizing the entries
    pub fn sort_fault(&self) -> Option<&TlcError> {
        match self {
            Order::Unsortable(f) => Some(f),
            Order::Sorted | Order::Written(_) | Order::Observed(_) | Order::Unbuilt => None,
        }
    }

    /// Whether TLC holds the entries in storage order, with nothing to normalize or replay
    pub fn is_sorted(&self) -> bool {
        match self {
            Order::Sorted => true,
            Order::Written(_) | Order::Observed(_) | Order::Unbuilt | Order::Unsortable(_) => false,
        }
    }

    /// Whether TLC holds the string function unbuilt
    pub fn is_unbuilt(&self) -> bool {
        match self {
            Order::Unbuilt => true,
            Order::Sorted | Order::Written(_) | Order::Observed(_) | Order::Unsortable(_) => false,
        }
    }

    /// Whether the order came from a trace or another search
    pub fn is_observed(&self) -> bool {
        match self {
            Order::Observed(_) => true,
            Order::Sorted | Order::Written(_) | Order::Unbuilt | Order::Unsortable(_) => false,
        }
    }

    // a list without its own history keeps no allocation for it
    fn boxed(self) -> Option<Box<Order>> {
        match self {
            Order::Sorted => None,
            o
            @ (Order::Written(_) | Order::Observed(_) | Order::Unbuilt | Order::Unsortable(_)) => {
                Some(Box::new(o))
            }
        }
    }
}

impl std::fmt::Debug for Order {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Order::Sorted => f.write_str("Sorted"),
            Order::Written(w) => f
                .debug_struct("Written")
                .field("slots", &w.slots.as_slice())
                .field("normalized", &w.normalized())
                .finish(),
            Order::Observed(s) => f.debug_tuple("Observed").field(&s.as_slice()).finish(),
            Order::Unbuilt => f.write_str("Unbuilt"),
            Order::Unsortable(e) => f.debug_tuple("Unsortable").field(e).finish(),
        }
    }
}

/// Where a list keeps its [`Order`]: nothing for [`Order::Sorted`], which most lists have, so
/// the list header stays one word for it
pub(crate) struct OrderSlot(Option<Box<Order>>);

impl OrderSlot {
    pub(crate) const SORTED: Self = Self(None);

    pub(crate) fn of(order: Order) -> Self {
        Self(order.boxed())
    }

    pub(crate) fn get(&self) -> &Order {
        match &self.0 {
            None => SORTED,
            Some(o) => o,
        }
    }
}

/// The normalizations nested speculative evaluations made, each scope's undone when it fails
/// or is isolated, as the comparison that made it never happened in TLC
#[derive(Debug, Default)]
pub(crate) struct OrderLog(RefCell<Vec<Vec<Weak<NormFlag>>>>);

impl OrderLog {
    /// Runs `evaluate` and undoes every normalization it made
    pub(crate) fn isolated<T>(&self, evaluate: impl FnOnce() -> T) -> T {
        let Err(value) = self.try_order(|| Err::<std::convert::Infallible, T>(evaluate()));
        value
    }

    /// Runs `evaluate`, keeping its normalizations only if it succeeds, in an enclosing scope
    /// too
    pub(crate) fn try_order<T, E>(&self, evaluate: impl FnOnce() -> Result<T, E>) -> Result<T, E> {
        struct Restore<'a> {
            owner: &'a OrderLog,
            committed: bool,
        }
        impl Drop for Restore<'_> {
            fn drop(&mut self) {
                let mut scopes = self.owner.0.borrow_mut();
                let log = scopes.pop().expect("active normalization");
                if self.committed {
                    if let Some(parent) = scopes.last_mut() {
                        parent.extend(log);
                    }
                } else {
                    for flag in log {
                        if let Some(flag) = flag.upgrade() {
                            flag.0.set(false);
                        }
                    }
                }
            }
        }
        self.0.borrow_mut().push(Vec::new());
        let mut restore = Restore {
            owner: self,
            committed: false,
        };
        let result = evaluate();
        restore.committed = result.is_ok();
        result
    }

    fn record(&self, flag: &Rc<NormFlag>) {
        if let Some(scope) = self.0.borrow_mut().last_mut() {
            scope.push(Rc::downgrade(flag));
        }
    }
}

/// The one thing that normalizes a list TLC holds as written, as Java's `normalize()` does in
/// place: every holder of the object sees it, and an enclosing [`OrderLog`] scope may undo it
#[derive(Clone, Copy)]
pub(crate) struct Normalizer<'a> {
    log: Option<&'a OrderLog>,
    refuse: bool,
}

impl<'a> Normalizer<'a> {
    /// Normalizes as the evaluation `b` runs: logged in its scope, and refused where the
    /// caller holds order immutable
    pub(crate) fn of(b: Budget<'a>) -> Self {
        Self {
            log: b.order_log,
            refuse: b.immutable_order,
        }
    }

    /// Normalizes for good, as TLC does to a state it keeps: nothing undoes it
    pub(crate) fn permanent() -> Self {
        Self {
            log: None,
            refuse: false,
        }
    }

    /// Normalizes `order` in place
    pub(crate) fn normalize(self, order: &Order) -> R<()> {
        match order {
            Order::Written(w) if !w.normalized() => {
                if self.refuse {
                    return Err(Fault::unsupported(
                        "function or record normalization depends on evaluation order",
                    ));
                }
                w.flag.0.set(true);
                if let Some(log) = self.log {
                    log.record(&w.flag);
                }
                Ok(())
            }
            Order::Written(_)
            | Order::Sorted
            | Order::Observed(_)
            | Order::Unbuilt
            | Order::Unsortable(_) => Ok(()),
        }
    }
}

impl<T> Items<T> {
    /// The order TLC holds these entries in
    pub fn order(&self) -> &Order {
        self.0.order()
    }

    /// Iterates in TLC's current order without normalizing the shared entries
    pub fn snapshot_iter(&self) -> impl ExactSizeIterator<Item = &T> {
        self.snapshot_slots().map(move |i| &self[i])
    }

    /// The storage positions of the entries in TLC's current order
    pub fn snapshot_slots(&self) -> impl ExactSizeIterator<Item = usize> + '_ {
        let order = self.order().visiting();
        (0..self.len()).map(move |i| order.map_or(i, |slots| slots[i]))
    }
}

/// A record's fields in the order TLC prints them now: as built until TLC normalizes the
/// record, then by name. Every printer reads fields through this
pub fn fields_in_tlc_order(
    fs: &Items<(Atom, crate::Value)>,
) -> impl ExactSizeIterator<Item = &(Atom, crate::Value)> {
    fs.snapshot_iter()
}

/// A value TLC keeps: every record, sequence and function in it normalized for good, inside
/// lazy sets and functions too, so no later comparison can change what a printer shows. The
/// seen set, the queue and the wire codec take only these, and only [`settle`] and
/// [`settle_listed`] make one
#[derive(Clone, Debug)]
pub struct Settled(Value);

impl Settled {
    /// The value
    pub fn value(&self) -> &Value {
        &self.0
    }

    /// The value, given up
    pub fn into_value(self) -> Value {
        self.0
    }
}

impl std::ops::Deref for Settled {
    type Target = Value;

    fn deref(&self) -> &Value {
        &self.0
    }
}

/// `v` as TLC keeps it after `deepNormalize()`, which it runs on every variable of a state it
/// evaluates a VIEW on: every record, sequence, function and set enumeration it reaches is
/// normalized in place for good, through every lazy set and function it holds, which stay
/// lazy
pub fn settle(v: Value, b: Budget<'_>) -> R<Settled> {
    deep(&v, Normalizer::permanent(), b)?;
    Ok(Settled(v))
}

/// `v` as TLC keeps it after fingerprinting it: normalized as [`settle`] leaves it, with every
/// lazy set it fingerprints listed ([`Lazy::Held`]) and every lazy function built, raising
/// TLC's error where `fingerPrint()` fails (a set it cannot enumerate, `SUBSET` past 32 bits)
pub fn settle_listed(mut v: Value, b: Budget<'_>) -> R<Settled> {
    listed(&mut v, Normalizer::permanent(), b)?;
    Ok(Settled(v))
}

/// TLC's `deepNormalize()` of `v` in place, as the evaluation `b` runs it (logged in its
/// scope): for a value a Java operator formats, such as CSVWrite's
pub(crate) fn deep_normalize(v: &Value, b: Budget<'_>) -> R<()> {
    deep(v, Normalizer::of(b), b)
}

// `deepNormalize()`: the parts in the order TLC visits them, then the container itself
fn deep(v: &Value, n: Normalizer<'_>, b: Budget<'_>) -> R<()> {
    b.tick()?;
    let visit = |x: &Value| deep(x, n, b);
    match v {
        Value::Seq(xs, _) | Value::Set(xs) => xs.snapshot_iter().try_for_each(visit)?,
        Value::Rec(fs, _) => fs.snapshot_iter().try_for_each(|(_, x)| visit(x))?,
        Value::Fun(kv, _) => kv.snapshot_iter().try_for_each(|(_, x)| visit(x))?,
        Value::Lazy(l) => match &**l {
            Lazy::Perms(base) => {
                visit(base)?;
                l.list_permutations(b);
            }
            // the set TLC holds there, not the interpreter's listing of it
            Lazy::Held(_, base)
            | Lazy::Union(base)
            | Lazy::Subset(base)
            | Lazy::FailedFilter(base, ..) => visit(base)?,
            Lazy::Cup(x, y, _) | Lazy::Cap(x, y) | Lazy::Diff(x, y) | Lazy::FunSet(x, y) => {
                visit(x)?;
                visit(y)?;
            }
            Lazy::Product(ss) => ss.iter().try_for_each(visit)?,
            Lazy::RecSet(fs) => fs.iter().try_for_each(|(_, x)| visit(x))?,
            // a set enumeration sorts itself once its members are normalized
            Lazy::Unreduced(xs, _, Origin::Enum) => {
                xs.iter().try_for_each(visit)?;
                v.members(b)?;
            }
            Lazy::Unreduced(_, _, Origin::Filter(s, _)) => visit(s)?,
            Lazy::Unreduced(_, _, Origin::Cap(x, y) | Origin::Diff(x, y)) => {
                visit(x)?;
                visit(y)?;
            }
            Lazy::Filter(id) => visit(&b.lazy_eval()?.filter_base(*id)?)?,
            // `Seq(S)`, `Nat`, `Int`, `STRING` and `Any` are Java user values, and an
            // interval holds no container
            Lazy::Any
            | Lazy::Nat
            | Lazy::Int
            | Lazy::Strings
            | Lazy::Interval(..)
            | Lazy::Seq(_) => {}
        },
        Value::LazyFun(id) => visit(&b.lazy_eval()?.fun_domain(*id)?)?,
        Value::Bool(_) | Value::Int(_) | Value::Model(_) | Value::Str(_) => {}
    }
    v.normalize_with(n, b)
}

// `fingerPrint()`: the container first, then its parts, listing what TLC lists to fingerprint
fn listed(v: &mut Value, n: Normalizer<'_>, b: Budget<'_>) -> R<()> {
    // decided before the order is normalized, as normalizing hides it
    let needs = v.needs_fingerprint_norm();
    v.normalize_with(n, b)?;
    if !needs {
        return Ok(());
    }
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => Ok(()),
        Value::Set(xs) => {
            let mut out = b.vec_of(xs)?;
            for x in &mut out {
                b.tick()?;
                listed(x, n, b)?;
            }
            *v = Value::set_unsized(out, b, false)?;
            Ok(())
        }
        Value::Seq(xs, dom) => {
            let dom = *dom;
            let mut out = b.vec_of(xs)?;
            for x in &mut out {
                b.tick()?;
                listed(x, n, b)?;
            }
            *v = Value::Seq(b.entries(out, xs.order().settled())?, dom);
            Ok(())
        }
        Value::Rec(fs, form) => {
            let mut out = b.vec_of(fs)?;
            for (_, x) in &mut out {
                b.tick()?;
                listed(x, n, b)?;
            }
            *v = Value::Rec(b.entries(out, fs.order().settled())?, *form);
            Ok(())
        }
        Value::Fun(kv, dom) => {
            let dom = *dom;
            let mut out = b.vec_of(kv)?;
            for (k, x) in &mut out {
                b.tick()?;
                listed(k, n, b)?;
                listed(x, n, b)?;
            }
            crate::val::unsorted(
                crate::try_sort_by(&mut out, b, |x, y| crate::cmp(&x.0, &y.0, b)),
                "a function's keys",
            )?;
            *v = crate::val::fun_in_order(out, dom, kv.order().settled(), b)?;
            Ok(())
        }
        Value::LazyFun(id) => {
            let mut built = b.lazy_eval()?.fun_materialize(*id)?;
            listed(&mut built, n, b)?;
            *v = built;
            Ok(())
        }
        Value::Lazy(l) => {
            let l = l.clone();
            listed_lazy(v, &l, n, b)
        }
    }
}

// the listing TLC fingerprints a lazy set by, held beside the set it keeps
fn listed_lazy(v: &mut Value, l: &LazySet, n: Normalizer<'_>, b: Budget<'_>) -> R<()> {
    match &**l {
        Lazy::Interval(lo, hi) => {
            let len = crate::val::interval_len(*lo, *hi);
            if len > LIST_LIMIT {
                return Err(Fault::unsupported(format!(
                    "keeping the interval {lo}..{hi} of {len} members, more than the interpreter lists"
                )));
            }
            return Ok(());
        }
        Lazy::Held(xs, held) => {
            l.list_permutations(b);
            let mut out = b.vec_of(xs)?;
            let held = held.clone();
            for x in &mut out {
                b.tick()?;
                listed(x, n, b)?;
            }
            *v = Value::Lazy(l.normalized(Lazy::Held(b.items(out)?, held)));
            return Ok(());
        }
        Lazy::Unreduced(_, _, Origin::Enum) => {
            *v = crate::val::Listing::ValueOperation.list(l, b)?;
            return listed(v, n, b);
        }
        Lazy::FailedFilter(_, _, err) => return Err(err.to_fault()),
        // TLC's UserValue inherits Value.fingerPrint, which fails at once
        Lazy::Any => return Err(Fault::eval("cannot fingerprint ANY")),
        Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => {
            return Err(Fault::eval(format!(
                "TLC has found a state in which the value of a variable contains {v}"
            )));
        }
        Lazy::Filter(id) => {
            let mut members = b.lazy_eval()?.filter_materialize(*id)?;
            listed(&mut members, n, b)?;
            let Value::Set(xs) = members else {
                unreachable!("a lazy filter lists to a set");
            };
            let held = v.clone();
            *v = Value::Lazy(l.normalized(Lazy::Held(xs, held)));
            return Ok(());
        }
        // TLC's SubsetValue.toSetEnum allocates `new ValueVec(this.size())` first, raising a
        // 32-bit overflow error when the base has 31 or more members or cannot be enumerated
        Lazy::Subset(_) => {
            crate::tlc_size(v, b)?;
        }
        Lazy::Perms(_) => {}
        Lazy::FunSet(..)
        | Lazy::RecSet(_)
        | Lazy::Product(_)
        | Lazy::Cup(..)
        | Lazy::Cap(..)
        | Lazy::Diff(..)
        | Lazy::Union(_)
        | Lazy::Unreduced(_, _, Origin::Filter(..) | Origin::Cap(..) | Origin::Diff(..)) => {
            if crate::definitely_non_enumerable(v, b)? {
                return Err(Fault::eval(format!(
                    "Attempted to enumerate {v}, which is not enumerable"
                )));
            }
        }
    }
    let mut members = crate::val::Listing::ValueOperation.list(l, b)?;
    crate::val::mark_union_listed(v);
    listed(&mut members, n, b)?;
    let Value::Set(xs) = members else {
        unreachable!("a lazy set lists to a set");
    };
    // a held union with repeats or out of order stays valid for storage, equality and
    // membership: walking it again checks its walk order
    let held = v.clone();
    *v = Value::Lazy(l.normalized(Lazy::Held(xs, held)));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Interner;

    #[test]
    fn speculative_normalization_preserves_observable_order() {
        let journal = OrderLog::default();
        let b = Budget::OUTSIDE_EVAL.with_order_log(&journal);
        let names = Interner::default();
        let a = names.atom("a");
        let z = names.atom("z");
        let value =
            Value::insertion_record(vec![(z, Value::Int(1)), (a, Value::Int(2))], b).unwrap();
        let alias = value.clone();
        journal.isolated(|| {
            alias.deep_normalize(b).unwrap();
            assert_eq!(
                crate::formats::to_json(&value, b).unwrap(),
                r#"{"a":2,"z":1}"#
            );
        });
        assert_eq!(
            crate::formats::to_json(&value, b).unwrap(),
            r#"{"z":1,"a":2}"#
        );
    }

    #[test]
    fn insertion_slots_must_be_a_permutation() {
        let b = Budget::OUTSIDE_EVAL;
        assert_eq!(Slots::invert(&[2, 0, 1], b).unwrap().as_slice(), [1, 2, 0]);
        assert!(Slots::invert(&[1, 1], b).is_err());
        assert!(Slots::invert(&[0, 2], b).is_err());
    }
}
