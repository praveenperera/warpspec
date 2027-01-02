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
//! [`Items::snapshot_iter`], [`settle`] and [`settle_listed`] normalize reachable lists and
//! return a [`Settled`] value, memo keys compare an [`OrderStamp`], and the wire codec is
//! [`encode_order`] and [`decode_order`].

#![deny(clippy::wildcard_enum_match_arm)]

use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;
use std::hash::Hash;
use std::rc::{Rc, Weak};

use warpspec_sema::Atom;
use warpspec_value::{ArithmeticFault, Fault, R, TlcError};

use crate::list::Part;
use crate::{Budget, Items, Lazy, LazySet, Origin, Value, to_set_enum};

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

/// An array of field names several of TLC's records hold in common, as written.
/// `RecordValue.sort()` moves the names in place and only the values of the record it runs on,
/// so the first of the records that is normalized reads as it should from then on, and each
/// other one, made before or later, pairs the sorted names with its values as built. No later
/// normalization moves them, as the names are sorted already
///
/// What TLC reads from such a record is an accident of when Java sorted the array, so no
/// answer may rest on it: reading a field whose name stands beside another field's value gives a
/// [`Misread`], and looking into one is noted here, which [`SharedNames::check`] refuses from
/// then on
#[derive(Debug, Default)]
pub struct SharedNames(Rc<NameArray>);

#[derive(Debug)]
struct NameArray {
    sorted: Rc<NormFlag>,
    misread: Cell<bool>,
}

impl Default for NameArray {
    fn default() -> Self {
        Self {
            sorted: Rc::new(NormFlag(Cell::new(false))),
            misread: Cell::new(false),
        }
    }
}

impl SharedNames {
    /// Whether a record that holds the array was normalized, which sorted it
    pub fn sorted(&self) -> bool {
        self.0.sorted.0.get()
    }

    /// Takes the array up in the state another machine of the same run left it
    pub fn set_sorted(&self, sorted: bool) {
        self.0.sorted.0.set(sorted);
    }

    /// Refuses once a value was read under another field's name
    #[inline]
    pub fn check(&self) -> Result<(), &'static str> {
        if self.0.misread.get() {
            return Err(MISREAD);
        }
        Ok(())
    }

    /// Notes that an answer rests on what TLC reads from a record of the array
    pub fn look(&self) {
        self.0.misread.set(true);
    }

    /// The value that is `own` where the fields of the array's records are read as their own, and
    /// `beside` where they are read as TLC reads them
    pub fn misread(&self, own: Value, beside: Value) -> Value {
        Value::Misread(Rc::new(Misread {
            own,
            beside,
            array: Rc::clone(&self.0),
        }))
    }

    /// Runs `f`, after which the array is as it was before it
    pub fn rehearse<T>(&self, f: impl FnOnce() -> T) -> T {
        struct Restore<'a>(&'a NameArray, bool, bool);
        impl Drop for Restore<'_> {
            fn drop(&mut self) {
                self.0.sorted.0.set(self.1);
                self.0.misread.set(self.2);
            }
        }
        let _restore = Restore(&self.0, self.sorted(), self.0.misread.get());
        f()
    }
}

/// Why an answer that rests on a [`Misread`] is refused
pub const MISREAD: &str = "reading a record after TLC normalized another one whose field names its \
    Java holds in the same array, which sorted the names away from this record's values";

/// What a field gives whose name TLC's Java sorted away from its value. A value may hold it and
/// pass it on, as neither shows it. Whatever depends on which of the two it is looks into it
#[derive(Debug)]
pub struct Misread {
    own: Value,
    beside: Value,
    array: Rc<NameArray>,
}

/// One of the two values of a [`Misread`]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reading {
    /// The value the record was given for the field
    Own,
    /// The value that stands beside the field's name in TLC's Java
    Beside,
}

impl Misread {
    /// The value under one reading
    pub fn under(&self, reading: Reading) -> &Value {
        match reading {
            Reading::Own => &self.own,
            Reading::Beside => &self.beside,
        }
    }

    /// The value under each reading, for a walk no answer of TLC's depends on
    pub fn both(&self) -> [&Value; 2] {
        [&self.own, &self.beside]
    }

    /// Whether `holds` of the value under either reading
    pub fn either(&self, holds: impl Fn(&Value) -> bool) -> bool {
        self.both().into_iter().any(holds)
    }

    /// Notes that an answer rests on which value it is, and gives the field's own to go on with
    /// until [`SharedNames::check`] refuses
    pub fn look(&self) -> &Value {
        self.array.misread.set(true);
        &self.own
    }
}

/// A record's hold on an array of names it shares
#[derive(Clone, Debug)]
struct NameShare {
    array: Rc<NameArray>,
    /// The storage positions of the fields whose names, once sorted under the record, stand
    /// beside the value of another field that is not equal to their own, each with that value
    apart: Rc<[(usize, Value)]>,
}

/// A list TLC holds as written until something normalizes it in place. Only
/// [`Order::written`] makes one, unnormalized, so no caller can mark a list normalized that
/// no [`Normalizer`] sorted:
///
/// ```compile_fail
/// use std::rc::Rc;
/// use warpspec_tlc_value::order::{NormFlag, Order, Slots, Written};
/// fn forged(slots: Slots, flag: Rc<NormFlag>) -> Order {
///     Order::Written(Written { slots, flag })
/// }
/// ```
#[derive(Debug)]
pub struct Written {
    slots: Slots,
    flag: Rc<NormFlag>,
    names: Names,
}

/// Who holds the Java array of field names a record's `normalize()` sorts in place
#[derive(Clone, Debug)]
enum Names {
    /// The record alone
    Own,
    /// The other records one operator built with it, so sorting one moves the names under the
    /// values of the others. The interpreter does not follow that: a [`Normalizer`] refuses such
    /// a record
    Shared,
    /// Every record built on the array, whose sort the interpreter follows
    Static(NameShare),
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

    /// The share of names that were sorted under the list before TLC normalized it
    fn sorted_under(&self) -> Option<&NameShare> {
        match &self.names {
            Names::Static(share) => {
                (share.array.sorted.0.get() && !self.normalized()).then_some(share)
            }
            Names::Own | Names::Shared => None,
        }
    }

    // a copy is a new Java object, normalized as its source is now, with its own names, which
    // stand as its source's do now. Names once sorted under the source stay so under the copy
    fn copied(&self) -> Self {
        Self {
            slots: self.slots.clone(),
            flag: Rc::new(NormFlag(Cell::new(self.normalized()))),
            names: self
                .sorted_under()
                .map_or(Names::Own, |share| Names::Static(share.clone())),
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
            names: Names::Own,
        })
    }

    /// A record that shares its array of field names with others, out of TLC's order of the
    /// names. Reading its fields, printing it and copying it are as for any record, and
    /// normalizing it in place is refused
    pub(crate) fn shared_names(slots: Slots) -> Self {
        Order::Written(Written {
            slots,
            flag: Rc::new(NormFlag(Cell::new(false))),
            names: Names::Shared,
        })
    }

    /// [`Order::written`] for a record of `fields`, in storage order, that holds its names in
    /// the array `names`
    pub(crate) fn written_sharing(
        slots: Slots,
        fields: &[(Atom, Value)],
        names: &SharedNames,
    ) -> Self {
        // sorting the names alone puts each at its storage position, beside the value built there
        let apart = (slots.as_slice().iter().enumerate())
            .filter(|&(at, &built)| fields[at].1 != fields[built].1)
            .map(|(at, &built)| (at, fields[built].1.clone()))
            .collect();
        Order::Written(Written {
            slots,
            flag: Rc::new(NormFlag(Cell::new(false))),
            names: Names::Static(NameShare {
                array: Rc::clone(&names.0),
                apart,
            }),
        })
    }

    /// A list TLC built in sorted order and has normalized, which keeps the evidence that a
    /// comparison checked its order
    pub(crate) fn written_normalized(len: usize) -> Self {
        Order::Written(Written {
            slots: Slots::identity(len),
            flag: Rc::new(NormFlag(Cell::new(true))),
            names: Names::Own,
        })
    }

    /// The order of a copy with changed entries, such as an `EXCEPT`: TLC builds a new object
    /// with the same order and normalization state, which no longer shares the source's flag
    pub fn copied(&self) -> Self {
        match self {
            Order::Sorted => Order::Sorted,
            Order::Written(w) => Order::Written(w.copied()),
            Order::Unbuilt => Order::Unbuilt,
            Order::Unsortable(f) => Order::Unsortable(f.clone()),
        }
    }

    /// The order of a stand-in for the very list, which a normalization of either sorts in both
    pub(crate) fn shared(&self) -> Self {
        match self {
            Order::Sorted => Order::Sorted,
            Order::Written(w) => Order::Written(Written {
                slots: w.slots.clone(),
                flag: Rc::clone(&w.flag),
                names: w.names.clone(),
            }),
            Order::Unbuilt => Order::Unbuilt,
            Order::Unsortable(f) => Order::Unsortable(f.clone()),
        }
    }

    /// The order of a list rebuilt from one TLC has normalized for good: a written order is
    /// sorted from then on and no comparison can revert it, while an unbuilt domain keeps what
    /// normalization does not erase
    pub fn settled(&self) -> Self {
        match self {
            Order::Sorted | Order::Written(_) => Order::Sorted,
            Order::Unbuilt => Order::Unbuilt,
            Order::Unsortable(f) => Order::Unsortable(f.clone()),
        }
    }

    /// The slots TLC visits the entries in now, None where it visits them in storage order
    pub fn visiting(&self) -> Option<&[usize]> {
        match self {
            Order::Written(w) if !w.normalized() && w.sorted_under().is_none() => {
                Some(w.slots.as_slice())
            }
            Order::Written(_) | Order::Sorted | Order::Unbuilt | Order::Unsortable(_) => None,
        }
    }

    /// [`Order::copied`] for a list whose entry at storage position `slot` was given a new value
    pub(crate) fn copied_replacing(&self, slot: usize) -> Self {
        let mut copy = self.copied();
        if let Order::Written(Written {
            names: Names::Static(share),
            ..
        }) = &mut copy
        {
            // TLC puts the value beside the name, so that field reads as it should
            share.apart = (share.apart.iter())
                .filter(|(at, _)| *at != slot)
                .cloned()
                .collect();
        }
        copy
    }

    /// Whether TLC has yet to normalize a list whose names other records hold as well, so what
    /// it reads rests on what this machine does to them
    pub fn shares_names(&self) -> bool {
        match self {
            Order::Written(w) => match w.names {
                Names::Static(_) => !w.normalized(),
                // refused where anything sorts it, so it reads alike in every machine
                Names::Own | Names::Shared => false,
            },
            Order::Sorted | Order::Unbuilt | Order::Unsortable(_) => false,
        }
    }

    /// Whether TLC reads another value than its own for some field of the record
    #[inline]
    pub(crate) fn is_misread(&self) -> bool {
        matches!(self, Order::Written(w) if w.sorted_under().is_some_and(|share| !share.apart.is_empty()))
    }

    /// Notes a read of every field, which [`SharedNames::check`] refuses where a value is not
    /// its field's own
    #[inline]
    pub(crate) fn read_fields(&self) {
        if let Order::Written(w) = self
            && let Some(share) = w.sorted_under()
            && !share.apart.is_empty()
        {
            share.array.misread.set(true);
        }
    }

    /// What TLC reads for the field at storage position `slot`, whose own value is `own`, where
    /// that is another field's value
    fn misread(&self, slot: usize, own: &Value) -> Option<Value> {
        let Order::Written(w) = self else {
            return None;
        };
        let share = w.sorted_under()?;
        let (_, beside) = share.apart.iter().find(|(at, _)| *at == slot)?;
        Some(Value::Misread(Rc::new(Misread {
            own: own.clone(),
            beside: beside.clone(),
            array: Rc::clone(&share.array),
        })))
    }

    /// Whether TLC holds the entries as built, normalized since or not
    pub fn is_written(&self) -> bool {
        match self {
            Order::Written(_) => true,
            Order::Sorted | Order::Unbuilt | Order::Unsortable(_) => false,
        }
    }

    /// Whether a normalization would change the order TLC visits the entries in
    pub(crate) fn may_move(&self) -> bool {
        match self {
            Order::Written(w) => !w.normalized() && !w.slots.is_identity(),
            Order::Unsortable(_) => true,
            Order::Sorted | Order::Unbuilt => false,
        }
    }

    /// Whether TLC still holds the entries as built, so a comparison can normalize them
    pub fn is_pending(&self) -> bool {
        match self {
            Order::Written(w) => !w.normalized(),
            Order::Sorted | Order::Unbuilt | Order::Unsortable(_) => false,
        }
    }

    /// The error TLC raises normalizing the entries
    pub fn sort_fault(&self) -> Option<&TlcError> {
        match self {
            Order::Unsortable(f) => Some(f),
            Order::Sorted | Order::Written(_) | Order::Unbuilt => None,
        }
    }

    /// Whether TLC holds the entries in storage order, with nothing to normalize or replay
    pub fn is_sorted(&self) -> bool {
        match self {
            Order::Sorted => true,
            Order::Written(_) | Order::Unbuilt | Order::Unsortable(_) => false,
        }
    }

    /// Whether TLC holds the string function unbuilt
    pub fn is_unbuilt(&self) -> bool {
        match self {
            Order::Unbuilt => true,
            Order::Sorted | Order::Written(_) | Order::Unsortable(_) => false,
        }
    }

    /// Whether TLC normalized the entries it holds as built, which it never reverts
    pub fn is_normalized(&self) -> bool {
        match self {
            Order::Written(w) => w.normalized(),
            Order::Sorted | Order::Unbuilt | Order::Unsortable(_) => false,
        }
    }

    /// How many entries the order places, None where it places them by storage order
    pub(crate) fn placed_len(&self) -> Option<usize> {
        match self {
            Order::Written(w) => Some(w.slots.as_slice().len()),
            Order::Sorted | Order::Unbuilt | Order::Unsortable(_) => None,
        }
    }

    /// What a function graph's lookups may assume of its domain under this order
    pub(crate) fn domain_order(&self) -> crate::DomainOrder {
        use crate::DomainOrder;
        match self {
            Order::Unsortable(_) => DomainOrder::Failed,
            Order::Written(w) if w.normalized() => DomainOrder::Normalized,
            Order::Written(_) => DomainOrder::Insertion,
            Order::Sorted | Order::Unbuilt => DomainOrder::Unchecked,
        }
    }

    // a list without its own history keeps no allocation for it
    fn boxed(self) -> Option<Box<Order>> {
        match self {
            Order::Sorted => None,
            o @ (Order::Written(_) | Order::Unbuilt | Order::Unsortable(_)) => Some(Box::new(o)),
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
pub struct OrderLog(RefCell<Vec<Vec<Weak<NormFlag>>>>);

/// The lists an evaluation normalized, as [`OrderLog::watch`] gives them
#[must_use = "an enclosing scope sees the normalizations only once they are kept"]
pub struct Normalized(Vec<Weak<NormFlag>>);

impl Normalized {
    /// Puts each list back as it was built
    pub fn undo(&self) {
        for flag in self.0.iter().filter_map(Weak::upgrade) {
            flag.0.set(false);
        }
    }

    /// Whether the two normalized the same lists, of those something still holds
    pub fn same(&self, other: &Self) -> bool {
        let held = |log: &Self| -> BTreeSet<*const NormFlag> {
            (log.0.iter().filter_map(Weak::upgrade))
                .map(|flag| Rc::as_ptr(&flag))
                .collect()
        };
        held(self) == held(other)
    }
}

impl OrderLog {
    /// Runs `evaluate` and gives what it normalized apart, which the caller either undoes or
    /// keeps in the enclosing scope
    pub fn watch<T>(&self, evaluate: impl FnOnce() -> T) -> (T, Normalized) {
        self.0.borrow_mut().push(Vec::new());
        let value = evaluate();
        let log = self.0.borrow_mut().pop().expect("active normalization");
        (value, Normalized(log))
    }

    /// Keeps what an evaluation normalized, which an enclosing scope may still undo
    pub fn keep(&self, normalized: Normalized) {
        if let Some(scope) = self.0.borrow_mut().last_mut() {
            scope.extend(normalized.0);
        }
    }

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

    fn set(self, flag: &Rc<NormFlag>) {
        flag.0.set(true);
        if let Some(log) = self.log {
            log.record(flag);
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
                match &w.names {
                    Names::Own => {}
                    Names::Shared => {
                        return Err(Fault::unsupported(
                            "sorting the fields of a record that CSVRead built out of TLC's order of their names, which TLC's Java does by reordering the array of names it shares with other records",
                        ));
                    }
                    Names::Static(share) if !share.array.sorted.0.get() => {
                        self.set(&share.array.sorted);
                    }
                    Names::Static(share) if !share.apart.is_empty() => {
                        share.array.misread.set(true);
                        return Err(Fault::unsupported(MISREAD));
                    }
                    Names::Static(_) => {}
                }
                self.set(&w.flag);
                Ok(())
            }
            Order::Written(_) | Order::Sorted | Order::Unbuilt | Order::Unsortable(_) => Ok(()),
        }
    }
}

impl Items<(Atom, Value)> {
    /// What TLC reads for the field at storage position `slot`, a [`Value::Misread`] where that
    /// is not the field's own value
    pub(crate) fn field(&self, slot: usize) -> Value {
        let own = &self.stored()[slot].1;
        (self.order().misread(slot, own)).unwrap_or_else(|| own.clone())
    }
}

impl<T> Items<T> {
    /// The order TLC holds these entries in
    pub fn order(&self) -> &Order {
        self.0.order()
    }

    /// Iterates in TLC's current order without normalizing the shared entries
    pub fn snapshot_iter(&self) -> impl ExactSizeIterator<Item = &T>
    where
        T: Part,
    {
        self.snapshot_slots().map(move |i| &self[i])
    }

    /// The entries where the interpreter keeps them, for a walk no answer of TLC's depends on.
    /// Reading them as TLC does goes through the list itself
    pub fn stored(&self) -> &[T] {
        &self.0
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
///
/// ```
/// use warpspec_tlc_value::{Budget, Value, order::settle};
/// let kept = settle(Value::Int(1), Budget::TLC32_TEST).unwrap();
/// assert_eq!(*kept, Value::Int(1));
/// ```
///
/// A plain value is no `Settled`:
///
/// ```compile_fail
/// use warpspec_tlc_value::{Value, order::Settled};
/// let kept = Settled(Value::Int(1));
/// ```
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

/// The error TLC raises fingerprinting `v`, which the search does not keep, or None where it
/// raises none. TLC fingerprints a `SUBSET` of more members than the interpreter lists too,
/// whatever the heap that takes, so only what its base holds can fail there
pub fn fingerprint_error(v: &Value, b: Budget<'_>) -> R<Option<Fault>> {
    let refused = match settle_listed(v.clone(), b) {
        Ok(_) => return Ok(None),
        Err(f) if f.is_tlc_error() => return Ok(Some(f)),
        Err(f) => f,
    };
    let first = |parts: &mut dyn Iterator<Item = &Value>| {
        for part in parts {
            if let Some(f) = fingerprint_error(part, b)? {
                return Ok(Some(f));
            }
        }
        Ok(None)
    };
    match v {
        Value::Bool(_)
        | Value::Int(_)
        | Value::Str(_)
        | Value::Model(_)
        | Value::LazyFun(_)
        | Value::Misread(_) => Err(refused),
        Value::Set(xs) | Value::Seq(xs, _) => first(&mut xs.iter()),
        Value::Rec(fs, _) => first(&mut fs.iter().map(|(_, x)| x)),
        Value::Fun(kv, _) => first(&mut kv.iter().flat_map(|(k, x)| [k, x])),
        Value::Lazy(l) => match &**l {
            Lazy::Subset(base) if crate::listing_size(v, b).is_ok() => fingerprint_error(base, b),
            Lazy::Any
            | Lazy::Nat
            | Lazy::Int
            | Lazy::Strings
            | Lazy::Seq(_)
            | Lazy::Interval(..)
            | Lazy::Subset(_)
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
            | Lazy::FailedFilter(..) => Err(refused),
        },
    }
}

/// A settled value in the form the search keeps it, or None where it already is. TLC sorted
/// every set enumeration in place as it settled the value, and built every function it
/// fingerprinted, so each reads as its sorted set or its graph from then on. Holding those
/// drops the written order and the closure, and lets kept states share the set and the graph.
/// Sets TLC still holds lazily, and functions it has not built, stay as they are. `share`
/// gets each value rebuilt here, innermost first, and returns the one to hold
pub fn kept_form(
    v: &Value,
    b: Budget<'_>,
    share: &mut dyn FnMut(Value) -> R<Value>,
) -> R<Option<Value>> {
    if !v.needs_fingerprint_norm() {
        return Ok(None);
    }
    b.tick()?;
    let mut entry = |x: &Value, changed: &mut bool| -> R<Value> {
        let kept = kept_form(x, b, share)?;
        *changed |= kept.is_some();
        Ok(kept.unwrap_or_else(|| x.clone()))
    };
    let mut changed = false;
    let rebuilt = match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => return Ok(None),
        Value::Misread(m) => return kept_form(m.look(), b, share),
        Value::Set(xs) => {
            let mut out = b.vec(xs.len())?;
            for x in xs.iter() {
                out.push(entry(x, &mut changed)?);
            }
            changed.then(|| b.items(out).map(Value::Set))
        }
        Value::Seq(xs, dom) => {
            let mut out = b.vec(xs.len())?;
            for x in xs.iter() {
                out.push(entry(x, &mut changed)?);
            }
            changed.then(|| Ok(Value::Seq(b.entries(out, xs.order().settled())?, *dom)))
        }
        Value::Rec(fs, form) => {
            let mut out = b.vec(fs.len())?;
            for (a, x) in fs.iter() {
                out.push((a.clone(), entry(x, &mut changed)?));
            }
            changed.then(|| Ok(Value::Rec(b.entries(out, fs.order().settled())?, *form)))
        }
        Value::Fun(kv, dom) => {
            let mut out = b.vec(kv.len())?;
            for (k, x) in kv.iter() {
                let k = entry(k, &mut changed)?;
                out.push((k, entry(x, &mut changed)?));
            }
            changed.then(|| Ok(Value::Fun(b.entries(out, kv.order().settled())?, *dom)))
        }
        Value::LazyFun(id) => {
            let Some(graph) = b.lazy_eval()?.fun_built(*id) else {
                return Ok(None);
            };
            return match kept_form(&graph, b, share)? {
                Some(kept) => Ok(Some(kept)),
                None => share(graph).map(Some),
            };
        }
        Value::Lazy(l) => {
            let Some(sorted) = l.sorted_literal() else {
                return Ok(None);
            };
            let set = Value::Set(sorted.clone());
            return match kept_form(&set, b, share)? {
                Some(kept) => Ok(Some(kept)),
                None => share(set).map(Some),
            };
        }
    };
    rebuilt.map(|v| share(v?)).transpose()
}

/// `v`, a value of a kept state, as TLC holds it once its state queue has written the state to
/// disk and read it back, or None where that changes nothing. Writing a lazy set lists it
/// (`convertAndCache`) and writing an unbuilt function builds it, so the value read holds
/// no lazy set. A set TLC cannot write stops the check, as TLC's writer fails there
pub fn read_back(v: &Value, b: Budget<'_>) -> R<Option<Value>> {
    if !v.has_model() {
        return Ok(None);
    }
    b.tick()?;
    let entry = |x: &Value, changed: &mut bool| -> R<Value> {
        let read = read_back(x, b)?;
        *changed |= read.is_some();
        Ok(read.unwrap_or_else(|| x.clone()))
    };
    let mut changed = false;
    Ok(match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::Misread(_) => {
            None
        }
        Value::Set(xs) => {
            let out = read_entries(xs, b, |x| entry(x, &mut changed))?;
            changed.then_some(Value::Set(out))
        }
        Value::Seq(xs, dom) => {
            let out = read_entries(xs, b, |x| entry(x, &mut changed))?;
            changed.then_some(Value::Seq(out, *dom))
        }
        Value::Rec(fs, form) => {
            let out = read_entries(fs, b, |(a, x)| Ok((a.clone(), entry(x, &mut changed)?)))?;
            changed.then_some(Value::Rec(out, *form))
        }
        Value::Fun(kv, dom) => {
            let out = read_entries(kv, b, |(k, x)| {
                Ok((entry(k, &mut changed)?, entry(x, &mut changed)?))
            })?;
            changed.then_some(Value::Fun(out, *dom))
        }
        Value::LazyFun(id) => match b.lazy_eval()?.fun_built(*id) {
            Some(graph) => read_back(&graph, b)?,
            None => None,
        },
        Value::Lazy(l) => match &**l {
            Lazy::Interval(..) => None,
            Lazy::Held(xs, _) => Some(listed_back(xs, b)?),
            Lazy::Any | Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => {
                return Err(unwritten());
            }
            Lazy::Unreduced(xs, walk, Origin::Enum) => match l.sorted_literal() {
                Some(sorted) => Some(listed_back(sorted, b)?),
                None => {
                    let out = read_entries(xs, b, |x| entry(x, &mut changed))?;
                    let set = Lazy::Unreduced(out, *walk, Origin::Enum);
                    Some(Value::Lazy(LazySet::new(set)))
                }
            },
            Lazy::Perms(_)
            | Lazy::Subset(_)
            | Lazy::FunSet(..)
            | Lazy::RecSet(_)
            | Lazy::Product(_)
            | Lazy::Cup(..)
            | Lazy::Cap(..)
            | Lazy::Diff(..)
            | Lazy::Union(_)
            | Lazy::Filter(_)
            | Lazy::Unreduced(..)
            | Lazy::FailedFilter(..) => {
                let listed = to_set_enum(v.clone(), true, b).map_err(|f| match f {
                    f if f.is_tlc_error() => unwritten(),
                    f => f,
                })?;
                Some(read_back(&listed, b)?.unwrap_or(listed))
            }
        },
    })
}

fn listed_back(xs: &Items<Value>, b: Budget<'_>) -> R<Value> {
    let listed = Value::Set(xs.clone());
    Ok(read_back(&listed, b)?.unwrap_or(listed))
}

fn read_entries<T: Part>(
    xs: &Items<T>,
    b: Budget<'_>,
    mut read: impl FnMut(&T) -> R<T>,
) -> R<Items<T>> {
    let mut out = b.vec(xs.len())?;
    for x in xs.iter() {
        out.push(read(x)?);
    }
    xs.updated(out, b)
}

fn unwritten() -> Fault {
    Fault::unsupported("a stored set that fails as TLC's state queue writes it to disk")
}

/// Records that TLC has listed each filter or union it lists to fingerprint `v`, a value of a
/// state it fingerprints: one the state holds as it is, or as a member of a set, function or held
/// set it lists, but not one a held set was built from, which TLC walks without listing
pub fn fingerprinted(v: &Value) -> R<()> {
    if let Some(order) = v.order() {
        Normalizer::permanent().normalize(order)?;
    }
    crate::val::mark_converted(v);
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::LazyFun(_) => {
            Ok(())
        }
        Value::Misread(m) => fingerprinted(m.look()),
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().try_for_each(fingerprinted),
        Value::Rec(fs, _) => fs.iter().try_for_each(|(_, x)| fingerprinted(x)),
        Value::Fun(kv, _) => kv.iter().try_for_each(|(k, x)| {
            fingerprinted(k)?;
            fingerprinted(x)
        }),
        Value::Lazy(l) => match &**l {
            Lazy::Held(xs, _) => {
                l.mark_permutations_listed();
                xs.iter().try_for_each(fingerprinted)
            }
            Lazy::Unreduced(xs, ..) => xs.iter().try_for_each(fingerprinted),
            // TLC lists none of these to fingerprint the state, so none holds a listing to mark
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
            | Lazy::Cup(..)
            | Lazy::Cap(..)
            | Lazy::Diff(..)
            | Lazy::Union(_)
            | Lazy::Filter(_)
            | Lazy::FailedFilter(..) => Ok(()),
        },
    }
}

/// What every order a value reaches looks like now: how many lists TLC may still normalize,
/// and a hash of the order of each list TLC holds other than sorted, by its place in a fixed
/// walk. A written list TLC has normalized is sorted for good, as a sorted list is. A
/// comparison that normalizes a list in place changes the stamp of every value that shares
/// it, so equal values with equal stamps make every evaluation take the same path,
/// normalizations included
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OrderStamp {
    pending: u64,
    lazy: bool,
    shape: u64,
}

impl OrderStamp {
    /// The stamp of every value of `vs`, in order
    pub fn of_all<'v>(vs: impl IntoIterator<Item = &'v Value>) -> Self {
        let mut walk = StampWalk {
            pending: 0,
            lazy: false,
            place: 0,
            shape: std::hash::DefaultHasher::new(),
        };
        for v in vs {
            walk.value(v);
        }
        Self {
            pending: walk.pending,
            lazy: walk.lazy,
            shape: std::hash::Hasher::finish(&walk.shape),
        }
    }

    /// How many lists TLC holds as written and has not normalized yet
    pub fn pending(&self) -> u64 {
        self.pending
    }

    /// Whether the value holds a lazy set or function, whose listing an evaluation can
    /// change beyond what the stamp sees
    pub fn holds_lazy(&self) -> bool {
        self.lazy
    }
}

/// The [`OrderStamp`] of `v`
pub fn stamp(v: &Value) -> OrderStamp {
    OrderStamp::of_all([v])
}

struct StampWalk {
    pending: u64,
    lazy: bool,
    // each list's place in the walk, which equal values share
    place: u64,
    shape: std::hash::DefaultHasher,
}

impl StampWalk {
    // a sorted list adds nothing to the hash, so the common stamp costs one walk
    fn order(&mut self, o: &Order) {
        self.place += 1;
        let (tag, slots) = match o {
            Order::Sorted => return,
            Order::Written(w) if w.normalized() => return,
            Order::Written(w) => {
                self.pending = self.pending.saturating_add(1);
                match (w.sorted_under(), &w.names) {
                    (Some(_), _) => (2u8, None),
                    (None, Names::Own) => (1, Some(&w.slots)),
                    (None, Names::Shared | Names::Static(_)) => (5, Some(&w.slots)),
                }
            }
            Order::Unbuilt => (3, None),
            Order::Unsortable(_) => (4, None),
        };
        (self.place, tag, slots).hash(&mut self.shape);
    }

    fn handle(&mut self, id: impl Hash) {
        self.lazy = true;
        self.place += 1;
        (self.place, id).hash(&mut self.shape);
    }

    // every part a printer or a later normalization can reach, lazy sets' parts included; a
    // lazy filter or function handle stands for itself, as its parts live in a machine
    fn value(&mut self, v: &Value) {
        match v {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => {}
            // both, as an evaluation under either reading may depend on it
            Value::Misread(m) => {
                2u8.hash(&mut self.shape);
                self.value(m.under(Reading::Own));
                self.value(m.under(Reading::Beside));
            }
            Value::Set(xs) => {
                self.order(xs.order());
                xs.stored().iter().for_each(|x| self.value(x));
            }
            Value::Seq(xs, _) => {
                self.order(xs.order());
                xs.stored().iter().for_each(|x| self.value(x));
            }
            Value::Rec(fs, _) => {
                self.order(fs.order());
                fs.stored().iter().for_each(|(_, x)| self.value(x));
            }
            Value::Fun(kv, _) => {
                self.order(kv.order());
                kv.stored().iter().for_each(|(k, x)| {
                    self.value(k);
                    self.value(x);
                });
            }
            Value::LazyFun(id) => self.handle(id),
            Value::Lazy(l) => {
                self.lazy = true;
                match &**l {
                    Lazy::Filter(id) => self.handle(id),
                    Lazy::Any | Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Interval(..) => {}
                    Lazy::Perms(x) | Lazy::Subset(x) | Lazy::Union(x) | Lazy::Seq(x) => {
                        self.value(x)
                    }
                    Lazy::FunSet(x, y)
                    | Lazy::Cup(x, y, _)
                    | Lazy::Cap(x, y)
                    | Lazy::Diff(x, y) => {
                        self.value(x);
                        self.value(y);
                    }
                    Lazy::Unreduced(xs, _, origin) => {
                        xs.iter().for_each(|m| self.value(m));
                        match origin {
                            Origin::Enum => {}
                            Origin::Filter(x, _) => self.value(x),
                            Origin::Cap(x, y) | Origin::Diff(x, y) => {
                                self.value(x);
                                self.value(y);
                            }
                        }
                    }
                    Lazy::Product(ss) => ss.iter().for_each(|s| self.value(s)),
                    Lazy::RecSet(fs) => fs.iter().for_each(|(_, s)| self.value(s)),
                    Lazy::Held(xs, base) => {
                        xs.iter().for_each(|m| self.value(m));
                        self.value(base);
                    }
                    Lazy::FailedFilter(base, passed, _) => {
                        passed.iter().for_each(|m| self.value(m));
                        self.value(base);
                    }
                }
            }
        }
    }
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
        Value::Misread(m) => visit(m.look())?,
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
        Value::LazyFun(id) => {
            let lazy = b.lazy_eval()?;
            match lazy.fun_graph(*id) {
                Some(graph) => visit(&graph)?,
                None => {
                    lazy.fun_updates(*id).iter().try_for_each(visit)?;
                    visit(&lazy.fun_domain(*id)?)?;
                }
            }
        }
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
        Value::Misread(m) => {
            *v = m.look().clone();
            listed(v, n, b)
        }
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
            // TLC's IntervalValue.fingerPrint asks the size before it walks the members
            if crate::val::oversized_interval(*lo, *hi) {
                crate::listing_size(v, b)?;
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
        Lazy::FailedFilter(_, _, err) => return Err(err.raise(b)),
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
            crate::listing_size(v, b)?;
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
    crate::val::mark_converted(v);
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

// the wire form of an order, one tag byte then its payload; a list's length precedes it, so
// slots carry no count of their own
const WIRE_SORTED: u8 = 0;
const WIRE_WRITTEN: u8 = 1;
const WIRE_WRITTEN_NORMALIZED: u8 = 2;
const WIRE_SHARED_NAMES: u8 = 3;
const WIRE_UNBUILT: u8 = 4;
const WIRE_UNSORTABLE: u8 = 5;

const ERR_EVAL: u8 = 0;
const ERR_METHOD: u8 = 1;
const ERR_SOURCED: u8 = 2;
const ERR_UNDEFINED: u8 = 3;
const ERR_MODULE: u8 = 4;
const ERR_DIVISION_BY_ZERO: u8 = 5;
const ERR_ZERO_POWER: u8 = 6;
const ERR_MODULO: u8 = 7;
const ERR_OVERFLOW: u8 = 8;
const ERR_ASSERT: u8 = 9;
const ERR_EMPTY_SEQUENCE: u8 = 10;
const ERR_NEGATIVE_EXPONENT: u8 = 11;

/// Appends the wire form of `order`, which [`decode_order`] reads back as the same order: a
/// written list keeps whether TLC has normalized it, though not which other holders share
/// its flag, as a decoded value is a new object in the machine that decodes it
pub fn encode_order(order: &Order, out: &mut Vec<u8>) {
    let slots = |out: &mut Vec<u8>, s: &Slots| {
        for &slot in s.as_slice() {
            out.extend_from_slice(&wire_u32(slot).to_le_bytes());
        }
    };
    match order {
        Order::Sorted => out.push(WIRE_SORTED),
        Order::Written(w) if w.normalized() => out.push(WIRE_WRITTEN_NORMALIZED),
        Order::Written(w) => {
            out.push(match w.names {
                Names::Own => WIRE_WRITTEN,
                // the machine that decodes it cannot tell which other records are left
                Names::Shared | Names::Static(_) => WIRE_SHARED_NAMES,
            });
            slots(out, &w.slots);
        }
        Order::Unbuilt => out.push(WIRE_UNBUILT),
        Order::Unsortable(fault) => {
            out.push(WIRE_UNSORTABLE);
            encode_tlc_error(fault, out);
        }
    }
}

/// Reads the order [`encode_order`] wrote for a list of `len` entries, advancing `input` past
/// it
pub fn decode_order(input: &mut &[u8], len: usize, b: Budget<'_>) -> R<Order> {
    let slots = |input: &mut &[u8]| -> R<Slots> {
        let mut out = b.vec(len)?;
        for _ in 0..len {
            out.push(read_u32(input)? as usize);
        }
        Slots::visiting(out)
    };
    Ok(match read_u8(input)? {
        WIRE_SORTED => Order::Sorted,
        WIRE_WRITTEN => Order::written(slots(input)?),
        WIRE_SHARED_NAMES => Order::shared_names(slots(input)?),
        WIRE_WRITTEN_NORMALIZED => Order::written_normalized(len),
        WIRE_UNBUILT => Order::Unbuilt,
        WIRE_UNSORTABLE => Order::Unsortable(decode_tlc_error(input)?),
        tag => return Err(corrupt(format!("order tag {tag}"))),
    })
}

/// Advances `input` past the order [`encode_order`] wrote for a list of `len` entries, and
/// tells whether it is [`Order::Sorted`]
pub fn skip_order(input: &mut &[u8], len: usize) -> R<bool> {
    let tag = read_u8(input)?;
    match tag {
        WIRE_SORTED | WIRE_WRITTEN_NORMALIZED | WIRE_UNBUILT => {}
        WIRE_WRITTEN | WIRE_SHARED_NAMES => {
            take(input, len.saturating_mul(4))?;
        }
        WIRE_UNSORTABLE => {
            decode_tlc_error(input)?;
        }
        tag => return Err(corrupt(format!("order tag {tag}"))),
    }
    Ok(tag == WIRE_SORTED)
}

/// Appends the wire form of a TLC error a value defers, which [`decode_tlc_error`] reads back
pub fn encode_tlc_error(err: &TlcError, out: &mut Vec<u8>) {
    let (tag, msg) = match err {
        TlcError::Eval(m) => (ERR_EVAL, m),
        TlcError::Method(m) => (ERR_METHOD, m),
        TlcError::Sourced(m) => (ERR_SOURCED, m),
        TlcError::Undefined(m) => (ERR_UNDEFINED, m),
        TlcError::Module(m) => (ERR_MODULE, m),
        TlcError::Arithmetic(op, m) => (
            match op {
                ArithmeticFault::DivisionByZero => ERR_DIVISION_BY_ZERO,
                ArithmeticFault::NegativeExponent => ERR_NEGATIVE_EXPONENT,
                ArithmeticFault::ZeroPower => ERR_ZERO_POWER,
                ArithmeticFault::InvalidModulo => ERR_MODULO,
            },
            m,
        ),
        TlcError::EmptySequence(m) => (ERR_EMPTY_SEQUENCE, m),
        TlcError::Overflow(m) => (ERR_OVERFLOW, m),
        TlcError::Assert(m) => (ERR_ASSERT, m),
    };
    out.push(tag);
    out.extend_from_slice(&wire_u32(msg.len()).to_le_bytes());
    out.extend_from_slice(msg.as_bytes());
}

/// Reads the TLC error [`encode_tlc_error`] wrote, advancing `input` past it
pub fn decode_tlc_error(input: &mut &[u8]) -> R<TlcError> {
    let tag = read_u8(input)?;
    let len = read_u32(input)? as usize;
    let msg = std::str::from_utf8(take(input, len)?)
        .map_err(|_| corrupt("error message".into()))?
        .to_owned();
    Ok(match tag {
        ERR_EVAL => TlcError::Eval(msg),
        ERR_METHOD => TlcError::Method(msg),
        ERR_SOURCED => TlcError::Sourced(msg),
        ERR_UNDEFINED => TlcError::Undefined(msg),
        ERR_MODULE => TlcError::Module(msg),
        ERR_DIVISION_BY_ZERO => TlcError::Arithmetic(ArithmeticFault::DivisionByZero, msg),
        ERR_NEGATIVE_EXPONENT => TlcError::Arithmetic(ArithmeticFault::NegativeExponent, msg),
        ERR_ZERO_POWER => TlcError::Arithmetic(ArithmeticFault::ZeroPower, msg),
        ERR_MODULO => TlcError::Arithmetic(ArithmeticFault::InvalidModulo, msg),
        ERR_EMPTY_SEQUENCE => TlcError::EmptySequence(msg),
        ERR_OVERFLOW => TlcError::Overflow(msg),
        ERR_ASSERT => TlcError::Assert(msg),
        tag => return Err(corrupt(format!("error tag {tag}"))),
    })
}

// a list of 2^32 entries or more would outgrow any machine the interpreter runs on
fn wire_u32(n: usize) -> u32 {
    u32::try_from(n).expect("a list length or slot fits in 32 bits")
}

fn take<'a>(input: &mut &'a [u8], n: usize) -> R<&'a [u8]> {
    if input.len() < n {
        return Err(corrupt("truncated input".into()));
    }
    let (head, rest) = input.split_at(n);
    *input = rest;
    Ok(head)
}

fn read_u8(input: &mut &[u8]) -> R<u8> {
    Ok(take(input, 1)?[0])
}

fn read_u32(input: &mut &[u8]) -> R<u32> {
    let b = take(input, 4)?;
    Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
}

fn corrupt(what: String) -> Fault {
    Fault::unsupported(format!("corrupt wire encoding: {what}"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Interner, Walk};

    #[test]
    fn speculative_normalization_preserves_observable_order() {
        let journal = OrderLog::default();
        let b = Budget::TLC32_TEST.with_order_log(&journal);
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

    /// Java sorts the one array of names under every record that holds it. The record it was
    /// sorted for reads as it should, and another one only where two fields hold one value
    #[test]
    fn a_shared_array_of_names_is_sorted_for_its_first_record() {
        let journal = OrderLog::default();
        let b = Budget::TLC32_TEST.with_order_log(&journal);
        let atoms = Interner::default();
        let (a, k, z) = (atoms.atom("a"), atoms.atom("k"), atoms.atom("z"));
        // the names as built, whose sorted order gives `a` the value of `k`, `k` that of `z`
        // and `z` that of `a`
        let record = |names: &SharedNames, built: [i64; 3]| {
            let fields = [&k, &z, &a].into_iter().cloned();
            let fields = fields.zip(built.map(Value::Int)).collect();
            Value::sharing_record(fields, names, b).unwrap()
        };
        let json = |v: &Value| crate::formats::to_json(v, b).unwrap();
        let field = |v: &Value, name: &Atom| v.select(&Value::Str(name.clone()), b).unwrap();

        let names = SharedNames::default();
        let (one, other) = (record(&names, [1, 2, 3]), record(&names, [7, 7, 9]));
        assert!(one.order().unwrap().shares_names());
        journal.isolated(|| {
            one.deep_normalize(b).unwrap();
            assert!(names.sorted());
        });
        // the log puts the array back with the record
        assert!(!names.sorted());
        assert_eq!(json(&one), r#"{"k":1,"z":2,"a":3}"#);
        assert_eq!(json(&other), r#"{"k":7,"z":7,"a":9}"#);

        one.deep_normalize(b).unwrap();
        assert!(names.sorted());
        assert!(!one.order().unwrap().shares_names());
        assert_eq!(json(&one), r#"{"a":3,"k":1,"z":2}"#);

        // `k` stands beside the value of `z`, which is its own too
        assert!(other.order().unwrap().shares_names());
        assert_eq!(other.domain(b).unwrap(), one.domain(b).unwrap());
        assert_eq!(field(&other, &k), Value::Int(7));
        names.check().unwrap();
        // a new value stands beside its name in a copy, and the other names stay as they were
        let Value::Rec(fields, form) = &other else {
            panic!("a record")
        };
        let entries = b.vec_of(fields.stored()).unwrap();
        let changed = Value::Rec(fields.updated_at(0, entries, b).unwrap(), *form);
        assert_eq!(field(&changed, &a), Value::Int(9));
        names.check().unwrap();
        names.rehearse(|| {
            // what TLC reads for `z` stands beside its name, and only a look into it is refused
            let Value::Misread(read) = field(&changed, &z) else {
                panic!("a misread field")
            };
            assert_ne!(read.under(Reading::Own), read.under(Reading::Beside));
            names.check().unwrap();
            read.look();
            names.check().unwrap_err();
        });
        names.check().unwrap();
        assert!(other.deep_normalize(b).unwrap_err().is_refusal());
        names.check().unwrap_err();

        // one made later, whose three values are one, reads as it should throughout
        let names = SharedNames::default();
        record(&names, [1, 2, 3]).deep_normalize(b).unwrap();
        let same = record(&names, [5, 5, 5]);
        assert_eq!(json(&same), r#"{"a":5,"k":5,"z":5}"#);
        same.deep_normalize(b).unwrap();
        names.check().unwrap();
    }

    // the lazy variant a case wraps its record in, drawn from an exhaustive match so a new
    // variant must say whether settling reaches into it
    fn lazy_kind(v: &Value) -> &'static str {
        let Value::Lazy(l) = v else {
            return "strict";
        };
        match &**l {
            Lazy::Perms(_) => "perms",
            Lazy::Subset(_) => "subset",
            Lazy::Union(_) => "union",
            Lazy::FunSet(..) => "funset",
            Lazy::RecSet(_) => "recset",
            Lazy::Product(_) => "product",
            Lazy::Cup(..) => "cup",
            Lazy::Cap(..) => "cap",
            Lazy::Diff(..) => "diff",
            Lazy::Held(..) => "held",
            Lazy::FailedFilter(..) => "failed filter",
            Lazy::Unreduced(_, _, Origin::Enum) => "enum",
            Lazy::Unreduced(_, _, Origin::Filter(..)) => "unreduced filter",
            Lazy::Unreduced(_, _, Origin::Cap(..)) => "unreduced cap",
            Lazy::Unreduced(_, _, Origin::Diff(..)) => "unreduced diff",
            // a Java user value, which deepNormalize leaves as it is
            Lazy::Seq(_) => "user value",
            // a handle into the machine that built it, settled by the interpreter's tests
            Lazy::Filter(_) => "machine handle",
            // no part of these is a list
            Lazy::Any | Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Interval(..) => "no parts",
        }
    }

    #[test]
    fn settle_reaches_a_written_record_under_every_lazy_set() {
        let b = Budget::TLC32_TEST;
        let names = Interner::default();
        let (a, z) = (names.atom("a"), names.atom("z"));
        let rec = || {
            Value::insertion_record(
                vec![(z.clone(), Value::Int(1)), (a.clone(), Value::Int(2))],
                b,
            )
            .unwrap()
        };
        let set = |v: Value| Value::Set(b.items(vec![v]).unwrap());
        let lazy = |l: Lazy| Value::Lazy(LazySet::new(l));
        let ints = || lazy(Lazy::Interval(1, 2));
        let cases = [
            lazy(Lazy::Perms(set(rec()))),
            lazy(Lazy::Subset(set(rec()))),
            lazy(Lazy::Union(set(set(rec())))),
            lazy(Lazy::FunSet(set(rec()), ints())),
            lazy(Lazy::RecSet(vec![(a.clone(), set(rec()))])),
            lazy(Lazy::Product(vec![ints(), set(rec())])),
            lazy(Lazy::cup(set(rec()), ints())),
            lazy(Lazy::Cap(ints(), set(rec()))),
            lazy(Lazy::Diff(set(rec()), ints())),
            lazy(Lazy::Held(
                b.items(vec![Value::Int(1)]).unwrap(),
                set(rec()),
            )),
            lazy(Lazy::FailedFilter(
                set(rec()),
                b.items(vec![]).unwrap(),
                crate::FilterFailure::new(TlcError::Eval("e".into())),
            )),
            lazy(Lazy::Unreduced(
                b.items(vec![rec()]).unwrap(),
                Walk::Sorted,
                Origin::Enum,
            )),
            lazy(Lazy::Unreduced(
                b.items(vec![]).unwrap(),
                Walk::Sorted,
                Origin::Filter(set(rec()), Default::default()),
            )),
            lazy(Lazy::Unreduced(
                b.items(vec![]).unwrap(),
                Walk::Sorted,
                Origin::Cap(set(rec()), ints()),
            )),
            lazy(Lazy::Unreduced(
                b.items(vec![]).unwrap(),
                Walk::Sorted,
                Origin::Diff(set(rec()), ints()),
            )),
        ];
        let mut kinds = Vec::new();
        for v in cases {
            let kind = lazy_kind(&v);
            kinds.push(kind);
            assert_eq!(stamp(&v).pending(), 1, "{kind} before");
            let settled = settle(v.clone(), b).unwrap();
            assert_eq!(stamp(&settled).pending(), 0, "{kind} settled");
            // in place, as TLC sorts the one Java object every holder shares
            assert_eq!(stamp(&v).pending(), 0, "{kind} shared");
        }
        assert_eq!(kinds.len(), 15);
        // `Seq(S)` is a user value, which TLC does not normalize through
        let user = lazy(Lazy::Seq(set(rec())));
        assert_eq!(lazy_kind(&user), "user value");
        assert_eq!(stamp(&settle(user, b).unwrap()).pending(), 1);
    }

    #[test]
    fn insertion_slots_must_be_a_permutation() {
        let b = Budget::TLC32_TEST;
        assert_eq!(Slots::invert(&[2, 0, 1], b).unwrap().as_slice(), [1, 2, 0]);
        assert!(Slots::invert(&[1, 1], b).is_err());
        assert!(Slots::invert(&[0, 2], b).is_err());
    }

    // what a holder of the order can observe of it
    fn observable(o: &Order) -> (Option<Vec<usize>>, bool, bool, bool, bool, String) {
        (
            o.visiting().map(<[usize]>::to_vec),
            o.is_sorted(),
            o.is_written(),
            o.is_pending(),
            o.is_unbuilt(),
            format!("{:?}", o.sort_fault()),
        )
    }

    #[test]
    fn every_order_survives_the_wire() {
        let b = Budget::TLC32_TEST;
        let slots = || Slots::visiting(vec![2, 0, 1]).unwrap();
        let normalized = Order::written(slots());
        Normalizer::permanent().normalize(&normalized).unwrap();
        let arithmetic = [
            ArithmeticFault::DivisionByZero,
            ArithmeticFault::NegativeExponent,
            ArithmeticFault::ZeroPower,
            ArithmeticFault::InvalidModulo,
        ];
        let mut orders = vec![
            Order::Sorted,
            Order::written(slots()),
            normalized,
            Order::Unbuilt,
        ];
        orders.extend(
            [
                TlcError::Eval("e".into()),
                TlcError::Method("m".into()),
                TlcError::Sourced("s".into()),
                TlcError::Undefined("u".into()),
                TlcError::Module("d".into()),
                TlcError::Overflow("o".into()),
                TlcError::Assert("a".into()),
            ]
            .into_iter()
            .chain(arithmetic.map(|op| TlcError::Arithmetic(op, "x".into())))
            .map(Order::Unsortable),
        );
        // each variant, and each state of a written order, is among the samples
        let mut kinds = orders
            .iter()
            .map(|o| match o {
                Order::Sorted => 0,
                Order::Written(w) if w.normalized() => 1,
                Order::Written(_) => 2,
                Order::Unbuilt => 3,
                Order::Unsortable(_) => 4,
            })
            .collect::<Vec<_>>();
        kinds.dedup();
        assert_eq!(kinds, [0, 2, 1, 3, 4]);
        let mut wire = Vec::new();
        for o in &orders {
            encode_order(o, &mut wire);
        }
        let mut skipped = wire.as_slice();
        let mut input = wire.as_slice();
        for o in &orders {
            let sorted = skip_order(&mut skipped, 3).unwrap();
            let back = decode_order(&mut input, 3, b).unwrap();
            assert_eq!(observable(&back), observable(o));
            assert_eq!(sorted, o.is_sorted());
            assert_eq!(input.len(), skipped.len());
        }
        assert!(input.is_empty());
        // a decoded order is checked to be a permutation
        let mut bad = vec![WIRE_WRITTEN];
        for slot in [0u32, 0, 1] {
            bad.extend_from_slice(&slot.to_le_bytes());
        }
        assert!(decode_order(&mut bad.as_slice(), 3, b).is_err());
        assert!(decode_order(&mut [9u8].as_slice(), 0, b).is_err());
    }
}
