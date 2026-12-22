//! TLC function receivers, domain order evidence, lookup and domain comparison shared by every
//! engine.
//!
//! A function graph is stored with its keys in TLC's normalized order whenever TLC has one:
//! - [`DomainOrder::Normalized`]: TLC holds the function normalized and a constructor checked
//!   the storage order against TLC's comparisons ([`Items::normalized_graph`])
//! - [`DomainOrder::Insertion`]: TLC still holds the construction order, which the graph keeps
//!   as a permutation, and running TLC's own normalization on it succeeds
//!   ([`Items::insertion_graph`])
//! - [`DomainOrder::Failed`]: TLC's normalization of the construction order raises, so the
//!   graph keeps that order and the deferred error
//! - [`DomainOrder::Unchecked`]: a constructor whose keys came from a domain TLC already
//!   normalized (a set listing, a sorted decoder array) and that carries no evidence
//!
//! [`FcnKind`] is the Java receiver class, which decides conversions and directional equality.
//! It is independent of the order, and [`FcnSpec`] pairs the two.
use std::borrow::Cow;
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};

use crate::order::{Order, OrderLog, Slots};
use crate::{
    Budget, Dom, Items, LazySet, RecordForm, RuntimeClass, Value, cmp, eq, model_type, try_sort_by,
};
use warpspec_value::{Fault, R};

/// What is known about the order of a function graph's domain, independent of its layout
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum DomainOrder {
    /// TLC holds the domain normalized and the storage order was checked against TLC's
    /// comparisons
    Normalized,
    /// TLC still holds the construction order, and normalizing it succeeds
    Insertion,
    /// Normalizing the construction order raises a deferred comparison error
    Failed,
    /// The keys came from a domain TLC normalized, but no comparison checked the layout
    Unchecked,
}

/// The Java class that receives equality, comparison and conversion calls
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum FcnKind {
    /// `TupleValue`: `toTuple()` always succeeds, `toRcd()` only when empty
    Tuple,
    /// `RecordValue`: `equals` and `compareTo` convert the other operand with `toRcd()` first
    Record,
    /// `FcnRcdValue` with an interval domain: `toRcd()` fails even when empty
    IntervalFcn,
    /// `FcnRcdValue` with an explicit key array
    DomainFcn,
}

impl FcnKind {
    /// Whether `toFcnRcd()` carries an `IntervalValue` domain, which compares only integers
    pub fn has_interval(self) -> bool {
        matches!(self, Self::Tuple | Self::IntervalFcn)
    }
}

/// The receiver class of a function and the evidence about its domain order
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct FcnSpec {
    /// The Java receiver class
    pub kind: FcnKind,
    /// The current order of the domain
    pub order: DomainOrder,
}

/// The conversions TLC's sets of tuples, sequences and records make of a function
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FcnDomain {
    /// `toTuple` succeeds: the domain is `1..n`, including empty
    pub tuple: bool,
    /// `toRcd` succeeds: not an interval function, and every key is a string
    pub record: bool,
    /// Every key is an integer, so a set of tuples finds the function outside it
    pub ints: bool,
}

impl FcnDomain {
    /// The conversions of a function of receiver class `kind` with domain `keys`
    pub fn of<'a>(keys: impl IntoIterator<Item = &'a Value>, kind: FcnKind) -> Self {
        let (mut ints, mut all_strs, mut all_ints) = (Vec::new(), true, true);
        for k in keys {
            match k {
                Value::Int(i) => {
                    ints.push(*i);
                    all_strs = false;
                }
                Value::Str(_) => all_ints = false,
                _ => (all_ints, all_strs) = (false, false),
            }
        }
        ints.sort_unstable();
        Self {
            tuple: all_ints && ints.iter().zip(1..).all(|(&k, i)| k == i),
            record: kind != FcnKind::IntervalFcn && all_strs,
            ints: all_ints,
        }
    }

    /// The conversions of a materialized function, or None for any other value
    pub fn of_value(v: &Value) -> Option<Self> {
        let kind = v.fcn_spec()?.kind;
        Some(match v {
            Value::Fun(kv, _) => Self::of(kv.iter().map(|(k, _)| k), kind),
            Value::Seq(xs, _) => Self {
                tuple: true,
                record: xs.is_empty() && kind != FcnKind::IntervalFcn,
                ints: true,
            },
            Value::Rec(fs, _) => Self {
                tuple: fs.is_empty(),
                record: true,
                ints: fs.is_empty(),
            },
            _ => return None,
        })
    }
}

/// `FcnRcdValue.selectBinarySearch` searches linearly below this many keys
pub const LINEAR_SEARCH_THRESHOLD: usize = 32;

/// How `FcnRcdValue.select` visits a domain
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LookupStrategy {
    /// `selectLinearSearch`: `domain[i].equals(arg)` in snapshot order until the first match
    Linear,
    /// `Arrays.binarySearch` with `domain[mid].compareTo(arg)`, then `domain[mid].equals(arg)`
    Binary,
}

impl LookupStrategy {
    /// The strategy TLC takes for `len` keys whose order is `order`: binary search only on a
    /// normalized domain of at least [`LINEAR_SEARCH_THRESHOLD`] keys
    pub fn of(len: usize, order: DomainOrder) -> Self {
        match order {
            DomainOrder::Normalized | DomainOrder::Unchecked if len >= LINEAR_SEARCH_THRESHOLD => {
                Self::Binary
            }
            DomainOrder::Normalized
            | DomainOrder::Unchecked
            | DomainOrder::Insertion
            | DomainOrder::Failed => Self::Linear,
        }
    }

    /// The canonical index TLC's `select` finds `arg` at among `len` keys, `key(i)` giving the
    /// key at canonical slot `i` and `snapshot` the canonical slots in iteration order
    pub fn find<'k>(
        self,
        len: usize,
        snapshot: Option<&[usize]>,
        key: impl Fn(usize) -> Cow<'k, Value>,
        arg: &Value,
        b: Budget<'_>,
    ) -> R<Option<usize>> {
        match self {
            Self::Linear => {
                for i in 0..len {
                    b.tick()?;
                    let slot = snapshot.map_or(i, |s| s[i]);
                    if eq(&key(slot), arg, b)? {
                        return Ok(Some(slot));
                    }
                }
                Ok(None)
            }
            Self::Binary => {
                let (mut lo, mut hi) = (0, len);
                while lo < hi {
                    b.tick()?;
                    // Arrays.binarySearch keeps an inclusive upper bound
                    let mid = lo + (hi - lo - 1) / 2;
                    let k = key(mid);
                    match cmp(&k, arg, b)? {
                        Ordering::Less => lo = mid + 1,
                        Ordering::Greater => hi = mid,
                        Ordering::Equal => return Ok(eq(&k, arg, b)?.then_some(mid)),
                    }
                }
                Ok(None)
            }
        }
    }
}

impl<T> Items<T> {
    /// Entries already in the order `cmp` sorted them into inside this crate
    pub(crate) fn normalized_domain(entries: Vec<T>, b: Budget<'_>) -> R<Self> {
        let n = entries.len();
        b.entries(entries, Order::written_normalized(n))
    }

    /// The evidence this graph carries about its domain order
    pub fn domain_order(&self) -> DomainOrder {
        self.order().domain_order()
    }
}

impl<T: Clone> Items<(Value, T)> {
    /// A graph whose keys come from a domain TLC normalized, stored in the order TLC's
    /// comparisons give them. A pair TLC compares in only one direction is ordered by that
    /// direction; a pair neither direction orders, or two that disagree, leaves the order
    /// unknown and refuses rather than guess
    pub fn normalized_graph(entries: Vec<(Value, T)>, b: Budget<'_>) -> R<Self> {
        let keys: Vec<&Value> = entries.iter().map(|(k, _)| k).collect();
        let order = tlc_order(&keys, b)?;
        let sorted = b.collect(order.into_iter().map(|i| entries[i].clone()))?;
        Self::normalized_domain(sorted, b)
    }

    /// A graph TLC holds in construction order (`@@`, `:>`, `EXCEPT` of such a function),
    /// stored sorted by TLC's own normalization with the construction order kept, or in
    /// construction order with the error that normalization raises
    pub fn insertion_graph(entries: Vec<(Value, T)>, b: Budget<'_>) -> R<Self> {
        match prepare_insertion(entries, b)? {
            PreparedGraph::Failed(kv) => Ok(kv),
            PreparedGraph::Sorted(kv, slots) => {
                let order = graph_order(&kv, slots);
                b.entries(kv, order)
            }
        }
    }

    /// How TLC's `select` visits this graph
    pub fn lookup_strategy(&self) -> LookupStrategy {
        LookupStrategy::of(self.len(), self.domain_order())
    }

    /// TLC's `select` of `key`: the image of the key it finds, None outside the domain, and
    /// the error TLC raises comparing `key` with the keys it visits
    pub fn apply_const(&self, key: &Value, b: Budget<'_>) -> R<Option<&T>> {
        Ok(self.lookup_slot(key, b)?.map(|i| &self[i].1))
    }

    /// [`Items::apply_const`] as the storage position of the entry TLC finds
    pub fn lookup_slot(&self, key: &Value, b: Budget<'_>) -> R<Option<usize>> {
        self.lookup_strategy().find(
            self.len(),
            self.order().visiting(),
            |i| Cow::Borrowed(&self[i].0),
            key,
            b,
        )
    }
}

/// The positions of `keys` in the order TLC's comparisons give them, refusing where TLC's
/// order is not determined: a pair neither direction compares, two directions that disagree,
/// or two keys TLC finds equal
pub fn tlc_order(keys: &[&Value], b: Budget<'_>) -> R<Vec<usize>> {
    // establishing an order must not publish normalization TLC performed elsewhere
    let b = b.for_storage();
    let mut order = b.collect(0..keys.len())?;
    let homogeneous = keys.iter().all(|k| matches!(k, Value::Int(_)))
        || keys.iter().all(|k| matches!(k, Value::Bool(_)))
        || keys.iter().all(|k| matches!(k, Value::Str(_)));
    try_sort_by(&mut order, b, |&i, &j| {
        if homogeneous {
            return cmp(keys[i], keys[j], b);
        }
        directed(keys[i], keys[j], b)
    })?;
    for w in order.windows(2) {
        b.tick()?;
        if directed(keys[w[0]], keys[w[1]], b)? != Ordering::Less {
            return Err(Fault::unsupported(
                "two keys of a function domain that TLC finds equal",
            ));
        }
    }
    Ok(order)
}

// the order of a pair TLC may have compared in either direction
fn directed(x: &Value, y: &Value, b: Budget<'_>) -> R<Ordering> {
    let unknown = || Fault::unsupported("TLC's order of two function keys is not determined");
    let settle = |r: R<Ordering>| match r {
        Ok(o) => Ok(Some(o)),
        Err(f) if f.is_tlc_error() => Ok(None),
        Err(f) => Err(f),
    };
    match (settle(cmp(x, y, b))?, settle(cmp(y, x, b))?) {
        (Some(o), Some(r)) if o == r.reverse() => Ok(o),
        (Some(o), None) => Ok(o),
        (None, Some(r)) => Ok(r.reverse()),
        _ => Err(unknown()),
    }
}

/// The order TLC holds a graph built in the order `slots` gives in: as built, unless it was
/// built sorted, is short enough to search linearly anyway and has no key a normalization
/// would change, when only the evidence that TLC normalized it is kept
pub(crate) fn graph_order<T>(kv: &[(Value, T)], slots: Slots) -> Order {
    let canonical = kv.len() < LINEAR_SEARCH_THRESHOLD
        && slots.is_identity()
        && !kv.iter().any(|(k, _)| k.contains_mutable_order());
    if canonical {
        Order::written_normalized(kv.len())
    } else {
        Order::written(slots)
    }
}

pub(crate) enum PreparedGraph<T> {
    Sorted(Vec<(Value, T)>, Slots),
    Failed(Items<(Value, T)>),
}

// FcnRcdValue.normalize: move the minimum to slot zero, comparing slot zero against each
// later key, then insert each remaining key with itself as the receiver. Record and tuple
// comparisons can fail in only one direction, so the receiver matters
fn tlc_normalize(
    indices: &mut [usize],
    mut compare: impl FnMut(usize, usize) -> R<Ordering>,
) -> R<()> {
    for i in 1..indices.len() {
        if compare(indices[0], indices[i])?.is_gt() {
            indices.swap(0, i);
        }
    }
    for i in 2..indices.len() {
        let mut j = i;
        while j > 0 && compare(indices[j], indices[j - 1])?.is_lt() {
            indices.swap(j, j - 1);
            j -= 1;
        }
    }
    Ok(())
}

pub(crate) fn prepare_insertion<T: Clone>(
    entries: Vec<(Value, T)>,
    b: Budget<'_>,
) -> R<PreparedGraph<T>> {
    // storage order must not publish the effects of TLC comparisons
    let b = b.for_storage();
    let mut indices = b.collect(0..entries.len())?;
    let compare = |i: usize, j: usize| {
        b.tick()?;
        let order = cmp(&entries[i].0, &entries[j].0, b)?;
        if i != j && order.is_eq() {
            return Err(Fault::unsupported("duplicate keys in a function snapshot"));
        }
        Ok(order)
    };
    // keys of one scalar kind always compare, so any sort meets the same order and errors
    let homogeneous = entries.iter().all(|(k, _)| matches!(k, Value::Int(_)))
        || entries.iter().all(|(k, _)| matches!(k, Value::Str(_)))
        || entries.iter().all(|(k, _)| matches!(k, Value::Bool(_)));
    let sorted = if homogeneous {
        try_sort_by(&mut indices, b, |&i, &j| compare(i, j))
    } else {
        tlc_normalize(&mut indices, compare)
    };
    if let Err(fault) = sorted {
        // a snapshot can inspect the range without ever comparing the keys
        let fault = fault
            .into_deferred()
            .map_err(warpspec_value::Refusal::into_fault)?;
        // an incomparable pair may have stopped TLC sorting before a later duplicate
        try_sort_by(&mut indices, b, |&i, &j| {
            Ok(entries[i].0.cmp(&entries[j].0))
        })?;
        if indices
            .windows(2)
            .any(|w| entries[w[0]].0 == entries[w[1]].0)
        {
            return Err(Fault::unsupported("duplicate keys in a function snapshot"));
        }
        return Ok(PreparedGraph::Failed(
            b.entries(entries, Order::Unsortable(fault))?,
        ));
    }
    let order = Slots::invert(&indices, b)?;
    let sorted = b.collect(indices.into_iter().map(|i| entries[i].clone()))?;
    Ok(PreparedGraph::Sorted(sorted, order))
}

impl FcnSpec {
    /// A receiver whose domain order needs no key comparison: a tuple, an interval function,
    /// or a record ordered by name rank
    pub const fn normalized(kind: FcnKind) -> Self {
        Self {
            kind,
            order: DomainOrder::Normalized,
        }
    }

    /// Whether TLC's normalization of a domain with keys `keys` in storage order raises.
    /// A layout without evidence is checked both ways round, and a pair that compares only
    /// one way refuses, as the direction TLC took is not known
    pub fn sort_stops(self, keys: &[&Value], b: Budget<'_>) -> R<bool> {
        match self.order {
            DomainOrder::Failed => Ok(true),
            DomainOrder::Normalized => Ok(false),
            DomainOrder::Insertion => {
                if b.immutable_order {
                    return Err(Fault::unsupported(
                        "function or record normalization depends on evaluation order",
                    ));
                }
                Ok(false)
            }
            DomainOrder::Unchecked => layout_sort_stops(keys, b),
        }
    }

    /// Whether TLC's equality of a function of this class with domain `xs` and one of class
    /// `other` with domain `ys` raises before it reaches any image: the record conversion,
    /// either normalization, an interval domain meeting a non-integer, or the first pair of
    /// keys, walked in TLC's order, that it cannot compare
    pub fn domains_stop(self, xs: &[&Value], other: Self, ys: &[&Value], b: Budget<'_>) -> R<bool> {
        if self.kind == FcnKind::Record
            && !xs.is_empty()
            && !FcnDomain::of(ys.iter().copied(), other.kind).record
        {
            return Ok(true);
        }
        if self.sort_stops(xs, b)? || other.sort_stops(ys, b)? {
            return Ok(true);
        }
        if xs.len() != ys.len() {
            return Ok(false);
        }
        let ints = |ks: &[&Value]| ks.iter().all(|k| matches!(k, Value::Int(_)));
        if self.kind.has_interval() && !ints(ys) || other.kind.has_interval() && !ints(xs) {
            return Ok(true);
        }
        let (p, q) = (tlc_order(xs, b)?, tlc_order(ys, b)?);
        b.isolated(|b| {
            for (&i, &j) in p.iter().zip(&q) {
                b.tick()?;
                match eq(xs[i], ys[j], b) {
                    Ok(true) => {}
                    Ok(false) => return Ok(false),
                    Err(f) if f.is_tlc_error() => return Ok(true),
                    Err(f) => return Err(f),
                }
            }
            Ok(false)
        })
    }
}

/// Whether TLC's normalization of a layout without evidence raises: keys of one scalar kind
/// never do, a pair that fails both ways always does, and a pair that fails one way only
/// refuses
pub fn layout_sort_stops(keys: &[&Value], b: Budget<'_>) -> R<bool> {
    if keys.len() < 2
        || keys.iter().all(|k| matches!(k, Value::Int(_)))
        || keys.iter().all(|k| matches!(k, Value::Str(_)))
        || keys.iter().all(|k| matches!(k, Value::Bool(_)))
    {
        return Ok(false);
    }
    let b = b.for_storage();
    let fails = |x: &Value, y: &Value| match cmp(x, y, b) {
        Ok(_) => Ok(false),
        Err(f) if f.is_tlc_error() => Ok(true),
        Err(f) => Err(f),
    };
    let mut stops = false;
    for (i, &k) in keys.iter().enumerate() {
        for &other in &keys[..i] {
            b.tick()?;
            match (fails(k, other)?, fails(other, k)?) {
                (true, true) => stops = true,
                (false, false) => {}
                _ => {
                    return Err(Fault::unsupported(
                        "whether TLC can sort this domain depends on its construction order",
                    ));
                }
            }
        }
    }
    Ok(stops)
}

impl Budget<'_> {
    /// Run a speculative operation without publishing normalization to aliases
    pub(crate) fn isolated<T>(self, f: impl FnOnce(Budget<'_>) -> T) -> T {
        let log = OrderLog::default();
        log.isolated(|| f(self.with_order_log(&log)))
    }
}

/// Why `TupleValue.apply` or `RecordValue.apply` rejected a lookup, which determines which
/// value TLC formats in the error message
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SelectMiss {
    /// The key had the wrong kind (a non-integer for a tuple or a non-string for a record):
    /// TLC formats only the key, never the receiver
    WrongKeyKind,
    /// The key had the right kind (an integer for a tuple or a string for a record) but was
    /// outside the domain: TLC formats the receiver and prints the scalar key directly
    OutOfDomain,
}

impl Value {
    /// The receiver class and domain evidence of a materialized function, None otherwise
    pub fn fcn_spec(&self) -> Option<FcnSpec> {
        let normalized = |kind| FcnSpec {
            kind,
            order: DomainOrder::Normalized,
        };
        Some(match self {
            Self::Seq(_, Dom::Tuple) | Self::Fun(_, Dom::Tuple) => normalized(FcnKind::Tuple),
            Self::Seq(_, Dom::Interval) | Self::Fun(_, Dom::Interval) => {
                normalized(FcnKind::IntervalFcn)
            }
            Self::Rec(fs, RecordForm::Record) => FcnSpec {
                kind: FcnKind::Record,
                order: match fs.domain_order() {
                    // record fields are ordered by name rank, which needs no key comparison
                    DomainOrder::Unchecked => DomainOrder::Normalized,
                    order => order,
                },
            },
            Self::Seq(xs, Dom::Listed | Dom::Unbuilt) => FcnSpec {
                kind: FcnKind::DomainFcn,
                order: xs.domain_order(),
            },
            Self::Rec(fs, RecordForm::Function) => FcnSpec {
                kind: FcnKind::DomainFcn,
                order: fs.domain_order(),
            },
            Self::Fun(kv, Dom::Listed | Dom::Unbuilt) => FcnSpec {
                kind: FcnKind::DomainFcn,
                order: kv.domain_order(),
            },
            _ => return None,
        })
    }

    /// TLC's `select` of `arg` on a function-like value, as the position of the entry it finds
    /// in storage order (the order [`Value::graph`] lists), None outside the domain, and the
    /// error TLC raises comparing `arg` with the keys it visits. Every engine's lookup goes
    /// through this: `TupleValue` and `RecordValue` test the argument's kind, and a function
    /// TLC holds with an explicit key array visits its keys as [`LookupStrategy`] says
    pub fn select_slot(&self, arg: &Value, b: Budget<'_>) -> R<Option<usize>> {
        if let Some(message) = self.receiver_kind_error(arg) {
            return Err(Fault::eval(message));
        }
        let listed = match self.fcn_spec() {
            Some(FcnSpec {
                kind: FcnKind::DomainFcn,
                order,
            }) => Some(order),
            _ => None,
        };
        match self {
            Self::Fun(kv, _) => kv.lookup_slot(arg, b),
            Self::Seq(xs, _) => match (arg, listed) {
                // integer keys meet an integer without error in any order
                (Value::Int(i), _) => Ok(usize::try_from(*i)
                    .ok()
                    .and_then(|i| i.checked_sub(1))
                    .filter(|&i| i < xs.len())),
                (_, Some(order)) => LookupStrategy::of(xs.len(), order).find(
                    xs.len(),
                    xs.order().visiting(),
                    |i| Cow::Owned(Value::Int(i as i64 + 1)),
                    arg,
                    b,
                ),
                _ if xs.is_empty() => Ok(None),
                (Value::Model(m), _) if model_type(m).is_none() => Ok(None),
                _ => Err(Fault::eval(format!(
                    "Attempted to apply tuple {self} to {} {arg}, which is not an integer",
                    arg.describe()
                ))),
            },
            Self::Rec(fs, _) => match (arg, listed) {
                // names meet a string without error in any order
                (Value::Str(a), _) => Ok(fs.binary_search_by(|(f, _)| f.cmp(a)).ok()),
                (_, Some(order)) => LookupStrategy::of(fs.len(), order).find(
                    fs.len(),
                    fs.order().visiting(),
                    |i| Cow::Owned(Value::Str(fs[i].0.clone())),
                    arg,
                    b,
                ),
                (Value::Model(m), _) if model_type(m).is_none() => Ok(None),
                _ => Err(Fault::eval(format!(
                    "Attempted to apply record {self} to {} {arg}, which is not a string",
                    arg.describe()
                ))),
            },
            v => Err(Fault::eval(format!(
                "Attempted to apply {} {v} to an argument, which is not a function",
                v.describe()
            ))),
        }
    }

    /// The error `TupleValue` or `RecordValue` raises itself in `apply` and `select`, testing
    /// the argument's kind before any lookup: an integer for a tuple, a string for a record,
    /// whatever the tuple holds and whatever else the argument is
    fn receiver_kind_error(&self, arg: &Value) -> Option<String> {
        let what = match (self.runtime_class(), arg) {
            (RuntimeClass::Tuple, Value::Int(_)) | (RuntimeClass::Record, Value::Str(_)) => {
                return None;
            }
            (RuntimeClass::Tuple, _) => "tuple at a non integral index",
            (RuntimeClass::Record, _) => "record by a non-string argument",
            _ => return None,
        };
        Some(format!(
            "Attempted to access {what}: {}",
            crate::formats::ppr(&arg.to_string())
        ))
    }

    /// The storage positions of a function-like value's entries in the order TLC's linear
    /// `select` visits them, None for any other value
    pub fn snapshot_slots(&self) -> Option<Vec<usize>> {
        Some(match self {
            Self::Seq(xs, _) => xs.snapshot_slots().collect(),
            Self::Rec(fs, _) => fs.snapshot_slots().collect(),
            Self::Fun(kv, _) => kv.snapshot_slots().collect(),
            _ => return None,
        })
    }

    /// `f[k]` as TLC evaluates it, its error outside the domain included
    pub fn select(&self, k: &Value, b: Budget<'_>) -> R<Value> {
        self.select_placing_miss(k, b, |_, reason| Fault::eval(reason))
    }

    /// `f[k]` as [`Value::select`] gives it, with `miss` turning the classification and message
    /// for a key of the wrong kind for, or outside the domain of, a tuple or a record into its
    /// fault, so a diagnostic evaluator can attach the receiver's source and check only the
    /// value TLC formats: `TupleValue` and `RecordValue` raise these themselves
    pub fn select_placing_miss(
        &self,
        k: &Value,
        b: Budget<'_>,
        miss: impl FnOnce(SelectMiss, String) -> Fault,
    ) -> R<Value> {
        if let Some(message) = self.receiver_kind_error(k) {
            return Err(miss(SelectMiss::WrongKeyKind, message));
        }
        match self.apply(k, b).map_err(|e| self.select_fault(k, e))? {
            Some(v) => Ok(v),
            None => match (self.runtime_class(), k) {
                (RuntimeClass::Tuple, Value::Int(_)) => Err(miss(
                    SelectMiss::OutOfDomain,
                    format!(
                        "Attempted to access index {k} of tuple\n{self}\nwhich is out of bounds."
                    ),
                )),
                (RuntimeClass::Record, Value::Str(field)) => Err(miss(
                    SelectMiss::OutOfDomain,
                    format!(
                        "Attempted to access nonexistent field '{}' of record\n{self}",
                        field.as_str()
                    ),
                )),
                _ => Err(self.select_fault(
                    k,
                    Fault::eval(format!(
                        "Attempted to apply function:\n{self}\nto argument {k}, which is not in the domain of the function."
                    )),
                )),
            },
        }
    }

    /// The fault `e` met applying this function at `k`, which is TLC's only when TLC built
    /// the function: TLC tests a key of a function it holds unbuilt against the set it was
    /// built on, and of one it normalized against its keys, so an error there depends on
    /// which TLC holds
    pub fn select_fault(&self, k: &impl std::fmt::Display, e: Fault) -> Fault {
        match e {
            Fault::Eval(_)
            | Fault::Method(_)
            | Fault::Sourced(_)
            | Fault::Undefined(_)
            | Fault::Module(_)
            | Fault::Arithmetic(_, _)
            | Fault::EmptySequence(_)
            | Fault::Assert(_)
                if self.unbuilt() =>
            {
                Fault::unsupported(format!(
                    "applying a function TLC may hold unbuilt at {k}, outside its domain, which \
                     TLC answers by whether it has normalized the function"
                ))
            }
            e => e,
        }
    }

    /// Whether two values may share one runtime slot: equal as TLA+ values and, at every
    /// depth, the same Java class, domain form, normalization state and snapshot order, which
    /// mathematical equality ignores
    pub fn same_runtime_identity(&self, other: &Value) -> bool {
        if self.runtime_class() != other.runtime_class()
            // `normalization()`, `insertion_order()` and `sort_fault()` cover TLC's `isNorm`
            // and entry order; `DomainOrder::Unchecked` vs `Normalized` is internal provenance
            // that behaves identically in `LookupStrategy::of`
            || self.fcn_spec().map(|s| s.kind) != other.fcn_spec().map(|s| s.kind)
            || self.domain_form() != other.domain_form()
            || self.normalization() != other.normalization()
            || self.insertion_order() != other.insertion_order()
            || self.sort_fault().is_some() != other.sort_fault().is_some()
        {
            return false;
        }
        fn all<T>(a: &Items<T>, b: &Items<T>, same: impl Fn(&T, &T) -> bool) -> bool {
            Items::ptr_eq(a, b)
                || (a.len() == b.len()
                    && a.may_equal(b)
                    && a.snapshot_iter()
                        .zip(b.snapshot_iter())
                        .all(|(x, y)| same(x, y)))
        }
        match (self, other) {
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Str(a), Value::Str(b)) | (Value::Model(a), Value::Model(b)) => a == b,
            (Value::Set(a), Value::Set(b)) => all(a, b, Value::same_runtime_identity),
            (Value::Seq(a, d), Value::Seq(e, f)) => {
                d == f && all(a, e, Value::same_runtime_identity)
            }
            (Value::Rec(a, d), Value::Rec(e, f)) => {
                d == f && all(a, e, |x, y| x.0 == y.0 && x.1.same_runtime_identity(&y.1))
            }
            (Value::Fun(a, d), Value::Fun(e, f)) => {
                d == f
                    && all(a, e, |x, y| {
                        x.0.same_runtime_identity(&y.0) && x.1.same_runtime_identity(&y.1)
                    })
            }
            (Value::LazyFun(a), Value::LazyFun(b)) => a == b,
            (Value::Lazy(a), Value::Lazy(b)) => {
                LazySet::ptr_eq(a, b) || (a.source() == b.source() && **a == **b)
            }
            _ => false,
        }
    }

    /// Hash the current runtime identity compared by [`Self::same_runtime_identity`]
    ///
    /// Normalization can change this identity, so it is only a key for a snapshot
    pub fn hash_runtime_identity(&self, state: &mut impl Hasher) {
        std::mem::discriminant(self).hash(state);
        self.runtime_class().hash(state);
        self.fcn_spec().map(|s| s.kind).hash(state);
        self.domain_form().hash(state);
        self.normalization().hash(state);
        self.insertion_order().hash(state);
        self.sort_fault().is_some().hash(state);
        match self {
            Self::Bool(x) => x.hash(state),
            Self::Int(x) => x.hash(state),
            Self::Str(x) | Self::Model(x) => x.hash(state),
            Self::Set(xs) | Self::Seq(xs, _) => {
                xs.len().hash(state);
                for x in xs.snapshot_iter() {
                    x.hash_runtime_identity(state);
                }
            }
            Self::Rec(fs, form) => {
                form.hash(state);
                fs.len().hash(state);
                for (name, x) in fs.snapshot_iter() {
                    name.hash(state);
                    x.hash_runtime_identity(state);
                }
            }
            Self::Fun(kv, dom) => {
                dom.hash(state);
                kv.len().hash(state);
                for (key, x) in kv.snapshot_iter() {
                    key.hash_runtime_identity(state);
                    x.hash_runtime_identity(state);
                }
            }
            Self::LazyFun(id) => id.hash(state),
            Self::Lazy(set) => {
                set.source().hash(state);
                (**set).hash(state);
            }
        }
    }
}
