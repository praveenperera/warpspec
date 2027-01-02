//! TLC function receivers, domain order evidence, lookup and domain comparison shared by every
//! engine.
//!
//! A function graph is stored with its keys in TLC's normalized order whenever TLC has one:
//! - [`DomainOrder::Normalized`]: TLC holds the function normalized and a constructor checked
//!   the storage order against TLC's comparisons
//! - [`DomainOrder::Insertion`]: TLC still holds the construction order, which the graph keeps
//!   as a permutation, and running TLC's own normalization on it succeeds
//!   ([`Value::insertion_function`])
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

use crate::order::{Order, Slots};
use crate::{
    Budget, Dom, Items, Lazy, RecordForm, RuntimeClass, Value, cmp, eq, model_type, try_sort_by,
};
use warpspec_value::kind::Top;
pub use warpspec_value::operation::{
    DomainOrder, FcnKind, KeyRefusal, LINEAR_SEARCH_THRESHOLD, LookupStrategy,
};
use warpspec_value::operation::{DomainRead, Keys};
use warpspec_value::{Fault, R};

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
            record: kind.converts_to_record() && all_strs,
            ints: all_ints,
        }
    }
}

impl<T> Items<T> {
    /// The evidence this graph carries about its domain order
    pub fn domain_order(&self) -> DomainOrder {
        self.order().domain_order()
    }
}

/// The keys of a function held in storage order, met in the order TLC visits them
struct Search<'a, F> {
    snapshot: Option<&'a [usize]>,
    key: F,
    arg: &'a Value,
    budget: Budget<'a>,
}

impl<'a, 'k, F: Fn(usize) -> Cow<'k, Value>> Search<'a, F> {
    fn slot(&self, i: usize) -> usize {
        self.snapshot.map_or(i, |s| s[i])
    }

    /// The storage slot among `len` keys that TLC's `select` finds the argument at
    fn find(mut self, strategy: LookupStrategy, len: usize) -> R<Option<usize>> {
        Ok(strategy.find(len, &mut self)?.map(|i| self.slot(i)))
    }
}

impl<'k, F: Fn(usize) -> Cow<'k, Value>> Keys for Search<'_, F> {
    type Error = Fault;

    fn visit(&mut self) -> R<()> {
        self.budget.tick()
    }

    fn equals(&mut self, i: usize) -> R<bool> {
        eq(&(self.key)(self.slot(i)), self.arg, self.budget)
    }

    fn compare(&mut self, i: usize) -> R<Ordering> {
        cmp(&(self.key)(self.slot(i)), self.arg, self.budget)
    }
}

/// The keys a lookup visits, with the last one it compared
struct Visited<K> {
    keys: K,
    last: Option<usize>,
}

impl<K: Keys> Keys for Visited<K> {
    type Error = K::Error;

    fn visit(&mut self) -> Result<(), K::Error> {
        self.keys.visit()
    }

    fn equals(&mut self, i: usize) -> Result<bool, K::Error> {
        self.last = Some(i);
        self.keys.equals(i)
    }

    fn compare(&mut self, i: usize) -> Result<Ordering, K::Error> {
        self.last = Some(i);
        self.keys.compare(i)
    }
}

impl Items<(Value, Value)> {
    /// How TLC's `select` visits this graph
    pub fn lookup_strategy(&self) -> LookupStrategy {
        LookupStrategy::of(self.len(), self.domain_order())
    }

    /// TLC's `select` of `key`: the storage position of the entry it finds, None outside the
    /// domain, and the error TLC raises comparing `key` with the keys it visits
    pub fn lookup_slot(&self, key: &Value, b: Budget<'_>) -> R<Option<usize>> {
        self.search(key, b).find(self.lookup_strategy(), self.len())
    }

    /// The key whose comparison with `key` raises the error of [`Self::lookup_slot`], which TLC
    /// asks whether it equals `key`. None where the lookup raises none
    pub fn refusing_key(&self, key: &Value, b: Budget<'_>) -> Option<&Value> {
        let mut visited = Visited {
            keys: self.search(key, b),
            last: None,
        };
        let found = self.lookup_strategy().find(self.len(), &mut visited);
        (found.is_err().then_some(visited.last).flatten()).map(|i| &self[visited.keys.slot(i)].0)
    }

    fn search<'a>(
        &'a self,
        key: &'a Value,
        budget: Budget<'a>,
    ) -> Search<'a, impl Fn(usize) -> Cow<'a, Value>> {
        Search {
            snapshot: self.order().visiting(),
            key: |i: usize| Cow::Borrowed(&self.stored()[i].0),
            arg: key,
            budget,
        }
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

/// Whether every key is of one scalar kind, whose members always compare, so any sort meets the
/// same order and no error
fn one_scalar_kind<T>(entries: &[(Value, T)]) -> bool {
    entries.iter().all(|(k, _)| matches!(k, Value::Int(_)))
        || entries.iter().all(|(k, _)| matches!(k, Value::Str(_)))
        || entries.iter().all(|(k, _)| matches!(k, Value::Bool(_)))
}

/// The order a walk of a function's domain gives its keys in
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyWalk {
    /// TLC's own, in which a normalized set enumeration lists its members
    Sorted,
    /// The order the domain generates them in
    Domain,
}

/// Sorts the entries of a function being built by the comparisons TLC makes, raising the error
/// of the first that fails
pub(crate) fn sort_built<T: Clone>(kv: Vec<(Value, T)>, b: Budget<'_>) -> R<Vec<(Value, T)>> {
    let mut indices = b.collect(0..kv.len())?;
    tlc_normalize(&mut indices, |i, j| {
        b.tick()?;
        let order = cmp(&kv[i].0, &kv[j].0, b)?;
        if order.is_eq() {
            return Err(Fault::unsupported(
                "a function whose domain gives one key twice",
            ));
        }
        Ok(order)
    })?;
    b.collect(indices.into_iter().map(|i| kv[i].clone()))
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
    let sorted = if one_scalar_kind(&entries) {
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
    /// The class TLC dispatches a materialized function's operations on, None otherwise
    #[inline]
    pub fn fcn_kind(&self) -> Option<FcnKind> {
        Some(match self {
            Self::Seq(_, Dom::Tuple) | Self::Fun(_, Dom::Tuple) => FcnKind::Tuple,
            Self::Seq(_, Dom::Interval) | Self::Fun(_, Dom::Interval) => FcnKind::IntervalFcn,
            Self::Rec(_, RecordForm::Record) => FcnKind::Record,
            Self::Seq(_, Dom::Listed | Dom::Unbuilt)
            | Self::Rec(_, RecordForm::Function)
            | Self::Fun(_, Dom::Listed | Dom::Unbuilt) => FcnKind::DomainFcn,
            _ => return None,
        })
    }

    /// The receiver class and domain evidence of a materialized function, None otherwise
    pub fn fcn_spec(&self) -> Option<FcnSpec> {
        let kind = self.fcn_kind()?;
        let held = match self {
            Self::Seq(xs, _) => xs.domain_order(),
            Self::Rec(fs, _) => fs.domain_order(),
            Self::Fun(kv, _) => kv.domain_order(),
            _ => return None,
        };
        let order = match (kind, held) {
            (FcnKind::Tuple | FcnKind::IntervalFcn, _)
            // record fields are ordered by name rank, which needs no key comparison
            | (FcnKind::Record, DomainOrder::Unchecked) => DomainOrder::Normalized,
            (_, order) => order,
        };
        Some(FcnSpec { kind, order })
    }

    /// The value's kind, as TLC's equality tells kinds apart
    #[inline]
    pub fn top(&self) -> Top {
        match self {
            Self::Bool(_) => Top::Bool,
            Self::Int(_) => Top::Int,
            Self::Str(_) => Top::Str,
            Self::Model(m) => Top::Model(model_type(m)),
            Self::Lazy(l) if matches!(**l, Lazy::Any) => Top::Any,
            Self::Set(_) | Self::Lazy(_) => Top::Set,
            Self::Seq(..) | Self::Rec(..) | Self::Fun(..) | Self::LazyFun(_) => Top::Fcn,
            Self::Misread(m) => m.look().top(),
        }
    }

    /// Why TLC rejects a lookup at `arg` by its kind alone, where this built function is the
    /// object TLC holds
    #[inline]
    pub fn key_refusal(&self, arg: &Value) -> Option<KeyRefusal> {
        self.fcn_kind()?.refuses(arg.top())
    }

    /// Whether `DOMAIN` sorts the function in place, for every alias of it
    pub(crate) fn domain_sorts(&self) -> bool {
        self.fcn_kind()
            .is_none_or(|kind| kind.domain_read() != DomainRead::Copied)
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
                (_, Some(order)) => Search {
                    snapshot: xs.order().visiting(),
                    key: |i: usize| Cow::Owned(Value::Int(i as i64 + 1)),
                    arg,
                    budget: b,
                }
                .find(LookupStrategy::of(xs.len(), order), xs.len()),
                _ if xs.is_empty() => Ok(None),
                (Value::Model(m), _) if model_type(m).is_none() => Ok(None),
                _ => Err(Fault::eval(format!(
                    "Attempted to apply tuple {self} to {} {arg}, which is not an integer",
                    arg.describe()
                ))),
            },
            Self::Rec(fs, _) => match (arg, listed) {
                // names meet a string without error in any order
                (Value::Str(a), _) => Ok(fs.stored().binary_search_by(|(f, _)| f.cmp(a)).ok()),
                (_, Some(order)) => Search {
                    snapshot: fs.order().visiting(),
                    key: |i: usize| Cow::Owned(Value::Str(fs.stored()[i].0.clone())),
                    arg,
                    budget: b,
                }
                .find(LookupStrategy::of(fs.len(), order), fs.len()),
                (_, None) => {
                    unreachable!("receiver_kind_error rejects non-string record lookups")
                }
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
        let refusal = match self.key_refusal(arg)? {
            refusal @ (KeyRefusal::TupleIndex | KeyRefusal::RecordField) => refusal,
            // the evaluator may have built early a function TLC holds unbuilt, which tests the
            // key against its set instead. Only the evaluator knows, so it asks `key_refusal`
            KeyRefusal::IntervalArgument => return None,
        };
        Some(format!(
            "Attempted to {} {}",
            refusal.attempted(),
            crate::formats::ppr(&arg.to_string())
        ))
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

    /// Hash the current runtime identity (Java class, domain form, normalization state, and
    /// snapshot order)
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
            Self::Misread(m) => m.look().hash_runtime_identity(state),
            Self::Set(xs) | Self::Seq(xs, _) => {
                xs.len().hash(state);
                for x in xs.snapshot_iter() {
                    x.hash_runtime_identity(state);
                }
            }
            Self::Rec(fs, form) => {
                form.hash(state);
                fs.len().hash(state);
                for (name, x) in fs.stored() {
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
