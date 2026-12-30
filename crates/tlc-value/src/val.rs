//! Values in one canonical form, with TLC's equality, order and printing
//!
//! A set is sorted in TLC's order and holds no duplicates; a function on `1..n` (or on the
//! empty set) is a [`Value::Seq`], a record or nonempty string function a [`Value::Rec`], and any
//! other a [`Value::Fun`] sorted by key. So two equal TLA+ values are equal Rust values, and
//! a state hashes and compares structurally. Strings and model values are [`Atom`]s ranked by
//! when TLC interns them, which is the order TLC sorts them in
//!
//! A sequence or function also keeps the [`Dom`] form its domain was built in, which only
//! `DOMAIN` shows and equality, order and hashing ignore, as TLC prints the domain of
//! `[i \in {1, 2} |-> 0]` as `{1, 2}` and that of the equal `<<0, 0>>` as `1..2`
//!
//! Sets too large or infinite to list, such as `Nat`, `SUBSET S` or `[S -> T]`, are
//! [`Value::Lazy`] until something needs their members. Inside another value or a state a
//! lazy set is either an interval, kept as written, or [`Lazy::Held`]: listed, so it equals,
//! orders and hashes as that listing, while keeping the set TLC holds there, which is no set
//! enumeration and which TLC tests a member against

use std::cell::{Cell, OnceCell};
use std::cmp::Ordering;
use std::fmt::{self, Write as _};
use std::hash::{Hash, Hasher};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering as AtomicOrdering};
use std::time::Instant;

use serde_json::{Value as Json, json};
use warpspec_sema::Atom;

use crate::SetSource;
use crate::list::{List, Part, mix};
use crate::memory::{ADMIT_FROM, Gate};
use crate::order::{Order, OrderLog};
use warpspec_value::error::{Fault, R, TlcError};
use warpspec_value::kind::{DEFAULT_MAX_SET_SIZE, LIST_LIMIT, value_vec_limit};
use warpspec_value::text::write_str_lit;

/// Evaluation steps between deadline / cancellation clock checks.
pub const TICKS_PER_CLOCK: u32 = 4096;

/// Evaluation steps between periodic memory-gate readings.
pub const TICKS_PER_MEMORY: u32 = TICKS_PER_CLOCK * 16;

/// Gives a search or evaluation up from another thread: once cancelled, evaluation stops
/// within a few thousand steps, as it does past its deadline.
#[derive(Clone, Debug, Default)]
pub struct Cancel(Arc<AtomicBool>);

impl Cancel {
    /// Gives the evaluation up.
    pub fn cancel(&self) {
        self.0.store(true, AtomicOrdering::Relaxed);
    }

    /// Whether the evaluation was given up.
    pub fn cancelled(&self) -> bool {
        self.0.load(AtomicOrdering::Relaxed)
    }
}

impl PartialEq for Cancel {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Cancel {}

/// When evaluation gives up for its caller: past a deadline, or once the caller cancels it
#[derive(Clone, Debug, Default)]
pub struct Cutoff {
    pub deadline: Cell<Option<Instant>>,
    pub cancel: Option<Cancel>,
}

impl Cutoff {
    /// Whether evaluation should give up now
    pub fn passed(&self) -> bool {
        self.deadline.get().is_some_and(|d| Instant::now() > d)
            || self.cancel.as_ref().is_some_and(Cancel::cancelled)
    }
}

/// Opaque handle to a lazy function (`FcnLambdaValue`) owned by the evaluator
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LazyFunId(pub u32);

/// Opaque handle to a lazy set filter (`SetPredValue`) owned by the evaluator
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LazyFilterId(pub u32);

/// Why a [`Lazy::FailedFilter`] stops: what its predicate raised on the member after the ones
/// that passed
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FilterFailure {
    error: TlcError,
    /// The filter itself, which only a diagnostic pass keeps
    filter: Option<LazyFilterId>,
}

impl FilterFailure {
    /// A failure every use of the filter raises as it was met
    pub fn new(error: TlcError) -> Self {
        Self {
            error,
            filter: None,
        }
    }

    /// A failure each use of `filter` meets again by running the predicate where the use is, so
    /// that TLC's call stack there holds the predicate's expressions
    pub fn met_again(error: TlcError, filter: LazyFilterId) -> Self {
        Self {
            error,
            filter: Some(filter),
        }
    }

    /// What the predicate raised
    pub fn error(&self) -> &TlcError {
        &self.error
    }

    /// The filter that meets the failure again, where one was kept
    pub fn filter(&self) -> Option<LazyFilterId> {
        self.filter
    }

    /// Raises the failure for a use that reached it
    pub fn raise(&self, budget: Budget<'_>) -> Fault {
        let Some(filter) = self.filter else {
            return self.error.to_fault();
        };
        match budget
            .lazy_eval()
            .and_then(|eval| eval.filter_elements(filter))
        {
            Err(fault) => fault,
            Ok(_) => Fault::Internal("a filter whose predicate failed before lists".into()),
        }
    }
}

/// Evaluator callbacks for opaque lazy functions (`FcnLambdaValue`) and lazy set filters
/// (`SetPredValue`) held inside [`Value`]
pub trait LazyEval {
    /// `x \in filter`: tests `x \in S` then `P(x)` as TLC's `SetPredValue.member` does
    fn filter_member(&self, id: LazyFilterId, x: &Value) -> R<bool>;
    /// Base set `S` of `{x \in S : P}`
    fn filter_base(&self, id: LazyFilterId) -> R<Value>;
    /// Lists a lazy filter to a `Value::Set` (TLC's `SetPredValue.toSetEnum`), raising
    /// `Fault::Eval` when `S` is non-enumerable
    fn filter_materialize(&self, id: LazyFilterId) -> R<Value>;
    /// The entries TLC's `SetPredValue.elements()` meets: each entry of `S`'s own walk, repeats
    /// included, whose predicate holds, with no growing vector
    fn filter_elements(&self, id: LazyFilterId) -> R<Items<Value>>;
    /// Whether a lazy filter has no elements (TLC's `SetPredValue.isEmpty()`), evaluating
    /// `P` only up to the first passing element and raising `Fault::Eval` on non-enumerable `S`
    fn filter_is_empty(&self, id: LazyFilterId) -> R<bool>;
    /// `DOMAIN f` for a lazy function (TLC's `FcnLambdaValue.getDomain`)
    fn fun_domain(&self, id: LazyFunId) -> R<Value>;
    /// A filter TLC cannot list as `SetPredValue.toString` writes it, none where the
    /// evaluator does not know the constructor's source
    fn filter_source(&self, _id: LazyFilterId) -> R<Option<String>> {
        Ok(None)
    }
    /// A function TLC cannot list as `FcnLambdaValue.toString` writes it, none where the
    /// evaluator does not know the constructor's source
    fn fun_source(&self, _id: LazyFunId) -> R<Option<String>> {
        Ok(None)
    }
    /// `f[k]` for a lazy function (TLC's `FcnLambdaValue.select`): `Ok(None)` outside domain
    fn fun_select(&self, id: LazyFunId, k: &Value) -> R<Option<Value>>;
    /// Try TupleValue conversion without publishing a function graph
    fn fun_tuple(&self, id: LazyFunId, b: Budget<'_>) -> R<Option<Items<Value>>> {
        let domain = self.fun_domain(id)?;
        if !crate::tlc_enumerable(&domain) {
            return Err(Fault::eval(
                r"To convert a function of form [x \in S |-> f(x)] to a tuple, the set S must be enumerable.",
            ));
        }
        let mut items = Vec::new();
        for (i, key) in domain.normalized_members(b)?.iter().enumerate() {
            if !matches!(key, Value::Int(n) if *n > 0 && usize::try_from(*n).ok() == i.checked_add(1))
            {
                return Ok(None);
            }
            let Some(item) = self.fun_select(id, key)? else {
                return Ok(None);
            };
            b.push(&mut items, item)?;
        }
        b.items(items).map(Some)
    }
    /// The graph a lazy function was already converted to
    fn fun_graph(&self, _id: LazyFunId) -> Option<Value> {
        None
    }
    /// Evaluate entries without attaching a graph to the function.
    fn fun_graph_copy(&self, id: LazyFunId) -> R<Value> {
        if let Some(graph) = self.fun_graph(id) {
            return Ok(graph);
        }
        let Value::LazyFun(copy) = self.fun_print_copy(id)? else {
            return Err(Fault::unsupported("a lambda copied as another value"));
        };
        self.fun_materialize(copy)
    }
    /// Copy a function for printing without converting the original
    fn fun_print_copy(&self, _id: LazyFunId) -> R<Value> {
        Err(Fault::unsupported(
            "copying a lazy function without its evaluator",
        ))
    }
    /// Materializes a lazy function to a concrete function value (TLC's `FcnLambdaValue.toFcnRcd`),
    /// raising `Fault::Eval` when a domain is non-enumerable or overflows 32 bits
    fn fun_materialize(&self, id: LazyFunId) -> R<Value>;

    /// FcnLambdaValue.toString attempts conversion even inside a diagnostic.
    /// A model error selects the constructor text, not a different error.
    fn fun_for_message(&self, id: LazyFunId) -> R<Option<Value>> {
        match self.fun_materialize(id) {
            Ok(graph) => Ok(Some(graph)),
            Err(f) if f.is_tlc_error() => Ok(None),
            Err(f) => Err(f),
        }
    }
}

/// Time and set-size limits checked while building, listing and sorting large sets
#[derive(Clone, Copy)]
pub struct Budget<'a> {
    pub(crate) integers: warpspec_sema::IntegerPolicy,
    pub(crate) order_log: Option<&'a OrderLog>,
    pub(crate) immutable_order: bool,
    cutoff: Option<&'a Cutoff>,
    ticks: Option<&'a Cell<u32>>,
    expired: Option<&'a Cell<bool>>,
    pub max_set_size: u64,
    size_check: SizeCheck,
    comparison: Comparison,
    listed: ListedSets,
    sources: ValueSources,
    /// What the check may hold in memory, which a large value is admitted against
    memory: Option<&'a Gate>,
    /// Evaluator callback for opaque lazy functions and filters, present during evaluation
    eval: Option<&'a dyn LazyEval>,
}

/// Which value sources can affect the exception TLC reports
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub enum ValueSources {
    /// Ordinary checks account for the diagnostic replay
    #[default]
    Tracked,
    /// The first invariant check sees delayed function errors before diagnostic replay.
    InitialInvariant,
    /// A VIEW that reads values the diagnostic pass may have built, but builds none with a source
    Inherited,
    /// FastTool evaluates graph atoms, and a VIEW that reads no such value, without any
    None,
}

impl ValueSources {
    pub fn tracks_expressions(self) -> bool {
        matches!(self, Self::Tracked | Self::InitialInvariant)
    }

    /// What leaves a receiver whose `handler` runs only where it holds a source
    fn caught(self, fault: Fault, handler: impl FnOnce(Fault) -> Fault) -> Fault {
        match self {
            Self::Tracked | Self::InitialInvariant => handler(fault),
            Self::None => fault,
            Self::Inherited if fault.class().exit_depends_on_source() => {
                Fault::unsupported(format!(
                    "an error in a VIEW, inside an operation on a value the state may have built, where TLC's exit depends on it: {fault}"
                ))
            }
            Self::Inherited => handler(fault),
        }
    }
}

#[derive(Clone, Copy)]
enum Comparison {
    Tlc,
    Storage,
}

/// How the caller holds the members of a listed set
#[derive(Clone, Copy)]
enum ListedSets {
    /// Sorted in TLC's order, as the evaluator builds them
    Tlc,
    /// Sorted by `Ord`, as the generator holds its constants, so TLC's sort has yet to run
    Storage,
}

#[derive(Clone, Copy)]
enum SizeCheck {
    Evaluation,
    Speculative,
}

impl<'a> Budget<'a> {
    /// Narrow a Java operand or wire field without reporting a TLC error for a valid math integer
    pub fn java_int(self, value: impl TryInto<i32>, error: impl FnOnce() -> Fault) -> R<i32> {
        value.try_into().map_err(|_| self.java_range_error(error()))
    }

    /// Classify an integer range failure at a Java boundary
    pub fn java_range_error(self, error: Fault) -> Fault {
        match self.integers {
            warpspec_sema::IntegerPolicy::Math => Fault::unsupported(error.message()),
            warpspec_sema::IntegerPolicy::Tlc32 => error,
        }
    }

    /// Track insertion order changes in the current evaluation
    pub(crate) fn with_order_log(mut self, log: &'a OrderLog) -> Self {
        self.order_log = Some(log);
        self
    }

    /// Refuse in-place normalization of any unnormalized insertion-order value whose order is
    /// observable, keeping static staging pure and path-independent
    pub fn immutable_order(mut self) -> Self {
        self.immutable_order = true;
        self
    }

    pub(crate) fn with_mutable_order(mut self) -> Self {
        self.immutable_order = false;
        self
    }

    /// No deadline and the default set bound, with the calling run's integer policy
    pub const fn outside_eval(integers: warpspec_sema::IntegerPolicy) -> Self {
        Budget {
            integers,
            size_check: SizeCheck::Evaluation,
            comparison: Comparison::Tlc,
            listed: ListedSets::Tlc,
            sources: ValueSources::Tracked,
            cutoff: None,
            ticks: None,
            expired: None,
            max_set_size: DEFAULT_MAX_SET_SIZE,
            memory: None,
            order_log: None,
            immutable_order: false,
            eval: None,
        }
    }

    /// Render values without imposing a narrower limit than the stored integers
    const DIAGNOSTIC: Self = Self::outside_eval(warpspec_sema::IntegerPolicy::Math);

    /// Fixed budget for tests of TLC semantics
    pub const TLC32_TEST: Self = Self::outside_eval(warpspec_sema::IntegerPolicy::Tlc32);

    /// Create an evaluation budget with the frozen arithmetic policy
    pub fn new(
        integers: warpspec_sema::IntegerPolicy,
        cutoff: &'a Cutoff,
        ticks: &'a Cell<u32>,
        expired: &'a Cell<bool>,
        max_set_size: u64,
        memory: &'a Gate,
    ) -> Self {
        Budget {
            cutoff: Some(cutoff),
            ticks: Some(ticks),
            expired: Some(expired),
            max_set_size,
            memory: Some(memory),
            ..Self::outside_eval(integers)
        }
    }

    pub(crate) fn for_storage(self) -> Self {
        Self {
            comparison: Comparison::Storage,
            ..self
        }
    }

    // read-only comparison budget that never mutates caches/order or evaluates opaque closures
    fn pure_check(self) -> Self {
        Self {
            comparison: Comparison::Storage,
            order_log: None,
            immutable_order: true,
            eval: None,
            ..self
        }
    }

    /// For a caller that holds each listed set sorted by `Ord` rather than in TLC's order:
    /// every set comparison first sorts both sets as TLC's `SetEnumValue.normalize` does,
    /// which may stop where two members do not compare
    pub fn with_storage_sets(mut self) -> Self {
        self.listed = ListedSets::Storage;
        self
    }

    /// The members of the listed set `xs` in TLC's order, sorted as TLC normalizes it where
    /// the caller holds them by `Ord` (see `storage_set_order`)
    pub fn normalized_set(self, xs: &Items<Value>) -> R<Items<Value>> {
        match self.listed {
            ListedSets::Tlc => Ok(xs.clone()),
            ListedSets::Storage => self.items(storage_set_order(xs, self)?),
        }
    }

    fn compare_function(self, v: &Value) -> R<()> {
        match self.comparison {
            Comparison::Tlc => v.normalize_order_in(self),
            Comparison::Storage => v.sort_fault().map_or(Ok(()), |f| Err(f.to_fault())),
        }
    }

    fn cache_union(self, v: &Value) {
        if matches!(self.comparison, Comparison::Tlc) {
            mark_union_listed(v);
        }
    }

    /// Attaches an evaluator callback for opaque lazy functions and filters
    pub fn with_eval(mut self, eval: &'a dyn LazyEval) -> Self {
        self.eval = Some(eval);
        self
    }

    /// Use the current tool's sources without changing values shared with replay
    pub fn with_sources(mut self, sources: ValueSources) -> Self {
        self.sources = sources;
        self
    }

    /// Apply a value's exception handler only when TLC can attach a source
    pub fn on_source(self, handler: impl FnOnce(Fault) -> Fault) -> impl FnOnce(Fault) -> Fault {
        move |fault| self.sources.caught(fault, handler)
    }

    /// The evaluator callback, or `Unsupported` outside evaluation
    pub fn lazy_eval(&self) -> R<&'a dyn LazyEval> {
        self.eval.ok_or_else(|| {
            Fault::unsupported("evaluating an opaque lazy value outside the interpreter")
        })
    }

    /// Apply a memory limit without changing the integer policy
    pub fn with_memory(self, memory: &'a Gate) -> Self {
        Budget {
            memory: Some(memory),
            ..self
        }
    }

    #[inline]
    pub fn tick(&self) -> R<()> {
        let Some(ticks) = self.ticks else {
            return Ok(());
        };
        let t = ticks.get().wrapping_add(1);
        ticks.set(t);
        if t.is_multiple_of(TICKS_PER_CLOCK) {
            self.clock(t)?;
        }
        Ok(())
    }

    /// Gives up past the deadline, and every [`TICKS_PER_MEMORY`] steps short of the memory
    /// the check may hold
    #[cold]
    fn clock(&self, t: u32) -> R<()> {
        if let (Some(cutoff), Some(expired)) = (self.cutoff, self.expired) {
            if cutoff.passed() {
                expired.set(true);
            }
            if expired.get() {
                return Err(Fault::unsupported("evaluation passed the time limit"));
            }
        }
        if t.is_multiple_of(TICKS_PER_MEMORY)
            && let Some(gate) = self.memory
        {
            gate.admit(0, || "a state being evaluated".into())?;
        }
        Ok(())
    }

    /// Admits `bytes` more for a value being built, at or past [`ADMIT_FROM`] (or against an
    /// explicit byte cap on the gate), against the memory the check may hold
    pub fn admit(&self, bytes: u64) -> R<()> {
        match self.memory {
            Some(gate) => gate.admit_value_growth(bytes, || {
                format!("a value of {} MiB being built", bytes >> 20)
            }),
            None => Ok(()),
        }
    }

    /// Admits `n` values of type `T` for a value being built, as [`Budget::admit`] does
    pub fn admit_items<T>(&self, n: usize) -> R<()> {
        self.admit((n as u64).saturating_mul(size_of::<T>() as u64))
    }

    /// Pushes `x` onto `v`, a value being built, admitting each time `v` grows: the growth
    /// is admitted against the memory the check may hold, and an allocation that fails stops
    /// the check rather than abort the process
    #[inline]
    pub fn push<T>(&self, v: &mut Vec<T>, x: T) -> R<()> {
        if v.len() == v.capacity() {
            self.grow(v)?;
        }
        v.push(x);
        Ok(())
    }

    /// Records `bytes` allocated for a value being built against the memory gate's byte cap.
    #[inline]
    fn record_growth(&self, bytes: u64) {
        if let Some(gate) = self.memory {
            gate.record_growth(bytes);
        }
    }

    #[inline]
    fn record_items<T>(&self, n: usize) {
        self.record_growth((n as u64).saturating_mul(size_of::<T>() as u64));
    }

    #[cold]
    fn grow<T>(&self, v: &mut Vec<T>) -> R<()> {
        let old_cap = v.capacity();
        let want = old_cap.saturating_mul(2).max(8);
        self.admit_items::<T>(want)?;
        v.try_reserve_exact(want - v.len())
            .map_err(|_| self.failed::<T>(want))?;
        self.record_items::<T>(v.capacity().saturating_sub(old_cap));
        Ok(())
    }

    /// An empty vector with room for `n` values of a value being built, admitted as
    /// [`Budget::push`] admits a growth
    pub fn vec<T>(&self, n: usize) -> R<Vec<T>> {
        self.admit_items::<T>(n)?;
        let mut v = Vec::new();
        v.try_reserve_exact(n).map_err(|_| self.failed::<T>(n))?;
        self.record_items::<T>(v.capacity());
        Ok(v)
    }

    /// `xs` as the members of a set, or the entries of a value TLC holds sorted
    /// ([`Order::Sorted`]), which copies them: the copy is admitted as
    /// [`Budget::push`] admits a growth (including the `List` header) and fails cleanly on OOM.
    pub fn items<T>(&self, xs: Vec<T>) -> R<Items<T>> {
        let len = xs.len();
        let bytes = List::<T>::allocation_bytes(len).ok_or_else(|| self.failed::<T>(len))?;
        self.admit(bytes)?;
        let list = List::try_from_vec(xs).ok_or_else(|| self.failed::<T>(len))?;
        self.record_growth(bytes);
        Ok(Items(list))
    }

    /// `xs` as the entries of a record, sequence or function TLC holds in `order`, admitted
    /// as [`Budget::items`] admits them
    pub fn entries<T>(&self, xs: Vec<T>, order: Order) -> R<Items<T>> {
        Ok(Items(self.items(xs)?.0.with_order(order)))
    }

    /// A copy of `xs` as the entries of a record, sequence or function TLC holds in `order`
    pub fn entries_of<T: Clone>(&self, xs: &[T], order: Order) -> R<Items<T>> {
        Ok(Items(self.items_of(xs)?.0.with_order(order)))
    }

    /// The `n` entries `xs` yields as those of a record, sequence or function TLC holds in
    /// `order`, admitted as [`Budget::items_from`] admits them
    pub fn entries_from<T>(
        &self,
        n: usize,
        xs: impl Iterator<Item = T>,
        order: Order,
    ) -> R<Items<T>> {
        Ok(Items(self.items_from(n, xs)?.0.with_order(order)))
    }

    /// A copy of `xs` as the entries a value holds, admitted as [`Budget::items`] admits one,
    /// with no vector between (including the `List` header) and fails cleanly on OOM.
    pub fn items_of<T: Clone>(&self, xs: &[T]) -> R<Items<T>> {
        let len = xs.len();
        let bytes = List::<T>::allocation_bytes(len).ok_or_else(|| self.failed::<T>(len))?;
        self.admit(bytes)?;
        let list = List::try_from_slice(xs).ok_or_else(|| self.failed::<T>(len))?;
        self.record_growth(bytes);
        Ok(Items(list))
    }

    /// The `n` entries `xs` yields as the entries a value holds, admitted and charged before
    /// any is made (including the `List` header), so nested allocations see the outer charge:
    /// built in one fallible allocation where `xs` yields exactly `n` items; if `xs` yields
    /// more or fewer, remaining items are collected through budgeted [`Budget::push`].
    pub fn items_from<T>(&self, n: usize, mut xs: impl Iterator<Item = T>) -> R<Items<T>> {
        let bytes = List::<T>::allocation_bytes(n).ok_or_else(|| self.failed::<T>(n))?;
        self.admit(bytes)?;
        if xs.size_hint() == (n, Some(n)) {
            self.record_growth(bytes);
            match List::try_from_exact_len(n, xs.by_ref(), |need| {
                self.admit_items::<T>(need)?;
                self.record_items::<T>(need);
                Ok(())
            }) {
                Ok(list) => Ok(Items(list)),
                Err(crate::list::ExactErr::Alloc) => Err(self.failed::<T>(n)),
                Err(crate::list::ExactErr::Admit(e)) => Err(e),
                Err(crate::list::ExactErr::Mismatch(mut v)) => {
                    for x in xs {
                        self.push(&mut v, x)?;
                    }
                    self.items(v)
                }
            }
        } else {
            let v = self.collect(xs)?;
            self.items(v)
        }
    }

    /// A copy of `xs` as a vector to build a value from, admitted as [`Budget::vec`] admits
    /// one
    pub fn vec_of<T: Clone>(&self, xs: &[T]) -> R<Vec<T>> {
        let mut v = self.vec(xs.len())?;
        v.extend_from_slice(xs);
        Ok(v)
    }

    /// What `xs` yields, as a vector to build a value from, each growth admitted as
    /// [`Budget::push`] admits it
    pub fn collect<T>(&self, xs: impl IntoIterator<Item = T>) -> R<Vec<T>> {
        let xs = xs.into_iter();
        let mut v = self.vec(xs.size_hint().0)?;
        for x in xs {
            self.push(&mut v, x)?;
        }
        Ok(v)
    }

    /// The values `xs` yields until one fails, as a vector to build a value from, each growth
    /// admitted as [`Budget::push`] admits it
    pub fn try_collect<T>(&self, xs: impl IntoIterator<Item = R<T>>) -> R<Vec<T>> {
        let xs = xs.into_iter();
        let mut v = self.vec(xs.size_hint().0)?;
        for x in xs {
            self.push(&mut v, x?)?;
        }
        Ok(v)
    }

    /// Makes room in `s`, a string being built, for `n` more bytes, admitting the growth as
    /// [`Budget::push`] admits one
    pub fn reserve_str(&self, s: &mut String, n: usize) -> R<()> {
        if s.capacity() - s.len() >= n {
            return Ok(());
        }
        let old_cap = s.capacity();
        let want = old_cap.saturating_mul(2).max(s.len().saturating_add(n));
        self.admit(want as u64)?;
        s.try_reserve_exact(want - s.len())
            .map_err(|_| self.failed::<u8>(want))?;
        self.record_growth(s.capacity().saturating_sub(old_cap) as u64);
        Ok(())
    }

    /// Stops the check where allocating `n` values of type `T` failed
    #[cold]
    fn failed<T>(&self, n: usize) -> Fault {
        let why = format!(
            "allocating {} MiB for a value being built failed",
            (n as u64).saturating_mul(size_of::<T>() as u64) >> 20
        );
        match self.memory {
            Some(gate) => gate.refuse(why),
            None => Fault::Unsupported(why),
        }
    }

    /// Refuse a speculative listing past the bound when TLC may only walk the set
    pub fn speculative(mut self) -> Self {
        self.size_check = SizeCheck::Speculative;
        self
    }

    #[inline]
    pub fn check_set_size(&self, n: u64) -> R<()> {
        // a growing ValueVec holds max(10, max_set_size) before failing with (>max_set_size)
        let cap = value_vec_limit(self.max_set_size);
        if n > cap {
            if matches!(self.size_check, SizeCheck::Speculative) {
                return Err(Fault::maybe_eval(format!(
                    "listing {n} elements past -maxSetSize {}",
                    self.max_set_size
                )));
            }
            return Err(Fault::eval(format!(
                "Attempted to construct a set with too many elements (>{}).",
                self.max_set_size
            )));
        }
        Ok(())
    }
}

/// The entries of a listed set, a sequence, a record or a function, shared by the values that
/// hold them, with their structural hash and model flag kept once computed (see
/// [`crate::list`]). Made only empty or by a [`Budget`] (`items`, `items_of`, `items_from`),
/// which admits them against the memory the check may hold, so no value's entries are
/// allocated past the memory gate
pub struct Items<T>(pub(crate) List<T>);

impl<T: fmt::Debug> fmt::Debug for Items<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let compact = f.sign_minus();
        let mut items = f.debug_tuple("Items");
        if compact {
            // staged recursion keys must distinguish two visits to the same graph
            items.field(&self.domain_order()).field(self.order());
        }
        items.field(&self.0).finish()
    }
}

impl<T> Items<T> {
    /// Copy entries with an unchanged domain, in the order these are held in with a
    /// normalization state of their own (see [`Order::copied`])
    pub fn updated<U>(&self, entries: Vec<U>, b: Budget<'_>) -> R<Items<U>> {
        assert_eq!(self.len(), entries.len());
        b.entries(entries, self.order().copied())
    }

    /// Whether the trace supplied the order of these entries after normalization
    pub fn has_observed_order(&self) -> bool {
        self.order().is_observed()
    }

    /// No entries
    pub fn empty() -> Self {
        Items(List::from(Vec::new()))
    }

    /// A few entries, which a fixed bound or the spec's text caps far below what the memory
    /// gate admits, such as the members of `BOOLEAN` or a state's variables
    pub fn small(xs: Vec<T>) -> Self {
        Self::small_shared(List::from(xs))
    }

    /// [`Items::small`] of entries already shared, such as a state's variables
    pub fn small_shared(xs: List<T>) -> Self {
        assert!(
            (xs.len() as u64).saturating_mul(size_of::<T>() as u64) < ADMIT_FROM,
            "{} entries are too many to skip the memory gate",
            xs.len()
        );
        Items(xs)
    }

    /// Whether `a` and `b` share their entries
    pub fn ptr_eq(a: &Self, b: &Self) -> bool {
        List::ptr_eq(&a.0, &b.0)
    }

    /// Whether `a` and `b` may hold equal entries: false only when both kept hashes differ
    pub fn may_equal(&self, other: &Self) -> bool {
        self.0.may_equal(&other.0)
    }
}

impl<T: Part> Items<T> {
    /// The entries' structural hash, kept once computed
    pub fn content_hash(&self) -> u64 {
        self.0.content_hash()
    }

    /// Whether a model value is among the entries, at any depth, kept once computed
    pub fn has_model(&self) -> bool {
        self.0.has_model()
    }

    /// Whether any entry holds an unlisted lazy set or lazy function, kept once computed
    pub fn needs_fingerprint_norm(&self) -> bool {
        self.0.needs_fingerprint_norm()
    }
}

impl<T> Clone for Items<T> {
    fn clone(&self) -> Self {
        Items(self.0.clone())
    }
}

impl<T: PartialEq> PartialEq for Items<T> {
    fn eq(&self, other: &Self) -> bool {
        Items::ptr_eq(self, other) || (self.may_equal(other) && self[..] == other[..])
    }
}

impl<T: Eq> Eq for Items<T> {}
impl<'a, T> IntoIterator for &'a Items<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<T: Clone> IntoIterator for Items<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        Vec::from(&self[..]).into_iter()
    }
}

impl<T: Ord> PartialOrd for Items<T> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<T: Ord> Ord for Items<T> {
    fn cmp(&self, other: &Self) -> Ordering {
        self[..].cmp(&other[..])
    }
}

impl<T: Hash> Hash for Items<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self[..].hash(state);
    }
}

impl<T> std::ops::Deref for Items<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.0
    }
}

thread_local! {
    /// The empty entries, which every empty set and sequence shares
    static NO_VALUES: Items<Value> = Items::empty();
}

/// The empty entries of a value, shared
fn no_values() -> Items<Value> {
    NO_VALUES.with(Items::clone)
}

/// TLC keeps the constructor for printing and serialization, outside value identity
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecordForm {
    /// A RecordValue prints its field names verbatim
    Record,
    /// A FcnRcdValue prints pairs unless all keys are names
    Function,
}

/// A TLA+ value
#[derive(Clone)]
pub enum Value {
    Bool(bool),
    Int(i64),
    Str(Atom),
    Model(Atom),
    /// Members sorted in TLC's order, without duplicates
    Set(Items<Value>),
    /// A tuple, a sequence, or any function on `1..n`, with the form its domain was built in
    Seq(Items<Value>, Dom),
    /// A record (including the empty record) or nonempty string function, sorted by field
    Rec(Items<(Atom, Value)>, RecordForm),
    /// An explicit function in key order, or a snapshot with a deferred sort error. Its domain is
    /// [`Dom::Interval`] only when its keys are consecutive integers
    Fun(Items<(Value, Value)>, Dom),
    /// A function TLC keeps unbuilt (`FcnLambdaValue`), held as an opaque evaluator handle
    LazyFun(LazyFunId),
    /// A set not listed
    Lazy(LazySet),
}

/// The form a function keeps its domain in, as shown by `DOMAIN`: TLC keeps the interval
/// a function was built on, which prints as `a..b`, and the keys of any other, which print as
/// `{a, ..., b}`. A tuple, a sequence operator's result and a function built on an interval
/// (`[i \in 1..2 |-> e]`, a member of `[1..2 -> S]`) have an interval domain; a function built
/// on a set listed in any other way (`[i \in {1, 2} |-> e]`, `1 :> e @@ 2 :> e`) has its keys.
/// `EXCEPT` keeps the form. Structural `PartialEq` and hashing ignore it, while TLC's
/// `cmp` and `eq` enforce `IntervalValue`'s integer-key check when either side is
/// [`Dom::Interval`] or [`Dom::Tuple`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Dom {
    /// A tuple, whose domain is an interval but whose empty value converts to a record
    Tuple,
    /// Built on an interval, so `DOMAIN` is that interval
    Interval,
    /// Built on its keys listed, so `DOMAIN` is the set of its keys
    Listed,
    /// Built on a set TLC does not reduce (neither a set enumeration nor an interval), which
    /// TLC holds unbuilt, as a `FcnLambdaValue`, until it normalizes it: it tests a key
    /// against the set it was built on, so applying or `EXCEPT` at a key outside the domain is
    /// TLC's error or not by whether it normalized the function. `DOMAIN` lists its keys
    Unbuilt,
}

impl Dom {
    /// The form of a function built on `set`: an interval when `set` is one as written
    pub fn of(set: &Value) -> Dom {
        if set.interval().is_some() {
            Dom::Interval
        } else {
            Dom::Listed
        }
    }

    /// The domain form TLC's `SetOfFcnsValue.randomElement` assigns to a drawn function:
    /// TLC lists the keys before constructing `FcnRcdValue`, so `DOMAIN` prints `{a, ..., b}`
    /// rather than `a..b`
    pub const fn for_random_element() -> Dom {
        Dom::Listed
    }
}

impl warpspec_value::kind::HasSetRep for Value {
    fn set_rep(&self) -> warpspec_value::kind::SetRep {
        match self {
            Value::Lazy(l) if matches!(**l, Lazy::Interval(..)) => {
                warpspec_value::kind::SetRep::Interval
            }
            Value::Lazy(l) if matches!(**l, Lazy::Perms(_)) => warpspec_value::kind::SetRep::Enum,
            Value::Lazy(_) => warpspec_value::kind::SetRep::Lazy,
            _ => warpspec_value::kind::SetRep::Enum,
        }
    }
}

/// A shared lazy set with the source TLC attaches during error replay
///
/// Source belongs to the object, never its structural equality or hash. TLC's
/// FastTool builds constants and earlier states without a source. CallStackTool
/// attaches one to the result of a set operator when it replays the failing action
#[derive(Clone)]
pub struct LazySet(Rc<LazyObject>);

/// Generation-specific comparison of described sets used as layout keys
pub trait SetOrder {
    /// Compare the sets, or defer to the structural tie break
    fn compare(&self, a: &Value, b: &Value) -> Option<Ordering>;
}

struct LazyObject {
    order: Option<Rc<dyn SetOrder>>,
    set: Lazy,
    source: Cell<SetSource>,
    listing: ListingState,
}

// keep mutable TLC iteration state separate from the structural Rust key
#[derive(Clone)]
enum ListingState {
    None,
    Union(Listed),
    Permutations(Listed),
    Literal(Rc<OnceCell<Items<Value>>>),
    ModelUnion {
        position: usize,
        cache: Rc<OnceCell<Items<Value>>>,
    },
}

/// Whether TLC holds `set` as a `SetPredValue`, which `CallStackTool.eval` copies without its
/// source each time an expression evaluates to one
fn drops_source(set: &Lazy) -> bool {
    match set {
        Lazy::Filter(_) | Lazy::FailedFilter(..) | Lazy::Unreduced(_, _, Origin::Filter(..)) => {
            true
        }
        Lazy::Held(_, Value::Lazy(held)) => drops_source(held),
        _ => false,
    }
}

impl LazySet {
    /// A set built in the expression being evaluated. Module values come
    /// from Java overrides, outside Tool's calls to setSource
    pub fn new(set: Lazy) -> Self {
        let source = match set {
            Lazy::Any
            | Lazy::Perms(_)
            | Lazy::Interval(..)
            | Lazy::Nat
            | Lazy::Int
            | Lazy::Strings
            | Lazy::Seq(_) => SetSource::None,
            _ => SetSource::Expression,
        };
        let listing = match set {
            Lazy::Union(_) => ListingState::Union(Listed::default()),
            Lazy::Perms(_) => ListingState::Permutations(Listed::default()),
            Lazy::Unreduced(_, Walk::Elements, Origin::Enum) => {
                ListingState::Literal(Rc::default())
            }
            _ => ListingState::None,
        };
        Self::with_source(set, source, listing)
    }

    /// Attach the comparison owner before publishing a staged set
    pub fn staged(set: Lazy, order: Rc<dyn SetOrder>) -> Self {
        let mut value = Self::new(set);
        Rc::get_mut(&mut value.0).expect("new description").order = Some(order);
        value
    }

    /// Rebuild a description in the same comparison domain
    pub fn described_like(&self, set: Lazy) -> Self {
        match &self.0.order {
            Some(order) => Self::staged(set, order.clone()),
            None => Self::new(set),
        }
    }

    /// Source status used when TLC catches a fault on this object
    pub fn source(&self) -> SetSource {
        self.0.source.get()
    }

    fn with_source(set: Lazy, source: SetSource, listing: ListingState) -> Self {
        let source = match drops_source(&set) {
            true => SetSource::None,
            false => source,
        };
        Self(Rc::new(LazyObject {
            order: None,
            set,
            source: Cell::new(source),
            listing,
        }))
    }

    // normalization changes the representation of the same TLC object
    pub(crate) fn normalized(&self, set: Lazy) -> Self {
        Self(Rc::new(LazyObject {
            order: self.0.order.clone(),
            set,
            source: Cell::new(self.source()),
            listing: self.0.listing.clone(),
        }))
    }

    /// Whether two handles refer to the same TLC object
    pub fn ptr_eq(a: &Self, b: &Self) -> bool {
        Rc::ptr_eq(&a.0, &b.0)
    }

    /// Whether listing one union builds the other, even through a new source
    pub fn shares_listing(&self, other: &Self) -> bool {
        matches!((self.union_listing(),other.union_listing()), (Some(a),Some(b)) if Rc::ptr_eq(&a.0,&b.0))
    }

    /// Restore a union with the listing state of the original object
    pub fn union(s: Value, listed: Listed) -> Self {
        Self::with_source(
            Lazy::Union(s),
            SetSource::Expression,
            ListingState::Union(listed),
        )
    }

    /// Shared listing marker of a union or binary union
    pub fn union_listing(&self) -> Option<&Listed> {
        match (&**self, &self.0.listing) {
            (Lazy::Cup(_, _, listed), _) | (_, ListingState::Union(listed)) => Some(listed),
            _ => None,
        }
    }

    /// Shared normalization state of a symbolic permutation enumeration
    pub fn permutation_listing(&self) -> Option<&Listed> {
        if let Lazy::Held(_, Value::Lazy(base)) = &**self {
            return base.permutation_listing();
        }
        match &self.0.listing {
            ListingState::Permutations(listed) => Some(listed),
            _ => None,
        }
    }

    pub(crate) fn list_permutations(&self, b: Budget<'_>) {
        if matches!(b.comparison, Comparison::Tlc) {
            self.mark_permutations_listed();
        }
    }

    pub(crate) fn mark_permutations_listed(&self) {
        if let Some(listed) = self.permutation_listing() {
            listed.set();
        }
    }

    /// The cached listing of a literal, distinct from its written order
    pub fn sorted_literal(&self) -> Option<&Items<Value>> {
        self.literal_cache()?.get()
    }

    fn literal_cache(&self) -> Option<&OnceCell<Items<Value>>> {
        match &self.0.listing {
            ListingState::Literal(cache) | ListingState::ModelUnion { cache, .. } => Some(cache),
            _ => None,
        }
    }

    /// Restore a worker's literal without repeating comparisons or changing its structural key
    pub fn listed_literal(written: Items<Value>, sorted: Items<Value>) -> Self {
        Self::with_source(
            Lazy::Unreduced(written, Walk::Elements, Origin::Enum),
            SetSource::Expression,
            ListingState::Literal(Rc::new(OnceCell::from(sorted))),
        )
    }

    fn normalize_literal(&self, xs: &Items<Value>, budget: Budget<'_>) -> R<Items<Value>> {
        if let Some(items) = self.sorted_literal() {
            return Ok(items.clone());
        }
        let items = if xs.len() <= 1 {
            xs.clone()
        } else if let ListingState::ModelUnion { position, .. } = self.0.listing {
            let (last, prefix) = xs.split_last().expect("nonempty model union");
            if position == prefix.len() {
                xs.clone()
            } else {
                budget.items_from(
                    xs.len(),
                    prefix[..position]
                        .iter()
                        .chain(std::iter::once(last))
                        .chain(&prefix[position..])
                        .cloned(),
                )?
            }
        } else {
            let mut sorted = budget.vec_of(xs)?;
            sort_dedup_with(&mut sorted, budget)?;
            budget.items(sorted)?
        };
        if matches!(budget.comparison, Comparison::Tlc)
            && let Some(cache) = self.literal_cache()
        {
            cache.get_or_init(|| items.clone());
        }
        Ok(items)
    }

    /// A value available before TLC starts replay has no source
    pub fn clear_source(&self) {
        self.0.source.set(SetSource::None);
    }

    /// Apply TLC's hasSource check at the operation that caught the fault
    pub fn caught(&self, fault: Fault, budget: Budget<'_>) -> Fault {
        match self.source() {
            SetSource::Expression => budget
                .sources
                .caught(fault, |fault| fault.wrapped().sourced()),
            SetSource::None => fault,
        }
    }
}

/// The boundary between a value's own operation and the operation's caller
///
/// TLC's sets run `equals`, `compareTo`, `size`, `member`, `fingerPrint` and `toString` inside
/// a handler of the receiver, which wraps any exception in a `FingerprintException` where the
/// receiver has a source. The handler belongs to the receiver alone: `toSetEnum` has none, so a
/// fault listing the right operand of `a.equals(b)` leaves through `a`
mod receiver {
    use super::{Budget, Lazy, LazySet, ValueSources};
    use crate::{SetSource, Value};
    use warpspec_value::error::{Fault, R};

    /// A fault raised inside a receiver's operation, before the receiver's handler
    ///
    /// Only this module turns one back into a [`Fault`], so an operation that returns
    /// [`Raised`] cannot reach its caller without the handler
    pub(super) struct Unhandled(Fault);

    impl From<Fault> for Unhandled {
        fn from(fault: Fault) -> Self {
            Self(fault)
        }
    }

    /// The result of an operation still inside its receiver
    pub(super) type Raised<T> = Result<T, Unhandled>;

    impl LazySet {
        /// Run `operation` as this set's own
        pub(super) fn receive<T>(
            &self,
            budget: Budget<'_>,
            operation: impl FnOnce() -> Raised<T>,
        ) -> R<T> {
            operation().map_err(|Unhandled(fault)| self.handled(fault, budget))
        }

        /// Run `operation` as this set's test of the member `x`
        pub(super) fn receive_member(
            &self,
            x: &Value,
            budget: Budget<'_>,
            operation: impl FnOnce() -> Raised<bool>,
        ) -> R<bool> {
            operation().map_err(|Unhandled(fault)| match (budget.sources, &**self, x) {
                // FastTool calls the function before the replay that attaches a
                // source to the product. Its error class decides the initial trace.
                (ValueSources::InitialInvariant, Lazy::Product(_), Value::LazyFun(_)) => fault,
                _ => self.handled(fault, budget),
            })
        }

        // CallStackTool copies SetPredValue without its source. A held set
        // delegates to the original object, which still owns its source
        fn handled(&self, fault: Fault, budget: Budget<'_>) -> Fault {
            match &**self {
                Lazy::Any
                | Lazy::Perms(_)
                | Lazy::Held(..)
                | Lazy::Filter(_)
                | Lazy::FailedFilter(..) => fault,
                Lazy::Interval(..)
                | Lazy::Nat
                | Lazy::Int
                | Lazy::Strings
                | Lazy::Seq(_)
                | Lazy::Subset(_)
                | Lazy::FunSet(..)
                | Lazy::RecSet(_)
                | Lazy::Product(_)
                | Lazy::Cup(..)
                | Lazy::Cap(..)
                | Lazy::Diff(..)
                | Lazy::Union(_)
                | Lazy::Unreduced(..) => self.caught(fault, budget),
            }
        }
    }

    impl Value {
        /// Run `operation` as this value's own
        ///
        /// Only a lazy set records whether it has a source. For any other set, tuple, record or
        /// function, the evaluator tells it through `source`, asked once a fault needs it
        #[inline]
        pub(super) fn receive<T>(
            &self,
            budget: Budget<'_>,
            source: impl FnOnce() -> SetSource,
            operation: impl FnOnce() -> Raised<T>,
        ) -> R<T> {
            operation().map_err(|Unhandled(fault)| match self {
                Value::Lazy(set) => set.handled(fault, budget),
                Value::Set(_) | Value::Seq(..) | Value::Rec(..) | Value::Fun(..) => {
                    match source() {
                        SetSource::Expression => budget
                            .sources
                            .caught(fault, |fault| fault.wrapped().sourced()),
                        SetSource::None => fault,
                    }
                }
                Value::Bool(_)
                | Value::Int(_)
                | Value::Str(_)
                | Value::Model(_)
                | Value::LazyFun(_) => fault,
            })
        }
    }
}

use receiver::Raised;

impl Value {
    /// Run `operation`, an operation of this value that the evaluator does part of itself
    ///
    /// `source` tells whether TLC gave this value a source. A lazy set records its own
    #[inline]
    pub fn receiving<T>(
        &self,
        source: impl FnOnce() -> SetSource,
        budget: Budget<'_>,
        operation: impl FnOnce() -> R<T>,
    ) -> R<T> {
        self.receive(budget, source, || Ok(operation()?))
    }
}

/// The source of a value whose evaluator is not there to tell it
fn unrecorded() -> SetSource {
    SetSource::None
}

/// A fault raised inside a receiver's operation
fn raise<T>(fault: Fault) -> Raised<T> {
    Err(fault.into())
}

impl From<Lazy> for LazySet {
    fn from(set: Lazy) -> Self {
        Self::new(set)
    }
}

impl std::ops::Deref for LazySet {
    type Target = Lazy;

    fn deref(&self) -> &Lazy {
        &self.0.set
    }
}

impl AsRef<Lazy> for LazySet {
    fn as_ref(&self) -> &Lazy {
        self
    }
}

/// A set kept unlisted
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Lazy {
    /// Universal set, which has no enumeration or equality operation
    Any,
    /// Permutations of a finite domain, stored without listing its bijections
    Perms(Value),
    /// `a..b`
    Interval(i64, i64),
    Nat,
    Int,
    /// `STRING`
    Strings,
    /// `SUBSET S`
    Subset(Value),
    /// `[S -> T]`
    FunSet(Value, Value),
    /// `[a : S, ...]`, sorted by field
    RecSet(Vec<(Atom, Value)>),
    /// `S \X T \X ...`
    Product(Vec<Value>),
    /// `Seq(S)`
    Seq(Value),
    /// `S \cup T` kept lazy (`SetCupValue`), tracking whether TLC has converted and cached
    /// its sorted listing in place (`convertAndCache`)
    Cup(Value, Value, Listed),
    /// `S \cap T` with neither side enumerable, which TLC keeps unlisted to test membership in
    Cap(Value, Value),
    /// `S \ T` with `S` infinite, which TLC keeps unlisted to test membership in
    Diff(Value, Value),
    /// `UNION S` kept lazy (`UnionValue`), for any `S` that is not a set enumeration of set
    /// enumerations. TLC tests a member against each member of `S` in turn ([`union_member`])
    /// and asks each whether it is finite ([`union_finite`]), listing the union only where it
    /// must (to size, compare, write, enumerate or fingerprint it)
    Union(Value),
    /// `{x \in S : P}` kept lazy (`SetPredValue`) as an opaque evaluator handle
    Filter(LazyFilterId),
    /// A set TLC keeps lazy until it must normalize it (`{x \in S : P}` over an `S` that is
    /// no set enumeration or interval, `S \cap T` with neither one, and `S \ T` with `S` no
    /// one), listed as the interpreter built it, in the order [`Walk`] says, with the sets
    /// TLC built it from. TLC's `-maxSetSize` bounds it only where TLC normalizes it, never
    /// in a membership test or an `x' \in` walk
    Unreduced(Items<Value>, Walk, Origin),
    /// A lazy set other than an interval kept inside a value or a state, listed sorted and
    /// without repeats, and the set TLC holds there, the second value. TLC holds no set
    /// enumeration there, so the set is never `Reducible`, and TLC tests a member against
    /// the set it holds rather than the listing. Listing it settled `-maxSetSize`, which
    /// bounds the same count wherever it is listed again
    Held(Items<Value>, Value),
    /// A lazy filter `{x \in S : P}` over a non-`Reducible` base `S` whose predicate raised a
    /// TLC evaluation fault while walking `S` after yielding `passed`: TLC builds a
    /// `SetPredValue` without evaluating `P`, yields `passed` on demand in `elements()`, and
    /// raises the fault only if walked past `passed` or forced (`toSetEnum`, `toString`,
    /// `size`, `=`, or `fingerPrint`)
    FailedFilter(Value, Items<Value>, FilterFailure),
}

impl Lazy {
    /// Constructs an un-converted `S \cup T` (`SetCupValue`)
    pub fn cup(a: Value, b: Value) -> Self {
        Self::Cup(a, b, Listed::default())
    }
}

/// The sets TLC built a [`Lazy::Unreduced`] set from, which it tests a member against
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Origin {
    /// `{x \in S : P}`, holding S: TLC tests `x \in S` and then `P(x)` until it lists the
    /// filter, and the listing after
    Filter(Value, Listed),
    /// `S \cap T`, which TLC tests as `x \in S /\ x \in T`
    Cap(Value, Value),
    /// `S \ T`, which TLC tests as `x \in S /\ x \notin T`
    Diff(Value, Value),
    /// A literal or mapped set whose comparisons can fail or depend on operand order.
    /// Membership scans the written order until a successful listing sorts the set
    Enum,
}

/// Whether TLC has listed a filter (`SetPredValue.convertAndCache`), which it does to
/// fingerprint, compare, size or permute it, and after which it tests a member against the
/// listing. It is shared by every copy of the filter, as TLC shares the one object, and is
/// set only where the interpreter knows TLC listed the filter: fingerprinting a state that
/// holds it. Equality, order and hashing ignore it
#[derive(Clone, Default)]
pub struct Listed(Rc<Cell<bool>>);

impl Listed {
    /// Creates a [`Listed`] cell with an explicit initial state
    pub fn of(known: bool) -> Self {
        Self(Rc::new(Cell::new(known)))
    }

    /// Whether TLC is known to have listed the filter or union in place
    pub fn known(&self) -> bool {
        self.0.get()
    }

    /// Marks the filter or union as converted and cached in place
    pub fn set(&self) {
        self.0.set(true);
    }
}

impl PartialEq for Listed {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for Listed {}

impl PartialOrd for Listed {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Listed {
    fn cmp(&self, _: &Self) -> Ordering {
        Ordering::Equal
    }
}

impl Hash for Listed {
    fn hash<H: Hasher>(&self, _: &mut H) {}
}

/// The order the members of a [`Lazy::Unreduced`] set are held in
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Walk {
    /// Sorted in TLC's order and without repeats, as a listed set
    Sorted,
    /// In the order TLC's `elements()` walks them, which takes a lazy union's sides one after
    /// the other, so unsorted and with a member of both met twice
    Elements,
}

/// The kinds of value TLC tells apart
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Kind {
    Bool,
    Int,
    Str,
    Model,
    Set,
    Fcn,
}

pub(crate) enum IntervalCheck {
    Equality,
    Left,
    Right,
}

impl Value {
    pub const TRUE: Value = Value::Bool(true);
    pub const FALSE: Value = Value::Bool(false);

    /// The empty set
    pub fn empty_set() -> Value {
        Value::Set(no_values())
    }

    /// The empty sequence
    pub fn empty_seq() -> Value {
        Value::Seq(no_values(), Dom::Tuple)
    }

    /// A tuple, whose domain is the interval `1..n`
    pub fn tuple(xs: Items<Value>) -> Value {
        Value::Seq(xs, Dom::Tuple)
    }

    pub fn kind(&self) -> Kind {
        match self {
            Value::Bool(_) => Kind::Bool,
            Value::Int(_) => Kind::Int,
            Value::Str(_) => Kind::Str,
            Value::Model(_) => Kind::Model,
            Value::Set(_) | Value::Lazy(_) => Kind::Set,
            Value::Seq(..) | Value::Rec(..) | Value::Fun(..) | Value::LazyFun(_) => Kind::Fcn,
        }
    }

    /// What TLC calls the value in an error
    pub fn describe(&self) -> &'static str {
        match self {
            Value::Bool(_) => "boolean",
            Value::Int(_) => "integer",
            Value::Str(_) => "string",
            Value::Model(_) => "model value",
            Value::Set(_) | Value::Lazy(_) => "set",
            Value::Seq(..) => "tuple",
            Value::Rec(..) => "record",
            Value::Fun(..) | Value::LazyFun(_) => "function",
        }
    }

    pub fn as_bool(&self) -> R<bool> {
        match self {
            Value::Bool(b) => Ok(*b),
            v => Err(Fault::eval(format!(
                "A non-boolean expression ({} {}) was used as a formula",
                v.describe(),
                v
            ))),
        }
    }

    pub fn as_int(&self) -> R<i64> {
        match self {
            Value::Int(i) => Ok(*i),
            v => Err(Fault::eval(format!(
                "Attempted to use {} {} as an integer",
                v.describe(),
                v
            ))),
        }
    }

    /// A set from members in any order, sorted and deduplicated in TLC's order under `budget`,
    /// checked against TLC's `ValueVec` bound (`max(10, max_set_size)`). When `strict_cmp` is
    /// true (a nonempty union that TLC eagerly compares), a comparison failure stays a TLC
    /// evaluation error; otherwise it becomes `MaybeEval`
    pub fn set(xs: Vec<Value>, budget: Budget<'_>, strict_cmp: bool) -> R<Value> {
        let len = xs.len() as u64;
        budget.check_set_size(len)?;
        Self::set_unsized(xs, budget, strict_cmp)
    }

    /// A set TLC keeps lazy (a filter, intersection, difference or union it normalizes only
    /// when it must) built from `origin`, whose members, `xs`, the interpreter met in TLC's
    /// `elements()` order: sorted and without repeats where `sorted` says the walk was. It is
    /// kept apart from a listed set so `-maxSetSize` bounds it only where TLC normalizes it
    pub fn unreduced_walk(xs: Items<Value>, sorted: bool, origin: Origin) -> Value {
        let walk = if sorted { Walk::Sorted } else { Walk::Elements };
        Value::Lazy(LazySet::new(Lazy::Unreduced(xs, walk, origin)))
    }

    /// A set enumeration (`SetEnumValue`) of the entries `xs`, a literal's or a map's: listed
    /// where its members compare and repeat none. TLC holds the entries as written, repeats
    /// included, until something normalizes the set in place, and an eager `\cup` copies them
    /// all, so a set with a repeat keeps them; one whose members cannot be compared keeps
    /// written order
    pub fn enumeration(mut xs: Vec<Value>, budget: Budget<'_>) -> R<Value> {
        let storage = budget.for_storage();
        for x in &mut xs {
            budget.tick()?;
            normalize_in_place(x, storage)?;
        }
        match concrete_order(&xs, budget)? {
            ConcreteOrder::Incomparable | ConcreteOrder::Sorted { repeats: true, .. } => {
                Ok(Self::unreduced_walk(budget.items(xs)?, false, Origin::Enum))
            }
            ConcreteOrder::Sorted {
                order,
                repeats: false,
            } => {
                permute(&mut xs, order, budget.for_storage())?;
                Ok(Self::Set(budget.items(xs)?))
            }
        }
    }

    /// A set from members in any order, sorted and deduplicated in TLC's order under `budget`,
    /// without a `ValueVec` growth check (for literal `{e1, ..., en}` which TLC pre-allocates
    /// with `new ValueVec(alen)`, and sets whose `ValueVec` pushes were already checked)
    pub fn set_unsized(mut xs: Vec<Value>, budget: Budget<'_>, strict_cmp: bool) -> R<Value> {
        for x in &mut xs {
            budget.tick()?;
            normalize_in_place(x, budget)?;
        }
        let r = sort_dedup_with(&mut xs, budget);
        if strict_cmp {
            r?;
        } else {
            unsorted(r, "a set")?;
        }
        Ok(Value::Set(budget.items(xs)?))
    }

    /// A set from members already sorted and deduplicated
    pub fn set_sorted(xs: Items<Value>) -> Value {
        Value::Set(xs)
    }

    /// A sequence or tuple
    pub fn seq(mut xs: Vec<Value>, budget: Budget<'_>) -> R<Value> {
        for x in &mut xs {
            normalize_in_place(x, budget)?;
        }
        Ok(Value::tuple(budget.items(xs)?))
    }

    /// Build over an already normalized set enumeration without comparing its keys again
    pub fn on_normalized_domain(
        mut kv: Vec<(Value, Value)>,
        dom: Dom,
        budget: Budget<'_>,
    ) -> R<Value> {
        for (k, v) in &mut kv {
            normalize_in_place(k, budget)?;
            normalize_in_place(v, budget)?;
        }
        fun_sorted(kv, dom, budget)
    }

    /// A function from its graph, keys in any order and distinct, in its canonical form, its
    /// domain in form `dom`
    pub fn fun(mut kv: Vec<(Value, Value)>, dom: Dom, budget: Budget<'_>) -> R<Value> {
        for (k, v) in &mut kv {
            normalize_in_place(k, budget)?;
            normalize_in_place(v, budget)?;
        }
        unsorted(
            try_sort_by(&mut kv, budget, |a, b| {
                let order = cmp(&a.0, &b.0, budget)?;
                if cmp(&b.0, &a.0, budget)? != order.reverse() {
                    return Err(Fault::unsupported("inconsistent function key order"));
                }
                Ok(order)
            }),
            "a function's keys",
        )?;
        fun_sorted(kv, dom, budget)
    }

    /// A merged graph must support comparisons in both directions before binary search
    pub fn merged_function(entries: Vec<(Value, Value)>, budget: Budget<'_>) -> R<Value> {
        for pair in entries.windows(2) {
            budget.tick()?;
            let [(a, _), (b, _)] = pair else {
                unreachable!()
            };
            // TLC can defer normalization. A lazy key may fail to compare to a
            // model value even when the model value compares to it successfully
            let check = || {
                if cmp(a, b, budget)? == Ordering::Less && cmp(b, a, budget)? == Ordering::Greater {
                    Ok(())
                } else {
                    Err(Fault::unsupported("inconsistent function key order"))
                }
            };
            unsorted(check(), "a merged function's keys")?;
        }
        fun_sorted(entries, Dom::Listed, budget)
    }

    /// A record from its fields, in any order and distinct
    pub fn rec(fs: Vec<(Atom, Value)>, budget: Budget<'_>) -> R<Value> {
        Self::rec_with_form(fs, RecordForm::Record, budget)
    }

    pub(crate) fn rec_with_form(
        mut fs: Vec<(Atom, Value)>,
        form: RecordForm,
        budget: Budget<'_>,
    ) -> R<Value> {
        for (_, v) in &mut fs {
            normalize_in_place(v, budget)?;
        }
        if fs.is_empty() {
            return Ok(Value::empty_seq());
        }
        fs.sort_by(|a, b| a.0.cmp(&b.0));
        Ok(Value::Rec(budget.items(fs)?, form))
    }

    /// A record literal in written field order, as TLC's RcdConstructor builds it: the
    /// canonical fields serve lookup and hashing while display keeps the source order until
    /// a comparison normalizes it
    pub fn written_record(mut fs: Vec<(Atom, Value)>, budget: Budget<'_>) -> R<Value> {
        for (_, v) in &mut fs {
            normalize_in_place(v, budget)?;
        }
        if fs.is_empty() {
            return Ok(Value::empty_seq());
        }
        Value::insertion_record(fs, budget)
    }

    /// Mark a fresh record literal built by TLC's diagnostic pass, including one
    /// that a later function lookup will compare as a domain key
    pub fn diagnostic_record(fs: Vec<(Atom, Value)>, budget: Budget<'_>) -> R<Value> {
        let record = Self::written_record(fs, budget)?;
        if let Self::Rec(fields, RecordForm::Record) = &record {
            fields.0.record_source().set(true);
        }
        Ok(record)
    }

    /// The members of a set, listed under `budget` as `toSetEnum` does: it enforces TLC's
    /// `ValueVec` set bound and leaves a fault to whichever operation called it
    pub fn members(&self, budget: Budget<'_>) -> R<Items<Value>> {
        self.members_inner(budget, Listing::Normalized)
    }

    /// [`Value::members`] for an operand of the operation a receiver is running
    fn to_set_enum(&self, budget: Budget<'_>) -> Raised<Items<Value>> {
        Ok(self.members(budget)?)
    }

    /// TLC's elements(NORMALIZED) calls toSetEnum directly, outside a sourced value operation
    pub fn normalized_members(&self, budget: Budget<'_>) -> R<Items<Value>> {
        self.members_inner(budget, Listing::Normalized)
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

    /// Whether a value is a set, listed or not
    pub fn is_set(&self) -> bool {
        matches!(self, Value::Set(_) | Value::Lazy(_))
    }

    /// Whether a value is a function, a record or a sequence
    pub fn is_fcn(&self) -> bool {
        matches!(
            self,
            Value::Seq(..) | Value::Rec(..) | Value::Fun(..) | Value::LazyFun(_)
        )
    }

    /// Whether this value (or any nested part) holds an unlisted lazy set or lazy function,
    /// or a container whose order a comparison can still change, that must be normalized
    /// when fingerprinted
    pub fn needs_fingerprint_norm(&self) -> bool {
        if self.has_mutable_order()
            || self.insertion_order().is_some()
            || self.sort_fault().is_some()
        {
            return true;
        }
        match self {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => false,
            Value::Set(xs) | Value::Seq(xs, _) => xs.needs_fingerprint_norm(),
            Value::Rec(fs, _) => fs.needs_fingerprint_norm(),
            Value::Fun(kv, _) => kv.needs_fingerprint_norm(),
            Value::LazyFun(_) => true,
            Value::Lazy(l) => match &**l {
                Lazy::Interval(a, b) => interval_len(*a, *b) > LIST_LIMIT,
                Lazy::Held(xs, _) => xs.needs_fingerprint_norm(),
                Lazy::Unreduced(_, _, Origin::Enum) => true,
                _ => true,
            },
        }
    }

    /// The value as TLC keeps it in a state or inside another value: an interval as it is,
    /// which TLC prints as written (`1..2`), and any other lazy set listed
    pub fn normalized(mut self, budget: Budget<'_>) -> R<Value> {
        normalize_in_place(&mut self, budget)?;
        Ok(self)
    }

    /// The members of a listed set: a set enumeration, or a set TLC holds lazily that the
    /// interpreter listed to keep inside a value or state, which equals its listing
    pub fn listed(&self) -> Option<&Items<Value>> {
        match self {
            Value::Set(xs) => Some(xs),
            Value::Lazy(l) => match &**l {
                Lazy::Held(xs, _) => Some(xs),
                _ => None,
            },
            _ => None,
        }
    }

    /// The ends of an interval
    pub(crate) fn interval(&self) -> Option<(i64, i64)> {
        match self {
            Value::Lazy(l) => match **l {
                Lazy::Interval(a, b) => Some((a, b)),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether TLC holds this function unbuilt ([`Dom::Unbuilt`])
    pub fn unbuilt(&self) -> bool {
        self.domain_form() == Some(Dom::Unbuilt) && !matches!(self, Value::LazyFun(_))
    }

    // RecordValue.getDomain builds a separate set without sorting the record
    pub(crate) fn prepare_domain(&self, budget: Budget<'_>) -> R<()> {
        if !matches!(self, Value::Rec(_, RecordForm::Record)) {
            budget.compare_function(self)?;
        }
        Ok(())
    }

    // compareToInterval checks the key class even for untyped model values
    pub(crate) fn check_interval_key(
        &self,
        key: &Value,
        check: IntervalCheck,
        b: Budget<'_>,
    ) -> R<()> {
        if matches!(
            self,
            Self::Fun(_, Dom::Interval) | Self::Seq(_, Dom::Interval | Dom::Tuple)
        ) && !matches!(key, Self::Int(_))
        {
            let detail = match check {
                IntervalCheck::Equality => "an integer with non-integer:",
                IntervalCheck::Left => "integer with non-integer:",
                IntervalCheck::Right => "integer with non-integer",
            };
            return Err(Fault::eval(format!(
                "Attempted to compare {detail}\n{}.",
                crate::formats::ppr(&key.to_tla_string(b)?)
            )));
        }
        Ok(())
    }

    /// The domain of a function, in the form it was built in
    pub fn domain(&self, budget: Budget<'_>) -> R<Value> {
        self.prepare_domain(budget)?;
        match self {
            // TLC's domain is the set the function was built on, which may raise an error
            // testing a member where its listing, empty, does not
            Value::Seq(xs, Dom::Unbuilt) if xs.is_empty() => Err(Fault::unsupported(
                "DOMAIN of an empty function built on a set TLC holds unbuilt, which it tests members against",
            )),
            Value::Seq(xs, Dom::Interval | Dom::Tuple) => Ok(Value::Lazy(LazySet::new(
                Lazy::Interval(1, xs.len() as i64),
            ))),
            Value::Seq(xs, Dom::Listed | Dom::Unbuilt) => Ok(Value::set_sorted(
                budget.items_from(xs.len(), (1..=xs.len() as i64).map(Value::Int))?,
            )),
            Value::Rec(fs, _) => Ok(Value::set_sorted(
                budget.items_from(fs.len(), fs.iter().map(|(a, _)| Value::Str(a.clone())))?,
            )),
            Value::Fun(kv, Dom::Interval) => match (kv.first(), kv.last()) {
                (Some((Value::Int(a), _)), Some((Value::Int(b), _))) => {
                    Ok(Value::Lazy(LazySet::new(Lazy::Interval(*a, *b))))
                }
                _ => unreachable!("a function on an interval has integer keys"),
            },
            Value::Fun(kv, Dom::Listed | Dom::Unbuilt) => Ok(Value::set_sorted(
                budget.items_from(kv.len(), kv.iter().map(|(k, _)| k.clone()))?,
            )),
            Value::LazyFun(id) => budget.lazy_eval()?.fun_domain(*id),
            v => Err(Fault::eval(format!(
                "Attempted to compute the domain of {} {}, which is not a function",
                v.describe(),
                v
            ))),
        }
    }

    /// The function's graph, in key order
    pub fn graph(&self, budget: Budget<'_>) -> R<Option<Vec<(Value, Value)>>> {
        if let Some(f) = self.sort_fault() {
            return Err(f.to_fault());
        }
        Ok(Some(match self {
            Value::Seq(xs, _) => budget.collect(
                xs.iter()
                    .enumerate()
                    .map(|(i, x)| (Value::Int(i as i64 + 1), x.clone())),
            )?,
            Value::Rec(fs, _) => {
                budget.collect(fs.iter().map(|(a, v)| (Value::Str(a.clone()), v.clone())))?
            }
            Value::Fun(kv, _) => budget.vec_of(kv)?,
            Value::LazyFun(id) => return budget.lazy_eval()?.fun_materialize(*id)?.graph(budget),
            _ => return Ok(None),
        }))
    }

    // comparisons have already checked the domain fault, so explicit keys
    // can be borrowed even during the many comparisons of a set sort
    fn comparison_graph(&self, b: Budget<'_>) -> R<std::borrow::Cow<'_, [(Value, Value)]>> {
        match self {
            Self::Fun(kv, _) => Ok(std::borrow::Cow::Borrowed(kv)),
            _ => Ok(std::borrow::Cow::Owned(
                self.graph(b)?.expect("function graph"),
            )),
        }
    }

    /// `f[k]`, or None when `k` is not in the domain; an error where TLC cannot compare `k`
    /// with the domain's members
    pub fn apply(&self, k: &Value, budget: Budget<'_>) -> R<Option<Value>> {
        Ok(match self {
            Value::LazyFun(id) => return budget.lazy_eval()?.fun_select(*id, k),
            Value::Seq(xs, _) => self.select_slot(k, budget)?.map(|i| xs[i].clone()),
            Value::Rec(fs, _) => self.select_slot(k, budget)?.map(|i| fs[i].1.clone()),
            Value::Fun(kv, _) => kv.lookup_slot(k, budget)?.map(|i| kv[i].1.clone()),
            _ => return self.select_slot(k, budget).map(|_| None),
        })
    }

    /// The value as TLC prints it in a message, a trace or `Print`, where a set TLC cannot
    /// list prints as written
    pub fn write_tla(&self, out: &mut String) {
        // diagnostic writing has no step that fails
        let written = self.write_as(out, Writing::Diagnostic);
        debug_assert!(written.is_ok(), "diagnostic writing failed: {written:?}");
    }

    /// The value as TLC's `ToString` writes it: TLC lists a set it holds described before it
    /// writes it, and fails where listing or counting it fails (`ToString(Nat \ {0})`), where
    /// [`Value::write_tla`] writes such a set as an expression instead
    pub fn to_tla_string(&self, budget: Budget<'_>) -> R<String> {
        let mut s = String::new();
        self.write_as(&mut s, Writing::Strict(budget))?;
        Ok(s)
    }

    /// Java module diagnostics use Value.toString(), not the ToString operator
    pub fn argument_text(&self, budget: Budget<'_>) -> R<String> {
        let mut s = String::new();
        self.write_as(&mut s, Writing::Argument(budget))?;
        Ok(s)
    }

    fn write_as(&self, out: &mut String, mode: Writing<'_>) -> R<()> {
        // `ToString` writes a string as large as the value, so in strict writing the text
        // keeps room for the next leaf or delimiter, admitted as it grows; a message is
        // written unadmitted, as it must not fail
        let room = |out: &mut String, n: usize| match mode {
            Writing::Strict(budget) | Writing::Argument(budget) => {
                budget.reserve_str(out, WRITE_SLACK.saturating_add(n))
            }
            Writing::Diagnostic => Ok(()),
        };
        // an escaped character takes at most two bytes per byte
        let leaf = match self {
            Value::Str(s) => s.as_str().len().saturating_mul(2),
            Value::Model(s) => s.as_str().len(),
            _ => 0,
        };
        room(out, leaf)?;
        let list = |out: &mut String, open: &str, xs: &[Value], close: &str| -> R<()> {
            out.push_str(open);
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                x.write_as(out, mode)?;
                room(out, 0)?;
            }
            out.push_str(close);
            Ok(())
        };
        match self {
            Value::Bool(b) => out.push_str(if *b { "TRUE" } else { "FALSE" }),
            Value::Int(i) => {
                let _ = write!(out, "{i}");
            }
            Value::Str(s) => {
                let _ = write_str_lit(out, s.as_str());
            }
            Value::Model(m) => out.push_str(m.as_str()),
            Value::Set(xs) => list(out, "{", xs, "}")?,
            Value::Seq(xs, _) => list(out, "<<", xs, ">>")?,
            Value::Rec(fs, form)
                if *form == RecordForm::Record
                    || fs
                        .iter()
                        .all(|(n, _)| warpspec_value::text::is_name(n.as_str())) =>
            {
                out.push('[');
                for (i, (n, v)) in crate::order::fields_in_tlc_order(fs).enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    room(out, n.as_str().len())?;
                    out.push_str(n.as_str());
                    out.push_str(" |-> ");
                    v.write_as(out, mode)?;
                    room(out, 0)?;
                }
                out.push(']');
            }
            Value::Rec(fs, _) => {
                out.push('(');
                for (i, (n, v)) in crate::order::fields_in_tlc_order(fs).enumerate() {
                    if i > 0 {
                        out.push_str(" @@ ");
                    }
                    Value::Str(n.clone()).write_as(out, mode)?;
                    room(out, 0)?;
                    out.push_str(" :> ");
                    v.write_as(out, mode)?;
                    room(out, 0)?;
                }
                out.push(')');
            }
            Value::Fun(kv, _) => {
                // duplicate names can still print as a record before normalization fails
                let record = self.sort_fault().is_some()
                    && kv.iter().all(
                        |(k, _)| matches!(k, Value::Str(n) if warpspec_value::text::is_name(n.as_str())),
                    );
                out.push(if record { '[' } else { '(' });
                for (i, (k, v)) in self
                    .print_entries(kv, !matches!(mode, Writing::Diagnostic))?
                    .enumerate()
                {
                    if i > 0 {
                        out.push_str(if record { ", " } else { " @@ " });
                    }
                    if record && let Value::Str(n) = k {
                        room(out, n.as_str().len())?;
                        out.push_str(n.as_str());
                        out.push_str(" |-> ");
                    } else {
                        k.write_as(out, mode)?;
                        room(out, 0)?;
                        out.push_str(" :> ");
                    }
                    v.write_as(out, mode)?;
                    room(out, 0)?;
                }
                out.push(if record { ']' } else { ')' });
            }
            Value::LazyFun(id) => match mode {
                Writing::Argument(budget) => {
                    let eval = budget.lazy_eval()?;
                    match eval.fun_for_message(*id)? {
                        Some(graph) => graph.write_as(out, mode)?,
                        None => {
                            out.push_str(&eval.fun_source(*id)?.unwrap_or_else(|| self.to_string()))
                        }
                    }
                }
                Writing::Strict(budget) => match budget.lazy_eval()?.fun_materialize(*id) {
                    Ok(v) => v.write_as(out, mode)?,
                    Err(f @ (Fault::EffectRequired | Fault::Unsupported(_))) => return Err(f),
                    Err(_) => {
                        return Err(Fault::unsupported(
                            "ToString of an infinite lazy function, which TLC writes in its AST form",
                        ));
                    }
                },
                Writing::Diagnostic => out.push_str("<function>"),
            },
            Value::Lazy(l) => match &**l {
                // TLC prints an empty interval as the empty set
                Lazy::Interval(a, b) if b < a => out.push_str("{}"),
                Lazy::Interval(a, b) => {
                    let _ = write!(out, "{a}..{b}");
                }
                Lazy::Any => out.push_str("ANY"),
                Lazy::Perms(base) if matches!(mode, Writing::Diagnostic) => {
                    out.push_str("Permutations(");
                    base.write_as(out, mode)?;
                    out.push(')');
                }
                Lazy::Nat => out.push_str("Nat"),
                Lazy::Int => out.push_str("Int"),
                Lazy::Strings => out.push_str("STRING"),
                Lazy::Seq(s) => {
                    out.push_str("Seq(");
                    s.write_as(out, mode)?;
                    room(out, 0)?;
                    out.push(')');
                }
                _ => match mode {
                    Writing::Strict(budget) | Writing::Argument(budget) => {
                        write_strict_lazy(out, l, budget, mode)?
                    }
                    // an unlisted set prints as written, since listing it fails and its
                    // failure prints the set
                    Writing::Diagnostic if let Some(expr) = l.subset_expression() => {
                        expr.write_unlisted(out)
                    }
                    Writing::Diagnostic if is_unlisted(l) => l.write_unlisted(out),
                    Writing::Diagnostic => match materialize(l, Budget::DIAGNOSTIC) {
                        Ok(v) => v.write_tla(out),
                        Err(_) => l.write_unlisted(out),
                    },
                },
            },
        }
        Ok(())
    }

    /// The value as the runner's JSON: sets and sequences as arrays, records as objects, a
    /// function as an object when its keys are all numbers, all strings, all model values or
    /// all Booleans, and as `[key, value]` pairs otherwise
    pub fn to_json(&self) -> Json {
        match self {
            Value::Bool(b) => json!(b),
            Value::Int(i) => json!(i),
            Value::Str(s) | Value::Model(s) => json!(s.as_str()),
            Value::Set(xs) | Value::Seq(xs, _) => {
                Json::Array(xs.iter().map(Value::to_json).collect())
            }
            Value::Rec(fs, _) => Json::Object(
                crate::order::fields_in_tlc_order(fs)
                    .map(|(n, v)| (n.as_str().to_string(), v.to_json()))
                    .collect(),
            ),
            Value::Fun(kv, _) => {
                let key = |k: &Value| match k {
                    Value::Int(i) => Some((0, i.to_string())),
                    Value::Bool(b) => Some((1, if *b { "TRUE" } else { "FALSE" }.to_string())),
                    Value::Str(s) => Some((2, s.as_str().to_string())),
                    Value::Model(s) => Some((3, s.as_str().to_string())),
                    _ => None,
                };
                let keyed: Option<Vec<(u8, String)>> = kv.iter().map(|(k, _)| key(k)).collect();
                let keys = keyed
                    .filter(|ks| ks.iter().all(|(c, _)| *c == ks[0].0))
                    .map(|ks| ks.into_iter().map(|(_, k)| k).collect::<Vec<_>>());
                match keys {
                    Some(keys) => Json::Object(
                        keys.into_iter()
                            .zip(kv.iter())
                            .map(|(k, (_, v))| (k, v.to_json()))
                            .collect(),
                    ),
                    None => Json::Array(
                        kv.iter()
                            .map(|(k, v)| json!([k.to_json(), v.to_json()]))
                            .collect(),
                    ),
                }
            }
            Value::LazyFun(_) => json!("<function>"),
            Value::Lazy(l) if l.subset_expression().is_some() => json!(self.to_string()),
            Value::Lazy(l) => match materialize(l, Budget::DIAGNOSTIC) {
                Ok(v) => v.to_json(),
                Err(_) => {
                    let mut s = String::new();
                    self.write_tla(&mut s);
                    json!(s)
                }
            },
        }
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut s = String::new();
        self.write_tla(&mut s);
        f.write_str(&s)
    }
}

impl fmt::Debug for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if f.sign_minus() {
            // ordinary TLC printing hides the receiver and domain order; 128-bit digest
            let mut h1 = std::hash::DefaultHasher::new();
            let mut h2 = std::hash::DefaultHasher::new();
            0u64.hash(&mut h1);
            0x9e37_79b9_7f4a_7c15u64.hash(&mut h2);
            self.hash_runtime_identity(&mut h1);
            self.hash_runtime_identity(&mut h2);
            return write!(f, "Value#{:016x}{:016x}", h1.finish(), h2.finish());
        }
        fmt::Display::fmt(self, f)
    }
}

// Structural equality and hashing, which on canonical (listed) values is TLA+ equality. An
// interval, which a value or state keeps as written, and a held set equal and hash as their
// listed sets, so a state's identity never depends on how its sets were built
impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        if matches!(self, Value::Lazy(_)) || matches!(other, Value::Lazy(_)) {
            match (self.interval(), other.interval()) {
                (Some((a, b)), Some((c, d))) => return (b < a && d < c) || (a == c && b == d),
                (Some((a, b)), None) => return lists_interval(other, a, b),
                (None, Some((c, d))) => return lists_interval(self, c, d),
                (None, None) => {}
            }
            if let (Some(a), Some(b)) = (self.listed(), other.listed()) {
                return a == b;
            }
        }
        match (self, other) {
            (Value::Rec(fs, _), Value::Seq(xs, _)) | (Value::Seq(xs, _), Value::Rec(fs, _)) => {
                fs.is_empty() && xs.is_empty()
            }
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Str(a), Value::Str(b)) | (Value::Model(a), Value::Model(b)) => a == b,
            // a function's domain form is how TLC holds it, not part of the value
            (Value::Set(a), Value::Set(b)) | (Value::Seq(a, _), Value::Seq(b, _)) => a == b,
            (Value::Rec(a, _), Value::Rec(b, _)) => a == b,
            // replay can hold a JSON record alongside an explicit string
            // function when its keys cannot be compiled as field names
            (Value::Rec(..), Value::Fun(..)) | (Value::Fun(..), Value::Rec(..)) => {
                function_order(self, other).is_eq()
            }
            (Value::Fun(a, _), Value::Fun(b, _)) => a == b,
            (Value::LazyFun(a), Value::LazyFun(b)) => a == b,
            (Value::Lazy(a), Value::Lazy(b)) => **a == **b,
            _ => false,
        }
    }
}

impl Eq for Value {}

impl Hash for Value {
    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.hash64());
    }
}

/// The kinds' seeds of [`Value::hash64`], which keep a value of one kind from hashing as a
/// value of another with the same payload
const H_BOOL: u64 = 0x9e37_79b9_7f4a_7c15;
const H_INT: u64 = 0x6a09_e667_f3bc_c908;
const H_STR: u64 = 0xbb67_ae85_84ca_a73b;
const H_MODEL: u64 = 0x3c6e_f372_fe94_f82b;
const H_SET: u64 = 0xa54f_f53a_5f1d_36f1;
const H_SEQ: u64 = 0x510e_527f_ade6_82d1;
const H_FUN: u64 = 0x1f83_d9ab_fb41_bd6b;
const H_LAZY_FUN: u64 = 0x369d_ea0f_31a5_3f85;
const H_LAZY: u64 = 0x5be0_cd19_137e_2179;
const H_INTERVAL: u64 = 0x9b05_688c_2b3e_6c1f;

/// Structural hash of a non-empty integer interval `a..b` (`a <= b`), computed in O(1)
#[inline]
fn interval_hash(a: i64, b: i64) -> u64 {
    debug_assert!(a <= b);
    mix(H_INTERVAL ^ mix(a as u64) ^ mix(b as u64).rotate_left(31))
}

/// Returns `Some((a, b))` in O(1) when a sorted, deduplicated set lists the non-empty integer
/// interval `a..b` (all `Value::Int` values sit in one contiguous block in both TLC order and
/// `Ord`)
#[inline]
fn listed_interval(xs: &Items<Value>) -> Option<(i64, i64)> {
    let (Some(&Value::Int(a)), Some(&Value::Int(b))) = (xs.first(), xs.last()) else {
        return None;
    };
    (a <= b && b.abs_diff(a) == (xs.len() - 1) as u64).then_some((a, b))
}

/// Structural hash of a listed set, matching [`Lazy::Interval`] in O(1) when the set lists a
/// contiguous integer interval
#[inline]
fn set_hash(xs: &Items<Value>) -> u64 {
    if let Some((a, b)) = listed_interval(xs) {
        interval_hash(a, b)
    } else {
        mix(H_SET ^ xs.content_hash())
    }
}

impl Value {
    /// The structural hash, equal for equal values: an interval and a held set hash as the
    /// set they list, and a function's domain form is not hashed. A compound value's is
    /// computed once and kept with its entries
    pub fn hash64(&self) -> u64 {
        match self {
            Value::Bool(b) => mix(H_BOOL ^ u64::from(*b)),
            Value::Int(i) => mix(H_INT ^ *i as u64),
            Value::Str(a) => mix(H_STR ^ a.rank() as u64),
            Value::Model(a) => mix(H_MODEL ^ a.rank() as u64),
            Value::Set(xs) => set_hash(xs),
            Value::Seq(xs, _) => mix(H_SEQ ^ xs.content_hash()),
            Value::Rec(fs, _) if fs.is_empty() => mix(H_SEQ ^ no_values().content_hash()),
            // (Atom, Value) hashes exactly like (Value::Str, Value)
            Value::Rec(fs, _) => mix(H_FUN ^ fs.content_hash()),
            Value::Fun(kv, _) => mix(H_FUN ^ kv.content_hash()),
            Value::LazyFun(id) => mix(H_LAZY_FUN ^ u64::from(id.0)),
            Value::Lazy(l) => match &**l {
                // empty intervals equal `{}`; non-empty ones hash identically to their listed set
                &Lazy::Interval(a, b) => {
                    if b < a {
                        mix(H_SET ^ no_values().content_hash())
                    } else {
                        interval_hash(a, b)
                    }
                }
                Lazy::Held(xs, _) => set_hash(xs),
                _ => {
                    let mut h = crate::list::Prehashed::default();
                    l.hash(&mut h);
                    mix(H_LAZY ^ h.finish())
                }
            },
        }
    }

    /// The [`Self::hash64`] of the sequence of `parts`, computed without building it
    pub fn seq_hash<'a>(parts: impl ExactSizeIterator<Item = &'a Value>) -> u64 {
        mix(H_SEQ ^ crate::list::hash_parts(parts))
    }

    /// Whether a model value is in the value, at any depth: a value without one is its own
    /// image under every SYMMETRY permutation. A lazy set other than an interval is taken to
    /// hold one
    pub fn has_model(&self) -> bool {
        match self {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) => false,
            Value::Model(_) => true,
            Value::Lazy(l) => !matches!(**l, Lazy::Interval(..)),
            Value::Set(xs) | Value::Seq(xs, _) => xs.has_model(),
            Value::Rec(fs, _) => fs.has_model(),
            Value::Fun(kv, _) => kv.has_model(),
            Value::LazyFun(_) => true,
        }
    }

    /// Attach the operator's source to its result without changing a cached
    /// operand. A normalized set still delegates membership to the original
    pub fn at_source(self) -> Self {
        match self {
            Self::Lazy(l) if l.source() == SetSource::None && !drops_source(&l) => {
                let set = match &*l {
                    Lazy::Held(xs, base) => Lazy::Held(xs.clone(), base.clone().at_source()),
                    set => set.clone(),
                };
                Self::Lazy(LazySet::with_source(
                    set,
                    SetSource::Expression,
                    l.0.listing.clone(),
                ))
            }
            v => v,
        }
    }

    /// Whether formatting `self` with [`Self::write_tla`] or [`Self::to_json`] would emit a
    /// placeholder (`<function>` or `<filter>`) instead of TLC's value text
    pub fn has_opaque_lazy(&self) -> bool {
        match self {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => false,
            Value::LazyFun(_) => true,
            Value::Set(xs) | Value::Seq(xs, _) => xs.iter().any(Value::has_opaque_lazy),
            Value::Rec(fs, _) => fs.iter().any(|(_, v)| v.has_opaque_lazy()),
            Value::Fun(kv, _) => kv
                .iter()
                .any(|(k, v)| k.has_opaque_lazy() || v.has_opaque_lazy()),
            Value::Lazy(l) => match &**l {
                Lazy::Filter(_) => true,
                Lazy::Any => false,
                Lazy::Perms(base) => base.has_opaque_lazy(),
                Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => false,
                Lazy::Unreduced(xs, _, origin) => {
                    xs.iter().any(Value::has_opaque_lazy)
                        || match origin {
                            Origin::Filter(s, _) => s.has_opaque_lazy(),
                            Origin::Cap(a, b) | Origin::Diff(a, b) => {
                                a.has_opaque_lazy() || b.has_opaque_lazy()
                            }
                            Origin::Enum => false,
                        }
                }
                Lazy::Held(xs, base) => {
                    xs.iter().any(Value::has_opaque_lazy) || base.has_opaque_lazy()
                }
                Lazy::Subset(s) | Lazy::Seq(s) | Lazy::Union(s) => s.has_opaque_lazy(),
                Lazy::FunSet(a, b) | Lazy::Cup(a, b, _) | Lazy::Cap(a, b) | Lazy::Diff(a, b) => {
                    a.has_opaque_lazy() || b.has_opaque_lazy()
                }
                Lazy::RecSet(fs) => fs.iter().any(|(_, s)| s.has_opaque_lazy()),
                Lazy::Product(ss) => ss.iter().any(Value::has_opaque_lazy),
                Lazy::FailedFilter(base, passed, _) => {
                    base.has_opaque_lazy() || passed.iter().any(Value::has_opaque_lazy)
                }
            },
        }
    }
}

impl Value {
    /// Whether two values are equal and built alike: the same kind, the same domain form,
    /// and a set kept unlisted only as the one same set. A value may stand for another only
    /// where they are identical, as equal values built differently can differ in what
    /// `DOMAIN` prints, which keys a function raises on, and which set a member is tested
    /// against
    pub fn identical(&self, other: &Value) -> bool {
        if self.normalization() != other.normalization()
            || self.insertion_order() != other.insertion_order()
            || self.domain_form() != other.domain_form()
        {
            return false;
        }
        fn all<T>(a: &Items<T>, b: &Items<T>, same: impl Fn(&T, &T) -> bool) -> bool {
            Items::ptr_eq(a, b)
                || (a.may_equal(b)
                    && a.len() == b.len()
                    && a.iter().zip(b.iter()).all(|(x, y)| same(x, y)))
        }
        match (self, other) {
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (Value::Int(a), Value::Int(b)) => a == b,
            (Value::Str(a), Value::Str(b)) | (Value::Model(a), Value::Model(b)) => a == b,
            (Value::Set(a), Value::Set(b)) => all(a, b, Value::identical),
            (Value::Seq(a, d), Value::Seq(b, e)) => d == e && all(a, b, Value::identical),
            (Value::Rec(a, d), Value::Rec(b, e)) => {
                d == e && all(a, b, |x, y| x.0 == y.0 && x.1.identical(&y.1))
            }
            (Value::Fun(a, d), Value::Fun(b, e)) => {
                d == e && all(a, b, |x, y| x.0.identical(&y.0) && x.1.identical(&y.1))
            }
            (Value::LazyFun(a), Value::LazyFun(b)) => a == b,
            (Value::Lazy(a), Value::Lazy(b)) => {
                LazySet::ptr_eq(a, b)
                    || matches!((&**a, &**b), (Lazy::Interval(p, q), Lazy::Interval(r, t)) if p == r && q == t)
            }
            _ => false,
        }
    }
}

impl Part for Value {
    fn part_hash(&self) -> u64 {
        self.hash64()
    }

    fn part_model(&self) -> bool {
        self.has_model()
    }

    fn part_needs_fp(&self) -> bool {
        self.needs_fingerprint_norm()
    }
}

impl Part for (Atom, Value) {
    fn part_hash(&self) -> u64 {
        mix(mix(H_STR ^ self.0.rank() as u64) ^ self.1.hash64().rotate_left(32))
    }

    fn part_model(&self) -> bool {
        self.1.has_model()
    }

    fn part_needs_fp(&self) -> bool {
        self.1.needs_fingerprint_norm()
    }
}

impl Part for (Value, Value) {
    fn part_hash(&self) -> u64 {
        mix(self.0.hash64() ^ self.1.hash64().rotate_left(32))
    }

    fn part_model(&self) -> bool {
        self.0.has_model() || self.1.has_model()
    }

    fn part_needs_fp(&self) -> bool {
        self.0.needs_fingerprint_norm() || self.1.needs_fingerprint_norm()
    }
}

/// The interval length for resource limits, saturated for the full signed range
pub(crate) fn interval_len(a: i64, b: i64) -> u64 {
    if b < a {
        0
    } else {
        b.abs_diff(a).saturating_add(1)
    }
}

/// Whether `v` is the listed set of the members of `a..b`
fn lists_interval(v: &Value, a: i64, b: i64) -> bool {
    match v.listed() {
        Some(xs) => {
            let len = if b < a {
                0u128
            } else {
                u128::from(b.abs_diff(a)) + 1
            };
            xs.len() as u128 == len
                && xs
                    .iter()
                    .zip(a..=b)
                    .all(|(x, i)| matches!(x, Value::Int(n) if *n == i))
        }
        None => false,
    }
}

/// Whether TLC's sort of the set `xs`, held sorted by `Ord` in an insertion order the caller
/// no longer has, stops on two members it cannot compare: refuses where that order decides
/// (see `storage_set_order`)
pub fn storage_sort_stops(xs: &[Value], b: Budget<'_>) -> R<bool> {
    match storage_set_order(xs, b) {
        Ok(_) => Ok(false),
        Err(f) if f.is_tlc_error() => Ok(true),
        Err(f) => Err(f),
    }
}

/// TLC's normalization of a set held sorted by `Ord`, whose insertion order, which TLC's sort
/// starts from, is unknown: an answer only where every insertion order gives it. Members
/// that each compare in both directions alike sort the same way from any order; a pair that
/// neither direction compares stops every sort, since only an untyped model value compares
/// with both and so could lie between them; anything else refuses
fn storage_set_order(xs: &[Value], b: Budget<'_>) -> R<Vec<Value>> {
    let scalar = |k: fn(&Value) -> bool| xs.iter().all(k);
    if scalar(|x| matches!(x, Value::Int(_)))
        || scalar(|x| matches!(x, Value::Bool(_)))
        || scalar(|x| matches!(x, Value::Str(_)))
    {
        return b.collect(xs.iter().cloned());
    }
    let settle = |r: R<Ordering>| match r {
        Ok(o) => Ok(Some(o)),
        Err(f) if f.is_tlc_error() => Ok(None),
        Err(f) => Err(f),
    };
    let depends = || {
        let members: Vec<String> = xs.iter().map(ToString::to_string).collect();
        Fault::unsupported(format!(
            "TLC's sort of {{{}}} depends on the order it holds its members in",
            members.join(", ")
        ))
    };
    // members of one structure compare alike both ways, as do records of different field
    // names, so only pairs across other groups are asked
    let mut groups: Vec<(Option<Sig>, Vec<&Value>)> = Vec::new();
    for x in xs {
        b.tick()?;
        let sig = Sig::of(x);
        match groups.iter_mut().find(|(s, _)| sig.is_some() && *s == sig) {
            Some((_, members)) => members.push(x),
            None => groups.push((sig, vec![x])),
        }
    }
    let cmp_b = b.for_storage();
    let mut clash = None;
    for (i, (s, xs)) in groups.iter().enumerate() {
        for (t, ys) in &groups[i + 1..] {
            if let (Some(Sig::Rec(f)), Some(Sig::Rec(g))) = (s, t)
                && !f.iter().map(|(n, _)| n).eq(g.iter().map(|(n, _)| n))
            {
                continue;
            }
            for x in xs {
                for y in ys {
                    b.tick()?;
                    match (settle(cmp(x, y, cmp_b))?, settle(cmp(y, x, cmp_b))?) {
                        (Some(o), Some(r)) if o == r.reverse() => {}
                        (None, None) => {
                            clash.get_or_insert((*x, *y));
                        }
                        _ => return Err(depends()),
                    }
                }
            }
        }
    }
    if let Some((x, y)) = clash {
        if xs.iter().any(holds_untyped_model) {
            return Err(depends());
        }
        // the pair raises TLC's own error, which neither direction escapes
        return Err(cmp(x, y, cmp_b).err().unwrap_or_else(depends));
    }
    let mut members = b.collect(xs.iter().cloned())?;
    try_sort_by(&mut members, b, |x, y| cmp(x, y, cmp_b))?;
    members.dedup_by(|x, y| matches!(cmp(x, y, cmp_b), Ok(Ordering::Equal)));
    Ok(members)
}

/// The structure of a value whose comparison with any value of the same structure succeeds
/// in both directions alike: scalars of one kind, tuples of one length, records of one set of
/// field names, and non-empty sets, each over parts of one structure
#[derive(PartialEq)]
enum Sig {
    Int,
    Bool,
    Str,
    Tuple(Vec<Sig>),
    Rec(Vec<(Atom, Sig)>),
    Set(Box<Sig>),
}

impl Sig {
    fn of(v: &Value) -> Option<Self> {
        Some(match v {
            Value::Int(_) => Self::Int,
            Value::Bool(_) => Self::Bool,
            Value::Str(_) => Self::Str,
            Value::Seq(xs, _) => Self::Tuple(xs.iter().map(Self::of).collect::<Option<_>>()?),
            Value::Rec(fs, _) => Self::Rec(
                fs.iter()
                    .map(|(n, x)| Some((n.clone(), Self::of(x)?)))
                    .collect::<Option<_>>()?,
            ),
            Value::Set(xs) => {
                let first = Self::of(xs.iter().next()?)?;
                if !xs
                    .iter()
                    .skip(1)
                    .all(|x| Self::of(x).as_ref() == Some(&first))
                {
                    return None;
                }
                Self::Set(Box::new(first))
            }
            _ => return None,
        })
    }
}

/// Whether `v` may hold an untyped model value, which compares with every value
fn holds_untyped_model(v: &Value) -> bool {
    match v {
        Value::Model(_) => untyped_model(v),
        Value::Bool(_) | Value::Int(_) | Value::Str(_) => false,
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().any(holds_untyped_model),
        Value::Rec(fs, _) => fs.iter().any(|(_, x)| holds_untyped_model(x)),
        Value::Fun(kv, _) => kv
            .iter()
            .any(|(k, x)| holds_untyped_model(k) || holds_untyped_model(x)),
        Value::Lazy(l) => match &**l {
            Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => false,
            Lazy::Perms(s) | Lazy::Subset(s) | Lazy::Seq(s) | Lazy::Union(s) => {
                holds_untyped_model(s)
            }
            Lazy::FunSet(d, r) | Lazy::Cup(d, r, _) | Lazy::Cap(d, r) | Lazy::Diff(d, r) => {
                holds_untyped_model(d) || holds_untyped_model(r)
            }
            Lazy::RecSet(fs) => fs.iter().any(|(_, s)| holds_untyped_model(s)),
            Lazy::Product(ss) => ss.iter().any(holds_untyped_model),
            Lazy::Unreduced(xs, ..) => xs.iter().any(holds_untyped_model),
            Lazy::Held(xs, s) => xs.iter().any(holds_untyped_model) || holds_untyped_model(s),
            Lazy::Any | Lazy::Filter(_) | Lazy::FailedFilter(..) => true,
        },
        Value::LazyFun(_) => true,
    }
}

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

impl PartialOrd for Value {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Structural order for Rust collections. TLC comparison is fallible and can normalize
/// aliases, so it cannot decide the order of keys in a collection
impl Ord for Value {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Bool(a), Self::Bool(b)) => a.cmp(b),
            (Self::Int(a), Self::Int(b)) => a.cmp(b),
            (Self::Str(a), Self::Str(b)) | (Self::Model(a), Self::Model(b)) => a.cmp(b),
            (Self::Model(_), _) => Ordering::Less,
            (_, Self::Model(_)) => Ordering::Greater,
            (Self::LazyFun(a), Self::LazyFun(b)) => a.cmp(b),
            (Self::LazyFun(_), b) if b.is_fcn() => Ordering::Greater,
            (a, Self::LazyFun(_)) if a.is_fcn() => Ordering::Less,
            (a, b) if a.is_fcn() && b.is_fcn() => function_order(a, b),
            (a, b) if a.is_set() && b.is_set() => set_order(a, b),
            _ => self.kind().cmp(&other.kind()),
        }
    }
}

// compare canonical keys before images, ignoring domain form and snapshot order
fn function_order(a: &Value, b: &Value) -> Ordering {
    let shape = |v: &Value| match v {
        Value::Seq(xs, _) => (xs.len(), 0),
        Value::Rec(fs, _) if fs.is_empty() => (0, 0),
        Value::Rec(fs, _) => (fs.len(), 1),
        Value::Fun(kv, _) => (kv.len(), 2),
        _ => unreachable!(),
    };
    let (n, left) = shape(a);
    let (m, right) = shape(b);
    let key = |v: &Value, i: usize| match v {
        Value::Seq(..) => Value::Int(i as i64 + 1),
        Value::Rec(fs, _) => Value::Str(fs[i].0.clone()),
        Value::Fun(kv, _) => kv[i].0.clone(),
        _ => unreachable!(),
    };
    n.cmp(&m).then_with(|| match (a, b) {
        (Value::Seq(x, _), Value::Seq(y, _)) => x.cmp(y),
        (Value::Rec(x, _), Value::Rec(y, _)) => x
            .iter()
            .map(|p| &p.0)
            .cmp(y.iter().map(|p| &p.0))
            .then_with(|| x.cmp(y)),
        (Value::Fun(x, _), Value::Fun(y, _)) => x
            .iter()
            .map(|p| &p.0)
            .cmp(y.iter().map(|p| &p.0))
            .then_with(|| x.cmp(y)),
        (Value::Rec(x, _), Value::Fun(y, _)) if n != 0 => x
            .iter()
            .map(|p| Value::Str(p.0.clone()))
            .cmp(y.iter().map(|p| p.0.clone()))
            .then_with(|| x.iter().map(|p| &p.1).cmp(y.iter().map(|p| &p.1))),
        (Value::Fun(..), Value::Rec(..)) if n != 0 => function_order(b, a).reverse(),
        // canonical representations normally have different domains, except at size zero
        _ => (0..n)
            .map(|i| key(a, i))
            .cmp((0..m).map(|i| key(b, i)))
            .then_with(|| left.cmp(&right)),
    })
}

fn set_order(a: &Value, b: &Value) -> Ordering {
    for x in [a, b] {
        if let Value::Lazy(set) = x
            && let Some(owner) = &set.0.order
        {
            return owner
                .compare(a, b)
                .unwrap_or_else(|| structural_set_order(a, b));
        }
    }
    structural_set_order(a, b)
}

// distinguish descriptions when semantic comparison cannot decide
fn structural_set_order(a: &Value, b: &Value) -> Ordering {
    // intervals and held sets compare exactly as their listings, without expanding a range
    let length = |v: &Value| {
        v.listed().map(|xs| xs.len() as u128).or_else(|| {
            v.interval()
                .map(|(lo, hi)| (i128::from(hi) - i128::from(lo) + 1).max(0) as u128)
        })
    };
    match (length(a), length(b)) {
        (None, None) => match (a, b) {
            (Value::Lazy(x), Value::Lazy(y)) => x.as_ref().cmp(y.as_ref()),
            _ => unreachable!(),
        },
        (None, Some(_)) => Ordering::Greater,
        (Some(_), None) => Ordering::Less,
        (Some(n), Some(m)) => n.cmp(&m).then_with(|| match (a.interval(), b.interval()) {
            (Some((lo, _)), Some((other, _))) if n != 0 => lo.cmp(&other),
            (Some(_), Some(_)) => Ordering::Equal,
            (Some((lo, hi)), None) => (lo..=hi)
                .map(Value::Int)
                .cmp(b.listed().unwrap().iter().cloned()),
            (None, Some(_)) => structural_set_order(b, a).reverse(),
            (None, None) => a.listed().unwrap().cmp(b.listed().unwrap()),
        }),
    }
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
        crate::formats::ppr(&a.to_tla_string(budget)?),
        crate::formats::ppr(&b.to_tla_string(budget)?)
    )))
}

/// Whether TLC's `equals` and `compareTo` on `l` convert `l` before checking for a right-hand
/// `ModelValue`
fn left_lazy_converts_before_model(l: &Lazy) -> bool {
    matches!(
        l,
        Lazy::Interval(..)
            | Lazy::Filter(_)
            | Lazy::FailedFilter(..)
            | Lazy::Subset(_)
            | Lazy::Cap(..)
            | Lazy::Cup(..)
            | Lazy::Diff(..)
            | Lazy::Union(_)
            | Lazy::FunSet(..)
            | Lazy::RecSet(_)
            | Lazy::Product(_)
    )
}

/// Converts a left-hand lazy set before comparing it against a `ModelValue`, matching TLC's
/// left-operand dispatch order
fn convert_left_lazy_for_model(a: &Value, l: &Lazy, budget: Budget<'_>) -> R<Option<Value>> {
    match l {
        Lazy::Any | Lazy::Perms(_) => Ok(None),
        Lazy::Interval(..) => {
            // TLC's `IntervalValue.toSetEnum` sizes the interval first, failing past 2^31 - 1
            let _ = tlc_size(a, budget)?;
            Ok(None)
        }
        Lazy::Filter(id) => budget.lazy_eval()?.filter_materialize(*id).map(Some),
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
            budget.cache_union(a);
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
fn cmp_prepared(a: &Value, b: &Value, budget: Budget<'_>) -> R<Ordering> {
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => Ok(x.cmp(y)),
        (Value::Int(x), Value::Int(y)) => Ok(x.cmp(y)),
        (Value::Str(x), Value::Str(y)) => Ok(x.cmp(y)),
        (Value::Seq(x, _), Value::Seq(y, _)) => match x.len().cmp(&y.len()) {
            Ordering::Equal => cmp_list(x, y, budget),
            o => Ok(o),
        },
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
        // TLC's `FcnLambdaValue.compareTo` materializes `this` before inspecting `obj`, so
        // comparing `[n \in Nat |-> n]` against an untyped model value raises, whereas the
        // reverse dispatches `ModelValue.compareTo` and returns `Less`
        (Value::LazyFun(id), _) => {
            let mat = budget.lazy_eval()?.fun_materialize(*id)?;
            Ok(cmp(&mat, b, budget)?)
        }
        // TLC's `SetPredValue.compareTo` converts `this` before inspecting `obj`
        (Value::Lazy(l), _) if !b.is_set() && matches!(**l, Lazy::Filter(_)) => {
            let Lazy::Filter(id) = **l else {
                unreachable!()
            };
            let mat = budget.lazy_eval()?.filter_materialize(id)?;
            Ok(cmp(&mat, b, budget)?)
        }
        (Value::Lazy(l), Value::Model(m)) if left_lazy_converts_before_model(l) => {
            if let Some(mat) = convert_left_lazy_for_model(a, l, budget)? {
                return Ok(cmp(&mat, b, budget)?);
            }
            if model_type(m).is_none() {
                Ok(Ordering::Greater)
            } else {
                raise(clash("compare", a, b))
            }
        }
        (Value::Model(m), _) if model_type(m).is_none() => Ok(Ordering::Less),
        (_, Value::Model(m)) if model_type(m).is_none() => Ok(Ordering::Greater),
        // TLC's `SetEnumValue.compareTo` sorts both sets before sizing them
        (Value::Set(x), Value::Set(y)) => {
            let (x, y) = (budget.normalized_set(x)?, budget.normalized_set(y)?);
            match x.len().cmp(&y.len()) {
                Ordering::Equal => Ok(cmp_list(&x, &y, budget)?),
                o => Ok(o),
            }
        }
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
        (Value::Lazy(x), Value::Lazy(y))
            if matches!(
                (&**x, &**y),
                (
                    Lazy::Any | Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_),
                    Lazy::Any | Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_)
                )
            ) =>
        {
            match (&**x, &**y) {
                (Lazy::Nat, Lazy::Nat)
                | (Lazy::Int, Lazy::Int)
                | (Lazy::Strings, Lazy::Strings) => Ok(Ordering::Equal),
                (Lazy::Nat, Lazy::Int) => Ok(Ordering::Less),
                (Lazy::Int, Lazy::Nat) => Ok(Ordering::Greater),
                (Lazy::Seq(s), Lazy::Seq(t)) => Ok(cmp(s, t, budget)?),
                _ => raise(Fault::module(format!(
                    "Attempted to compare {a} with the value\n{}",
                    crate::formats::ppr(&b.to_tla_string(budget)?)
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
        (Value::Lazy(_), _) | (_, Value::Lazy(_)) if a.is_set() && b.is_set() => {
            let (x, y) = (a.to_set_enum(budget)?, b.to_set_enum(budget)?);
            // TLC dispatches `a.compareTo(b)` on `a`, calling `convertAndCache()` only on `a`
            // and `toSetEnum()` (which does not cache) on `b`
            budget.cache_union(a);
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
                crate::formats::ppr(&b.to_tla_string(budget)?)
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

fn cmp_list(a: &[Value], b: &[Value], budget: Budget<'_>) -> R<Ordering> {
    for (x, y) in a.iter().zip(b) {
        budget.tick()?;
        match cmp(x, y, budget)? {
            Ordering::Equal => {}
            o => return Ok(o),
        }
    }
    Ok(a.len().cmp(&b.len()))
}

/// TLC's `equals`: values of one kind compared part by part, an untyped model value unequal
/// to anything else, and an error for any other pair of kinds
pub fn eq(a: &Value, b: &Value, budget: Budget<'_>) -> R<bool> {
    a.receive(budget, unrecorded, || received_eq(a, b, budget))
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
        // TLC's `FcnLambdaValue.equals` materializes `this` before inspecting `obj`, so
        // `[n \in Nat |-> n] = M` raises even when `M` is an untyped model value, whereas
        // `M = [n \in Nat |-> n]` dispatches `ModelValue.equals` and returns `FALSE`
        (Value::LazyFun(id), _) => {
            let mat = budget.lazy_eval()?.fun_materialize(*id)?;
            Ok(eq(&mat, b, budget)?)
        }
        // TLC's `SetPredValue.equals` converts `this` before inspecting `obj`
        (Value::Lazy(l), _) if !b.is_set() && matches!(**l, Lazy::Filter(_)) => {
            let Lazy::Filter(id) = **l else {
                unreachable!()
            };
            let mat = budget.lazy_eval()?.filter_materialize(id)?;
            Ok(eq(&mat, b, budget)?)
        }
        (Value::Lazy(l), Value::Model(m)) if left_lazy_converts_before_model(l) => {
            if let Some(mat) = convert_left_lazy_for_model(a, l, budget)? {
                return Ok(eq(&mat, b, budget)?);
            }
            if model_type(m).is_none() {
                Ok(false)
            } else {
                raise(clash("check equality of", a, b))
            }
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
        (Value::Set(x), Value::Set(y)) => {
            let (x, y) = (&budget.normalized_set(x)?, &budget.normalized_set(y)?);
            if x.len() != y.len() {
                return Ok(false);
            }
            for (p, q) in x.iter().zip(y.iter()) {
                budget.tick()?;
                if !eq(p, q, budget)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ if a.is_set() && b.is_set() => lazy_eq(a, b, budget),
        (Value::Seq(x, _), Value::Seq(y, _)) => {
            if x.len() != y.len() {
                return Ok(false);
            }
            for (p, q) in x.iter().zip(y.iter()) {
                budget.tick()?;
                if !eq(p, q, budget)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (Value::Rec(x, _), Value::Rec(y, _)) => {
            if x.len() != y.len() || x.iter().zip(y.iter()).any(|(p, q)| p.0 != q.0) {
                return Ok(false);
            }
            for ((_, p), (_, q)) in x.iter().zip(y.iter()) {
                budget.tick()?;
                if !eq(p, q, budget)? {
                    return Ok(false);
                }
            }
            Ok(true)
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
            for ((_, p), (_, q)) in g.iter().zip(h.iter()) {
                budget.tick()?;
                if !eq(p, q, budget)? {
                    return Ok(false);
                }
            }
            Ok(true)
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
    // a computed empty domain also gives the singleton empty function, even
    // when the static test cannot rule out a non-enumerable range
    let unlisted = |v: &Value| -> R<bool> {
        let Value::Lazy(l) = v else { return Ok(false) };
        if !is_unlisted(l) {
            return Ok(false);
        }
        if let Lazy::FunSet(d, _) = &**l {
            return Ok(!tlc_is_empty(d, budget)?);
        }
        Ok(true)
    };
    let cannot_list = unlisted(a)? || unlisted(b)?;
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
                    crate::formats::ppr(&b.to_tla_string(budget)?)
                ))),
            }
        }
        // TLC lists the left set, then fails to list the other
        (a, b) if is_user_value(b) && !unlisted(a)? => {
            let a = match a {
                Value::Lazy(_) if !is_set_enum(a) => &Value::Set(a.to_set_enum(budget)?),
                _ => a,
            };
            raise(Fault::eval(format!(
                "Attempted to check equality of the set {} with the value:\n{}",
                crate::formats::ppr(&a.to_tla_string(budget)?),
                crate::formats::ppr(&b.to_tla_string(budget)?)
            )))
        }
        // `UserValue.compareTo` refuses every set that is not one, without listing it
        (a, b) if is_user_value(a) && !is_user_value(b) => raise(non_overridden(a, b, budget)?),
        _ if cannot_list => raise(unlisted_eq(a, b)),
        _ => {
            let (x, y) = (a.to_set_enum(budget)?, b.to_set_enum(budget)?);
            // TLC dispatches `a.equals(b)` on `a`, calling `convertAndCache()` only on `a`
            // and `toSetEnum()` (which does not cache) on `b`
            budget.cache_union(a);
            Ok(eq(&Value::Set(x), &Value::Set(y), budget)?)
        }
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

/// Whether TLC holds `v` as a `Reducible` set (`SetEnumValue` or `IntervalValue`)
pub fn is_reducible(v: &Value) -> bool {
    is_set_enum(v) || matches!(v, Value::Lazy(l) if matches!(&**l, Lazy::Interval(..)))
}

/// Whether `v` is an empty `Reducible` set (`{}` or `a..b` with `b < a`)
pub fn is_empty_reducible(v: &Value) -> bool {
    match v {
        Value::Set(xs) => xs.is_empty(),
        Value::Lazy(l) => matches!(&**l, Lazy::Interval(a, b) if b < a),
        _ => false,
    }
}

/// Whether TLC holds the set `v` as a `UserValue`: `ANY`, `Nat`, `Int`, `STRING` or `Seq(S)`
fn is_user_value(v: &Value) -> bool {
    matches!(
        v,
        Value::Lazy(l) if matches!(
            **l,
            Lazy::Any | Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_)
        )
    )
}

/// Whether TLC's class for `v` implements `Enumerable`: every set except those TLC holds as
/// `UserValue`s
pub fn tlc_enumerable(v: &Value) -> bool {
    v.is_set() && !is_user_value(v)
}

/// Whether TLC holds `v` as a `SetEnumValue` (sorted or unsorted)
pub fn is_set_enum(v: &Value) -> bool {
    if matches!(v, Value::Lazy(l) if matches!(**l, Lazy::Perms(_))) {
        return true;
    }
    set_enum_items(v).is_some()
}

/// Stored elements of a TLC `SetEnumValue`, in sorted or written order
///
/// A symbolic [`Lazy::Perms`] satisfies [`is_set_enum`] before it has stored items.
/// Use [`Value::members`] to list it when this returns `None`
pub fn set_enum_items(v: &Value) -> Option<&Items<Value>> {
    match v {
        Value::Set(xs) => Some(xs),
        Value::Lazy(l) => match &**l {
            Lazy::Unreduced(xs, _, Origin::Enum) => Some(l.sorted_literal().unwrap_or(xs)),
            Lazy::Held(xs, Value::Lazy(base)) if matches!(**base, Lazy::Perms(_)) => Some(xs),
            _ => None,
        },
        _ => None,
    }
}

/// Whether TLC keeps `l` non-enumerable: infinite sets, `Seq(S)` (which TLC never enumerates
/// even when `S` is empty), and set unions, intersections, differences, or `UNION`s built over
/// them or a non-set (following `SetCapValue$Enumerator`, which picks `a` whenever `a` is
/// `Enumerable`)
pub fn is_unlisted(l: &Lazy) -> bool {
    let unlisted = |v: &Value| matches!(v, Value::Lazy(l) if is_unlisted(l));
    match l {
        Lazy::Any => true,
        Lazy::Perms(_) => false,
        Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => true,
        Lazy::Interval(..) => false,
        Lazy::Subset(s) => !s.is_set() || unlisted(s),
        Lazy::FunSet(d, r) => (unlisted(d) && !is_empty(r)) || (unlisted(r) && !is_empty(d)),
        Lazy::RecSet(fs) => {
            fs.iter().any(|(_, s)| unlisted(s)) && !fs.iter().any(|(_, s)| is_empty(s))
        }
        Lazy::Product(ss) => ss.iter().any(unlisted) && !ss.iter().any(is_empty),
        Lazy::Cup(a, b, _) => !a.is_set() || !b.is_set() || unlisted(a) || unlisted(b),
        Lazy::Cap(a, b) => {
            !a.is_set()
                || !b.is_set()
                || if tlc_enumerable(a) {
                    unlisted(a)
                } else if tlc_enumerable(b) {
                    unlisted(b)
                } else {
                    true
                }
        }
        Lazy::Union(s) => union_is_unlisted(s),
        Lazy::Diff(a, _) => !a.is_set() || unlisted(a),
        Lazy::Filter(_) => true,
        Lazy::Unreduced(..) | Lazy::Held(..) | Lazy::FailedFilter(..) => false,
    }
}

/// Whether `found` holds of a filter the evaluator keeps lazy that enumerating `set` walks, or
/// that its walk asks about members
pub fn any_lazy_filter(set: &Value, found: &mut dyn FnMut(LazyFilterId) -> bool) -> bool {
    let Value::Lazy(l) = set else { return false };
    match &**l {
        Lazy::Filter(id) => found(*id),
        Lazy::Subset(s) => any_lazy_filter(s, found),
        Lazy::Cup(_, _, listed) if listed.known() => false,
        Lazy::FunSet(a, b) | Lazy::Cup(a, b, _) | Lazy::Cap(a, b) | Lazy::Diff(a, b) => {
            any_lazy_filter(a, found) || any_lazy_filter(b, found)
        }
        Lazy::RecSet(fs) => fs.iter().any(|(_, s)| any_lazy_filter(s, found)),
        Lazy::Product(ss) => ss.iter().any(|s| any_lazy_filter(s, found)),
        Lazy::Union(sets) => {
            let written = match sets {
                Value::Set(xs) => Some(xs),
                Value::Lazy(l) => match &**l {
                    Lazy::Unreduced(xs, ..) => Some(xs),
                    _ => None,
                },
                _ => None,
            };
            any_lazy_filter(sets, found)
                || written.is_some_and(|xs| xs.iter().any(|s| any_lazy_filter(s, found)))
        }
        Lazy::Any
        | Lazy::Perms(_)
        | Lazy::Nat
        | Lazy::Int
        | Lazy::Strings
        | Lazy::Seq(_)
        | Lazy::Interval(..)
        | Lazy::Unreduced(..)
        | Lazy::Held(..)
        | Lazy::FailedFilter(..) => false,
    }
}

/// `error`, which TLC raises listing the unlisted `set`, or a refusal where TLC may list it: a
/// set over a filter the evaluator keeps lazy is listed only by the evaluator
fn unlisted_error(set: &Value, error: Fault, budget: Budget<'_>) -> Fault {
    if !any_lazy_filter(set, &mut |_| true) {
        return error;
    }
    match definitely_non_enumerable(set, budget) {
        Ok(true) => error,
        Ok(false) => Fault::unsupported(format!("listing {set}, which holds a lazy filter")),
        Err(f) => f,
    }
}

/// Whether `UNION s` is non-enumerable (either `s` is not enumerable, or `s` holds a non-set
/// or non-enumerable set)
fn union_is_unlisted(s: &Value) -> bool {
    let unlisted = |v: &Value| matches!(v, Value::Lazy(l) if is_unlisted(l));
    match s {
        Value::Set(xs) => xs.iter().any(|m| !m.is_set() || unlisted(m)),
        Value::Lazy(l) => {
            if is_unlisted(l) {
                return true;
            }
            match &**l {
                Lazy::Interval(a, b) => a <= b,
                Lazy::Subset(_) => false,
                Lazy::FunSet(..) | Lazy::RecSet(..) | Lazy::Product(..) => nonempty(s),
                Lazy::Cup(a, b, _) => union_is_unlisted(a) || union_is_unlisted(b),
                Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => {
                    xs.iter().any(|m| !m.is_set() || unlisted(m))
                }
                Lazy::Cap(..) | Lazy::Union(_) | Lazy::FailedFilter(..) => false,
                _ => true,
            }
        }
        _ => true,
    }
}

/// Whether `v` is a finite set, raising TLC's evaluation error if `v` is not a set
pub fn finite_val(v: &Value, budget: Budget<'_>) -> R<bool> {
    match v {
        Value::Set(_) => Ok(true),
        Value::Lazy(l) => finite(l, budget),
        Value::LazyFun(_) => Err(Fault::eval(format!(
            "Attempted to check if the function:\n{}\nis a finite set.",
            crate::formats::ppr(&v.argument_text(budget)?)
        ))),
        _ => Err(Fault::eval(format!(
            "Attempted to check if {} {v} is a finite set",
            v.describe()
        ))),
    }
}

/// How many members `v` has, or `None` when infinite or too many to count; raises TLC's
/// evaluation error when `v` is not a set
pub fn set_len(v: &Value, budget: Budget<'_>) -> R<Option<u64>> {
    match v {
        Value::Set(xs) => Ok(Some(xs.len() as u64)),
        Value::Lazy(l) => lazy_len(l, budget),
        _ => Err(Fault::eval(format!(
            "Attempted to enumerate {} {v}, which is not a set",
            v.describe()
        ))),
    }
}

/// Whether a lazy set is finite, as TLC's `IsFiniteSet` tells it: `S \ T` is finite when
/// S is, infinite when only T is, and TLC fails when neither is; `S \cup T` asks S first
/// and answers infinite without asking T; `[S -> T]` checks S first and is finite when S
/// is empty or T has at most one element
pub fn finite(l: &Lazy, budget: Budget<'_>) -> R<bool> {
    Ok(match l {
        Lazy::Any => false,
        Lazy::Perms(base) => finite_val(base, budget)?,
        Lazy::Nat | Lazy::Int | Lazy::Strings => false,
        Lazy::Interval(..) => true,
        Lazy::Seq(s) => finite_val(s, budget)? && tlc_is_empty(s, budget)?,
        Lazy::Subset(s) => finite_val(s, budget)?,
        Lazy::FunSet(d, r) => {
            let fd = finite_val(d, budget)?;
            if fd && tlc_is_empty(d, budget)? {
                return Ok(true);
            }
            let fr = finite_val(r, budget)?;
            if fr && tlc_is_empty(r, budget)? {
                return Ok(true);
            }
            if fd && fr {
                return Ok(true);
            }
            fr && tlc_size(r, budget)? == 1
        }
        Lazy::RecSet(fs) => {
            // TLC normalizes SetOfRcdsValue by UniqueString token rank before checking each
            // field's finiteness and emptiness
            let mut ordered: Vec<&(Atom, Value)> = fs.iter().collect();
            ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
            let mut every = true;
            for (_, s) in ordered {
                if finite_val(s, budget)? {
                    if tlc_is_empty(s, budget)? {
                        return Ok(true);
                    }
                } else {
                    every = false;
                }
            }
            every
        }
        Lazy::Product(ss) => {
            let mut every = true;
            for s in ss {
                if finite_val(s, budget)? {
                    if tlc_is_empty(s, budget)? {
                        return Ok(true);
                    }
                } else {
                    every = false;
                }
            }
            every
        }
        Lazy::Cup(a, b, _) => finite_val(a, budget)? && finite_val(b, budget)?,
        Lazy::Cap(a, b) => {
            if !finite_val(a, budget)? && !finite_val(b, budget)? {
                return Err(Fault::eval(format!(
                    "Attempted to check if the set {} is finite.",
                    Value::Lazy(LazySet::new(l.clone()))
                )));
            }
            true
        }
        Lazy::Filter(id) => {
            let base = budget.lazy_eval()?.filter_base(*id)?;
            if !finite_val(&base, budget)? {
                return Err(Fault::eval(format!(
                    "Attempted to check if expression of form {{x \\in S : p(x)}} is a finite set, but cannot check if S:\n{base}\nis finite."
                )));
            }
            true
        }
        Lazy::Unreduced(..) | Lazy::Held(..) => true,
        Lazy::Union(sets) => union_finite(sets, budget)?,
        Lazy::FailedFilter(base, _, _) => {
            if !finite_val(base, budget)? {
                return Err(Fault::eval(format!(
                    "Attempted to check if expression of form {{x \\in S : p(x)}} is a finite set, but cannot check if S:\n{base}\nis finite."
                )));
            }
            true
        }
        Lazy::Diff(a, b) => {
            if finite_val(a, budget)? {
                true
            } else if finite_val(b, budget)? {
                false
            } else {
                return Err(Fault::eval(format!(
                    "Attempted to check if the set {} is finite.",
                    Value::Lazy(LazySet::new(l.clone()))
                )));
            }
        }
    })
}

/// Whether a set value has no members, told without listing a lazy one; a difference with
/// an infinite side counts as holding some
fn is_empty(v: &Value) -> bool {
    match v {
        Value::Set(xs) => xs.is_empty(),
        Value::Lazy(l) => match &**l {
            Lazy::Any | Lazy::Perms(_) => false,
            Lazy::Interval(a, b) => b < a,
            Lazy::Product(ss) => ss.iter().any(is_empty),
            Lazy::RecSet(fs) => fs.iter().any(|(_, s)| is_empty(s)),
            Lazy::FunSet(d, r) => nonempty(d) && is_empty(r),
            Lazy::Cup(a, b, _) => is_empty(a) && is_empty(b),
            Lazy::Union(s) => match s {
                s if let Some(xs) = set_enum_items(s) => xs.iter().all(is_empty),
                Value::Lazy(sl) => match &**sl {
                    Lazy::Interval(a, b) => b < a,
                    _ => is_empty(s),
                },
                _ => false,
            },
            Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => xs.is_empty(),
            Lazy::Nat
            | Lazy::Int
            | Lazy::Strings
            | Lazy::Subset(_)
            | Lazy::Seq(_)
            | Lazy::Cap(..)
            | Lazy::Diff(..)
            | Lazy::Filter(_)
            | Lazy::FailedFilter(..) => false,
        },
        _ => false,
    }
}

/// Whether the set `v` is known to have a member, without listing it; `[{} -> R]` holds the
/// empty function even when R is empty
fn nonempty(v: &Value) -> bool {
    match v {
        Value::Set(xs) => !xs.is_empty(),
        Value::Lazy(l) => match &**l {
            Lazy::Any | Lazy::Perms(_) => true,
            Lazy::Interval(a, b) => a <= b,
            Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Subset(_) | Lazy::Seq(_) => true,
            Lazy::Product(ss) => ss.iter().all(nonempty),
            Lazy::RecSet(fs) => fs.iter().all(|(_, s)| nonempty(s)),
            Lazy::FunSet(d, r) => is_empty(d) || nonempty(r),
            Lazy::Cup(a, b, _) => nonempty(a) || nonempty(b),
            Lazy::Cap(..) | Lazy::Diff(..) | Lazy::Union(_) | Lazy::Filter(_) => false,
            Lazy::FailedFilter(_, passed, _) => !passed.is_empty(),
            Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => !xs.is_empty(),
        },
        _ => false,
    }
}

/// How a value is written: as TLC's `ToString` writes it, failing where TLC fails, or as TLC
/// writes it in a message, a trace or `Print`, where it swallows a failure to list a set and
/// writes the set as an expression
#[derive(Clone, Copy)]
enum Writing<'a> {
    /// As `ToString`, listing under the evaluation's budget
    Strict(Budget<'a>),
    /// A module error can show a set operation whose result it cannot list
    Argument(Budget<'a>),
    Diagnostic,
}

/// The room strict writing keeps for the delimiters and the number or name written next,
/// beyond a string or name's own length
const WRITE_SLACK: usize = 64;

/// TLC's `enumBound`: TLC lists a set of functions, records or tuples it writes when it has
/// fewer members than this, and writes it as an expression otherwise
const TLC_ENUM_BOUND: u64 = 2000;

/// TLC lists `SUBSET S` it writes when `S` has fewer members than this, and writes it as
/// `SUBSET S` otherwise
pub const TLC_LISTED_SUBSET_BASE: u64 = 7;

/// The lazy set `l`, other than an interval, `Nat`, `Int`, `STRING` or `Seq(S)`, as TLC's
/// `ToString` writes it, with TLC's sizes deciding whether it is listed and TLC's syntax for
/// the expression it writes otherwise
fn write_strict_lazy(
    out: &mut String,
    set: &LazySet,
    budget: Budget<'_>,
    mode: Writing<'_>,
) -> R<()> {
    set.receive(budget, || Ok(write_received_lazy(out, set, budget, mode)?))
}

fn write_received_lazy(
    out: &mut String,
    set: &LazySet,
    budget: Budget<'_>,
    mode: Writing<'_>,
) -> R<()> {
    let l = set.as_ref();
    let listed = |out: &mut String| materialize(l, budget)?.write_as(out, mode);
    // as in `Value::write_as`, the text keeps room for the delimiter after each part
    let written = |v: &Value, out: &mut String| {
        v.write_as(out, mode)?;
        budget.reserve_str(out, WRITE_SLACK)
    };
    // whether the set was written listed, where `small` says TLC tries to. An argument swallows
    // the failure to size or list the set, not an evaluator resource stop
    let expanded = |out: &mut String, small: R<bool>| {
        let start = out.len();
        let written = small.and_then(|small| {
            if small {
                listed(out)?;
            }
            Ok(small)
        });
        match (mode, written) {
            (Writing::Argument(_), Err(f)) if f.is_tlc_error() => {
                out.truncate(start);
                Ok(false)
            }
            (_, written) => written,
        }
    };
    match l {
        // TLC normalizes the set to write it, which -maxSetSize bounds; `UnionValue.toString`
        // lists the set without falling back to an expression, so an unlisted union fails
        Lazy::Unreduced(_, _, Origin::Enum) => {
            written(&Listing::ValueOperation.list(set, budget)?, out)
        }
        Lazy::Unreduced(..) | Lazy::Perms(_) => listed(out),
        // only the outer UnionValue owns the source on the enumeration failure
        Lazy::Union(_) => listed(out).map_err(|f| match f {
            Fault::Sourced(message) => Fault::eval(message),
            other => other,
        }),
        Lazy::Any => {
            out.push_str("ANY");
            Ok(())
        }
        Lazy::Held(xs, _) => written(&Value::Set(xs.clone()), out),
        Lazy::FailedFilter(_, _, err) => Err(err.raise(budget)),
        // TLC lists a union, intersection or difference to write it, which fails when a side
        // it must list is infinite
        Lazy::Cup(a, b, _) | Lazy::Cap(a, b) | Lazy::Diff(a, b) => {
            let start = out.len();
            let result = if finite(l, budget)? {
                listed(out)
            } else {
                Err(Fault::eval(format!(
                    "Attempted to enumerate {}, which TLC cannot list, to compute ToString",
                    Value::Lazy(LazySet::new(l.clone()))
                )))
            };
            if !matches!(mode, Writing::Argument(_))
                || !matches!(&result, Err(e) if e.is_tlc_error())
            {
                return result;
            }
            // SetCupValue and its siblings swallow a failed expansion, not a
            // failure to print either operand or an evaluator resource stop
            out.truncate(start);
            let op = match l {
                Lazy::Cup(..) => " \\cup ",
                Lazy::Cap(..) => " \\cap ",
                _ => " \\ ",
            };
            for (prefix, operand) in [("", a), (op, b)] {
                out.push_str(prefix);
                let group = tlc_enumerable(operand);
                if group {
                    out.push('(');
                }
                written(operand, out)?;
                if group {
                    out.push(')');
                }
            }
            Ok(())
        }
        Lazy::Filter(id) => match budget.lazy_eval()?.filter_materialize(*id) {
            Ok(v) => v.write_as(out, mode),
            Err(f @ (Fault::EffectRequired | Fault::Unsupported(_))) => Err(f),
            Err(f) => {
                let source = match mode {
                    Writing::Argument(_) if f.is_tlc_error() => {
                        budget.lazy_eval()?.filter_source(*id)?
                    }
                    _ => None,
                };
                let source = source.ok_or_else(|| {
                    Fault::unsupported(
                        "ToString of an infinite lazy filter, which TLC writes in its AST form",
                    )
                })?;
                budget.reserve_str(out, WRITE_SLACK.saturating_add(source.len()))?;
                out.push_str(&source);
                Ok(())
            }
        },
        Lazy::Subset(s) => {
            if expanded(out, tlc_size(s, budget).map(|n| n < TLC_LISTED_SUBSET_BASE))? {
                return Ok(());
            }
            match s {
                Value::Lazy(b) if b.parenthesized_base() => {
                    out.push_str("SUBSET (");
                    written(s, out)?;
                    out.push(')');
                }
                // TLC parenthesizes a base it holds as a difference or an intersection,
                // which the interpreter lists as it builds it, so how TLC writes this set
                // is not known here
                _ if s.listed().is_some() => {
                    return Err(Fault::unsupported(
                        "ToString of SUBSET S for a listed S of 7 or more members, which TLC writes as it built S",
                    ));
                }
                _ => {
                    out.push_str("SUBSET ");
                    written(s, out)?;
                }
            }
            Ok(())
        }
        Lazy::FunSet(d, r) => {
            // only the decision to list the set depends on this count
            let count = || {
                if tlc_is_empty(d, budget)? {
                    return Ok(1);
                }
                let (dn, rn) = (tlc_size(d, budget)?, tlc_size(r, budget)?);
                if rn <= 1 {
                    return Ok(rn);
                }
                let mut n = 1u64;
                for _ in 0..dn {
                    if n >= TLC_ENUM_BOUND {
                        break;
                    }
                    n = n.saturating_mul(rn);
                }
                Ok(n)
            };
            if expanded(out, count().map(|n| n < TLC_ENUM_BOUND))? {
                return Ok(());
            }
            out.push('[');
            written(d, out)?;
            out.push_str(" -> ");
            written(r, out)?;
            out.push(']');
            Ok(())
        }
        Lazy::RecSet(fs) => {
            let n = strict_product_len(fs.iter().map(|(_, s)| s), budget);
            if expanded(out, n.map(|n| n < TLC_ENUM_BOUND))? {
                return Ok(());
            }
            out.push('[');
            for (i, (n, s)) in fs.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                budget.reserve_str(out, WRITE_SLACK.saturating_add(n.as_str().len()))?;
                out.push_str(n.as_str());
                out.push_str(": ");
                written(s, out)?;
            }
            out.push(']');
            Ok(())
        }
        Lazy::Product(ss) => {
            let n = strict_product_len(ss.iter(), budget);
            if expanded(out, n.map(|n| n < TLC_ENUM_BOUND))? {
                return Ok(());
            }
            out.push('(');
            for (i, s) in ss.iter().enumerate() {
                if i > 0 {
                    out.push_str(" \\X ");
                }
                written(s, out)?;
            }
            out.push(')');
            Ok(())
        }
        Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => {
            unreachable!("Value::write_as writes these sets itself")
        }
    }
}

/// TLC's count of a set of records or tuples as its `ToString` takes it: 0 at the first empty
/// part, and otherwise a count sufficient to decide whether to enumerate
fn strict_product_len<'a>(parts: impl Iterator<Item = &'a Value>, budget: Budget<'_>) -> R<u64> {
    let mut n = 1u64;
    for s in parts {
        let k = tlc_size(s, budget)?;
        if k == 0 {
            return Ok(0);
        }
        if n < TLC_ENUM_BOUND {
            n = n.saturating_mul(k);
        }
    }
    Ok(n)
}

/// How many members TLC's `size()` counts in the set `v`, raising the errors it raises: an
/// interval of more than 2^31 - 1 members, a count past TLC's 32-bit integers, a set TLC
/// cannot list (`Nat`, `Seq(S)`, `Nat \ {0}`) and a value that is not a set. This is what TLC
/// observes, which differs from the mathematical size [`lazy_len`] gives: TLC asks the size
/// or emptiness of each part of a set of functions, records or tuples in its own order, so
/// `Cardinality([0..2147483647 -> {0}])` fails on the domain's size although it is 1
pub fn tlc_size(v: &Value, budget: Budget<'_>) -> R<u64> {
    v.receive(budget, unrecorded, || size_inner(v, budget))
}

fn size_inner(v: &Value, budget: Budget<'_>) -> Raised<u64> {
    let max = *budget.integers.range().end() as u64;
    let over = || {
        if budget.integers == warpspec_sema::IntegerPolicy::Math {
            return Fault::unsupported("set size exceeds the signed 64-bit range");
        }
        Fault::eval(format!(
            "Overflow when computing the number of elements in {v}: TLC's integers are 32-bit"
        ))
    };
    let l = match v {
        Value::Set(xs) => return Ok(xs.len() as u64),
        Value::Lazy(l) => l,
        _ => {
            return raise(Fault::eval(format!(
                "Attempted to compute the number of elements of {} {v}, which is not a set",
                v.describe()
            )));
        }
    };
    match &**l {
        Lazy::Any => raise(Fault::eval("ANY has no size")),
        Lazy::Perms(_) => {
            let n = lazy_len(l, budget)?
                .filter(|n| *n <= max)
                .ok_or_else(over)?;
            l.list_permutations(budget);
            Ok(n)
        }
        Lazy::Interval(a, b) => {
            let n = interval_len(*a, *b);
            if n > max {
                if budget.integers == warpspec_sema::IntegerPolicy::Math {
                    return raise(over());
                }
                return raise(Fault::eval(format!(
                    "Size of interval value exceeds the maximum representable size (32bits): {a}..{b}."
                )));
            }
            Ok(n)
        }
        Lazy::Cup(..) => {
            if is_unlisted(l) {
                let error = Fault::eval(format!(
                    "Attempted to compute the number of elements in {v}, which TLC cannot list"
                ));
                raise(unlisted_error(v, error, budget))
            } else {
                let len = materialize(l, budget)?.members(budget)?.len() as u64;
                budget.cache_union(v);
                Ok(len)
            }
        }
        // a literal already owns its vector. size forces its deferred comparison errors
        Lazy::Unreduced(_, Walk::Elements, Origin::Enum) => Ok(v.members(budget)?.len() as u64),
        // TLC normalizes the set to size it, which -maxSetSize bounds
        Lazy::Unreduced(..) => Ok(v.members(budget)?.len() as u64),
        Lazy::Held(xs, _) => {
            l.list_permutations(budget);
            Ok(xs.len() as u64)
        }
        Lazy::FailedFilter(_, _, err) => raise(err.raise(budget)),
        Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => raise(Fault::eval(format!(
            "Attempted to compute the number of elements in the overridden value {v}."
        ))),
        // TLC lists the left side, testing each member it meets against the right one, until
        // the filter there fails
        Lazy::Diff(Value::Lazy(left), right)
            if let Lazy::FailedFilter(base, passed, failure) = &**left =>
        {
            for x in passed.iter() {
                budget.tick()?;
                member(x, right, budget).map_err(|f| match walks_sorted(base) {
                    true => f,
                    false => Fault::maybe_eval(format!(
                        "the number of elements in {v}, whose error depends on the order TLC walks its members in"
                    )),
                })?;
            }
            raise(failure.raise(budget))
        }
        // which error TLC meets first is unknown, and only a source gives them all one exit
        Lazy::Diff(left, _)
            if !budget.sources.tracks_expressions() && filter_failure(left).is_some() =>
        {
            raise(Fault::maybe_eval(format!(
                "the number of elements in {v}, which contains a filter whose predicate fails"
            )))
        }
        Lazy::Union(_) => {
            if definitely_non_enumerable(v, budget)? {
                let error = Fault::eval(format!(
                    "Attempted to compute the number of elements in {v}, which TLC cannot list"
                ));
                raise(unlisted_error(v, error, budget))
            } else {
                let n = materialize(l, budget)?.members(budget)?.len() as u64;
                budget.cache_union(v);
                Ok(n)
            }
        }
        Lazy::Cap(..) | Lazy::Diff(..) => {
            if is_unlisted(l) {
                let error = Fault::eval(format!(
                    "Attempted to compute the number of elements in {v}, which TLC cannot list"
                ));
                raise(unlisted_error(v, error, budget))
            } else {
                Ok(materialize(l, budget)?.members(budget)?.len() as u64)
            }
        }
        Lazy::Filter(id) => Ok(budget
            .lazy_eval()?
            .filter_materialize(*id)?
            .members(budget)?
            .len() as u64),
        Lazy::Subset(s) => match tlc_size(s, budget)? {
            n if n > u64::from(max.ilog2()) => raise(over()),
            n => Ok(1 << n),
        },
        Lazy::FunSet(d, r) => {
            if tlc_is_empty(d, budget)? {
                return Ok(1);
            }
            if tlc_is_empty(r, budget)? {
                return Ok(0);
            }
            let rn = tlc_size(r, budget)?;
            if rn == 1 {
                return Ok(1);
            }
            let dn = tlc_size(d, budget)?;
            // rn is at least 2 here, so this stops within 64 rounds
            let mut n = 1u64;
            for _ in 0..dn {
                n = n.checked_mul(rn).ok_or_else(over)?;
                if n > max {
                    return raise(over());
                }
            }
            Ok(n)
        }
        Lazy::RecSet(fs) => {
            let mut ordered: Vec<&(Atom, Value)> = fs.iter().collect();
            ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
            Ok(tlc_product_size(
                ordered.iter().map(|(_, s)| s),
                &over,
                budget,
            )?)
        }
        Lazy::Product(ss) => Ok(tlc_product_size(ss.iter(), &over, budget)?),
    }
}

/// TLC's `size()` of a set of records or tuples with parts `parts`: 0 when one is empty, asked
/// of each in order until one is, and otherwise their product within the selected range
fn tlc_product_size<'a>(
    parts: impl Iterator<Item = &'a Value> + Clone,
    over: &dyn Fn() -> Fault,
    budget: Budget<'_>,
) -> R<u64> {
    for s in parts.clone() {
        if tlc_is_empty(s, budget)? {
            return Ok(0);
        }
    }
    let mut n = 1u64;
    for s in parts {
        n = n.checked_mul(tlc_size(s, budget)?).ok_or_else(over)?;
        if n > *budget.integers.range().end() as u64 {
            return Err(over());
        }
    }
    Ok(n)
}

/// Whether the set `v` is empty as TLC's `isEmpty()` tells it, raising the errors it raises:
/// it asks an interval its size, which fails past 2^31 - 1 members, and fails on a value
/// that is not a set
pub fn tlc_is_empty(v: &Value, budget: Budget<'_>) -> R<bool> {
    let l = match v {
        Value::Set(xs) => return Ok(xs.is_empty()),
        Value::Lazy(l) => l,
        _ => {
            return Err(Fault::eval(format!(
                "Attempted to check whether {} {v} is empty, which is not a set",
                v.describe()
            )));
        }
    };
    match &**l {
        // TLC's IntervalValue.isEmpty() checks size() == 0 (enforcing the 32-bit bound),
        // while SetEnumValue / SetPredValue / SetCapValue / SetDiffValue / UnionValue
        // check elements().nextElement() == null without sorting or checking -maxSetSize
        // TLC's `UserObj.isEmpty` refuses with its own message
        Lazy::Any => Err(Fault::eval("Shouldn't call isEmpty() on value ANY")),
        Lazy::Perms(_) => Ok(false),
        Lazy::Interval(..) => Ok(tlc_size(v, budget)? == 0),
        Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => Ok(xs.is_empty()),
        Lazy::FailedFilter(_, passed, err) => {
            if !passed.is_empty() {
                Ok(false)
            } else {
                Err(err.raise(budget))
            }
        }
        // `Seq(S)` holds `<<>>`, and TLC's Sequences answers by its bound, which `Seq` sets to
        // 2^31 - 1, so never empty
        Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) | Lazy::Subset(_) => Ok(false),
        Lazy::FunSet(d, r) => Ok(!tlc_is_empty(d, budget)? && tlc_is_empty(r, budget)?),
        Lazy::RecSet(fs) => {
            let mut ordered: Vec<&(Atom, Value)> = fs.iter().collect();
            ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
            for (_, s) in ordered {
                if tlc_is_empty(s, budget)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Lazy::Product(ss) => {
            for s in ss {
                if tlc_is_empty(s, budget)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Lazy::Filter(id) => budget.lazy_eval()?.filter_is_empty(*id),
        // TLC's `SetCupValue`, `SetCapValue`, `SetDiffValue`, and `UnionValue` inherit
        // `EnumerableValue.isEmpty()`, which calls `this.elements().nextElement() == null`;
        // `SetCupValue$Enumerator.<init>` checks both operands are enumerable and opens both
        // enumerators before `nextElement()` pulls from the left and short-circuits on a hit
        Lazy::Cup(..) | Lazy::Cap(..) | Lazy::Diff(..) | Lazy::Union(_) => {
            Ok(!has_element_after_init(v, budget)
                .map_err(budget.on_source(Fault::demote_module))?)
        }
    }
}

impl Lazy {
    /// TLC's ParenthesizedSubset marker follows the original lazy set through normalization
    fn parenthesized_base(&self) -> bool {
        match self {
            Self::Held(_, Value::Lazy(base)) => base.parenthesized_base(),
            Self::Interval(..)
            | Self::Cup(..)
            | Self::Cap(..)
            | Self::Diff(..)
            | Self::Unreduced(_, _, Origin::Cap(..) | Origin::Diff(..)) => true,
            _ => false,
        }
    }

    /// Fingerprinting lists a powerset but TLC still prints its original expression
    fn subset_expression(&self) -> Option<&Lazy> {
        let original = match self {
            Lazy::Held(_, Value::Lazy(held)) => &**held,
            _ => self,
        };
        match original {
            Lazy::Subset(s)
                if tlc_size(s, Budget::DIAGNOSTIC).is_ok_and(|n| n >= TLC_LISTED_SUBSET_BASE) =>
            {
                Some(original)
            }
            _ => None,
        }
    }

    /// The set as an expression, without listing it
    fn write_unlisted(&self, out: &mut String) {
        let infix = |out: &mut String, xs: &[&Value], op: &str| {
            for (i, x) in xs.iter().enumerate() {
                if i > 0 {
                    out.push_str(op);
                }
                x.write_tla(out);
            }
        };
        match self {
            Lazy::Subset(s) => {
                out.push_str("SUBSET ");
                if matches!(s, Value::Lazy(b) if b.parenthesized_base()) {
                    out.push('(');
                    s.write_tla(out);
                    out.push(')');
                } else {
                    s.write_tla(out);
                }
            }
            Lazy::FunSet(d, r) => {
                out.push('[');
                infix(out, &[d, r], " -> ");
                out.push(']');
            }
            Lazy::RecSet(fs) => {
                out.push('[');
                for (i, (n, s)) in fs.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(n.as_str());
                    out.push_str(" : ");
                    s.write_tla(out);
                }
                out.push(']');
            }
            Lazy::Product(ss) => infix(out, &ss.iter().collect::<Vec<_>>(), " \\X "),
            Lazy::Cup(a, b, _) => infix(out, &[a, b], " \\cup "),
            Lazy::Cap(a, b) => infix(out, &[a, b], " \\cap "),
            Lazy::Diff(a, b) => infix(out, &[a, b], " \\ "),
            Lazy::Union(s) => {
                out.push_str("UNION ");
                s.write_tla(out);
            }
            Lazy::Filter(_) => out.push_str("<filter>"),
            Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => Value::Set(xs.clone()).write_tla(out),
            Lazy::FailedFilter(base, _, _) => {
                out.push_str("{x \\in ");
                base.write_tla(out);
                out.push_str(" : ...}");
            }
            l => Value::Lazy(LazySet::new(l.clone())).write_tla(out),
        }
    }
}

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
                Value::Lazy(LazySet::with_source(
                    Lazy::Unreduced(written, Walk::Elements, Origin::Enum),
                    SetSource::Expression,
                    ListingState::ModelUnion {
                        position,
                        cache: Rc::default(),
                    },
                ))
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
        Value::Lazy(_) | Value::LazyFun(_) => false,
        Value::Set(xs) => xs.iter().all(concrete),
        // a literal asks member.equals(probe), a listed set asks probe.compareTo(member)
        Value::Seq(..) | Value::Rec(..) | Value::Fun(..) => false,
    }
}

/// How values sort in TLC's order, found without moving them
enum ConcreteOrder {
    /// Some value is not concrete, or two of them do not compare
    Incomparable,
    /// The values sort: by the stable permutation `order` (none where they are in order
    /// already), equal ones beside each other where `repeats`
    Sorted {
        order: Option<Vec<usize>>,
        repeats: bool,
    },
}

fn concrete_order(xs: &[Value], budget: Budget<'_>) -> R<ConcreteOrder> {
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
fn permute(xs: &mut [Value], order: Option<Vec<usize>>, b: Budget<'_>) -> R<()> {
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
            budget.entries_from(n, kv.into_iter().map(|(_, v)| v), order)?,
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
        return Ok(Value::Rec(fields, RecordForm::Function));
    }
    let dom = match (dom, &kv[0].0) {
        (Dom::Interval, Value::Int(lo)) if consecutive_from(*lo) => Dom::Interval,
        (Dom::Unbuilt, _) => Dom::Unbuilt,
        _ => Dom::Listed,
    };
    Ok(Value::Fun(budget.entries(kv, order)?, dom))
}

/// `v` as TLC keeps it inside a value or a state: see [`Value::normalized`]. An interval
/// kept is one the interpreter could list, as it lists it to compare or hash it, and any
/// other lazy set is listed into a [`Lazy::Held`] that keeps the set TLC holds. TLC keeps
/// the set unlisted there and lists it only when it must (to compare, print or fingerprint
/// it), so an error listing it here, such as passing `-maxSetSize`, is one TLC raises later
/// or never: the set stays as it was built, and whatever lists it later raises the error
fn normalize_in_place(v: &mut Value, budget: Budget<'_>) -> R<()> {
    let Value::Lazy(l) = v else {
        return Ok(());
    };
    match &**l {
        Lazy::Any => return Ok(()),
        Lazy::Interval(a, b) => {
            let n = interval_len(*a, *b);
            if n > LIST_LIMIT {
                return Err(Fault::unsupported(format!(
                    "keeping the interval {a}..{b} of {n} members, more than the interpreter lists"
                )));
            }
            return Ok(());
        }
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

/// Whether TLC's `elements()` / `toSetEnum()` definitely fails with a runtime error on `v`
/// (as opposed to being a huge finite set that exceeds `LIST_LIMIT`)
pub fn definitely_non_enumerable(v: &Value, budget: Budget<'_>) -> R<bool> {
    match v {
        Value::Set(_) => Ok(false),
        Value::Lazy(l) => match &**l {
            Lazy::Any => Ok(true),
            Lazy::Perms(_) => Ok(false),
            Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => Ok(true),
            Lazy::Interval(..) | Lazy::Unreduced(..) | Lazy::Held(..) => Ok(false),
            Lazy::Filter(id) => {
                let base = budget.lazy_eval()?.filter_base(*id)?;
                definitely_non_enumerable(&base, budget)
            }
            Lazy::Subset(s) => definitely_non_enumerable(s, budget),
            Lazy::FunSet(d, r) => {
                if is_empty(d) {
                    return Ok(false);
                }
                if is_empty(r) && nonempty(d) {
                    return Ok(false);
                }
                Ok(definitely_non_enumerable(d, budget)? || definitely_non_enumerable(r, budget)?)
            }
            Lazy::RecSet(fs) => {
                if fs.iter().any(|(_, s)| is_empty(s)) {
                    return Ok(false);
                }
                for (_, s) in fs {
                    if definitely_non_enumerable(s, budget)? {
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
                    if definitely_non_enumerable(s, budget)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Lazy::Cup(a, b, _) => {
                Ok(definitely_non_enumerable(a, budget)? || definitely_non_enumerable(b, budget)?)
            }
            Lazy::Cap(a, b) => {
                if tlc_enumerable(a) {
                    definitely_non_enumerable(a, budget)
                } else if tlc_enumerable(b) {
                    definitely_non_enumerable(b, budget)
                } else {
                    Ok(true)
                }
            }
            Lazy::Diff(a, _) => definitely_non_enumerable(a, budget),
            Lazy::Union(s) => definitely_non_enumerable_union(s, budget),
            Lazy::FailedFilter(base, _, _) => definitely_non_enumerable(base, budget),
        },
        _ => Ok(true),
    }
}

fn definitely_non_enumerable_union(s: &Value, budget: Budget<'_>) -> R<bool> {
    if !s.is_set() || definitely_non_enumerable(s, budget)? {
        return Ok(true);
    }
    match s {
        Value::Set(xs) => {
            for m in xs.iter() {
                if definitely_non_enumerable(m, budget)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Value::Lazy(l) => match &**l {
            Lazy::Interval(a, b) => Ok(a <= b),
            Lazy::FunSet(..) | Lazy::RecSet(..) | Lazy::Product(..) => Ok(nonempty(s)),
            Lazy::Cup(a, b, _) => Ok(definitely_non_enumerable_union(a, budget)?
                || definitely_non_enumerable_union(b, budget)?),
            Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => {
                for m in xs.iter() {
                    if definitely_non_enumerable(m, budget)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Lazy::Subset(_) => Ok(false),
            _ => Ok(false),
        },
        _ => Ok(true),
    }
}

/// The refusal of walking or keeping `v`, a lazy `UNION` whose walk has repeats or is out of
/// order: TLC walks a `UnionValue` member by member until it converts it in place to its
/// sorted listing, after which a walk follows the listing, and the interpreter does not
/// track when TLC converts it
pub fn union_walk_refused(v: &Value) -> Fault {
    Fault::unsupported(format!(
        "walking {v}, which TLC walks with repeats or out of order until it converts it in place to its sorted listing"
    ))
}

/// The members of `v` in the order written for an unnormalized enumeration
/// ([`Origin::Enum`]), a `SetEnumValue` TLC holds unsorted and walks in that order
/// as a `Reducible` operand of `\cap` or `\`
pub fn unsorted_enum(v: &Value) -> Option<&Items<Value>> {
    match v {
        Value::Lazy(l) => match &**l {
            Lazy::Unreduced(xs, _, Origin::Enum) if l.sorted_literal().is_none() => Some(xs),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `v` holds a non-enumerable [`Lazy::Union`], whose `UnionValue.toString` ignores
/// `swallow` in TLC and throws an uncaught `RuntimeException` when TLC formats an initial
/// state error (exit 255)
pub fn holds_unlisted_union(v: &Value) -> bool {
    let contains = holds_unlisted_union;
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::LazyFun(_) => {
            false
        }
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().any(contains),
        Value::Rec(fs, _) => fs.iter().any(|(_, x)| contains(x)),
        Value::Fun(kv, _) => kv.iter().any(|(k, x)| contains(k) || contains(x)),
        Value::Lazy(l) if matches!(&**l, Lazy::Union(_)) && is_unlisted(l) => true,
        Value::Lazy(l) => match &**l {
            Lazy::Union(s) | Lazy::Subset(s) | Lazy::Seq(s) => contains(s),
            Lazy::FunSet(a, b) | Lazy::Cup(a, b, _) | Lazy::Cap(a, b) | Lazy::Diff(a, b) => {
                contains(a) || contains(b)
            }
            Lazy::RecSet(fs) => fs.iter().any(|(_, s)| contains(s)),
            Lazy::Product(ss) => ss.iter().any(contains),
            Lazy::Unreduced(xs, ..) => xs.iter().any(contains),
            Lazy::Held(xs, held) => xs.iter().any(contains) || contains(held),
            Lazy::FailedFilter(base, passed, _) => contains(base) || passed.iter().any(contains),
            Lazy::Any => false,
            Lazy::Perms(base) => holds_unlisted_union(base),
            Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Filter(_) => false,
        },
    }
}

impl Value {
    /// The module error TLC raises about this argument, or the error printing the argument
    /// raises first, as Java prints the argument before it throws
    pub fn module_fault(&self, message: impl Into<String>) -> Fault {
        match check_diagnostic(self) {
            Ok(()) => Fault::module(message),
            Err(fault) => fault,
        }
    }
}

/// Checks the value a Java override prints before throwing a module exception.
/// Binary set operations can fall back to printing their operands. UnionValue
/// always lists and normalizes the result. Opaque closures need the evaluator,
/// so their diagnostic cannot establish an exception class here
pub fn check_diagnostic(v: &Value) -> R<()> {
    let opaque = || Fault::unsupported("printing a deferred function or filter in a module error");
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => Ok(()),
        Value::LazyFun(_) => Err(opaque()),
        Value::Set(xs) => {
            // staged sets may have been ordered structurally, without TLC's
            // type checks. Printing them forces comparisons, even inside Seq
            for pair in xs.windows(2) {
                cmp(&pair[0], &pair[1], Budget::DIAGNOSTIC)?;
            }
            xs.iter().try_for_each(check_diagnostic)
        }
        Value::Seq(xs, _) => xs.iter().try_for_each(check_diagnostic),
        Value::Rec(fs, _) => fs.iter().try_for_each(|(_, x)| check_diagnostic(x)),
        Value::Fun(kv, _) => kv.iter().try_for_each(|(k, x)| {
            check_diagnostic(k)?;
            check_diagnostic(x)
        }),
        Value::Lazy(l) => match &**l {
            Lazy::Any | Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => Ok(()),
            Lazy::Filter(_) => Err(opaque()),
            Lazy::FailedFilter(_, _, err) => Err(err.error().to_fault()),
            Lazy::Unreduced(_, _, Origin::Enum) => Err(Fault::eval(format!(
                "Failed to compare members when printing {v}"
            ))),
            Lazy::Union(_) | Lazy::Unreduced(_, _, Origin::Filter(..)) => {
                if v.has_opaque_lazy() {
                    return Err(opaque());
                }
                if let Lazy::Unreduced(_, _, Origin::Filter(base, _)) = &**l {
                    check_diagnostic(base)?;
                }
                v.members(Budget::DIAGNOSTIC)?
                    .iter()
                    .try_for_each(check_diagnostic)
            }
            Lazy::Held(xs, _) => xs.iter().try_for_each(check_diagnostic),
            Lazy::Perms(s) | Lazy::Subset(s) | Lazy::Seq(s) => check_diagnostic(s),
            Lazy::FunSet(a, b)
            | Lazy::Cup(a, b, _)
            | Lazy::Cap(a, b)
            | Lazy::Diff(a, b)
            | Lazy::Unreduced(_, _, Origin::Cap(a, b) | Origin::Diff(a, b)) => {
                check_diagnostic(a)?;
                check_diagnostic(b)
            }
            Lazy::RecSet(fs) => fs.iter().try_for_each(|(_, s)| check_diagnostic(s)),
            Lazy::Product(ss) => ss.iter().try_for_each(check_diagnostic),
        },
    }
}

/// Whether TLC's `Value.toString()` (with `swallow = true` and `TLCGlobals.expand = true`) is
/// known to print `v` without raising an error. Normalizes set enumerations and lists unions
/// using `compareTo` without fingerprinting members, mutating caches/orders, or evaluating
/// opaque closures
pub fn tlc_prints(v: &Value, budget: Budget<'_>) -> bool {
    if budget.tick().is_err() {
        return false;
    }
    let all = |xs: &[&Value]| xs.iter().all(|x| tlc_prints(x, budget));
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => true,
        // `FcnLambdaValue.toString` catches any failure in `toFcnRcd().toString()` and falls
        // back to `params.toString()`, which prints each domain set
        Value::LazyFun(id) => budget
            .lazy_eval()
            .and_then(|eval| eval.fun_domain(*id))
            .is_ok_and(|domain| tlc_prints(&domain, budget)),
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().all(|x| tlc_prints(x, budget)),
        Value::Rec(fs, _) => fs.iter().all(|(_, x)| tlc_prints(x, budget)),
        Value::Fun(kv, _) => kv.iter().all(|(k, x)| all(&[k, x])),
        Value::Lazy(l) => match &**l {
            Lazy::Any | Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => true,
            // TLC prints one of these as written where it is too large to list or infinite
            Lazy::Subset(s) | Lazy::Seq(s) | Lazy::Perms(s) => tlc_prints(s, budget),
            Lazy::FunSet(s, t) => all(&[s, t]),
            Lazy::RecSet(fs) => fs.iter().all(|(_, s)| tlc_prints(s, budget)),
            Lazy::Product(sets) => sets.iter().all(|s| tlc_prints(s, budget)),
            Lazy::Held(xs, _) => xs.iter().all(|x| tlc_prints(x, budget)),
            // where listing one of these fails, TLC catches Throwable (swallow = true) and
            // prints what it was built from
            Lazy::Cup(s, t, _)
            | Lazy::Cap(s, t)
            | Lazy::Diff(s, t)
            | Lazy::Unreduced(_, _, Origin::Cap(s, t) | Origin::Diff(s, t)) => all(&[s, t]),
            Lazy::FailedFilter(s, ..) | Lazy::Unreduced(_, _, Origin::Filter(s, _)) => {
                tlc_prints(s, budget)
            }
            // `SetPredValue.toString` catches any failure in `toSetEnum().toString()` and falls
            // back to printing `inVal`
            Lazy::Filter(id) => budget
                .lazy_eval()
                .and_then(|eval| eval.filter_base(*id))
                .is_ok_and(|base| tlc_prints(&base, budget)),
            // `SetEnumValue.toString` normalizes via `ValueVec.sort(true)` (comparing members
            // with `compareTo` without fingerprinting; zero comparisons for at most one member),
            // then prints each resulting member
            Lazy::Unreduced(xs, _, Origin::Enum) => l
                .normalize_literal(xs, budget.pure_check())
                .is_ok_and(|sorted| sorted.iter().all(|x| tlc_prints(x, budget))),
            // `UnionValue.toString` has no try/catch around `toSetEnum().toString()`: it lists
            // into a `SetEnumValue` (without fingerprinting), normalizes with `compareTo`, and
            // prints each resulting member
            Lazy::Union(_) => materialize(l, budget.pure_check())
                .ok()
                .and_then(|v| match v {
                    Value::Set(xs) => Some(xs),
                    _ => None,
                })
                .is_some_and(|xs| xs.iter().all(|x| tlc_prints(x, budget))),
        },
    }
}

/// Whether `v` holds a literal that TLC has yet to sort ([`Origin::Enum`])
pub fn holds_unsorted(v: &Value) -> bool {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::LazyFun(_) => {
            false
        }
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().any(holds_unsorted),
        Value::Rec(fs, _) => fs.iter().any(|(_, x)| holds_unsorted(x)),
        Value::Fun(kv, _) => kv
            .iter()
            .any(|(k, x)| holds_unsorted(k) || holds_unsorted(x)),
        Value::Lazy(l) => match &**l {
            Lazy::Unreduced(_, _, Origin::Enum) => l
                .sorted_literal()
                .is_none_or(|xs| xs.iter().any(holds_unsorted)),
            Lazy::Union(s) => holds_unsorted(s),
            Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => xs.iter().any(holds_unsorted),
            Lazy::FailedFilter(base, _, _) => holds_unsorted(base),
            _ => false,
        },
    }
}

/// The comparison error TLC raises sorting an unsorted set enumeration ([`Origin::Enum`])
/// inside `v`, when `v` holds one
pub fn unsorted_error(v: &Value, budget: Budget<'_>) -> Option<Fault> {
    sort_failure(v, budget).map(|(set, fault)| set.caught(fault, budget))
}

/// An incompatible comparison that fails again when TLC prints the initial state
pub fn unprintable_initial(v: &Value, budget: Budget<'_>) -> Option<Fault> {
    let (_, fault) = sort_failure(v, budget)?;
    matches!(fault, Fault::Eval(_)).then_some(fault)
}

fn sort_failure<'a>(v: &'a Value, budget: Budget<'_>) -> Option<(&'a LazySet, Fault)> {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::LazyFun(_) => {
            None
        }
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().find_map(|x| sort_failure(x, budget)),
        Value::Rec(fs, _) => fs.iter().find_map(|(_, x)| sort_failure(x, budget)),
        Value::Fun(kv, _) => kv
            .iter()
            .find_map(|(k, x)| sort_failure(k, budget).or_else(|| sort_failure(x, budget))),
        Value::Lazy(l) if matches!(l.0.listing, ListingState::ModelUnion { .. }) => None,
        Value::Lazy(l) => match &**l {
            Lazy::Unreduced(xs, _, Origin::Enum) => {
                xs.iter().find_map(|x| sort_failure(x, budget)).or_else(|| {
                    l.normalize_literal(xs, budget.for_storage())
                        .err()
                        .map(|f| (l, f))
                })
            }
            Lazy::Union(s) => sort_failure(s, budget),
            Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => {
                xs.iter().find_map(|x| sort_failure(x, budget))
            }
            Lazy::FailedFilter(base, _, _) => sort_failure(base, budget),
            _ => None,
        },
    }
}

/// The deferred error TLC raises fingerprinting `v` when `v` holds a lazy filter whose
/// predicate failed ([`Lazy::FailedFilter`])
pub fn failed_filter_error(v: &Value, budget: Budget<'_>) -> Option<Fault> {
    filter_failure(v).map(|failure| failure.raise(budget))
}

/// The failure [`failed_filter_error`] raises
pub fn filter_failure(v: &Value) -> Option<&FilterFailure> {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::LazyFun(_) => {
            None
        }
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().find_map(filter_failure),
        Value::Rec(fs, _) => fs.iter().find_map(|(_, x)| filter_failure(x)),
        Value::Fun(kv, _) => kv
            .iter()
            .find_map(|(k, x)| filter_failure(k).or_else(|| filter_failure(x))),
        Value::Lazy(l) if matches!(l.0.listing, ListingState::ModelUnion { .. }) => None,
        Value::Lazy(l) => match &**l {
            Lazy::FailedFilter(_, _, err) => Some(err),
            Lazy::Union(s) => filter_failure(s),
            Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => xs.iter().find_map(filter_failure),
            _ => None,
        },
    }
}

/// Whether `v` contains any [`Lazy::FailedFilter`] at any depth, including inside lazy set
/// combinators (`\cup`, `\cap`, `\`, etc.) whose listing would hit the deferred predicate error
pub fn contains_failed_filter(v: &Value) -> bool {
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) | Value::LazyFun(_) => {
            false
        }
        Value::Set(xs) | Value::Seq(xs, _) => xs.iter().any(contains_failed_filter),
        Value::Rec(fs, _) => fs.iter().any(|(_, x)| contains_failed_filter(x)),
        Value::Fun(kv, _) => kv
            .iter()
            .any(|(k, x)| contains_failed_filter(k) || contains_failed_filter(x)),
        Value::Lazy(l) => match &**l {
            Lazy::FailedFilter(..) => true,
            Lazy::Union(s) | Lazy::Subset(s) | Lazy::Seq(s) | Lazy::Perms(s) => {
                contains_failed_filter(s)
            }
            Lazy::Cup(a, b, _) | Lazy::Cap(a, b) | Lazy::Diff(a, b) | Lazy::FunSet(a, b) => {
                contains_failed_filter(a) || contains_failed_filter(b)
            }
            Lazy::RecSet(fs) => fs.iter().any(|(_, s)| contains_failed_filter(s)),
            Lazy::Product(ss) => ss.iter().any(contains_failed_filter),
            Lazy::Unreduced(xs, ..) | Lazy::Held(xs, _) => xs.iter().any(contains_failed_filter),
            Lazy::Any
            | Lazy::Interval(..)
            | Lazy::Nat
            | Lazy::Int
            | Lazy::Strings
            | Lazy::Filter(_) => false,
        },
    }
}

/// Marks a union as converted and cached in place after TLC calls
/// `convertAndCache` (equality, ordering, sizing, or fingerprinting)
pub(crate) fn mark_union_listed(v: &Value) {
    if let Value::Lazy(l) = v
        && let Some(listed) = l.union_listing()
    {
        listed.set();
    }
}

/// How many members a lazy set has, or None when infinite or too many to count
pub fn lazy_len(l: &Lazy, budget: Budget<'_>) -> R<Option<u64>> {
    Ok(match l {
        Lazy::Any => None,
        Lazy::Perms(base) => (1..=tlc_size(base, budget)?).try_fold(1u64, u64::checked_mul),
        Lazy::Interval(a, b) if *a == i64::MIN && *b == i64::MAX => None,
        Lazy::Interval(a, b) => Some(interval_len(*a, *b)),
        Lazy::Cup(..) => {
            if is_unlisted(l) {
                None
            } else {
                Some(materialize(l, budget)?.members(budget)?.len() as u64)
            }
        }
        Lazy::Unreduced(xs, Walk::Sorted, _) | Lazy::Held(xs, _) => Some(xs.len() as u64),
        Lazy::Unreduced(_, Walk::Elements, _) => Some(
            materialize_inner(l, budget, false)?
                .members_for_enum(budget)?
                .len() as u64,
        ),
        Lazy::Union(_) => {
            if is_unlisted(l) {
                None
            } else {
                match materialize_inner(l, budget, false) {
                    Ok(v) => Some(v.members_for_enum(budget)?.len() as u64),
                    Err(Fault::Unsupported(_)) => None,
                    Err(f) => return Err(f),
                }
            }
        }
        Lazy::Nat
        | Lazy::Int
        | Lazy::Strings
        | Lazy::Seq(_)
        | Lazy::Cap(..)
        | Lazy::Diff(..)
        | Lazy::Filter(_) => None,
        Lazy::FailedFilter(_, _, err) => return Err(err.raise(budget)),
        Lazy::Subset(s) => match set_len(s, budget)? {
            Some(n) if n < 63 => Some(1u64 << n),
            _ => None,
        },
        Lazy::FunSet(d, r) => {
            // TLC's SetOfFcnsValue.elements() checks isEmpty() on domain then range before
            // enumerating, so an invalid domain like `[1 -> {0}]` still raises an error
            if is_empty(r) && !tlc_is_empty(d, budget)? && tlc_is_empty(r, budget)? {
                return Ok(Some(0));
            }
            match set_len(d, budget)? {
                // empty domain has one function regardless of range, matching TLC's short-circuit
                Some(0) => Some(1),
                Some(n) => match set_len(r, budget)? {
                    Some(0) => Some(0),
                    Some(1) => Some(1),
                    Some(m) => u32::try_from(n).ok().and_then(|n| m.checked_pow(n)),
                    None => None,
                },
                None => {
                    // TLC checks domain finiteness/enumerability first (e.g. `Nat \ Nat` fails)
                    let _ = finite_val(d, budget)?;
                    match set_len(r, budget)? {
                        Some(0) if nonempty(d) => Some(0),
                        Some(1) => Some(1),
                        _ => None,
                    }
                }
            }
        }
        Lazy::RecSet(fs) => {
            // TLC's SetOfRcdsValue.elements() checks isEmpty() in field order before enumerating
            if fs.iter().any(|(_, s)| is_empty(s)) {
                let mut ordered: Vec<&(Atom, Value)> = fs.iter().collect();
                ordered.sort_by(|(a, _), (b, _)| a.cmp(b));
                for (_, s) in ordered {
                    if tlc_is_empty(s, budget)? {
                        return Ok(Some(0));
                    }
                }
            }
            let mut n: Option<u64> = Some(1);
            for (_, s) in fs {
                match set_len(s, budget)? {
                    Some(0) => return Ok(Some(0)),
                    Some(k) => n = n.and_then(|acc| acc.checked_mul(k)),
                    None => n = None,
                }
            }
            n
        }
        Lazy::Product(ss) => {
            // TLC's SetOfTuplesValue.elements() checks isEmpty() left-to-right before enumerating
            if ss.iter().any(is_empty) {
                for s in ss {
                    if tlc_is_empty(s, budget)? {
                        return Ok(Some(0));
                    }
                }
            }
            let mut n: Option<u64> = Some(1);
            for s in ss {
                match set_len(s, budget)? {
                    Some(0) => return Ok(Some(0)),
                    Some(k) => n = n.and_then(|acc| acc.checked_mul(k)),
                    None => n = None,
                }
            }
            n
        }
    })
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

/// The `i`th subset of `base`, a listed set of fewer than 63 members, in TLC's order on sets: by size, then by members in order, so `SUBSET S` is walked without
/// listing it
pub fn subset_at(base: &[Value], mut i: u64) -> Value {
    let n = base.len() as u64;
    // binomials C(m, j) for m <= n, which fit as their sum, 2^n, does
    let choose = |m: u64, j: u64| -> u64 {
        if j > m {
            return 0;
        }
        let j = j.min(m - j);
        (0..j).fold(1u64, |c, t| c * (m - t) / (t + 1))
    };
    let mut k = 0;
    while i >= choose(n, k) {
        i -= choose(n, k);
        k += 1;
    }
    // the rank-`i` k-combination of 0..n in lexicographic order
    let mut out = Vec::with_capacity(k as usize);
    let mut c = 0;
    for j in 0..k {
        loop {
            let after = choose(n - 1 - c, k - 1 - j);
            if i < after {
                break;
            }
            i -= after;
            c += 1;
        }
        out.push(base[c as usize].clone());
        c += 1;
    }
    // fewer than 63 members
    Value::set_sorted(Items::small(out))
}

/// A lazy set listed under `budget` (enforcing TLC's `ValueVec` set bound), or Unsupported
/// when it is infinite or too large
pub fn materialize(l: &Lazy, budget: Budget<'_>) -> R<Value> {
    materialize_inner(l, budget, true)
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
        let walked = union_outer_members(s, budget)?.len() as u128;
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

fn materialize_inner(l: &Lazy, budget: Budget<'_>, check_bound: bool) -> R<Value> {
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
                return Err(Fault::Sourced(format!(
                    "Attempted to enumerate the non-enumerable set {s}"
                )));
            }
            return Err(Fault::unsupported(format!(
                "listing the non-enumerable or very large set {s}"
            )));
        }
        if contains_failed_filter(a) || contains_failed_filter(b) {
            return Err(Fault::maybe_eval(format!(
                "listing {a} \\cap {b}, which contains a lazy filtered set whose predicate fails"
            )));
        }
        let (small, other) = if tlc_enumerable(a) || !tlc_enumerable(b) {
            (a, b)
        } else {
            (b, a)
        };
        // SetCapValue.toSetEnum walks one side's elements(), repeats included
        let ms = union_outer_members(small, budget)?;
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
                return Err(Fault::Sourced(format!(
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
        let ms = union_outer_members(a, budget)?;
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
            let error =
                Fault::Sourced(format!("Attempted to enumerate the non-enumerable set {s}"));
            return Err(unlisted_error(
                &Value::Lazy(LazySet::new(l.clone())),
                error,
                budget,
            ));
        }
        // SetCupValue.toSetEnum adds every entry each side's walk meets, a nested union's
        // repeats included
        let ma = union_outer_members(a, budget)?;
        let mb = union_outer_members(b, budget)?;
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
            return Err(Fault::Sourced(format!(
                "Attempted to enumerate the non-enumerable set UNION {s}"
            )));
        }
        let ms = union_outer_members(s, budget)?;
        let mut xs = Vec::new();
        for m in ms.iter() {
            budget.tick()?;
            if !walkable(m) {
                return Err(Fault::Sourced(
                    "Attempted to enumerate UNION(s), but some element of s is nonenumerable."
                        .into(),
                ));
            }
            let mm = union_outer_members(m, budget)?;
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
    match lazy_len(l, budget)? {
        Some(n) => {
            // TLC's IntervalValue.toSetEnum and SubsetValue.toSetEnum pre-allocate their
            // exact size, bypassing ValueVec.ensureCapacity and therefore -maxSetSize
            if check_bound && !matches!(l, Lazy::Interval(..) | Lazy::Subset(_) | Lazy::Perms(_)) {
                budget.check_set_size(n)?;
            }
            if n > LIST_LIMIT {
                return Err(Fault::unsupported(format!(
                    "listing a set of {n} members, more than the interpreter lists"
                )));
            }
        }
        None => {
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
                    Fault::Sourced(format!("Attempted to enumerate the non-enumerable set {s}"));
                return Err(unlisted_error(
                    &Value::Lazy(LazySet::new(l.clone())),
                    error,
                    budget,
                ));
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
                s.normalized_members(budget)?
            } else {
                s.members_for_enum(budget)?
            };
            let n = 1u64 << base.len();
            let mut out = budget.vec(n as usize)?;
            for i in 0..n {
                budget.tick()?;
                out.push(subset_at(&base, i));
            }
            Ok(Value::Set(budget.items(out)?))
        }
        Lazy::FunSet(d, r) => {
            // `SetOfFcnsValue$Enumerator` lists the domain with `toSetEnum` and walks the range's
            // elements(), repeats included, once per key
            let dom = if check_bound {
                d.normalized_members(budget)?
            } else {
                d.members_for_enum(budget)?
            };
            let rng = union_outer_members(r, budget)?;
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
        Value::Lazy(l) => l.receive_member(x, budget, || match l.sorted_literal() {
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
        Lazy::FailedFilter(base, _, _) => {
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

/// Validates that TLC's `((Enumerable)v).elements()` constructor succeeds without advancing
/// any lazy filter predicate (`SetPredValue$Enumerator.<init>` only initializes its base
/// enumerator, whereas `SetEnumValue.elements()` normalizes eagerly, `SubsetValue.elements()`
/// lists its operand, `UnionValue.elements()` pulls its first member and initializes it, and
/// function/record/tuple set enumerators pull the first element of their components)
fn check_enumerator_init(v: &Value, budget: Budget<'_>) -> R<()> {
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
        Lazy::Subset(s) => s.normalized_members(budget).map(drop),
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
    Ok(dom.normalized_members(budget)?.len() as u64)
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
            Lazy::Subset(base) => Ok(!base.normalized_members(budget)?.is_empty()),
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
fn check_walk_start(v: &Value, budget: Budget<'_>) -> R<()> {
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
fn has_element_after_init(v: &Value, budget: Budget<'_>) -> R<bool> {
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
                s.normalized_members(budget)?;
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

/// First member returned by TLC's `((Enumerable)v).elements().nextElement()`, or `None` when
/// `v` is empty, advancing lazy filters only as far as TLC does to produce that first member
fn first_element_of(v: &Value, budget: Budget<'_>) -> R<Option<Value>> {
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
                s.normalized_members(budget)?;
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
                let ds = dom.normalized_members(budget)?;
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

/// Whether `hit` holds for some member of `sets`, asked of each in the order TLC's
/// `elements()` walks `sets` and stopping at the first that holds, raising the error of a
/// member the walk reaches first. That order is the sorted listing for a set enumeration, an
/// interval or `SUBSET S`, and left-then-right for a fresh `\cup` or nested `UNION`; where
/// TLC's order is not known here, every member is asked and a walk where one member holds and
/// another raises an error is refused
fn union_walk(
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

fn union_outer_members(sets: &Value, budget: Budget<'_>) -> R<Items<Value>> {
    walk(sets, Parts::Listed, budget)
}

/// How a walk meets a part TLC walks with an enumerator of its own (a product's or record
/// set's factor, a function set's range, a held set or a powerset's base)
#[derive(Clone, Copy)]
enum Parts {
    /// By the part's sorted listing, which holds none of the repeats its own walk meets
    Listed,
    /// By the part's own walk, as `toSetEnum` meets it
    Walked,
}

/// The entries TLC's `elements()` of `sets` meets, in its order, with each part `parts` says
fn walk(sets: &Value, parts: Parts, budget: Budget<'_>) -> R<Items<Value>> {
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
fn kept(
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
fn step_odometer(idx: &mut [usize], bound: impl Fn(usize) -> usize) -> bool {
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
fn first_empty<'a>(factors: impl Iterator<Item = &'a Value>, budget: Budget<'_>) -> R<bool> {
    for s in factors {
        if tlc_is_empty(s, budget)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The members of the set `v` as TLC's `toSetEnum().normalize()` lists them: walked, then
/// sorted, a comparison that fails being TLC's error
fn normalized(v: &Value, budget: Budget<'_>) -> R<Items<Value>> {
    match v {
        Value::Set(xs) => Ok(xs.clone()),
        Value::Lazy(l) => {
            let walked = walk(v, Parts::Walked, budget)?;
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
    let walked = walk(&v, Parts::Walked, budget)?;
    if lists_into_vector(l) {
        budget.check_set_size(walked.len() as u64)?;
    }
    let out = budget.vec_of(&walked)?;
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
        return Value::enumeration(out, budget);
    }
    // `deepNormalize()` normalizes each member before the enumeration itself
    for x in &out {
        x.deep_normalize(budget)?;
    }
    Value::set_unsized(out, budget, true)
}

/// Whether TLC's `elements()` walks `v` in its sorted listing's order: a set enumeration
/// (which it normalizes to walk), an interval, `SUBSET S` (`elementsNormalized`), and a set
/// whose walk the interpreter met sorted or holds the one TLC built
fn walks_sorted(v: &Value) -> bool {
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::order::fingerprinted;
    use warpspec_sema::Interner;

    const B: Budget<'static> = Budget::TLC32_TEST;

    #[test]
    fn diagnostics_distinguish_set_operators_and_opaque_values() {
        let lazy = |l| Value::Lazy(LazySet::new(l));
        let singleton = |x| Value::enumeration(vec![x], B).unwrap();
        let a = singleton(Value::Int(1));
        let b = singleton(Value::Bool(true));
        let cup = lazy(Lazy::cup(lazy(Lazy::Subset(a.clone())), b.clone()));
        assert!(check_diagnostic(&cup).is_ok());
        let outer = lazy(Lazy::cup(lazy(Lazy::Subset(a.clone())), singleton(b)));
        let union = lazy(Lazy::Union(outer));
        assert!(matches!(
            Value::module_fault(&union, "set"),
            Fault::Eval(_) | Fault::Method(_) | Fault::Sourced(_)
        ));
        let bad = Value::enumeration(vec![Value::Int(1), Value::Bool(true)], B).unwrap();
        let filtered = Value::unreduced_walk(
            B.items(vec![]).unwrap(),
            true,
            Origin::Filter(bad, Listed::default()),
        );
        assert!(matches!(
            Value::module_fault(&filtered, "filter"),
            Fault::Eval(_)
        ));
        for value in [
            Value::LazyFun(LazyFunId(0)),
            lazy(Lazy::Filter(LazyFilterId(0))),
        ] {
            let tuple = Value::tuple(B.items(vec![value]).unwrap());
            assert!(Value::module_fault(&tuple, "sequence").is_refusal());
        }
    }

    #[test]
    fn tlc_prints_normalizes_without_fingerprinting() {
        let lazy = |l| Value::Lazy(LazySet::new(l));
        let set_enum = |xs| Value::enumeration(xs, B).unwrap();
        let nat = lazy(Lazy::Nat);
        let int = lazy(Lazy::Int);
        let strings = lazy(Lazy::Strings);
        let bad_pair = set_enum(vec![Value::Int(1), Value::Bool(true)]);

        assert!(tlc_prints(&set_enum(vec![nat.clone()]), B));
        assert!(tlc_prints(&set_enum(vec![nat.clone(), int.clone()]), B));
        assert!(tlc_prints(
            &set_enum(vec![
                set_enum(vec![nat.clone()]),
                set_enum(vec![int.clone()])
            ]),
            B
        ));
        assert!(tlc_prints(
            &lazy(Lazy::Union(lazy(Lazy::Subset(set_enum(vec![nat.clone()]))))),
            B
        ));
        assert!(tlc_prints(
            &lazy(Lazy::Union(lazy(Lazy::Subset(set_enum(vec![
                nat.clone(),
                int.clone(),
            ]))))),
            B
        ));

        // normalizing compares incomparable members or fails printing nested members
        assert!(!tlc_prints(&set_enum(vec![nat.clone(), Value::Int(1)]), B));
        assert!(!tlc_prints(&set_enum(vec![nat.clone(), strings]), B));
        assert!(!tlc_prints(&set_enum(vec![bad_pair.clone()]), B));
        assert!(!tlc_prints(
            &lazy(Lazy::Union(lazy(Lazy::Subset(set_enum(vec![bad_pair]))))),
            B
        ));
        assert!(!tlc_prints(
            &lazy(Lazy::Union(set_enum(vec![nat.clone()]))),
            B
        ));

        // checking `tlc_prints` must not mutate the set enumeration's cached sort state
        let nat_int = set_enum(vec![int, nat]);
        let Value::Lazy(l) = &nat_int else {
            panic!("non-concrete enumeration stays unreduced");
        };
        assert!(l.sorted_literal().is_none());
        assert!(tlc_prints(&nat_int, B));
        assert!(l.sorted_literal().is_none());
    }

    #[test]
    fn only_module_arguments_show_a_union_whose_expansion_fails() {
        let one = Value::enumeration(vec![Value::Int(1)], B).unwrap();
        let sets = Value::Lazy(LazySet::new(Lazy::Subset(one)));
        let flags = Value::enumeration(vec![Value::TRUE], B).unwrap();
        let cup = Value::Lazy(LazySet::new(Lazy::cup(flags, sets)));
        let tuple = Value::tuple(B.items(vec![cup]).unwrap());
        assert_eq!(
            tuple.argument_text(B).unwrap(),
            r"<<({TRUE}) \cup ({{}, {1}})>>"
        );
        assert!(tuple.to_tla_string(B).unwrap_err().is_tlc_error());
    }

    #[test]
    fn module_diagnostics_force_the_nested_set_they_print() {
        let bad = Value::enumeration(vec![Value::Int(1), Value::Bool(true)], B).unwrap();
        let good = Value::enumeration(vec![Value::Int(1)], B).unwrap();
        let name = Interner::default().atom("a");
        for set in [
            Lazy::Subset(bad.clone()),
            Lazy::Seq(bad.clone()),
            Lazy::FunSet(bad.clone(), good.clone()),
            Lazy::RecSet(vec![(name, bad.clone())]),
            Lazy::Product(vec![bad.clone(), good.clone()]),
            Lazy::cup(Value::Lazy(LazySet::new(Lazy::Nat)), bad.clone()),
            Lazy::Cap(bad.clone(), good.clone()),
            Lazy::Diff(bad, good.clone()),
            Lazy::FailedFilter(
                good.clone(),
                B.items(vec![]).unwrap(),
                FilterFailure::new(TlcError::Eval("index".into())),
            ),
        ] {
            let tuple = Value::tuple(B.items(vec![Value::Lazy(LazySet::new(set))]).unwrap());
            assert!(
                matches!(Value::module_fault(&tuple, "range"), Fault::Eval(_)),
                "{tuple}"
            );
        }
        let filter = Value::Lazy(LazySet::new(Lazy::FailedFilter(
            good,
            B.items(vec![]).unwrap(),
            FilterFailure::new(TlcError::Module("division".into())),
        )));
        assert!(matches!(
            Value::module_fault(&filter, "range"),
            Fault::Module(_)
        ));
    }

    #[test]
    fn one_non_name_quotes_the_entire_function_domain() {
        let names = Interner::default();
        let function = |key: &str| {
            Value::fun(
                vec![
                    (Value::Str(names.atom("a")), Value::Int(1)),
                    (Value::Str(names.atom(key)), Value::Int(2)),
                ],
                Dom::Listed,
                B,
            )
            .unwrap()
        };
        for key in ["2a", "_a", "WF_", "SF_", "é", "a٣"] {
            assert_eq!(function(key).to_string(), format!("[a |-> 1, {key} |-> 2]"));
        }
        for key in ["", "$x", "___", "123", "WF_x", "SF_1", "a²", "𐐀", "a\n\""] {
            let f = function(key);
            let want = format!(
                "(\"a\" :> 1 @@ {} :> 2)",
                warpspec_value::text::str_lit(key)
            );
            assert_eq!(f.to_string(), want);
            assert_eq!(f.to_tla_string(B).unwrap(), want);
        }
    }

    #[test]
    fn a_new_source_shares_listing_but_leaves_the_cached_operand_unsourced() {
        let cached = LazySet::new(Lazy::cup(Value::empty_set(), Value::Lazy(Lazy::Nat.into())));
        cached.clear_source();
        let operand = Value::Lazy(cached.clone());
        let result = operand.clone().at_source();
        assert!(matches!(&result, Value::Lazy(set) if cached.shares_listing(set)));
        assert!(matches!(
            member(&Value::TRUE, &result, B),
            Err(Fault::Sourced(_))
        ));
        assert!(matches!(
            member(&Value::TRUE, &operand, B),
            Err(Fault::Module(_))
        ));
    }

    #[test]
    fn union_operations_wrap_faults_but_enumeration_preserves_them() {
        let lazy = |l| Value::Lazy(LazySet::new(l));
        let fault = TlcError::Arithmetic(
            warpspec_value::ArithmeticFault::DivisionByZero,
            "division".into(),
        );
        let filter = lazy(Lazy::FailedFilter(
            interval(0, 1),
            Items::small(vec![]),
            FilterFailure::new(fault.clone()),
        ));
        let cup = lazy(Lazy::cup(Value::empty_set(), filter.clone()));
        let nested = lazy(Lazy::cup(cup.clone(), Value::empty_set()));
        let union = lazy(Lazy::Union(Value::set_sorted(Items::small(vec![filter]))));
        for set in [cup, nested, union] {
            assert_eq!(set.normalized_members(B).err(), Some(fault.to_fault()));
            assert_eq!(set.members_for_enum(B).err(), Some(fault.to_fault()));
            assert_eq!(tlc_size(&set, B), Err(Fault::Sourced("division".into())));
        }
    }

    #[test]
    fn a_comparison_wraps_either_operands_fault_by_its_left_source() {
        let lazy = |l| Value::Lazy(LazySet::new(l));
        let fault = TlcError::Arithmetic(
            warpspec_value::ArithmeticFault::DivisionByZero,
            "division".into(),
        );
        let filter = || {
            lazy(Lazy::FailedFilter(
                interval(0, 1),
                Items::small(vec![Value::Int(0)]),
                FilterFailure::new(fault.clone()),
            ))
        };
        let ones = || Value::set_sorted(Items::small(vec![Value::Int(1)]));
        let field = Interner::default().atom("a");
        let raised = Some(fault.to_fault());
        let wrapped = Some(Fault::Sourced("division".into()));
        for set in [
            Lazy::Product(vec![ones(), filter()]),
            Lazy::RecSet(vec![(field, filter())]),
            Lazy::FunSet(ones(), filter()),
            Lazy::Subset(filter()),
            Lazy::cup(ones(), filter()),
            Lazy::Union(Value::set_sorted(Items::small(vec![filter()]))),
        ] {
            let sourced = lazy(set.clone());
            let unsourced = LazySet::new(set);
            unsourced.clear_source();
            let unsourced = Value::Lazy(unsourced);
            for (left, right, want) in [
                (&sourced, &ones(), &wrapped),
                (&sourced, &interval(1, 2), &wrapped),
                (&unsourced, &ones(), &raised),
                (&interval(1, 2), &sourced, &raised),
                (&filter(), &sourced, &raised),
            ] {
                assert_eq!(&eq(left, right, B).err(), want, "{left} = {right}");
                assert_eq!(&cmp(left, right, B).err(), want, "{left} against {right}");
            }
            assert_eq!(tlc_size(&sourced, B).err(), wrapped);
            assert_eq!(sourced.members(B).err(), raised);
        }
        let passing = lazy(Lazy::Product(vec![ones(), ones()]));
        assert_eq!(eq(&passing, &filter(), B).err(), wrapped);
        let pair = Value::seq(vec![Value::Int(1), Value::Int(1)], B).unwrap();
        let pairs = Value::set_sorted(Items::small(vec![pair]));
        assert_eq!(eq(&passing, &pairs, B), Ok(true));
    }

    /// TLC's `Seq(S)` answers `isEmpty()` with FALSE, so a function set over it has one member
    /// for a singleton codomain and none for an empty one (TLC 2026.11.28)
    #[test]
    fn seq_is_never_empty() {
        let lazy = |l: Lazy| Value::Lazy(LazySet::new(l));
        let set = |xs: Vec<Value>| Value::set_sorted(Items::small(xs));
        let seq = |xs: Vec<Value>| lazy(Lazy::Seq(set(xs)));
        assert_eq!(tlc_is_empty(&seq(vec![]), B), Ok(false));
        let onto = |d: Value, r: Vec<Value>| lazy(Lazy::FunSet(d, set(r)));
        assert_eq!(tlc_size(&onto(seq(vec![]), vec![Value::Int(0)]), B), Ok(1));
        assert_eq!(tlc_size(&onto(seq(vec![Value::Int(1)]), vec![]), B), Ok(0));
        assert_eq!(
            tlc_is_empty(&onto(seq(vec![Value::Int(1)]), vec![]), B),
            Ok(true)
        );
    }

    #[test]
    fn functions_take_their_canonical_form() {
        let i = Interner::default();
        let a = i.atom("a");
        let seq = Value::fun(
            vec![
                (Value::Int(2), Value::Int(20)),
                (Value::Int(1), Value::Int(10)),
            ],
            Dom::Listed,
            B,
        )
        .unwrap();
        assert!(matches!(seq, Value::Seq(_, Dom::Listed)));
        assert_eq!(seq.to_string(), "<<10, 20>>");
        let rec = Value::fun(vec![(Value::Str(a.clone()), Value::Int(1))], Dom::Listed, B).unwrap();
        assert_eq!(rec, Value::rec(vec![(a, Value::Int(1))], B).unwrap());
        assert_eq!(rec.to_string(), "[a |-> 1]");
        let empty = Value::fun(vec![], Dom::Listed, B).unwrap();
        assert_eq!(empty, Value::empty_seq());
    }

    #[test]
    fn a_function_keeps_its_domain_form_outside_its_identity() {
        let graph = |lo: i64| {
            vec![
                (Value::Int(lo), Value::Int(0)),
                (Value::Int(lo + 1), Value::Int(0)),
            ]
        };
        let listed = Value::fun(graph(1), Dom::Listed, B).unwrap();
        let tuple = Value::seq(vec![Value::Int(0), Value::Int(0)], B).unwrap();
        assert_eq!(listed, tuple);
        assert_eq!(cmp(&listed, &tuple, B).unwrap(), Ordering::Equal);
        let hash = |v: &Value| {
            let mut h = std::collections::hash_map::DefaultHasher::new();
            v.hash(&mut h);
            h.finish()
        };
        assert_eq!(hash(&listed), hash(&tuple));
        let show = |v: &Value| v.domain(B).unwrap().to_tla_string(B).unwrap();
        assert_eq!(show(&listed), "{1, 2}");
        assert_eq!(show(&tuple), "1..2");
        let shifted = Value::fun(graph(2), Dom::Interval, B).unwrap();
        assert_eq!(show(&shifted), "2..3");
        assert_eq!(shifted, Value::fun(graph(2), Dom::Listed, B).unwrap());
        // an interval form on keys with a gap cannot hold, so the keys are listed
        let gap = vec![
            (Value::Int(2), Value::Int(0)),
            (Value::Int(4), Value::Int(0)),
        ];
        assert_eq!(show(&Value::fun(gap, Dom::Interval, B).unwrap()), "{2, 4}");
    }

    #[test]
    fn strings_sort_by_interning_and_clashes_are_errors() {
        let i = Interner::with_order(["b".to_string(), "a".to_string()]);
        let (a, b) = (Value::Str(i.atom("a")), Value::Str(i.atom("b")));
        let s = Value::set(vec![a.clone(), b.clone(), a.clone()], B, false).unwrap();
        assert_eq!(s.to_string(), "{\"b\", \"a\"}");
        assert!(eq(&Value::Int(1), &a, B).is_err());
        let nil = Value::Model(i.atom("Nil"));
        assert!(!eq(&nil, &Value::Int(1), B).unwrap());
        let mixed = Value::set(vec![Value::Int(2), nil.clone(), Value::Int(1)], B, false).unwrap();
        assert_eq!(mixed.to_string(), "{Nil, 1, 2}");
    }

    #[test]
    fn lazy_sets_list_in_tlc_order() {
        let base = Value::set(vec![Value::Int(1), Value::Int(2)], B, false).unwrap();
        let subsets = materialize(&Lazy::Subset(base.clone()), B).unwrap();
        assert_eq!(subsets.to_string(), "{{}, {1}, {2}, {1, 2}}");
        let fs = materialize(&Lazy::FunSet(base.clone(), base.clone()), B).unwrap();
        assert_eq!(fs.to_string(), "{<<1, 1>>, <<1, 2>>, <<2, 1>>, <<2, 2>>}");
        let f = Value::seq(vec![Value::Int(2), Value::Int(1)], B).unwrap();
        assert!(
            member(
                &f,
                &Value::Lazy(LazySet::new(Lazy::FunSet(base.clone(), base))),
                B
            )
            .unwrap()
        );
        let nat = Value::Lazy(LazySet::new(Lazy::Nat));
        assert!(member(&Value::Int(3), &nat, B).unwrap());
        assert!(matches!(materialize(&Lazy::Nat, B), Err(Fault::Eval(_))));
        assert!(matches!(
            materialize(&Lazy::Subset(nat), B),
            Err(Fault::Sourced(_))
        ));
        // A finite set whose cardinality overflows u64 remains Unsupported rather than a TLC eval error
        assert!(matches!(
            materialize(&Lazy::Subset(interval(1, 65)), B),
            Err(Fault::Unsupported(_))
        ));
    }

    #[test]
    fn full_interval_does_not_wrap_to_an_empty_set() {
        let full = Lazy::Interval(i64::MIN, i64::MAX);
        assert_eq!(lazy_len(&full, B).unwrap(), None);
        assert_eq!(
            lazy_len(&Lazy::Interval(i64::MIN, i64::MAX - 1), B).unwrap(),
            Some(u64::MAX)
        );
    }

    #[test]
    fn a_fingerprinted_powerset_keeps_tlcs_display_threshold() {
        for n in [6, 7] {
            let v = Value::Lazy(LazySet::new(Lazy::Subset(interval(1, n))));
            let v = crate::order::settle_listed(v, B).unwrap().into_value();
            if n == 6 {
                assert_eq!(v.to_json().as_array().unwrap().len(), 64);
            } else {
                assert_eq!(v.to_string(), "SUBSET (1..7)");
                assert_eq!(v.to_json(), json!("SUBSET (1..7)"));
            }
        }
    }

    fn interval(a: i64, b: i64) -> Value {
        Value::Lazy(LazySet::new(Lazy::Interval(a, b)))
    }

    /// `(1..2) \X (1..2)`
    fn square() -> Value {
        Value::Lazy(LazySet::new(Lazy::Product(vec![
            interval(1, 2),
            interval(1, 2),
        ])))
    }

    #[test]
    fn a_held_set_equals_its_listing_but_is_no_set_enumeration() {
        let kept = Value::seq(vec![square()], B).unwrap();
        let Value::Seq(xs, _) = &kept else {
            panic!("a tuple: {kept}")
        };
        assert!(matches!(&xs[0], Value::Lazy(l) if matches!(**l, Lazy::Held(..))));
        assert!(!is_reducible(&xs[0]));
        let listed = materialize(&Lazy::Product(vec![interval(1, 2), interval(1, 2)]), B).unwrap();
        assert!(matches!(listed, Value::Set(_)));
        assert_eq!(
            listed.to_string(),
            "{<<1, 1>>, <<1, 2>>, <<2, 1>>, <<2, 2>>}"
        );
        let plain = Value::tuple(Items::small(vec![listed.clone()]));
        assert_eq!(kept, plain);
        let hash = |v: &Value| {
            let mut h = std::collections::hash_map::DefaultHasher::new();
            v.hash(&mut h);
            h.finish()
        };
        assert_eq!(hash(&kept), hash(&plain));
        assert_eq!(cmp(&xs[0], &listed, B).unwrap(), Ordering::Equal);
        assert_eq!(kept.to_string(), plain.to_string());
    }

    #[test]
    fn membership_in_a_lazy_set_tests_the_sets_tlc_built_it_from() {
        let i = Interner::default();
        let odd = Value::tuple(Items::small(vec![Value::Int(1), Value::Str(i.atom("a"))]));
        let two_one = Value::tuple(Items::small(vec![Value::Int(2), Value::Int(1)]));
        let two_two = Value::tuple(Items::small(vec![Value::Int(2), Value::Int(2)]));
        let firsts_two = vec![two_one.clone(), two_two.clone()];
        let unreduced =
            |origin: Origin| Value::unreduced_walk(Items::small(firsts_two.clone()), true, origin);
        // TLC tests the second component against 1..2, which raises, where the listing
        // compares only the first
        assert!(
            !member(
                &odd,
                &Value::set_sorted(Items::small(firsts_two.clone())),
                B
            )
            .unwrap()
        );
        let tail = Value::Lazy(LazySet::new(Lazy::Product(vec![
            interval(2, 2),
            interval(1, 2),
        ])));
        let cap = unreduced(Origin::Cap(square(), tail.clone()));
        assert!(matches!(member(&odd, &cap, B), Err(Fault::Sourced(_))));
        assert!(member(&two_two, &cap, B).unwrap());
        let head = Value::Lazy(LazySet::new(Lazy::Product(vec![
            interval(1, 1),
            interval(1, 2),
        ])));
        let diff = unreduced(Origin::Diff(square(), head));
        assert!(matches!(member(&odd, &diff, B), Err(Fault::Sourced(_))));
        // UNION {(1..2) \X (1..2)} tests the product TLC holds in the enumeration
        let union = Value::Lazy(LazySet::new(Lazy::Union(
            Value::set(vec![square()], B, false).unwrap(),
        )));
        assert!(matches!(member(&odd, &union, B), Err(Fault::Sourced(_))));
        // a filter answers as the listing does once TLC lists it, which it does to
        // fingerprint a state holding it, and declines before then where the two differ
        let filter = unreduced(Origin::Filter(square(), Listed::default()));
        assert!(member(&two_one, &filter, B).unwrap());
        let three = Value::tuple(Items::small(vec![Value::Int(3), Value::Str(i.atom("a"))]));
        assert!(!member(&three, &filter, B).unwrap());
        assert!(matches!(
            member(&odd, &filter, B),
            Err(Fault::Unsupported(_))
        ));
        let state = Value::seq(vec![filter], B).unwrap();
        let Value::Seq(xs, _) = &state else {
            panic!("a tuple: {state}")
        };
        assert!(matches!(
            member(&odd, &xs[0], B),
            Err(Fault::Unsupported(_))
        ));
        fingerprinted(&state);
        assert!(!member(&odd, &xs[0], B).unwrap());
        // a product held inside a value still tests each component
        let held = Value::seq(vec![square()], B).unwrap();
        let Value::Seq(hs, _) = &held else {
            panic!("a tuple: {held}")
        };
        fingerprinted(&held);
        assert!(matches!(member(&odd, &hs[0], B), Err(Fault::Sourced(_))));
    }

    #[test]
    fn budget_with_memory_charges_aggregate_value_allocations() {
        let gate = Gate::with_byte_cap(crate::memory::MemoryLimit::default(), 100);
        let budget = Budget::TLC32_TEST.with_memory(&gate);
        let v1 = budget.vec::<u8>(64).expect("first 64-byte vec fits in 100");
        assert!(v1.capacity() >= 64);
        assert!(
            budget.vec::<u8>(64).is_err(),
            "second 64-byte vec must exceed 100-byte aggregate budget"
        );
        assert!(gate.stopped().is_some());

        // `List` builders charge their header bytes too, even when empty, and reject
        // overflowing layouts without panicking.
        let header = List::<u8>::allocation_bytes(0).unwrap();
        let gate2 = Gate::with_byte_cap(crate::memory::MemoryLimit::default(), header + 16);
        let budget2 = Budget::TLC32_TEST.with_memory(&gate2);
        let _empty = budget2.items::<u8>(Vec::new()).expect("one header fits");
        assert!(
            budget2.items::<u8>(Vec::new()).is_err(),
            "second List header must exceed cap"
        );
        let gate3 = Gate::with_byte_cap(crate::memory::MemoryLimit::default(), 128);
        let budget3 = Budget::TLC32_TEST.with_memory(&gate3);
        assert!(
            budget3
                .items_from(usize::MAX, std::iter::repeat_n(0u64, usize::MAX))
                .is_err(),
            "overflowing layout must return Fault, not panic"
        );
    }

    #[test]
    fn a_replayed_record_and_its_string_graph_have_the_same_identity() {
        let i = Interner::default();
        let name = i.atom("a b");
        let record = Value::rec(vec![(name.clone(), Value::Int(7))], B).unwrap();
        let graph = |n| {
            Value::Fun(
                Items::small(vec![(Value::Str(name.clone()), Value::Int(n))]),
                Dom::Listed,
            )
        };
        assert_eq!(record, graph(7));
        assert_eq!(record.hash64(), graph(7).hash64());
        assert_eq!(record.cmp(&graph(7)), Ordering::Equal);
        assert_eq!(graph(6).cmp(&record), Ordering::Less);
    }

    #[test]
    fn fcn_compare_and_eq_follow_tlc_cardinality_before_domain_order() {
        let i = Interner::default();
        let u = Value::Model(i.atom("u"));
        let b1 = Value::Model(i.atom("b_1"));

        let f_bool = Value::fun(vec![(Value::Bool(false), Value::Int(1))], Dom::Listed, B).unwrap();
        let f_int1_listed =
            Value::fun(vec![(Value::Int(0), Value::Int(1))], Dom::Listed, B).unwrap();
        let f_int1_intv =
            Value::fun(vec![(Value::Int(0), Value::Int(1))], Dom::Interval, B).unwrap();
        let f_int2_listed = Value::fun(
            vec![
                (Value::Int(0), Value::Int(1)),
                (Value::Int(1), Value::Int(1)),
            ],
            Dom::Listed,
            B,
        )
        .unwrap();
        let f_int2_intv = Value::fun(
            vec![
                (Value::Int(0), Value::Int(1)),
                (Value::Int(1), Value::Int(1)),
            ],
            Dom::Interval,
            B,
        )
        .unwrap();
        let f_u = Value::fun(vec![(u.clone(), Value::Int(1))], Dom::Listed, B).unwrap();
        let f_b1 = Value::fun(vec![(b1, Value::Int(1))], Dom::Listed, B).unwrap();
        let tup1 = Value::seq(vec![Value::Int(1)], B).unwrap();

        // Different cardinalities compare by size first without inspecting domains
        assert_eq!(cmp(&f_bool, &f_int2_listed, B).unwrap(), Ordering::Less);
        assert_eq!(cmp(&f_int2_listed, &f_bool, B).unwrap(), Ordering::Greater);
        assert_eq!(cmp(&f_bool, &f_int2_intv, B).unwrap(), Ordering::Less);
        assert_eq!(cmp(&tup1, &f_int2_listed, B).unwrap(), Ordering::Less);
        assert!(!eq(&f_bool, &f_int2_listed, B).unwrap());
        assert!(!eq(&f_bool, &f_int2_intv, B).unwrap());
        assert!(!eq(&tup1, &f_int2_listed, B).unwrap());

        // Equal cardinalities with incomparable domains fail with TLC's eval error
        assert!(matches!(
            cmp(&f_bool, &f_int1_listed, B),
            Err(Fault::Eval(_))
        ));
        assert!(matches!(cmp(&f_bool, &f_int1_intv, B), Err(Fault::Eval(_))));
        assert!(matches!(cmp(&f_bool, &tup1, B), Err(Fault::Eval(_))));
        assert!(matches!(cmp(&f_bool, &f_b1, B), Err(Fault::Eval(_))));
        assert!(matches!(
            eq(&f_bool, &f_int1_listed, B),
            Err(Fault::Eval(_))
        ));
        assert!(matches!(eq(&f_bool, &f_int1_intv, B), Err(Fault::Eval(_))));

        // Untyped model key vs interval-domain function fails (`instanceof IntValue`),
        // while vs listed-domain integer function succeeds (`u < 0`)
        assert!(matches!(cmp(&f_u, &f_int1_intv, B), Err(Fault::Eval(_))));
        assert!(matches!(cmp(&f_int1_intv, &f_u, B), Err(Fault::Eval(_))));
        assert!(matches!(eq(&f_u, &f_int1_intv, B), Err(Fault::Eval(_))));
        assert_eq!(cmp(&f_u, &f_int1_listed, B).unwrap(), Ordering::Less);
        assert_eq!(cmp(&f_int1_listed, &f_u, B).unwrap(), Ordering::Greater);
        assert!(!eq(&f_u, &f_int1_listed, B).unwrap());
    }

    #[test]
    fn lazy_cup_eq_and_cmp_only_cache_left_operand() {
        let tup = Value::tuple(Items::small(vec![Value::Int(1), Value::Int(0)]));
        let single = Value::set(vec![tup], B, false).unwrap();
        let prod = Value::Lazy(LazySet::new(Lazy::Product(vec![
            Value::set(vec![Value::Int(1)], B, false).unwrap(),
            Value::set(vec![Value::Int(0)], B, false).unwrap(),
        ])));
        let is_listed = |v: &Value| match v {
            Value::Lazy(l) => match &**l {
                Lazy::Cup(_, _, listed) => listed.known(),
                _ => false,
            },
            _ => false,
        };

        // Right-hand union stays uncached (`SetEnumValue.equals` / `compareTo` calls `toSetEnum`)
        let cup_eq_right = Value::Lazy(LazySet::new(Lazy::cup(single.clone(), prod.clone())));
        assert!(eq(&single, &cup_eq_right, B).unwrap());
        assert!(!is_listed(&cup_eq_right));

        let cup_cmp_right = Value::Lazy(LazySet::new(Lazy::cup(single.clone(), prod.clone())));
        assert_eq!(cmp(&single, &cup_cmp_right, B).unwrap(), Ordering::Equal);
        assert!(!is_listed(&cup_cmp_right));

        // Left-hand union is cached (`SetCupValue.equals` / `compareTo` calls `convertAndCache`)
        let cup_eq_left = Value::Lazy(LazySet::new(Lazy::cup(single.clone(), prod.clone())));
        assert!(eq(&cup_eq_left, &single, B).unwrap());
        assert!(is_listed(&cup_eq_left));

        let cup_cmp_left = Value::Lazy(LazySet::new(Lazy::cup(single.clone(), prod)));
        assert_eq!(cmp(&cup_cmp_left, &single, B).unwrap(), Ordering::Equal);
        assert!(is_listed(&cup_cmp_left));
    }

    #[test]
    fn enumerated_vs_unlisted_set_eq_errors_match_tlc_wording() {
        let empty = Value::set(vec![], B, false).unwrap();
        let one = Value::set(vec![Value::Int(1)], B, false).unwrap();
        let any = Value::Lazy(LazySet::new(Lazy::Any));
        let nat = Value::Lazy(LazySet::new(Lazy::Nat));
        let seq_one = Value::Lazy(LazySet::new(Lazy::Seq(one.clone())));

        assert_eq!(
            eq(&any, &any, B).unwrap_err().message(),
            "Attempted to compare ANY with the value\nANY"
        );
        assert_eq!(
            eq(&empty, &any, B).unwrap_err().message(),
            "Attempted to check equality of the set {} with the value:\nANY"
        );
        assert_eq!(
            eq(&any, &empty, B).unwrap_err().message(),
            "Attempted to compare overridden value ANY with non-overridden value:\n{}"
        );
        assert_eq!(
            eq(&empty, &nat, B).unwrap_err().message(),
            "Attempted to check equality of the set {} with the value:\nNat"
        );
        assert_eq!(
            eq(&nat, &one, B).unwrap_err().message(),
            "Attempted to compare overridden value Nat with non-overridden value:\n{1}"
        );
        assert_eq!(
            eq(&empty, &seq_one, B).unwrap_err().message(),
            "Attempted to check equality of the set {} with the value:\nSeq({1})"
        );
        assert_eq!(
            eq(&seq_one, &empty, B).unwrap_err().message(),
            "Attempted to compare overridden value Seq({1}) with non-overridden value:\n{}"
        );
    }

    #[test]
    fn interval_hash64_is_o1_and_agrees_with_listed_and_held_sets() {
        let interner = Interner::default();
        let interval = |a: i64, b: i64| Value::Lazy(LazySet::new(Lazy::Interval(a, b)));
        let set_of = |xs: Vec<Value>| Value::set(xs, B, true).unwrap();
        let held_of = |a: i64, b: i64| {
            let mut v = interval(a, b);
            let listed = materialize(&Lazy::Interval(a, b), B).unwrap();
            let Value::Set(xs) = listed else {
                unreachable!()
            };
            v = Value::Lazy(LazySet::new(Lazy::Held(xs, v)));
            v
        };

        // small interval matches listed and held sets top-level and inside containers
        let i13 = interval(1, 3);
        let s13 = set_of(vec![Value::Int(1), Value::Int(2), Value::Int(3)]);
        let h13 = held_of(1, 3);
        assert_eq!(i13, s13);
        assert_eq!(i13, h13);
        assert_eq!(i13.hash64(), s13.hash64());
        assert_eq!(i13.hash64(), h13.hash64());

        // nested inside set, sequence, function, and record
        let wrap_set_i = set_of(vec![i13.clone()]);
        let wrap_set_s = set_of(vec![s13.clone()]);
        assert_eq!(wrap_set_i, wrap_set_s);
        assert_eq!(wrap_set_i.hash64(), wrap_set_s.hash64());

        let wrap_seq_i = Value::seq(vec![i13.clone()], B).unwrap();
        let wrap_seq_s = Value::seq(vec![s13.clone()], B).unwrap();
        assert_eq!(wrap_seq_i, wrap_seq_s);
        assert_eq!(wrap_seq_i.hash64(), wrap_seq_s.hash64());

        let wrap_fun_i = Value::fun(vec![(i13.clone(), Value::Int(9))], Dom::Listed, B).unwrap();
        let wrap_fun_s = Value::fun(vec![(s13.clone(), Value::Int(9))], Dom::Listed, B).unwrap();
        assert_eq!(wrap_fun_i, wrap_fun_s);
        assert_eq!(wrap_fun_i.hash64(), wrap_fun_s.hash64());

        let wrap_rec_i = Value::rec(vec![(interner.atom("k"), i13.clone())], B).unwrap();
        let wrap_rec_s = Value::rec(vec![(interner.atom("k"), s13.clone())], B).unwrap();
        assert_eq!(wrap_rec_i, wrap_rec_s);
        assert_eq!(wrap_rec_i.hash64(), wrap_rec_s.hash64());

        // empty intervals match `{}` and empty held set
        let empty = Value::empty_set();
        let empty_held = held_of(5, 1);
        for (a, b) in [(5, 1), (0, -1), (i64::MAX, i64::MIN)] {
            let e = interval(a, b);
            assert_eq!(e, empty);
            assert_eq!(e.hash64(), empty.hash64());
            assert_eq!(e.hash64(), empty_held.hash64());
        }

        // singleton interval matches singleton listed and held sets
        let i7 = interval(7, 7);
        let s7 = set_of(vec![Value::Int(7)]);
        let h7 = held_of(7, 7);
        assert_eq!(i7, s7);
        assert_eq!(i7.hash64(), s7.hash64());
        assert_eq!(i7.hash64(), h7.hash64());

        // non-contiguous sets do not match intervals
        let gappy = set_of(vec![Value::Int(1), Value::Int(3)]);
        assert_ne!(gappy, i13);
        assert_ne!(gappy.hash64(), i13.hash64());

        let mixed = Value::enumeration(
            vec![Value::Int(1), Value::Str(interner.atom("a")), Value::Int(3)],
            B,
        )
        .unwrap();
        assert_ne!(mixed, i13);
        assert_ne!(mixed.hash64(), i13.hash64());

        // huge intervals hash in O(1) without hanging and stay distinct
        let huge_i32 = interval(0, i64::from(i32::MAX));
        let full_i64 = interval(i64::MIN, i64::MAX);
        let almost_full = interval(i64::MIN + 1, i64::MAX);
        assert_ne!(huge_i32.hash64(), full_i64.hash64());
        assert_ne!(full_i64.hash64(), almost_full.hash64());
        assert_ne!(full_i64, empty);
        assert_ne!(full_i64, s13);
    }

    #[test]
    fn a_set_operation_cannot_skip_its_inputs_read_ahead() {
        let lazy = |set| Value::Lazy(LazySet::new(set));
        let one = Value::enumeration(vec![Value::Int(1)], B).unwrap();
        let fails_second = lazy(Lazy::FailedFilter(
            Value::set(vec![Value::Int(1), Value::Int(2)], B, false).unwrap(),
            B.items(vec![Value::Int(1)]).unwrap(),
            FilterFailure::new(TlcError::Eval("second member".into())),
        ));
        let product = lazy(Lazy::Product(vec![one.clone(), fails_second.clone()]));
        for set in [
            Lazy::Cap(product.clone(), Value::empty_set()),
            Lazy::Diff(product.clone(), Value::empty_set()),
            Lazy::Union(product),
        ] {
            let set = lazy(set);
            assert!(matches!(tlc_is_empty(&set, B), Err(Fault::MaybeEval(_))));
            assert!(matches!(
                first_element_of(&set, B),
                Err(Fault::MaybeEval(_))
            ));
        }

        let repeats = lazy(Lazy::cup(one.clone(), one.clone()));
        let settled = lazy(Lazy::Product(vec![one, repeats]));
        let pair = Value::seq(vec![Value::Int(1), Value::Int(1)], B).unwrap();
        let cap = lazy(Lazy::Cap(settled.clone(), Value::empty_set()));
        assert_eq!(tlc_is_empty(&cap, B), Ok(true));
        assert_eq!(first_element_of(&cap, B), Ok(None));
        let diff = lazy(Lazy::Diff(settled, Value::empty_set()));
        assert_eq!(tlc_is_empty(&diff, B), Ok(false));
        assert_eq!(first_element_of(&diff, B), Ok(Some(pair)));

        // a last factor with a second member keeps the read-ahead off the first factor, but
        // only a walk that stops at the first member stays clear of it
        let two = Value::set(vec![Value::Int(1), Value::Int(2)], B, false).unwrap();
        let shielded = lazy(Lazy::Product(vec![fails_second.clone(), two.clone()]));
        let reached = lazy(Lazy::Product(vec![two, fails_second]));
        let cup = |set: &Value| lazy(Lazy::cup(set.clone(), Value::empty_set()));
        let diff = |set: Value| lazy(Lazy::Diff(set, Value::empty_set()));
        assert_eq!(tlc_is_empty(&cup(&shielded), B), Ok(false));
        for unsettled in [
            cup(&reached),
            diff(shielded.clone()),
            diff(reached),
            diff(cup(&shielded)),
        ] {
            assert!(matches!(
                tlc_is_empty(&unsettled, B),
                Err(Fault::MaybeEval(_))
            ));
        }

        // TLC steps the last factor to a member that no sort can place beside the first
        let interner = Interner::default();
        let mixed = lazy(Lazy::cup(
            Value::enumeration(vec![Value::Int(1)], B).unwrap(),
            Value::enumeration(vec![Value::Str(interner.atom("a"))], B).unwrap(),
        ));
        assert!(matches!(
            tlc_is_empty(&diff(lazy(Lazy::Product(vec![mixed]))), B),
            Err(Fault::MaybeEval(_))
        ));

        // the constructor of an empty product already normalizes a powerset's mixed base
        let mixed_base =
            Value::enumeration(vec![Value::Int(0), Value::Str(interner.atom("a"))], B).unwrap();
        let fails_to_open = lazy(Lazy::Product(vec![
            lazy(Lazy::cup(
                lazy(Lazy::Subset(mixed_base)),
                Value::empty_set(),
            )),
            Value::empty_set(),
        ]));
        let raised = subseteq(&fails_to_open, &Value::empty_set(), B).unwrap_err();
        assert!(TlcError::of(&raised).is_some(), "{raised:?}");
    }

    #[test]
    fn subset_membership_caches_the_union_in_the_compared_tuple() {
        let zero = Value::Int(0);
        let pair = Value::enumeration(vec![zero.clone(), Value::Int(1)], B).unwrap();
        let singleton = |x| Value::enumeration(vec![x], B).unwrap();
        let lazy = |set| Value::Lazy(LazySet::new(set));
        let union = lazy(Lazy::Union(lazy(Lazy::Subset(pair.clone()))));
        let product = lazy(Lazy::Product(vec![
            singleton(pair),
            singleton(zero.clone()),
        ]));
        let rhs = singleton(Value::seq(vec![union.clone(), zero], B).unwrap());

        // the unsorted literal asks its own tuple for equality. UnionValue.equals
        // converts the receiver, so subsequent walks see two distinct members
        assert_eq!(union_outer_members(&union, B).unwrap().len(), 4);
        assert_eq!(subseteq(&product, &rhs, B), Ok(true));
        assert_eq!(union_outer_members(&union, B).unwrap().len(), 2);
    }

    #[test]
    fn tlc_is_empty_opens_both_cup_enumerators_and_short_circuits_left() {
        let interner = Interner::default();
        let a = Value::Str(interner.atom("a"));
        let mixed = Value::enumeration(vec![Value::Int(0), a.clone()], B).unwrap();
        let sub_mixed = Value::Lazy(LazySet::new(Lazy::Subset(mixed)));
        let sub_zero = Value::Lazy(LazySet::new(Lazy::Subset(
            Value::set(vec![Value::Int(0)], B, false).unwrap(),
        )));
        let sub_a = Value::Lazy(LazySet::new(Lazy::Subset(
            Value::set(vec![a], B, false).unwrap(),
        )));
        let sub_empty = Value::Lazy(LazySet::new(Lazy::Subset(Value::empty_set())));
        let single = Value::set(
            vec![Value::set(vec![Value::Int(1)], B, false).unwrap()],
            B,
            false,
        )
        .unwrap();
        let nat = Value::Lazy(LazySet::new(Lazy::Nat));

        let is_eval_fault = |r: R<bool>| matches!(r, Err(Fault::Eval(_) | Fault::Sourced(_)));

        // opening both sides of `SetCupValue$Enumerator` forces `SubsetValue$Enumerator.<init>`
        // on `SUBSET {0, "a"}` regardless of which side it sits on
        let cup_left_bad = Value::Lazy(LazySet::new(Lazy::cup(sub_mixed.clone(), single.clone())));
        assert!(is_eval_fault(tlc_is_empty(&cup_left_bad, B)));
        let cup_right_bad = Value::Lazy(LazySet::new(Lazy::cup(single.clone(), sub_mixed.clone())));
        assert!(is_eval_fault(tlc_is_empty(&cup_right_bad, B)));

        // right-hand `SetDiffValue` initializes only its left operand (`SUBSET {0}`), then
        // `nextElement()` short-circuits on `{{1}}` without stepping the diff
        let bad_diff = Value::Lazy(LazySet::new(Lazy::Diff(sub_zero.clone(), sub_a.clone())));
        let cup_ok = Value::Lazy(LazySet::new(Lazy::cup(single.clone(), bad_diff.clone())));
        assert!(!tlc_is_empty(&cup_ok, B).unwrap());

        // when the diff sits on the left, `nextElement()` advances it and compares `0` with `"a"`
        let cup_diff_left = Value::Lazy(LazySet::new(Lazy::cup(bad_diff, sub_zero)));
        assert!(is_eval_fault(tlc_is_empty(&cup_diff_left, B)));

        // empty `SetOfFcnsValue` returns `EMPTY_ENUMERATION` before touching `Nat`
        let empty_funset = Value::Lazy(LazySet::new(Lazy::FunSet(nat.clone(), Value::empty_set())));
        let cup_empty_funset = Value::Lazy(LazySet::new(Lazy::cup(single, empty_funset)));
        assert!(!tlc_is_empty(&cup_empty_funset, B).unwrap());

        // `SetCapValue.isEmpty()` walks the left enumerable operand; `{}` is a subset of `{0, "a"}`
        let cap_ok = Value::Lazy(LazySet::new(Lazy::Cap(
            sub_empty.clone(),
            sub_mixed.clone(),
        )));
        assert!(!tlc_is_empty(&cap_ok, B).unwrap());
        let cap_bad = Value::Lazy(LazySet::new(Lazy::Cap(sub_mixed.clone(), sub_empty)));
        assert!(is_eval_fault(tlc_is_empty(&cap_bad, B)));

        // `UnionValue.isEmpty()` opens its member's enumerator
        let union_bad = Value::Lazy(LazySet::new(Lazy::Union(
            Value::enumeration(vec![sub_mixed], B).unwrap(),
        )));
        assert!(is_eval_fault(tlc_is_empty(&union_bad, B)));
    }
}
