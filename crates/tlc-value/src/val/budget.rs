//! What evaluating a value may spend, and what a run reports when it spends too much

use crate::list::List;
use crate::memory::Gate;
use crate::order::Order;
use crate::order::OrderLog;
use std::cell::{Cell, RefCell};
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering as AtomicOrdering;
use std::time::Instant;
use warpspec_value::error::Fault;
use warpspec_value::error::R;
use warpspec_value::error::TlcException;
use warpspec_value::kind::DEFAULT_MAX_SET_SIZE;
use warpspec_value::kind::value_vec_limit;

use super::Value;
use super::closure::LazyEval;
use super::items::Items;
use super::lazy::mark_converted;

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
    pub(super) sources: ValueSources,
    /// What the check may hold in memory, which a large value is admitted against
    pub(super) memory: Option<&'a Gate>,
    /// Evaluator callback for opaque lazy functions and filters, present during evaluation
    eval: Option<&'a dyn LazyEval>,
    as_raised: Option<&'a AsRaised>,
}

/// Which value sources can affect the exception TLC reports
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub enum ValueSources {
    /// Ordinary checks account for the diagnostic replay
    #[default]
    Tracked,
    /// A VIEW that reads values the diagnostic pass may have built, but builds none with a source
    Inherited,
    /// FastTool evaluates graph atoms, and a VIEW that reads no such value, without any
    None,
}

impl ValueSources {
    pub fn tracks_expressions(self) -> bool {
        matches!(self, Self::Tracked)
    }

    /// What leaves a receiver whose `handler` runs only where it holds a source
    fn caught(self, fault: Fault, handler: impl FnOnce(Fault) -> Fault) -> Fault {
        match self {
            Self::Tracked => handler(fault),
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

/// The last `EvalException` the handler of a value's source replaced, as it was raised
///
/// TLC gives values a source only in its diagnostic pass, so its ordinary pass meets this
/// exception and not the one the handler made of it
#[derive(Default)]
pub struct AsRaised(RefCell<Option<Fault>>);

impl AsRaised {
    fn replaced(&self, fault: &Fault) {
        if fault.class().tlc_exception() == Some(TlcException::Eval) {
            self.0.replace(Some(fault.clone()));
        }
    }

    pub fn clear(&self) {
        self.0.take();
    }

    /// Whether the error `message` was raised as an `EvalException` that a source replaced
    pub fn was_eval(&self, message: &str) -> bool {
        self.0
            .borrow()
            .as_ref()
            .is_some_and(|fault| fault.message() == message)
    }
}

#[derive(Clone, Copy)]
enum Comparison {
    Tlc,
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
            sources: ValueSources::Tracked,
            cutoff: None,
            ticks: None,
            expired: None,
            max_set_size: DEFAULT_MAX_SET_SIZE,
            memory: None,
            order_log: None,
            immutable_order: false,
            eval: None,
            as_raised: None,
        }
    }

    /// Render values without imposing a narrower limit than the stored integers
    pub(super) const DIAGNOSTIC: Self = Self::outside_eval(warpspec_sema::IntegerPolicy::Math);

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
    pub(super) fn pure_check(self) -> Self {
        Self {
            comparison: Comparison::Storage,
            order_log: None,
            immutable_order: true,
            eval: None,
            ..self
        }
    }

    /// Whether a comparison under this budget is one TLC makes, so what it sorts or lists is
    /// kept for every alias of the value
    pub(super) fn publishes_listings(self) -> bool {
        matches!(self.comparison, Comparison::Tlc)
    }

    pub(super) fn compare_function(self, v: &Value) -> R<()> {
        match self.comparison {
            Comparison::Tlc => v.normalize_order_in(self),
            Comparison::Storage => v.sort_fault().map_or(Ok(()), |f| Err(f.to_fault())),
        }
    }

    pub(super) fn convert(self, v: &Value) {
        if self.publishes_listings() {
            mark_converted(v);
        }
    }

    /// Attaches an evaluator callback for opaque lazy functions and filters
    pub fn with_eval(mut self, eval: &'a dyn LazyEval) -> Self {
        self.eval = Some(eval);
        self
    }

    /// Keeps in `as_raised` the exceptions that value sources replace
    pub fn with_as_raised(mut self, as_raised: &'a AsRaised) -> Self {
        self.as_raised = Some(as_raised);
        self
    }

    /// Use the current tool's sources without changing values shared with replay
    pub fn with_sources(mut self, sources: ValueSources) -> Self {
        self.sources = sources;
        self
    }

    /// Apply a value's exception handler only when TLC can attach a source
    pub fn on_source(self, handler: impl FnOnce(Fault) -> Fault) -> impl FnOnce(Fault) -> Fault {
        move |fault| self.caught(fault, handler)
    }

    /// What `handler` makes of `fault` where it leaves a value TLC can give a source
    pub fn caught(self, fault: Fault, handler: impl FnOnce(Fault) -> Fault) -> Fault {
        if self.sources.tracks_expressions()
            && let Some(as_raised) = self.as_raised
        {
            as_raised.replaced(&fault);
        }
        self.sources.caught(fault, handler)
    }

    /// The evaluator callback, or `Unsupported` outside evaluation
    pub fn lazy_eval(&self) -> R<&'a dyn LazyEval> {
        self.eval.ok_or_else(|| {
            Fault::unsupported("evaluating an opaque lazy value outside the interpreter")
        })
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
