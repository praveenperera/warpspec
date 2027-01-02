//! Trace values across evaluation boundaries, including cycles through LET memos

use crate::diagnostic::ValueSource;
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::eval::context::{SnapCtx, SnapSt};
use crate::eval::env::{Binding, Closure, Env};
use crate::eval::lazy::FunctionObject;
use crate::eval::memo::{Cached, CachedEnv, Memo};
use crate::eval::registers::CacheKey;
use crate::eval::state_memo::StateResult;
use crate::live::{Plan, Reader};
use crate::memory::{BudgetedTable, BudgetedVec, Gate};
use crate::startup::ResolvedChecks;
use crate::value::{Budget, Items, Lazy, LazyFilterId, LazyFunId, Origin, Value};
use std::ops::{Index, IndexMut};
use std::rc::Rc;
use warpspec_sema::hir::{Expr, ExprId};

use crate::eval::context::{Ctx, St};

/// The closures a worker may hold before its next batch collects
const WORKER_CLOSURES: usize = 256;

/// The closures a serial search makes before it first collects
const SEARCH_CLOSURES: usize = 256;

#[derive(Clone)]
pub(crate) struct Closures<T> {
    slots: BudgetedVec<Option<T>>,
    next: usize,
    /// How many slots hold a closure
    occupied: usize,
    /// How many of those were made since the last whole collection
    made: usize,
    predicates: Vec<ExprId>,
    scoped: bool,
}

impl<T> Default for Closures<T> {
    fn default() -> Self {
        Self {
            slots: BudgetedVec::new(),
            next: 0,
            occupied: 0,
            made: 0,
            predicates: Vec::new(),
            scoped: false,
        }
    }
}

impl<T> Closures<T> {
    pub(super) fn insert<I>(&mut self, entry: T, id: fn(u32) -> I, gate: &Gate) -> R<I> {
        while self.next < self.len() && self.slots[self.next].is_some() {
            self.next += 1;
        }
        let index =
            u32::try_from(self.next).map_err(|_| Fault::unsupported("too many lazy closures"))?;
        if self.next == self.len() {
            self.slots
                .push(Some(entry), Some(gate), || "lazy closure arena".into())?;
        } else {
            self.slots[self.next] = Some(entry);
        }
        self.next += 1;
        self.occupied += 1;
        self.made += 1;
        Ok(id(index))
    }

    fn sweep(&mut self, live: &[bool]) {
        self.occupied -= self.free(0, live);
        self.made = 0;
        self.next = 0;
    }

    /// Opens a scope whose closures all land past the slots held now, which a suspended action
    /// walk may reference
    fn open_scope(&mut self) -> Scope {
        let scope = Scope {
            start: self.len(),
            resume: self.next,
        };
        self.next = scope.start;
        scope
    }

    /// Frees what `scope` made and `live` leaves out
    fn sweep_scope(&mut self, scope: Scope, live: &[bool]) {
        let freed = self.free(scope.start, live);
        self.occupied -= freed;
        self.made -= freed;
    }

    /// Ends `scope`, so the next closure takes an empty slot from before it
    fn close_scope(&mut self, scope: Scope) {
        self.next = scope.resume;
    }

    /// Empties the slots from `start` on that `live` leaves out, and says how many held a
    /// closure
    fn free(&mut self, start: usize, live: &[bool]) -> usize {
        let dead = self.slots[start..].iter().zip(&live[start..]);
        let freed = dead
            .filter(|(slot, keep)| slot.is_some() && !**keep)
            .count();
        let end = live[start..]
            .iter()
            .rposition(|keep| *keep)
            .map_or(start, |last| start + last + 1);
        drop(self.slots.drain(end..));
        for (slot, keep) in self.slots[start..].iter_mut().zip(&live[start..end]) {
            if !keep {
                *slot = None;
            }
        }
        freed
    }

    /// How many slots the arena has, empty ones included
    pub(crate) fn len(&self) -> usize {
        self.slots.len()
    }
}

impl<T> Index<usize> for Closures<T> {
    type Output = T;

    fn index(&self, index: usize) -> &T {
        self.slots[index].as_ref().expect("live closure handle")
    }
}

impl<T> IndexMut<usize> for Closures<T> {
    fn index_mut(&mut self, index: usize) -> &mut T {
        self.slots[index].as_mut().expect("live closure handle")
    }
}

/// Where a predicate's closures start in an arena, and where the search for an empty slot
/// stood before it
#[derive(Clone, Copy)]
struct Scope {
    start: usize,
    resume: usize,
}

/// A closure a value holds by its place in an arena
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Handle {
    Function(LazyFunId),
    Filter(LazyFilterId),
}

/// What keeps closures between two evaluations besides the machine itself. A collection frees
/// every closure neither these nor the machine reach, so each caller says what it holds
#[derive(Clone, Copy)]
pub(crate) struct ClosureRoots<'a, 'p> {
    /// States kept as values
    pub(crate) states: &'a [Vec<Value>],
    /// The scopes the checks captured
    pub(crate) checks: &'a ResolvedChecks<'p>,
    pub(crate) temporal: TemporalRoots<'a, 'p>,
}

/// The temporal atoms evaluated on a machine. Each has scopes of its own, whose memos keep
/// closures from one evaluation to the next
#[derive(Clone, Copy)]
pub(crate) enum TemporalRoots<'a, 'p> {
    /// This machine evaluates none
    Unread,
    Plan(&'a Plan<'p>),
    Reader(&'a Reader<'p>),
}

impl<'p> TemporalRoots<'_, 'p> {
    fn mark(self, live: &mut Reachable<'_>) -> R<()> {
        match self {
            Self::Unread => Ok(()),
            Self::Plan(plan) => plan.scopes().try_for_each(|env| live.env(env)),
            Self::Reader(reader) => reader.scopes().try_for_each(|env| live.env(env)),
        }
    }
}

/// A worker between two batches: what it found is on the wire, so only its [`ClosureRoots`]
/// and its machine hold closures
#[must_use]
pub(crate) struct CompletedBatch(());

/// A worker in a batch, where a successor it is building may hold a closure no root reaches
#[must_use]
pub(crate) struct OpenBatch(());

impl CompletedBatch {
    /// The boundary before a worker's first batch, once its plan is installed
    pub(crate) fn before_any() -> Self {
        Self(())
    }
}

impl OpenBatch {
    /// Ends the batch, whose results, whole, cancelled or failed, are now bytes
    pub(crate) fn complete(self) -> CompletedBatch {
        CompletedBatch(())
    }
}

/// The values a search keeps for one state
pub(crate) trait KeptValues {
    fn kept_values(&self, id: usize) -> impl Iterator<Item = &Value>;
}

/// The closures a serial search holds between two rows, collected as it makes more, so what one
/// row costs never grows with the rows before it
pub(crate) struct SearchClosures {
    /// The slots before these were filled before the search, and callers it cannot see may
    /// hold them
    functions: usize,
    filters: usize,
    /// How many kept states were searched for closures
    scanned: usize,
    /// Those of them that hold one
    holders: BudgetedVec<u32>,
    /// The closures to make before the next collection: as many as the values the last one
    /// walked, so collections cost each closure a constant
    due: usize,
}

impl SearchClosures {
    pub(crate) fn of(m: &Machine<'_>) -> Self {
        Self {
            functions: m.lazy.funs.borrow().len(),
            filters: m.lazy.filters.borrow().len(),
            scanned: 0,
            holders: BudgetedVec::new(),
            due: SEARCH_CLOSURES,
        }
    }

    /// Frees the closures nothing reaches once enough were made. The caller is between two
    /// rows, with no successor pending, and `kept` holds the first `len` states it kept
    pub(crate) fn collect<'p>(
        &mut self,
        m: &Machine<'p>,
        kept: &impl KeptValues,
        len: usize,
        checks: &ResolvedChecks<'p>,
        temporal: TemporalRoots<'_, 'p>,
    ) -> R<()> {
        let made = m.lazy.funs.borrow().made + m.lazy.filters.borrow().made;
        if made < self.due {
            return Ok(());
        }
        let mut live = m.closure_walk(false)?;
        for id in self.scanned..len {
            live.shared = Visited::default();
            live.met = false;
            live.values(kept.kept_values(id))?;
            if live.met {
                self.holders.push(id as u32, Some(&m.limits.memory), || {
                    "the states holding closures".into()
                })?;
            }
        }
        let scanned = live.walked;
        self.scanned = len;
        for &id in self.holders.iter() {
            live.values(kept.kept_values(id as usize))?;
        }
        live.earlier(&m.lazy.funs.borrow(), self.functions, |i| {
            Handle::Function(LazyFunId(i))
        });
        live.earlier(&m.lazy.filters.borrow(), self.filters, |i| {
            Handle::Filter(LazyFilterId(i))
        });
        m.sweep_unreached(&mut live, checks, temporal)?;
        self.due = SEARCH_CLOSURES.max(live.walked - scanned);
        Ok(())
    }
}

/// The allocations a walk has met, by address, admitted against the check's memory
#[derive(Default)]
struct Visited(BudgetedTable<usize>);

impl Visited {
    /// Allocations are aligned, so the low bits of an address carry nothing: fold the high
    /// bits of the product down, where the table picks its bucket
    fn hash(addr: &usize) -> u64 {
        let h = (*addr as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15);
        h ^ (h >> 32)
    }

    /// Whether `ptr`'s allocation is met for the first time
    fn first<T>(&mut self, ptr: *const T, gate: &Gate) -> R<bool> {
        let addr = ptr.addr();
        let h = Self::hash(&addr);
        if self.0.find(h, |&seen| seen == addr).is_some() {
            return Ok(false);
        }
        self.0.reserve(1, Self::hash, Some(gate), || {
            "the values live lazy closures reach".into()
        })?;
        self.0.insert_unique(h, addr, Self::hash);
        Ok(true)
    }
}

/// The closures reachable from a trace boundary's roots. Values share their entries and lazy
/// sets, so a value nested `n` deep can reference `2^n` paths to one allocation: each shared
/// allocation and frame is walked once, and every step counts against the time limit
struct Reachable<'b> {
    clear_sources: bool,
    functions: Vec<bool>,
    filters: Vec<bool>,
    pending: BudgetedVec<Handle>,
    /// The frames already walked
    frames: Visited,
    /// The entries and lazy sets already walked
    shared: Visited,
    /// Whether a closure was met since this was last cleared
    met: bool,
    /// How many values and frames the walk looked at
    walked: usize,
    budget: Budget<'b>,
    gate: &'b Gate,
}

impl Reachable<'_> {
    /// Marks every closure `arena` holds before slot `end`
    fn earlier<T>(&mut self, arena: &Closures<T>, end: usize, handle: fn(u32) -> Handle) {
        for (i, entry) in arena.slots.iter().take(end).enumerate() {
            if entry.is_some() {
                self.mark(handle(i as u32));
            }
        }
    }

    fn values<'a>(&mut self, values: impl IntoIterator<Item = &'a Value>) -> R<()> {
        for v in values {
            self.value(v)?;
        }
        Ok(())
    }

    /// Whether `ptr`'s allocation is met for the first time in this walk. Every root stays
    /// borrowed and nothing is freed until the walk ends, so no address is reused
    fn first_visit<T>(&mut self, ptr: *const T) -> R<bool> {
        self.shared.first(ptr, self.gate)
    }

    /// Whether `xs` holds entries not walked yet. Empty entries are shared by every empty
    /// value and hold nothing to walk
    fn first_items<T>(&mut self, xs: &Items<T>) -> R<bool> {
        Ok(!xs.is_empty() && self.first_visit(xs.stored().as_ptr())?)
    }

    fn value(&mut self, v: &Value) -> R<()> {
        self.budget.tick()?;
        self.walked += 1;
        match v {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => Ok(()),
            Value::Misread(m) => self.values(m.readings()),
            Value::LazyFun(id) => {
                self.mark(Handle::Function(*id));
                Ok(())
            }
            Value::Seq(xs, _) | Value::Set(xs) => {
                if self.first_items(xs)? {
                    self.values(xs.stored().iter())?;
                }
                Ok(())
            }
            Value::Rec(fs, _) => {
                if self.first_items(fs)? {
                    self.values(fs.stored().iter().map(|(_, v)| v))?;
                }
                Ok(())
            }
            Value::Fun(kv, _) => {
                if self.first_items(kv)? {
                    for (k, v) in kv.stored() {
                        self.value(k)?;
                        self.value(v)?;
                    }
                }
                Ok(())
            }
            Value::Lazy(l) => {
                if self.first_visit(std::ptr::from_ref(&**l))? {
                    if self.clear_sources {
                        l.clear_source();
                    }
                    self.set(l)?;
                }
                Ok(())
            }
        }
    }

    fn set(&mut self, l: &Lazy) -> R<()> {
        match l {
            Lazy::Filter(id) => {
                self.mark(Handle::Filter(*id));
                Ok(())
            }
            Lazy::Any | Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => Ok(()),
            Lazy::Perms(s) | Lazy::Subset(s) | Lazy::Seq(s) | Lazy::Union(s) => self.value(s),
            Lazy::Cup(a, b, _) | Lazy::FunSet(a, b) | Lazy::Cap(a, b) | Lazy::Diff(a, b) => {
                self.values([a, b])
            }
            Lazy::Product(ss) => self.values(ss),
            Lazy::RecSet(fs) => self.values(fs.iter().map(|(_, v)| v)),
            Lazy::Held(xs, base) | Lazy::FailedFilter(base, xs, _) => {
                if let Lazy::FailedFilter(_, _, failure) = l
                    && let Some(id) = failure.filter()
                {
                    self.mark(Handle::Filter(id));
                }
                if self.first_items(xs)? {
                    self.values(xs.iter())?;
                }
                self.value(base)
            }
            Lazy::Unreduced(xs, _, origin) => {
                if self.first_items(xs)? {
                    self.values(xs.iter())?;
                }
                match origin {
                    Origin::Enum => Ok(()),
                    Origin::Filter(s, _) => self.value(s),
                    Origin::Cap(a, b) | Origin::Diff(a, b) => self.values([a, b]),
                }
            }
        }
    }

    fn mark(&mut self, handle: Handle) {
        self.met = true;
        let marked = match handle {
            Handle::Function(id) => &mut self.functions[id.0 as usize],
            Handle::Filter(id) => &mut self.filters[id.0 as usize],
        };
        if !*marked {
            *marked = true;
            self.pending.push_within_capacity(handle);
        }
    }

    fn context(&mut self, cx: &SnapCtx) -> R<()> {
        for st in [&cx.cur, &cx.next] {
            match st {
                SnapSt::None => {}
                SnapSt::Full(xs) => self.values(xs.iter())?,
                SnapSt::Partial(xs) => self.values(xs.iter().flatten())?,
            }
        }
        Ok(())
    }

    fn memo(&mut self, memo: &Memo<'_>) -> R<()> {
        if let Some(kept) = memo.0.borrow().as_ref() {
            self.values(kept.seen.iter().flatten())?;
            match &kept.value {
                Cached::Val(v, source) => {
                    self.value(v)?;
                    if let ValueSource::Closure(handle) = source {
                        self.mark(*handle);
                    }
                }
                Cached::Built(v) => self.value(v)?,
                Cached::Lambda {
                    sets, env, object, ..
                } => {
                    self.values(sets)?;
                    if let FunctionObject::Made { value, .. } = object {
                        self.values(value.get())?;
                    }
                    if let CachedEnv::Env(e) = env {
                        self.env(e)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn env(&mut self, env: &Env<'_>) -> R<()> {
        let mut current = env;
        while let Some(frame) = current {
            if !self.frames.first(Rc::as_ptr(frame), self.gate)? {
                break;
            }
            self.budget.tick()?;
            self.walked += 1;
            if let Some(activation) = &frame.activation {
                self.values(&activation.sets)?;
            }
            for slot in &frame.slots {
                match slot {
                    Binding::Val(v, _) => self.value(v)?,
                    Binding::Arg(_, e, memo) => {
                        self.env(e)?;
                        self.memo(memo)?;
                    }
                    Binding::Let(_, _, memo) => self.memo(memo)?,
                    Binding::Thunk(_, e) | Binding::Op(Closure::Lambda(_, e)) => self.env(e)?,
                    Binding::Op(Closure::Let(_, f)) => self.env(&Some(f.clone()))?,
                    Binding::Op(Closure::Global(_) | Closure::Undefined) => {}
                }
            }
            current = &frame.next;
        }
        Ok(())
    }
}

impl<'p> Machine<'p> {
    /// FastTool already built these values before TLC replays the action.
    /// Only follow the stored root, including sets captured by its closures
    pub(crate) fn clear_sources(&self, v: &Value) -> R<()> {
        if !v.has_model() {
            return Ok(());
        }
        if !v.has_opaque_lazy() {
            crate::value::clear_inline_sources(v);
            return Ok(());
        }
        let mut live = self.closure_walk(true)?;
        live.value(v)?;
        self.follow_closures(&mut live)
    }

    fn closure_walk(&self, clear_sources: bool) -> R<Reachable<'_>> {
        let functions = self.lazy.funs.borrow().len();
        let filters = self.lazy.filters.borrow().len();
        Ok(Reachable {
            clear_sources,
            pending: BudgetedVec::with_capacity(
                functions + filters,
                Some(&self.limits.memory),
                || "live lazy closures".into(),
            )?,
            functions: vec![false; functions],
            filters: vec![false; filters],
            frames: Visited::default(),
            shared: Visited::default(),
            met: false,
            walked: 0,
            budget: self.budget(),
            gate: &self.limits.memory,
        })
    }

    /// Startup values survive the diagnostic re-evaluation, including functions
    /// reached through a container or another closure.
    pub(super) fn startup_holds_function(&self, id: LazyFunId) -> R<bool> {
        let mut live = self.closure_walk(false)?;
        for op in &self.prog.caches {
            live.values(op.memo.borrow().value())?;
            live.values(op.rec_dom.borrow().value().into_iter().flatten())?;
        }
        self.follow_closures(&mut live)?;
        Ok(live.functions[id.0 as usize])
    }

    /// Opens a worker's next batch, collecting first where the worker holds enough closures
    /// and made one since it last collected. The batch is open even where a limit cut the
    /// collection short, which frees nothing
    pub(crate) fn open_batch(
        &self,
        CompletedBatch(()): CompletedBatch,
        roots: ClosureRoots<'_, 'p>,
    ) -> (OpenBatch, R<()>) {
        let (occupied, made) = {
            let (funs, filters) = (self.lazy.funs.borrow(), self.lazy.filters.borrow());
            (funs.occupied + filters.occupied, funs.made + filters.made)
        };
        let collected = if occupied < WORKER_CLOSURES || made == 0 {
            Ok(())
        } else {
            self.reclaim_closures(roots)
        };
        (OpenBatch(()), collected)
    }

    /// Frees the closures nothing reaches. The caller is at a boundary with no evaluation in
    /// progress and no pending successor
    pub(crate) fn reclaim_closures(&self, roots: ClosureRoots<'_, 'p>) -> R<()> {
        let ClosureRoots {
            states,
            checks,
            temporal,
        } = roots;
        if self.lazy.funs.borrow().len() + self.lazy.filters.borrow().len() == 0 {
            return Ok(());
        }
        let mut live = self.closure_walk(false)?;
        live.values(states.iter().flatten())?;
        self.sweep_unreached(&mut live, checks, temporal)
    }

    /// Frees every closure neither what `live` has walked, the checks nor the machine reach
    fn sweep_unreached(
        &self,
        live: &mut Reachable<'_>,
        checks: &ResolvedChecks<'p>,
        temporal: TemporalRoots<'_, 'p>,
    ) -> R<()> {
        // property quantifiers and LET bindings are resolved once for all traces
        for prop in checks
            .invariants
            .iter()
            .chain(&checks.init_props)
            .chain(&checks.action_props)
        {
            live.env(&prop.env)?;
        }
        for prop in &checks.temporal {
            live.env(&prop.env)?;
        }
        temporal.mark(live)?;
        self.evaluator_roots(live)?;
        self.follow_closures(live)?;
        self.lazy.funs.borrow_mut().sweep(&live.functions);
        self.lazy.filters.borrow_mut().sweep(&live.filters);
        self.collect_memo_cycles();
        Ok(())
    }

    fn evaluator_roots(&self, live: &mut Reachable<'_>) -> R<()> {
        live.values(self.prog.consts.iter())?;
        if let Some(actions) = self.actions.get() {
            for action in actions {
                live.env(action.predicate().1)?;
            }
        }
        live.values(self.registers.values.borrow().values())?;
        live.values(self.registers.post_named.borrow().values())?;
        if let Some(regs) = self.registers.after_init.borrow().as_ref() {
            live.values(regs.values())?;
        }
        for (key, v) in self.tlc_cache.values.borrow().iter() {
            match key {
                CacheKey::Closure(_, closure) => live.values([closure, v])?,
                CacheKey::Eval(_) => live.value(v)?,
            }
        }
        live.values(self.seen_states.borrow().iter().flatten())?;
        live.values(self.search.trace_prefix.borrow().iter().flatten())?;
        for (set, _) in self.startup.shared_cups.borrow().iter() {
            live.set(set)?;
        }
        for op in &self.prog.caches {
            live.values(op.memo.borrow().value())?;
            live.values(op.rec_dom.borrow().value().into_iter().flatten())?;
            if let Some(memo) = &op.subst {
                for cell in &memo.0 {
                    if let Some(kept) = cell.borrow().as_ref() {
                        live.values(kept.seen.iter().flatten())?;
                        live.value(&kept.value)?;
                    }
                }
            }
            if let Some(memo) = &op.state_memo
                && let Some((key, members)) = memo.walk.borrow().as_ref()
            {
                live.values(key.vars.iter().chain(members.iter()))?;
            }
            if let Some(memo) = &op.state_memo
                && let Some((key, v)) = memo.last.borrow().as_ref()
            {
                live.values(&key.vars)?;
                match v {
                    StateResult::Value(v) => live.value(v)?,
                    StateResult::Filter(xs, _) => live.values(xs.iter())?,
                    StateResult::Powerset { domain, passed } => {
                        live.values(domain.iter().chain(passed.iter()))?
                    }
                }
            }
        }
        Ok(())
    }

    /// A predicate may run inside a suspended action enumeration. At its return only
    /// the new slots are candidates for collection. Old slots are roots because the
    /// enumeration, the graph and other callers can still hold their handles.
    pub(crate) fn scope_predicate_closures(&self, props: &ResolvedChecks<'p>) {
        self.lazy.funs.borrow_mut().predicates = props
            .invariants
            .iter()
            .chain(&props.init_props)
            .chain(&props.action_props)
            .map(|prop| prop.expr.id())
            .collect();
    }

    pub(super) fn starts_closure_scope(&self, expr: &Expr) -> bool {
        self.lazy
            .funs
            .try_borrow_mut()
            .is_ok_and(|arena| !arena.scoped && arena.predicates.contains(&expr.id()))
            && !self.in_diagnostic()
            && self.lazy.filters.try_borrow_mut().is_ok()
    }

    pub(super) fn scoped_predicate(
        &self,
        env: &Env<'p>,
        cx: &Ctx<'_>,
        eval: impl FnOnce() -> R<Value>,
    ) -> R<Value> {
        let functions = {
            let mut arena = self.lazy.funs.borrow_mut();
            arena.scoped = true;
            arena.open_scope()
        };
        let filters = self.lazy.filters.borrow_mut().open_scope();
        let result = eval();
        self.lazy.funs.borrow_mut().scoped = false;
        let swept = match &result {
            Ok(v) => self.sweep_predicate(env, cx, v, functions, filters),
            Err(_) => Ok(()),
        };
        self.lazy.funs.borrow_mut().close_scope(functions);
        self.lazy.filters.borrow_mut().close_scope(filters);
        swept?;
        self.collect_memo_cycles();
        result
    }

    /// Frees what a predicate's evaluation to `result` made and left nothing holding
    fn sweep_predicate(
        &self,
        env: &Env<'p>,
        cx: &Ctx<'_>,
        result: &Value,
        functions: Scope,
        filters: Scope,
    ) -> R<()> {
        if self.lazy.funs.borrow().len() == functions.start
            && self.lazy.filters.borrow().len() == filters.start
        {
            return Ok(());
        }
        let mut live = self.closure_walk(false)?;
        live.env(env)?;
        for state in [cx.cur, cx.next] {
            match state {
                St::None => {}
                St::Full(values) => live.values(values)?,
                St::Partial(values) => live.values(values.iter().flatten())?,
            }
        }
        live.value(result)?;
        self.evaluator_roots(&mut live)?;
        live.earlier(&self.lazy.funs.borrow(), functions.start, |i| {
            Handle::Function(LazyFunId(i))
        });
        live.earlier(&self.lazy.filters.borrow(), filters.start, |i| {
            Handle::Filter(LazyFilterId(i))
        });
        self.follow_closures(&mut live)?;
        self.lazy
            .funs
            .borrow_mut()
            .sweep_scope(functions, &live.functions);
        self.lazy
            .filters
            .borrow_mut()
            .sweep_scope(filters, &live.filters);
        Ok(())
    }

    fn follow_closures(&self, live: &mut Reachable<'_>) -> R<()> {
        let funs = self.lazy.funs.borrow();
        let filters = self.lazy.filters.borrow();
        while let Some(id) = live.pending.pop() {
            match id {
                Handle::Function(id) => {
                    let function = &funs[id.0 as usize];
                    if let Some(graph) = function.graph() {
                        live.value(graph)?;
                    }
                    let f = function.entry();
                    live.values(&f.sets)?;
                    for update in &f.excepts {
                        live.values(&update.path)?;
                        live.value(&update.value)?;
                    }
                    live.context(&f.ctx)?;
                    live.env(&f.env)?;
                }
                Handle::Filter(id) => {
                    let f = &filters[id.0 as usize];
                    live.value(&f.set)?;
                    live.context(&f.ctx)?;
                    live.env(&f.env)?;
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::diagnostic::Maker;
    use crate::eval::{Ctx, St, stack_for};
    use crate::load::{LoadMode, Options, Program, load};
    use crate::memory::{Gate, MemoryLimit};
    use crate::startup::prepare;
    use crate::value::LazySet;
    use crate::value::{Cutoff, TICKS_PER_CLOCK};
    use std::cell::Cell;
    use std::path::Path;
    use std::time::{Duration, Instant};
    use warpspec_tableau::frontend::AtomKind;

    fn sim_closures() -> Program {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs/SimClosures");
        load(
            &path.with_extension("tla"),
            &path.with_extension("cfg"),
            &Options::default(),
            LoadMode::Simulate { seed: None },
        )
        .unwrap()
    }

    fn prepared<'p>(m: &Machine<'p>) -> ResolvedChecks<'p> {
        prepare(m)
            .unwrap_or_else(|_| panic!("SimClosures starts up"))
            .props
    }

    fn live_slots<T>(closures: &Closures<T>) -> usize {
        closures.slots.iter().filter(|s| s.is_some()).count()
    }

    /// The roots of a machine that evaluates no temporal atom
    fn roots<'a, 'p>(
        states: &'a [Vec<Value>],
        checks: &'a ResolvedChecks<'p>,
    ) -> ClosureRoots<'a, 'p> {
        ClosureRoots {
            states,
            checks,
            temporal: TemporalRoots::Unread,
        }
    }

    /// `<<t, t>>` nested `depth` times around a tuple of every closure handle the machine holds
    fn shared_tower(m: &Machine<'_>, depth: usize) -> Value {
        let funs = (0..m.lazy.funs.borrow().len()).map(|i| Value::LazyFun(LazyFunId(i as u32)));
        let filters = (0..m.lazy.filters.borrow().len())
            .map(|i| Value::Lazy(LazySet::new(Lazy::Filter(LazyFilterId(i as u32)))));
        let leaf = m.budget().items(funs.chain(filters).collect()).unwrap();
        let mut t = Value::tuple(leaf);
        for _ in 0..depth {
            t = Value::tuple(m.budget().items(vec![t.clone(), t]).unwrap());
        }
        t
    }

    #[test]
    fn shared_values_are_walked_once_and_keep_every_closure() {
        let prog = sim_closures();
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            stack_for(None),
        );
        let props = prepared(&m);
        let state = [Value::Int(0)];
        let inv = props.invariants.iter().next().unwrap();
        let holds = m.eval(inv.expr, &inv.env, &Ctx::succ(None, St::Full(&state)));
        assert!(matches!(holds, Ok(Value::Bool(true))));
        let (funs, filters) = (m.lazy.funs.borrow().len(), m.lazy.filters.borrow().len());
        // Prop's quantified function and filter, Saved's, and Inv's own for r and t
        assert_eq!((funs, filters), (4, 3));

        // 2^40 paths reach the leaf, so a walk that follows every path never finishes
        let tower = shared_tower(&m, 40);
        let started = Instant::now();
        m.reclaim_closures(roots(&[vec![tower]], &props)).unwrap();
        assert!(started.elapsed() < Duration::from_secs(2));
        assert_eq!(live_slots(&m.lazy.funs.borrow()), funs);
        assert_eq!(live_slots(&m.lazy.filters.borrow()), filters);

        // without the tower only Prop's and Saved's closures survive
        m.reclaim_closures(roots(&[state.to_vec()], &props))
            .unwrap();
        assert_eq!(live_slots(&m.lazy.funs.borrow()), 2);
        assert_eq!(live_slots(&m.lazy.filters.borrow()), 2);
    }

    /// `SimClosures`' invariant makes two functions and a filter in each evaluation
    const PER_STATE: usize = 3;

    /// Evaluates `Inv` in `batches` batches of `states` states as a worker does, and returns
    /// the closures it held at most, then its slots
    fn judged_in_batches(batches: usize, states: usize) -> (usize, usize) {
        let prog = sim_closures();
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            stack_for(None),
        );
        let props = prepared(&m);
        let inv = props.invariants.iter().next().unwrap();
        let occupied = || m.lazy.funs.borrow().occupied + m.lazy.filters.borrow().occupied;
        let captured = 4;
        let (mut idle, mut most) = (CompletedBatch::before_any(), 0);
        for _ in 0..batches {
            let (batch, collected) = m.open_batch(idle, roots(&[], &props));
            collected.unwrap();
            for x in 0..states as i64 {
                let state = [Value::Int(x)];
                let holds = m.eval(inv.expr, &inv.env, &Ctx::succ(None, St::Full(&state)));
                assert!(matches!(holds, Ok(Value::Bool(true))));
            }
            most = most.max(occupied());
            idle = batch.complete();
        }
        let held = live_slots(&m.lazy.funs.borrow()) + live_slots(&m.lazy.filters.borrow());
        assert_eq!(held, occupied());
        m.reclaim_closures(roots(&[], &props)).unwrap();
        // Prop's quantified function and filter, and Saved's
        assert_eq!(live_slots(&m.lazy.funs.borrow()), 2);
        assert_eq!(live_slots(&m.lazy.filters.borrow()), 2);
        assert_eq!(occupied(), captured);
        let slots = m.lazy.funs.borrow().len() + m.lazy.filters.borrow().len();
        (most, slots)
    }

    #[test]
    fn a_workers_closures_stay_bounded_as_its_batches_double() {
        let states = 4;
        let bound = WORKER_CLOSURES - 1 + states * PER_STATE;
        let mut most = Vec::new();
        for batches in [64, 128, 256, 512, 1024] {
            let (held, slots) = judged_in_batches(batches, states);
            assert!(held <= bound, "{held} closures after {batches} batches");
            assert!(slots <= bound, "{slots} slots after {batches} batches");
            most.push(held);
        }
        // twice the batches hold no more once the threshold is met
        assert!(most.iter().all(|&held| held == most[0]), "{most:?}");
        assert!(most[0] >= WORKER_CLOSURES, "{most:?}");
    }

    #[test]
    fn a_batch_without_new_closures_collects_nothing() {
        let prog = sim_closures();
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            stack_for(None),
        );
        let props = prepared(&m);
        let inv = props.invariants.iter().next().unwrap();
        let state = [Value::Int(0)];
        while m.lazy.funs.borrow().occupied < WORKER_CLOSURES {
            let holds = m.eval(inv.expr, &inv.env, &Ctx::succ(None, St::Full(&state)));
            assert!(matches!(holds, Ok(Value::Bool(true))));
        }
        // every closure stays reachable, so a second collection would only mark them again
        let held = [vec![shared_tower(&m, 0)]];
        m.reclaim_closures(roots(&held, &props)).unwrap();
        let kept = live_slots(&m.lazy.funs.borrow());
        assert!(kept >= WORKER_CLOSURES);
        let (batch, collected) = m.open_batch(CompletedBatch::before_any(), roots(&[], &props));
        collected.unwrap();
        assert_eq!(live_slots(&m.lazy.funs.borrow()), kept);
        let holds = m.eval(inv.expr, &inv.env, &Ctx::succ(None, St::Full(&state)));
        assert!(matches!(holds, Ok(Value::Bool(true))));
        let (batch, collected) = m.open_batch(batch.complete(), roots(&[], &props));
        collected.unwrap();
        assert_eq!(live_slots(&m.lazy.funs.borrow()), 2);
        let _ = batch.complete();
    }

    #[test]
    fn a_handle_outlives_only_the_collections_that_root_it() {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs/AtomClosures");
        let prog = load(
            &path.with_extension("tla"),
            &path.with_extension("cfg"),
            &Options::default(),
            LoadMode::Bfs,
        )
        .unwrap();
        for rooted in [true, false] {
            let m = Machine::with_limits(
                &prog,
                crate::capability::grant(crate::capability::Recorded::default()),
                Default::default(),
                Default::default(),
                stack_for(None),
            );
            let props = prepared(&m);
            let plan = Plan::new(&m, &props.temporal)
                .unwrap_or_else(|_| panic!("the plan"))
                .expect("a temporal property");
            m.reclaim_closures(ClosureRoots {
                states: &[],
                checks: &props,
                temporal: match rooted {
                    true => TemporalRoots::Plan(&plan),
                    false => TemporalRoots::Unread,
                },
            })
            .unwrap();
            // without the plan's scopes the slot is empty, and a later closure would take it
            assert_eq!(m.lazy.funs.borrow().occupied, usize::from(rooted));
            if rooted {
                // the other state atom is the fairness condition's ENABLED
                let reads = |a: &&crate::live::Atom<'_>| matches!(a.kind, AtomKind::Pred(_));
                let atom = plan.state.iter().find(reads).expect("the property's atom");
                let read = crate::live::eval_state_raw(&m, atom, &[Value::Int(3)]);
                assert!(matches!(read, Ok(true)), "x + 3 is 6 at 3");
            }
        }
    }

    #[test]
    fn predicate_closures_release_their_captured_frames() {
        use crate::eval::filter::LazyFilterEntry;
        use crate::eval::function::LazyFunEntry;
        use warpspec_sema::hir::{Bind, Expr, ExprKind, Literal};

        let prog = sim_closures();
        let body = Expr::new(ExprKind::Lit(Literal::Int(0)));
        let bind = Bind {
            set: Expr::new(ExprKind::Lit(Literal::Int(0))),
            n: 1,
            tuple: false,
            shares_set: false,
        };
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            stack_for(None),
        );
        let observed = std::cell::RefCell::new(None);
        let result = m.scoped_predicate(&None, &Ctx::CONSTANT, || {
            let captured = crate::eval::push(&None, vec![Binding::value(Value::Int(42))]);
            let weak = Rc::downgrade(captured.as_ref().unwrap());
            m.alloc_lazy_fun(crate::value::PendingFunction::new(LazyFunEntry {
                binds: std::slice::from_ref(&bind),
                sets: vec![Value::Int(1)],
                body: &body,
                env: captured.clone(),
                ctx: SnapCtx::from_ctx(&Ctx::CONSTANT),
                excepts: Vec::new(),
                maker: Maker::Search,
                entries: warpspec_sema::evaluation::FunctionTarget::Reduce,
            }))?;
            m.alloc_lazy_filter(LazyFilterEntry {
                bind: &bind,
                set: Value::Int(1),
                body: &body,
                env: captured,
                ctx: SnapCtx::from_ctx(&Ctx::CONSTANT),
                listed: std::cell::Cell::new(false),
                maker: Maker::Search,
                target: warpspec_sema::evaluation::FunctionTarget::Reduce,
            })?;
            assert_eq!(weak.strong_count(), 2);
            assert_eq!(live_slots(&m.lazy.funs.borrow()), 1);
            assert_eq!(live_slots(&m.lazy.filters.borrow()), 1);
            // Keep the observation outside the scope without rooting its frame.
            *observed.borrow_mut() = Some(weak);
            Ok(Value::TRUE)
        });
        assert!(matches!(result, Ok(Value::Bool(true))));
        assert_eq!(live_slots(&m.lazy.funs.borrow()), 0);
        assert_eq!(live_slots(&m.lazy.filters.borrow()), 0);
        assert!(observed.into_inner().unwrap().upgrade().is_none());
    }

    #[test]
    fn closure_walk_stops_at_the_time_limit() {
        let prog = sim_closures();
        let cutoff = Cutoff {
            deadline: Cell::new(Some(Instant::now())),
            cancel: None,
        };
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            cutoff,
            Default::default(),
            stack_for(None),
        );
        let props = prepared(&m);
        let state = [Value::Int(0)];
        let inv = props.invariants.iter().next().unwrap();
        // evaluate before the deadline passes, so the machine holds closures to walk
        m.limits.cutoff.deadline.set(None);
        let holds = m.eval(inv.expr, &inv.env, &Ctx::succ(None, St::Full(&state)));
        assert!(matches!(holds, Ok(Value::Bool(true))));
        m.limits.cutoff.deadline.set(Some(Instant::now()));

        let wide = (0..TICKS_PER_CLOCK as i64).map(Value::Int).collect();
        let wide = Value::tuple(m.budget().items(wide).unwrap());
        let err = m
            .reclaim_closures(roots(&[vec![wide]], &props))
            .unwrap_err();
        assert_eq!(err.message(), "evaluation passed the time limit");
        assert!(m.expired());
    }

    #[test]
    fn closure_walk_stops_at_the_memory_cap() {
        let prog = sim_closures();
        let mut m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            stack_for(None),
        );
        let props = prepared(&m);
        let state = [Value::Int(0)];
        let inv = props.invariants.iter().next().unwrap();
        let holds = m.eval(inv.expr, &inv.env, &Ctx::succ(None, St::Full(&state)));
        assert!(matches!(holds, Ok(Value::Bool(true))));

        // thousands of distinct tuples, each an allocation the walk must remember
        let distinct = (0..4096)
            .map(|i| Value::tuple(m.budget().items(vec![Value::Int(i)]).unwrap()))
            .collect();
        let wide = Value::tuple(m.budget().items(distinct).unwrap());
        m.limits.memory = Gate::with_byte_cap(MemoryLimit::default(), 16 << 10).into();
        let err = m
            .reclaim_closures(roots(&[vec![wide]], &props))
            .unwrap_err();
        assert!(
            err.message()
                .contains("the values live lazy closures reach"),
            "{}",
            err.message()
        );
        assert!(m.limits.memory.stopped().is_some());
        // a walk cut short sweeps nothing
        assert_eq!(live_slots(&m.lazy.funs.borrow()), 4);
        assert_eq!(live_slots(&m.lazy.filters.borrow()), 3);
    }
}
