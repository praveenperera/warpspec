//! Trace values across evaluation boundaries, including cycles through LET memos

use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::eval::context::{SnapCtx, SnapSt};
use crate::eval::env::{Binding, Closure, Env};
use crate::eval::memo::{Cached, CachedEnv, Memo};
use crate::eval::registers::CacheKey;
use crate::eval::state_memo::StateResult;
use crate::live::ResolvedProps;
use crate::memory::{BudgetedTable, BudgetedVec, Gate};
use crate::value::{Budget, Items, Lazy, LazyFilterId, LazyFunId, Origin, Value};
use std::ops::Index;
use std::rc::Rc;

#[derive(Clone)]
pub(crate) struct Closures<T> {
    slots: BudgetedVec<Option<T>>,
    next: usize,
}

impl<T> Default for Closures<T> {
    fn default() -> Self {
        Self {
            slots: BudgetedVec::new(),
            next: 0,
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
        Ok(id(index))
    }

    fn sweep(&mut self, live: &[bool]) {
        for (slot, keep) in self.slots.iter_mut().zip(live) {
            if !keep {
                *slot = None;
            }
        }
        self.next = 0;
    }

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

/// A closure a value holds by its place in an arena
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Handle {
    Function(LazyFunId),
    Filter(LazyFilterId),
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
    budget: Budget<'b>,
    gate: &'b Gate,
}

impl Reachable<'_> {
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
        Ok(!xs.is_empty() && self.first_visit(xs.as_ptr())?)
    }

    fn value(&mut self, v: &Value) -> R<()> {
        self.budget.tick()?;
        match v {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => Ok(()),
            Value::LazyFun(id) => {
                self.mark(Handle::Function(*id));
                Ok(())
            }
            Value::Seq(xs, _) | Value::Set(xs) => {
                if self.first_items(xs)? {
                    self.values(xs.iter())?;
                }
                Ok(())
            }
            Value::Rec(fs, _) => {
                if self.first_items(fs)? {
                    self.values(fs.iter().map(|(_, v)| v))?;
                }
                Ok(())
            }
            Value::Fun(kv, _) => {
                if self.first_items(kv)? {
                    for (k, v) in kv.iter() {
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
                Cached::Val(v, _) => self.value(v)?,
                Cached::Lambda { sets, env, .. } => {
                    self.values(sets)?;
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
            for slot in &frame.slots {
                match slot {
                    Binding::Val(v) => self.value(v)?,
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
        if !crate::par::value_holds_opaque(v) {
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

    /// A trace boundary has no active evaluation stack or pending successor
    pub(crate) fn reclaim_closures(
        &self,
        initial: &[Vec<Value>],
        props: &ResolvedProps<'p>,
    ) -> R<()> {
        if self.lazy.funs.borrow().len() + self.lazy.filters.borrow().len() == 0 {
            return Ok(());
        }
        let mut live = self.closure_walk(false)?;
        live.values(initial.iter().flatten())?;
        // property quantifiers and LET bindings are resolved once for all traces
        for prop in props
            .invariants
            .iter()
            .chain(&props.init_props)
            .chain(&props.action_props)
        {
            live.env(&prop.env)?;
        }
        for prop in &props.temporal {
            live.env(&prop.env)?;
        }
        live.values(self.registers.values.borrow().values())?;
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
        self.follow_closures(&mut live)?;
        self.lazy.funs.borrow_mut().sweep(&live.functions);
        self.lazy.filters.borrow_mut().sweep(&live.filters);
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
    use crate::eval::{Ctx, St, stack_for};
    use crate::live::resolve_props;
    use crate::load::{LoadMode, Options, Program, load};
    use crate::memory::{Gate, MemoryLimit};
    use crate::value::LazySet;
    use crate::value::{Cutoff, TICKS_PER_CLOCK};
    use std::cell::Cell;
    use std::path::Path;
    use std::time::{Duration, Instant};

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

    fn live_slots<T>(closures: &Closures<T>) -> usize {
        closures.slots.iter().filter(|s| s.is_some()).count()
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
        let props = resolve_props(&m).unwrap_or_else(|_| panic!("SimClosures props resolve"));
        let state = [Value::Int(0)];
        let inv = &props.invariants[0];
        let holds = m.eval(inv.expr, &inv.env, &Ctx::succ(None, St::Full(&state)));
        assert!(matches!(holds, Ok(Value::Bool(true))));
        let (funs, filters) = (m.lazy.funs.borrow().len(), m.lazy.filters.borrow().len());
        // Prop's quantified function and filter, Saved's, and Inv's own for r and t
        assert_eq!((funs, filters), (4, 3));

        // 2^40 paths reach the leaf, so a walk that follows every path never finishes
        let tower = shared_tower(&m, 40);
        let started = Instant::now();
        m.reclaim_closures(&[vec![tower]], &props).unwrap();
        assert!(started.elapsed() < Duration::from_secs(2));
        assert_eq!(live_slots(&m.lazy.funs.borrow()), funs);
        assert_eq!(live_slots(&m.lazy.filters.borrow()), filters);

        // without the tower only Prop's and Saved's closures survive
        m.reclaim_closures(&[state.to_vec()], &props).unwrap();
        assert_eq!(live_slots(&m.lazy.funs.borrow()), 2);
        assert_eq!(live_slots(&m.lazy.filters.borrow()), 2);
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
        let props = resolve_props(&m).unwrap_or_else(|_| panic!("SimClosures props resolve"));
        let state = [Value::Int(0)];
        let inv = &props.invariants[0];
        // evaluate before the deadline passes, so the machine holds closures to walk
        m.limits.cutoff.deadline.set(None);
        let holds = m.eval(inv.expr, &inv.env, &Ctx::succ(None, St::Full(&state)));
        assert!(matches!(holds, Ok(Value::Bool(true))));
        m.limits.cutoff.deadline.set(Some(Instant::now()));

        let wide = (0..TICKS_PER_CLOCK as i64).map(Value::Int).collect();
        let wide = Value::tuple(m.budget().items(wide).unwrap());
        let err = m.reclaim_closures(&[vec![wide]], &props).unwrap_err();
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
        let props = resolve_props(&m).unwrap_or_else(|_| panic!("SimClosures props resolve"));
        let state = [Value::Int(0)];
        let inv = &props.invariants[0];
        let holds = m.eval(inv.expr, &inv.env, &Ctx::succ(None, St::Full(&state)));
        assert!(matches!(holds, Ok(Value::Bool(true))));

        // thousands of distinct tuples, each an allocation the walk must remember
        let distinct = (0..4096)
            .map(|i| Value::tuple(m.budget().items(vec![Value::Int(i)]).unwrap()))
            .collect();
        let wide = Value::tuple(m.budget().items(distinct).unwrap());
        m.limits.memory = Gate::with_byte_cap(MemoryLimit::default(), 16 << 10).into();
        let err = m.reclaim_closures(&[vec![wide]], &props).unwrap_err();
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
