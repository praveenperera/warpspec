//! Trace the values that survive a simulation trace, including cycles through LET memos

use super::{Binding, Cached, CachedEnv, Closure, Env, Frame, Machine, Memo, SnapCtx, SnapSt};
use crate::error::{Fault, R};
use crate::live::ResolvedProps;
use crate::memory::{BudgetedVec, Gate};
use crate::value::{Lazy, LazyFilterId, LazyFunId, Origin, Value};
use std::collections::HashSet;
use std::ops::Index;
use std::rc::Rc;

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

enum Handle {
    Function(LazyFunId),
    Filter(LazyFilterId),
}

struct Reachable<'p> {
    functions: Vec<bool>,
    filters: Vec<bool>,
    pending: BudgetedVec<Handle>,
    frames: HashSet<*const Frame<'p>>,
}

impl<'p> Reachable<'p> {
    fn values<'a>(&mut self, values: impl IntoIterator<Item = &'a Value>) {
        for v in values {
            self.value(v);
        }
    }

    fn value(&mut self, v: &Value) {
        match v {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) | Value::Model(_) => {}
            Value::LazyFun(id) => self.mark(Handle::Function(*id)),
            Value::Seq(xs, _) | Value::Set(xs) => self.values(xs.iter()),
            Value::Rec(fs) => self.values(fs.iter().map(|(_, v)| v)),
            Value::Fun(kv, _) => {
                for (k, v) in kv.iter() {
                    self.value(k);
                    self.value(v);
                }
            }
            Value::Lazy(l) => self.set(l),
        }
    }

    fn set(&mut self, l: &Lazy) {
        match l {
            Lazy::Filter(id) => self.mark(Handle::Filter(*id)),
            Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings => {}
            Lazy::Subset(s) | Lazy::Seq(s) | Lazy::Union(s) => self.value(s),
            Lazy::Cup(a, b, _) | Lazy::FunSet(a, b) | Lazy::Cap(a, b) | Lazy::Diff(a, b) => {
                self.values([a, b])
            }
            Lazy::Product(ss) => self.values(ss),
            Lazy::RecSet(fs) => self.values(fs.iter().map(|(_, v)| v)),
            Lazy::Held(xs, base) | Lazy::FailedFilter(base, xs, _) => {
                self.values(xs.iter());
                self.value(base);
            }
            Lazy::Unreduced(xs, _, origin) => {
                self.values(xs.iter());
                match origin {
                    Origin::Enum => {}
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

    fn context(&mut self, cx: &SnapCtx) {
        for st in [&cx.cur, &cx.next] {
            match st {
                SnapSt::None => {}
                SnapSt::Full(xs) => self.values(xs.iter()),
                SnapSt::Partial(xs) => self.values(xs.iter().flatten()),
            }
        }
    }

    fn memo(&mut self, memo: &Memo<'p>) {
        if let Some(kept) = memo.0.borrow().as_ref() {
            self.values(kept.seen.iter().flatten());
            match &kept.value {
                Cached::Val(v) => self.value(v),
                Cached::Lambda { sets, env, .. } => {
                    self.values(sets);
                    if let CachedEnv::Env(e) = env {
                        self.env(e);
                    }
                }
            }
        }
    }

    fn env(&mut self, env: &Env<'p>) {
        let mut current = env;
        while let Some(frame) = current {
            if !self.frames.insert(Rc::as_ptr(frame)) {
                break;
            }
            for slot in &frame.slots {
                match slot {
                    Binding::Val(v) => self.value(v),
                    Binding::Arg(_, e, memo) => {
                        self.env(e);
                        self.memo(memo);
                    }
                    Binding::Let(_, _, memo) => self.memo(memo),
                    Binding::Thunk(_, e) | Binding::Op(Closure::Lambda(_, e)) => self.env(e),
                    Binding::Op(Closure::Let(_, f)) => self.env(&Some(f.clone())),
                    Binding::Op(Closure::Global(_)) => {}
                }
            }
            current = &frame.next;
        }
    }
}

impl<'p> Machine<'p> {
    /// A trace boundary has no active evaluation stack or pending successor
    pub(crate) fn reclaim_closures(
        &self,
        initial: &[Vec<Value>],
        props: &ResolvedProps<'p>,
    ) -> R<()> {
        let mut funs = self.lazy_funs.borrow_mut();
        let mut filters = self.lazy_filters.borrow_mut();
        let count = funs.len() + filters.len();
        if count == 0 {
            return Ok(());
        }
        let mut live = Reachable {
            pending: BudgetedVec::with_capacity(count, Some(&self.memory), || {
                "live lazy closures".into()
            })?,
            functions: vec![false; funs.len()],
            filters: vec![false; filters.len()],
            frames: HashSet::new(),
        };
        live.values(initial.iter().flatten());
        // property quantifiers and LET bindings are resolved once for all traces
        for prop in props
            .invariants
            .iter()
            .chain(&props.init_props)
            .chain(&props.action_props)
        {
            live.env(&prop.env);
        }
        for prop in &props.temporal {
            live.env(&prop.env);
        }
        live.values(self.regs.borrow().values());
        if let Some(regs) = self.init_regs.borrow().as_ref() {
            live.values(regs.values());
        }
        for ((_, key), v) in self.cache.borrow().iter() {
            live.values([key, v]);
        }
        live.values(self.seen_states.borrow().iter().flatten());
        live.values(self.trace_prefix.borrow().iter().flatten());
        for (set, _) in self.shared_cups.borrow().iter() {
            live.set(set);
        }
        for op in &self.prog.ops {
            live.values(op.memo.borrow().iter());
            live.values(op.rec_dom.borrow().iter().flatten());
            if let Some(memo) = &op.subst {
                for cell in &memo.0 {
                    if let Some(kept) = cell.borrow().as_ref() {
                        live.values(kept.seen.iter().flatten());
                        live.value(&kept.value);
                    }
                }
            }
            if let Some(memo) = &op.state_memo
                && let Some((keys, v)) = memo.last.borrow().as_ref()
            {
                live.values(keys);
                live.value(v);
            }
        }
        while let Some(id) = live.pending.pop() {
            match id {
                Handle::Function(id) => {
                    let f = &funs[id.0 as usize];
                    live.values(&f.sets);
                    for update in &f.excepts {
                        live.values(&update.path);
                        live.value(&update.value);
                    }
                    live.context(&f.ctx);
                    live.env(&f.env);
                }
                Handle::Filter(id) => {
                    let f = &filters[id.0 as usize];
                    live.value(&f.set);
                    live.context(&f.ctx);
                    live.env(&f.env);
                }
            }
        }
        funs.sweep(&live.functions);
        filters.sweep(&live.filters);
        Ok(())
    }
}
