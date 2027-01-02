//! How each recursive definition is unfolded, read from its body alone
//!
//! A global operator, a recursive function and a recursive LET share one plan. The plan only
//! says which argument every call of a definition makes smaller, so how many levels an
//! argument known only at run time can need: the unfolding ends at that depth with a trap,
//! so a plan that is wrong stops a run and never answers for it

use std::collections::{HashMap, HashSet};

use warpspec_sema::hir::{
    self, BuiltinId, Expr, ExprId, ExprKind, LetDef, LetGroup, Literal, LocalSlot, OpId, Ops,
};
use warpspec_sema::startup::CompilerInput;
use warpspec_value::canon::CanonValue;

/// What a recursive definition's calls to itself do to its arguments
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RecursionPlan {
    /// Every call makes the argument `param` smaller. A `chain` makes one call at most on any
    /// path, so unfolding it adds the same at every level
    Shrinking {
        param: usize,
        by: Shrink,
        chain: bool,
    },
    /// As [`Self::Shrinking`], and every call is the last thing its caller does
    Loop(LoopShape),
    /// No argument is seen to shrink. A definition evaluated twice on the same arguments
    /// never ends, so the values they may have bound its levels. Bit `i` of `kept` says that
    /// every call passes the argument `i` on as it is. A `chain` is as for [`Self::Shrinking`].
    /// `tail` is there where every call is the last thing its caller does and calls the same body
    General {
        kept: u64,
        chain: bool,
        tail: Option<TailCalls>,
    },
}

/// How an argument shrinks
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Shrink {
    /// `S \ T`, for a set
    Set,
    /// `Tail(s)`
    Sequence,
    /// `n - k` for a literal `k >= 1`
    Integer,
}

/// The argument a tail-recursive definition counts down on
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct LoopShape {
    pub param: usize,
    pub by: Shrink,
    pub tail: TailCalls,
}

/// Calls a loop over the arguments can run
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct TailCalls {
    /// As in [`RecursionPlan::General`]
    pub kept: u64,
    /// Whether the body holds one call, so that unfolding it writes one body at each level. One
    /// that calls itself on two paths doubles them
    pub once: bool,
}

impl RecursionPlan {
    /// The argument every call shrinks, where there is one
    pub fn measure(self) -> Option<(usize, Shrink)> {
        match self {
            Self::Shrinking { param, by, .. } | Self::Loop(LoopShape { param, by, .. }) => {
                Some((param, by))
            }
            Self::General { .. } => None,
        }
    }

    /// Whether a path makes one call at most
    pub fn is_chain(self) -> bool {
        match self {
            Self::Shrinking { chain, .. } | Self::General { chain, .. } => chain,
            Self::Loop(_) => true,
        }
    }

    /// The calls, where a loop over the arguments can run them
    pub fn loops(self) -> Option<TailCalls> {
        match self {
            Self::Loop(LoopShape { tail, .. }) => Some(tail),
            Self::General { tail, .. } => tail,
            Self::Shrinking { .. } => None,
        }
    }

    const UNKNOWN: Self = Self::General {
        kept: 0,
        chain: false,
        tail: None,
    };
}

/// The plan of every recursive definition the program has
#[derive(Debug, Default)]
pub(crate) struct RecursionPlans {
    ops: HashMap<OpId, RecursionPlan>,
    /// By the body of the LET definition
    lets: HashMap<ExprId, RecursionPlan>,
    functions: HashSet<ExprId>,
    /// Bodies and arguments TLC may first evaluate under KeepLazy, whose value it then shares
    demanded: HashSet<ExprId>,
}

enum Names<'e> {
    Defs(&'e LetGroup),
    Params(ExprId),
    Values,
}

/// Follows EvalControl.KeepLazy from each application's receiver to the shared names it reaches
struct Demand<'e, 'p> {
    input: &'e CompilerInput<'e>,
    plans: &'p mut RecursionPlans,
    names: Vec<Names<'e>>,
    params: HashSet<(ExprId, usize)>,
    changed: bool,
}

impl<'e> Demand<'e, '_> {
    fn mark(&mut self, id: ExprId) {
        self.changed |= self.plans.demanded.insert(id);
    }
    fn under(&mut self, names: Names<'e>, e: &'e Expr, keep: bool) {
        self.names.push(names);
        self.walk(e, keep);
        self.names.pop();
    }
    fn binds(&mut self, binds: &'e [warpspec_sema::hir::Bind], body: &'e Expr, keep: bool) {
        binds.iter().for_each(|b| self.walk(&b.set, keep));
        let at = self.names.len();
        self.names.extend(binds.iter().map(|_| Names::Values));
        self.walk(body, keep);
        self.names.truncate(at);
    }
    fn args(&mut self, body: Option<ExprId>, args: &'e [Expr], keep: bool) {
        for (i, a) in args.iter().enumerate() {
            let receives = body.is_none_or(|b| self.params.contains(&(b, i)));
            if receives {
                self.mark(a.id());
            }
            self.walk(a, keep || receives);
        }
    }
    fn local(&self, slot: LocalSlot) -> Option<&Names<'e>> {
        self.names
            .len()
            .checked_sub(1 + slot.depth as usize)
            .map(|i| &self.names[i])
    }
    fn walk(&mut self, e: &'e Expr, keep: bool) {
        match &e.kind {
            ExprKind::App(f, args) => {
                self.walk(f, true);
                args.iter().for_each(|a| self.walk(a, keep));
            }
            ExprKind::OpRef(op) => self.mark(self.input.program.ops[*op].body.id()),
            ExprKind::Local(slot) => match self.local(*slot) {
                Some(Names::Defs(g)) => {
                    if let Some(d) = g.defs.get(slot.idx as usize)
                        && (keep || !d.params.is_empty())
                    {
                        self.mark(d.body.id());
                    }
                }
                Some(Names::Params(body)) if keep => {
                    let p = (*body, slot.idx as usize);
                    self.changed |= self.params.insert(p);
                }
                Some(Names::Params(_) | Names::Values) | None => {}
            },
            ExprKind::Call(op, args) => {
                let body = self.input.program.ops[*op].body.id();
                if keep {
                    self.mark(body);
                }
                self.args(Some(body), args, keep);
            }
            ExprKind::CallLocal(slot, args) => {
                let body = match self.local(*slot) {
                    Some(Names::Defs(g)) => g.defs.get(slot.idx as usize).map(|d| d.body.id()),
                    _ => None,
                };
                if let Some(body) = body
                    && keep
                {
                    self.mark(body);
                }
                self.args(body, args, keep);
            }
            ExprKind::Let(g, body) => {
                self.names.push(Names::Defs(g));
                for d in &g.defs {
                    let keep = self.plans.demanded.contains(&d.body.id());
                    if d.params.is_empty() {
                        self.walk(&d.body, keep);
                    } else {
                        self.under(Names::Params(d.body.id()), &d.body, keep);
                    }
                }
                self.walk(body, keep);
                self.names.pop();
            }
            ExprKind::Lambda(l) => self.under(Names::Params(l.body.id()), &l.body, true),
            ExprKind::Quant(_, binds, body) | ExprKind::SetMap(body, binds) => {
                self.binds(binds, body, keep);
            }
            ExprKind::FuncCons(binds, body) => {
                let keep = keep || self.plans.recursive_function(e.id());
                self.binds(binds, body, keep);
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                self.binds(std::slice::from_ref(b), body, keep);
            }
            ExprKind::Except(f, ups) => {
                self.walk(f, keep);
                for (path, x) in ups {
                    for el in path {
                        if let warpspec_sema::hir::PathEl::Idx(ix) = el {
                            ix.iter().for_each(|i| self.walk(i, keep));
                        }
                    }
                    self.under(Names::Values, x, keep);
                }
            }
            _ => e.each_child(&mut |c| self.walk(c, keep)),
        }
    }
}

impl RecursionPlans {
    /// Whether the value TLC shares for `id` may have been computed for an application
    pub fn keeps_lazy(&self, id: ExprId) -> bool {
        self.demanded.contains(&id)
    }

    pub fn of(input: &CompilerInput<'_>) -> Self {
        let mut plans = Self::default();
        let mut cycles = Cycles::new(&input.program.ops);
        for (id, op) in input.program.ops.iter() {
            if op.rec_fn {
                plans.functions.insert(op.body.id());
            }
            if op.recursive || op.rec_dom_owner.is_some() {
                plans.ops.insert(id, classify(&cycles.of(id)));
            }
            plans.lets_in(&op.body);
        }
        let mut demand = Demand {
            input,
            plans: &mut plans,
            names: Vec::new(),
            params: HashSet::new(),
            changed: false,
        };
        loop {
            demand.changed = false;
            for (_, op) in input.program.ops.iter() {
                let keep = demand.plans.demanded.contains(&op.body.id());
                match op.params.is_empty() {
                    true => demand.walk(&op.body, keep),
                    false => demand.under(Names::Params(op.body.id()), &op.body, keep),
                }
            }
            if !demand.changed {
                break;
            }
        }
        plans
    }

    /// Whether TLC leaves this constructor unbuilt even on reducible domains
    pub fn recursive_function(&self, id: ExprId) -> bool {
        self.functions.contains(&id) || self.lets.contains_key(&id)
    }

    fn lets_in(&mut self, e: &Expr) {
        if let ExprKind::Let(g, _) = &e.kind {
            let calls = g.defs.iter().any(|d| d.recursive).then(|| siblings(g));
            for (idx, d) in g.defs.iter().enumerate() {
                if d.recursive {
                    let plan = local(g, calls.as_deref().unwrap_or_default(), idx);
                    self.lets.insert(d.body.id(), plan);
                }
                // the lowered constructor calls a sibling helper which owns the recursion
                if let ExprKind::FuncCons(binds, body) = &d.body.kind
                    && let ExprKind::CallLocal(slot, _) = &body.kind
                    && slot.depth as usize == binds.len()
                    && let Some(helper) = g.defs.get(slot.idx as usize)
                    && helper.recursive
                    && helper.body.function_result().is_some()
                {
                    self.functions.insert(d.body.id());
                }
            }
        }
        e.each_child(&mut |c| self.lets_in(c));
    }

    /// The plan of the global operator `id`, none where it does not recurse
    pub fn op(&self, id: OpId) -> Option<RecursionPlan> {
        self.ops.get(&id).copied()
    }

    /// The plan of the LET definition `d`, none where it does not recurse
    pub fn local(&self, d: &LetDef) -> Option<RecursionPlan> {
        self.lets.get(&d.body.id()).copied()
    }
}

/// The one domain TLC keeps for the recursive function `owner`, which every application is
/// tested against
pub(crate) fn kept_domain(input: &CompilerInput<'_>, owner: OpId) -> Option<CanonValue> {
    match input.startup.rec_doms.get(owner.index())? {
        Some(sets) => match sets.as_slice() {
            [Ok(s)] => Some(s.clone()),
            _ => None,
        },
        None => {
            let op = &input.program.ops[owner];
            let ExprKind::FuncCons(binds, _) = &op.body.kind else {
                return None;
            };
            match binds.as_slice() {
                [b] if b.n == 1
                    && !b.tuple
                    && op.startup.keeps_domain()
                    && op.params.is_empty() =>
                {
                    constant(input, &b.set)
                }
                _ => None,
            }
        }
    }
}

/// The value startup kept for `e`, a name for a constant
pub(super) fn constant(input: &CompilerInput<'_>, e: &Expr) -> Option<CanonValue> {
    match &e.kind {
        ExprKind::Label(x) => constant(input, x),
        ExprKind::Const(c) => input.startup.cfg.get(c.index())?.as_ref().ok().cloned(),
        ExprKind::Call(op, args) if args.is_empty() => {
            let kept = input.startup.memos.get(op.index())?.as_ref()?;
            kept.as_ref().ok().cloned()
        }
        _ => None,
    }
}

/// How the bodies of definitions that call each other name one of them
#[derive(Clone, Copy)]
enum Itself {
    Op(OpId),
    /// Slot `idx` of the LET frame just outside the definition's own names
    Let {
        idx: u32,
        function: bool,
    },
}

/// One of the definitions whose calls lead back to the one being planned
struct Member<'p> {
    itself: Itself,
    /// What its parameters are read in
    body: &'p Expr,
    params: usize,
}

/// The global operators that call each other
struct Cycles<'p> {
    ops: &'p Ops,
    reached: HashMap<OpId, Vec<bool>>,
}

impl<'p> Cycles<'p> {
    fn new(ops: &'p Ops) -> Self {
        Self {
            ops,
            reached: HashMap::new(),
        }
    }

    fn reaches(&mut self, from: OpId) -> &[bool] {
        let ops = self.ops;
        (self.reached.entry(from))
            .or_insert_with(|| hir::reachable(ops.defs(), [&ops[from].body], |_| true))
    }

    /// `id` and every operator it calls that calls it back
    fn of(&mut self, id: OpId) -> Vec<Member<'p>> {
        let called = self.reaches(id).to_vec();
        let back = |s: &mut Self, m: OpId| s.reaches(m).get(id.index()) == Some(&true);
        let ops = self.ops;
        (ops.iter())
            .filter(|(m, _)| *m == id || called.get(m.index()) == Some(&true) && back(self, *m))
            .map(|(m, op)| Member {
                itself: Itself::Op(m),
                body: &op.body,
                params: op.params.len(),
            })
            .collect()
    }
}

/// Which definitions of the group `g` each one names
fn siblings(g: &LetGroup) -> Vec<Vec<bool>> {
    let names: Vec<Itself> = (g.defs.iter().enumerate())
        .map(|(idx, d)| Itself::Let {
            idx: u32::try_from(idx).unwrap_or(u32::MAX),
            function: d.params.is_empty(),
        })
        .collect();
    (g.defs.iter())
        .map(|d| {
            let mut calls = Calls::new(&names, 0, usize::from(!d.params.is_empty()));
            calls.visit(&d.body, true);
            calls.named
        })
        .collect()
}

/// The plan of the definition `idx` of the group `g`, whose definitions name each other as
/// `calls` says
fn local(g: &LetGroup, calls: &[Vec<bool>], idx: usize) -> RecursionPlan {
    let reached = |from: usize| {
        let mut seen = vec![false; calls.len()];
        let mut work = vec![from];
        while let Some(at) = work.pop() {
            for (to, named) in calls[at].iter().enumerate() {
                if *named && !std::mem::replace(&mut seen[to], true) {
                    work.push(to);
                }
            }
        }
        seen
    };
    let called = reached(idx);
    let cycle = (0..calls.len()).filter(|&m| m == idx || called[m] && reached(m)[idx]);
    let members: Option<Vec<Member>> = cycle
        .map(|m| {
            let d = &g.defs[m];
            let function = d.params.is_empty();
            let (body, params) = match &d.body.kind {
                ExprKind::FuncCons(binds, body) if function => match binds.as_slice() {
                    [b] if !b.tuple => (&**body, 1),
                    _ => return None,
                },
                _ if function => return None,
                _ => (&d.body, d.params.len()),
            };
            let idx = u32::try_from(m).ok()?;
            Some(Member {
                itself: Itself::Let { idx, function },
                body,
                params,
            })
        })
        .collect();
    members.map_or(RecursionPlan::UNKNOWN, |members| classify(&members))
}

/// The calls a body makes to the definitions of a group
struct Calls<'c, 'p> {
    group: &'c [Itself],
    /// The definitions of `group` it names
    named: Vec<bool>,
    /// How many parameters every one of them has
    params: usize,
    /// The frames the body's own parameters open
    own: usize,
    /// The frames opened inside the definition's own names, the LET groups among them
    frames: Vec<Option<&'p LetGroup>>,
    /// How each argument shrinks in every call so far, none before the first
    shrinks: Option<Vec<Option<Shrink>>>,
    /// The arguments every call so far passes on as they are, a bit for each
    kept: u64,
    /// Every call so far is in tail position
    tail: bool,
}

/// The plan of a definition that calls itself through the definitions `group`, itself among
/// them. What every call among them does to an argument is what each round of calls does
fn classify(group: &[Member]) -> RecursionPlan {
    let names: Vec<Itself> = group.iter().map(|m| m.itself).collect();
    let params = group.iter().map(|m| m.params).min().unwrap_or(0);
    let mut calls = Calls::new(&names, params, 1);
    let mut chain = true;
    let mut once = true;
    for m in group {
        calls.visit(m.body, true);
        chain &= Calls::new(&names, params, 1).on_a_path(m.body) <= 1;
        once &= Calls::new(&names, params, 1).written(m.body) <= 1;
    }
    let Some(shrinks) = &calls.shrinks else {
        return RecursionPlan::UNKNOWN;
    };
    // a loop runs the one body again
    let tail = (calls.tail && group.len() == 1).then_some(TailCalls {
        kept: calls.kept,
        once,
    });
    let measure = shrinks.iter().enumerate();
    let measure = measure.filter_map(|(i, s)| Some((i, (*s)?))).next();
    match (measure, tail) {
        (Some((param, by)), Some(tail)) => RecursionPlan::Loop(LoopShape { param, by, tail }),
        (Some((param, by)), None) => RecursionPlan::Shrinking { param, by, chain },
        (None, tail) => RecursionPlan::General {
            kept: calls.kept,
            chain,
            tail,
        },
    }
}

impl<'c, 'p> Calls<'c, 'p> {
    fn new(group: &'c [Itself], params: usize, own: usize) -> Self {
        Self {
            group,
            named: vec![false; group.len()],
            params,
            own,
            frames: Vec::new(),
            shrinks: None,
            kept: u64::MAX,
            tail: true,
        }
    }

    /// The definition of the group `e` applies, and its arguments
    fn call(&self, e: &'p Expr) -> Option<(usize, &'p [Expr])> {
        let local = |slot: LocalSlot, applied: bool| {
            (self.group.iter()).position(|d| {
                matches!(*d, Itself::Let { idx, function }
                    if function == applied
                        && slot.idx == idx
                        && slot.depth as usize == self.frames.len() + self.own)
            })
        };
        match &e.kind {
            ExprKind::Call(op, args) => {
                let at = |d: &Itself| matches!(d, Itself::Op(id) if id == op);
                Some((self.group.iter().position(at)?, args))
            }
            ExprKind::CallLocal(slot, args) => Some((local(*slot, false)?, args)),
            ExprKind::App(f, args) => match f.kind {
                ExprKind::Local(slot) => Some((local(slot, true)?, args)),
                _ => None,
            },
            _ => None,
        }
    }

    fn visit(&mut self, e: &'p Expr, tail: bool) {
        if let Some((at, args)) = self.call(e) {
            self.named[at] = true;
            self.tail &= tail;
            let here: Vec<Option<Shrink>> = (0..self.params)
                .map(|i| args.get(i).and_then(|a| self.shrink(a, i)))
                .collect();
            for i in 0..u64::BITS {
                let same = (args.get(i as usize))
                    .is_some_and(|a| self.is_param(a, i as usize, self.frames.len()));
                if !same {
                    self.kept &= !(1 << i);
                }
            }
            self.shrinks = Some(match self.shrinks.take() {
                None => here,
                Some(before) => (before.into_iter().zip(here))
                    .map(|(a, b)| a.filter(|_| a == b))
                    .collect(),
            });
            args.iter().for_each(|a| self.visit(a, false));
            return;
        }
        match &e.kind {
            ExprKind::Label(x) => self.visit(x, tail),
            ExprKind::If(c, a, b) => {
                self.visit(c, false);
                self.visit(a, tail);
                self.visit(b, tail);
            }
            ExprKind::Case(arms, other) => {
                for (p, x) in arms {
                    self.visit(p, false);
                    self.visit(x, tail);
                }
                other.iter().for_each(|o| self.visit(o, tail));
            }
            ExprKind::Let(g, body) => {
                self.frames.push(Some(g));
                for d in &g.defs {
                    let own = usize::from(!d.params.is_empty());
                    self.within(own, &d.body);
                }
                self.visit(body, tail);
                self.frames.pop();
            }
            ExprKind::Quant(_, binds, body)
            | ExprKind::SetMap(body, binds)
            | ExprKind::FuncCons(binds, body) => {
                binds.iter().for_each(|b| self.visit(&b.set, false));
                self.within(binds.len(), body);
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                self.visit(&b.set, false);
                self.within(1, body);
            }
            ExprKind::Lambda(l) => self.within(1, &l.body),
            ExprKind::Except(f, ups) => {
                self.visit(f, false);
                // a call in a path key is counted as if inside the update, where it shrinks
                // no argument, so the plan falls back to the general one
                ups.iter().for_each(|(_, x)| self.within(1, x));
            }
            _ => e.each_child(&mut |c| self.visit(c, false)),
        }
    }

    /// How many calls of the group one path through `e` makes at most. What may be evaluated
    /// more than once, such as the body of a quantifier, counts as more than one
    fn on_a_path(&mut self, e: &'p Expr) -> usize {
        let many = |calls: usize| calls * 2;
        if let Some((_, args)) = self.call(e) {
            return 1 + args.iter().map(|a| self.on_a_path(a)).sum::<usize>();
        }
        match &e.kind {
            ExprKind::If(c, a, b) => self.on_a_path(c) + self.on_a_path(a).max(self.on_a_path(b)),
            ExprKind::Case(arms, other) => {
                let guards = arms.iter().map(|(p, _)| self.on_a_path(p)).sum::<usize>();
                let values = arms.iter().map(|(_, x)| x).chain(other.as_deref());
                guards + values.map(|x| self.on_a_path(x)).max().unwrap_or(0)
            }
            ExprKind::Let(g, body) => {
                self.frames.push(Some(g));
                let mut calls = self.on_a_path(body);
                for d in &g.defs {
                    let own = usize::from(!d.params.is_empty());
                    let here = self.on_a_path_within(own, &d.body);
                    // one without parameters is evaluated once
                    calls += if own == 0 { here } else { many(here) };
                }
                self.frames.pop();
                calls
            }
            ExprKind::Quant(_, binds, body)
            | ExprKind::SetMap(body, binds)
            | ExprKind::FuncCons(binds, body) => {
                let sets = binds.iter().map(|b| self.on_a_path(&b.set)).sum::<usize>();
                sets + many(self.on_a_path_within(binds.len(), body))
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                self.on_a_path(&b.set) + many(self.on_a_path_within(1, body))
            }
            ExprKind::Lambda(l) => many(self.on_a_path_within(1, &l.body)),
            ExprKind::Except(f, ups) => {
                let updates = (ups.iter())
                    .map(|(path, x)| {
                        let mut keys = 0;
                        for el in path {
                            if let hir::PathEl::Idx(ix) = el {
                                keys += ix.iter().map(|i| self.on_a_path(i)).sum::<usize>();
                            }
                        }
                        keys + self.on_a_path_within(1, x)
                    })
                    .sum::<usize>();
                self.on_a_path(f) + updates
            }
            _ => {
                let mut calls = 0;
                e.each_child(&mut |c| calls += self.on_a_path(c));
                calls
            }
        }
    }

    fn on_a_path_within(&mut self, frames: usize, e: &'p Expr) -> usize {
        let depth = self.frames.len();
        self.frames.resize(depth + frames, None);
        let calls = self.on_a_path(e);
        self.frames.truncate(depth);
        calls
    }

    /// How many calls of the group stand in `e`, each of them a tail call. One in a binder's
    /// body is none, and is not looked for
    fn written(&mut self, e: &'p Expr) -> usize {
        let here = usize::from(self.call(e).is_some());
        let mut calls = here;
        match &e.kind {
            ExprKind::Let(g, body) => {
                self.frames.push(Some(g));
                calls += self.written(body);
                for d in &g.defs {
                    calls += self.written_within(usize::from(!d.params.is_empty()), &d.body);
                }
                self.frames.pop();
            }
            _ => e.each_child(&mut |c| calls += self.written(c)),
        }
        calls
    }

    fn written_within(&mut self, frames: usize, e: &'p Expr) -> usize {
        let depth = self.frames.len();
        self.frames.resize(depth + frames, None);
        let calls = self.written(e);
        self.frames.truncate(depth);
        calls
    }

    fn within(&mut self, frames: usize, e: &'p Expr) {
        let depth = self.frames.len();
        self.frames.resize(depth + frames, None);
        self.visit(e, false);
        self.frames.truncate(depth);
    }

    /// Whether `e`, read inside `depth` frames, is the parameter `i`, by its name or a LET's
    fn is_param(&self, e: &Expr, i: usize, depth: usize) -> bool {
        let ExprKind::Local(slot) = e.kind else {
            return false;
        };
        let up = slot.depth as usize;
        if up >= depth {
            return self.own == 1 && up == depth && slot.idx as usize == i;
        }
        let at = depth - up;
        match self.frames[at - 1].and_then(|g| g.defs.get(slot.idx as usize)) {
            Some(d) => d.params.is_empty() && !d.recursive && self.is_param(&d.body, i, at),
            None => false,
        }
    }

    fn shrink(&self, a: &Expr, i: usize) -> Option<Shrink> {
        let ExprKind::Builtin(b, xs) = &a.kind else {
            return None;
        };
        let by = match (b, xs.as_slice()) {
            (BuiltinId::SetMinus, [_, _]) => Shrink::Set,
            (BuiltinId::Tail, [_]) => Shrink::Sequence,
            (BuiltinId::Minus, [_, k]) if matches!(k.kind, ExprKind::Lit(Literal::Int(k)) if k >= 1) => {
                Shrink::Integer
            }
            _ => return None,
        };
        self.is_param(&xs[0], i, self.frames.len()).then_some(by)
    }
}
