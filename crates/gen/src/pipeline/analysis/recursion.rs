//! How each recursive definition is unfolded, read from its body alone
//!
//! A global operator, a recursive function and a recursive LET share one plan. The plan only
//! says which argument every call of a definition makes smaller, so how many levels an
//! argument known only at run time can need: the unfolding ends at that depth with a trap,
//! so a plan that is wrong stops a run and never answers for it

use std::collections::{HashMap, HashSet};

use warpspec_sema::hir::{
    BuiltinId, Expr, ExprId, ExprKind, LetDef, LetGroup, Literal, LocalSlot, OpId,
};
use warpspec_sema::startup::CompilerInput;
use warpspec_value::canon::CanonValue;

/// What a recursive definition's calls to itself do to its arguments
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RecursionPlan {
    /// Every call makes the argument `param` smaller
    Shrinking { param: usize, by: Shrink },
    /// As [`Self::Shrinking`], and every call is the last thing its caller does
    Loop(LoopShape),
    /// No argument is seen to shrink. A definition evaluated twice on the same arguments
    /// never ends, so the values they may have bound its levels. Bit `i` of `kept` says that
    /// every call passes the argument `i` on as it is
    General { kept: u64 },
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
}

impl RecursionPlan {
    /// The argument every call shrinks, where there is one
    pub fn measure(self) -> Option<(usize, Shrink)> {
        match self {
            Self::Shrinking { param, by } | Self::Loop(LoopShape { param, by }) => {
                Some((param, by))
            }
            Self::General { .. } => None,
        }
    }

    const UNKNOWN: Self = Self::General { kept: 0 };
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
        for (id, op) in input.program.ops.iter() {
            if op.rec_fn {
                plans.functions.insert(op.body.id());
            }
            if op.recursive || op.rec_dom_owner.is_some() {
                let plan = classify(Itself::Op(id), &op.body, op.params.len());
                plans.ops.insert(id, plan);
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
            for (idx, d) in g.defs.iter().enumerate() {
                if d.recursive {
                    self.lets.insert(d.body.id(), local(idx, d));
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

/// How a definition's body names the definition itself
#[derive(Clone, Copy)]
enum Itself {
    Op(OpId),
    /// Slot `idx` of the LET frame just outside the definition's own names
    Let {
        idx: u32,
        function: bool,
    },
}

fn local(idx: usize, d: &LetDef) -> RecursionPlan {
    let Ok(idx) = u32::try_from(idx) else {
        return RecursionPlan::UNKNOWN;
    };
    let function = d.params.is_empty();
    let itself = Itself::Let { idx, function };
    match &d.body.kind {
        ExprKind::FuncCons(binds, body) if function => match binds.as_slice() {
            [b] if !b.tuple => classify(itself, body, 1),
            _ => RecursionPlan::UNKNOWN,
        },
        _ if function => RecursionPlan::UNKNOWN,
        _ => classify(itself, &d.body, d.params.len()),
    }
}

/// The calls a body makes to its own definition
struct Calls<'p> {
    itself: Itself,
    params: usize,
    /// The frames opened inside the definition's own names, the LET groups among them
    frames: Vec<Option<&'p LetGroup>>,
    /// How each argument shrinks in every call so far, none before the first
    shrinks: Option<Vec<Option<Shrink>>>,
    /// The arguments every call so far passes on as they are, a bit for each
    kept: u64,
    /// Every call so far is in tail position
    tail: bool,
}

fn classify(itself: Itself, body: &Expr, params: usize) -> RecursionPlan {
    let mut calls = Calls {
        itself,
        params,
        frames: Vec::new(),
        shrinks: None,
        kept: u64::MAX,
        tail: true,
    };
    calls.visit(body, true);
    let measure = calls.shrinks.iter().flatten().enumerate();
    match measure.filter_map(|(i, s)| Some((i, (*s)?))).next() {
        Some((param, by)) if calls.tail => RecursionPlan::Loop(LoopShape { param, by }),
        Some((param, by)) => RecursionPlan::Shrinking { param, by },
        None => RecursionPlan::General { kept: calls.kept },
    }
}

impl<'p> Calls<'p> {
    /// The arguments of `e`, where it applies the definition itself
    fn call(&self, e: &'p Expr) -> Option<&'p [Expr]> {
        let names = |slot: LocalSlot, applied: bool| {
            matches!(self.itself, Itself::Let { idx, function }
                if function == applied
                    && slot.idx == idx
                    && slot.depth as usize == self.frames.len() + 1)
        };
        match &e.kind {
            ExprKind::Call(op, args) => {
                matches!(self.itself, Itself::Op(id) if id == *op).then_some(args)
            }
            ExprKind::CallLocal(slot, args) if names(*slot, false) => Some(args),
            ExprKind::App(f, args) => {
                matches!(f.kind, ExprKind::Local(slot) if names(slot, true)).then_some(args)
            }
            _ => None,
        }
    }

    fn visit(&mut self, e: &'p Expr, tail: bool) {
        if let Some(args) = self.call(e) {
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
            return up == depth && slot.idx as usize == i;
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
