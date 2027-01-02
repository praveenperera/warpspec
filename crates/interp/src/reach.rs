//! Which definitions an evaluation can use, and whether the values kept for them can still change

use warpspec_sema::builtin::{CompilerEffect, Uses};
use warpspec_sema::evaluation::Startup;
use warpspec_sema::hir::{
    self, BuiltinId, CallFacts, CallHost, Expr, ExprKind, LetDef, LetDefinitions, LocalSlot, OpDef,
    OpId, PathEl,
};
use warpspec_tlc_value::order;

use crate::eval::{Fold, Machine, RootEntry};
use crate::load::{Program, PropPart};
use crate::value::{Lazy, Value};

/// The expressions the search evaluates, those of the properties included
pub(crate) fn searched_exprs<'p>(m: &Machine<'p>) -> impl Iterator<Item = &'p Expr> {
    m.checked_exprs()
        .chain(m.prog.prop_parts.iter().map(PropPart::expr))
}

/// Least fixed point of a monotone predicate on mutually recursive definitions.
pub(crate) fn least(n: usize, holds: impl Fn(usize, &[bool]) -> bool) -> Vec<bool> {
    let mut known = vec![false; n];
    loop {
        let mut changed = false;
        for i in 0..n {
            if !known[i] && holds(i, &known) {
                known[i] = true;
                changed = true;
            }
        }
        if !changed {
            return known;
        }
    }
}

/// Syntactic occurrence only. Calls visit their arguments, never their definitions.
pub(crate) fn mentions(e: &Expr, mut test: impl FnMut(&Expr) -> bool) -> bool {
    fn visit(e: &Expr, test: &mut impl FnMut(&Expr) -> bool) -> bool {
        if test(e) {
            return true;
        }
        let mut found = false;
        e.each_child(&mut |child| found = found || visit(child, test));
        found
    }
    visit(e, &mut test)
}

/// A call and a passed operator both reach the named definition.
pub(crate) fn callee(e: &Expr) -> Option<OpId> {
    match e.kind {
        ExprKind::Call(id, _) | ExprKind::OpRef(id) => Some(id),
        _ => None,
    }
}

pub(crate) fn reaches_expr(e: &Expr, hit: &[bool], test: impl Fn(&Expr) -> bool + Copy) -> bool {
    mentions(e, |node| {
        test(node) || callee(node).is_some_and(|id| hit[id.index()])
    })
}

/// Which operators reach an expression `test` picks, directly or through one they call or pass on
pub(crate) fn ops_reaching_expr(ops: &[OpDef], test: impl Fn(&Expr) -> bool) -> Vec<bool> {
    ops_reach(ops, test)
}

/// What each operator reaches of what `direct` reads from one expression. Every definition
/// written in a body counts, and an operator argument counts where it is passed
pub(crate) fn ops_reach<T: hir::Reached>(ops: &[OpDef], direct: impl Fn(&Expr) -> T) -> Vec<T> {
    struct Written<F>(F);

    impl<T: hir::Reached, F: Fn(&Expr) -> T> CallHost for Written<F> {
        type Fact = T;

        fn direct(&self, e: &Expr) -> T {
            (self.0)(e)
        }

        fn unknown(&self) -> T {
            T::default()
        }

        fn enters(&self, _: OpId) -> bool {
            true
        }

        fn lets(&self) -> LetDefinitions {
            LetDefinitions::Written
        }
    }

    CallFacts::of(ops, Written(direct)).into_ops()
}

/// For a single query, visit only reachable definitions, each at most once.
/// The worklist keeps recursive calls off the host stack.
pub(crate) fn roots_reach<'p>(
    ops: &[OpDef],
    roots: impl IntoIterator<Item = &'p Expr>,
    test: impl FnMut(&Expr) -> bool,
) -> bool {
    Reached(vec![false; ops.len()]).walk(ops, roots, |_| None, test)
}

/// Whether a search can observe the TLC runtime, including through a property.
pub(crate) fn observes_runtime(m: &Machine<'_>) -> bool {
    roots_reach(
        m.prog.hir.ops.defs(),
        searched_exprs(m),
        |e| matches!(e.kind, ExprKind::Builtin(b, _) if b.impure()),
    )
}

/// Whether a search draws or uses the host, the run or the behavior. Unlike a print or a
/// register, no compiled search proposes these to the check
pub(crate) fn observes_host(m: &Machine<'_>) -> bool {
    const PROPOSED: Uses = Uses::PRINTS
        .with(Uses::READS_REGISTERS)
        .with(Uses::WRITES_REGISTERS);
    roots_reach(m.prog.hir.ops.defs(), searched_exprs(m), |e| {
        matches!(e.kind, ExprKind::Builtin(b, _) if match b.facts().compiler() {
            CompilerEffect::Draw => true,
            CompilerEffect::Unknown => !b.facts().uses().without(PROPOSED).is_pure(),
            CompilerEffect::Pure
            | CompilerEffect::ReadRegister
            | CompilerEffect::WriteRegister
            | CompilerEffect::Print => false,
        })
    })
}

/// References visible from the environment outside an expression. A LET definition
/// carries its own substitution metadata, even when nothing calls it.
pub(crate) enum ScopedUse<'p> {
    Outer(LocalSlot),
    Global(OpId),
    Definition(&'p LetDef),
    Builtin(BuiltinId),
}

/// Visit uses in source order, subtracting frames introduced inside the expression.
/// Domains and EXCEPT indices are outside the frame their body sees.
pub(crate) fn any_use<'p>(
    e: &'p Expr,
    inner: u32,
    test: &mut impl FnMut(ScopedUse<'p>) -> bool,
) -> bool {
    let mut visit = |child, extra| any_use(child, inner + extra, test);
    match &e.kind {
        ExprKind::Lambda(l) => return visit(&l.body, 1),
        ExprKind::Let(group, body) => {
            return group.defs.iter().any(|d| {
                test(ScopedUse::Definition(d))
                    || any_use(&d.body, inner + 1 + u32::from(!d.params.is_empty()), test)
            }) || any_use(body, inner + 1, test);
        }
        ExprKind::Quant(_, bs, body)
        | ExprKind::FuncCons(bs, body)
        | ExprKind::SetMap(body, bs) => {
            return bs.iter().any(|b| visit(&b.set, 0)) || visit(body, bs.len() as u32);
        }
        ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
            return visit(&b.set, 0) || visit(body, 1);
        }
        ExprKind::Except(base, updates) => {
            return visit(base, 0)
                || updates.iter().any(|(path, x)| {
                    path.iter().any(|part| match part {
                        PathEl::Idx(ix) => ix.iter().any(|i| visit(i, 0)),
                        PathEl::Field(_) => false,
                    }) || visit(x, 1)
                });
        }
        ExprKind::Local(s) | ExprKind::CallLocal(s, _) if s.depth >= inner => {
            if test(ScopedUse::Outer(LocalSlot {
                depth: s.depth - inner,
                ..*s
            })) {
                return true;
            }
        }
        ExprKind::Call(id, _) | ExprKind::OpRef(id) if test(ScopedUse::Global(*id)) => return true,
        ExprKind::Builtin(b, _) if test(ScopedUse::Builtin(*b)) => return true,
        _ => {}
    }
    let mut found = false;
    e.each_child(&mut |c| found = found || any_use(c, inner, test));
    found
}

/// Whether TLC's startup computes `op`, whether or not the check uses it. Any other definition
/// runs only where something that runs uses it: one with parameters, one that reads the state or
/// the run, and a bare literal. TLC 2026.11 prints nothing for an unused
/// `P == PrintT(TLCGet("level"))`
pub(crate) fn computed_at_startup(op: &OpDef) -> bool {
    match op.startup {
        Startup::Value | Startup::Domain => true,
        Startup::PerUse => false,
    }
}

/// Why TLC runs a definition's body
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Activity {
    /// Nothing that runs uses it, so what it says decides nothing
    Unread,
    /// Startup, the search or a finalizer runs something that uses it
    Used,
    /// TLC takes its value whole: a finalizer, or the definition a cfg substitutes for a constant
    Root,
}

/// Every body and expression a run can evaluate, decided once before startup is scheduled.
/// [`Self::bodies`] is the one way to read a program for what it does. It leaves out the
/// definitions nothing runs, so none of them can make a function look shared or a file look
/// written
pub(crate) struct ActiveCode<'p> {
    ops: &'p [OpDef],
    /// By definition id
    activity: Vec<Activity>,
    checks: Vec<&'p Expr>,
}

impl<'p> ActiveCode<'p> {
    /// The code that runs: the written `checks`, what startup computes, and the definitions
    /// `roots`, whose values TLC takes whole
    pub(crate) fn of(ops: &'p [OpDef], checks: Vec<&'p Expr>, roots: &[OpId]) -> Self {
        let mut activity: Vec<Activity> = ops
            .iter()
            .map(|op| match computed_at_startup(op) {
                true => Activity::Used,
                false => Activity::Unread,
            })
            .collect();
        for id in roots {
            activity[id.index()] = Activity::Root;
        }
        let mut code = Self {
            ops,
            activity,
            checks,
        };
        let used = hir::reachable(ops, code.bodies(), |_| true);
        for (activity, used) in code.activity.iter_mut().zip(used) {
            *activity = match (*activity, used) {
                (Activity::Root, _) => Activity::Root,
                (Activity::Used, _) | (Activity::Unread, true) => Activity::Used,
                (Activity::Unread, false) => Activity::Unread,
            };
        }
        code
    }

    /// The whole operator table, which an id indexes
    pub(crate) fn ops(&self) -> &'p [OpDef] {
        self.ops
    }

    pub(crate) fn activity(&self, id: OpId) -> Activity {
        self.activity[id.index()]
    }

    /// Whether a check, a finalizer, a substitution or a definition that `shows` picks reads
    /// each definition, by id. Startup computes a definition none of them reads, and nothing
    /// else ever sees its value
    pub(crate) fn read(&self, shows: impl Fn(OpId) -> bool) -> Vec<bool> {
        let whole: Vec<bool> = (self.activity.iter().enumerate())
            .map(|(i, activity)| match activity {
                Activity::Root => true,
                Activity::Used => shows(OpId::from_index(i)),
                Activity::Unread => false,
            })
            .collect();
        let bodies =
            (self.ops.iter().zip(&whole)).filter_map(|(op, whole)| whole.then_some(&op.body));
        let called = hir::reachable(self.ops, self.checks.iter().copied().chain(bodies), |_| {
            true
        });
        (whole.iter().zip(called))
            .map(|(whole, called)| *whole || called)
            .collect()
    }

    /// The checks, then the body of each definition that runs
    pub(crate) fn bodies(&self) -> impl Iterator<Item = &'p Expr> {
        self.readers().map(|(_, body)| body)
    }

    /// [`Self::bodies`], each with what it is the body of
    pub(crate) fn readers(&self) -> impl Iterator<Item = (Reader, &'p Expr)> {
        let ran =
            self.ops
                .iter()
                .zip(&self.activity)
                .enumerate()
                .filter_map(|(i, (op, activity))| match activity {
                    Activity::Used | Activity::Root => {
                        Some((Reader::Definition(OpId::from_index(i)), &op.body))
                    }
                    Activity::Unread => None,
                });
        self.checks
            .iter()
            .map(|check| (Reader::Check, *check))
            .chain(ran)
    }
}

/// What reads a definition
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Reader {
    /// TLC itself, for a finalizer or a constant the cfg replaces ([`Activity::Root`])
    Tlc,
    /// Init, Next or a check the cfg names
    Check,
    Definition(OpId),
}

/// The constant definitions whose every use in a check tests a member or walks the members one by
/// one, and which are a filter whose test alone has effects. TLC keeps the filter without
/// testing anything, so each use runs the tests again, as evaluating the definition there does
#[derive(Clone, Debug)]
pub(crate) struct Retested(Vec<bool>);

impl Retested {
    /// Those among the definitions `reached` from `roots`, which are all a check evaluates
    fn of<'p>(
        prog: &'p Program,
        reached: &Reached,
        roots: impl IntoIterator<Item = &'p Expr>,
    ) -> Self {
        let ops = prog.hir.ops.defs();
        let has_effects = |e| crate::load::diagnostic_has_effects(e, ops);
        let mut found = Self(
            (ops.iter().zip(&reached.0))
                .map(|(op, reached)| {
                    *reached
                        && op.params.is_empty()
                        && op.startup.keeps_value()
                        && matches!(&unlabelled(&op.body).kind, ExprKind::SetFilter(b, test)
                            if has_effects(test) && !has_effects(&b.set))
                })
                .collect(),
        );
        if found.0.contains(&true) {
            let bodies = (ops.iter().zip(&reached.0)).filter_map(|(op, r)| r.then_some(&op.body));
            for e in roots.into_iter().chain(bodies) {
                found.drop_whole_uses(e);
            }
        }
        found
    }

    /// Leaves out each definition `e` uses other than right of `\in`
    fn drop_whole_uses(&mut self, e: &Expr) {
        if let ExprKind::In(x, set) | ExprKind::NotIn(x, set) = &e.kind
            && let ExprKind::Call(_, args) = &unlabelled(set).kind
            && args.is_empty()
        {
            return self.drop_whole_uses(x);
        }
        if let Some(id) = callee(e) {
            self.0[id.index()] = false;
        }
        e.each_child(&mut |child| self.drop_whole_uses(child));
    }

    pub(crate) fn holds(&self, op: usize) -> bool {
        self.0[op]
    }
}

fn unlabelled(e: &Expr) -> &Expr {
    match &e.kind {
        ExprKind::Label(x) => unlabelled(x),
        _ => e,
    }
}

/// What the search and the finalizers of a check can use
pub(crate) struct CheckUses {
    pub(crate) reached: Reached,
    pub(crate) retested: Retested,
}

impl CheckUses {
    /// None where the cfg names a finalizer that no definition computes
    pub(crate) fn of(m: &Machine<'_>) -> Option<Self> {
        let finalizers = crate::finalize::Finalizers::resolved_roots(m.prog)?;
        let roots: Vec<_> = searched_exprs(m).chain(finalizers).collect();
        let reached = Reached::from(m.prog, roots.iter().copied());
        let retested = Retested::of(m.prog, &reached, roots);
        Some(Self { reached, retested })
    }
}

/// Definitions by id
#[derive(Clone, Debug)]
pub(crate) struct Reached(Vec<bool>);

impl Reached {
    /// Follow calls and operator arguments. Cache checks also follow a recursive
    /// function's saved domain, which the entries read through its owner.
    fn walk<'p>(
        &mut self,
        ops: &[OpDef],
        roots: impl IntoIterator<Item = &'p Expr>,
        owner: impl Fn(OpId) -> Option<OpId>,
        mut test: impl FnMut(&Expr) -> bool,
    ) -> bool {
        let mut pending: Vec<OpId> = Vec::new();
        let mut roots = roots.into_iter();
        loop {
            let e = if let Some(root) = roots.next() {
                root
            } else if let Some(id) = pending.pop() {
                &ops[id.index()].body
            } else {
                return false;
            };
            if mentions(e, |node| {
                let mut next = callee(node);
                while let Some(id) = next {
                    if std::mem::replace(&mut self.0[id.index()], true) {
                        break;
                    }
                    pending.push(id);
                    next = owner(id);
                }
                test(node)
            }) {
                return true;
            }
        }
    }

    /// The definitions evaluating `roots` can use
    pub(crate) fn from<'p>(prog: &Program, roots: impl IntoIterator<Item = &'p Expr>) -> Self {
        let ops = &prog.hir.ops;
        let mut reached = Self(vec![false; ops.len()]);
        reached.walk(
            ops.defs(),
            roots,
            |id| ops.saved_domain_owner(id),
            |_| false,
        );
        reached
    }

    /// The definitions the search can use
    pub(crate) fn by_search(m: &Machine<'_>) -> Self {
        Self::from(m.prog, searched_exprs(m))
    }

    pub(crate) fn holds(&self, op: usize) -> bool {
        self.0[op]
    }

    /// Whether every constant startup evaluated for these definitions has the order TLC keeps it
    /// in for good. A lazy one is made from settled parts, which each machine lists alike
    pub(crate) fn settled(&self, prog: &Program) -> bool {
        let settled = |v: &Value| order::stamp(v).pending() == 0;
        prog.consts.iter().all(settled)
            && prog.caches.iter().enumerate().all(|(i, op)| {
                !self.holds(i)
                    || op.memo.borrow().value().is_none_or(settled)
                        && match &*op.root.borrow() {
                            RootEntry::Value(v) => settled(v),
                            RootEntry::Definition | RootEntry::Function | RootEntry::Withheld => {
                                true
                            }
                        }
            })
    }

    /// Whether no later evaluation of these definitions can compute, list or sort a constant they
    /// share, so each evaluation in one state gives what the last one there gave
    pub(crate) fn fixed(&self, prog: &Program) -> bool {
        prog.consts.iter().all(is_fixed)
            && prog.caches.iter().enumerate().all(|(i, op)| {
                let startup = prog.hir.ops.as_slice()[i].startup;
                !self.holds(i)
                    || match &*op.memo.borrow() {
                        Fold::Pending => !startup.keeps_value(),
                        Fold::Folded(v) => is_fixed(v),
                        Fold::Unfolded => true,
                        Fold::Withheld => false,
                    } && match &*op.rec_dom.borrow() {
                        Fold::Pending => !startup.keeps_domain(),
                        Fold::Folded(sets) => sets.iter().all(is_fixed),
                        Fold::Unfolded => true,
                        Fold::Withheld => false,
                    }
            })
    }
}

/// Whether no evaluation can change what TLC holds of `v`
fn is_fixed(v: &Value) -> bool {
    if let Value::Lazy(l) = v
        && matches!(
            **l,
            Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Any
        )
    {
        return true;
    }
    let stamp = order::stamp(v);
    stamp.pending() == 0 && !stamp.holds_lazy()
}
