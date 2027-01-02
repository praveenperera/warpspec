//! Which definitions an evaluation can use, and whether the values kept for them can still change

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

/// Whether an action can enter a function that startup shares between its uses, where whether
/// TLC built it yet depends on the steps before. Only then does the search need TLC's own order
pub(crate) fn walks_shared_function(m: &Machine<'_>) -> bool {
    let ops = m.prog.hir.ops.defs();
    let reached = Reached::by_search(m);
    let bodies = (0..ops.len()).filter(|&i| reached.holds(i));
    let searched = || searched_exprs(m).chain(bodies.clone().map(|i| &ops[i].body));
    let shares = bodies.clone().any(|i| {
        let held = m.prog.caches[i].memo.borrow();
        held.value().is_some_and(Value::has_opaque_lazy)
    }) || searched().any(|e| reads_recursive_function(ops, e));
    shares && searched().any(|e| applies_as_action(ops, e, &mut vec![false; ops.len()]))
}

/// Whether `e` reads a recursive function definition other than to apply it or take its domain
fn reads_recursive_function(ops: &[OpDef], e: &Expr) -> bool {
    let whole = |e: &Expr| matches!(&e.kind, ExprKind::Call(id, args) if args.is_empty() && ops[id.index()].rec_fn);
    let parts = match &e.kind {
        _ if whole(e) => return true,
        ExprKind::App(f, args) if whole(f) => &args[..],
        ExprKind::Builtin(BuiltinId::Domain, args) if args.iter().all(whole) => &[],
        _ => {
            let mut found = false;
            e.each_child(&mut |child| found = found || reads_recursive_function(ops, child));
            return found;
        }
    };
    parts.iter().any(|e| reads_recursive_function(ops, e))
}

/// Whether walking `e` as an action can reach an application, `seen` the definitions entered
fn applies_as_action(ops: &[OpDef], e: &Expr, seen: &mut [bool]) -> bool {
    use ExprKind::*;
    let entered = |id: OpId, seen: &mut [bool]| {
        !std::mem::replace(&mut seen[id.index()], true)
            && applies_as_action(ops, &ops[id.index()].body, seen)
    };
    match &e.kind {
        App(..) => true,
        Call(id, _) | OpRef(id) if entered(*id, seen) => true,
        Lambda(l) => applies_as_action(ops, &l.body, seen),
        Let(g, body) => {
            g.defs.iter().any(|d| applies_as_action(ops, &d.body, seen))
                || applies_as_action(ops, body, seen)
        }
        If(_, yes, no) => [yes, no]
            .into_iter()
            .any(|e| applies_as_action(ops, e, seen)),
        Case(arms, other) => (arms.iter().map(|(_, e)| e).chain(other.as_deref()))
            .any(|e| applies_as_action(ops, e, seen)),
        And(xs) | Or(xs) | Call(_, xs) | CallLocal(_, xs) => {
            xs.iter().any(|e| applies_as_action(ops, e, seen))
        }
        Compose(a, b) => [a, b].into_iter().any(|e| applies_as_action(ops, e, seen)),
        Quant(_, _, e) | Label(e) | SquareAct(e, _) | AngleAct(e, _) => {
            applies_as_action(ops, e, seen)
        }
        // an ENABLED walks its action wherever it stands
        _ => mentions(e, |e| matches!(e.kind, Enabled(_))),
    }
}

/// Whether a search can observe the TLC runtime, including through a property.
pub(crate) fn observes_runtime(m: &Machine<'_>) -> bool {
    roots_reach(
        m.prog.hir.ops.defs(),
        searched_exprs(m),
        |e| matches!(e.kind, ExprKind::Builtin(b, _) if b.impure()),
    )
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
        let ran = self
            .ops
            .iter()
            .zip(&self.activity)
            .filter_map(|(op, activity)| match activity {
                Activity::Used | Activity::Root => Some(&op.body),
                Activity::Unread => None,
            });
        self.checks.iter().copied().chain(ran)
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

    /// The definitions the search and the finalizers can use, none where the cfg names a
    /// finalizer that no definition computes
    pub(crate) fn by_check(m: &Machine<'_>) -> Option<Self> {
        let finalizers = crate::finalize::Finalizers::resolved_roots(m.prog)?;
        Some(Self::from(m.prog, searched_exprs(m).chain(finalizers)))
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
