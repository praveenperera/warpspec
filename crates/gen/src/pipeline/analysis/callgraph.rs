//! The operators a resolved program's search reaches

use std::collections::BTreeSet;

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, OpId, VarId};
use warpspec_sema::plan::StartupStep;
use warpspec_sema::startup::CompilerInput;

/// What the search evaluates
pub(crate) struct CallGraph<'p> {
    /// The executable roots, including definitions from captured frames
    pub roots: Vec<&'p Expr>,
    /// Whether the search evaluates the operator, by [`OpId`]
    pub reachable: Vec<bool>,
}

/// Whether startup kept the value of a parameterless operator, so the search reads that value
/// and never evaluates its body
pub(crate) fn kept(input: &CompilerInput<'_>, id: OpId) -> bool {
    input.program.ops[id].params.is_empty()
        && matches!(input.startup.memos.get(id.index()), Some(Some(Ok(_))))
}

/// Every operator `e` calls or passes, at any depth of its own text
pub(crate) fn refs(e: &Expr, out: &mut BTreeSet<OpId>) {
    match &e.kind {
        ExprKind::Call(id, _) | ExprKind::OpRef(id) => {
            out.insert(*id);
        }
        _ => {}
    }
    e.each_child(&mut |c| refs(c, out));
}

/// A constant union can be walked as written if its only consumer binds a fresh
/// witness and immediately walks it. No other use may build the shared set, even
/// after that walk, since a later state can ask the same ENABLED again
pub(crate) fn private_union<'a>(input: &'a CompilerInput<'_>, source: &Expr) -> Option<&'a Expr> {
    let ExprKind::Call(id, args) = &source.kind else {
        return None;
    };
    let def = &input.program.ops[*id];
    if !args.is_empty()
        || !def.constant
        || !def.startup.keeps_value()
        || !matches!(def.body.kind, ExprKind::Builtin(BuiltinId::Union, _))
        || input
            .plan
            .startup
            .steps
            .iter()
            .any(|step| matches!(step, StartupStep::Substitute(_)))
    {
        return None;
    }

    // a later reference through a name or a compound prime could read the slot
    fn independent(e: &Expr, slot: VarId) -> bool {
        match e.kind {
            ExprKind::Primed(v) => return v != slot,
            ExprKind::Prime(_)
            | ExprKind::Fresh(_)
            | ExprKind::Unchanged(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Local(_)
            | ExprKind::CallLocal(..)
            | ExprKind::Call(..)
            | ExprKind::OpRef(_) => return false,
            _ => {}
        }
        let mut ok = true;
        e.each_child(&mut |x| ok = ok && independent(x, slot));
        ok
    }

    // infix conjunctions nest to the left, while a list can have any number of parts
    fn conjuncts<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
        if let ExprKind::And(parts) = &e.kind {
            for part in parts {
                conjuncts(part, out);
            }
        } else {
            out.push(e);
        }
    }

    fn confined(e: &Expr, id: OpId, source: &Expr, found: &mut bool) -> bool {
        if let ExprKind::Enabled(action) = &e.kind {
            let mut parts = Vec::new();
            conjuncts(action, &mut parts);
            if let [bind, walk, rest @ ..] = parts.as_slice()
                && let ExprKind::Eq(lhs, rhs) = &bind.kind
                && rhs.id() == source.id()
                && let ExprKind::Primed(slot) = lhs.kind
                && let ExprKind::In(target, set) = &walk.kind
                && matches!(target.kind, ExprKind::Primed(v) if v != slot)
                && matches!(set.kind, ExprKind::Primed(v) if v == slot)
            {
                *found = true;
                return rest.iter().all(|x| independent(x, slot));
            }
        }
        if matches!(e.kind, ExprKind::Call(op, _) | ExprKind::OpRef(op) if op == id) {
            return false;
        }
        let mut ok = true;
        e.each_child(&mut |x| ok = ok && confined(x, id, source, found));
        ok
    }

    let mut found = false;
    let confined = input
        .program
        .ops
        .iter()
        .map(|(_, op)| &op.body)
        .chain(input.plan.checked_exprs())
        .chain(input.plan.assumes.iter().map(|(_, expr)| expr))
        .all(|e| confined(e, *id, source, &mut found));
    (confined && found).then_some(&def.body)
}

impl<'p> CallGraph<'p> {
    /// The call graph of `input`'s program, reached from the expressions its search evaluates
    pub fn new(input: &CompilerInput<'_>, roots: Vec<&'p Expr>) -> Self {
        let ops = &input.program.ops;
        let mut reachable = vec![false; ops.len()];
        let mut work = BTreeSet::new();
        for e in &roots {
            refs(e, &mut work);
        }
        while let Some(id) = work.pop_first() {
            // a kept value is read, never computed again
            if !std::mem::replace(&mut reachable[id.index()], true) && !kept(input, id) {
                refs(&ops[id].body, &mut work);
            }
        }
        Self { roots, reachable }
    }
}
