//! The operators a resolved program's search reaches

use std::collections::BTreeSet;

use warpspec_sema::hir::{Expr, ExprKind, OpId};
use warpspec_sema::startup::{CompilerInput, StartupMemo};

/// What the search evaluates
pub(crate) struct CallGraph<'p> {
    /// The executable roots, including definitions from captured frames
    pub roots: Vec<&'p Expr>,
    /// Whether the search evaluates the operator, by [`OpId`]
    pub reachable: Vec<bool>,
}

/// Whether startup kept the value of a parameterless operator and every use reads that value, so
/// the search never evaluates its body
pub(crate) fn kept(input: &CompilerInput<'_>, id: OpId) -> bool {
    input.program.ops[id].params.is_empty()
        && !input.program.as_written.reads(id)
        && matches!(
            input.startup.memos.get(id.index()),
            Some(StartupMemo::Folded(Ok(_)))
        )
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
