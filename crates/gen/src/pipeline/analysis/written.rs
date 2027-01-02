//! The orders TLC may hold record fields in
//!
//! TLC keeps a record literal in its written order, and `f @@ g` in the operands' order, until
//! something normalizes the value, as storing it in a state or comparing it does. `ToString`
//! writes the order held, which no value here records

use std::collections::BTreeSet;

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, Literal};
use warpspec_sema::startup::CompilerInput;

use super::callgraph::CallGraph;
use super::each_reached;

/// How the search builds records
#[derive(Debug, Default)]
pub(crate) struct WrittenRecords {
    /// The fields of each record literal, as written
    literals: BTreeSet<Vec<String>>,
    /// Whether `@@` or `TLCGet` may give a record with any fields in any order
    any: bool,
}

impl WrittenRecords {
    pub(super) fn of(input: &CompilerInput<'_>, graph: &CallGraph<'_>) -> Self {
        let mut out = Self::default();
        each_reached(input, graph, &mut |_, e| out.add(input, e));
        out
    }

    fn add(&mut self, input: &CompilerInput<'_>, e: &Expr) {
        match &e.kind {
            ExprKind::Record(fs) => {
                let name = |n| input.program.names.text(n).to_string();
                (self.literals).insert(fs.iter().map(|(n, _)| name(*n)).collect());
            }
            ExprKind::Builtin(BuiltinId::AtAt, _) => self.any = true,
            ExprKind::Builtin(BuiltinId::TlcGet, args) => {
                let register = |x: &Expr| matches!(x.kind, ExprKind::Lit(Literal::Int(_)));
                self.any |= !args.iter().all(register);
            }
            _ => {}
        }
    }

    /// Whether `@@` or `TLCGet` may give a record with any fields in any order
    pub(crate) fn any(&self) -> bool {
        self.any
    }

    /// The fields of each record literal, as written
    pub(crate) fn literals(&self) -> impl Iterator<Item = &[String]> {
        self.literals.iter().map(Vec::as_slice)
    }
}
