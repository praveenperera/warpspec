//! Which constant definitions TLC may build in place before a walk enumerates them
//!
//! TLC computes a parameterless constant definition once and shares the value between its
//! uses. A union or filter it leaves unbuilt (`SetCupValue`, `UnionValue`, `SetPredValue`)
//! enumerates its operands with their repeats until a use compares, counts or fingerprints
//! it (`convertAndCache`), and sorted without repeats after. `member` and `elements` build
//! nothing, so a definition used only for membership and as the set of a quantifier, CHOOSE,
//! map or filter is always enumerated as written

use warpspec_sema::hir::{Expr, ExprKind, OpId};
use warpspec_sema::startup::CompilerInput;

/// The definitions some use in the spec may build in place, by [`OpId`]
#[derive(Debug)]
pub(crate) struct SharedSets {
    built: Vec<bool>,
}

impl SharedSets {
    /// Reads every definition, whether the search reaches it or not: TLC computes an unused
    /// constant definition at startup too
    pub fn of(input: &CompilerInput<'_>) -> Self {
        let ops = &input.program.ops;
        let mut shared = Self {
            built: vec![false; ops.as_slice().len()],
        };
        let plan = input.plan;
        ops.iter()
            .map(|(_, op)| &op.body)
            .chain(plan.checked_exprs())
            .chain(plan.assumes.iter().map(|(_, e)| e))
            .for_each(|e| shared.read(e));
        for op in plan.alias.iter().chain(&plan.postconditions) {
            if let Some(op) = op.op() {
                shared.built[op.index()] = true;
            }
        }
        shared
    }

    /// Whether no use of `op` may build its value in place
    pub fn only_enumerated(&self, op: OpId) -> bool {
        !self.built[op.index()]
    }

    fn read(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Call(op, _) | ExprKind::OpRef(op) => self.built[op.index()] = true,
            ExprKind::In(x, set) | ExprKind::NotIn(x, set) => {
                self.read(x);
                self.read_enumerated(set);
                return;
            }
            ExprKind::Quant(_, binds, body) | ExprKind::SetMap(body, binds) => {
                for bind in binds {
                    self.read_enumerated(&bind.set);
                }
                self.read(body);
                return;
            }
            ExprKind::Choose(bind, body) | ExprKind::SetFilter(bind, body) => {
                self.read_enumerated(&bind.set);
                self.read(body);
                return;
            }
            _ => {}
        }
        e.each_child(&mut |child| self.read(child));
    }

    /// Reads a set TLC only enumerates or tests membership in
    fn read_enumerated(&mut self, set: &Expr) {
        if !matches!(&set.kind, ExprKind::Call(_, args) if args.is_empty()) {
            self.read(set);
        }
    }
}
