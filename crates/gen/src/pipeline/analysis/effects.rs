//! Which expressions may perform an effect as the search evaluates them
//!
//! `warpspec_sema::hir::CallFacts` owns the walk through calls, LET definitions and operator
//! parameters, and `warpspec_sema::builtin::Reach` what each built-in does. This module keeps
//! the part of the answer the compiler asks for ([`EffectSummary`]), by expression

use std::collections::HashMap;

use warpspec_sema::builtin::{CompilerEffect, CompilerNeeds};
use warpspec_sema::hir::{CallFacts, ExprId, OpId};
use warpspec_sema::startup::CompilerInput;

use super::callgraph::{CallGraph, kept};

/// The effects evaluating an expression or operator may perform
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct EffectSummary {
    pub reads_registers: bool,
    pub writes_registers: bool,
    pub prints: bool,
    pub draws: bool,
    pub unknown_call: bool,
}

impl EffectSummary {
    /// Whether any effect is present
    pub const fn any(self) -> bool {
        let Self {
            reads_registers,
            writes_registers,
            prints,
            draws,
            unknown_call,
        } = self;
        reads_registers || writes_registers || prints || draws || unknown_call
    }

    /// Whether it may read registers or the level, and do nothing else
    pub const fn only_reads(self) -> bool {
        let Self {
            reads_registers: _,
            writes_registers,
            prints,
            draws,
            unknown_call,
        } = self;
        !(writes_registers || prints || draws || unknown_call)
    }

    /// What evaluating both may do
    #[must_use]
    pub const fn and(self, other: Self) -> Self {
        Self {
            reads_registers: self.reads_registers || other.reads_registers,
            writes_registers: self.writes_registers || other.writes_registers,
            prints: self.prints || other.prints,
            draws: self.draws || other.draws,
            unknown_call: self.unknown_call || other.unknown_call,
        }
    }

    fn of(needs: CompilerNeeds) -> Self {
        Self {
            reads_registers: needs.has(CompilerEffect::ReadRegister),
            writes_registers: needs.has(CompilerEffect::WriteRegister),
            prints: needs.has(CompilerEffect::Print),
            draws: needs.has(CompilerEffect::Draw),
            unknown_call: needs.has(CompilerEffect::Unknown),
        }
    }
}

/// The effects of the program, expression by expression
#[derive(Debug, Default)]
pub(crate) struct EffectFacts {
    /// The expressions that may perform an effect, with what they may do
    marked: HashMap<ExprId, EffectSummary>,
    /// What each operator the search evaluates may do, by [`OpId`]
    ops: Vec<EffectSummary>,
    /// What the search may do from its roots
    reached: EffectSummary,
}

impl EffectFacts {
    pub fn of(input: &CompilerInput<'_>, graph: &CallGraph<'_>) -> Self {
        let ops = input.program.ops.as_slice();
        let calls = CallFacts::in_search(ops, &graph.written, |id| kept(input, id));
        let mut marked = HashMap::new();
        let mut mark = |id: ExprId, needs: CompilerNeeds| {
            if !needs.is_empty() {
                marked.insert(id, EffectSummary::of(needs));
            }
        };
        let evaluated = |id: OpId| graph.reachable[id.index()] && !kept(input, id);
        let by_op = (input.program.ops.iter())
            .map(|(id, _)| {
                if !evaluated(id) {
                    return EffectSummary::default();
                }
                calls.each_in(id, &mut |e, reach| mark(e.id(), reach.compiler));
                EffectSummary::of(calls.op(id).compiler)
            })
            .collect();
        let mut reached = warpspec_sema::builtin::Reach::default();
        for root in &graph.roots {
            let found = calls.each_within(&root.around, root.expr, &mut |e, reach| {
                mark(e.id(), reach.compiler);
            });
            warpspec_sema::hir::Reached::join(&mut reached, &found);
        }
        Self {
            marked,
            ops: by_op,
            reached: EffectSummary::of(reached.compiler),
        }
    }

    /// What evaluating `e` may do
    pub fn at(&self, id: ExprId) -> EffectSummary {
        self.marked.get(&id).copied().unwrap_or_default()
    }

    /// What evaluating the body of `op` may do
    pub fn op(&self, op: OpId) -> EffectSummary {
        self.ops.get(op.index()).copied().unwrap_or_default()
    }

    /// What the search may do
    pub fn reached(&self) -> EffectSummary {
        self.reached
    }
}
