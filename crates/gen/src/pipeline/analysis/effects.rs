//! Which expressions may perform an effect as the search evaluates them, read from the syntax
//! through every call
//!
//! A call of an operator parameter may run any operator the model passes, so it is taken to
//! do whatever the model does anywhere

use std::collections::HashMap;

use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, LocalSlot, OpId};
use warpspec_sema::startup::CompilerInput;

use super::callgraph::{CallGraph, kept};
use crate::pipeline::types::EffectSummary;

/// The effects of the program, expression by expression
#[derive(Debug, Default)]
pub(crate) struct EffectFacts {
    /// The expressions that may perform an effect, with what they may do
    marked: HashMap<ExprId, EffectSummary>,
    /// What each operator's body may do, by [`OpId`]
    ops: Vec<EffectSummary>,
    /// What the search may do from its roots
    reached: EffectSummary,
}

/// What reading a local name may do
#[derive(Clone, Copy)]
enum Slot {
    Value,
    Operator,
    Definition(EffectSummary),
}

struct Walk {
    facts: EffectFacts,
    /// What the whole model may do, taken for a call of an operator parameter
    whole: EffectSummary,
    frames: Vec<Vec<Slot>>,
}

impl EffectFacts {
    pub fn of<'a>(input: &'a CompilerInput<'a>, graph: &CallGraph<'a>) -> Self {
        let mut whole = EffectSummary::default();
        super::each_reached(input, graph, &mut |_, e| {
            if let ExprKind::Builtin(b, _) = &e.kind {
                whole = whole.join(builtin(*b));
            }
        });
        let ops = vec![EffectSummary::default(); input.program.ops.len()];
        let mut w = Walk {
            facts: EffectFacts {
                ops,
                ..Self::default()
            },
            whole,
            frames: Vec::new(),
        };
        if !whole.any() {
            return w.facts;
        }
        loop {
            let mut grown = false;
            for (id, op) in input.program.ops.iter() {
                if !graph.reachable[id.index()] || kept(input, id) {
                    continue;
                }
                w.frames = vec![params(&op.params)];
                let got = w.visit(&op.body);
                grown |= std::mem::replace(&mut w.facts.ops[id.index()], got) != got;
            }
            if !grown {
                break;
            }
        }
        for root in &graph.roots {
            // a captured frame's names are read as whatever the model may do
            w.frames.clear();
            let got = w.visit(root);
            w.facts.reached = w.facts.reached.join(got);
        }
        w.facts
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

fn params(arities: &[u32]) -> Vec<Slot> {
    let slot = |a: &u32| match a {
        0 => Slot::Value,
        _ => Slot::Operator,
    };
    arities.iter().map(slot).collect()
}

fn builtin(b: BuiltinId) -> EffectSummary {
    let none = EffectSummary::default();
    match b {
        BuiltinId::TlcGet => EffectSummary {
            reads_registers: true,
            ..none
        },
        BuiltinId::TlcSet => EffectSummary {
            writes_registers: true,
            ..none
        },
        BuiltinId::Print | BuiltinId::PrintT => EffectSummary {
            prints: true,
            ..none
        },
        BuiltinId::RandomElement => EffectSummary {
            draws: true,
            ..none
        },
        BuiltinId::JavaTime => EffectSummary {
            unknown_call: true,
            ..none
        },
        _ => EffectSummary {
            unknown_call: b.effect_source().is_some_and(|j| !j.pure()),
            ..none
        },
    }
}

impl Walk {
    fn local(&self, slot: LocalSlot) -> EffectSummary {
        let frame = self
            .frames
            .len()
            .checked_sub(slot.depth as usize + 1)
            .and_then(|i| self.frames[i].get(slot.idx as usize));
        match frame {
            Some(Slot::Value) => EffectSummary::default(),
            Some(Slot::Definition(s)) => *s,
            Some(Slot::Operator) | None => self.whole,
        }
    }

    fn within(&mut self, frames: Vec<Vec<Slot>>, e: &Expr) -> EffectSummary {
        let depth = self.frames.len();
        self.frames.extend(frames);
        let got = self.visit(e);
        self.frames.truncate(depth);
        got
    }

    fn visit(&mut self, e: &Expr) -> EffectSummary {
        let values = |binds: &[Bind]| -> Vec<Vec<Slot>> {
            (binds.iter().map(|b| vec![Slot::Value; b.n as usize])).collect()
        };
        let mut out = match &e.kind {
            ExprKind::Builtin(b, _) => builtin(*b),
            ExprKind::Local(slot) | ExprKind::CallLocal(slot, _) => self.local(*slot),
            ExprKind::Call(op, _) | ExprKind::OpRef(op) => self.facts.op(*op),
            _ => EffectSummary::default(),
        };
        match &e.kind {
            ExprKind::Let(g, body) => {
                let none = EffectSummary::default();
                self.frames.push(vec![Slot::Definition(none); g.defs.len()]);
                let recursive = g.defs.iter().any(|d| d.recursive);
                loop {
                    let mut grown = false;
                    for (i, d) in g.defs.iter().enumerate() {
                        let got = match d.params.is_empty() {
                            true => self.visit(&d.body),
                            false => self.within(vec![params(&d.params)], &d.body),
                        };
                        if let Some(frame) = self.frames.last_mut() {
                            let prev = match frame[i] {
                                Slot::Definition(s) => s,
                                Slot::Value | Slot::Operator => none,
                            };
                            let next = prev.join(got);
                            if next != prev {
                                frame[i] = Slot::Definition(next);
                                grown = true;
                            }
                        }
                    }
                    if !recursive || !grown {
                        break;
                    }
                }
                out = out.join(self.visit(body));
                self.frames.pop();
            }
            ExprKind::Quant(_, binds, body)
            | ExprKind::SetMap(body, binds)
            | ExprKind::FuncCons(binds, body) => {
                for b in binds {
                    out = out.join(self.visit(&b.set));
                }
                out = out.join(self.within(values(binds), body));
            }
            ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
                out = out.join(self.visit(&b.set));
                out = out.join(self.within(values(std::slice::from_ref(b)), body));
            }
            ExprKind::Lambda(l) => {
                let frame = vec![Slot::Value; l.params as usize];
                out = out.join(self.within(vec![frame], &l.body));
            }
            ExprKind::Except(f, ups) => {
                out = out.join(self.visit(f));
                for (path, x) in ups {
                    for el in path {
                        if let warpspec_sema::hir::PathEl::Idx(ix) = el {
                            for i in ix {
                                out = out.join(self.visit(i));
                            }
                        }
                    }
                    out = out.join(self.within(vec![vec![Slot::Value]], x));
                }
            }
            _ => e.each_child(&mut |c| out = out.join(self.visit(c))),
        }
        if out.any() {
            self.facts.marked.insert(e.id(), out);
        }
        out
    }
}
