//! Drops the bindings nothing reads from a block whose nodes were lifted, where a node a branch
//! no longer needs would run on every path

use std::collections::HashMap;

use super::visit::{Seen, Visit};
use super::{Block, CoreExpr, CoreVal, Def, End, SetSource, Stmt, TempId, each_operand};

/// Drops each binding in `b` nothing reads that `total` says always gives a value
pub(super) fn drop_unread(b: &mut Block, total: &dyn Fn(TempId) -> bool) {
    let mut reads = Reads::default();
    reads.block(b);
    Sweep { reads, total }.block(b);
}

/// How many times each temporary is read
#[derive(Default)]
struct Reads(HashMap<TempId, usize>);

impl Visit<'_> for Reads {
    fn seen(&mut self, event: Seen<'_>) {
        if let Seen::Val(CoreVal::Dynamic(t, _), _) = event {
            *self.0.entry(*t).or_default() += 1;
        }
    }
}

impl Reads {
    fn drop(&mut self, v: &CoreVal) {
        if let CoreVal::Dynamic(t, _) = v
            && let Some(n) = self.0.get_mut(t)
        {
            *n = n.saturating_sub(1);
        }
    }
}

struct Sweep<'t> {
    reads: Reads,
    total: &'t dyn Fn(TempId) -> bool,
}

impl Sweep<'_> {
    /// Walks backward, so a binding is judged once everything after it was
    fn block(&mut self, b: &mut Block) {
        if let End::If { then, els, .. } = &mut b.end {
            self.block(els);
            self.block(then);
        }
        self.stmts(&mut b.stmts);
    }

    fn stmts(&mut self, stmts: &mut Vec<Stmt>) {
        let mut kept = Vec::with_capacity(stmts.len());
        while let Some(mut s) = stmts.pop() {
            match &mut s {
                Stmt::Let {
                    dst,
                    def: Def::Expr(expr),
                    ..
                } => {
                    let unread = self.reads.0.get(dst).is_none_or(|n| *n == 0);
                    if unread && (self.total)(*dst) {
                        each_operand(expr, &mut |v| self.reads.drop(v));
                        continue;
                    }
                    if let CoreExpr::Set(set) = expr
                        && let SetSource::Comprehension { body, .. } = &mut set.source
                    {
                        self.block(body);
                    }
                }
                Stmt::If { then, els, .. } => {
                    self.block(els);
                    self.block(then);
                }
                Stmt::Fold { body, .. } => self.block(body),
                Stmt::Let {
                    def: Def::ReadRegister { .. } | Def::RegisterSet { .. } | Def::ReadLevel(_),
                    ..
                }
                | Stmt::Check { .. }
                | Stmt::Effect { .. }
                | Stmt::Witness { .. } => {}
            }
            kept.push(s);
        }
        kept.reverse();
        *stmts = kept;
    }
}
