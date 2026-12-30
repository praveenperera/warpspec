//! Drops the bindings nothing reads from a block whose nodes were lifted, where a node a branch
//! no longer needs would run on every path

use std::collections::HashMap;

use super::{
    Action, Block, CoreExpr, CoreVal, Def, Effect, End, FoldPlan, FoldSource, Generated, IterPlan,
    Judge, SetSource, Stmt, TempId, each_operand,
};

/// Drops each binding in `b` nothing reads that `total` says always gives a value
pub(super) fn drop_unread(b: &mut Block, total: &dyn Fn(TempId) -> bool) {
    let mut reads = Reads::default();
    reads.block(b);
    Sweep { reads, total }.block(b);
}

/// How many times each temporary is read
#[derive(Default)]
struct Reads(HashMap<TempId, usize>);

impl Reads {
    fn val(&mut self, v: &CoreVal) {
        if let CoreVal::Dynamic(t, _) = v {
            *self.0.entry(*t).or_default() += 1;
        }
    }

    fn drop(&mut self, v: &CoreVal) {
        if let CoreVal::Dynamic(t, _) = v
            && let Some(n) = self.0.get_mut(t)
        {
            *n = n.saturating_sub(1);
        }
    }

    fn block(&mut self, b: &Block) {
        self.stmts(&b.stmts);
        match &b.end {
            End::Yield(v) => self.val(v),
            End::Raise(_) => {}
            End::If { cond, then, els } => {
                self.val(cond);
                self.block(then);
                self.block(els);
            }
        }
    }

    fn plan(&mut self, plan: &IterPlan) {
        for bound in &plan.bounds {
            bound.domain.operands().for_each(|v| self.val(v));
        }
    }

    fn stmts(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            match s {
                Stmt::Let {
                    def: Def::Expr(expr),
                    ..
                } => {
                    each_operand(expr, &mut |v| self.val(v));
                    if let Some(body) = collected(expr) {
                        self.block(body);
                    }
                }
                Stmt::Let {
                    def: Def::ReadRegister { .. },
                    ..
                } => {}
                Stmt::Check { cond, .. } => self.val(cond),
                Stmt::Effect { effect, .. } => match effect {
                    Effect::Print { value, label } => {
                        self.val(value);
                        self.val(label);
                    }
                    Effect::PrintT { value } | Effect::WriteRegister { value, .. } => {
                        self.val(value);
                    }
                },
                Stmt::If {
                    cond, then, els, ..
                } => {
                    self.val(cond);
                    self.block(then);
                    self.block(els);
                }
                Stmt::Fold { plan, body, .. } => {
                    match plan {
                        FoldPlan::Quantifier { plan, .. } => self.plan(plan),
                        FoldPlan::Value { seed, source, .. } => {
                            self.val(seed);
                            match source {
                                FoldSource::Members(plan) => self.plan(plan),
                                FoldSource::Copies { count, .. } => self.val(count),
                            }
                        }
                    }
                    self.block(body);
                }
                Stmt::Witness { search, .. } => self.action(&search.body),
            }
        }
    }

    fn action(&mut self, a: &Action) {
        match a {
            Action::Disabled | Action::Raise(_) | Action::Found => {}
            Action::Do(stmts, rest) => {
                self.stmts(stmts);
                self.action(rest);
            }
            Action::Choose(xs) => xs.iter().for_each(|x| self.action(x)),
            Action::If { cond, then, els } => {
                self.val(cond);
                self.action(then);
                self.action(els);
            }
            Action::ForEach { plan, body } => {
                self.plan(plan);
                self.action(body);
            }
            Action::Generate(Generated::Intermediate) => {}
            Action::Generate(Generated::Incomplete { assigned, .. }) => {
                assigned.iter().flatten().for_each(|v| self.val(v));
            }
            Action::Generate(Generated::Complete { state, judge }) => {
                state.iter().for_each(|v| self.val(v));
                self.judge(judge);
            }
        }
    }

    fn judge(&mut self, j: &Judge) {
        match j {
            Judge::Constraint { check, .. } => self.judge(check),
            Judge::Keep | Judge::Prune | Judge::Raise(_) => {}
            Judge::Do(stmts, rest) => {
                self.stmts(stmts);
                self.judge(rest);
            }
            Judge::If { cond, then, els } => {
                self.val(cond);
                self.judge(then);
                self.judge(els);
            }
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
                    def: Def::ReadRegister { .. },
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

fn collected(expr: &CoreExpr) -> Option<&Block> {
    match expr {
        CoreExpr::Set(set) => match &set.source {
            SetSource::Comprehension { body, .. } => Some(body),
            SetSource::Listed(_)
            | SetSource::Combine(..)
            | SetSource::Flatten(_)
            | SetSource::Power(_)
            | SetSource::Image { .. } => None,
        },
        CoreExpr::Val(_)
        | CoreExpr::ReadVar(_)
        | CoreExpr::ReadPrime(_)
        | CoreExpr::Unary(..)
        | CoreExpr::Binary(..)
        | CoreExpr::Select { .. }
        | CoreExpr::First(_)
        | CoreExpr::MakeSeq(_)
        | CoreExpr::MakeRecord(_)
        | CoreExpr::Except { .. }
        | CoreExpr::Insert { .. }
        | CoreExpr::Convert { .. }
        | CoreExpr::Arena { .. } => None,
    }
}
