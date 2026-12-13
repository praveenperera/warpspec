//! Scratch state for range quantifiers, tail calls and ordered witness searches
use super::super::{U64, array};
use super::{Binding, BlockBuilder, Int, R, StageExpr, Ty, Val, Values};
use crate::stage::{
    Level, Stmt,
    expr::{ExprKind, RuntimeOp},
    rec::{DEEP_BIT, MAX_ITERS},
};
use warpspec_lir::build::{LabelHandle, StagedLocal};

impl Values {
    fn words(&self, xs: &[StageExpr]) -> R<Val> {
        Val::array(
            U64,
            xs.iter().map(|x| self.operand(x, U64)).collect::<R<_>>()?,
        )
    }
    pub(super) fn loop_value(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        op: &RuntimeOp,
        s: Val,
        t: Option<Val>,
    ) -> R<Val> {
        match op {
            RuntimeOp::QuantRange {
                forall,
                lo,
                hi,
                guard,
                elem,
                body,
                checks,
                predicate,
            } => {
                let init = Val::u64(u64::from(*forall));
                let run = |b: &mut BlockBuilder<'_, '_>| {
                    let int = Ty::Int(Int::I64);
                    let it = b.let_val("item", self.operand(lo, int.clone())?)?;
                    let end = b.let_val("end", self.operand(hi, int)?)?;
                    let result = b.let_val("quant", init.clone())?;
                    b.infinite_loop(|b| {
                        b.if_then(it.get().gt(end.get())?, |b| b.break_loop())?;
                        let mut vars = self.clone();
                        vars.temps.insert(*elem, it.get());
                        let vars = vars.extend(b, s, t, body)?;
                        for (code, ok) in checks {
                            b.if_then(vars.operand(ok, Ty::Bool)?.eq(Val::bool(false))?, |b| {
                                b.assign_local(&result, Val::u64(code.get()))?;
                                b.break_loop()
                            })?;
                        }
                        if let Some(value) = predicate {
                            b.if_then(
                                vars.operand(value, Ty::Bool)?.ne(Val::bool(*forall))?,
                                |b| {
                                    b.assign_local(&result, Val::u64(u64::from(!*forall)))?;
                                    b.break_loop()
                                },
                            )?;
                        }
                        // stop before incrementing the largest signed integer
                        b.if_then(it.get().eq(end.get())?, |b| b.break_loop())?;
                        b.assign_local(&it, it.get().wrapping_add(Val::i64(1))?)
                    })?;
                    Ok(result.get())
                };
                if let Some(g) = guard {
                    b.if_val(U64, self.operand(g, Ty::Bool)?, run, |_| Ok(init.clone()))
                } else {
                    run(b)
                }
            }
            RuntimeOp::Recur {
                source,
                first,
                body,
                failures,
                stop,
                next,
                guard,
                ..
            } => {
                let w = first.len() as u64;
                let run = |b: &mut BlockBuilder<'_, '_>| {
                    let scratch = b.let_val("scratch", self.words(first)?)?;
                    let flag = b.let_val("flag", Val::u64(0))?;
                    let it = b.let_val("iteration", Val::u64(0))?;
                    b.infinite_loop(|b| {
                        let mut vars = self.clone();
                        vars.bindings
                            .insert(Binding::Scratch(*source), scratch.get());
                        let vars = vars.extend(b, s, t, body)?;
                        for (failed, bit) in failures {
                            b.if_then(vars.operand(failed, Ty::Bool)?, |b| {
                                b.assign_local(&flag, Val::u64(1 << bit))?;
                                b.break_loop()
                            })?;
                        }
                        b.if_then(vars.operand(stop, Ty::Bool)?, |b| b.break_loop())?;
                        b.assign_local(&it, it.get().wrapping_add(Val::u64(1))?)?;
                        b.if_then(it.get().ge(Val::u64(MAX_ITERS))?, |b| {
                            b.assign_local(&flag, Val::u64(1 << DEEP_BIT))?;
                            b.break_loop()
                        })?;
                        b.assign_local(&scratch, vars.words(next)?)
                    })?;
                    let mut out = (0..w)
                        .map(|j| scratch.get().index(Val::u64(j)))
                        .collect::<R<Vec<_>>>()?;
                    out.push(flag.get());
                    Val::array(U64, out)
                };
                if let Some(g) = guard {
                    b.if_val(array(w + 1), self.operand(g, Ty::Bool)?, run, |_| {
                        Ok(Val::fill(Val::u64(0), w + 1))
                    })
                } else {
                    run(b)
                }
            }
            RuntimeOp::Witness {
                cursor: id,
                levels,
                tests,
                body,
                ..
            } => {
                let depth = levels.iter().map(Vec::len).max().unwrap_or_default() as u64;
                let cursor = b.let_val("witness", Val::fill(Val::u64(0), depth))?;
                b.expr_block(U64, |b, exit| {
                    let mut vars = self.clone();
                    vars.bindings.insert(Binding::Witness(*id), cursor.get());
                    vars.reached.clear();
                    let search = Search {
                        levels,
                        tests,
                        body,
                        s,
                        t,
                        exit,
                        cursor,
                    };
                    search.walk(b, &vars, 0, 0..levels.len())?;
                    b.exit_val(exit, Val::u64(0))
                })
            }
            _ => unreachable!(),
        }
    }
}

struct Search<'a> {
    levels: &'a [Vec<Level>],
    tests: &'a [Vec<(StageExpr, u64)>],
    body: &'a [Stmt],
    s: Val,
    t: Option<Val>,
    exit: LabelHandle,
    cursor: StagedLocal,
}
impl Search<'_> {
    fn walk(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        outer: &Values,
        d: usize,
        range: std::ops::Range<usize>,
    ) -> R<()> {
        let mut i = range.start;
        while i < range.end {
            let Some(l) = self.levels[i].get(d) else {
                for (cond, code) in &self.tests[i] {
                    b.if_then(outer.operand(cond, Ty::Bool)?, |b| {
                        b.exit_val(self.exit, Val::u64(*code))
                    })?;
                }
                i += 1;
                continue;
            };
            let mut j = i + 1;
            while j < range.end && self.levels[j].get(d).map(|x| x.id) == Some(l.id) {
                j += 1;
            }
            let at = self.cursor.place().index(Val::u64(d as u64))?;
            b.assign(at.clone(), Val::u64(0))?;
            b.infinite_loop(|b| {
                // inner levels depend on the cursor, so rebind their statements each time
                let mut vars = outer.clone();
                for st in self.body {
                    vars.temps.remove(&st.name());
                }
                let mut vars = vars.extend(b, self.s.clone(), self.t.clone(), self.body)?;
                let on = b.let_val("on", vars.reached(d)?.and(vars.operand(&l.has, Ty::Bool)?)?)?;
                vars.reached.push(on.get());
                self.walk(b, &vars, d + 1, i..j)?;
                let nx = b.if_val(
                    U64,
                    on.get(),
                    |b| match l.next.kind() {
                        ExprKind::Runtime(op, _) => {
                            vars.runtime(b, op, self.s.clone(), self.t.clone())
                        }
                        _ => vars.operand(&l.next, U64),
                    },
                    |_| Ok(Val::u64(0)),
                )?;
                b.assign(at.clone(), nx)?;
                b.if_then(at.get().eq(Val::u64(0))?, |b| b.break_loop())
            })?;
            i = j;
        }
        Ok(())
    }
}

use crate::stage::expr::{Cursor, QuantLoop, QuantMode};

impl Values {
    pub(super) fn quantifier(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        q: &QuantLoop,
        s: Val,
        t: Option<Val>,
    ) -> R<Val> {
        let all = q.mode.all();
        b.expr_block(U64, |b, exit| {
            let result = b.let_val("result", Val::u64(u64::from(all)))?;
            b.if_then(self.operand(&q.open, Ty::Bool)?, |b| {
                QuantSearch {
                    q,
                    s,
                    t,
                    exit,
                    result: &result,
                }
                .walk(b, self.clone(), &q.cursors)
            })?;
            b.exit_val(exit, result.get())
        })
    }
}

struct QuantSearch<'a> {
    q: &'a QuantLoop,
    s: Val,
    t: Option<Val>,
    exit: LabelHandle,
    result: &'a StagedLocal,
}

impl QuantSearch<'_> {
    fn walk(&self, b: &mut BlockBuilder<'_, '_>, mut vars: Values, cursors: &[Cursor]) -> R<()> {
        // TLC varies the first bound fastest; a decision or fault leaves every cursor
        if let Some((c, rest)) = cursors.split_last() {
            return b.for_range_val("cursor", Val::u64(0), vars.operand(&c.end, U64)?, |b, i| {
                vars.temps.insert(c.index, i);
                b.if_then(vars.operand(&c.present, Ty::Bool)?, |b| {
                    self.walk(b, vars, rest)
                })
            });
        }
        let vars = vars.extend(b, self.s.clone(), self.t.clone(), &self.q.statements)?;
        for (code, ok) in self.q.mode.checks() {
            b.if_then(vars.operand(ok, Ty::Bool)?.logical_not()?, |b| {
                b.exit_val(self.exit, Val::u64(code.get()))
            })?;
        }
        let answer = vars.operand(&self.q.answer, Ty::Bool)?;
        match self.q.mode {
            QuantMode::BranchCount { all: false } => b.if_then(answer, |b| {
                b.assign_local(self.result, self.result.get().wrapping_add(Val::u64(1))?)
            }),
            QuantMode::PredicateSearch { all, .. } | QuantMode::BranchCount { all } => b
                .if_then(answer.ne(Val::bool(all))?, |b| {
                    b.exit_val(self.exit, Val::u64(u64::from(!all)))
                }),
        }
    }
}
