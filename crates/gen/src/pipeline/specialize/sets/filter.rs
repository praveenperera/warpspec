//! `{x \in S : P}` and the operators that keep some members of a set

use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, LocalSlot};
use warpspec_value::canon::{CanonValue, Node, ops};

use super::super::entries::SetMaterializationPlan;
use super::super::env::Env;
use super::super::folds::reads_slot;
use super::super::{Before, Halt, MAX_UNROLL, Mode, R, Spec, St, sorts, static_bool, unsupported};
use super::SetVal;
use super::binds::TupleWidth;
use super::each::{RowBody, Rows};
use super::structure::ranked_fields;
use crate::pipeline::DeclineRule;
use crate::pipeline::analysis::{FuncKind, UnionOrder};
use crate::pipeline::core_ir::{
    Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Def, Domain, End, IterPlan, SetOp, SetSource,
    Stmt,
};

impl<'a> Spec<'a> {
    /// Filters a reducible set `base` by membership in a lazy or unknown set `target`, keeping
    /// members inside (`keep_in == true`, for `\cap`) or outside (`keep_in == false`, for `\`)
    pub(in crate::pipeline::specialize) fn filter_by_set_val(
        &mut self,
        base: CoreVal,
        target: &SetVal<'a>,
        keep_in: bool,
        member_kind: FuncKind,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let base = self.enumerable(base, id)?;
        match base {
            CoreVal::Static(s) => {
                let ms = self.set_members(&s, id)?.to_vec();
                if ms.is_empty() {
                    return Ok(CoreVal::Static(s));
                }
                if ms.len() > MAX_UNROLL {
                    let of = RowBody {
                        kind: Collect::Filter,
                        value: &|s, row| {
                            let [x] = <[CoreVal; 1]>::try_from(row).or_else(|_| {
                                unsupported(DeclineRule::OperandSort, "a member of several parts")
                            })?;
                            let inside = s.member_of_operand(x, target, member_kind, st, id)?;
                            Ok(if keep_in { inside } else { s.not(inside) })
                        },
                    };
                    let sets = std::slice::from_ref(&s);
                    return match self.known_rows(&of, sets, usize::MAX, id)? {
                        Rows::Known { kept, failing } => match failing {
                            Some(row) => self.raise_row(&of, row),
                            None => self.op(self.tree.set(kept), id).map(CoreVal::Static),
                        },
                        Rows::Runtime => self.collect_rows(&of, vec![CoreVal::Static(s)], id),
                    };
                }
                let mut kept: Vec<CanonValue> = Vec::new();
                let mut maybe: Vec<(CoreVal, CanonValue)> = Vec::new();
                for m in ms {
                    let inside = self.member_of_operand(
                        CoreVal::Static(m.clone()),
                        target,
                        member_kind,
                        st,
                        id,
                    )?;
                    let keep = if keep_in { inside } else { self.not(inside) };
                    match static_bool(&keep) {
                        Some(true) => kept.push(m),
                        Some(false) => {}
                        None => maybe.push((keep, m)),
                    }
                }
                let base_set = self.op(self.tree.set(kept), id)?;
                let mut acc = CoreVal::Static(base_set);
                let empty = self.op(self.tree.set(Vec::new()), id)?;
                for (c, m) in maybe {
                    let one = self.op(self.tree.set(vec![m]), id)?;
                    let part =
                        self.select(c, CoreVal::Static(one), CoreVal::Static(empty.clone()))?;
                    let sort = sorts::join(&sorts::of(&acc), &sorts::of(&part));
                    acc = self.produce(SetSource::Combine(SetOp::Union, acc, part), sort, id)?;
                }
                Ok(acc)
            }
            domain @ CoreVal::Dynamic(..) => {
                let (bound, x) = self.bound(Domain::Set(domain));
                let elem = bound.sort.clone();
                let plan = IterPlan {
                    bounds: vec![bound],
                };
                let body = self.looped(|s| {
                    s.block(|s| {
                        let inside = s.member_of_operand(x, target, member_kind, st, id)?;
                        Ok(if keep_in { inside } else { s.not(inside) })
                    })
                })?;
                self.produce(
                    SetSource::Comprehension {
                        kind: Collect::Filter,
                        plan,
                        body,
                    },
                    sorts::set(elem),
                    id,
                )
            }
        }
    }

    /// A lazy product enumerated directly by Init never grows a TLC ValueVec. Stream
    /// the rows into the predicate, retaining only the assignments. A failed probe
    /// must leave the original walk in charge of effects and error order.
    pub(in crate::pipeline::specialize) fn product_filter(
        &mut self,
        bind: &'a Bind,
        pred: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<Vec<CanonValue>>> {
        let Some((source, at)) = self.unwrap_set_tracked(st, &bind.set, env) else {
            return Ok(None);
        };
        if !matches!(source.kind, ExprKind::Product(_) | ExprKind::RecordSet(_))
            || !self.enumerates_distinct(st, source, &at)
        {
            return Ok(None);
        }
        self.binds_tuples(st, std::slice::from_ref(bind), env)?;
        let id = Some(source.id());
        let result = self.try_fold(|s| {
            let mut parts = Vec::new();
            if let ExprKind::RecordSet(fields) = &source.kind {
                let mut raw = Vec::new();
                for (name, field) in fields {
                    let rank = s.ranked_name(s.input.program.names.text(*name))?;
                    raw.push((rank, (s.string(*name)?, field)));
                }
                parts.extend(ranked_fields(raw)?.iter().map(|(_, pair)| pair.clone()));
            } else if let ExprKind::Product(xs) = &source.kind {
                for (i, x) in xs.iter().enumerate() {
                    let Ok(index) = i32::try_from(i + 1) else {
                        return Ok(None);
                    };
                    parts.push((s.tree.int(index), x));
                }
            }
            let mut keys = Vec::new();
            let mut choices = Vec::new();
            for (key, x) in parts {
                if !s.form(st, x, &at).lists_canonically() {
                    return Ok(None);
                }
                let block = s.block(|s| s.value(x, &at, st))?;
                let End::Yield(CoreVal::Static(v)) = block.end else {
                    return Ok(None);
                };
                if !block.stmts.is_empty() {
                    return Ok(None);
                }
                keys.push(key);
                choices.push(v);
            }
            let factors = choices
                .iter()
                .rev()
                .map(|v| s.set_members(v, id))
                .collect::<R<Vec<_>>>()?;
            // product_rows advances its first coordinate fastest, TLC its last.
            let rows = match ops::product_rows(factors, s.max_listed(), "an initial product") {
                Ok(rows) => rows,
                Err(stop) => return Ok(Some(Err(stop))),
            };
            let tree = s.tree;
            let mut members = rows
                .map(|row| tree.function(keys.iter().cloned().zip(row.into_iter().rev()).collect()))
                .peekable();
            let Some(Ok(first)) = members.peek() else {
                return Ok(None);
            };
            let sort = sorts::of_value(first);
            let of = RowBody {
                kind: Collect::Filter,
                value: &|s, row| {
                    let bind = std::slice::from_ref(bind);
                    let inner = s.bind_loop(bind, row, TupleWidth::Exact, env, id)?;
                    s.truth(pred, &inner, st, "a set filter's predicate")
                },
            };
            let members = members.map(|member| member.map(|member| vec![member]));
            Ok(match s.shared_rows(&of, &[sort], members, usize::MAX)? {
                Rows::Known {
                    kept,
                    failing: None,
                } => Some(Ok(kept)),
                Rows::Known {
                    failing: Some(_), ..
                }
                | Rows::Runtime => None,
            })
        });
        match result {
            Ok(rows) => self.op(rows.transpose(), id),
            Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(None),
            Err(h @ Halt::Halted(_)) => Err(h),
        }
    }

    /// Stops the run where the members `kept` by `test`, whose fault sites start at `first`,
    /// pass what `plan` leaves room for
    fn check_kept(
        &mut self,
        plan: SetMaterializationPlan,
        kept: &CoreVal,
        (first, test): (usize, &'a Expr),
        id: Option<ExprId>,
    ) -> R<()> {
        // A check after the loop is equivalent only when later tests
        // cannot raise an earlier error or perform an effect.
        if self.b.sites().len() != first || self.facts.effects.at(test.id()).any() {
            return self.require_fit(plan, id);
        }
        self.check_appended(plan, |s| s.set_count(kept, id), id)
    }

    /// What the filter `of` by `pred` keeps of the known set `set`, up to `most` members. A
    /// predicate that reads the same values answers alike wherever it is met again
    fn filtered_rows(
        &mut self,
        of: &RowBody<'_, 'a>,
        (set, most): (&CanonValue, usize),
        (width, pred): (TupleWidth, &'a Expr),
        env: &Env<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<Rows<CanonValue>> {
        let sets = std::slice::from_ref(set);
        if self.facts.effects.at(pred.id()).any() || matches!(st.before, Before::Walked { .. }) {
            return self.known_rows(of, sets, most, id);
        }
        let members = self.set_members(set, id)?;
        let (stage, raising) = (self.stage, self.raising);
        let probe = (self.probes).probe((Collect::Filter, width, pred), env, st, stage, raising);
        if let Some(probe) = &probe
            && let Some(tests) = self.answered(probe, members, st)?
        {
            let Some(tests) = tests else {
                return Ok(Rows::Runtime);
            };
            let passing = members.iter().zip(tests.iter());
            let passing = passing.filter(|(_, test)| matches!(test.node(), Node::Bool(true)));
            return Ok(Rows::Known {
                kept: passing.map(|(member, _)| member.clone()).collect(),
                failing: None,
            });
        }
        let (rows, reads) = self.track_primed_reads(|s| s.known_rows(of, sets, most, id));
        let rows = match rows {
            // a loop tests each member as the run reaches it
            Err(Halt::Decline(_)) if st.mode != Mode::Init => Rows::Runtime,
            rows => rows?,
        };
        let tests = match &rows {
            Rows::Known {
                kept,
                failing: None,
            } if kept.len() < most => {
                let mut kept = kept.iter().peekable();
                let tests = (members.iter()).map(|x| kept.next_if_eq(&x).is_some());
                Some(Some(tests.map(|test| self.tree.bool(test)).collect()))
            }
            Rows::Known { .. } => None,
            Rows::Runtime => Some(None),
        };
        if let (Some(probe), Some(tests)) = (probe, tests)
            && reads.is_empty()
        {
            (self.probes).record(probe, members.to_vec(), tests);
        }
        Ok(rows)
    }

    /// `{E \in SUBSET S : \A e \in E : P}`, where `P` does not name `E`, as `SUBSET {e \in S : P}`:
    /// the members of a subset of `S` all satisfy `P` exactly where it is a subset of those that do.
    /// Several such tests joined by `/\` narrow `S` in turn. None where `S` or a test has no
    /// answer at compile time, where a test fails on a member, which TLC may never reach, and
    /// where TLC would list more subsets than `-maxSetSize` allows
    pub(in crate::pipeline::specialize) fn narrowed_power(
        &mut self,
        (b, p): (&'a Bind, &'a Expr),
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<CanonValue>> {
        let mut tests = Vec::new();
        if b.tuple || !tests_members(p, &mut tests) || tests.is_empty() {
            return Ok(None);
        }
        let whole = LocalSlot { depth: 1, idx: 0 };
        if tests.iter().any(|(_, test)| reads_slot(test, whole))
            || self.facts.effects.at(p.id()).any()
            || self.facts.effects.at(b.set.id()).any()
        {
            return Ok(None);
        }
        let narrowed = self.try_fold(|s| {
            let Some((source, at)) = s.unwrap_set_tracked(st, &b.set, env) else {
                return Ok(None);
            };
            let ExprKind::Builtin(BuiltinId::Subset, args) = &source.kind else {
                return Ok(None);
            };
            let [base] = args.as_slice() else {
                return Ok(None);
            };
            let Some(base) = s.known(base, &at, st)? else {
                return Ok(None);
            };
            let id = Some(p.id());
            let mut members = s.set_members(&base, id)?.to_vec();
            // no test reads the set itself, so any member of the power set stands for it
            let none = s.op(s.tree.set(Vec::new()), id)?;
            let inner = s.bind_context(std::slice::from_ref(b), &[none], env, id)?;
            for (e, test) in tests {
                let of = RowBody {
                    kind: Collect::Filter,
                    value: &|s, row| {
                        let bind = std::slice::from_ref(e);
                        let inner = s.bind_loop(bind, row, TupleWidth::Exact, &inner, id)?;
                        s.truth(test, &inner, st, "a set filter's predicate")
                    },
                };
                let base = s.op(s.tree.set(members), id)?;
                let Rows::Known {
                    kept,
                    failing: None,
                } = s.known_rows(&of, &[base], usize::MAX, id)?
                else {
                    return Ok(None);
                };
                members = kept;
            }
            let listed = u32::try_from(members.len()).ok();
            let listed = listed.and_then(|n| 1u64.checked_shl(n));
            if listed.is_none_or(|n| n > s.vector_limit()) {
                return Ok(None);
            }
            s.op(s.tree.set(members), id).map(Some)
        });
        match narrowed {
            Ok(Some(base)) => self.static_power(&base, Some(b.set.id())).map(Some),
            Ok(None) | Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(None),
            Err(halted @ Halt::Halted(_)) => Err(halted),
        }
    }

    /// The value of a filter `{x \in S : P}` computed whole over its already-evaluated domain
    /// `set`: every member's predicate evaluated in order
    pub(in crate::pipeline::specialize) fn filter_with(
        &mut self,
        b: &'a Bind,
        set: CoreVal,
        p: &'a Expr,
        env: &Env<'a>,
        st: &St,
        e: &'a Expr,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let (one, sets) = (std::slice::from_ref(b), std::slice::from_ref(&set));
        let charge = self.contexts_charge(st, one, sets, env, id)?;
        let class = self.form(st, &b.set, env);
        let width = TupleWidth::of_filter(class);
        // TLC appends each member a filter of a listed set keeps
        let plan = self.materialization(charge, class.reduces() == Some(true), id)?;
        let CoreVal::Static(set) = set else {
            let first_site = self.b.sites().len();
            let output = self.collect_set(
                (Collect::Filter, width),
                (std::slice::from_ref(b), vec![set]),
                p,
                env,
                st,
                id,
            )?;
            self.check_kept(plan, &output, (first_site, p), id)?;
            return Ok(output);
        };
        if self.set_members(&set, id)?.len() > MAX_UNROLL {
            let of = RowBody {
                kind: Collect::Filter,
                value: &|s, row| {
                    let inner = s.bind_loop(std::slice::from_ref(b), row, width, env, id)?;
                    s.truth(p, &inner, st, "a set filter's predicate")
                },
            };
            let most = self.rows_before_stop(plan);
            return match self.filtered_rows(&of, (&set, most), (width, p), env, st, id)? {
                Rows::Known { kept, failing } => {
                    self.check_appended(plan, |s| s.int(kept.len()), id)?;
                    if let Some(row) = failing {
                        return self.raise_row(&of, row);
                    }
                    self.op(self.tree.set(kept), id).map(CoreVal::Static)
                }
                Rows::Runtime => {
                    let first = self.b.sites().len();
                    let kept = self.collect_rows(&of, vec![CoreVal::Static(set)], id)?;
                    self.check_kept(plan, &kept, (first, p), id)?;
                    Ok(kept)
                }
            };
        }
        let ctxs = self.contexts(&[set])?;
        let mut kept: Vec<CanonValue> = Vec::new();
        let mut maybe: Vec<(CoreVal, CanonValue)> = Vec::new();
        let mut size = CoreVal::Static(self.tree.int(0));
        for ctx in ctxs {
            let benv = self.bind_walked(std::slice::from_ref(b), &ctx, width, env, id)?;
            let v = self.truth(p, &benv, st, "a set filter's predicate")?;
            // Check each append before evaluating the next predicate.
            let before = &mut size;
            self.check_appended(
                plan,
                |s| {
                    let added = s.select(v.clone(), s.int(1)?, s.int(0)?)?;
                    *before = s.arith(CoreBinOp::Add, before.clone(), added, id)?;
                    Ok(before.clone())
                },
                id,
            )?;
            let x = ctx.into_iter().next().expect("one bound");
            match static_bool(&v) {
                Some(true) => kept.push(x),
                Some(false) => {}
                None => maybe.push((v, x)),
            }
        }
        let base = self.op(self.tree.set(kept), id)?;
        let mut acc = CoreVal::Static(base);
        let empty = self.op(self.tree.set(Vec::new()), id)?;
        for (c, x) in maybe {
            let one = self.op(self.tree.set(vec![x]), id)?;
            let part = self.select(c, CoreVal::Static(one), CoreVal::Static(empty.clone()))?;
            let sort = sorts::join(&sorts::of(&acc), &sorts::of(&part));
            acc = self.produce(SetSource::Combine(SetOp::Union, acc, part), sort, id)?;
        }
        Ok(acc)
    }
}

/// Whether `p` holds of a set exactly where it holds of each member: `\A e \in E : P` of the set
/// `E` bound next, or several joined by `/\`. `tests` gets each `P` with its bound
fn tests_members<'a>(p: &'a Expr, tests: &mut Vec<(&'a Bind, &'a Expr)>) -> bool {
    if let ExprKind::And(xs) = &p.kind {
        return xs.iter().all(|x| tests_members(x, tests));
    }
    let ExprKind::Quant(true, binds, test) = &p.kind else {
        return false;
    };
    let [e] = binds.as_slice() else {
        return false;
    };
    let ExprKind::Local(LocalSlot { depth: 0, idx: 0 }) = e.set.kind else {
        return false;
    };
    tests.push((e, test));
    true
}

/// A union TLC tests `parts` of in `order`, or in one the syntax does not tell
pub(super) fn union<'a>(order: Option<UnionOrder>, parts: Vec<SetVal<'a>>) -> SetVal<'a> {
    match order {
        Some(order) => SetVal::Union(order.arrange(parts)),
        None => SetVal::Doubtful(Box::new(SetVal::Union(parts))),
    }
}

/// Whether every statement in `stmts` is a pure, non-failing binding that can be dropped once
/// its enclosing membership test folds to a constant Boolean
pub(in crate::pipeline::specialize) fn stmts_pure(stmts: &[Stmt]) -> bool {
    stmts.iter().all(|stmt| match stmt {
        Stmt::Let {
            def: Def::Expr(expr),
            ..
        } => expr_pure(expr),
        Stmt::Let {
            def: Def::ReadRegister { .. },
            ..
        }
        | Stmt::Check { .. }
        | Stmt::Effect { .. }
        | Stmt::If { .. }
        | Stmt::Fold { .. }
        | Stmt::Witness { .. } => false,
    })
}

fn expr_pure(expr: &CoreExpr) -> bool {
    matches!(
        expr,
        CoreExpr::Val(_)
            | CoreExpr::ReadVar(_)
            | CoreExpr::ReadPrime(_)
            | CoreExpr::Unary(
                CoreUnOp::Not | CoreUnOp::Domain | CoreUnOp::Card | CoreUnOp::Len,
                _,
            )
            | CoreExpr::Binary(
                CoreBinOp::Apply
                    | CoreBinOp::Eq
                    | CoreBinOp::Ne
                    | CoreBinOp::Lt
                    | CoreBinOp::Le
                    | CoreBinOp::Gt
                    | CoreBinOp::Ge
                    | CoreBinOp::In
                    | CoreBinOp::SubsetEq
                    | CoreBinOp::And
                    | CoreBinOp::Or,
                _,
                _,
            )
            | CoreExpr::Select { .. }
            | CoreExpr::MakeSeq(_)
            | CoreExpr::MakeRecord(_)
    )
}
