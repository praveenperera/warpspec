//! Short-circuit searches over packed state sets

use super::expr::{Cursor, QuantLoop, QuantMode, QuantUse};
use super::*;

impl Cx {
    /// Keep the outer bindings, with checks and statements local to one iteration
    pub(super) fn quant_body(&self) -> Self {
        let mut sub = self.clone();
        sub.stmts = Stmts::default();
        sub.checks = Vec::new();
        sub.narrowing = Vec::new();
        sub.check_ix = HashMap::new();
        sub.check_floor = 0;
        sub.err_at = Vec::new();
        sub.logs = Vec::new();
        sub.conds = Vec::new();
        sub.guard_tmps = HashMap::new();
        sub.raised = 0;
        sub.unlogged = 0;
        sub.used_prime = false;
        sub
    }
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<GenCore<'a>> + Clone>
    Gen<'a, B, C>
{
    /// Try a quantifier without committing effects or bindings from a declined search
    pub(super) fn quant_sets(
        &self,
        cx: &mut Cx,
        env: &Env<'a>,
        mode: QuantUse,
        bounds: &'a [Bound],
        body: &'a Ast,
    ) -> R<Option<V>> {
        if bounds.is_empty()
            || bounds.iter().any(|b| !matches!(b.set, Ast::Ident(_)))
            || self.reaches_rt_ops(body, env)
            || bounds.iter().any(|b| self.reaches_rt_ops(&b.set, env))
        {
            return Ok(None);
        }
        let mut outer = cx.clone();
        let ((result, skipped), effects) = self.pure_probe(|g| {
            let result = g.stage_set_search(&mut outer, env, mode, bounds, body);
            (result, g.skipped_fn_record.get())
        });
        if let (Ok(Some(value)), false, false) = (result, skipped, effects) {
            *cx = outer;
            return Ok(Some(value));
        }
        Ok(None)
    }

    fn stage_set_search(
        &self,
        cx: &mut Cx,
        env: &Env<'a>,
        mode: QuantUse,
        bounds: &'a [Bound],
        body: &'a Ast,
    ) -> R<Option<V>> {
        let mut sets: Vec<Carried<V>> = Vec::new();
        let mut cases = 1usize;
        for b in bounds {
            let set = if b.shares_set {
                sets.last().ok_or("missing shared domain")?.clone()
            } else {
                let v = self.ev(cx, env, &b.set)?;
                if !cx.fn_origins.is_empty() {
                    return Ok(None);
                }
                self.carried_domain(cx, env, &b.set, untagged(&v).clone())
            };
            let size = match set.value() {
                V::Set(u, _) if self.in_tlc_order(&u.list) => u.len(),
                V::Sparse(t, _, slots) if packs_in_tlc_order(t, &self.order) => slots.len(),
                _ => return Ok(None),
            };
            if size == 0 {
                return Ok(None);
            }
            for _ in 0..if b.tuple { 1 } else { b.names.len() } {
                cases = cases.saturating_mul(size);
            }
            sets.push(set);
        }
        if cases <= 8 {
            return Ok(None);
        }
        // unrolling a single comparison with a literal folds it into bit tests
        if let ([bound], [domain], Ast::Bin("=" | "#", a, b)) = (bounds, sets.as_slice(), body)
            && matches!(domain.value(), V::Set(..))
            && !bound.tuple
            && let [name] = bound.names.as_slice()
            && [(a, b), (b, a)].iter().any(|(x, literal)| {
                matches!(x.as_ref(), Ast::Ident(n) if n == name)
                    && matches!(literal.as_ref(), Ast::Num(_) | Ast::Str(_) | Ast::Bool(_))
            })
        {
            return Ok(None);
        }
        let open = self.conds_guard(cx);
        let mut sub = cx.quant_body();
        // replay applies the enclosing error scopes once, including to memoized checks
        sub.pred_scopes.clear();
        sub.demote_module_since = None;
        sub.uncertain_membership_since = None;
        sub.demote_all_since = None;
        let mut inner = env.clone();
        let mut cursors = Vec::new();
        for (b, set) in bounds.iter().zip(&sets) {
            let rep = self.member_rep(None, env, &b.set, MEMBER_REP_DEPTH);
            let owed = set.obligations();
            for group in 0..if b.tuple { 1 } else { b.names.len() } {
                let id = self.tmp.get();
                self.tmp.set(id + 1);
                let index = Temp(id);
                let (end, present, value) = match set.value() {
                    V::Set(u, ws) => {
                        let words = ws
                            .iter()
                            .map(|(w, mask)| Root::from(&w).binary(BinOp::BitAnd, Root::u64(mask)))
                            .collect::<Vec<_>>();
                        let table = self.t(cx, BindTy::Words(words.len()), Root::array(words));
                        let member =
                            self.quant_member(cx, &mut sub, &Root::from(index), &u.list)?;
                        (
                            Root::u64(u.len()),
                            table
                                .index(Root::from(index).binary(BinOp::Shr, 6))
                                .binary(BinOp::Shr, Root::from(index).binary(BinOp::BitAnd, 63))
                                .binary(BinOp::BitAnd, Root::u64(1))
                                .binary(BinOp::Ne, Root::u64(0)),
                            member,
                        )
                    }
                    V::Sparse(t, n, slots) => {
                        let cap = slots.len();
                        let table = self.t(cx, BindTy::Words(cap), Root::array(slots.clone()));
                        let key = self.t(&mut sub, BindTy::U64, table.index(index));
                        let code = Self::code_expr(t, &key)?;
                        let member = self.decode(&mut sub, t, &code)?;
                        (
                            Root::u64(cap),
                            Root::from(&index).binary(BinOp::Lt, Root::from(&n)),
                            member,
                        )
                    }
                    _ => unreachable!(),
                };
                inner = self.bind_member_with_origins(
                    &inner,
                    b,
                    group,
                    0,
                    value,
                    None,
                    None,
                    &OriginTree::default(),
                    rep,
                    owed,
                )?;
                cursors.push(Cursor {
                    index,
                    end: StageExpr::from(end),
                    present: StageExpr::from(present),
                });
            }
        }
        let (QuantUse::Predicate(forall) | QuantUse::Branches(forall)) = mode;
        let mut constant = None;
        let answer = match mode {
            QuantUse::Branches(_) => {
                // an action can fork once per witness, and walks failing instances in
                // a different order. Leave faults and larger products to the action walker
                let m = self.mult(&mut sub, &inner, body)?;
                if !sub.checks.is_empty()
                    || cases > i64::MAX as usize
                    || !matches!(self.irange(&m), Some((0..=1, 0..=1)))
                {
                    return Ok(None);
                }
                Root::from(&int_arg(&m, IntArg::Cast)?).binary(BinOp::Ne, Root::i64(0))
            }
            QuantUse::Predicate(_) => match self
                .ev(&mut sub, &inner, body)
                .and_then(|v| self.expect_bool(&mut sub, v))
            {
                Ok(V::C(Value::Bool(b))) => {
                    constant = Some(b);
                    Root::from(b)
                }
                Ok(v) => bv(&v)?,
                Err(m) if m.is_tlc_error() => {
                    self.check(&mut sub, false.into(), Self::eval_error_check_kind(&m));
                    Root::from(forall)
                }
                Err(m) => return Err(m),
            },
        };
        // a cached function normalized at one member can change a later iteration
        // or an expression after the search. Keep that history in the unrolled path
        let same_norms = match (&sub.fn_norms, &cx.fn_norms) {
            (None, None) => true,
            (Some(a), Some(b)) => Rc::ptr_eq(a, b),
            _ => false,
        };
        if !same_norms
            || sub.assigns.len() != cx.assigns.len()
            || sub.family.len() != cx.family.len()
            || sub.mult.len() != cx.mult.len()
            || sub.failed.is_some()
            || sub.dead
            || sub.arena_calls != cx.arena_calls
            || sub.truncs != cx.truncs
            || sub.checks.iter().any(|(_, k)| *k == Kind::Constrained)
        {
            return Ok(None);
        }
        cx.vars_read.extend(sub.vars_read);
        cx.used_prime |= sub.used_prime;
        cx.primed_seen = sub.primed_seen;
        // a constant predicate depends only on whether every domain has a member
        if let Some(b) = constant
            && sub.checks.is_empty()
        {
            if b == forall {
                return Ok(Some(V::C(Value::Bool(b))));
            }
            let mut any = V::C(Value::Bool(true));
            for (bound, set) in bounds.iter().zip(&sets) {
                if !bound.shares_set {
                    let present = self.set_non_empty(cx, set.value())?;
                    any = self.and(cx, any, present)?;
                }
            }
            return Ok(Some(if forall { self.not(cx, any)? } else { any }));
        }
        if open.is_some() {
            self.mark_guarded();
        }
        let mut failures = Vec::new();
        let loop_mode = match mode {
            QuantUse::Predicate(all) => {
                let mut checks = Vec::new();
                for (ok, kind) in sub.checks.into_iter().filter(|(ok, _)| !ok.is_true()) {
                    let code = expr::QuantFaultCode::encode(checks.len())?;
                    checks.push((code, StageExpr::from(Root::from(&ok))));
                    failures.push((code, kind));
                }
                QuantMode::PredicateSearch { all, checks }
            }
            QuantUse::Branches(all) => {
                debug_assert!(sub.checks.is_empty());
                QuantMode::BranchCount { all }
            }
        };
        let search = StageExpr::quant(QuantLoop {
            mode: loop_mode,
            open: StageExpr::from(open.unwrap_or_else(|| true.into())),
            cursors,
            statements: sub.stmts.into_vec(),
            answer: StageExpr::from(answer),
        });
        let result = Temp(self.tmp.get());
        self.tmp.set(result.0 + 1);
        cx.stmts.push(Stmt::impure(result, BindTy::U64, search));
        for (code, kind) in failures {
            self.check(
                cx,
                Root::from(&result).binary(BinOp::Ne, Root::u64(code.get())),
                kind,
            );
        }
        Ok(Some(match mode {
            QuantUse::Predicate(_) => V::B(self.t(
                cx,
                BindTy::Bool,
                Root::from(&result).binary(BinOp::Eq, Root::u64(1)),
            )),
            QuantUse::Branches(all) => self.ti(
                cx,
                Root::from(&result).cast(Int::I64),
                Some((0, if all { 1 } else { cases as i64 })),
            ),
        }))
    }

    /// Decode a universe position once per iteration, preserving tuple and record structure
    fn quant_member(&self, outer: &mut Cx, cx: &mut Cx, index: &Root, values: &[Value]) -> R<V> {
        if values.len() == 1 {
            return Ok(V::C(values[0].clone()));
        }
        if let Value::Int(lo) = values[0]
            && values.iter().enumerate().all(|(i, v)| {
                lo.checked_add(i as i64)
                    .is_some_and(|x| *v == Value::Int(x))
            })
        {
            let hi = lo + (values.len() - 1) as i64;
            return Ok(self.ti(
                cx,
                Root::from(&index)
                    .cast(Int::I64)
                    .wrapping_add(Root::from(&int_lit(lo))),
                Some((lo, hi)),
            ));
        }
        // keep the code table outside the search so each cursor needs only one load
        let ty = Ty::quant_member_type(&self.order, values)?;
        if let Ty::Enum(u) = &ty {
            return Ok(V::E(u.clone(), index.into()));
        }
        let codes = values
            .iter()
            .map(|v| {
                let bits = self.encode_const(&ty, v)?;
                Ok(Root::u64(bits))
            })
            .collect::<R<Vec<_>>>()?;
        let table = self.t(outer, BindTy::Words(codes.len()), Root::array(codes));
        let raw = self.t(cx, BindTy::U64, table.index(index));
        self.decode(cx, &ty, &raw)
    }
}
