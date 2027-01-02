//! Sequence operators

use crate::pipeline::DeclineRule;
use warpspec_abi::FaultCause;
use warpspec_sema::hir::ExprId;
use warpspec_value::canon::{Node, OpError, OpErrorClass, ops};

use super::super::value::{SEQ_ROOM, all_static};
use super::super::{R, Spec, members, sorts, static_int, unsupported};
use super::unsupported_builtin;
use crate::pipeline::core_ir::{ArenaOp, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, Domain, Sort};

impl<'a> Spec<'a> {
    pub(super) fn is_prefix(
        &mut self,
        prefix: CoreVal,
        seq: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let p = sorts::of(&prefix);
        let q = sorts::of(&seq);
        if [&p, &q]
            .iter()
            .any(|s| matches!(s, Sort::Dynamic | Sort::Symbol))
        {
            return unsupported_builtin(
                DeclineRule::RuntimeOperand,
                "IsPrefix needs known string or sequence kinds",
                id,
            );
        }
        match (p == Sort::Str, q == Sort::Str) {
            (true, true) => self.string_prefix(&prefix, &seq, id),
            (false, false) => self.sequence_prefix(&prefix, &seq, id),
            _ => self.fail(
                FaultCause::ModuleError,
                "IsPrefix expected two sequences or two strings".into(),
                id,
            ),
        }
    }

    /// Strings are interned atoms. Compare their text at specialization time
    /// and emit only the matching pairs from the two finite domains.
    fn string_prefix(&mut self, prefix: &CoreVal, seq: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let p = self.shape(prefix);
        let q = self.shape(seq);
        let Some((ps, qs)) = self.shapes.list(p, 64).zip(self.shapes.list(q, 64)) else {
            return unsupported(
                DeclineRule::RuntimeOperand,
                "IsPrefix on strings without a finite alphabet",
            );
        };
        self.charge(ps.len() * qs.len())?;
        let mut result = self.bool(false);
        for x in ps {
            let Node::Str(a) = x.node() else { continue };
            for y in &qs {
                if let Node::Str(b) = y.node()
                    && b.as_str().starts_with(a.as_str())
                {
                    let left = self.eq(prefix.clone(), CoreVal::Static(x.clone()), id)?;
                    let right = self.eq(seq.clone(), CoreVal::Static(y.clone()), id)?;
                    let both = self.connect(true, left, right);
                    result = self.connect(false, result, both);
                }
            }
        }
        Ok(result)
    }

    fn sequence_prefix(
        &mut self,
        prefix: &CoreVal,
        seq: &CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let sequence_len = |s: &mut Self, v: &CoreVal| {
            let sort = sorts::of(v);
            if is_sequence(&sort) {
                s.length(v, id)
            } else if let Sort::Function { dom, .. } = sort {
                // A packed function need not have an arena handle. Its domain
                // is 1..n exactly when all n distinct keys lie in that range.
                let keys = s.domain(v.clone(), id)?;
                let (n, valid) = if let CoreVal::Static(set) = &keys
                    && let Some(xs) = members(set)
                {
                    let valid = xs.iter().enumerate().all(|(i, x)| {
                        matches!(x.node(), Node::Int(k) if usize::try_from(k) == Ok(i + 1))
                    });
                    (s.int(xs.len())?, s.bool(valid))
                } else {
                    let n = s.cardinality(keys.clone(), id)?;
                    let valid = if *dom == Sort::Int {
                        s.test_members(true, Domain::Set(keys), |s, key| {
                            let lo = s.compare(CoreBinOp::Le, s.int(1)?, key.clone(), id)?;
                            let hi = s.compare(CoreBinOp::Le, key, n.clone(), id)?;
                            Ok(s.connect(true, lo, hi))
                        })?
                    } else {
                        s.eq(n.clone(), s.int(0)?, id)?
                    };
                    (n, valid)
                };
                s.check(
                    valid,
                    FaultCause::ModuleError,
                    "IsPrefix expected a sequence".into(),
                    id,
                )?;
                Ok(n)
            } else {
                s.fail(
                    FaultCause::ModuleError,
                    "IsPrefix expected two sequences or two strings".into(),
                    id,
                )
            }
        };
        let n = sequence_len(self, prefix)?;
        let len = sequence_len(self, seq)?;
        let fits = self.compare(CoreBinOp::Le, n.clone(), len, id)?;
        self.short(true, fits, |s| {
            let same = |s: &mut Self, i: CoreVal| {
                let a = s.apply(prefix.clone(), i.clone(), id)?;
                let b = s.apply(seq.clone(), i, id)?;
                s.eq(a, b, id)
            };
            // Constant positions also preserve the individual sorts of a tuple.
            if let Some(count) = static_int(&n).filter(|&n| n <= 32) {
                let mut ok = s.bool(true);
                for i in 1..=count {
                    ok = s.short(true, ok, |s| same(s, CoreVal::Static(s.tree.int(i))))?;
                }
                return Ok(ok);
            }
            s.test_members(
                true,
                Domain::Interval {
                    lo: s.int(1)?,
                    hi: n,
                },
                same,
            )
        })
    }

    /// `Head(s)` (`head`) or `Tail(s)`, TLC's error on the empty sequence
    pub(super) fn head_tail(&mut self, head: bool, s: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let CoreVal::Static(c) = &s {
            let r = if head {
                ops::head::<_, OpError>(self.tree, c)
            } else {
                ops::tail::<_, OpError>(self.tree, c)
            };
            return self.op(r, id).map(CoreVal::Static);
        }
        let ss = sorts::of(&s);
        if matches!(ss, Sort::Dynamic | Sort::Symbol) {
            let op = if head { ArenaOp::Head } else { ArenaOp::Tail };
            return self.on_arena(op, [s], id);
        }
        // the parts of a tuple have forms of their own
        if let Sort::Tuple(xs) = &ss
            && sorts::has_dynamic(&sorts::apply(&ss))
            && !xs.is_empty()
        {
            let first = self.int(1)?;
            if head {
                return self.apply(s, first, id);
            }
            let parts = (2..=xs.len())
                .map(|i| {
                    let at = self.int(i)?;
                    self.apply(s.clone(), at, id)
                })
                .collect::<R<Vec<_>>>()?;
            return self.make_seq(parts, id);
        }
        if !is_sequence(&ss) {
            return unsupported(
                DeclineRule::OperandSort,
                "Head or Tail of a value whose sort is no sequence",
            );
        }
        let len = self.bind(CoreExpr::Unary(CoreUnOp::Len, s.clone()), Sort::Int);
        let zero = CoreVal::Static(self.tree.int(0));
        let ok = self.bind(CoreExpr::Binary(CoreBinOp::Gt, len, zero), Sort::Bool);
        let what = if head { "Head" } else { "Tail" };
        self.check(
            ok,
            FaultCause::ModuleError,
            format!("Attempted to apply {what} to the empty sequence"),
            id,
        )?;
        // a tuple's tail is shorter than it, so it is a sequence of its parts
        let (op, sort) = if head {
            (CoreUnOp::Head, sorts::apply(&ss))
        } else {
            (CoreUnOp::Tail, Sort::Seq(Box::new(sorts::apply(&ss))))
        };
        if sorts::has_dynamic(&sort) && !self.has_arena() {
            return unsupported(
                DeclineRule::VaryingShape,
                "Head or Tail of a sequence of values of varying shape",
            );
        }
        Ok(self.bind(CoreExpr::Unary(op, s), sort))
    }

    /// `SubSeq(s, m, n)`, its positions walked up to the longest its stored form allows
    pub(super) fn sub_seq(
        &mut self,
        s: CoreVal,
        m: CoreVal,
        n: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let vals = [s, m, n];
        if all_static(&vals).is_some() {
            return self.folded(&vals, "SubSeq", id, |s, v| {
                let m = ops::as_int_in(s.tree, &v[1], "SubSeq", OpErrorClass::Module)
                    .map_err(OpError::Tlc)?;
                let n = ops::as_int_in(s.tree, &v[2], "SubSeq", OpErrorClass::Module)
                    .map_err(OpError::Tlc)?;
                ops::subseq::<_, OpError>(s.tree, &v[0], i64::from(m), i64::from(n))
            });
        }
        let [s, m, n] = vals;
        if matches!(sorts::of(&s), Sort::Dynamic | Sort::Symbol) {
            let m = self.integer(m, FaultCause::ModuleError, id)?;
            let n = self.integer(n, FaultCause::ModuleError, id)?;
            return self.on_arena(ArenaOp::SubSeq, [s, m, n], id);
        }
        if !is_sequence(&sorts::of(&s)) {
            return unsupported(
                DeclineRule::OperandSort,
                "SubSeq of a value whose sort is no sequence",
            );
        }
        let shape = self.shape(&s);
        let cap = self.shapes.run(shape).1;
        let one = CoreVal::Static(self.tree.int(1));
        let len = self.length(&s, id)?;
        // TLC tests that both bounds are integers, in this order, before it returns the empty
        // sequence, and that before it tests either against the domain
        let m = self.integer(m, FaultCause::ModuleError, id)?;
        let n = self.integer(n, FaultCause::ModuleError, id)?;
        let empty = self.compare(CoreBinOp::Gt, m.clone(), n.clone(), id)?;
        let inside = self.short(false, empty.clone(), |b| {
            let from = b.compare(CoreBinOp::Ge, m.clone(), one.clone(), id)?;
            b.short(true, from, |b| b.compare(CoreBinOp::Le, n.clone(), len, id))
        })?;
        self.check(
            inside,
            FaultCause::ModuleError,
            "A bound of SubSeq is outside the domain of its sequence".into(),
            id,
        )?;
        // the bounds of an empty result may lie too far apart to subtract
        let taken = self.cond(
            empty,
            |b| Ok(CoreVal::Static(b.tree.int(0))),
            |b| {
                let span = b.arith(CoreBinOp::Sub, n, m.clone(), id)?;
                b.arith(CoreBinOp::Add, span, one.clone(), id)
            },
        )?;
        self.sequence_walk(taken, cap, id, |b, i, acc| {
            let past = b.arith(CoreBinOp::Add, m.clone(), i, id)?;
            let at = b.arith(CoreBinOp::Sub, past, one.clone(), id)?;
            let x = b.apply(s.clone(), at, id)?;
            b.extend(true, acc, x, id)
        })
    }

    /// `Append(s, x)` (`append`) or `s \o t`
    pub(in crate::pipeline::specialize) fn extend(
        &mut self,
        append: bool,
        x: CoreVal,
        y: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if let (CoreVal::Static(p), CoreVal::Static(q)) = (&x, &y) {
            let added = if append {
                Ok(1)
            } else {
                ops::len(self.tree, q)
            };
            // doubling a constant a few times over fills memory. an operand that has no
            // length fails below
            if let (Ok(n), Ok(added)) = (ops::len(self.tree, p), added)
                && n + added > super::super::MAX_UNROLL
            {
                return super::super::too_large("a sequence", Some(n + added), id);
            }
            let r = if append {
                ops::append::<_, OpError>(self.tree, p, q)
            } else {
                ops::concat::<_, OpError>(self.tree, p, q)
            };
            return self.op(r, id).map(CoreVal::Static);
        }
        let (sx, sy) = (sorts::of(&x), sorts::of(&y));
        let held = |s: &Sort| {
            matches!(s, Sort::Dynamic | Sort::Symbol) || !append && matches!(s, Sort::Str)
        };
        if held(&sx) || !append && held(&sy) {
            let op = if append {
                ArenaOp::Append
            } else {
                ArenaOp::Concat
            };
            return self.on_arena(op, [x, y], id);
        }
        if !is_sequence(&sx) || (!append && !is_sequence(&sy)) {
            return unsupported(
                DeclineRule::OperandSort,
                "Append or \\o of a value whose sort is no sequence",
            );
        }
        // the result's length is the operands' together, so it is a sequence of the elements
        // of both
        let elem = if append {
            sorts::join(&sorts::apply(&sx), &sy)
        } else {
            sorts::join(&sorts::apply(&sx), &sorts::apply(&sy))
        };
        if sorts::has_dynamic(&elem) && !self.has_arena() {
            return unsupported(
                DeclineRule::VaryingShape,
                "a sequence of values of varying shape",
            );
        }
        let whole = Sort::Seq(Box::new(elem.clone()));
        let x = self.convert(x, &whole, id);
        let y = self.convert(y, if append { &elem } else { &whole }, id);
        let op = if append {
            CoreBinOp::Append
        } else {
            CoreBinOp::Concat
        };
        let r = self.bind(CoreExpr::Binary(op, x, y), Sort::Seq(Box::new(elem)));
        if matches!(op, CoreBinOp::Concat | CoreBinOp::Append) {
            let shape = self.shape(&r);
            let most = self.shapes.run(shape).1.filter(|n| *n <= SEQ_ROOM);
            self.joined = self.joined.max(most.unwrap_or(0));
        }
        Ok(r)
    }
}

/// Whether a value of sort `s` is a sequence whose length a run-time `Len` reads
pub(super) fn is_sequence(s: &Sort) -> bool {
    matches!(s, Sort::Seq(_) | Sort::Tuple(_))
}
