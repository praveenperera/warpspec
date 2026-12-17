//! Arena construction, ordered folds and effect identities
use super::super::{U32, U64};
use super::{
    BlockBuilder, ExprKind, Int, Intrinsic, R, StageExpr, Ty, Val, Values, failed_handle,
    unsupported,
};
use crate::stage::{
    dynv::{Fold, Walk},
    expr::{Collection, RuntimeOp},
};
use warpspec_lir::ir::ArenaFn as A;

impl Values {
    pub(super) fn effect(&self, b: &mut BlockBuilder<'_, '_>, op: &RuntimeOp) -> R<Val> {
        let (outer, i) = match op {
            RuntimeOp::Iteration(n, outer) => {
                let i = self
                    .iterations
                    .get(n)
                    .ok_or_else(|| unsupported("iteration"))?
                    .clone();
                let Some(outer) = outer else { return Ok(i) };
                (outer, i)
            }
            RuntimeOp::Effect(id, salt) => {
                let ExprKind::Runtime(salt, _) = salt.kind() else {
                    return Err(unsupported("effect salt"));
                };
                let i = self.effect(b, salt)?;
                return mix(b, Val::u64(*id), i);
            }
            _ => return Err(unsupported("effect id")),
        };
        let ExprKind::Runtime(outer, _) = outer.kind() else {
            return Err(unsupported("iteration salt"));
        };
        let id = self.effect(b, outer)?;
        mix(b, id, i)
    }
    pub(super) fn construct(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        c: &Collection,
        guard: Option<&StageExpr>,
    ) -> R<Val> {
        let run = |b: &mut BlockBuilder<'_, '_>| {
            // each buffer is a token the thread owns until a `*_of_vec` call consumes it, so one
            // is made only where that call follows
            let new_buf =
                |b: &mut BlockBuilder<'_, '_>| b.let_val("buf", Val::arena(A::VecNew, vec![])?);
            let (ctor, buf) = match c {
                Collection::PackedSet { table, words } => {
                    let buf = new_buf(b)?;
                    for (base, code, mask) in words {
                        let universe = b.const_val(&format!("UH{table}"))?;
                        let bits =
                            b.let_val("bits", self.operand(code, U64)?.bit_and(Val::u64(*mask))?)?;
                        // visit members in universe order, including after wholly absent words
                        b.while_loop(bits.get().ne(Val::u64(0))?, |b| {
                            let bit = Val::intrinsic(Intrinsic::TrailingZeros, vec![bits.get()])?
                                .cast(Int::U64)?;
                            let index = Val::u64(*base as u64).wrapping_add(bit)?;
                            b.arena_stmt(A::VecPush, vec![buf.get(), universe.index(index)?])?;
                            b.assign_local(
                                &bits,
                                bits.get().bit_and(bits.get().wrapping_sub(Val::u64(1))?)?,
                            )
                        })?;
                    }
                    (A::SetOfVec, buf)
                }
                Collection::Set(xs) | Collection::Seq(xs, _) => {
                    let buf = new_buf(b)?;
                    let len = if let Collection::Seq(_, Some(n)) = c {
                        Some(b.once("len", self.operand(n, U64)?)?)
                    } else {
                        None
                    };
                    for (j, x) in xs.iter().enumerate() {
                        let push = |b: &mut BlockBuilder<'_, '_>| {
                            b.arena_stmt(A::VecPush, vec![buf.get(), self.operand(x, U32)?])
                        };
                        if let Some(n) = &len {
                            b.if_then(n.clone().gt(Val::u64(j as u64))?, push)?;
                        } else {
                            push(b)?;
                        }
                    }
                    if matches!(c, Collection::Set(_)) {
                        (A::SetOfVec, buf)
                    } else {
                        (A::SeqOfVec, buf)
                    }
                }
                Collection::GuardedFunction(xs) => {
                    let buf = new_buf(b)?;
                    for (g, k, x) in xs {
                        b.if_then(self.operand(g, Ty::Bool)?, |b| {
                            b.arena_stmt(
                                A::VecPush2,
                                vec![buf.get(), self.operand(k, U32)?, self.operand(x, U32)?],
                            )
                        })?;
                    }
                    (A::FunOfVec, buf)
                }
                // a code past every arm builds nothing: no buffer is made for it to leave
                Collection::Variant(code, arms) => {
                    let index = self.operand(code, U64)?;
                    return b.if_val(
                        A::RecOfVec.sig().1,
                        index.clone().lt(Val::u64(arms.len() as u64))?,
                        |b| {
                            let buf = new_buf(b)?;
                            for (i, xs) in arms.iter().enumerate() {
                                b.if_then(index.clone().eq(Val::u64(i as u64))?, |b| {
                                    for (k, x) in xs {
                                        b.arena_stmt(
                                            A::VecPush2,
                                            vec![
                                                buf.get(),
                                                self.operand(k, U32)?,
                                                self.operand(x, U32)?,
                                            ],
                                        )?;
                                    }
                                    Ok(())
                                })?;
                            }
                            Val::arena(A::RecOfVec, vec![buf.get()])
                        },
                        // no arm leaves the failed handle, as a failed `gm` operation does
                        |_| Ok(Val::tuple(vec![failed_handle(), Val::bool(false)])),
                    );
                }
                Collection::Record(xs) | Collection::Function(xs) => {
                    let buf = new_buf(b)?;
                    for (k, x) in xs {
                        b.arena_stmt(
                            A::VecPush2,
                            vec![buf.get(), self.operand(k, U32)?, self.operand(x, U32)?],
                        )?;
                    }
                    if matches!(c, Collection::Record(_)) {
                        (A::RecOfVec, buf)
                    } else {
                        (A::FunOfVec, buf)
                    }
                }
            };
            Val::arena(ctor, vec![buf.get()])
        };
        if let Some(g) = guard {
            // a literal its guard skips builds nothing, which no operation may read as a value
            b.if_val(A::SetOfVec.sig().1, self.operand(g, Ty::Bool)?, run, |_| {
                Ok(Val::tuple(vec![failed_handle(), Val::bool(true)]))
            })
        } else {
            run(b)
        }
    }

    pub(super) fn fold(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        op: &RuntimeOp,
        s: Val,
        t: Option<Val>,
    ) -> R<Val> {
        let RuntimeOp::Fold {
            fold,
            decode,
            domain,
            elem,
            body,
            checks,
            flags,
            value,
        } = op
        else {
            unreachable!()
        };
        let open = if *fold == Fold::Select {
            A::Elems
        } else {
            A::Members
        };
        let members = b.let_val(
            "members",
            Val::arena(open, vec![self.operand(domain, U32)?])?,
        )?;
        let slice = members.get().field(0)?;
        let len = slice.clone().field(1)?;
        let init = match fold {
            Fold::All | Fold::Any => Val::bool(*fold == Fold::All),
            Fold::Choose => failed_handle(),
            Fold::Sum => Val::i64(0),
            Fold::Prod(_) => Val::i64(1),
            _ => Val::arena(A::VecNew, vec![])?,
        };
        let acc = b.let_val("acc", init)?;
        let oks = (0..*flags)
            .map(|_| b.let_val("ok", Val::bool(true)))
            .collect::<R<Vec<_>>>()?;
        b.for_range_val("member", Val::u64(0), len.clone(), |b, i| {
            let at = if *fold == Fold::Prod(Walk::FirstThenReverse) {
                Val::select(
                    i.clone().eq(Val::u64(0))?,
                    Val::u64(0),
                    len.wrapping_sub(i.clone())?,
                )?
            } else {
                i.clone()
            };
            let item = b.let_val("item", Val::arena(A::At, vec![slice.field(0)?, at])?)?;
            let mut vars = self.clone();
            vars.temps.insert(*elem, item.get());
            vars.iterations.insert(elem.0, i);
            let vars = vars.extend(b, s, t, body)?;
            let fail = |b: &mut BlockBuilder<'_, '_>, k: usize| {
                b.assign_local(&oks[k], Val::bool(false))?;
                b.break_loop()
            };
            for (c, k) in checks {
                b.guard(vars.operand(c, Ty::Bool)?, |b| fail(b, *k))?;
            }
            let ty = match fold {
                Fold::Sum | Fold::Prod(_) => Ty::Int(Int::I64),
                Fold::Map | Fold::Fun => U32,
                _ => Ty::Bool,
            };
            let v = if *decode {
                let op = if ty == Ty::Bool {
                    A::GetBool
                } else {
                    A::GetInt
                };
                let result =
                    b.let_val("decoded", Val::arena(op, vec![vars.operand(value, U32)?])?)?;
                b.guard(result.get().field(1)?, |b| fail(b, 0))?;
                result.get().field(0)?
            } else {
                vars.operand(value, ty)?
            };
            match fold {
                Fold::All | Fold::Any => b.if_then(v.ne(Val::bool(*fold == Fold::All))?, |b| {
                    b.assign_local(&acc, Val::bool(*fold == Fold::Any))?;
                    b.break_loop()
                }),
                Fold::Choose => b.if_then(v, |b| {
                    b.assign_local(&acc, item.get())?;
                    b.break_loop()
                }),
                Fold::Filter | Fold::Select => {
                    b.if_then(v, |b| b.arena_stmt(A::VecPush, vec![acc.get(), item.get()]))
                }
                Fold::Map => b.arena_stmt(A::VecPush, vec![acc.get(), v]),
                Fold::Fun => b.arena_stmt(A::VecPush2, vec![acc.get(), item.get(), v]),
                Fold::Sum | Fold::Prod(_) => {
                    let (a, x) = (acc.get().cast(Int::I128)?, v.cast(Int::I128)?);
                    let p = if *fold == Fold::Sum {
                        a.wrapping_add(x)?
                    } else {
                        a.wrapping_mul(x)?
                    };
                    let lo = Val::intrinsic(
                        Intrinsic::Max,
                        vec![p, Val::i64(i64::MIN).cast(Int::I128)?],
                    )?;
                    let bounded = Val::intrinsic(
                        Intrinsic::Min,
                        vec![lo, Val::i64(i64::MAX).cast(Int::I128)?],
                    )?;
                    b.assign_local(&acc, bounded.cast(Int::I64)?)?;
                    if *fold != Fold::Sum {
                        b.if_then(acc.get().eq(Val::i64(0))?, |b| b.break_loop())?;
                    }
                    Ok(())
                }
            }
        })?;
        let (result, ok) = match fold {
            Fold::Choose => {
                // no witness leaves the failed handle the accumulator starts from
                (acc.get(), acc.get().ne(failed_handle())?)
            }
            Fold::Filter | Fold::Map | Fold::Fun | Fold::Select => {
                let op = match fold {
                    Fold::Fun => A::FunOfVec,
                    Fold::Select => A::SeqOfVec,
                    _ => A::SetOfVec,
                };
                let out = b.let_val("result", Val::arena(op, vec![acc.get()])?)?;
                (out.get().field(0)?, out.get().field(1)?)
            }
            _ => (acc.get(), Val::bool(true)),
        };
        let mut result = vec![result, members.get().field(1)?, ok];
        result.extend(oks.iter().map(|x| x.get()));
        Ok(Val::tuple(result))
    }
}

fn mix(b: &mut BlockBuilder<'_, '_>, a: Val, i: Val) -> R<Val> {
    let mut z = b.once(
        "salt",
        a.wrapping_mul(Val::u64(0x9e37_79b9_7f4a_7c15))?
            .bit_xor(i.wrapping_add(Val::u64(0xbf58_476d_1ce4_e5b9))?)?,
    )?;
    for (n, c) in [(30, 0xbf58_476d_1ce4_e5b9), (27, 0x94d0_49bb_1331_11eb)] {
        z = b.once(
            "salt",
            z.clone()
                .bit_xor(z.shift_right(Val::u32(n))?)?
                .wrapping_mul(Val::u64(c))?,
        )?;
    }
    z.clone()
        .bit_xor(z.shift_right(Val::u32(31))?)?
        .bit_or(Val::u64(1 << 63))
}

/// Return the first matching code or the sentinel used by the encoding check
pub(super) fn enum_index(b: &mut BlockBuilder<'_, '_>, table: usize, handle: Val) -> R<Val> {
    let universe = b.const_val(&format!("UH{table}"))?;
    let (_, len) = universe
        .ty()
        .array()
        .ok_or_else(|| unsupported("enum universe"))?;
    let at = b.let_val("at", Val::u64(u64::MAX))?;
    b.for_range_val("code", Val::u64(0), Val::u64(len), |b, i| {
        b.if_then(universe.index(i.clone())?.eq(handle)?, |b| {
            b.assign_local(&at, i)?;
            b.break_loop()
        })
    })?;
    Ok(at.get())
}
