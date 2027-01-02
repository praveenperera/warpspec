//! Comparison, arithmetic and membership of two operands

use crate::pipeline::DeclineRule;
use warpspec_lir::build::{BlockBuilder, StagedVal, TypedVal};
use warpspec_value::canon::Node;

use super::super::compare::{PackedTuple, eq};
use super::super::mask;
use super::super::mask::Bits;
use super::super::rep::{Rep, meet_rep};
use super::super::stop::{LR, bug, carry};
use super::{Ctx, u64v};
use crate::pipeline::core_ir::{CoreBinOp, CoreVal};
use crate::pipeline::specialize::sorts;
use crate::pipeline::types::Sort;

impl<'m> Ctx<'m> {
    /// A register form that holds both values. One of no sort, such as a member of the empty
    /// sequence, never exists, so its padding takes the form of the other
    pub(super) fn common_rep(&self, (a, left): (&Sort, Rep), (b, right): (&Sort, Rep)) -> LR<Rep> {
        match (a, b) {
            (Sort::Bottom, _) => Ok(right),
            (_, Sort::Bottom) => Ok(left),
            _ => meet_rep(self.u(), self.l.tree, left, right),
        }
    }

    /// Whether `x` and `y` are one member of a listed universe, none where the walk knows no
    /// position of both
    fn same_member(&self, x: &CoreVal, y: &CoreVal) -> LR<Option<StagedVal>> {
        Ok(match (self.member_of(x), self.member_of(y), x, y) {
            (Some((i, a)), Some((j, c)), ..) if i == j => Some(a.eq(c)?),
            (Some((i, at)), None, _, CoreVal::Static(c))
            | (None, Some((i, at)), CoreVal::Static(c), _) => {
                match self.u().universe(i).position(c) {
                    Some(p) => Some(at.eq(u64v(p as u64))?),
                    None => None,
                }
            }
            _ => None,
        })
    }

    pub(super) fn binary(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        op: CoreBinOp,
        x: &CoreVal,
        y: &CoreVal,
    ) -> LR<StagedVal> {
        use CoreBinOp as O;
        match op {
            O::Eq | O::Ne => {
                for operand in [x, y] {
                    if let CoreVal::Dynamic(id, _) = operand
                        && let Some(edit) = self.l.parts.edits.get(id)
                    {
                        let Some(entry) = self.l.vars().entry(edit.var, &edit.key) else {
                            return bug("missing compared sequence entry");
                        };
                        let value = if *id == edit.update {
                            self.operand_in(b, &edit.value, entry.rep)?
                        } else {
                            self.operand_in(b, operand, entry.rep)?
                        };
                        let same = edit.equal(b, self.l.vars(), &self.states, value)?;
                        return Ok(if op == O::Eq {
                            same
                        } else {
                            same.logical_not()?
                        });
                    }
                }
                // both sides in one form, or declined: a constant with no form there is no
                // proof that the values differ
                if let Some(same) = match self.l.parts.compared(self.l.vars(), x, y) {
                    Some(c) => Some(c.emit(b, &self.states, self.l.used)?),
                    None => self.same_member(x, y)?,
                } {
                    return Ok(match op == O::Eq {
                        true => same,
                        false => same.logical_not()?,
                    });
                }
                if let (Ok(rx), Ok(ry)) = (self.rep_of(x), self.rep_of(y)) {
                    let is_empty_seq = |v: &CoreVal| matches!(v, CoreVal::Static(c) if matches!(c.node(), Node::Seq(xs) if xs.is_empty()));
                    let empty_cmp = match (&rx, &ry) {
                        (Rep::Seq(_, spec), _) if is_empty_seq(y) => Some((x, &rx, *spec)),
                        (_, Rep::Seq(_, spec)) if is_empty_seq(x) => Some((y, &ry, *spec)),
                        _ => None,
                    };
                    if let Some((sv_in, srep, spec)) = empty_cmp {
                        let sv = self.operand_in(b, sv_in, srep)?;
                        let len = match spec.pack {
                            Some(id) => self.u().seq_pack(id).len(&sv)?,
                            None => sv.field(0)?,
                        };
                        let same = len.eq(u64v(0))?;
                        return Ok(if op == O::Eq {
                            same
                        } else {
                            same.logical_not()?
                        });
                    }
                    for (seq, sr, tuple, tr) in [(x, &rx, y, &ry), (y, &ry, x, &rx)] {
                        let Some(cmp) = PackedTuple::new(sr, tr, self.u()) else {
                            continue;
                        };
                        let sv = self.operand_in(b, seq, sr)?;
                        let sv = b.share("eq_seq", sv)?;
                        let tv = self.operand_in(b, tuple, tr)?;
                        let tv = b.share("eq_tup", tv)?;
                        let same = cmp.equal(b, &sv, &tv, self.u())?;
                        return Ok(if op == O::Eq {
                            same
                        } else {
                            same.logical_not()?
                        });
                    }
                }
                let r = self.pair_rep(x, y)?;
                let r_eq = if let Rep::Mask(_) = &r {
                    // a member outside the universe is in no set held as bits
                    let (left, x_in) = self.set_bits(b, x, &r)?;
                    let (right, y_in) = self.set_bits(b, y, &r)?;
                    let same = eq(b, &r, &left, &right, self.u())?;
                    [x_in, y_in]
                        .into_iter()
                        .flatten()
                        .try_fold(same, StagedVal::and)?
                } else {
                    let (left, right) = (self.operand_in(b, x, &r)?, self.operand_in(b, y, &r)?);
                    eq(b, &r, &left, &right, self.u())?
                };
                if op == O::Eq {
                    Ok(r_eq)
                } else {
                    Ok(r_eq.logical_not()?)
                }
            }
            O::Lt => Ok(self.int(x)?.lt(self.int(y)?)?),
            O::Le => Ok(self.int(x)?.le(self.int(y)?)?),
            O::Gt => Ok(self.int(x)?.gt(self.int(y)?)?),
            O::Ge => Ok(self.int(x)?.ge(self.int(y)?)?),
            O::Add => Ok(self.int(x)?.wrapping_add(self.int(y)?)?),
            O::Sub => Ok(self.int(x)?.wrapping_sub(self.int(y)?)?),
            O::Mul => Ok(self.int(x)?.wrapping_mul(self.int(y)?)?),
            O::Bit(op) => {
                use crate::pipeline::types::BitOp;
                let x = TypedVal::<i64>::from_val(self.int(x)?)?.cast::<u32>();
                let y = TypedVal::<i64>::from_val(self.int(y)?)?.cast::<u32>();
                let bits = match op {
                    BitOp::And => x & y,
                    BitOp::Or => x | y,
                    BitOp::Xor => x ^ y,
                    BitOp::ShiftRight => x.wrapping_shr(y),
                };
                // even a shift by a multiple of 32 must return a signed IntValue
                Ok(bits.cast::<i32>().cast::<i64>().into_val())
            }
            O::Div => {
                // the check before it rules out a zero divisor, and the division stays total
                // on every input whatever the check proved
                let p = self.int(x)?;
                let q = self.int(y)?;
                let q = StagedVal::select(
                    q.clone()
                        .eq(StagedVal::i64(0))?
                        .or(q.clone().eq(StagedVal::i64(-1))?)?,
                    StagedVal::i64(1),
                    q.clone(),
                )?;
                let neg_one = self.int(y)?.eq(StagedVal::i64(-1))?;
                let q = b.share("divisor", q)?;
                let d = b.share("quotient", p.clone().div_trunc(q.clone())?)?;
                let r = b.share("remainder", p.clone().rem_trunc(q.clone())?)?;
                let adjust = r
                    .clone()
                    .ne(StagedVal::i64(0))?
                    .and(r.lt(StagedVal::i64(0))?.ne(q.lt(StagedVal::i64(0))?)?)?;
                let floor =
                    StagedVal::select(adjust, d.clone().wrapping_sub(StagedVal::i64(1))?, d)?;
                Ok(StagedVal::select(neg_one, p.wrapping_neg()?, floor)?)
            }
            O::Mod => {
                let p = self.int(x)?;
                let q = self.int(y)?;
                let q = StagedVal::select(q.clone().le(StagedVal::i64(0))?, StagedVal::i64(1), q)?;
                let q = b.share("divisor", q)?;
                let r = b.share("remainder", p.rem_trunc(q.clone())?)?;
                Ok(StagedVal::select(
                    r.clone().lt(StagedVal::i64(0))?,
                    r.clone().wrapping_add(q)?,
                    r,
                )?)
            }
            O::In => {
                if let CoreVal::Dynamic(t, _) = y
                    && let Some(f) = self.domains.get(t)
                {
                    return self.has_key(b, f, x);
                }
                if let CoreVal::Static(set) = y
                    && let Some(table) = self.u().table(set)
                {
                    let (found, _) = self.place(b, x, &Rep::Mask(table))?;
                    return Ok(found.unwrap_or_else(|| StagedVal::bool(true)));
                }
                let r = self.rep_of(y)?;
                if let (Rep::Mask(id), Some((held, at))) = (&r, self.member_of(x))
                    && held == *id
                {
                    return Ok(mask::has(&r, self.operand(y, &r)?, &at)?);
                }
                if let Rep::Members(e, _) = &r {
                    let elem_sort = if let Sort::Set(es) = sorts::of(y) {
                        *es
                    } else {
                        Sort::Dynamic
                    };
                    let held = (&elem_sort, (**e).clone());
                    let cmp = self.common_rep((&sorts::of(x), self.rep_of(x)?), held)?;
                    let item = self.operand_in(b, x, &cmp)?;
                    let sv = self.operand_in(b, y, &r)?;
                    let set = b.let_val("haystack", sv)?;
                    if cmp == **e {
                        return self.contains(b, &set, &item, e);
                    }
                    let found = b.let_val("found", StagedVal::bool(false))?;
                    carry(|held| {
                        b.for_range_val("j", u64v(0), set.get().field(0)?, |b, j| {
                            let current = set.get().field(1)?.index(j)?;
                            let current =
                                held.hold(self.coerce_in(b, current, e, &elem_sort, &cmp))?;
                            let same = eq(b, &cmp, &current, &item, self.u())?;
                            b.if_then(same, |b| {
                                b.assign_local(&found, StagedVal::bool(true))?;
                                b.break_loop()
                            })
                        })
                    })?;
                    return Ok(found.get());
                }
                if !matches!(r, Rep::Set(_) | Rep::Mask(_)) {
                    return self.l.no(
                        DeclineRule::IncompatibleRegisterForm,
                        "membership in a value that is no represented set",
                    );
                }
                let set = self.operand(y, &r)?;
                let (found, at) = self.place(b, x, &r)?;
                let held = mask::has(&r, set, &at)?;
                match found {
                    Some(found) => Ok(found.and(held)?),
                    None => Ok(held),
                }
            }
            O::SubsetEq => {
                let r = self.pair_rep(x, y)?;
                if let Rep::Members(e, _) = &r {
                    let lv = self.operand_in(b, x, &r)?;
                    let left = b.let_val("left", lv)?;
                    let rv = self.operand_in(b, y, &r)?;
                    let right = b.let_val("right", rv)?;
                    let ok = b.let_val("subset", StagedVal::bool(true))?;
                    carry(|held| {
                        b.for_range_val("i", u64v(0), left.get().field(0)?, |b, i| {
                            let item = left.get().field(1)?.index(i)?;
                            let found = held.hold(self.contains(b, &right, &item, e))?;
                            b.if_then(found.logical_not()?, |b| {
                                b.assign_local(&ok, StagedVal::bool(false))?;
                                b.break_loop()
                            })
                        })
                    })?;
                    return Ok(ok.get());
                }
                let (left, inside) = self.set_bits(b, x, &r)?;
                // a member of the right side outside the universe is in no left side
                let (right, _) = self.set_bits(b, y, &r)?;
                match (
                    Bits::of(&r, &left, self.u())?,
                    Bits::of(&r, &right, self.u())?,
                ) {
                    (Some(x), Some(y)) => {
                        let within = x.zip(y, |x, y| x.bit_and(y.bit_not()?))?.none()?;
                        Ok(inside.into_iter().try_fold(within, StagedVal::and)?)
                    }
                    _ => self.l.no(
                        DeclineRule::IncompatibleRegisterForm,
                        "\\subseteq of values that are no represented sets",
                    ),
                }
            }
            O::And => Ok(self.boolean(x)?.and(self.boolean(y)?)?),
            O::Or => Ok(self.boolean(x)?.or(self.boolean(y)?)?),
            O::Apply | O::Pow | O::Range | O::Append | O::Concat => self.l.no(
                DeclineRule::RuntimeOperand,
                format!("{op:?} of values computed at run time"),
            ),
        }
    }
}
