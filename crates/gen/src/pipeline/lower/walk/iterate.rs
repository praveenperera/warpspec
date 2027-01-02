//! Loops over the members of a domain, each with what it binds

use warpspec_abi::{BuildOutcome, FaultKind};
use warpspec_lir::build::abi::pack_build;
use warpspec_lir::build::{
    BlockBuilder, BuildResult, StagedLocal, StagedVal, TypedLocal, TypedVal,
};
use warpspec_lir::ir::{ArenaFn, Int, Ty};
use warpspec_value::canon::Node;

use super::super::mask;
use super::super::mask::{Bits, UniverseId};
use super::super::rep::{Kind, Rep, SetRep, ints};
use super::super::state::scalar_rep;
use super::super::stop::{LR, bug, carry};
use super::action::{Delivery, Measurement};
use super::{Course, Ctx, Undecided, Walked, u64v};
use crate::pipeline::core_ir::emission::{Emission, Factor};
use crate::pipeline::core_ir::{
    Action, Bound, CoreBinOp, CoreExpr, CoreVal, Def, Domain, Generated, IterPlan, Seek, Stmt,
    TempId, WitnessPlan,
};
use crate::pipeline::types::Sort;

/// Canonical integer sets are strictly ordered. Only a gapless axis permits
/// direct indexing, and its inclusive width can reach 2^64
pub(super) fn dense_axis(values: &[i64]) -> Option<(i64, i64)> {
    let (&lo, &hi) = (values.first()?, values.last()?);
    (u128::from(hi.abs_diff(lo)) + 1 == values.len() as u128).then_some((lo, hi))
}

/// The place as far from the end of `len` places as `i` is from their start
pub(super) fn mirrored(len: StagedVal, i: StagedVal) -> BuildResult<StagedVal> {
    len.wrapping_sub(u64v(1))?.wrapping_sub(i)
}

/// The witnesses a walk has found
#[derive(Clone)]
pub(super) enum Witnesses {
    /// Whether it found one, past which TLC looks no further
    Any(TypedLocal<bool>),
    /// How many, up to [`MANY`](crate::pipeline::core_ir::MANY)
    Count(StagedLocal),
}

impl<'m> Ctx<'m> {
    pub(in crate::pipeline::lower) fn witness(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        dst: TempId,
        search: &WitnessPlan,
    ) -> LR<()> {
        let name = format!("v{}", dst.0);
        let found = match search.seek {
            Seek::Any => Witnesses::Any(b.let_typed(&name, TypedVal::lit(false))?),
            Seek::Count => Witnesses::Count(b.let_val(&name, StagedVal::i64(0))?),
        };
        let mut cx = self.clone();
        cx.found = Some(found.clone());
        carry(|k| b.block(|b| k.hold(cx.action(b, &search.body))))?;
        let (found, rep) = match &found {
            Witnesses::Any(found) => (found.get().into_val(), Rep::Bool),
            Witnesses::Count(n) => (n.get(), Rep::Int),
        };
        let local = b.let_val("witness", found)?;
        self.bind(dst, local, rep)
    }

    /// The first member of a set held as bits over a listed universe
    pub(super) fn first(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        set: &CoreVal,
    ) -> LR<Option<(UniverseId, StagedVal)>> {
        let rep = self.rep_of(set)?;
        let Rep::Mask(id) = rep else {
            return Ok(None);
        };
        let x = b.share("set", self.operand(set, &rep)?)?;
        let Some(bits) = Bits::of(&rep, &x, self.u())? else {
            return bug("a mask without words");
        };
        // the check before it rules out the empty set
        Ok(Some((id, bits.first()?)))
    }

    /// Runs `body` once per context of `bounds`, the first bound varying fastest, each domain
    /// read before any loop runs. A decided quantifier ends an interval's loop, which no
    /// universe bounds, at once. A backward course visits the same contexts from the last
    pub(super) fn plan(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        bounds: &[Bound],
        course: Course<'_>,
        body: &dyn Fn(&mut Ctx<'m>, &mut BlockBuilder<'_, '_>) -> LR<()>,
    ) -> LR<()> {
        let mut doms = Vec::with_capacity(bounds.len());
        for bound in bounds {
            let walked = match &bound.domain {
                Domain::Set(CoreVal::Static(set)) if let Some(id) = self.u().table(set) => {
                    Walked::Table(id)
                }
                Domain::Set(set) => {
                    let rep = self.rep_of(set)?;
                    if rep == Rep::Handle {
                        let set = self.operand(set, &Rep::Handle)?;
                        let xs = self.arena(b, ArenaFn::Members, vec![set], None)?;
                        Walked::Whole(b.let_val("dom", xs)?)
                    } else {
                        let domain = self.operand(set, &rep)?;
                        Walked::Set(rep, b.let_val("dom", domain)?)
                    }
                }
                Domain::Interval { lo, hi } => {
                    let lo = b.let_val("lo", self.int(lo)?)?;
                    let hi = b.let_val("hi", self.int(hi)?)?;
                    Walked::Interval { lo, hi }
                }
            };
            doms.push((bound.elem, walked));
        }
        self.nest(b, &doms, course, body)
    }

    /// The loops over `doms`, the last outermost
    pub(super) fn nest(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        doms: &[(TempId, Walked)],
        course: Course<'_>,
        body: &dyn Fn(&mut Ctx<'m>, &mut BlockBuilder<'_, '_>) -> LR<()>,
    ) -> LR<()> {
        let Some(((elem, walked), inner)) = doms.split_last() else {
            return body(self, b);
        };
        let (set, mask) = match walked {
            Walked::Set(rep, value) => (rep, value),
            Walked::Whole(xs) => {
                let x = self.clone();
                let back = matches!(course, Course::Backward);
                return self.each_at(b, xs.get(), back, &|b, _, member| {
                    let mut x = x.clone();
                    let local = b.let_val(&format!("v{}", elem.0), member)?;
                    x.bind(*elem, local, Rep::Handle)?;
                    x.nest(b, inner, course, body)
                });
            }
            Walked::Table(id) => {
                let (x, rows) = (self.clone(), self.u().universe(*id).len() as u64);
                return carry(|held| {
                    let next = b.let_val("row", u64v(0))?;
                    let go = next.get().lt(u64v(rows))?;
                    let go = match course {
                        Course::Until(Undecided { acc, open }) => {
                            go.and(acc.get().eq(StagedVal::bool(open))?)?
                        }
                        Course::Whole | Course::Backward => go,
                    };
                    b.while_loop(go, |b| {
                        let at = match course {
                            Course::Whole | Course::Until(_) => next.get(),
                            Course::Backward => mirrored(u64v(rows), next.get())?,
                        };
                        let at = b.let_val("at", at)?;
                        b.assign_local(&next, next.get().wrapping_add(u64v(1))?)?;
                        let mut x = x.clone();
                        held.hold(x.bind_member(b, *elem, *id, at.get()))?;
                        held.hold(x.nest(b, inner, course, body))
                    })
                });
            }
            Walked::Interval { lo, hi } => {
                let mut x = self.clone();
                return carry(|held| {
                    // the cursor stops on the last itself, as one past it may be no integer
                    let more = b.let_val("more", lo.get().le(hi.get())?)?;
                    let (start, step) = match course {
                        Course::Whole | Course::Until(_) => (lo.get(), 1),
                        Course::Backward => (hi.get(), -1),
                    };
                    let next = b.let_val("next", start)?;
                    let go = match course {
                        Course::Until(Undecided { acc, open }) => {
                            more.get().and(acc.get().eq(StagedVal::bool(open))?)?
                        }
                        Course::Whole | Course::Backward => more.get(),
                    };
                    b.while_loop(go, |b| {
                        let i = b.let_val(&format!("v{}", elem.0), next.get())?;
                        let another = match course {
                            Course::Whole | Course::Until(_) => i.get().lt(hi.get())?,
                            Course::Backward => lo.get().lt(i.get())?,
                        };
                        b.assign_local(&more, another)?;
                        b.assign_local(&next, i.get().wrapping_add(StagedVal::i64(step))?)?;
                        held.hold(x.bind(*elem, i, Rep::Int))?;
                        held.hold(x.nest(b, inner, course, body))
                    })
                });
            }
        };
        if let Rep::Members(member, _) = set {
            let mut x = self.clone();
            return carry(|held| {
                let len = mask.get().field(0)?;
                b.for_range_val("i", u64v(0), len.clone(), |b, i| {
                    let at = match course {
                        Course::Whole | Course::Until(_) => i,
                        Course::Backward => mirrored(len, i)?,
                    };
                    let v = mask.get().field(1)?.index(at)?;
                    let local = b.let_val(&format!("v{}", elem.0), v)?;
                    held.hold(x.bind(*elem, local, (**member).clone()))?;
                    held.hold(x.nest(b, inner, course, body))
                })
            });
        }
        let value = mask.get();
        let Some(bits) = Bits::of(set, &value, self.u())? else {
            return bug("loop without a set domain");
        };
        let way = match course {
            Course::Until(Undecided { acc, open }) => {
                mask::Way::While(acc.get().eq(StagedVal::bool(open))?)
            }
            Course::Whole => mask::Way::Up,
            Course::Backward => mask::Way::Down,
        };
        let x = self.clone();
        carry(|held| {
            mask::each(b, &bits, &way, &value, &mut |b, at| {
                let mut x = x.clone();
                match set.as_set() {
                    Some(SetRep::Mask(id)) => held.hold(x.bind_member(b, *elem, id, at))?,
                    Some(SetRep::Bits(k)) => {
                        let local = b.let_val(&format!("v{}", elem.0), x.member(k, &at)?)?;
                        held.hold(x.bind(*elem, local, scalar_rep(k)))?;
                    }
                    Some(SetRep::Members(_)) | None => {
                        return held.hold(bug("a set of bits without a universe"));
                    }
                }
                held.hold(x.nest(b, inner, course, body))
            })
        })
    }

    /// The member at universe position `i` of kind `k`, in register form
    pub(in crate::pipeline::lower) fn member(
        &self,
        k: Kind,
        i: &StagedVal,
    ) -> BuildResult<StagedVal> {
        match k {
            Kind::Bool => i.clone().ne(u64v(0)),
            Kind::Str | Kind::Model | Kind::Symbol => i.clone().cast(Int::U32),
            Kind::Int => {
                let ints = ints(self.u().values(Kind::Int));
                let mut acc = StagedVal::i64(*ints.last().unwrap_or(&0));
                for (j, v) in ints.iter().enumerate().rev().skip(1) {
                    acc =
                        StagedVal::select(i.clone().eq(u64v(j as u64))?, StagedVal::i64(*v), acc)?;
                }
                Ok(acc)
            }
        }
    }

    // actions

    pub(in crate::pipeline::lower) fn slot(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        prefix: &[super::super::Prefix<'_>],
        body: &Emission<'_>,
    ) -> LR<()> {
        match prefix.split_first() {
            None => self.slot_body(b, body),
            Some((super::super::Prefix::Statements(stmts), rest)) => {
                self.stmts(b, stmts)?;
                self.slot(b, rest, body)
            }
            Some((super::super::Prefix::Guard(cond), rest)) => {
                let c = self.boolean(cond)?;
                carry(|k| b.if_then(c, |b| k.hold(self.slot(b, rest, body))))
            }
        }
    }

    /// A pure rectangular loop with one build per context can resume at its
    /// ordinal. Earlier checks passed on the calls that advanced the cursor.
    /// A guard, nested choice or skipped build would invalidate that mapping
    pub(in crate::pipeline::lower) fn seek_product(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        slot: &Emission<'_>,
    ) -> LR<bool> {
        let Emission::Walk(Action::ForEach {
            plan: crate::pipeline::core_ir::LoopPlan::Enumerate(plan),
            body,
        }) = slot
        else {
            return Ok(false);
        };
        let mut end = body.as_ref();
        while let Action::Do(_, rest) = end {
            end = rest;
        }
        if !matches!(end, Action::Generate(Generated::Complete { .. })) {
            return Ok(false);
        }
        let mut axes = Vec::new();
        for bound in &plan.bounds {
            if bound.sort != Sort::Int {
                return Ok(false);
            }
            let (lo, hi) = match &bound.domain {
                Domain::Interval { lo, hi } => (self.int(lo)?, self.int(hi)?),
                Domain::Set(CoreVal::Static(set)) => {
                    let Node::Set(xs) = set.node() else {
                        return Ok(false);
                    };
                    let values = ints(xs);
                    if values.len() != xs.len() {
                        return Ok(false);
                    }
                    let Some((lo, hi)) = dense_axis(&values) else {
                        return Ok(false);
                    };
                    (StagedVal::i64(lo), StagedVal::i64(hi))
                }
                Domain::Set(CoreVal::Dynamic(..)) => return Ok(false),
            };
            axes.push((bound.elem, lo, hi));
        }
        let Delivery::Build(cursor) = self.delivery()?.0 else {
            return bug("a product ordinal outside a build");
        };
        let mut present = StagedVal::bool(true);
        let at = cursor.at.clone();
        let want = cursor.want.get();
        let mut ordinal = want.clone();
        // the first bound varies fastest. Dividing one axis at a time never
        // forms the product, even when it would overflow the cursor
        for (elem, lo, hi) in axes {
            present = present.and(lo.clone().le(hi.clone())?)?;
            let width = hi
                .wrapping_sub(lo.clone())?
                .cast(Int::U64)?
                .wrapping_add(u64v(1))?;
            // a nonempty interval of width zero spans all 2^64 integers
            let full = width.clone().eq(u64v(0))?;
            let divisor = StagedVal::select(full.clone(), u64v(1), width)?;
            let digit = StagedVal::select(
                full.clone(),
                ordinal.clone(),
                ordinal.clone().rem_trunc(divisor.clone())?,
            )?;
            let value = b.let_val("member", lo.wrapping_add(digit.cast(Int::I64)?)?)?;
            self.bind(elem, value, Rep::Int)?;
            ordinal = b
                .let_val(
                    "ordinal",
                    StagedVal::select(full, u64v(0), ordinal.div_trunc(divisor)?)?,
                )?
                .get();
        }
        b.assign_local(&at, want)?;
        let here = present.and(ordinal.eq(u64v(0))?)?;
        carry(|k| b.if_then(here, |b| k.hold(self.action(b, body))))?;
        Ok(true)
    }

    /// Count each axis once instead of walking a product from its start for every copy
    pub(in crate::pipeline::lower) fn slot_body(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        body: &Emission<'_>,
    ) -> LR<()> {
        let repeat = match body {
            Emission::Walk(action) => return self.action(b, action),
            Emission::Packed(repeat) => repeat,
        };
        for read in &repeat.reads {
            self.stmt(b, read)?;
        }
        let cap = TypedVal::lit(u64::from(warpspec_abi::MULT_MAX) + 1);
        let mut copies = TypedVal::lit(u64::from(repeat.copies));
        for &Factor { bound, stmt, cond } in &repeat.factors {
            let count = b.let_typed("matches", TypedVal::lit(0u64))?;
            self.plan(b, std::slice::from_ref(bound), Course::Whole, &|cx, b| {
                cx.stmt(b, stmt)?;
                let yes = TypedVal::<bool>::from_val(cx.boolean(cond)?)?;
                b.assign_typed(
                    &count,
                    count
                        .get()
                        .wrapping_add(yes.select(TypedVal::lit(1u64), TypedVal::lit(0u64))),
                )?;
                Ok(())
            })?;
            // at most 2^30 times a u32. a later empty factor still makes zero
            let product = b.let_typed("product", copies.wrapping_mul(count.get()))?;
            copies = product
                .get()
                .gt(cap.clone())
                .select(cap.clone(), product.get());
        }
        let copies = b.let_typed("copies", copies)?;
        let wide = copies.get().eq(cap);
        let (delivery, t) = self.delivery()?;
        if let Delivery::Build(cursor) = delivery {
            // a build must name a single ordinal so a random draw proves its whole prefix
            let current = TypedVal::<u64>::from_val(cursor.want.get())?;
            let it = cursor.it.clone();
            let t = t.clone();
            return carry(|k| {
                b.if_then(current.clone().lt(copies.get()).into_val(), |b| {
                    let next = current.wrapping_add(TypedVal::lit(1u64));
                    k.hold(self.charge(b, true, next.clone()))?;
                    let more = next.clone().lt(copies.get()).and(!wide.clone());
                    b.assign(
                        it.place().index(u64v(0))?,
                        more.select(next, TypedVal::lit(0u64)).into_val(),
                    )?;
                    k.hold(self.complete(b, repeat.state.iter().copied().map(Some)))?;
                    let count = wide.select(
                        TypedVal::lit(warpspec_abi::MULT_MAX + 1),
                        TypedVal::lit(1u32),
                    );
                    let packed = pack_build(b, TypedVal::lit(warpspec_abi::BUILT), count)?;
                    b.ret(
                        self.l
                            .build_result(packed.cast::<u64>().into_val(), &t, &it),
                    )
                })
            });
        }
        // a buffered search checks invariants only after generation. deliver the first
        // candidate before the fork stop, without materializing the rest of a wide family
        let end = wide.clone().select(TypedVal::lit(1u64), copies.get());
        // all copies are kept. Reserve the family before allocating its first state
        self.charge(b, true, end.clone())?;
        if let Delivery::Measure(meter) = delivery {
            return Ok(b.if_then(wide.into_val(), |b| b.ret(meter.measured(Measurement::End)))?);
        }
        carry(|k| {
            b.for_range("copy", TypedVal::lit(0u64), end, |b, _| {
                k.hold(self.complete(b, repeat.state.iter().copied().map(Some)))?;
                k.hold(self.emit_charged(b, BuildOutcome::Built))
            })?;
            b.if_then(wide.into_val(), |b| {
                k.hold(self.fail_kind(b, FaultKind::EncodingLimit))
            })
        })
    }

    /// Restrict a loop only when its first operation is a total string projection and
    /// an unequal tag contributes nothing. Keep bit positions and the entire body so
    /// later checks, witnesses and uses of both temporaries stay in order
    pub(super) fn tagged_domain(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        plan: &IterPlan,
        guard: Option<(&[Stmt], TempId)>,
    ) -> LR<Option<(TempId, Walked)>> {
        let Some((stmts, guard)) = guard else {
            return Ok(None);
        };
        let [
            Bound {
                elem,
                domain: Domain::Set(set),
                ..
            },
        ] = plan.bounds.as_slice()
        else {
            return Ok(None);
        };

        let [
            Stmt::Let {
                dst: field,
                sort: Sort::Str,
                def:
                    Def::Expr(CoreExpr::Binary(
                        CoreBinOp::Apply,
                        CoreVal::Dynamic(row, _),
                        CoreVal::Static(key),
                    )),
            },
            Stmt::Let {
                dst: test,
                sort: Sort::Bool,
                def:
                    Def::Expr(CoreExpr::Binary(
                        CoreBinOp::Eq,
                        CoreVal::Dynamic(tag, Sort::Str),
                        CoreVal::Static(value),
                    )),
            },
        ] = stmts
        else {
            return Ok(None);
        };
        if row != elem || field != tag || *test != guard {
            return Ok(None);
        }
        let (Node::Str(name), Node::Str(want)) = (key.node(), value.node()) else {
            return Ok(None);
        };
        let rep = self.rep_of(set)?;
        let Rep::Mask(id) = rep else { return Ok(None) };
        let rows = self.u().universe(id).values();
        let mut hits = Vec::new();
        for (i, member) in rows.iter().enumerate() {
            let Node::Rec(fields) = member.node() else {
                return Ok(None);
            };
            let Some((_, v)) = fields.iter().find(|(n, _)| n == name) else {
                return Ok(None);
            };
            let Node::Str(actual) = v.node() else {
                return Ok(None);
            };
            if actual == want {
                hits.push(i);
            }
        }
        let domain = b.share("domain", self.operand(set, &rep)?)?;
        let selected = mask::positions(hits.into_iter(), mask::words(rows.len()))
            .into_iter()
            .enumerate()
            .map(|(i, bits)| domain.clone().index(u64v(i as u64))?.bit_and(u64v(bits)))
            .collect::<BuildResult<_>>()?;
        let mask = b.let_val("candidates", StagedVal::array(Ty::Int(Int::U64), selected)?)?;
        Ok(Some((*elem, Walked::Set(rep, mask))))
    }
}

#[cfg(test)]
mod tests {
    use super::dense_axis;

    #[test]
    fn product_axes_reject_gaps_across_the_integer_range() {
        assert_eq!(dense_axis(&[0, i64::MAX]), None);
        assert_eq!(dense_axis(&[-i64::MAX, i64::MAX]), None);
        assert_eq!(dense_axis(&[i64::MIN, i64::MAX]), None);
        assert_eq!(
            dense_axis(&[i64::MAX - 1, i64::MAX]),
            Some((i64::MAX - 1, i64::MAX))
        );
    }
}
