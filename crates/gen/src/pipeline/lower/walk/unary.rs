//! Operators of one operand

use crate::pipeline::DeclineRule;
use warpspec_lir::build::{BlockBuilder, StagedVal, TypedVal};
use warpspec_lir::ir::{Int, Ty};
use warpspec_value::canon::CanonValue;

use super::super::mask::{self, Bits, Way, each};
use super::super::state::expand_words;

use super::super::rep::{Keys, Rep, SetRep, index};
use super::super::stop::{LR, bug, carry};
use super::graph::Graph;
use super::{Ctx, u64v};
use crate::pipeline::core_ir::{CoreUnOp, CoreVal, Sort};
use crate::pipeline::specialize::sorts;

impl Ctx<'_> {
    pub(super) fn unary(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        op: CoreUnOp,
        v: &CoreVal,
        rep: &Rep,
    ) -> LR<StagedVal> {
        match op {
            CoreUnOp::Not => Ok(self.boolean(v)?.logical_not()?),
            CoreUnOp::Neg => Ok(self.int(v)?.wrapping_neg()?),
            CoreUnOp::BitNot => {
                let x = TypedVal::<i64>::from_val(self.int(v)?)?.cast::<i32>();
                let distance = x.clone().leading_zeros().wrapping_sub(TypedVal::lit(1));
                let mask = TypedVal::lit(i32::MAX).wrapping_shr(distance);
                Ok((!x & mask).cast::<i64>().into_val())
            }
            CoreUnOp::Card => self.cardinality(b, v),
            CoreUnOp::Domain => self.domain(b, v, rep),
            CoreUnOp::Len => self.length(v),
            CoreUnOp::Head => self.head(b, v, rep),
            CoreUnOp::Tail => self.tail(b, v, rep),
        }
    }

    fn cardinality(&self, b: &mut BlockBuilder<'_, '_>, v: &CoreVal) -> LR<StagedVal> {
        let u = self.u();
        let r = self.rep_of(v)?;
        if matches!(r, Rep::Members(..)) {
            return Ok(self.operand(v, &r)?.field(0)?.cast(Int::I64)?);
        }
        let x = b.share("set", self.operand(v, &r)?)?;
        match Bits::of(&r, &x, u)? {
            Some(bits) => Ok(bits.count()?),
            None => self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "Cardinality of a value that is no represented set",
            ),
        }
    }

    fn domain(&self, b: &mut BlockBuilder<'_, '_>, v: &CoreVal, rep: &Rep) -> LR<StagedVal> {
        match self.rep_of(v)? {
            r @ Rep::Variants(_) => self.variant_domain(v, &r, rep),
            r @ Rep::Fun(..) => self.function_domain(b, v, &r, rep),
            r @ Rep::Graph(..) => self.listed_domain(b, v, &r, rep),
            r @ Rep::Seq(..) => self.sequence_domain(b, v, &r, rep),
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Members(..)
            | Rep::Tuple(_)
            | Rep::Record(_) => self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "DOMAIN of a value that is no represented function",
            ),
        }
    }

    /// The keys of the row a tagged value is in
    fn variant_domain(&self, v: &CoreVal, r: &Rep, rep: &Rep) -> LR<StagedVal> {
        let u = self.u();
        let x = self.operand(v, r)?;
        let Rep::Variants(rows) = r else {
            return bug("a tagged value in another form");
        };
        let mut result = rep.zero(u)?;
        for (tag, row) in rows.iter().enumerate() {
            let Rep::Record(fields) = row else {
                return bug("non-record variant");
            };
            let mut keys = Vec::new();
            for (name, _) in fields {
                let Some(n) = self.l.tree.names().get(name) else {
                    return bug("unranked variant key");
                };
                let Ok(k) = self.l.tree.str(n) else {
                    return bug("invalid variant key");
                };
                keys.push(k);
            }
            let Ok(dom) = self.l.tree.set(keys) else {
                return bug("invalid variant domain");
            };
            let Some(domain) = rep.konst(&dom, u)? else {
                return self.l.no(
                    DeclineRule::IncompatibleRegisterForm,
                    "unrepresented variant domain",
                );
            };
            result = StagedVal::select(
                x.clone().field(0)?.eq(StagedVal::u32(index(tag)?))?,
                domain,
                result,
            )?;
        }
        Ok(result)
    }

    fn function_domain(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        v: &CoreVal,
        r: &Rep,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let u = self.u();
        let &Rep::Fun(k, _) = r else {
            return bug("a function in another form");
        };
        let mask = self.operand(v, r)?.field(0)?;
        let mask = b.share("keys", mask)?;
        let held = u.present(k).bits(&mask)?;
        match (rep, k) {
            (Rep::Members(e, size), _)
                if let Some(table) = u.key_table(k)
                    && **e == *u.universe(table).rep() =>
            {
                let out = b.let_val("domain", rep.zero(u)?)?;
                let count = b.share("len", held.clone().count()?.cast(Int::U64)?)?;
                self.guard_fail(b, count.le(u64v(u64::from(*size)))?, None)?;
                each(b, &held, &Way::Up, &mask, &mut |b, at| {
                    let key = u.universe(table).member(b, &at, u)?;
                    let n = out.get().field(0)?;
                    b.assign(out.place().field(1)?.index(n.clone())?, key)?;
                    b.assign(out.place().field(0)?, n.wrapping_add(u64v(1))?)
                })?;
                Ok(out.get())
            }
            (Rep::Members(..), _) => expand_words(b, held.words(), u.keys(k), rep, u),
            (Rep::Mask(id), _) => {
                let listed = u.universe(*id);
                let mut pairs = Vec::new();
                for (i, key) in u.keys(k).iter().enumerate() {
                    let Some(at) = listed.position(key) else {
                        return bug("a function key outside its sort's universe");
                    };
                    pairs.push((i, at));
                }
                let count = mask::words(listed.len());
                let words = mask::moved(held.words(), pairs.into_iter(), count)?;
                Ok(StagedVal::array(Ty::Int(Int::U64), words)?)
            }
            (Rep::Set(_), Keys::Scalar(_)) => Ok(mask),
            (_, Keys::Scalar(_)) => bug("a function's keys as a set of another form"),
            (_, Keys::Compound(_)) => bug("a set of compound keys as a mask"),
        }
    }

    /// The keys the function `v` lists, which are the members of a set in its order
    fn listed_domain(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        v: &CoreVal,
        r: &Rep,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let u = self.u();
        let Some(graph) = Graph::of(r) else {
            return bug("a function in another form");
        };
        let f = b.share("fun", self.operand(v, r)?)?;
        let n = b.share("len", Graph::len(&f)?)?;
        let out = b.let_val("domain", rep.zero(u)?)?;
        if let Rep::Members(e, size) = rep
            && **e == *graph.key
        {
            self.guard_fail(b, n.clone().le(u64v(u64::from(*size)))?, None)?;
            carry(|held| {
                b.for_range_val("i", u64v(0), n.clone(), |b, i| {
                    let key = held.hold(Graph::key_at(&f, i.clone()))?;
                    b.assign(out.place().field(1)?.index(i)?, key)
                })
            })?;
            b.assign(out.place().field(0)?, n)?;
            return Ok(out.get());
        }
        let elem = self.elem_rep(rep)?;
        carry(|held| {
            b.for_range_val("i", u64v(0), n, |b, i| {
                let key = held.hold(Graph::key_at(&f, i))?;
                let key = b.share("key", key)?;
                held.hold(self.collect_value(b, &out, rep, &elem, key))
            })
        })?;
        Ok(out.get())
    }

    fn sequence_domain(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        v: &CoreVal,
        r: &Rep,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let u = self.u();
        let Rep::Seq(_, spec) = r else {
            return bug("a sequence in another form");
        };
        let cap = spec.cap;
        let n = b.share("len", self.sequence_len(v, r)?)?;
        if let Rep::Members(e, size) = rep {
            let out = b.let_val("domain", rep.zero(u)?)?;
            if *size < cap || **e != Rep::Int {
                return bug("invalid sequence domain");
            }
            b.for_range_val("i", u64v(0), n.clone(), |b, i| {
                let x = i.clone().wrapping_add(u64v(1))?.cast(Int::I64)?;
                b.assign(out.place().field(1)?.index(i)?, x)
            })?;
            b.assign(out.place().field(0)?, n)?;
            return Ok(out.get());
        }
        // the word and bit each index has in a set of the form asked for
        let place = |i: CanonValue| match rep.as_set() {
            Some(SetRep::Mask(id)) => {
                let at = u.universe(id).position(&i)?;
                Some((at / 64, at % 64))
            }
            Some(SetRep::Bits(_)) => u.index(&i).map(|at| (0, at)),
            Some(SetRep::Members(_)) | None => None,
        };
        let count = match rep.as_set() {
            Some(SetRep::Mask(id)) => mask::words(u.universe(id).len()),
            Some(SetRep::Bits(_) | SetRep::Members(_)) | None => 1,
        };
        let at = |j: u64| {
            let (word, bit) = place(self.l.tree.int(i32::try_from(j).ok()?))?;
            Some(word as u64 * 64 + bit as u64)
        };
        let places: Option<Vec<u64>> = (1..=u64::from(cap)).map(at).collect();
        let Some(places) = places else {
            return self.l.no(
                DeclineRule::LoweringCapacityLimit,
                "DOMAIN of a sequence past the integers held",
            );
        };
        let mut words = vec![u64v(0); count];
        // the indices of a run of places come one after another, as do their bits in one word
        let mut before = 0;
        for run in places.chunk_by(|a, b| a + 1 == *b && a / 64 == b / 64) {
            let (first, len) = (run[0], run.len() as u64);
            let all = u64v(u64::MAX >> (64 - len));
            let short = (n.clone().wrapping_sub(u64v(before))?).bit_and(u64v(63))?;
            let some = u64v(1).shift_left(short)?.wrapping_sub(u64v(1))?;
            let some = StagedVal::select(n.clone().gt(u64v(before))?, some, u64v(0))?;
            let held = StagedVal::select(n.clone().ge(u64v(before + len))?, all, some)?;
            let held = held.shift_left(u64v(first % 64))?;
            let word = (first / 64) as usize;
            words[word] = words[word].clone().bit_or(held)?;
            before += len;
        }
        match (rep, words.pop()) {
            (Rep::Set(_), Some(word)) => Ok(word),
            (_, last) => {
                words.extend(last);
                Ok(StagedVal::array(Ty::Int(Int::U64), words)?)
            }
        }
    }

    fn length(&self, v: &CoreVal) -> LR<StagedVal> {
        match self.rep_of(v)? {
            Rep::Tuple(xs) => Ok(StagedVal::i64(xs.len() as i64)),
            r @ Rep::Seq(..) => Ok(self.sequence_len(v, &r)?.cast(Int::I64)?),
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Members(..)
            | Rep::Record(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Graph(..) => self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "Len of a value that is no represented sequence",
            ),
        }
    }

    fn head(&self, b: &mut BlockBuilder<'_, '_>, v: &CoreVal, rep: &Rep) -> LR<StagedVal> {
        let u = self.u();
        let vrep = self.rep_of(v)?;
        match &vrep {
            Rep::Tuple(rs) => {
                if rs.is_empty() {
                    return self
                        .l
                        .no(DeclineRule::CertainFailure, "Head of an empty tuple");
                }
                let tv = self.operand_in(b, v, &vrep)?;
                let first = tv.field(0)?;
                let vsort = sorts::of(v);
                let first_sort = if let Sort::Tuple(ts) = &vsort
                    && let Some(slot) = ts.first()
                {
                    slot.clone()
                } else {
                    sorts::apply(&vsort)
                };
                self.coerce_in(b, first, &rs[0], &first_sort, rep)
            }
            Rep::Seq(e, spec) => {
                if spec.cap == 0 {
                    return self.no_part(b, rep);
                }
                // the check before it rules out the empty sequence
                let sv = self.operand_in(b, v, &vrep)?;
                let head = match spec.pack {
                    Some(id) => u.seq_pack(id).head(b, &sv)?,
                    None => sv.field(1)?.index(u64v(0))?,
                };
                self.coerce_in(b, head, e, &sorts::apply(&sorts::of(v)), rep)
            }
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Members(..)
            | Rep::Record(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Graph(..) => self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "Head of a value that is no represented sequence",
            ),
        }
    }

    fn tail(&self, b: &mut BlockBuilder<'_, '_>, v: &CoreVal, rep: &Rep) -> LR<StagedVal> {
        let u = self.u();
        let vrep = self.rep_of(v)?;
        match &vrep {
            Rep::Tuple(rs) => {
                if rs.is_empty() {
                    return self
                        .l
                        .no(DeclineRule::CertainFailure, "Tail of an empty tuple");
                }
                let tup = self.operand_in(b, v, &vrep)?;
                let tv = b.share("tup", tup)?;
                let vsort = sorts::of(v);
                let slot_sort = |j: usize| -> Sort {
                    if let Sort::Tuple(ts) = &vsort
                        && let Some(slot) = ts.get(j)
                    {
                        slot.clone()
                    } else {
                        sorts::apply(&vsort)
                    }
                };
                match rep {
                    Rep::Seq(e, spec) => {
                        if rs.len() - 1 > spec.cap as usize {
                            return self.l.no(
                                DeclineRule::LoweringCapacityLimit,
                                "Tail of a tuple longer than its target sequence",
                            );
                        }
                        let mut parts = Vec::with_capacity(rs.len() - 1);
                        for (j, r) in rs.iter().enumerate().skip(1) {
                            let part = tv.clone().field(index(j)?)?;
                            parts.push(self.coerce_in(b, part, r, &slot_sort(j), e)?);
                        }
                        match spec.pack {
                            Some(id) => u
                                .seq_pack(id)
                                .pack_elems(b, &parts, &|b, ok| self.guard_fail(b, ok, None)),
                            None => Ok(Rep::seq(e, spec.cap, parts, u)?),
                        }
                    }
                    Rep::Tuple(out_rs) if out_rs.len() == rs.len() - 1 => {
                        let mut parts = Vec::with_capacity(out_rs.len());
                        for (j, (r, out_r)) in rs.iter().skip(1).zip(out_rs).enumerate() {
                            let part = tv.clone().field(index(j + 1)?)?;
                            parts.push(self.coerce_in(b, part, r, &slot_sort(j + 1), out_r)?);
                        }
                        Ok(StagedVal::tuple(parts))
                    }
                    Rep::Handle
                    | Rep::Bool
                    | Rep::Int
                    | Rep::Atom(_)
                    | Rep::Set(_)
                    | Rep::Mask(_)
                    | Rep::Members(..)
                    | Rep::Tuple(_)
                    | Rep::Record(_)
                    | Rep::Variants(_)
                    | Rep::Fun(..)
                    | Rep::Graph(..) => self.l.no(
                        DeclineRule::IncompatibleRegisterForm,
                        "Tail in another form",
                    ),
                }
            }
            Rep::Seq(e, spec) => {
                if spec.cap == 0 {
                    return self.no_part(b, rep);
                }
                let sv = self.operand_in(b, v, &vrep)?;
                let tailed = if let Some(id) = spec.pack {
                    u.seq_pack(id).tail(b, &sv)?
                } else {
                    let s = b.let_val("tail", sv)?;
                    let n = b.share("len", s.get().field(0)?)?;
                    // the check before it rules out the empty sequence, and the length
                    // never wraps whatever it proved
                    b.if_then(n.clone().gt(u64v(0))?, |b| {
                        let last = b.share("last", n.wrapping_sub(u64v(1))?)?;
                        b.for_range_val("i", u64v(0), last.clone(), |b, i| {
                            let val =
                                (s.get().field(1)?).index(i.clone().wrapping_add(u64v(1))?)?;
                            b.assign(s.place().field(1)?.index(i)?, val)
                        })?;
                        b.assign(s.place().field(1)?.index(last.clone())?, e.zero(u)?)?;
                        b.assign(s.place().field(0)?, last)
                    })?;
                    s.get()
                };
                self.coerce_in(b, tailed, &vrep, &sorts::of(v), rep)
            }
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Members(..)
            | Rep::Record(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Graph(..) => self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "Tail of a value that is no represented sequence",
            ),
        }
    }
}
