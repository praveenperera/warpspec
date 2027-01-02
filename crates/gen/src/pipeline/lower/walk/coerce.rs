//! Conversion of a value from the form it is in to the one a place holds. Each step that could
//! lose a value writes the check that stops the run first

use crate::pipeline::DeclineRule;
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedVal};
use warpspec_value::canon::CanonValue;

use super::super::rep::{Keys, Kind, Rep};
use super::super::stop::{LR, bug, carry};
use super::{At, Ctx, Room, u64v};
use crate::pipeline::core_ir::CoreVal;
use crate::pipeline::specialize::sorts;
use crate::pipeline::types::Sort;

/// Only a block can emit a loop, a call to the arena or a fit check.
pub(super) enum Conversion<'b, 'f, 'm> {
    Pure,
    Block(&'b mut BlockBuilder<'f, 'm>),
}

impl<'m> Ctx<'m> {
    /// Converts a register value `val` of form `from` (and sort `sort`) into `rep`, emitting
    /// statements into `b` for loop-based or handle-based conversions
    pub(super) fn coerce_in(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        val: StagedVal,
        from: &Rep,
        sort: &Sort,
        rep: &Rep,
    ) -> LR<StagedVal> {
        self.coerce(&mut Conversion::Block(b), val, from, sort, rep)
    }

    pub(super) fn coerce(
        &self,
        mode: &mut Conversion<'_, '_, '_>,
        val: StagedVal,
        from: &Rep,
        sort: &Sort,
        rep: &Rep,
    ) -> LR<StagedVal> {
        if from == rep {
            return Ok(val);
        }
        if *sort == Sort::Bottom {
            return Ok(rep.zero(self.u())?);
        }
        let u = self.u();
        match (from, rep) {
            (Rep::Atom(kind), Rep::Atom(Kind::Symbol)) => {
                let models = super::super::rep::index(self.u().values(Kind::Model).len())?;
                match super::super::rep::join::symbol_offset(*kind, models) {
                    Some(0) => Ok(val),
                    Some(offset) => Ok(val.wrapping_add(StagedVal::u32(offset))?),
                    None => bug("invalid symbol conversion"),
                }
            }
            (Rep::Members(..), Rep::Set(_) | Rep::Mask(_) | Rep::Members(..)) if matches!(sort, Sort::Set(e) if **e == Sort::Bottom) => {
                Ok(rep.zero(u)?)
            }
            (Rep::Seq(..), Rep::Seq(..) | Rep::Fun(..))
                if matches!(sort, Sort::Seq(e) if **e == Sort::Bottom)
                    && (matches!(rep, Rep::Seq(..)) || matches!(mode, Conversion::Block(_))) =>
            {
                Ok(rep.zero(u)?)
            }
            (Rep::Record(_), Rep::Variants(rows)) => {
                let Some(i) = rows
                    .iter()
                    .position(|r| r == from)
                    .or_else(|| rows.iter().position(|r| r.same_fields(from)))
                else {
                    return self.l.no(
                        DeclineRule::IncompatibleRegisterForm,
                        "unknown record shape",
                    );
                };
                let row = self.coerce(mode, val, from, sort, &rows[i])?;
                Ok(Rep::variant(rows, i, row, u)?)
            }
            (Rep::Record(fs), Rep::Record(gs)) if from.same_fields(rep) => {
                // A block may be converting the active payload of a variant.
                let fields = match (&*mode, sort) {
                    (Conversion::Block(_), _) => sorts::rows(sort)
                        .iter()
                        .find(|row| row.keys().eq(fs.iter().map(|(name, _)| name))),
                    (Conversion::Pure, Sort::Record(map)) => Some(map),
                    _ => None,
                };
                let mut parts = Vec::with_capacity(fs.len());
                for (i, ((name, src), (_, dst))) in fs.iter().zip(gs).enumerate() {
                    let st = fields.and_then(|m| m.get(name)).unwrap_or(&Sort::Dynamic);
                    parts.push(self.coerce(
                        mode,
                        val.clone().field(super::super::rep::index(i)?)?,
                        src,
                        st,
                        dst,
                    )?);
                }
                Ok(StagedVal::tuple(parts))
            }
            (Rep::Record(fs), Rep::Fun(k @ Keys::Scalar(Kind::Str), e)) => {
                let mut parts = Vec::with_capacity(fs.len());
                for (i, (name, r)) in fs.iter().enumerate() {
                    let st = if let Sort::Record(map) = sort {
                        map.get(name)
                    } else {
                        None
                    };
                    parts.push(self.coerce(
                        mode,
                        val.clone().field(super::super::rep::index(i)?)?,
                        r,
                        st.unwrap_or(&Sort::Dynamic),
                        e,
                    )?);
                }
                let names = self.l.tree.names();
                let keys = fs.iter().map(|(n, _)| self.l.tree.str(names.get(n)?).ok());
                self.graph_vals(parts, keys, *k, e)
            }
            (Rep::Tuple(rs), Rep::Tuple(ts)) if rs.len() == ts.len() => {
                let parts = self.tuple_parts(mode, val, sort, rs.iter().zip(ts))?;
                Ok(StagedVal::tuple(parts))
            }
            (Rep::Tuple(rs), Rep::Seq(e, spec))
                if rs.len() <= spec.cap as usize
                    && (matches!(mode, Conversion::Block(_))
                        || spec.pack.is_none_or(|id| u.seq_pack(id).elem.always_fits())) =>
            {
                let parts =
                    self.tuple_parts(mode, val, sort, rs.iter().map(|r| (r, e.as_ref())))?;
                match (spec.pack, mode) {
                    (Some(id), Conversion::Block(b)) => {
                        u.seq_pack(id).pack_elems(b, &parts, &|b, ok, room| {
                            self.guard_fail(b, ok, At::Room(room))
                        })
                    }
                    (Some(id), Conversion::Pure) => Ok(u.seq_pack(id).pack_elems_pure(&parts)?),
                    (None, _) => Ok(Rep::seq(e, spec.cap, parts, u)?),
                }
            }
            (Rep::Tuple(rs), Rep::Fun(k @ Keys::Scalar(Kind::Int), e)) => {
                let parts =
                    self.tuple_parts(mode, val, sort, rs.iter().map(|r| (r, e.as_ref())))?;
                let keys = (1i32..).take(rs.len()).map(|i| Some(self.l.tree.int(i)));
                self.graph_vals(parts, keys, *k, e)
            }
            _ => match mode {
                Conversion::Pure => self.l.no(
                    DeclineRule::IncompatibleRegisterForm,
                    format!("a value held as {from:?} used as {rep:?}"),
                ),
                Conversion::Block(b) => self.convert_in_block(b, val, from, sort, rep),
            },
        }
    }

    pub(super) fn tuple_parts<'a>(
        &self,
        mode: &mut Conversion<'_, '_, '_>,
        val: StagedVal,
        sort: &Sort,
        parts: impl Iterator<Item = (&'a Rep, &'a Rep)>,
    ) -> LR<Vec<StagedVal>> {
        parts
            .enumerate()
            .map(|(i, (src, dst))| {
                let st = if let Sort::Tuple(xs) = sort {
                    xs.get(i)
                } else {
                    None
                };
                self.coerce(
                    mode,
                    val.clone().field(super::super::rep::index(i)?)?,
                    src,
                    st.unwrap_or(&Sort::Dynamic),
                    dst,
                )
            })
            .collect()
    }

    fn convert_in_block(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        val: StagedVal,
        from: &Rep,
        sort: &Sort,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let u = self.u();
        match (from, rep) {
            (_, Rep::Handle) => self.interned(b, from, val),
            (Rep::Handle, _) => self.typed(b, val, rep, At::Room(Room::Forms)),
            (Rep::Set(_) | Rep::Mask(_), Rep::Mask(target)) => {
                let (bits, inside) = self.remap(b, val, from, *target)?;
                if let Some(inside) = inside {
                    self.guard_fail(b, inside, At::Room(Room::Forms))?;
                }
                Ok(bits)
            }
            (Rep::Set(_) | Rep::Mask(_), Rep::Members(..)) | (Rep::Members(..), Rep::Mask(_)) => {
                let Sort::Set(elem) = sort else {
                    return bug("a set conversion without a member sort");
                };
                let src = b.share("set_src", val)?;
                let out = b.let_val("set_dst", rep.zero(u)?)?;
                let source = self.elem_rep(from)?;
                let target = self.elem_rep(rep)?;
                self.each_value(b, from, &src, &|b, item| {
                    let item = self.coerce_in(b, item, &source, elem, &target)?;
                    self.collect_value(b, &out, rep, &target, item)
                })?;
                Ok(out.get())
            }
            (Rep::Fun(k, fr), Rep::Fun(l, tr)) if k == l => {
                let range = if let Sort::Function { range, .. } = sort {
                    range.as_ref()
                } else {
                    &Sort::Dynamic
                };
                let src = b.share("fun_src", val)?;
                let keys = src.clone().field(0)?;
                let out = b.let_val("fun_dst", rep.zero(u)?)?;
                b.assign(out.place().field(0)?, keys.clone())?;
                carry(|held| {
                    b.for_range_val("key", u64v(0), u64v(u.keys(*k).len() as u64), |b, i| {
                        let present = keys.shift_right(i.clone())?.bit_and(u64v(1))?.ne(u64v(0))?;
                        b.if_then(present, |b| {
                            let item = src.field(1)?.index(i.clone())?;
                            let converted = held.hold(self.coerce_in(b, item, fr, range, tr))?;
                            b.assign(out.place().field(1)?.index(i)?, converted)
                        })
                    })
                })?;
                Ok(out.get())
            }
            (Rep::Members(fr, fcap), Rep::Members(tr, tcap)) => {
                let src = b.share("set_src", val)?;
                let len = b.share("len", src.clone().field(0)?)?;
                if *fcap > *tcap {
                    self.guard_fail(
                        b,
                        len.clone().le(u64v(u64::from(*tcap)))?,
                        At::Room(Room::Members(*tcap)),
                    )?;
                }
                let esort = if let Sort::Set(e) = sort {
                    e.as_ref()
                } else {
                    &Sort::Dynamic
                };
                let out = b.let_val("set_dst", rep.zero(u)?)?;
                b.assign(out.place().field(0)?, len.clone())?;
                carry(|held| {
                    b.for_range_val("i", u64v(0), len, |b, i| {
                        let item = src.clone().field(1)?.index(i.clone())?;
                        let item = held.hold(self.coerce_in(b, item, fr, esort, tr))?;
                        b.assign(out.place().field(1)?.index(i)?, item)
                    })
                })?;
                Ok(out.get())
            }
            (Rep::Seq(fe, fspec), Rep::Seq(te, tspec)) => {
                let src = b.share("seq_src", val)?;
                let len = match fspec.pack {
                    Some(fid) => b.share("len", u.seq_pack(fid).len(&src)?)?,
                    None => b.share("len", src.clone().field(0)?)?,
                };
                if fspec.cap > tspec.cap {
                    self.guard_fail(
                        b,
                        len.clone().le(u64v(u64::from(tspec.cap)))?,
                        At::Room(self.u().seq_room(*tspec)),
                    )?;
                }
                if fspec.cap == 0 || tspec.cap == 0 {
                    self.guard_fail(b, len.eq(u64v(0))?, At::Room(Room::elements(0, 0)))?;
                    return Ok(rep.zero(u)?);
                }
                let esort = if let Sort::Seq(e) = sort {
                    e.as_ref()
                } else {
                    &Sort::Dynamic
                };
                let out = b.let_val("seq_dst", rep.zero(u)?)?;
                if let Some(tid) = tspec.pack {
                    let tpack = u.seq_pack(tid);
                    carry(|held| {
                        b.for_range_val("i", u64v(0), len, |b, i| {
                            let item = match fspec.pack {
                                Some(fid) => u.seq_pack(fid).get(b, &src, i.clone())?,
                                None => src.clone().field(1)?.index(i.clone())?,
                            };
                            let item = held.hold(self.coerce_in(b, item, fe, esort, te))?;
                            if !tpack.elem.always_fits() {
                                let ok = tpack.elem.fits(&item)?;
                                let room = tpack.elem.room();
                                held.hold(self.guard_fail(b, ok, At::Room(room)))?;
                            }
                            let code = tpack.elem.encode(&item)?;
                            let updated = tpack.push_raw(b, &out.get(), &i, code)?;
                            b.assign_local(&out, updated)
                        })
                    })?;
                } else {
                    b.assign(out.place().field(0)?, len.clone())?;
                    carry(|held| {
                        b.for_range_val("i", u64v(0), len, |b, i| {
                            let item = match fspec.pack {
                                Some(fid) => u.seq_pack(fid).get(b, &src, i.clone())?,
                                None => src.clone().field(1)?.index(i.clone())?,
                            };
                            let item = held.hold(self.coerce_in(b, item, fe, esort, te))?;
                            b.assign(out.place().field(1)?.index(i)?, item)
                        })
                    })?;
                }
                Ok(out.get())
            }
            (Rep::Seq(fe, fspec), Rep::Tuple(ts)) if ts.len() <= fspec.cap as usize => {
                let src = b.share("seq_src", val)?;
                let len = match fspec.pack {
                    Some(fid) => u.seq_pack(fid).len(&src)?,
                    None => src.clone().field(0)?,
                };
                self.guard_fail(b, len.eq(u64v(ts.len() as u64))?, At::Room(Room::Forms))?;
                let esort = if let Sort::Seq(e) = sort {
                    e.as_ref()
                } else {
                    &Sort::Dynamic
                };
                let mut parts = Vec::with_capacity(ts.len());
                for (i, tr) in ts.iter().enumerate() {
                    let item = match fspec.pack {
                        Some(fid) => u.seq_pack(fid).get_const(b, &src, i)?,
                        None => src.clone().field(1)?.index(u64v(i as u64))?,
                    };
                    parts.push(self.coerce_in(b, item, fe, esort, tr)?);
                }
                Ok(StagedVal::tuple(parts))
            }
            // a value of a form the target has no place for is one the state cannot hold
            (Rep::Variants(rows), Rep::Variants(_) | Rep::Record(_)) => {
                let targets = rep.forms();
                let src = b.share("variant", val)?;
                let out = b.let_val("converted", rep.zero(u)?)?;
                for (i, row) in rows.iter().enumerate() {
                    let tag = StagedVal::u32(super::super::rep::index(i)?);
                    let active = src.clone().field(0)?.eq(tag)?;
                    if !targets.iter().any(|target| target.same_fields(row)) {
                        carry(|held| {
                            b.if_then(active, |b| held.hold(self.fail(b, At::Room(Room::Forms))))
                        })?;
                        continue;
                    }
                    let value = src.clone().field(super::super::rep::index(i + 1)?)?;
                    carry(|held| {
                        b.if_then(active, |b| {
                            let item = held.hold(self.coerce_in(b, value, row, sort, rep))?;
                            b.assign_local(&out, item)
                        })
                    })?;
                }
                Ok(out.get())
            }
            _ => self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                format!("a value held as {from:?} used as {rep:?}"),
            ),
        }
    }

    /// The function form over `k` of `parts`, which are the values at `keys`
    fn graph_vals(
        &self,
        parts: Vec<StagedVal>,
        keys: impl Iterator<Item = Option<CanonValue>>,
        k: Keys,
        range: &Rep,
    ) -> LR<StagedVal> {
        let u = self.u();
        let mut mask = 0u64;
        let mut vals = vec![None; u.keys(k).len()];
        for (part, key) in parts.into_iter().zip(keys) {
            let Some(j) = key.and_then(|key| u.key_index(k, &key)) else {
                return self.l.no(
                    DeclineRule::IncompatibleRegisterForm,
                    "a function on a key no function the model holds has",
                );
            };
            mask |= 1 << j;
            vals[j] = Some(part);
        }
        let mut vals = vals
            .into_iter()
            .map(|v| v.map_or_else(|| range.zero(u), Ok))
            .collect::<BuildResult<Vec<_>>>()?;
        if vals.is_empty() {
            vals.push(range.zero(u)?);
        }
        Ok(StagedVal::tuple(vec![
            u64v(mask),
            StagedVal::array(range.ty(u), vals)?,
        ]))
    }

    pub(super) fn pair_rep(&self, a: &CoreVal, b: &CoreVal) -> LR<Rep> {
        let left = self.rep_of(a)?;
        let right = self.rep_of(b)?;
        let fits = |set: &CoreVal, mask: &Rep| -> LR<bool> {
            Ok(match set {
                CoreVal::Static(c) => mask.konst(c, self.u())?.is_some(),
                CoreVal::Dynamic(_, sort) => matches!(sort, Sort::Set(e) if **e == Sort::Bottom),
            })
        };
        match (&left, &right) {
            (Rep::Mask(_), Rep::Members(..) | Rep::Set(_)) if fits(b, &left)? => Ok(left),
            (Rep::Members(..) | Rep::Set(_), Rep::Mask(_)) if fits(a, &right)? => Ok(right),
            _ => self.common_rep((&sorts::of(a), left), (&sorts::of(b), right)),
        }
    }
}
