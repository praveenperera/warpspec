//! Conversion of a value from the form it is in to the one a place holds. Each step that could
//! lose a value writes the check that stops the run first

use crate::pipeline::DeclineRule;
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedVal};
use warpspec_lir::ir::Int;
use warpspec_value::canon::CanonValue;

use super::super::mask::Bits;
use super::super::rep::{Keys, Kind, Rep};
use super::super::stop::{LR, bug, carry};
use super::graph::Graph;
use super::{Ctx, u64v};
use crate::pipeline::core_ir::CoreVal;
use crate::pipeline::specialize::sorts;
use crate::pipeline::types::Sort;

/// The sorts of the keys and the values of the functions of `sort`
fn function_sorts(sort: &Sort) -> (&Sort, &Sort) {
    if let Sort::Function { dom, range } = sort {
        (dom, range)
    } else {
        (&Sort::Dynamic, &Sort::Dynamic)
    }
}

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
            (Rep::Seq(..), Rep::Seq(..) | Rep::Fun(..) | Rep::Graph(..))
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
            (
                Rep::Record(fs),
                Rep::Fun(Keys::Scalar(Kind::Str), _) | Rep::Graph(Keys::Scalar(Kind::Str), ..),
            ) => {
                let e = self.range_form(rep)?;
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
                self.graph_vals(parts, keys, rep)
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
                        u.seq_pack(id)
                            .pack_elems(b, &parts, &|b, ok| self.guard_fail(b, ok, None))
                    }
                    (Some(id), Conversion::Pure) => Ok(u.seq_pack(id).pack_elems_pure(&parts)?),
                    (None, _) => Ok(Rep::seq(e, spec.cap, parts, u)?),
                }
            }
            (
                Rep::Tuple(rs),
                Rep::Fun(Keys::Scalar(Kind::Int), _) | Rep::Graph(Keys::Scalar(Kind::Int), ..),
            ) => {
                let e = self.range_form(rep)?;
                let parts = self.tuple_parts(mode, val, sort, rs.iter().map(|r| (r, e)))?;
                let keys = (1i32..).take(rs.len()).map(|i| Some(self.l.tree.int(i)));
                self.graph_vals(parts, keys, rep)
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

    /// The form of the values of a function of form `rep`
    fn range_form<'r>(&self, rep: &'r Rep) -> LR<&'r Rep> {
        match (rep, Graph::of(rep)) {
            (Rep::Fun(_, range), _) => Ok(range),
            (_, Some(graph)) => Ok(graph.range),
            _ => bug("a function held in another form"),
        }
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
            (Rep::Handle, _) => self.typed(b, val, rep, None),
            (Rep::Set(_) | Rep::Mask(_), Rep::Mask(target)) => {
                let (bits, inside) = self.remap(b, val, from, *target)?;
                if let Some(inside) = inside {
                    self.guard_fail(b, inside, None)?;
                }
                Ok(bits)
            }
            // a set with room for no member has no form for one either, so there is none to convert
            (Rep::Members(_, 0), Rep::Set(_) | Rep::Mask(_) | Rep::Members(..)) => Ok(rep.zero(u)?),
            (Rep::Set(_) | Rep::Mask(_) | Rep::Members(..), Rep::Members(_, 0)) => {
                let src = b.share("set_src", val)?;
                let count = match Bits::of(from, &src, u)? {
                    Some(bits) => bits.count()?,
                    None => src.field(0)?.cast(Int::I64)?,
                };
                self.guard_fail(b, count.eq(StagedVal::i64(0))?, None)?;
                Ok(rep.zero(u)?)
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
                    // a form of no members has a place for none
                    if matches!(rep, Rep::Members(_, 0)) {
                        return self.fail(b, None);
                    }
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
                        let present = u.present(*k).has(keys, &i)?;
                        b.if_then(present, |b| {
                            let item = src.field(1)?.index(i.clone())?;
                            let converted = held.hold(self.coerce_in(b, item, fr, range, tr))?;
                            b.assign(out.place().field(1)?.index(i)?, converted)
                        })
                    })
                })?;
                Ok(out.get())
            }
            (Rep::Graph(k, ..), Rep::Graph(l, ..)) if k == l => {
                let (Some(source), Some(target)) = (Graph::of(from), Graph::of(rep)) else {
                    return bug("a listed function without entries");
                };
                let (dom, range) = function_sorts(sort);
                self.relisted(b, source, val, (rep, target), &|b, key, value| {
                    Ok((
                        self.coerce_in(b, key, source.key, dom, target.key)?,
                        self.coerce_in(b, value, source.range, range, target.range)?,
                    ))
                })
            }
            (Rep::Fun(k, fr), Rep::Graph(l, ..)) if k == l => {
                let Some(target) = Graph::of(rep) else {
                    return bug("a listed function without entries");
                };
                let src = b.share("fun_src", val)?;
                let out = b.let_val("fun_dst", rep.zero(u)?)?;
                let (_, range) = function_sorts(sort);
                for (i, key) in u.keys(*k).iter().enumerate() {
                    let at = u64v(i as u64);
                    let present = u.present(*k).has(src.clone().field(0)?, &at)?;
                    let Some(key) = target.key.konst(key, u)? else {
                        return bug("a listed key outside the form of its sort");
                    };
                    carry(|held| {
                        b.if_then(present, |b| {
                            let item = src.clone().field(1)?.index(at)?;
                            let item =
                                held.hold(self.coerce_in(b, item, fr, range, target.range))?;
                            held.hold(self.enter(b, target, &out, key, item))
                        })
                    })?;
                }
                Ok(out.get())
            }
            (Rep::Graph(k, ..), Rep::Fun(l, tr)) if k == l => {
                let Some(source) = Graph::of(from) else {
                    return bug("a listed function without entries");
                };
                let src = b.share("fun_src", val)?;
                let out = b.let_val("fun_dst", rep.zero(u)?)?;
                let (dom, range) = function_sorts(sort);
                carry(|held| {
                    b.for_range_val("i", u64v(0), src.clone().field(0)?, |b, i| {
                        let key = held.hold(Graph::key_at(&src, i.clone()))?;
                        let item = held.hold(Graph::value_at(&src, i))?;
                        let (found, at) =
                            held.hold(self.value_position(b, (source.key, dom), key, *k))?;
                        held.hold(self.guard_fail(b, found, None))?;
                        let at = b.share("at", at)?;
                        let item = held.hold(self.coerce_in(b, item, source.range, range, tr))?;
                        b.assign(out.place().field(1)?.index(at.clone())?, item)?;
                        let (place, keys) = (out.place().field(0)?, out.get().field(0)?);
                        u.present(*k).add(b, place, keys, &at)
                    })
                })?;
                Ok(out.get())
            }
            (Rep::Members(fr, fcap), Rep::Members(tr, tcap)) => {
                let src = b.share("set_src", val)?;
                let len = b.share("len", src.clone().field(0)?)?;
                if *fcap > *tcap {
                    self.guard_fail(b, len.clone().le(u64v(u64::from(*tcap)))?, None)?;
                }
                // a form of no members has none in any form
                if *fcap == 0 || *tcap == 0 {
                    return Ok(rep.zero(u)?);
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
                    self.guard_fail(b, len.clone().le(u64v(u64::from(tspec.cap)))?, None)?;
                }
                if fspec.cap == 0 || tspec.cap == 0 {
                    self.guard_fail(b, len.eq(u64v(0))?, None)?;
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
                                held.hold(self.guard_fail(b, ok, None))?;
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
                self.guard_fail(b, len.eq(u64v(ts.len() as u64))?, None)?;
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
                        carry(|held| b.if_then(active, |b| held.hold(self.fail(b, None))))?;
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
        rep: &Rep,
    ) -> LR<StagedVal> {
        let u = self.u();
        if let Some(graph) = Graph::of(rep) {
            return self.graph_of(graph, parts, keys);
        }
        let Rep::Fun(k, range) = rep else {
            return bug("a function held in another form");
        };
        let k = *k;
        let mut held = Vec::new();
        let mut vals = vec![None; u.keys(k).len()];
        for (part, key) in parts.into_iter().zip(keys) {
            let Some(j) = key.and_then(|key| u.key_index(k, &key)) else {
                return self.l.no(
                    DeclineRule::IncompatibleRegisterForm,
                    "a function on a key no function the model holds has",
                );
            };
            held.push(j);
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
            u.present(k).only(held.into_iter())?,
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
