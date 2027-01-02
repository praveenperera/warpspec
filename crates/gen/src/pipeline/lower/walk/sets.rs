//! Building, filtering and mapping sets of every form

use crate::pipeline::DeclineRule;
use warpspec_lir::build::{BlockBuilder, StagedLocal, StagedVal};
use warpspec_lir::ir::{ArenaFn, Int, Ty};
use warpspec_value::canon::CanonValue;

use super::super::compare::{PackedTuple, eq};
use super::super::mask;
use super::super::mask::{Bits, UniverseId};
use super::super::rep::{Kind, Rep, SetRep};
use super::super::state::scalar_rep;
use super::super::stop::{LR, bug, carry};
use super::coerce::Conversion;
use super::{Course, Ctx, row_sort, u64v};
use crate::pipeline::core_ir::{
    Block, Collect, CoreBinOp, CoreVal, IterPlan, SetExpr, SetOp, SetSource,
};
use crate::pipeline::specialize::sorts;
use crate::pipeline::types::Sort;

/// The most members a set computed at run time may have for its subsets to be listed
pub(super) const POWER_ROOM: u32 = 12;

/// Whether a form can hold a value, as the run tells
enum Fit {
    Always,
    If(StagedVal),
    Never,
}

impl Fit {
    fn and(self, other: Self) -> LR<Self> {
        Ok(match (self, other) {
            (Self::Never, _) | (_, Self::Never) => Self::Never,
            (Self::Always, fit) | (fit, Self::Always) => fit,
            (Self::If(a), Self::If(b)) => Self::If(a.and(b)?),
        })
    }
}

impl<'m> Ctx<'m> {
    pub(in crate::pipeline::lower) fn contains(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        set: &StagedLocal,
        item: &StagedVal,
        e: &Rep,
    ) -> LR<StagedVal> {
        let found = b.let_val("found", StagedVal::bool(false))?;
        b.for_range_val("j", u64v(0), set.get().field(0)?, |b, j| {
            let current = set.get().field(1)?.index(j)?;
            let same = eq(b, e, &current, item, self.u())?;
            b.if_then(same, |b| {
                b.assign_local(&found, StagedVal::bool(true))?;
                b.break_loop()
            })
        })?;
        Ok(found.get())
    }

    /// Insert only a new member. A duplicate in a full set needs no space
    pub(super) fn insert(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        out: &StagedLocal,
        rep: &Rep,
        value: StagedVal,
    ) -> LR<()> {
        let Rep::Members(e, cap) = rep else {
            return bug("insert into a non-set");
        };
        let x = b.let_val("item", value)?;
        let n = out.get().field(0)?;
        let pos = b.let_val("pos", n.clone())?;
        let unique = b.let_val("unique", StagedVal::bool(true))?;
        carry(|held| {
            b.for_range_val("j", u64v(0), n.clone(), |b, j| {
                let other = out.get().field(1)?.index(j.clone())?;
                let same = eq(b, e, &x.get(), &other, self.u())?;
                b.if_then(same, |b| {
                    b.assign_local(&unique, StagedVal::bool(false))?;
                    b.break_loop()
                })?;
                let before = held.hold(self.l.less(b, e, x.get(), other))?;
                b.if_then(before, |b| {
                    b.assign_local(&pos, j)?;
                    b.break_loop()
                })
            })
        })?;
        carry(|held| {
            b.if_then(unique.get(), |b| {
                held.hold(self.guard_fail(b, n.clone().lt(u64v(u64::from(*cap)))?, None))?;
                let j = b.let_val("move_to", n.clone())?;
                b.while_loop(j.get().gt(pos.get())?, |b| {
                    let prev = j.get().wrapping_sub(u64v(1))?;
                    let v = out.get().field(1)?.index(prev.clone())?;
                    b.assign(out.place().field(1)?.index(j.get())?, v)?;
                    b.assign_local(&j, prev)
                })?;
                b.assign(out.place().field(1)?.index(pos.get())?, x.get())?;
                b.assign(out.place().field(0)?, n.wrapping_add(u64v(1))?)
            })
        })
    }

    pub(in crate::pipeline::lower) fn extend(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        out: &StagedLocal,
        rep: &Rep,
        src: StagedVal,
    ) -> LR<()> {
        carry(|held| {
            b.for_range_val("i", u64v(0), src.clone().field(0)?, |b, i| {
                let item = src.field(1)?.index(i)?;
                held.hold(self.insert(b, out, rep, item))
            })
        })
    }

    /// Whether some member of the universe of the bit sets of form `set` equals `x`, none where
    /// every value of its form does, and its position
    pub(super) fn place(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: &CoreVal,
        set: &Rep,
    ) -> LR<(Option<StagedVal>, StagedVal)> {
        let id = match set.as_set() {
            Some(SetRep::Bits(k)) => {
                let (found, at) = self.position(b, x, k)?;
                // a mixed symbol may name an atom outside this kind
                let sure = matches!(x, CoreVal::Dynamic(_, sort) if Kind::of(sort) == Some(k));
                return Ok(((!sure).then_some(found), at));
            }
            Some(SetRep::Mask(id)) => id,
            Some(SetRep::Members(_)) | None => return bug("a place in a set without bits"),
        };
        if let CoreVal::Static(c) = x {
            return Ok(match self.u().universe(id).position(c) {
                Some(at) => (None, u64v(at as u64)),
                None => (Some(StagedVal::bool(false)), u64v(0)),
            });
        }
        if let Some((held, at)) = self.member_of(x)
            && held == id
        {
            return Ok((None, at));
        }
        let rep = self.rep_of(x)?;
        self.place_form(b, id, &rep, &sorts::of(x), self.operand(x, &rep)?, set)
    }

    /// [`Self::place`] in the universe `id` for the value `x` of form `rep`, taken first to
    /// the form the universe holds such a value in
    pub(super) fn place_form(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        id: UniverseId,
        rep: &Rep,
        sort: &Sort,
        x: StagedVal,
        set: &Rep,
    ) -> LR<(Option<StagedVal>, StagedVal)> {
        let listed = self.u().universe(id).rep();
        if rep == listed {
            return self.place_value(b, rep, x, set);
        }
        let target = match (listed, rep) {
            (Rep::Variants(_) | Rep::Record(_), Rep::Variants(rows)) => {
                return self.place_variant(b, id, (rows, sort), x, set);
            }
            (Rep::Variants(rows), _) => rows.iter().find(|row| row.same_fields(rep)),
            _ => Some(listed),
        };
        let Some(target) = target else {
            return self.place_value(b, rep, x, set);
        };
        if let Ok(coerced) = self.coerce(&mut Conversion::Pure, x.clone(), rep, sort, target) {
            return self.place_value(b, target, coerced, set);
        }
        // the universe finds some tuples packed in another form itself
        if PackedTuple::new(listed, rep, self.u()).is_some() {
            return self.place_value(b, rep, x, set);
        }
        // a part that is a set or a sequence takes statements to convert, as `{<<1, 2>>}` into a
        // set of sets of sequences
        let x = b.share("sought", x)?;
        let place = |b: &mut BlockBuilder<'_, '_>| {
            let form = self.coerce(&mut Conversion::Block(b), x.clone(), rep, sort, target)?;
            self.place_value(b, target, form, set)
        };
        match self.fits(&x, rep, target)? {
            Fit::Always => place(b),
            Fit::Never => Ok((Some(StagedVal::bool(false)), u64v(0))),
            Fit::If(fits) => {
                let found = b.let_val("found", StagedVal::bool(false))?;
                let at = b.let_val("at", u64v(0))?;
                carry(|held| {
                    b.if_then(fits, |b| {
                        let (hit, position) = held.hold(place(b))?;
                        b.assign_local(&found, hit.unwrap_or_else(|| StagedVal::bool(true)))?;
                        b.assign_local(&at, position)
                    })
                })?;
                Ok((Some(found.get()), at.get()))
            }
        }
    }

    /// Whether `target` has a form for the value `x` of form `rep`, as far as the tuples in it
    /// tell: no member of a universe of sequences is longer than its room, or has an element
    /// past the bits of one
    fn fits(&self, x: &StagedVal, rep: &Rep, target: &Rep) -> LR<Fit> {
        let part =
            |i: usize| -> LR<StagedVal> { Ok(x.clone().field(super::super::rep::index(i)?)?) };
        let mut all = Fit::Always;
        match (rep, target) {
            (Rep::Record(from), Rep::Record(to)) => {
                for (i, ((_, from), (_, to))) in from.iter().zip(to).enumerate() {
                    all = all.and(self.fits(&part(i)?, from, to)?)?;
                }
            }
            (Rep::Tuple(from), Rep::Tuple(to)) => {
                for (i, (from, to)) in from.iter().zip(to).enumerate() {
                    all = all.and(self.fits(&part(i)?, from, to)?)?;
                }
            }
            (Rep::Tuple(from), Rep::Seq(_, spec)) if from.len() > spec.cap as usize => {
                return Ok(Fit::Never);
            }
            (Rep::Tuple(from), Rep::Seq(to, spec)) => {
                let code = spec.pack.map(|id| &self.u().seq_pack(id).elem);
                for (i, from) in from.iter().enumerate() {
                    let item = part(i)?;
                    all = all.and(self.fits(&item, from, to)?)?;
                    if let Some(code) = code.filter(|code| !code.always_fits())
                        && *from == **to
                    {
                        all = all.and(Fit::If(code.fits(&item)?))?;
                    }
                }
            }
            _ => {}
        }
        Ok(all)
    }

    /// [`Self::place_form`] for a record of any of the forms `rows`. A universe that holds no
    /// record on the fields of one has no place for it
    fn place_variant(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        id: UniverseId,
        (rows, sort): (&[Rep], &Sort),
        x: StagedVal,
        set: &Rep,
    ) -> LR<(Option<StagedVal>, StagedVal)> {
        let x = b.share("sought", x)?;
        let found = b.let_val("found", StagedVal::bool(false))?;
        let at = b.let_val("at", u64v(0))?;
        let held = self.u().universe(id).rep().forms();
        for (i, row) in rows.iter().enumerate() {
            if !held.iter().any(|h| h.same_fields(row)) {
                continue;
            }
            let tag = StagedVal::u32(super::super::rep::index(i)?);
            let active = x.clone().field(0)?.eq(tag)?;
            let payload = x.clone().field(super::super::rep::index(i + 1)?)?;
            carry(|held| {
                b.if_then(active, |b| {
                    let (hit, place) =
                        held.hold(self.place_form(b, id, row, &row_sort(sort, row), payload, set))?;
                    b.assign_local(&found, hit.unwrap_or_else(|| StagedVal::bool(true)))?;
                    b.assign_local(&at, place)
                })
            })?;
        }
        Ok((Some(found.get()), at.get()))
    }

    /// [`Self::place`] for the register value `x` of form `rep`
    fn place_value(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        x: StagedVal,
        set: &Rep,
    ) -> LR<(Option<StagedVal>, StagedVal)> {
        match set.as_set() {
            Some(SetRep::Bits(_)) => Ok((None, x.cast(Int::U64)?)),
            Some(SetRep::Mask(id)) => match self.u().universe(id).find(b, rep, x, self.u())? {
                Some((found, at)) => Ok((Some(found), at)),
                None => self.l.no(
                    DeclineRule::IncompatibleRegisterForm,
                    "a set member of another form than its universe's",
                ),
            },
            Some(SetRep::Members(_)) | None => bug("a place in a set without bits"),
        }
    }

    /// Adds the member at a place to the bits of `out`, stopping the run where it has none
    pub(super) fn add(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        out: &StagedLocal,
        rep: &Rep,
        (found, at): (Option<StagedVal>, StagedVal),
    ) -> LR<()> {
        if let Some(found) = found {
            self.guard_fail(b, found, None)?;
        }
        Ok(mask::add(b, rep, out, &at)?)
    }

    /// The set of bits `value`, held as `held`, over the universe `target`, and whether that
    /// has every member, none where it is certain to. A change of member sort can give the same
    /// value a different bit position
    pub(super) fn remap(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        value: StagedVal,
        held: &Rep,
        target: UniverseId,
    ) -> LR<(StagedVal, Option<StagedVal>)> {
        let u = self.u();
        let source = match held.as_set() {
            Some(SetRep::Bits(kind)) => u.values(kind),
            Some(SetRep::Mask(id)) => u.universe(id).values(),
            Some(SetRep::Members(_)) | None => return bug("a bit set without a universe"),
        };
        let target = u.universe(target);
        let value = b.share("bits", value)?;
        let Some(bits) = Bits::of(held, &value, u)? else {
            return bug("a mask without words");
        };
        let mut pairs = Vec::with_capacity(source.len().min(target.len()));
        super::super::rep::join::ranks(source, |x| target.position(x), |i, j| pairs.push((i, j)));
        let inside = if pairs.len() == source.len() {
            None
        } else {
            let allowed = mask::positions(pairs.iter().map(|&(i, _)| i), bits.words().len());
            let mut fits = StagedVal::bool(true);
            for (word, keep) in bits.words().iter().zip(allowed) {
                fits = fits.and(word.clone().bit_and(u64v(!keep))?.eq(u64v(0))?)?;
            }
            Some(fits)
        };
        let words = mask::moved(bits.words(), pairs.into_iter(), mask::words(target.len()))?;
        Ok((StagedVal::array(Ty::Int(Int::U64), words)?, inside))
    }

    /// The set `v` in the form `rep` of bits, and whether every member of it has one, none
    /// where that is certain
    pub(super) fn set_bits(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        v: &CoreVal,
        rep: &Rep,
    ) -> LR<(StagedVal, Option<StagedVal>)> {
        let held = self.rep_of(v)?;
        if matches!(v, CoreVal::Dynamic(_, Sort::Set(e)) if **e == Sort::Bottom) {
            return Ok((rep.zero(self.u())?, None));
        }
        if let CoreVal::Static(c) = v
            && let Some(bits) = rep.konst(c, self.u())?
        {
            return Ok((b.share("bits", bits)?, None));
        }
        if let (Rep::Set(_) | Rep::Mask(_), Rep::Mask(target)) = (&held, rep)
            && held != *rep
        {
            return self.remap(b, self.operand(v, &held)?, &held, *target);
        }
        let (CoreVal::Dynamic(t, sort), Rep::Members(elem, _), Rep::Mask(id)) = (v, &held, rep)
        else {
            return Ok((b.share("bits", self.operand(v, rep)?)?, None));
        };
        let out = b.let_val("bits", rep.zero(self.u())?)?;
        let inside = b.let_val("inside", StagedVal::bool(true))?;
        let add = |b: &mut BlockBuilder<'_, '_>, (found, at): (Option<StagedVal>, StagedVal)| {
            let Some(found) = found else {
                return Ok(mask::add(b, rep, &out, &at)?);
            };
            Ok(b.if_else(
                found,
                |b| mask::add(b, rep, &out, &at),
                |b| b.assign_local(&inside, StagedVal::bool(false)),
            )?)
        };
        match self.listed.get(t) {
            Some(xs) => {
                for x in xs.iter() {
                    let at = self.place(b, x, rep)?;
                    add(b, at)?;
                }
            }
            None => self.each_value(b, &held, &self.operand(v, &held)?, &|b, x| {
                let at = self.place_form(b, *id, elem, &sorts::elem(sort), x, rep)?;
                add(b, at)
            })?,
        }
        Ok((out.get(), Some(inside.get())))
    }

    /// Puts the value of `x` in the set `out`
    pub(super) fn collect(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        out: &StagedLocal,
        rep: &Rep,
        x: &CoreVal,
    ) -> LR<()> {
        match rep {
            // only a set of a sort no value has takes no member, and it never meets one
            Rep::Members(_, 0) => return self.fail(b, None),
            Rep::Members(e, _) => {
                let item = self.operand_in(b, x, e)?;
                return self.insert(b, out, rep, item);
            }
            // a set held whole is gathered in the buffer `out` names
            Rep::Handle => {
                let x = self.operand_in(b, x, rep)?;
                return Ok(b.arena_stmt(ArenaFn::VecPush, vec![out.get(), x])?);
            }
            Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Tuple(_)
            | Rep::Record(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Graph(..)
            | Rep::Seq(..) => {}
        }
        let at = self.place(b, x, rep)?;
        self.add(b, out, rep, at)
    }

    /// Puts the register value `x` of form `elem` in the set `out`
    pub(super) fn collect_value(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        out: &StagedLocal,
        rep: &Rep,
        elem: &Rep,
        x: StagedVal,
    ) -> LR<()> {
        if let Rep::Members(..) = rep {
            return self.insert(b, out, rep, x);
        }
        let at = self.place_value(b, elem, x, rep)?;
        self.add(b, out, rep, at)
    }

    /// The form of a member of a set of form `rep`
    pub(super) fn elem_rep(&self, rep: &Rep) -> LR<Rep> {
        match rep.as_set() {
            Some(SetRep::Members(e)) => Ok(e.clone()),
            Some(SetRep::Bits(k)) => Ok(scalar_rep(k)),
            Some(SetRep::Mask(id)) => Ok(self.u().universe(id).rep().clone()),
            None => bug("a member of a value that is no represented set"),
        }
    }

    /// Runs `body` on each member of the set `x` of form `rep`, in order
    pub(super) fn each_value(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        x: &StagedVal,
        body: &dyn Fn(&mut BlockBuilder<'_, '_>, StagedVal) -> LR<()>,
    ) -> LR<()> {
        let u = self.u();
        if let Rep::Members(..) = rep {
            return carry(|held| {
                b.for_range_val("i", u64v(0), x.clone().field(0)?, |b, i| {
                    held.hold(body(b, x.clone().field(1)?.index(i)?))
                })
            });
        }
        let Some(bits) = Bits::of(rep, x, u)? else {
            return bug("the members of a value that is no represented set");
        };
        carry(|held| {
            mask::each(b, &bits, &mask::Way::Up, x, &mut |b, at| {
                let member = match rep.as_set() {
                    Some(SetRep::Mask(id)) => u.universe(id).member(b, &at, u)?,
                    Some(SetRep::Bits(k)) => self.member(k, &at)?,
                    Some(SetRep::Members(_)) | None => {
                        return held.hold(bug("a set of bits without a universe"));
                    }
                };
                held.hold(body(b, member))
            })
        })
    }

    pub(super) fn set(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        SetExpr { source, held, .. }: &SetExpr,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let u = self.u();
        if *rep == Rep::Handle {
            let out = self.buffer(b)?;
            match source {
                SetSource::Listed(xs) => {
                    xs.iter().try_for_each(|x| self.collect(b, &out, rep, x))?
                }
                SetSource::Comprehension { kind, plan, body } => {
                    self.comprehend(b, (*kind, plan, body), &out, rep)?;
                }
                SetSource::Image { base, graph } => self.images(b, (base, graph), &out, rep)?,
                SetSource::Combine(..) | SetSource::Flatten(_) | SetSource::Power(_) => {
                    return bug("an operation on sets held whole outside the arena");
                }
            }
            let xs = vec![out.get(), StagedVal::u32(held.bits())];
            return self.arena(b, ArenaFn::SetOfVec, xs, None);
        }
        let elem = self.elem_rep(rep)?;
        if let SetSource::Combine(op, x, y) = source
            && !matches!(rep, Rep::Members(..))
        {
            let (left, left_in) = self.set_bits(b, x, rep)?;
            if let (Some(inside), SetOp::Union | SetOp::Difference) = (&left_in, op) {
                self.guard_fail(b, inside.clone(), None)?;
            }
            let (right, right_in) = self.set_bits(b, y, rep)?;
            if let (Some(inside), SetOp::Union) = (&right_in, op) {
                self.guard_fail(b, inside.clone(), None)?;
            }
            if let (Some(a), Some(c), SetOp::Intersect) = (left_in, right_in, op) {
                let inside = a.or(c)?;
                self.guard_fail(b, inside, None)?;
            }
            let (Some(left), Some(right)) = (Bits::of(rep, &left, u)?, Bits::of(rep, &right, u)?)
            else {
                return bug("a set of bits without words");
            };
            let joined = left.zip(right, |x, y| match op {
                SetOp::Union => x.bit_or(y),
                SetOp::Intersect => x.bit_and(y),
                SetOp::Difference => x.bit_and(y.bit_not()?),
            })?;
            return Ok(joined.held()?);
        }
        if let SetSource::Image { base, graph } = source
            && let Some(moved) = self.moved_image(b, base, graph, rep)?
        {
            return Ok(moved);
        }
        let e = &elem;
        let out = b.let_val("set", rep.zero(u)?)?;
        match source {
            SetSource::Image { base, graph } => self.images(b, (base, graph), &out, rep)?,
            SetSource::Listed(xs) => {
                for x in xs {
                    self.collect(b, &out, rep, x)?;
                }
            }
            SetSource::Combine(op, x, y) => {
                let lv = self.operand_in(b, x, rep)?;
                let left = b.let_val("left", lv)?;
                let rv = self.operand_in(b, y, rep)?;
                let right = b.let_val("right", rv)?;
                match op {
                    SetOp::Union => {
                        b.assign_local(&out, left.get())?;
                        self.extend(b, &out, rep, right.get())?;
                    }
                    SetOp::Intersect | SetOp::Difference => {
                        carry(|held| {
                            b.for_range_val("i", u64v(0), left.get().field(0)?, |b, i| {
                                let item = left.get().field(1)?.index(i)?;
                                let found = held.hold(self.contains(b, &right, &item, e))?;
                                let keep = if *op == SetOp::Intersect {
                                    found
                                } else {
                                    found.logical_not()?
                                };
                                b.if_then(keep, |b| held.hold(self.insert(b, &out, rep, item)))
                            })
                        })?;
                    }
                }
            }
            SetSource::Flatten(v) => {
                let r = self.rep_of(v)?;
                if self.elem_rep(&r)? != *rep {
                    return self.l.no(
                        DeclineRule::IncompatibleRegisterForm,
                        "a union of sets of another form than its own",
                    );
                }
                let family = b.let_val("sets", self.operand(v, &r)?)?;
                self.each_value(b, &r, &family.get(), &|b, set| {
                    if let Rep::Members(..) = rep {
                        return self.extend(b, &out, rep, set);
                    }
                    let set = b.share("part", set)?;
                    let sofar = out.get();
                    let (Some(x), Some(y)) = (Bits::of(rep, &sofar, u)?, Bits::of(rep, &set, u)?)
                    else {
                        return bug("a set of bits without words");
                    };
                    let joined = x.zip(y, |x, y| x.bit_or(y))?.held()?;
                    Ok(b.assign_local(&out, joined)?)
                })?;
            }
            SetSource::Power(v) => {
                // each subset is a mask over the base's members, listed first
                let base = b.let_val("base", self.operand(v, e)?)?;
                let r = self.elem_rep(e)?;
                let cap = u64::from(POWER_ROOM);
                let listed = b.let_val("listed", StagedVal::fill(r.zero(u)?, cap))?;
                let n = b.let_val("n", u64v(0))?;
                self.each_value(b, e, &base.get(), &|b, x| {
                    self.guard_fail(b, n.get().lt(u64v(cap))?, None)?;
                    b.assign(listed.place().index(n.get())?, x)?;
                    Ok(b.assign_local(&n, n.get().wrapping_add(u64v(1))?)?)
                })?;
                carry(|held| {
                    let end = u64v(1).shift_left(n.get())?;
                    b.for_range_val("mask", u64v(0), end, |b, mask| {
                        let part = b.let_val("subset", e.zero(u)?)?;
                        b.for_range_val("j", u64v(0), n.get(), |b, j| {
                            let present =
                                mask.shift_right(j.clone())?.bit_and(u64v(1))?.ne(u64v(0))?;
                            b.if_then(present, |b| {
                                let x = listed.get().index(j)?;
                                held.hold(self.collect_value(b, &part, e, &r, x))
                            })
                        })?;
                        held.hold(self.collect_value(b, &out, rep, e, part.get()))
                    })
                })?;
            }
            SetSource::Comprehension { kind, plan, body } => {
                self.comprehend(b, (*kind, plan, body), &out, rep)?;
            }
        }
        Ok(out.get())
    }

    /// The image of the bits of `base` under `graph` as the bits of a set of form `rep`, none
    /// where either set is held otherwise or a value has no bit
    fn moved_image(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        base: &CoreVal,
        graph: &[(CanonValue, CanonValue)],
        rep: &Rep,
    ) -> LR<Option<StagedVal>> {
        let u = self.u();
        let held = self.rep_of(base)?;
        let bit = |rep: &Rep, v: &CanonValue| match rep.as_set()? {
            SetRep::Bits(k) => (Kind::of_value(v) == Some(k)).then(|| u.index(v)).flatten(),
            SetRep::Mask(id) => u.universe(id).position(v),
            SetRep::Members(_) => None,
        };
        let pairs = (graph.iter())
            .map(|(x, y)| Some((bit(&held, x)?, bit(rep, y)?)))
            .collect::<Option<Vec<_>>>();
        let zero = rep.zero(u)?;
        let (Some(mut pairs), Some(into)) = (pairs, Bits::of(rep, &zero, u)?) else {
            return Ok(None);
        };
        pairs.sort_unstable();
        let value = b.share("bits", self.operand(base, &held)?)?;
        let Some(bits) = Bits::of(&held, &value, u)? else {
            return Ok(None);
        };
        let words = mask::moved(bits.words(), pairs.into_iter(), into.words().len())?;
        Ok(Some(into.replaced(words).held()?))
    }

    /// Puts what `graph` gives each member of `base` in the set `out`
    pub(super) fn images(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        (base, graph): (&CoreVal, &[(CanonValue, CanonValue)]),
        out: &StagedLocal,
        rep: &Rep,
    ) -> LR<()> {
        for (x, y) in graph {
            let held = self.binary(b, CoreBinOp::In, &CoreVal::Static(x.clone()), base)?;
            carry(|k| {
                b.if_then(held, |b| {
                    k.hold(self.collect(b, out, rep, &CoreVal::Static(y.clone())))
                })
            })?;
        }
        Ok(())
    }

    /// Puts every member a comprehension makes in the set `out`
    fn comprehend(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        (kind, plan, body): (Collect, &IterPlan, &Block),
        out: &StagedLocal,
        rep: &Rep,
    ) -> LR<()> {
        self.clone().plan(b, &plan.bounds, Course::Whole, &|cx, b| {
            cx.block_then(b, body, &|cx, b, v| match kind {
                Collect::Map => cx.collect(b, out, rep, v),
                Collect::Filter => {
                    let bound = &plan.bounds[0];
                    let x = CoreVal::Dynamic(bound.elem, bound.sort.clone());
                    let keep = cx.boolean(v)?;
                    carry(|held| b.if_then(keep, |b| held.hold(cx.collect(b, out, rep, &x))))
                }
            })
        })
    }
}
