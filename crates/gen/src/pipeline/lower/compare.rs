//! Whether two register values are equal, or which one TLC orders first. The comparison of a
//! form of many parts is one function the module's others call

use warpspec_intern::gm::FAILED;
use warpspec_lir::build::{BlockBuilder, BuildError, BuildResult, ModuleBuilder, StagedArg};
use warpspec_lir::build::{StagedLocal, StagedVal};
use warpspec_lir::ir::Ty;

use super::Repeats;
use super::live::Edit;
use super::mask::Bits;
use super::parts::{self, Vars};
use super::rep::{Rep, Seen, SeqPack, Universes, index, visit_program};
use super::stop::{LR, bug, carry};
use super::walk::{Lowering, bitmask_less, u64v};
use crate::pipeline::core_ir::CoreProgram;
use crate::pipeline::types::Sort;

impl Edit {
    /// Compare the unchanged bits (including the length) and just the replaced scalar.
    /// A value outside the slot's encoding is unequal, not an encoding fault
    pub(super) fn equal(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        vars: Vars<'_>,
        s: StagedVal,
        other: StagedVal,
        replacement: StagedVal,
    ) -> LR<StagedVal> {
        let Some(entry) = vars.entry(self.var, &self.key) else {
            return bug("missing sequence entry");
        };
        let actual = entry.field.read(b, &other, entry.rep, vars.u)?;
        let mut same = actual.eq(replacement)?;
        if let Some(held) = entry.held(&s)? {
            same = held.logical_not()?.or(same)?;
        }
        if self.next {
            let mut rest = vars.fields[self.var.index()].masks()?;
            for (word, bits) in entry.field.masks()? {
                for (w, mask) in &mut rest {
                    if *w == word {
                        *mask &= !bits;
                    }
                }
            }
            let Some(unchanged) =
                parts::Compared::Edge(rest).emit(b, &s, Some(&other), vars.words as u64)?
            else {
                return bug("an edge comparison without a successor");
            };
            same = same.and(unchanged)?;
        }
        Ok(same)
    }
}

/// The forms of many parts a program's values have
#[derive(Default)]
pub struct Compared {
    forms: Vec<Rep>,
    repeats: Repeats,
}

impl Compared {
    /// The forms the bound expressions of `p` have and those inside them, each of enough parts
    /// for a function
    pub(super) fn of(p: &CoreProgram, var_reps: &[Rep], u: &Universes, repeats: Repeats) -> Self {
        let mut forms = Compared {
            forms: Vec::new(),
            repeats,
        };
        var_reps.iter().for_each(|rep| forms.add(rep, u));
        let mut seen: Vec<Sort> = Vec::new();
        visit_program(p, &mut |at| {
            // a sort without a form is declined where the walk meets it
            if let Seen::Let(_, sort, _) = at
                && !seen.contains(sort)
            {
                seen.push(sort.clone());
                if let Ok(rep) = Rep::of(sort, u) {
                    forms.add(&rep, u);
                }
            }
        });
        forms
    }

    /// Adds the forms inside `rep`, then `rep`, so a function calls only earlier ones
    fn add(&mut self, rep: &Rep, u: &Universes) {
        if self.forms.contains(rep) {
            return;
        }
        match rep {
            Rep::Handle | Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) | Rep::Mask(_) => {}
            Rep::Tuple(rs) | Rep::Variants(rs) => rs.iter().for_each(|r| self.add(r, u)),
            Rep::Record(fs) => fs.iter().for_each(|(_, r)| self.add(r, u)),
            Rep::Fun(_, r) | Rep::Members(r, _) | Rep::Seq(r, _) => self.add(r, u),
        }
        if parts(rep, u) >= self.repeats.compared() {
            self.forms.push(rep.clone());
        }
    }

    /// Defines the functions, before any that compares
    pub fn declare(&self, out: &mut ModuleBuilder, l: &Lowering<'_>) -> LR<()> {
        for (i, rep) in self.forms.iter().enumerate() {
            let ty = rep.ty(l.u);
            let pass = self.repeats.pass();
            out.func(same(i), Ty::Bool, false, |f| {
                let x = f.param("x", ty.clone(), pass)?;
                let y = f.param("y", ty.clone(), pass)?;
                let mut b = f.body();
                let equal = eq_parts(&mut b, rep, &x.get(), &y.get(), l.u)?;
                b.ret(equal)
            })?;
            if !ordered(rep, l) {
                continue;
            }
            carry(|held| {
                out.func(before(i), Ty::Bool, false, |f| {
                    let x = f.param("x", ty.clone(), pass)?;
                    let y = f.param("y", ty.clone(), pass)?;
                    let mut b = f.body();
                    let less = held.hold(l.less_parts(&mut b, rep, x.get(), y.get()))?;
                    b.ret(less)
                })
            })?;
        }
        Ok(())
    }

    /// The result of the function `name` gives for `rep` on `x` and `y`, or none where the
    /// module being built has none
    fn call(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        name: fn(usize) -> String,
        rep: &Rep,
        (x, y): (&StagedVal, &StagedVal),
    ) -> BuildResult<Option<StagedVal>> {
        let Some(i) = self.forms.iter().position(|r| r == rep) else {
            return Ok(None);
        };
        let args = vec![StagedArg::value(x.clone()), StagedArg::value(y.clone())];
        match b.call(&name(i), args) {
            Ok(found) => Ok(Some(found)),
            // the pruned states' decoder shares no function with the search
            Err(BuildError::UnknownFunc(_)) => Ok(None),
            Err(e) => Err(e),
        }
    }
}

fn same(i: usize) -> String {
    format!("same_form_{i}")
}

fn before(i: usize) -> String {
    format!("before_form_{i}")
}

/// How many parts a comparison written in place handles apart
fn parts(rep: &Rep, u: &Universes) -> usize {
    match rep {
        Rep::Handle | Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) => 1,
        Rep::Mask(_) => 2,
        Rep::Tuple(rs) | Rep::Variants(rs) => rs
            .iter()
            .map(|r| parts(r, u))
            .fold(1, usize::saturating_add),
        Rep::Record(fs) => (fs.iter().map(|(_, r)| parts(r, u))).fold(1, usize::saturating_add),
        // a loop over the entries
        Rep::Fun(_, r) | Rep::Members(r, _) => parts(r, u).saturating_add(5),
        Rep::Seq(r, spec) => match spec.pack {
            Some(id) => u.seq_pack(id).leaf_count(),
            None => parts(r, u).saturating_add(5),
        },
    }
}

/// Whether the module can order two values of form `rep`
fn ordered(rep: &Rep, l: &Lowering<'_>) -> bool {
    match rep {
        Rep::Handle => l.view.is_none(),
        Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) | Rep::Mask(_) => true,
        Rep::Tuple(rs) | Rep::Variants(rs) => rs.iter().all(|r| ordered(r, l)),
        Rep::Record(fs) => fs.iter().all(|(_, r)| ordered(r, l)),
        Rep::Fun(_, r) | Rep::Members(r, _) | Rep::Seq(r, _) => ordered(r, l),
    }
}

/// The fast, affirmative case of equality on canonical arena handles. Different handles
/// still need TLC's checked comparison, which may fail instead of answering false.
pub(super) fn same_handle(x: &StagedVal, y: &StagedVal) -> BuildResult<StagedVal> {
    x.clone()
        .eq(y.clone())?
        .and(x.clone().ne(StagedVal::u32(FAILED))?)
}

pub(super) struct PackedTuple<'a> {
    pack: &'a SeqPack,
    elem: &'a Rep,
    len: usize,
}

impl<'a> PackedTuple<'a> {
    pub fn new(seq: &'a Rep, tuple: &Rep, u: &'a Universes) -> Option<Self> {
        let (Rep::Seq(elem, spec), Rep::Tuple(fields)) = (seq, tuple) else {
            return None;
        };
        let pack = u.seq_pack(spec.pack?);
        fields
            .iter()
            .all(|field| field == elem.as_ref())
            .then_some(Self {
                pack,
                elem,
                len: fields.len(),
            })
    }

    pub fn equal(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        seq: &StagedVal,
        tuple: &StagedVal,
        u: &Universes,
    ) -> BuildResult<StagedVal> {
        if self.len > self.pack.cap as usize {
            return Ok(StagedVal::bool(false));
        }
        let mut same = self.pack.len(seq)?.eq(u64v(self.len as u64))?;
        for i in 0..self.len {
            let a = self.pack.get_const(b, seq, i)?;
            let c = tuple.clone().field(index(i)?)?;
            same = same.and(eq(b, self.elem, &a, &c, u)?)?;
        }
        Ok(same)
    }
}

/// Whether the register values `x` and `y` (pure expressions) of form `rep` are equal. A
/// set or sequence compares its lengths, then its elements below the length in a loop that
/// stops at the first pair that differs
pub fn eq(
    b: &mut BlockBuilder<'_, '_>,
    rep: &Rep,
    x: &StagedVal,
    y: &StagedVal,
    u: &Universes,
) -> BuildResult<StagedVal> {
    // Flat values use one LIR comparison. The operands share a register form, so
    // atom ranks and set bits refer to the same universe on both sides.
    let small_flat = match rep {
        Rep::Tuple(rs) => rs.len() <= 4 && rs.iter().all(one_value),
        Rep::Record(fs) => fs.len() <= 4 && fs.iter().all(|(_, r)| one_value(r)),
        _ => false,
    };
    if one_value(rep) || small_flat {
        return x.clone().eq(y.clone());
    }
    let x = b.share("left", x.clone())?;
    let y = b.share("right", y.clone())?;
    match u.compared.call(b, same, rep, (&x, &y))? {
        Some(equal) => Ok(equal),
        None => eq_parts(b, rep, &x, &y, u),
    }
}

/// [`eq`] of two values bound once, part by part
fn eq_parts(
    b: &mut BlockBuilder<'_, '_>,
    rep: &Rep,
    x: &StagedVal,
    y: &StagedVal,
    u: &Universes,
) -> BuildResult<StagedVal> {
    match rep {
        Rep::Handle | Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) => x.clone().eq(y.clone()),
        Rep::Variants(rows) => {
            let mut all = x.clone().field(0)?.eq(y.clone().field(0)?)?;
            for (i, r) in rows.iter().enumerate() {
                let j = index(i + 1)?;
                let part = eq(b, r, &x.clone().field(j)?, &y.clone().field(j)?, u)?;
                all = all.and(part)?;
                all = b.share("equal", all)?;
            }
            Ok(all)
        }
        Rep::Mask(_) => {
            let (Some(x), Some(y)) = (Bits::of(rep, x, u)?, Bits::of(rep, y, u)?) else {
                return Ok(StagedVal::bool(false));
            };
            x.zip(y, |x, y| x.bit_xor(y))?.none()
        }
        Rep::Tuple(rs) => {
            let mut all = StagedVal::bool(true);
            for (i, r) in rs.iter().enumerate() {
                let i = index(i)?;
                let part = eq(b, r, &x.clone().field(i)?, &y.clone().field(i)?, u)?;
                all = all.and(part)?;
                all = b.share("equal", all)?;
            }
            Ok(all)
        }
        Rep::Record(fs) => {
            let mut all = StagedVal::bool(true);
            for (i, (_, r)) in fs.iter().enumerate() {
                let i = index(i)?;
                let part = eq(b, r, &x.clone().field(i)?, &y.clone().field(i)?, u)?;
                all = all.and(part)?;
                all = b.share("equal", all)?;
            }
            Ok(all)
        }
        Rep::Members(e, cap) => {
            let n = x.clone().field(0)?;
            let same = b.let_val("same", n.clone().eq(y.clone().field(0)?)?)?;
            // a length never passes the capacity, and the walk never reads past it
            let cap = StagedVal::u64(u64::from(*cap));
            let end = StagedVal::select(n.clone().le(cap.clone())?, n, cap)?;
            b.if_then(same.get(), |b| {
                every_entry(
                    b,
                    e,
                    x.clone().field(1)?,
                    y.clone().field(1)?,
                    end,
                    &same,
                    u,
                )
            })?;
            Ok(same.get())
        }
        Rep::Seq(e, spec) => {
            if let Some(id) = spec.pack {
                return u.seq_pack(id).eq(x, y);
            }
            let n = x.clone().field(0)?;
            let same = b.let_val("same", n.clone().eq(y.clone().field(0)?)?)?;
            let cap = StagedVal::u64(u64::from(spec.cap));
            let end = StagedVal::select(n.clone().le(cap.clone())?, n, cap)?;
            b.if_then(same.get(), |b| {
                every_entry(
                    b,
                    e,
                    x.clone().field(1)?,
                    y.clone().field(1)?,
                    end,
                    &same,
                    u,
                )
            })?;
            Ok(same.get())
        }
        Rep::Fun(k, r) => {
            // absent entries hold the zero, so the entries compare whole
            let mut all = x.clone().field(0)?.eq(y.clone().field(0)?)?;
            let keys = u.keys(*k).len() as u64;
            if keys > if one_value(r) { 8 } else { 1 } {
                let same = b.let_val("same", all)?;
                b.if_then(same.get(), |b| {
                    every_entry(
                        b,
                        r,
                        x.clone().field(1)?,
                        y.clone().field(1)?,
                        StagedVal::u64(keys),
                        &same,
                        u,
                    )
                })?;
                return Ok(same.get());
            }
            for i in 0..keys {
                let p = x.clone().field(1)?.index(StagedVal::u64(i))?;
                let q = y.clone().field(1)?.index(StagedVal::u64(i))?;
                all = all.and(eq(b, r, &p, &q, u)?)?;
                all = b.share("equal", all)?;
            }
            Ok(all)
        }
    }
}

/// Clears `same` where the arrays `x` and `y` of values of form `rep` differ below `end`
fn every_entry(
    b: &mut BlockBuilder<'_, '_>,
    rep: &Rep,
    x: StagedVal,
    y: StagedVal,
    end: StagedVal,
    same: &StagedLocal,
    u: &Universes,
) -> BuildResult<()> {
    b.for_range_val("j", StagedVal::u64(0), end, |b, j| {
        let (p, q) = (x.index(j.clone())?, y.index(j)?);
        let differ = eq(b, rep, &p, &q, u)?.logical_not()?;
        b.if_then(differ, |b| {
            b.assign_local(same, StagedVal::bool(false))?;
            b.break_loop()
        })
    })
}

/// Whether a value of form `rep` is one machine word at most
fn one_value(rep: &Rep) -> bool {
    matches!(
        rep,
        Rep::Handle | Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_)
    )
}

impl Lowering<'_> {
    /// The strict order used by TLC to normalize a set, with composites compared
    /// by size, domain and then values in the domain's order, never by the packed bits
    pub fn less(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        x: StagedVal,
        y: StagedVal,
    ) -> LR<StagedVal> {
        let (x, y) = (b.share("left", x)?, b.share("right", y)?);
        match self.u.compared.call(b, before, rep, (&x, &y))? {
            Some(less) => Ok(less),
            None => self.less_parts(b, rep, x, y),
        }
    }

    /// [`Self::less`] of two values bound once, part by part
    fn less_parts(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        x: StagedVal,
        y: StagedVal,
    ) -> LR<StagedVal> {
        let u = self.u;
        match rep {
            Rep::Handle if self.view.is_some() => self.no("an ambiguous handle order under VIEW"),
            Rep::Handle => Ok(StagedVal::arena(
                warpspec_lir::ir::ArenaFn::SymLess,
                vec![x, y],
            )?),
            Rep::Int | Rep::Atom(_) => Ok(x.lt(y)?),
            Rep::Bool => Ok(x.logical_not()?.and(y)?),
            Rep::Set(_) | Rep::Mask(_) => match (Bits::of(rep, &x, u)?, Bits::of(rep, &y, u)?) {
                (Some(x), Some(y)) => Ok(x.less(y)?),
                _ => bug("a set of bits without words"),
            },
            Rep::Members(e, cap) => {
                let (m, n) = (x.clone().field(0)?, y.clone().field(0)?);
                let less = b.let_val("less", m.clone().lt(n.clone())?)?;
                // a length never passes the capacity, and the walk never reads past it
                let cap = u64v(u64::from(*cap));
                let end = StagedVal::select(m.clone().le(cap.clone())?, m.clone(), cap)?;
                carry(|held| {
                    b.if_then(m.clone().eq(n)?, |b| {
                        b.for_range_val("j", u64v(0), end, |b, j| {
                            let a = x.field(1)?.index(j.clone())?;
                            let c = y.field(1)?.index(j)?;
                            let differ = eq(b, e, &a, &c, u)?.logical_not()?;
                            b.if_then(differ, |b| {
                                let cmp = held.hold(self.less(b, e, a, c))?;
                                b.assign_local(&less, cmp)?;
                                b.break_loop()
                            })
                        })
                    })
                })?;
                Ok(less.get())
            }
            Rep::Seq(e, spec) => {
                if let Some(id) = spec.pack {
                    let pack = u.seq_pack(id);
                    let m = b.share("len_l", pack.len(&x)?)?;
                    let n = b.share("len_r", pack.len(&y)?)?;
                    let less = b.let_val("less", m.clone().lt(n.clone())?)?;
                    let cap = u64v(u64::from(spec.cap));
                    let end = StagedVal::select(m.clone().le(cap.clone())?, m.clone(), cap)?;
                    carry(|held| {
                        b.if_then(m.clone().eq(n)?, |b| {
                            b.for_range_val("j", u64v(0), end, |b, j| {
                                let a = pack.get(b, &x, j.clone())?;
                                let c = pack.get(b, &y, j)?;
                                let differ = eq(b, e, &a, &c, u)?.logical_not()?;
                                b.if_then(differ, |b| {
                                    let cmp = held.hold(self.less(b, e, a, c))?;
                                    b.assign_local(&less, cmp)?;
                                    b.break_loop()
                                })
                            })
                        })
                    })?;
                    return Ok(less.get());
                }
                let (m, n) = (x.clone().field(0)?, y.clone().field(0)?);
                let less = b.let_val("less", m.clone().lt(n.clone())?)?;
                let cap = u64v(u64::from(spec.cap));
                let end = StagedVal::select(m.clone().le(cap.clone())?, m.clone(), cap)?;
                carry(|held| {
                    b.if_then(m.clone().eq(n)?, |b| {
                        b.for_range_val("j", u64v(0), end, |b, j| {
                            let a = x.field(1)?.index(j.clone())?;
                            let c = y.field(1)?.index(j)?;
                            let differ = eq(b, e, &a, &c, u)?.logical_not()?;
                            b.if_then(differ, |b| {
                                let cmp = held.hold(self.less(b, e, a, c))?;
                                b.assign_local(&less, cmp)?;
                                b.break_loop()
                            })
                        })
                    })
                })?;
                Ok(less.get())
            }
            Rep::Variants(rows) => {
                let (a, c) = (x.clone().field(0)?, y.clone().field(0)?);
                let less = b.let_val("less", a.clone().lt(c.clone())?)?;
                carry(|held| {
                    for (i, row) in rows.iter().enumerate() {
                        let tag = StagedVal::u32(index(i)?);
                        let same = a.clone().eq(tag.clone())?.and(c.clone().eq(tag)?)?;
                        let j = index(i + 1)?;
                        // guard each variant so inactive payloads (e.g. Handle(0)) are never read
                        b.if_then(same, |b| {
                            let cmp = held.hold(self.less(
                                b,
                                row,
                                x.clone().field(j)?,
                                y.clone().field(j)?,
                            ))?;
                            b.assign_local(&less, cmp)
                        })?;
                    }
                    Ok(())
                })?;
                Ok(less.get())
            }
            Rep::Record(_) | Rep::Tuple(_) => {
                let order: Vec<_> = if let Rep::Record(fs) = rep {
                    self.record_order(fs)?
                        .into_iter()
                        .map(|j| (j, &fs[j].1))
                        .collect()
                } else if let Rep::Tuple(xs) = rep {
                    xs.iter().enumerate().collect()
                } else {
                    return bug("non-composite member");
                };
                let less = b.let_val("less", StagedVal::bool(false))?;
                let decided = b.let_val("decided", StagedVal::bool(false))?;
                carry(|held| {
                    for (j, r) in order {
                        let j = index(j)?;
                        b.if_then(decided.get().logical_not()?, |b| {
                            let (a, c) = (x.clone().field(j)?, y.clone().field(j)?);
                            let differ = eq(b, r, &a, &c, u)?.logical_not()?;
                            b.if_then(differ, |b| {
                                let cmp = held.hold(self.less(b, r, a, c))?;
                                b.assign_local(&less, cmp)?;
                                b.assign_local(&decided, StagedVal::bool(true))
                            })
                        })?;
                    }
                    Ok(())
                })?;
                Ok(less.get())
            }
            Rep::Fun(k, r) => {
                // a domain is a set, compared as one before any value is
                let (m, n) = (x.clone().field(0)?, y.clone().field(0)?);
                let domains = bitmask_less(m.clone(), n.clone(), u)?;
                let less = b.let_val("less", domains)?;
                let keys = u64v(u.keys(*k).len() as u64);
                carry(|held| {
                    b.if_then(m.eq(n)?, |b| {
                        // an absent key holds the zero in both, so only live values differ
                        b.for_range_val("key", u64v(0), keys, |b, i| {
                            let a = x.field(1)?.index(i.clone())?;
                            let c = y.field(1)?.index(i)?;
                            let differ = eq(b, r, &a, &c, u)?.logical_not()?;
                            b.if_then(differ, |b| {
                                let cmp = held.hold(self.less(b, r, a, c))?;
                                b.assign_local(&less, cmp)?;
                                b.break_loop()
                            })
                        })
                    })
                })?;
                Ok(less.get())
            }
        }
    }
}
