//! Whether two register values are equal, or which one TLC orders first. The comparison of a
//! form of many parts is one function the module's others call

use warpspec_intern::gm::FAILED;
use warpspec_lir::build::{BlockBuilder, BuildError, BuildResult, ModuleBuilder, StagedArg};
use warpspec_lir::build::{StagedLocal, StagedVal};
use warpspec_lir::ir::{ExprKind, Ty};

use super::Repeats;
use super::edge::{EdgeStates, Side};
use super::live::Edit;
use super::mask::Bits;
use super::parts::{self, Vars};
use super::rep::{Rep, Seen, SeqPack, Universes, index, visit_program};
use super::stop::{LR, bug, carry};
use super::walk::{Lowering, u64v};
use crate::pipeline::core_ir::CoreProgram;
use crate::pipeline::types::{DeclineReason, Sort};

impl Edit {
    /// Compare the unchanged bits (including the length) and just the replaced scalar.
    /// A value outside the slot's encoding is unequal, not an encoding fault
    pub(super) fn equal(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        vars: Vars<'_>,
        states: &EdgeStates,
        replacement: StagedVal,
    ) -> LR<StagedVal> {
        let Some(entry) = vars.entry(self.var, &self.key) else {
            return bug("missing sequence entry");
        };
        let s = states.read(Side::Current)?.get();
        let other = states.read(self.side)?.get();
        let actual = entry.field.read(b, &other, entry.rep, vars.u)?;
        let mut same = actual.eq(replacement)?;
        if let Some(held) = entry.held(&s)? {
            same = held.logical_not()?.or(same)?;
        }
        if self.side == Side::Next {
            let mut rest = vars.fields[self.var.index()].masks()?;
            for (word, bits) in entry.field.masks()? {
                for (w, mask) in &mut rest {
                    if *w == word {
                        *mask &= !bits;
                    }
                }
            }
            let unchanged = parts::Compared::Edge(rest).emit(b, states, vars.used)?;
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
            Rep::Fun(_, r) | Rep::Members(r, _) | Rep::Graph(_, r, _) | Rep::Seq(r, _) => {
                self.add(r, u)
            }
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

    /// The place of `rep` among the forms with functions, which names them
    fn form(&self, rep: &Rep) -> Option<usize> {
        self.forms.iter().position(|r| r == rep)
    }

    /// The result of the function `name` on `x` and `y`, or none where the module being built
    /// has none
    fn call(
        b: &mut BlockBuilder<'_, '_>,
        name: &str,
        (x, y): (&StagedVal, &StagedVal),
    ) -> BuildResult<Option<StagedVal>> {
        let args = vec![StagedArg::value(x.clone()), StagedArg::value(y.clone())];
        match b.call(name, args) {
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
        Rep::Fun(_, r) | Rep::Members(r, _) | Rep::Graph(_, r, _) => parts(r, u).saturating_add(5),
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
        Rep::Fun(_, r) | Rep::Members(r, _) | Rep::Graph(_, r, _) | Rep::Seq(r, _) => ordered(r, l),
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
    if let Rep::Variants(rows) = rep
        && let Some(row) = built_row(x).or_else(|| built_row(y))
    {
        return eq_row(b, rows, row, x, y, u);
    }
    let shared = match CompareCost::of(rep, &u.compared) {
        CompareCost::OneValue | CompareCost::SmallFlat => return x.clone().eq(y.clone()),
        CompareCost::SharedCall(form) => Some(same(form)),
        CompareCost::ByParts => None,
    };
    let x = b.share("left", x.clone())?;
    let y = b.share("right", y.clone())?;
    if let Some(name) = shared
        && let Some(equal) = Compared::call(b, &name, (&x, &y))?
    {
        return Ok(equal);
    }
    eq_parts(b, rep, &x, &y, u)
}

/// The row of the variant `x` builds, none where only a run knows it
fn built_row(x: &StagedVal) -> Option<usize> {
    let ExprKind::Tuple(parts) = &x.as_expr().kind else {
        return None;
    };
    match parts.first()?.kind {
        ExprKind::Int(tag) => usize::try_from(tag).ok(),
        _ => None,
    }
}

/// [`eq`] of two variants, one of them built in `row`. The payloads of the other rows are zero
/// in both wherever the rows match, so only that of `row` is read
fn eq_row(
    b: &mut BlockBuilder<'_, '_>,
    rows: &[Rep],
    row: usize,
    x: &StagedVal,
    y: &StagedVal,
    u: &Universes,
) -> BuildResult<StagedVal> {
    let x = b.share("left", x.clone())?;
    let y = b.share("right", y.clone())?;
    let same = b.let_val("same", x.clone().field(0)?.eq(y.clone().field(0)?)?)?;
    let Some(payload) = rows.get(row) else {
        return Err(BuildError::InvalidLayout(format!(
            "a variant built in row {row}"
        )));
    };
    let at = index(row + 1)?;
    b.if_then(same.get(), |b| {
        let equal = eq(b, payload, &x.field(at)?, &y.field(at)?, u)?;
        b.assign_local(&same, equal)
    })?;
    Ok(same.get())
}

/// What an equality test of two values of one form costs, cheapest first, which decides the
/// code it becomes
enum CompareCost {
    /// One machine word at most, compared as it is
    OneValue,
    /// At most four such words, compared in one operation: both sides share a form, so atom
    /// ranks and set bits refer to the same universe
    SmallFlat,
    /// A call of the function of this form in [`Compared`]
    SharedCall(usize),
    /// Code for each part, written in place
    ByParts,
}

impl CompareCost {
    fn of(rep: &Rep, compared: &Compared) -> Self {
        let flat = match rep {
            _ if one_value(rep) => return Self::OneValue,
            Rep::Tuple(rs) => rs.len() <= 4 && rs.iter().all(one_value),
            Rep::Record(fs) => fs.len() <= 4 && fs.iter().all(|(_, r)| one_value(r)),
            _ => false,
        };
        match compared.form(rep) {
            _ if flat => Self::SmallFlat,
            Some(form) => Self::SharedCall(form),
            None => Self::ByParts,
        }
    }

    /// The most entries of this cost compared one by one rather than in a loop
    fn unrolled(&self) -> u64 {
        match self {
            Self::OneValue => 8,
            Self::SmallFlat | Self::SharedCall(_) | Self::ByParts => 1,
        }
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
        Rep::Tuple(rs) => eq_fields(b, rs.iter(), x, y, u),
        Rep::Record(fs) => eq_fields(b, fs.iter().map(|(_, r)| r), x, y, u),
        Rep::Members(e, cap) | Rep::Graph(_, e, cap) => eq_listed(b, e, *cap, x, y, u),
        Rep::Seq(e, spec) => match spec.pack {
            Some(id) => u.seq_pack(id).eq(x, y),
            None => eq_listed(b, e, spec.cap, x, y, u),
        },
        Rep::Fun(k, r) => {
            // absent entries hold the zero, so the entries compare whole
            let present = u.present(*k);
            let mut all = present.same(&x.clone().field(0)?, &y.clone().field(0)?)?;
            let keys = u.keys(*k).len() as u64;
            if keys > CompareCost::of(r, &u.compared).unrolled() {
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

/// Whether every field of two products is equal, `fields` the forms of theirs
fn eq_fields<'r>(
    b: &mut BlockBuilder<'_, '_>,
    fields: impl Iterator<Item = &'r Rep>,
    x: &StagedVal,
    y: &StagedVal,
    u: &Universes,
) -> BuildResult<StagedVal> {
    let mut all = StagedVal::bool(true);
    for (i, r) in fields.enumerate() {
        let i = index(i)?;
        let part = eq(b, r, &x.clone().field(i)?, &y.clone().field(i)?, u)?;
        all = all.and(part)?;
        all = b.share("equal", all)?;
    }
    Ok(all)
}

/// Whether two arrays of up to `cap` entries with their lengths are equal
fn eq_listed(
    b: &mut BlockBuilder<'_, '_>,
    rep: &Rep,
    cap: u32,
    x: &StagedVal,
    y: &StagedVal,
    u: &Universes,
) -> BuildResult<StagedVal> {
    let n = x.clone().field(0)?;
    let same = b.let_val("same", n.clone().eq(y.clone().field(0)?)?)?;
    let end = walked(n, cap)?;
    b.if_then(same.get(), |b| {
        let (x, y) = (x.clone().field(1)?, y.clone().field(1)?);
        every_entry(b, rep, x, y, end, &same, u)
    })?;
    Ok(same.get())
}

/// How many entries a walk reads of `len`. A length never passes the capacity, and the walk
/// never reads past it
fn walked(len: StagedVal, cap: u32) -> BuildResult<StagedVal> {
    let cap = u64v(u64::from(cap));
    StagedVal::select(len.clone().le(cap.clone())?, len, cap)
}

/// One entry from each side of a comparison
type Pair = (StagedVal, StagedVal);

/// The entries at one place of the arrays two register values hold after their lengths
fn entries(
    x: StagedVal,
    y: StagedVal,
) -> impl FnOnce(&mut BlockBuilder<'_, '_>, StagedVal) -> BuildResult<Pair> {
    |_, j| Ok((x.field(1)?.index(j.clone())?, y.field(1)?.index(j)?))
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
        if let Some(form) = self.u.compared.form(rep)
            && let Some(less) = Compared::call(b, &before(form), (&x, &y))?
        {
            return Ok(less);
        }
        self.less_parts(b, rep, x, y)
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
            Rep::Handle if self.view.is_some() => Err(DeclineReason::IdentitySensitive {
                op: None,
                expr: None,
                why: "an ambiguous handle order under VIEW".into(),
            }
            .into()),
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
                self.less_listed(b, e, *cap, (m, n), entries(x, y))
            }
            Rep::Seq(e, spec) => match spec.pack {
                Some(id) => {
                    let pack = u.seq_pack(id);
                    let m = b.share("len_l", pack.len(&x)?)?;
                    let n = b.share("len_r", pack.len(&y)?)?;
                    self.less_listed(b, e, spec.cap, (m, n), |b, j| {
                        Ok((pack.get(b, &x, j.clone())?, pack.get(b, &y, j)?))
                    })
                }
                None => {
                    let (m, n) = (x.clone().field(0)?, y.clone().field(0)?);
                    self.less_listed(b, e, spec.cap, (m, n), entries(x, y))
                }
            },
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
            Rep::Graph(_, entry, cap) => {
                let Some((key, value)) = Rep::entry(entry) else {
                    return bug("a listed function without entries");
                };
                // a domain is a set, compared as one before any value is
                let part = |x: &StagedVal, y: &StagedVal, j: StagedVal, part| {
                    let x = x.clone().field(1)?.index(j.clone())?.field(part)?;
                    BuildResult::Ok((x, y.clone().field(1)?.index(j)?.field(part)?))
                };
                let (m, n) = (x.clone().field(0)?, y.clone().field(0)?);
                let end = b.share("end", walked(m.clone(), *cap)?)?;
                let same = b.let_val("same", m.clone().eq(n.clone())?)?;
                b.if_then(same.get(), |b| {
                    b.for_range_val("j", u64v(0), end.clone(), |b, j| {
                        let (p, q) = part(&x, &y, j, 0)?;
                        let differ = eq(b, key, &p, &q, u)?.logical_not()?;
                        b.if_then(differ, |b| {
                            b.assign_local(&same, StagedVal::bool(false))?;
                            b.break_loop()
                        })
                    })
                })?;
                let domains = self.less_listed(b, key, *cap, (m, n), |_, j| part(&x, &y, j, 0))?;
                self.less_entries(b, value, (domains, same.get()), end, |_, j| {
                    part(&x, &y, j, 1)
                })
            }
            Rep::Fun(k, r) => {
                // a domain is a set, compared as one before any value is
                let (m, n) = (x.clone().field(0)?, y.clone().field(0)?);
                let present = u.present(*k);
                let domains = present.bits(&m)?.less(present.bits(&n)?)?;
                let keys = u64v(u.keys(*k).len() as u64);
                // an absent key holds the zero in both, so only live values differ
                self.less_entries(b, r, (domains, present.same(&m, &n)?), keys, entries(x, y))
            }
        }
    }

    /// The order of two lists of lengths `m` and `n`, at most `cap`: the shorter first, then by
    /// the first pair of entries that differ
    fn less_listed(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        cap: u32,
        (m, n): (StagedVal, StagedVal),
        pair: impl FnOnce(&mut BlockBuilder<'_, '_>, StagedVal) -> BuildResult<Pair>,
    ) -> LR<StagedVal> {
        let end = walked(m.clone(), cap)?;
        let shape = (m.clone().lt(n.clone())?, m.eq(n)?);
        self.less_entries(b, rep, shape, end, pair)
    }

    /// The order of two collections whose lengths or domains give `(less, same)`: where those
    /// are the same, the order of the first pair of entries below `end` that differ
    fn less_entries(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        (less, same): (StagedVal, StagedVal),
        end: StagedVal,
        pair: impl FnOnce(&mut BlockBuilder<'_, '_>, StagedVal) -> BuildResult<Pair>,
    ) -> LR<StagedVal> {
        let less = b.let_val("less", less)?;
        carry(|held| {
            b.if_then(same, |b| {
                b.for_range_val("j", u64v(0), end, |b, j| {
                    let (a, c) = pair(b, j)?;
                    let differ = eq(b, rep, &a, &c, self.u)?.logical_not()?;
                    b.if_then(differ, |b| {
                        let cmp = held.hold(self.less(b, rep, a, c))?;
                        b.assign_local(&less, cmp)?;
                        b.break_loop()
                    })
                })
            })
        })?;
        Ok(less.get())
    }
}

#[cfg(test)]
mod tests {
    use std::fs;

    use warpspec_cranelift::CompiledModel;
    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};
    use warpspec_lir::interp::{Interp, Value};
    use warpspec_lir::ir::Int;

    use crate::pipeline::types::{CompileRequest, CompileTarget, EffectGrant};
    use crate::pipeline::{CompileOptions, compile};

    /// A record compared with one built in the step is equal only on the same fields holding the
    /// same values, whichever side is built
    #[test]
    fn a_built_variant_equals_only_its_own_fields_and_values() {
        let tla = r#"---- MODULE BuiltVariant ----
EXTENDS Naturals
VARIABLES m, n
Init == /\ m \in {[tag |-> "a", x |-> i] : i \in 0..1}
                 \cup {[tag |-> "b", x |-> i, y |-> j] : i \in 0..1, j \in 0..1}
                 \cup {[tag |-> "c", x |-> i, z |-> j] : i \in 0..1, j \in 0..1}
        /\ n \in 0..1
Next == UNCHANGED <<m, n>>
Short == (m = [tag |-> "a", x |-> n]) <=> (m.tag = "a" /\ m.x = n)
Long == ([tag |-> "b", x |-> n, y |-> 1 - n] = m) <=> (m.tag = "b" /\ m.x = n /\ m.y = 1 - n)
Never == m # [tag |-> "c", x |-> n, z |-> n]
====
"#;
        let dir = tempfile::tempdir().unwrap();
        let (spec, cfg) = (
            dir.path().join("BuiltVariant.tla"),
            dir.path().join("M.cfg"),
        );
        fs::write(&spec, tla).unwrap();
        fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANTS Short Long Never\n").unwrap();
        let snapshot = startup(
            &spec,
            &cfg,
            RunConfig::recorded(Options::default(), Limits::default()),
            |outcome| match outcome {
                StartupOutcome::Ready(ready) => Ok(ready.snapshot().unwrap().clone()),
                StartupOutcome::Settled(_) => panic!("unexpected settled startup"),
            },
        )
        .unwrap();
        let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
        let input = snapshot.compiler_input(request).unwrap();
        let package = compile(&input, CompileOptions::default()).unwrap();
        let module = package.lir().unwrap();
        let jit = CompiledModel::compile(module).unwrap();
        let lir = Interp::new(module).unwrap();
        let states: Vec<_> = module
            .meta
            .init
            .chunks(module.meta.words as usize)
            .collect();
        assert_eq!(states.len(), 20);
        let mut failed = [0; 3];
        for s in states {
            for (code, failed) in (1u32..).zip(&mut failed) {
                let words = s.iter().map(|&w| Value::int(Int::U64, w.into())).collect();
                let args = &mut [Value::Array(words), Value::int(Int::U32, code.into())];
                let found = lir.call("invariant_failed", args, None).unwrap().bits();
                assert_eq!(found, jit.invariant_failed(s, code).map(u128::from));
                *failed += u32::from(found != Some(0));
            }
        }
        assert_eq!(failed, [0, 0, 2]);
    }
}
