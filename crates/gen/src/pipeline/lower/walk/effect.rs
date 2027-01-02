//! TLC's runtime operators in a slot walk: `Print`, `PrintT`, `TLCSet` and `TLCGet` of an
//! integer register, as calls of the checker's runtime ([`HostFn`])
//!
//! Each effect carries the number Core gave it in walk order across the slots
//! ([`EffectSite`]), the same in every walk of its slot: the runtime does a numbered print or
//! write once per state expanded, and reads a numbered register once, so `build` and `fault`
//! replaying the walk `successors` made repeat nothing, and a trace replayed to rebuild a step
//! does what TLC did there. One inside run-time loops is known by its number and its place in
//! them ([`super::Turn`]), as its number names every iteration. An invariant's effects and reads happen afresh on each check (number 0)
//!
//! A print passes TLC's one-line form of each value: text known at compile time as bytes, and
//! the parts known only at run time (a Boolean, an integer, a set's members) piece by piece in
//! the order TLC writes them

#![deny(clippy::wildcard_enum_match_arm)]

use warpspec_abi::{CHECK_EFFECT, RunRegister};
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedLocal, StagedVal};
use warpspec_lir::ir::{ArenaFn, HostFn, Int};
use warpspec_value::canon::{CanonValue, Node, Read, Reader, to_tlc_string};
use warpspec_value::{is_name, str_lit};

use super::{At, Ctx, Delivery, Role, Room, u64v};
use crate::pipeline::core_ir::{
    CoreVal, Effect, EffectPhase, EffectSite, LevelOf, Loops, Shown, ShownPart,
};
use crate::pipeline::lower::mask::{self, Bits};
use crate::pipeline::lower::rep::Rep;
use crate::pipeline::lower::stop::{LR, bug, carry};

/// A print being written: its token and the text not yet passed to the runtime, which goes
/// before any piece known only at run time so the pieces stay in order
struct Printer {
    tok: StagedLocal,
    text: String,
}

/// Passes `text` to the print `tok` names, eight bytes a call
pub fn write_text(b: &mut BlockBuilder<'_, '_>, tok: &StagedLocal, text: &str) -> BuildResult<()> {
    for chunk in text.as_bytes().chunks(8) {
        let mut bytes = [0; 8];
        bytes[..chunk.len()].copy_from_slice(chunk);
        b.assign_local(
            tok,
            StagedVal::host(
                HostFn::PrText,
                vec![
                    tok.get(),
                    StagedVal::bool(true),
                    u64v(u64::from_le_bytes(bytes)),
                    StagedVal::u32(chunk.len() as u32),
                ],
            )?,
        )?;
    }
    Ok(())
}

impl Printer {
    /// Passes the pending text
    fn flush(&mut self, b: &mut BlockBuilder<'_, '_>) -> BuildResult<()> {
        write_text(b, &self.tok, &self.text)?;
        self.text.clear();
        Ok(())
    }

    /// Writes `text` where the block runs, for a piece one branch prints
    fn once(b: &mut BlockBuilder<'_, '_>, tok: &StagedLocal, text: &str) -> BuildResult<()> {
        write_text(b, tok, text)
    }
}

/// How TLC prints the function whose present keys a mask holds: one on `1..n` as a sequence,
/// one on names as a record, and any other key by key
struct KeyedForm {
    sequence: StagedLocal,
    record: StagedLocal,
}

impl KeyedForm {
    fn of(
        b: &mut BlockBuilder<'_, '_>,
        held: &StagedLocal,
        keys: &[CanonValue],
    ) -> BuildResult<Self> {
        let int = |k: &CanonValue| match k.node() {
            Node::Int(i) => Some(i),
            Node::Bool(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Set(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => None,
        };
        let mut sequence = held.get().eq(u64v(0))?;
        if let Some(start) = keys.iter().position(|k| int(k) == Some(1)) {
            let run = (keys[start..].iter().zip(1..))
                .take_while(|(k, i)| int(k) == Some(*i))
                .count();
            for n in 1..=run {
                let prefix = (u64::MAX >> (64 - n)) << start;
                sequence = sequence.or(held.get().eq(u64v(prefix))?)?;
            }
        }
        let names = (keys.iter().enumerate())
            .filter(|(_, k)| name_of(k).is_some())
            .fold(0, |mask, (j, _)| mask | 1 << j);
        let record = held.get().bit_and(u64v(!names))?.eq(u64v(0))?;
        let sequence = b.let_val("sequence", sequence)?;
        let record = b.let_val("record", record.and(sequence.get().logical_not()?)?)?;
        Ok(Self { sequence, record })
    }
}

fn bit(mask: StagedVal, j: usize) -> BuildResult<StagedVal> {
    mask.shift_right(u64v(j as u64))?
        .bit_and(u64v(1))?
        .ne(u64v(0))
}

/// The text of a string TLC writes as a record field
fn name_of(key: &CanonValue) -> Option<String> {
    match key.node() {
        Node::Str(s) => Some(Reader.str_text(s).to_owned()).filter(|s| is_name(s)),
        Node::Int(_)
        | Node::Bool(_)
        | Node::Model(_)
        | Node::Set(_)
        | Node::Seq(_)
        | Node::Rec(_)
        | Node::Fun(_) => None,
    }
}

impl Ctx<'_> {
    /// What the runtime knows the print, register write or register read at `site` by: its number,
    /// marked with [`CHECK_EFFECT`] in a constraint, and its place in the loops around it where a
    /// slot walk does it, and zeros in an invariant, a PROPERTY of a step, Init or a CONSTRAINT
    /// on an initial state, which the runtime does each time it is evaluated
    fn effect_name(&self, b: &mut BlockBuilder<'_, '_>, site: &EffectSite) -> LR<[StagedVal; 2]> {
        let in_slot = matches!(
            self.role,
            Role::Slot(Delivery::Search(_) | Delivery::Build(_))
        );
        match (site.phase, site.number) {
            (EffectPhase::Successor, Some(n)) if in_slot => {
                let of_constraint = if self.generated { CHECK_EFFECT } else { 0 };
                Ok([u64v(n | of_constraint), self.turn(b, site.loops)?])
            }
            (EffectPhase::State, None) if matches!(self.role, Role::Check(_)) => {
                Ok([u64v(0), u64v(0)])
            }
            (EffectPhase::Step, None) if !matches!(self.role, Role::Slot(_)) => {
                Ok([u64v(0), u64v(0)])
            }
            (EffectPhase::Init, None) if matches!(self.role, Role::Slot(Delivery::Initial)) => {
                Ok([u64v(0), u64v(0)])
            }
            (EffectPhase::InitCheck, None) if matches!(self.role, Role::InitialConstraint(_)) => {
                Ok([u64v(0), u64v(0)])
            }
            (
                EffectPhase::Successor
                | EffectPhase::Init
                | EffectPhase::InitCheck
                | EffectPhase::State
                | EffectPhase::Step,
                Some(_) | None,
            ) => self
                .l
                .no_effect("a print or register access outside Next, the invariants and the PROPERTIES of a step"),
        }
    }

    /// The place of this iteration among all those of the loops around it that do not share the
    /// effect, 0 outside such a loop. Stops the walk where a word cannot number them
    fn turn(&self, b: &mut BlockBuilder<'_, '_>, loops: Loops) -> LR<StagedVal> {
        if loops.shared != 0 && loops.around != self.loops {
            return bug("an effect shared by loops the walk does not have");
        }
        let mut turns = self.turns.iter().filter(|turn| !loops.shares(turn.of));
        let Some(outer) = turns.next() else {
            return Ok(u64v(0));
        };
        let (mut at, mut most) = (outer.at.clone(), u128::from(outer.most));
        for turn in turns {
            let last = turn.last.clone();
            let size = last.clone().wrapping_add(u64v(1))?;
            most = most * (u128::from(turn.most) + 1) + u128::from(turn.most);
            if most > u128::from(u64::MAX) {
                most = u128::from(u64::MAX);
                let max = || u64v(u64::MAX);
                let divisor = StagedVal::select(last.clone().eq(max())?, max(), size.clone())?;
                let room = max().wrapping_sub(last)?.div_trunc(divisor)?;
                let before = b.let_val("turns", at)?;
                self.guard_fail(b, before.get().le(room)?, At::Count)?;
                at = before.get();
            }
            at = at.wrapping_mul(size)?.wrapping_add(turn.at.clone())?;
        }
        Ok(at)
    }

    /// Lowers effect `e` where TLC evaluates it
    pub(super) fn effect(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        e: &Effect,
        site: &EffectSite,
    ) -> LR<()> {
        let name = self.effect_name(b, site)?;
        match e {
            Effect::WriteRegister { key, value } => {
                let i = key.key();
                let v = self.operand(value, &Rep::Int)?;
                let [fx, at] = name;
                Ok(b.host_stmt(
                    HostFn::RegSet,
                    vec![StagedVal::bool(true), fx, at, StagedVal::i64(i), v],
                )?)
            }
            Effect::Print { value, label } => self.print(b, name, &[label, value]),
            Effect::PrintT { value } => self.print(b, name, &[value]),
        }
    }

    pub(super) fn read_register(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        key: &RunRegister,
        site: &EffectSite,
    ) -> LR<StagedVal> {
        let [fx, at] = self.effect_name(b, site)?;
        let i = StagedVal::i64(key.key());
        Ok(StagedVal::host(HostFn::RegGet, vec![fx, at, i])?)
    }

    pub(super) fn register_set(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        key: &RunRegister,
        site: &EffectSite,
    ) -> LR<StagedVal> {
        let [fx, at] = self.effect_name(b, site)?;
        let i = StagedVal::i64(key.key());
        Ok(StagedVal::host(HostFn::RegHas, vec![fx, at, i])?)
    }

    /// The runtime holds the level of the state the search expands, 0 while it checks the
    /// initial states
    pub(super) fn read_level(&self, of: LevelOf) -> LR<StagedVal> {
        let expanded = StagedVal::host(HostFn::Level, vec![])?;
        match of {
            LevelOf::Expanded => Ok(expanded),
            LevelOf::Checked => Ok(expanded.wrapping_add(StagedVal::i64(1))?),
            LevelOf::Composed(steps) => {
                Ok(expanded.wrapping_add(StagedVal::i64(i64::from(steps)))?)
            }
        }
    }

    /// A print of `vals`, `Print`'s two or `PrintT`'s one
    fn print(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        [fx, at]: [StagedVal; 2],
        vals: &[&Shown],
    ) -> LR<()> {
        let tok = b.let_val(
            "tok",
            StagedVal::host(HostFn::PrBegin, vec![StagedVal::bool(true), fx, at])?,
        )?;
        let mut out = Printer {
            tok,
            text: String::new(),
        };
        for (i, v) in vals.iter().enumerate() {
            if i > 0 {
                out.flush(b)?;
                b.assign_local(
                    &out.tok,
                    StagedVal::host(HostFn::PrNext, vec![out.tok.get(), StagedVal::bool(true)])?,
                )?;
            }
            for part in v.parts() {
                match part {
                    ShownPart::Text(text) => out.text.push_str(text),
                    ShownPart::Value(CoreVal::Static(c)) => {
                        out.text.push_str(&to_tlc_string(&Reader, c));
                    }
                    ShownPart::Value(v @ CoreVal::Dynamic(..)) => {
                        let rep = self.rep_of(v)?;
                        let x = self.operand(v, &rep)?;
                        let x = b.let_val("shown", x)?;
                        self.print_rep(b, &mut out, x.get(), &rep)?;
                    }
                }
            }
        }
        out.flush(b)?;
        Ok(b.host_stmt(HostFn::PrEnd, vec![out.tok.get(), StagedVal::bool(true)])?)
    }

    /// Writes `x`, of form `rep`, as TLC prints it
    fn print_rep(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        out: &mut Printer,
        x: StagedVal,
        rep: &Rep,
    ) -> LR<()> {
        let x = b.share("shown", x)?;
        let u = self.u();
        match rep {
            Rep::Bool => {
                out.flush(b)?;
                let (t, f) = (out.tok.clone(), out.tok.clone());
                Ok(b.if_else(
                    x,
                    |b| Printer::once(b, &t, "TRUE"),
                    |b| Printer::once(b, &f, "FALSE"),
                )?)
            }
            Rep::Int => {
                out.flush(b)?;
                Ok(b.assign_local(
                    &out.tok,
                    StagedVal::host(HostFn::PrInt, vec![out.tok.get(), StagedVal::bool(true), x])?,
                )?)
            }
            Rep::Atom(k) => {
                out.flush(b)?;
                for (j, c) in u.values(*k).iter().enumerate() {
                    let text = to_tlc_string(&Reader, c);
                    let tok = out.tok.clone();
                    b.if_then(x.clone().eq(StagedVal::u32(j as u32))?, |b| {
                        Printer::once(b, &tok, &text)
                    })?;
                }
                Ok(())
            }
            Rep::Variants(rows) => {
                out.flush(b)?;
                carry(|held| {
                    b.switch_unit(x.clone().field(0)?, |cases| {
                        for (tag, row) in rows.iter().enumerate() {
                            cases.arm(&[tag as i128], |b| {
                                let mut p = Printer {
                                    tok: out.tok.clone(),
                                    text: String::new(),
                                };
                                held.hold(self.print_rep(
                                    b,
                                    &mut p,
                                    x.clone().field(super::super::rep::index(tag + 1)?)?,
                                    row,
                                ))?;
                                p.flush(b)
                            })?;
                        }
                        cases.default(|_| Ok(()))
                    })
                })
            }
            Rep::Members(e, _) => {
                out.text.push('{');
                out.flush(b)?;
                let tok = out.tok.clone();
                carry(|held| {
                    b.for_range_val("j", u64v(0), x.clone().field(0)?, |b, j| {
                        b.if_then(j.clone().ne(u64v(0))?, |b| Printer::once(b, &tok, ", "))?;
                        let mut p = Printer {
                            tok,
                            text: String::new(),
                        };
                        held.hold(self.print_rep(b, &mut p, x.field(1)?.index(j)?, e))?;
                        p.flush(b)
                    })
                })?;
                out.text.push('}');
                Ok(())
            }
            Rep::Set(k) => {
                // members print in the universe's order, which is TLC's
                out.text.push('{');
                out.flush(b)?;
                let first = b.let_val("first", StagedVal::bool(true))?;
                for (j, c) in u.values(*k).iter().enumerate() {
                    let text = to_tlc_string(&Reader, c);
                    let member = bit(x.clone(), j)?;
                    let (tok, first) = (out.tok.clone(), first.clone());
                    b.if_then(member, |b| {
                        let sep = tok.clone();
                        b.if_then(first.get().eq(StagedVal::bool(false))?, |b| {
                            Printer::once(b, &sep, ", ")
                        })?;
                        b.assign_local(&first, StagedVal::bool(false))?;
                        Printer::once(b, &tok, &text)
                    })?;
                }
                out.text.push('}');
                Ok(())
            }
            Rep::Mask(id) => {
                out.text.push('{');
                out.flush(b)?;
                let universe = u.universe(*id);
                let Some(bits) = Bits::of(rep, &x, u)? else {
                    return bug("a mask without words");
                };
                let first = b.let_val("first", StagedVal::bool(true))?;
                let tok = out.tok.clone();
                carry(|held| {
                    mask::each(b, &bits, None, &x, &mut |b, at| {
                        b.if_then(first.get().eq(StagedVal::bool(false))?, |b| {
                            Printer::once(b, &tok, ", ")
                        })?;
                        b.assign_local(&first, StagedVal::bool(false))?;
                        let mut p = Printer {
                            tok: tok.clone(),
                            text: String::new(),
                        };
                        let member = universe.member(b, &at, u)?;
                        held.hold(self.print_rep(b, &mut p, member, universe.rep()))?;
                        p.flush(b)
                    })
                })?;
                out.text.push('}');
                Ok(())
            }
            Rep::Tuple(xs) => {
                out.text.push_str("<<");
                for (j, r) in xs.iter().enumerate() {
                    if j > 0 {
                        out.text.push_str(", ");
                    }
                    self.print_rep(b, out, x.clone().field(j as u32)?, r)?;
                }
                out.text.push_str(">>");
                Ok(())
            }
            Rep::Record(fs) => {
                let order = self.l.record_order(fs)?;
                let names = fs.iter().all(|(n, _)| is_name(n));
                out.text.push(if names { '[' } else { '(' });
                for (i, &j) in order.iter().enumerate() {
                    let (n, r) = &fs[j];
                    if i > 0 {
                        out.text.push_str(if names { ", " } else { " @@ " });
                    }
                    if names {
                        out.text.push_str(n);
                        out.text.push_str(" |-> ");
                    } else {
                        out.text.push_str(&str_lit(n));
                        out.text.push_str(" :> ");
                    }
                    self.print_rep(b, out, x.clone().field(j as u32)?, r)?;
                }
                out.text.push(if names { ']' } else { ')' });
                Ok(())
            }
            Rep::Seq(e, spec) => {
                out.text.push_str("<<");
                out.flush(b)?;
                if let Some(id) = spec.pack {
                    let pack = u.seq_pack(id);
                    let n = b.let_val("len", pack.len(&x)?)?;
                    for j in 0..spec.cap as usize {
                        let tok = out.tok.clone();
                        let elem = pack.get_const(b, &x, j)?;
                        let shown = u64v(j as u64).lt(n.get())?;
                        carry(|held| {
                            b.if_then(shown, |b| {
                                let mut p = Printer {
                                    tok,
                                    text: if j > 0 { ", ".into() } else { String::new() },
                                };
                                held.hold(self.print_rep(b, &mut p, elem, e))?;
                                p.flush(b)
                            })
                        })?;
                    }
                } else {
                    let n = b.let_val("len", x.clone().field(0)?)?;
                    let elems = b.share("elements", x.field(1)?)?;
                    for j in 0..u64::from(spec.cap) {
                        let tok = out.tok.clone();
                        let elem = elems.clone().index(u64v(j))?;
                        let shown = u64v(j).lt(n.get())?;
                        carry(|held| {
                            b.if_then(shown, |b| {
                                let mut p = Printer {
                                    tok,
                                    text: if j > 0 { ", ".into() } else { String::new() },
                                };
                                held.hold(self.print_rep(b, &mut p, elem, e))?;
                                p.flush(b)
                            })
                        })?;
                    }
                }
                out.text.push_str(">>");
                Ok(())
            }
            Rep::Fun(k, r) => {
                out.flush(b)?;
                let keys = u.keys(*k);
                let held = b.let_val("held", x.clone().field(0)?)?;
                let cells = b.share("cells", x.field(1)?)?;
                let shown = KeyedForm::of(b, &held, keys)?;
                b.if_else(
                    shown.sequence.get(),
                    |b| Printer::once(b, &out.tok, "<<"),
                    |b| {
                        b.if_else(
                            shown.record.get(),
                            |b| Printer::once(b, &out.tok, "["),
                            |b| Printer::once(b, &out.tok, "("),
                        )
                    },
                )?;
                let first = b.let_val("first", StagedVal::bool(true))?;
                for (j, key) in keys.iter().enumerate() {
                    let present = bit(held.get(), j)?;
                    let cell = cells.clone().index(u64v(j as u64))?;
                    let text = to_tlc_string(&Reader, key);
                    let name = name_of(key);
                    let (tok, first, shown) = (&out.tok, &first, &shown);
                    carry(|stop| {
                        b.if_then(present, |b| {
                            let comma = shown.sequence.get().or(shown.record.get())?;
                            b.if_then(first.get().logical_not()?, |b| {
                                b.if_else(
                                    comma,
                                    |b| Printer::once(b, tok, ", "),
                                    |b| Printer::once(b, tok, " @@ "),
                                )
                            })?;
                            b.assign_local(first, StagedVal::bool(false))?;
                            b.if_then(shown.sequence.get().logical_not()?, |b| match &name {
                                Some(name) => b.if_else(
                                    shown.record.get(),
                                    |b| Printer::once(b, tok, &format!("{name} |-> ")),
                                    |b| Printer::once(b, tok, &format!("{text} :> ")),
                                ),
                                None => Printer::once(b, tok, &format!("{text} :> ")),
                            })?;
                            let mut p = Printer {
                                tok: tok.clone(),
                                text: String::new(),
                            };
                            stop.hold(self.print_rep(b, &mut p, cell, r))?;
                            p.flush(b)
                        })
                    })?;
                }
                Ok(b.if_else(
                    shown.sequence.get(),
                    |b| Printer::once(b, &out.tok, ">>"),
                    |b| {
                        b.if_else(
                            shown.record.get(),
                            |b| Printer::once(b, &out.tok, "]"),
                            |b| Printer::once(b, &out.tok, ")"),
                        )
                    },
                )?)
            }
            Rep::Handle => {
                out.flush(b)?;
                let len =
                    self.arena(b, ArenaFn::TextLen, vec![x.clone()], At::Room(Room::Forms))?;
                let len = b.share("len", len.cast(Int::U64)?)?;
                let words = len.clone().wrapping_add(u64v(7))?.shift_right(u64v(3))?;
                let tok = out.tok.clone();
                Ok(b.for_range_val("j", u64v(0), words, |b, j| {
                    let word = StagedVal::arena(ArenaFn::TextWord, vec![x.clone(), j.clone()])?;
                    let rest = len.wrapping_sub(j.shift_left(u64v(3))?)?;
                    let rest = b.share("rest", rest)?;
                    let n = StagedVal::select(rest.clone().lt(u64v(8))?, rest, u64v(8))?;
                    let on = StagedVal::bool(true);
                    b.assign_local(
                        &tok,
                        StagedVal::host(
                            HostFn::PrText,
                            vec![tok.get(), on, word, n.cast(Int::U32)?],
                        )?,
                    )
                })?)
            }
        }
    }
}
