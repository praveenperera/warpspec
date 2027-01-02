//! TLC's runtime operators in a slot walk: `Print`, `PrintT`, `TLCSet` and `TLCGet` of an
//! integer register, as calls of the checker's runtime ([`HostFn`])
//!
//! Each effect carries the number Core gave it in walk order across the slots
//! ([`EffectSite`]), the same in every walk of its slot: the runtime does a numbered print or
//! write once per state expanded, and reads a numbered register once, so `build` and `fault`
//! replaying the walk `successors` made repeat nothing, and a trace replayed to rebuild a step
//! does what TLC did there. An invariant may read a register, afresh on each check (number 0);
//! its prints and writes, which TLC does on every check, are declined
//!
//! A print passes TLC's one-line form of each value: text known at compile time as bytes, and
//! the parts known only at run time (a Boolean, an integer, a set's members) piece by piece in
//! the order TLC writes them

#![deny(clippy::wildcard_enum_match_arm)]

use warpspec_lir::build::{BlockBuilder, BuildResult, StagedLocal, StagedVal};
use warpspec_lir::ir::HostFn;
use warpspec_sema::startup::StartupRegister;
use warpspec_value::canon::{Reader, to_tlc_string};
use warpspec_value::{is_name, str_lit};

use super::{Ctx, Delivery, Lowering, Role, u64v};
use crate::pipeline::core_ir::{CoreVal, Effect, EffectPhase, EffectSite};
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

impl Lowering<'_> {
    /// The register `key` names as the runtime holds it
    fn register(&self, key: &StartupRegister) -> LR<i64> {
        match key {
            StartupRegister::Index(i) => Ok(*i),
            StartupRegister::Named(_) => self.no_effect("a named TLC register"),
        }
    }
}

impl Ctx<'_> {
    /// The number the runtime knows a print or register write at `site` by, where a slot walk
    /// does it. An invariant's print or write is declined: TLC does it on every check, which
    /// neither the numbered effects nor a trace's recovery replays
    fn effect_number(&self, site: &EffectSite) -> LR<StagedVal> {
        let in_slot = matches!(
            self.role,
            Role::Slot(Delivery::Search(_) | Delivery::Build(_))
        );
        match (site.phase, site.number) {
            (EffectPhase::Successor, Some(n)) if in_slot => Ok(u64v(n)),
            (EffectPhase::Successor, None) => self.l.no_effect(
                "a print or register access inside a loop over a set known only at run time",
            ),
            (
                EffectPhase::Successor | EffectPhase::Init | EffectPhase::InitCheck,
                Some(_) | None,
            )
            | (EffectPhase::State, Some(_) | None) => self.l.no_effect(
                "a print or register access outside Next, which TLC evaluates per check",
            ),
        }
    }

    /// The number a register read at `site` passes: an invariant's read is unnumbered (0), so
    /// the runtime reads the registers afresh on each check and saves nothing for a replay
    fn read_number(&self, site: &EffectSite) -> LR<StagedVal> {
        match (site.phase, site.number) {
            (EffectPhase::State, None) if matches!(self.role, Role::Check(_)) => Ok(u64v(0)),
            (
                EffectPhase::State
                | EffectPhase::Successor
                | EffectPhase::Init
                | EffectPhase::InitCheck,
                Some(_) | None,
            ) => self.effect_number(site),
        }
    }

    /// Lowers effect `e` where TLC evaluates it
    pub(super) fn effect(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        e: &Effect,
        site: &EffectSite,
    ) -> LR<()> {
        let fx = self.effect_number(site)?;
        match e {
            Effect::WriteRegister { key, value } => {
                let i = self.l.register(key)?;
                let v = self.operand(value, &Rep::Int)?;
                Ok(b.host_stmt(
                    HostFn::RegSet,
                    vec![StagedVal::bool(true), fx, StagedVal::i64(i), v],
                )?)
            }
            Effect::Print { value, label } => self.print(b, fx, &[label, value]),
            Effect::PrintT { value } => self.print(b, fx, &[value]),
        }
    }

    /// An invariant can run before Init's first write. Test presence at the read itself
    /// so a short-circuited branch never faults
    pub(super) fn read_register(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        key: &StartupRegister,
        site: &EffectSite,
        rep: &Rep,
    ) -> LR<StagedVal> {
        if *rep != Rep::Int {
            return self
                .l
                .no_effect("a register read of another form than an integer");
        }
        let fx = self.read_number(site)?;
        let i = self.l.register(key)?;
        if let Role::Check(code) = self.role {
            let set = StagedVal::host(HostFn::RegHas, vec![fx.clone(), StagedVal::i64(i)])?;
            b.guard(set, |b| {
                b.ret(StagedVal::u32(
                    warpspec_abi::FaultCause::EvalError.check_code(code),
                ))
            })?;
        }
        Ok(StagedVal::host(
            HostFn::RegGet,
            vec![fx, StagedVal::i64(i)],
        )?)
    }

    /// A print of `vals`, `Print`'s two or `PrintT`'s one
    fn print(&self, b: &mut BlockBuilder<'_, '_>, fx: StagedVal, vals: &[&CoreVal]) -> LR<()> {
        let tok = b.let_val(
            "tok",
            StagedVal::host(HostFn::PrBegin, vec![StagedVal::bool(true), fx])?,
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
            match v {
                CoreVal::Static(c) => out.text.push_str(&to_tlc_string(&Reader, c)),
                CoreVal::Dynamic(..) => {
                    let rep = self.rep_of(v)?;
                    let x = self.operand(v, &rep)?;
                    let x = b.let_val("shown", x)?;
                    self.print_rep(b, &mut out, x.get(), &rep)?;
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
                    let member = x
                        .clone()
                        .shift_right(u64v(j as u64))?
                        .bit_and(u64v(1))?
                        .ne(u64v(0))?;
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
                    mask::each(b, &bits, &mask::Way::Up, &x, &mut |b, at| {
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
            // a function on 1..n prints as a sequence and one on names as a record, which
            // the key mask alone does not tell apart
            Rep::Handle => self.l.no_effect("a print of an arena value"),
            Rep::Fun(..) | Rep::Graph(..) => self.l.no_effect("a print of a function"),
        }
    }
}
