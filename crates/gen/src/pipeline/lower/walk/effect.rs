//! TLC's runtime operators in a slot walk: `Print`, `PrintT`, `TLCSet` and `TLCGet` of an
//! integer register, as calls of the checker's runtime ([`HostFn`])
//!
//! Each effect carries its number in walk order across the slots, the same in every walk of
//! its slot (`Ctx::numbering`): the runtime does a numbered print or write once per state
//! expanded, and reads a numbered register once, so `build` and `fault` replaying the walk
//! `successors` made repeat nothing, and a trace replayed to rebuild a step does what TLC did
//! there. An effect inside a loop over a set known only at run time has no number, as each
//! iteration would need its own, and is declined
//!
//! A print passes TLC's one-line form of each value: text known at compile time as bytes, and
//! the parts known only at run time (a Boolean, an integer, a set's members) piece by piece in
//! the order TLC writes them

use warpspec_lir::build::{BlockBuilder, BuildResult, StagedLocal, StagedVal};
use warpspec_lir::ir::HostFn;
use warpspec_sema::startup::StartupRegister;
use warpspec_value::canon::{Node, Reader, to_tlc_string};
use warpspec_value::{is_name, str_lit};

use super::{Ctx, Lowering, Role, u64v};
use crate::pipeline::lower::rep::Rep;
use crate::pipeline::lower::stop::{LR, carry};
use crate::pipeline::types::{CoreEffect, CoreVal};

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
    /// Lowers effect `e` where TLC evaluates it
    pub(super) fn effect(&mut self, b: &mut BlockBuilder<'_, '_>, e: &CoreEffect) -> LR<()> {
        if !matches!(self.role, Role::Search | Role::Build | Role::Fault) || self.generated {
            return self.l.no_effect(
                "a print or register access outside Next, which TLC evaluates per check",
            );
        }
        let Some(fx) = self.next_effect() else {
            return self.l.no_effect(
                "a print or register access inside a loop over a set known only at run time",
            );
        };
        let fx = u64v(fx);
        match e {
            CoreEffect::WriteRegister { key, value } => {
                let i = self.l.register(key)?;
                let v = self.operand(value, &Rep::Int)?;
                Ok(b.host_stmt(
                    HostFn::RegSet,
                    vec![StagedVal::bool(true), fx, StagedVal::i64(i), v],
                )?)
            }
            CoreEffect::ReadRegister {
                dst,
                key,
                default: None,
            } => {
                // the specializer reads only a register Init leaves holding an integer, which
                // stays set, and Next writes only integers
                let i = self.l.register(key)?;
                let v = StagedVal::host(HostFn::RegGet, vec![fx, StagedVal::i64(i)])?;
                let local = b.let_val(&format!("v{}", dst.0), v)?;
                self.temps.insert(*dst, (local, Rep::Int));
                Ok(())
            }
            CoreEffect::ReadRegister {
                default: Some(_), ..
            } => self.l.no_effect("a register read with a default"),
            CoreEffect::Print { value, label } => self.print(b, fx, &[label, value]),
            CoreEffect::PrintT { value } => self.print(b, fx, &[value]),
            CoreEffect::RandomElement { .. } => self
                .l
                .no_effect("RandomElement, which the checker's runtime does not draw"),
        }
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
                let order = self.record_order(fs)?;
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
            Rep::Seq(e, cap) => {
                out.text.push_str("<<");
                out.flush(b)?;
                let n = b.let_val("len", x.clone().field(0)?)?;
                let elems = x.field(1)?;
                for j in 0..u64::from(*cap) {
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
                out.text.push_str(">>");
                Ok(())
            }
            // a function on 1..n prints as a sequence and one on names as a record, which
            // the key mask alone does not tell apart
            Rep::Fun(..) => self.l.no_effect("a print of a function"),
        }
    }

    /// The positions of `fs` in the order TLC prints the record's fields
    fn record_order(&self, fs: &[(String, Rep)]) -> LR<Vec<usize>> {
        let tree = self.l.tree;
        let names = tree.names();
        let probe = tree.record(
            fs.iter()
                .map(|(n, _)| (names.name(n), tree.bool(false)))
                .collect(),
        );
        let Ok(probe) = probe else {
            return self.l.no_effect("a record whose fields TLC cannot order");
        };
        let Node::Rec(xs) = probe.node() else {
            return self.l.no_effect("a record whose fields TLC cannot order");
        };
        xs.iter()
            .map(
                |(n, _)| match fs.iter().position(|(m, _)| m == n.as_str()) {
                    Some(j) => Ok(j),
                    None => self.l.no_effect("a record whose fields TLC cannot order"),
                },
            )
            .collect()
    }
}
