//! Calls of model functions, inlined or as device calls, and the events a walk sends its sink

use warpspec_lir::analysis::CallMode;
use warpspec_lir::ir::{Arg, Expr, Func, Pass, SinkCall, TraceEvent};

use crate::isa::{Class, Cmp, Inst, It, Reg, Src};
use crate::lower::place::Loc;
use crate::lower::sink::{Output, TraceArgs};
use crate::lower::value::{Val, pack, unpack, word_count};
use crate::lower::{R, Tr};

impl<'m> Tr<'_, 'm> {
    pub(super) fn call(&mut self, func: &str, args: &'m [Arg]) -> R<Val> {
        let f: &'m Func = self
            .cx
            .funcs
            .get(func)
            .copied()
            .ok_or_else(|| format!("a call of unknown function {func}"))?;
        if args.len() != f.params.len() {
            return Err(format!(
                "{func}: {} arguments for {} parameters",
                args.len(),
                f.params.len()
            ));
        }
        let outlined = self.cx.modes[func] == CallMode::Outlined;
        if !outlined && self.frames.iter().any(|fr| fr.f.name == f.name) {
            return Err(format!(
                "a recursive call of {func} requires an inline-only signature"
            ));
        }
        enum Bound {
            Val(Val),
            Loc(Loc),
        }
        let mut bound = Vec::new();
        for (a, p) in args.iter().zip(&f.params) {
            let ty = &f.locals[p.local.0 as usize].ty;
            bound.push(match a {
                Arg::Value(x) if p.pass != Pass::RefMut && x.ty == *ty => Bound::Val(self.eval(x)?),
                Arg::Value(_) => return Err(format!("{func}: incompatible value argument")),
                Arg::Place(pl) => {
                    if p.pass == Pass::RefMut {
                        self.writable(pl)?;
                    }
                    let (loc, actual) = self.place(pl)?;
                    if actual != *ty {
                        return Err(format!("{func}: wrong argument type"));
                    }
                    if p.pass == Pass::Value {
                        Bound::Val(self.read(&loc, ty)?)
                    } else {
                        Bound::Loc(loc)
                    }
                }
            });
        }
        if outlined {
            let mut words = Vec::new();
            for (arg, p) in bound.into_iter().zip(&f.params) {
                let value = match arg {
                    Bound::Val(v) => v,
                    Bound::Loc(loc) => self.read(&loc, &f.locals[p.local.0 as usize].ty)?,
                };
                words.extend(pack(self.b, &value));
            }
            let name = self.data.register(f);
            let classes = vec![Class::B64; word_count(&f.ret) + 1];
            let rets: Vec<Reg> = classes.iter().map(|&c| self.b.imm(c, 0)).collect();
            self.trap.guard(self.b, |b| {
                let got = b.call_n(&name, &classes, words);
                for (&d, r) in rets.iter().zip(got) {
                    b.push(Inst::Mov { d, a: Src::Reg(r) });
                }
            });
            let trapped = rets[rets.len() - 1];
            let trapped = self.b.setp(Cmp::Ne, It::U64, trapped, 0);
            self.trap.when(self.b, trapped);
            return unpack(self.b, &f.ret, &mut rets.into_iter());
        }
        let ret = self.b.label();
        let ret_loc = self.declare_ret(&f.ret)?;
        self.push_frame(f, ret, ret_loc.clone())?;
        let r = (|| -> R<()> {
            for (p, b) in f.params.iter().zip(bound) {
                let t = &f.locals[p.local.0 as usize].ty;
                match b {
                    Bound::Val(v) => {
                        let loc = self.new_local(p.local, t)?;
                        self.write(&loc, t, v)?;
                    }
                    Bound::Loc(l) => self.frame_mut().locals[p.local.0 as usize] = Some(l),
                }
            }
            self.block(&f.body)?;
            self.fall_off(f);
            Ok(())
        })();
        self.frames.pop();
        r.map_err(|e| format!("{func}: {e}"))?;
        self.b.place(ret);
        Ok(match &ret_loc {
            Some(v) => self.read(v, &f.ret)?,
            None => Val::Unit,
        })
    }

    /// A trace walk's event, its operands evaluated in order and handed to the sink
    pub(super) fn trace_event(&mut self, ev: &'m TraceEvent) -> R<Val> {
        let Some(Output::Trace(sink)) = self.sink else {
            return Err("a trace event outside a trace walk".into());
        };
        let args = match ev {
            TraceEvent::Kept {
                slot,
                copies,
                state,
            } => TraceArgs::Kept {
                slot: self.eval_scalar(slot)?,
                copies: self.eval_scalar(copies)?,
                state: self.eval_words(state)?,
            },
            TraceEvent::Overflow {
                slot,
                site,
                check,
                cursor,
            } => {
                let slot = self.eval_scalar(slot)?;
                let site = self.eval_scalar(site)?;
                // Preserve evaluation order even for operands only the host uses.
                self.eval(check)?;
                self.eval(cursor)?;
                TraceArgs::Overflow { slot, site }
            }
            TraceEvent::Pruned { slot, code, cursor } => TraceArgs::Pruned {
                slot: self.eval_scalar(slot)?,
                code: self.eval_scalar(code)?,
                cursor: self.eval_words(cursor)?,
            },
            TraceEvent::Build {
                slot,
                copies,
                outcome,
                code,
                site,
                cursor,
                state,
            } => TraceArgs::Build {
                slot: self.eval_scalar(slot)?,
                copies: self.eval_scalar(copies)?,
                outcome: self.eval_scalar(outcome)?,
                code: self.eval_scalar(code)?,
                site: self.eval_scalar(site)?,
                cursor: self.eval_words(cursor)?,
                state: self.eval_words(state)?,
            },
        };
        let taken = self.b.imm(Class::Pred, 0);
        self.trap.guard(self.b, |b| -> R<()> {
            let r = sink.trace(b, args)?;
            b.push(Inst::Mov {
                d: taken,
                a: Src::Reg(r),
            });
            Ok(())
        })?;
        Ok(Val::S(taken))
    }

    fn eval_words(&mut self, e: &'m Expr) -> R<Vec<Reg>> {
        let mut words = Vec::new();
        self.eval(e)?.leaves(&mut words);
        Ok(words)
    }

    pub(super) fn sink_call(&mut self, s: &'m SinkCall) -> R<()> {
        let Some(Output::Successors(sink)) = self.sink else {
            return Err("a successor call outside a successor walk".into());
        };
        match s {
            SinkCall::Trace(_) | SinkCall::ChecksPruned => {
                return Err("a trace event or a sink query is a value, not a statement".into());
            }
            SinkCall::Generated => self.trap.guard(self.b, |b| sink.generated(b)),
            SinkCall::Overflow => self.trap.guard(self.b, |b| sink.overflow(b)),
            SinkCall::Emit(x) => {
                let words = self.eval_words(x)?;
                if words.iter().any(|w| w.class != Class::B64) {
                    return Err("an emitted state that is not u64 words".into());
                }
                // the frontier holds states of exactly the model's width
                if words.len() as u64 != self.cx.words {
                    return Err(format!(
                        "an emitted state of {} words in a model of {}",
                        words.len(),
                        self.cx.words
                    ));
                }
                self.trap.guard(self.b, |b| sink.emit(b, words));
            }
            SinkCall::Pruned(x) => {
                let code = self.eval_scalar(x)?;
                if code.class != Class::B32 {
                    return Err("a pruned state's code that is not a u32".into());
                }
                self.trap.guard(self.b, |b| sink.pruned(b, code));
            }
        }
        Ok(())
    }
}
