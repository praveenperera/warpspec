//! Operators with effects: prints, asserts and the TLC registers

use warpspec_abi::FaultCause;
use warpspec_sema::evaluation::FunctionTarget;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind};
use warpspec_sema::startup::StartupRegister;
use warpspec_value::canon::{Reader, to_tlc_string};

use super::super::entries::{Evaluated, RawEntries};
use super::super::env::{Bound, Env};
use super::super::lexical::StateRead;
use super::super::{
    Fails, Halt, Mode, R, Raising, Spec, St, sorts, static_bool, static_int, static_str,
    unsupported,
};
use super::holds_set;
use crate::pipeline::admission::Decline;
use crate::pipeline::core_ir::{CoreVal, Effect, EffectPhase, Sort};
use crate::pipeline::types::{DeclineReason, EffectGrant, FaultSite, TrapReason};

impl<'a> Spec<'a> {
    /// TLC's EvaluatingValue wraps errors evaluating the operand as core evaluator errors
    pub(in crate::pipeline::specialize) fn tlc_eval(
        &mut self,
        operand: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Evaluated> {
        // TLCEval evaluates a lexical constant in an empty context without a state.
        // a bound name gives TLC a real context even when its actual value is constant
        let bound = std::iter::successors(env.as_deref(), |f| f.next.as_deref())
            .any(|f| f.slots.iter().any(|slot| matches!(slot, Bound::Val(_))));
        let read = self.state_read(operand, env)?;
        if !bound && read == StateRead::Hidden {
            return unsupported("a TLCEval override that can hide a state read from SANY");
        }
        // keep fingerprint mode for VIEW keys (including symmetry and forced
        // entries), but wrap their checks at the site like any other operand
        let first = self.b.sites().len();
        let start = self.b.top_stmts().len();
        // the conversion lists the keys of a function no one else has
        let target = if let ExprKind::FuncCons(binds, _) = &operand.kind
            && binds.len() == 1
        {
            FunctionTarget::Reduce
        } else {
            self.target
        };
        let result = self.raising(self.raising.caught(), |s| {
            s.with_target(target, |s| {
                s.operand_by(operand, env, st, super::super::value::Demand::Value)
            })
        });
        // ordinary demotion leaves undefined identifiers unchanged. only a
        // terminal raise can be replaced without changing the operand's branches
        let wraps = |site: &FaultSite| {
            matches!(
                site.fault().cause(),
                FaultCause::UndefinedIdent | FaultCause::ModuleError | FaultCause::AssertFalse
            )
        };
        if matches!(result, Err(Halt::Decline(_) | Halt::Halted(_))) {
            return result;
        }
        if (self.b.top_stmts().len() != start
            || matches!(result, Err(Halt::Fails(Fails::If { .. }))))
            && self.b.sites()[first..].iter().any(wraps)
        {
            return unsupported("a conditional error inside TLCEval");
        }
        if let Err(Halt::Fails(Fails::Raise(id))) = &result {
            let site = &self.b.sites()[usize::try_from(id.0).expect("site index fits usize")];
            if wraps(site) {
                return self.fail(FaultCause::EvalError, site.label.clone(), site.expr);
            }
        }
        let mut converted = result?.converted(read == StateRead::Visible);
        // TLC keeps the value of a constant for the whole check, and sorts it first
        if !bound && read == StateRead::None {
            self.sort_whole(&converted.value)?;
        }
        // Two lazy operands always build a SetCupValue. Its conversion appends
        // at most the entries counted by the union, even if TLC normalizes it.
        if matches!(converted.raw, RawEntries::Unknown)
            && let ExprKind::Builtin(BuiltinId::Union, args) = &operand.kind
            && args
                .iter()
                .all(|a| self.form(st, a, env).reduces() == Some(false))
        {
            converted.raw = self.entries.bound();
        }
        Ok(converted)
    }

    /// Declines printing a value holding a set: TLC prints a set in the form its Java value
    /// has (`1..2`, a union not yet normalized), which canonical values do not keep
    pub(super) fn printable(&self, v: &CoreVal) -> R<()> {
        if holds_set(&sorts::of(v)) {
            return Err(Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: None,
                why: "a print of a value holding a set, which TLC prints in its Java form".into(),
            }));
        }
        Ok(())
    }

    pub(in crate::pipeline::specialize) fn require_effects(&self) -> R<()> {
        if self.effects == EffectGrant::Denied {
            let why = match self.input.request.target().is_gpu() {
                true => "a GPU target performs no print, register or random effect",
                false => "the compilation is granted no effects",
            };
            return Err(Halt::from(DeclineReason::UnsupportedEffect {
                op: None,
                why: why.into(),
            }));
        }
        Ok(())
    }

    /// Writes an ordered effect where the walk stands
    pub(super) fn effect(&mut self, effect: Effect) -> R<()> {
        self.require_effects()?;
        self.effect_gate()?;
        let site = self.b.effect_site(self.phase, self.loops > 0);
        self.b.effect(effect, site);
        Ok(())
    }

    /// Declines an effect where the runtime cannot run it as TLC does: in an invariant or the
    /// VIEW, which TLC evaluates again whenever it checks a state, inside a run-time loop,
    /// whose effects the runtime does not number, or in an entry of a function TLC may leave
    /// unbuilt
    fn effect_gate(&self) -> R<()> {
        let why = match self.phase {
            _ if self.raising == Raising::Entry => {
                "an effect in a function entry, which TLC may never build"
            }
            _ if self.raising == Raising::Unlisted => {
                "an effect in a set TLC keeps as written, which it may never list"
            }
            _ if self.raising == Raising::Unordered => {
                "an effect in a walk of a set whose order the syntax does not tell"
            }
            EffectPhase::State => "an effect in an invariant or the VIEW",
            EffectPhase::Init | EffectPhase::InitCheck | EffectPhase::Successor
                if self.loops > 0 =>
            {
                "an effect inside a loop over a set known only at run time"
            }
            EffectPhase::Init | EffectPhase::InitCheck | EffectPhase::Successor => return Ok(()),
        };
        Err(Halt::from(DeclineReason::UnsupportedEffect {
            op: None,
            why: why.into(),
        }))
    }

    /// `Assert(ok, msg)`, both evaluated before it tests `ok`
    pub(super) fn assert(&mut self, ok: CoreVal, msg: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if static_bool(&ok) == Some(true) {
            return Ok(self.bool(true));
        }
        if matches!(ok, CoreVal::Static(_) | CoreVal::Dynamic(_, Sort::Bool))
            && !self.always_sorted(msg)
        {
            // TLC sorts the message to write it, before it raises the assertion
            return self.cond(
                ok,
                |s| Ok(s.bool(true)),
                |s| {
                    let sorted = s.sorts(msg)?;
                    s.cond(
                        sorted,
                        |_| unsupported("an Assert whose message is known only at run time"),
                        |s| Ok(s.bool(true)),
                    )
                },
            );
        }
        self.printable(msg)?;
        let text = match msg {
            CoreVal::Static(c) => static_str(c).unwrap_or_else(|| to_tlc_string(&Reader, c)),
            // the message TLC prints is the value, which no check label can hold
            CoreVal::Dynamic(..) => {
                return unsupported("an Assert whose message is known only at run time");
            }
        };
        // TLC.Assert accepts only Boolean TRUE. A value of another kind raises
        // the same assertion with the same message as FALSE
        let ok = if matches!(ok, CoreVal::Dynamic(_, Sort::Dynamic)) && self.has_arena() {
            self.of_kind(ok, Sort::Bool, (FaultCause::AssertFalse, text.clone()), id)
        } else if matches!(ok, CoreVal::Dynamic(_, Sort::Dynamic | Sort::Bottom)) {
            return unsupported("an Assert condition whose shape varies across states");
        } else if matches!(ok, CoreVal::Dynamic(_, Sort::Bool)) {
            ok
        } else {
            return self.fail(FaultCause::AssertFalse, text, id);
        };
        self.check(ok, FaultCause::AssertFalse, text, id)?;
        Ok(self.bool(true))
    }

    /// The register a TLCGet or TLCSet key names
    pub(super) fn register(&mut self, key: &CoreVal) -> R<StartupRegister> {
        let CoreVal::Static(k) = key else {
            return unsupported("a register key known only at run time");
        };
        match (static_int(key), static_str(k)) {
            // TLC raises on a negative register, which no statement here models
            (Some(i), _) if i < 0 => unsupported("a negative TLC register"),
            (Some(i), _) => Ok(StartupRegister::Index(i64::from(i))),
            // a named register has no compiled slot; under a dynamic guard (such as a short-
            // circuited invariant or a _POSSIBLE tracker after a raising constraint) it traps
            // if reached, and otherwise declines the check
            (None, Some(name)) => Err(Halt::Decline(Decline::path(
                TrapReason::Unsupported,
                DeclineReason::UnsupportedEffect {
                    op: None,
                    why: format!("the named TLC register {name:?}"),
                },
            ))),
            (None, None) => unsupported("a register key that is neither an integer nor a string"),
        }
    }

    pub(super) fn tlc_get(&mut self, key: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let reg = self.register(&key)?;
        if let Some(regs) = &self.regs {
            self.init_reads = true;
            // Init runs in TLC's order, so the registers it reads are those startup and the
            // Init walk so far left
            return match regs.get(&reg) {
                Some(Ok(v)) => Ok(CoreVal::Static(v.clone())),
                Some(Err(err)) => Err(super::super::admission(format!("register {reg:?}"), err)),
                None => self.fail(
                    FaultCause::EvalError,
                    format!("TLCGet({reg:?}) is not set"),
                    id,
                ),
            };
        }
        // a register Init leaves unset or holding no integer is declined rather than read: TLC
        // would raise on the first or give a value whose sort the walk cannot know. When no
        // reachable expression writes any register and startup left it unset, TLC always raises
        // EvalError if the read is reached
        if !self.int_registers.contains(&reg) {
            if !self.facts.effects.reached().writes_registers
                && !self
                    .input
                    .startup
                    .registers
                    .iter()
                    .any(|(key, _)| key == &reg)
            {
                return self.fail(
                    FaultCause::EvalError,
                    format!("TLCGet({reg:?}) is not set"),
                    id,
                );
            }
            return Err(Halt::from(DeclineReason::UnsupportedEffect {
                op: None,
                why: format!("TLCGet of register {reg:?}, which Init leaves without an integer"),
            }));
        }
        if self.effects == EffectGrant::Denied {
            let why = match self.input.request.target().is_gpu() {
                true => "a GPU target performs no print, register or random effect",
                false => "the compilation is granted no effects",
            };
            return Err(Halt::from(DeclineReason::UnsupportedEffect {
                op: None,
                why: why.into(),
            }));
        }
        self.read_gate(&reg)?;
        let site = self.b.effect_site(self.phase, self.loops > 0);
        Ok(self.b.read_register(reg, site))
    }

    /// Declines a register read where the runtime cannot read as TLC does: inside a loop of
    /// Init or Next over a set known only at run time, whose reads the runtime does not
    /// number. A check of a state reads the registers afresh each time, as TLC does, so its
    /// read needs no number; the lowering declines one in the VIEW
    fn read_gate(&self, reg: &StartupRegister) -> R<()> {
        match self.phase {
            EffectPhase::State => {
                // startup can leave a value which the integer runtime cannot represent, even
                // when Init overwrites it before Next. A missing register is guarded in LIR
                if self.input.startup.registers.iter().any(|(key, value)| {
                    key == reg && !matches!(value, Ok(v) if matches!(v.node(), warpspec_value::canon::Node::Int(_)))
                }) {
                    return Err(Halt::from(DeclineReason::UnsupportedEffect {
                        op: None,
                        why: format!("an invariant reads register {reg:?}, which holds a non-integer at startup"),
                    }));
                }
                Ok(())
            }
            EffectPhase::Init | EffectPhase::InitCheck | EffectPhase::Successor => {
                self.effect_gate()
            }
        }
    }

    pub(super) fn tlc_set(
        &mut self,
        key: CoreVal,
        value: CoreVal,
        st: &St,
        _id: Option<ExprId>,
    ) -> R<CoreVal> {
        if matches!(
            st.mode,
            Mode::State | Mode::View | Mode::Atom | Mode::Edge | Mode::Post
        ) {
            return unsupported("TLCSet in an invariant, a PROPERTY or the VIEW");
        }
        let reg = self.register(&key)?;
        match (&self.regs, &value) {
            (Some(_), CoreVal::Static(v)) => {
                self.effect(Effect::WriteRegister {
                    key: reg.clone(),
                    value: value.clone(),
                })?;
                let regs = self.regs.as_mut().expect("Init register write");
                let previous = regs.insert(reg.clone(), Ok(v.clone()));
                if let Some(log) = &mut self.changes {
                    log.registers.push((reg, previous));
                }
            }
            (Some(_), CoreVal::Dynamic(..)) => {
                return unsupported("TLCSet in Init of a value known only at run time");
            }
            // a register read as the search runs is read as an integer, which only holds
            // while every write the search makes is one
            (None, _) if sorts::of(&value) != Sort::Int => {
                return Err(Halt::from(DeclineReason::UnsupportedEffect {
                    op: None,
                    why: "TLCSet in Next of a value that is no integer".into(),
                }));
            }
            (None, _) => self.effect(Effect::WriteRegister { key: reg, value })?,
        }
        Ok(self.bool(true))
    }
}
