//! Operators with effects: prints, asserts and the TLC registers

use warpspec_abi::{FaultCause, RunRegister};
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind};
use warpspec_sema::run_settings::{Setting, SettingError};
use warpspec_sema::startup::StartupRegister;
use warpspec_value::canon::{Reader, to_tlc_string};

use super::super::action::{ActionLevels, BufferLevel, Met, OutputLevel};
use super::super::entries::{Evaluated, RawEntries};
use super::super::env::{Bound, Env};
use super::super::lexical::StateRead;
use super::super::{
    Fails, Halt, LeftByInit, Mode, R, Raising, Spec, St, sorts, static_bool, static_int,
    static_str, unsupported,
};

use crate::pipeline::DeclineRule;
use crate::pipeline::admission::Decline;
use crate::pipeline::core_ir::{
    CoreBinOp, CoreVal, Effect, EffectPhase, EffectSite, LevelOf, Loops, Sort, run_register,
};
use crate::pipeline::types::{DeclineReason, EffectGrant, FaultSite, TrapReason};

/// The register `_Possible!_Track` counts in
const TRACKED: &str = "s:_possible";

#[derive(Clone, Copy)]
enum RegisterOp {
    Get,
    Set,
}

impl RegisterOp {
    fn name(self) -> &'static str {
        match self {
            Self::Get => "TLCGet",
            Self::Set => "TLCSet",
        }
    }

    /// What TLC raises for a key that is no string or nonnegative integer
    fn invalid_key(self) -> FaultCause {
        match self {
            Self::Get => FaultCause::EvalError,
            Self::Set => FaultCause::ModuleError,
        }
    }
}

/// Whether a value of `sort` may be an integer or a string
fn may_name_a_register(sort: &Sort) -> bool {
    match sort {
        Sort::Int | Sort::Str | Sort::Symbol | Sort::Dynamic | Sort::Bottom => true,
        Sort::Bool
        | Sort::Model
        | Sort::Set(_)
        | Sort::Seq(_)
        | Sort::Tuple(_)
        | Sort::Record(_)
        | Sort::Variants(_)
        | Sort::Function { .. } => false,
    }
}

/// Declines a call of the checker's runtime in an expression the search evaluates as often as
/// it likes
pub(in crate::pipeline::specialize) fn outside_the_search() -> Halt {
    Halt::from(DeclineReason::UnsupportedEffect {
        op: None,
        why:
            "an effect in the VIEW, a temporal check, a PROPERTY of an initial state or an ENABLED"
                .into(),
    })
}

/// The level of the state `steps` past the one Next expands
fn level_past(steps: u32) -> LevelOf {
    match steps {
        0 => LevelOf::Expanded,
        1 => LevelOf::Checked,
        n => LevelOf::Composed(n),
    }
}

impl<'a> Spec<'a> {
    /// TLC's EvaluatingValue wraps errors evaluating the operand as core evaluator errors
    pub(in crate::pipeline::specialize) fn tlc_eval(
        &mut self,
        operand: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
    ) -> R<Evaluated> {
        // TLCEval evaluates a lexical constant in an empty context without a state.
        // a bound name gives TLC a real context even when its actual value is constant
        let bound = std::iter::successors(env.as_deref(), |f| f.next.as_deref())
            .any(|f| f.slots.iter().any(|slot| matches!(slot, Bound::Val(_))));
        let read = self.state_read(operand, env)?;
        if !bound && read == StateRead::Hidden {
            return unsupported(
                DeclineRule::EffectPlacement,
                "a TLCEval override that can hide a state read from SANY",
            );
        }
        // keep fingerprint mode for VIEW keys (including symmetry and forced
        // entries), but wrap their checks at the site like any other operand
        let first = self.b.sites().len();
        let start = self.b.top_stmts().len();
        let result = self.raising(self.raising.caught(), |s| s.operand(operand, env, st));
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
            return unsupported(
                DeclineRule::EffectPlacement,
                "a conditional error inside TLCEval",
            );
        }
        if let Err(Halt::Fails(Fails::Raise(id))) = &result {
            let site = &self.b.sites()[usize::try_from(id.0).expect("site index fits usize")];
            if wraps(site) {
                return self.fail(FaultCause::EvalError, site.label.clone(), site.expr);
            }
        }
        let mut converted = result?.converted(read == StateRead::Visible);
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

    /// Writes an ordered effect where the walk stands. One inside a run-time loop of an Init that
    /// is listed has no place in Init's order, where a read there needs none. A run's own walk of
    /// Init does each effect as it reaches it, in a loop or not
    pub(super) fn effect(&mut self, effect: Effect, mode: Mode) -> R<()> {
        self.require_effects()?;
        self.effect_gate(mode)?;
        if matches!(self.phase, EffectPhase::Init | EffectPhase::InitCheck)
            && self.regs.is_some()
            && self.frames.loops > 0
        {
            return Err(Halt::from(DeclineReason::UnsupportedEffect {
                op: None,
                why: "an effect of Init inside a loop over a set known only at run time".into(),
            }));
        }
        if matches!(effect, Effect::WriteRegister { .. }) {
            self.register_writes += 1;
        }
        let site = self.effect_site();
        self.b.effect(effect, site);
        Ok(())
    }

    /// Declines an effect or a register read where the runtime cannot do it as TLC does: in an
    /// atom the search evaluates as often as it likes, or in an entry of a function TLC may leave
    /// unbuilt
    fn effect_gate(&self, mode: Mode) -> R<()> {
        let why = match self.phase {
            _ if self.raising == Raising::Entry => {
                "an effect in a function entry, which TLC may never build"
            }
            _ if self.raising == Raising::Unordered => {
                "an effect in a walk of a set whose order the syntax does not tell"
            }
            _ if matches!(
                mode,
                Mode::View | Mode::Atom | Mode::Witness | Mode::WitnessPrime
            ) || (matches!(mode, Mode::Next | Mode::Primed)
                && self.action_levels.is_none()) =>
            {
                return Err(outside_the_search());
            }
            EffectPhase::State if matches!(mode, Mode::Edge | Mode::Post) => {
                return Err(outside_the_search());
            }
            EffectPhase::Init
            | EffectPhase::InitCheck
            | EffectPhase::Successor
            | EffectPhase::State
            | EffectPhase::Step => return Ok(()),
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
        // the interpreter evaluates a failed Assert again and says its message as TLC does
        let text = match msg {
            CoreVal::Static(c) => static_str(c).unwrap_or_else(|| to_tlc_string(&Reader, c)),
            CoreVal::Dynamic(..) => "an Assert whose message is known only at run time".into(),
        };
        // TLC.Assert accepts only Boolean TRUE. A value of another kind raises
        // the same assertion with the same message as FALSE
        let ok = if matches!(ok, CoreVal::Dynamic(_, Sort::Dynamic)) && self.has_arena() {
            self.of_kind(ok, Sort::Bool, (FaultCause::AssertFalse, text.clone()), id)
        } else if matches!(ok, CoreVal::Dynamic(_, Sort::Dynamic | Sort::Bottom)) {
            return unsupported(
                DeclineRule::VaryingShape,
                "an Assert condition whose shape varies across states",
            );
        } else if matches!(ok, CoreVal::Dynamic(_, Sort::Bool)) {
            ok
        } else {
            return self.fail(FaultCause::AssertFalse, text, id);
        };
        self.check(ok, FaultCause::AssertFalse, text, id)?;
        Ok(self.bool(true))
    }

    /// The register a TLCGet or TLCSet key names
    fn register(
        &mut self,
        operator: RegisterOp,
        key: &CoreVal,
        id: Option<ExprId>,
    ) -> R<RunRegister> {
        let CoreVal::Static(k) = key else {
            return if may_name_a_register(&sorts::of(key)) {
                unsupported(
                    DeclineRule::EffectPlacement,
                    "a register key known only at run time",
                )
            } else {
                self.invalid_key(operator, id)
            };
        };
        match (static_int(key), static_str(k)) {
            (Some(i), _) => match u32::try_from(i) {
                Ok(i) => Ok(RunRegister::Index(i)),
                Err(_) => self.fail(
                    operator.invalid_key(),
                    format!("{} of the negative register {i}", operator.name()),
                    id,
                ),
            },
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
            (None, None) => self.invalid_key(operator, id),
        }
    }

    /// TLC's error for a key that is no integer or string, before it reads or writes a register
    fn invalid_key(&mut self, operator: RegisterOp, id: Option<ExprId>) -> R<RunRegister> {
        let why = format!("{} of a key that names no register", operator.name());
        self.fail(operator.invalid_key(), why, id)
    }

    pub(super) fn tlc_get(&mut self, key: CoreVal, mode: Mode, id: Option<ExprId>) -> R<CoreVal> {
        let name = match &key {
            CoreVal::Static(k) => static_str(k),
            CoreVal::Dynamic(..) => None,
        };
        match name.as_deref() {
            Some("level") => return self.tlc_level(mode),
            Some(name) if name.starts_with("-D") => {
                let property = self.input.jvm.get_tlc(name);
                return self.setting(property.map(Setting::Str).map_err(SettingError::from), id);
            }
            Some(_) | None => {}
        }
        let reg = self.register(RegisterOp::Get, &key, id)?;
        let unset = || format!("TLCGet({reg:?}) is not set");
        if let Some(regs) = &self.regs {
            self.init_reads = true;
            // Init runs in TLC's order, so the registers it reads are those startup and the
            // Init walk so far left
            return match regs.values.get(&reg) {
                Some(Ok(v)) => Ok(CoreVal::Static(v.clone())),
                Some(Err(err)) => Err(super::super::admission(format!("register {reg:?}"), err)),
                None => self.fail(FaultCause::EvalError, unset(), id),
            };
        }
        let left = self.init_left.get(&reg).copied();
        let walks_init = matches!(self.phase, EffectPhase::Init | EffectPhase::InitCheck);
        if left == Some(LeftByInit::Other) && !walks_init {
            return Err(Halt::from(DeclineReason::UnsupportedEffect {
                op: None,
                why: format!("TLCGet of register {reg:?}, which Init leaves without an integer"),
            }));
        }
        if left.is_none() && !self.facts.effects.reached().writes_registers {
            return self.fail(FaultCause::EvalError, unset(), id);
        }
        self.require_effects()?;
        self.read_gate(reg, mode)?;
        // an invariant can run on an initial state before a later one's Init sets the register
        let set_before = match self.phase {
            EffectPhase::State | EffectPhase::Step => self
                .input
                .startup
                .registers
                .iter()
                .any(|(key, _)| run_register(key) == Some(reg)),
            EffectPhase::Init | EffectPhase::InitCheck | EffectPhase::Successor => {
                left == Some(LeftByInit::Integer)
            }
        };
        if !set_before {
            let site = self.effect_site();
            let set = self.b.register_set(reg, site);
            match left {
                Some(LeftByInit::Other) => {
                    let label = format!("TLCGet({reg:?}) of the value startup left, no integer");
                    self.trap_unless(set, TrapReason::Unsupported, &label, id)?;
                }
                Some(LeftByInit::Integer) | None => {
                    self.check(set, FaultCause::EvalError, unset(), id)?;
                }
            }
        }
        let site = self.effect_site();
        Ok(self.b.read_register(reg, site))
    }

    /// Declines the body `e` of a set or function TLC keeps lazily, `frames` of bounds inside
    /// `env`, where it reads a register Init's walk may write before TLC evaluates it: the walk
    /// has the registers only as they are where it stands
    pub(in crate::pipeline::specialize) fn read_later(
        &self,
        e: &'a Expr,
        frames: u32,
        env: &Env<'a>,
    ) -> R<()> {
        if self.regs.as_ref().is_some_and(|r| r.change)
            && self.effects_under(e, frames, env).reads_registers
        {
            return Err(Halt::from(DeclineReason::UnsupportedEffect {
                op: None,
                why: "a register Init writes, read in a set or function TLC evaluates later".into(),
            }));
        }
        Ok(())
    }

    /// What a read of how the run was started gives in every state
    pub(in crate::pipeline::specialize) fn setting(
        &mut self,
        setting: Result<Setting, SettingError>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match setting {
            Ok(Setting::Str(s)) => self.made_string(&s).map(CoreVal::Static),
            Ok(Setting::Int(n)) => match i32::try_from(n) {
                Ok(n) => Ok(CoreVal::Static(self.tree.int(n))),
                Err(_) => unsupported(
                    DeclineRule::RuntimeOperand,
                    "a setting of the run past TLC's integers",
                ),
            },
            Ok(Setting::Bool(b)) => Ok(self.bool(b)),
            Err(SettingError::Evaluation(why)) => self.fail(FaultCause::EvalError, why, id),
            Err(SettingError::Unknown(why)) => unsupported(DeclineRule::EffectPlacement, why),
        }
    }

    fn effect_site(&mut self) -> EffectSite {
        let loops = Loops {
            around: self.frames.loops,
            shared: self.sharing,
        };
        self.b.effect_site(self.phase, loops)
    }

    fn levels_of(&self) -> R<ActionLevels> {
        self.action_levels.ok_or_else(outside_the_search)
    }

    /// `TLCGet("level")`, primed for the successor's
    fn tlc_level(&mut self, mode: Mode) -> R<CoreVal> {
        let of = match mode {
            Mode::Next | Mode::Step => level_past(self.levels_of()?.source),
            Mode::Edge if self.phase == EffectPhase::Step => level_past(self.levels_of()?.source),
            Mode::Primed => match self.levels_of()? {
                ActionLevels {
                    output: OutputLevel::Successor,
                    ..
                } => LevelOf::Checked,
                ActionLevels {
                    source,
                    output: OutputLevel::Collected { first, before },
                } => match (before, first) {
                    (Met::No, BufferLevel::Initial) => return self.int(1),
                    (Met::No, BufferLevel::Source) => level_past(source),
                    (Met::Yes, _) => level_past(source + 1),
                    (Met::Unknown, _) => {
                        return unsupported(
                            DeclineRule::EffectPlacement,
                            "the primed level in a first action of a composition after a way a run may take",
                        );
                    }
                },
            },
            Mode::Candidate | Mode::State => LevelOf::Checked,
            Mode::Post if self.phase == EffectPhase::Step => LevelOf::Checked,
            // `EvalControl.Init` reads 0, and the `Clear` a module's Java calls an operator under
            // reads the initial state's own level
            Mode::Init => return self.int(usize::from(self.in_method)),
            Mode::View
            | Mode::Atom
            | Mode::Edge
            | Mode::Post
            | Mode::Witness
            | Mode::WitnessPrime => return Err(outside_the_search()),
        };
        if self.regs.is_some() {
            return match of {
                LevelOf::Checked => self.int(1),
                LevelOf::Expanded | LevelOf::Composed(_) => unsupported(
                    DeclineRule::EffectPlacement,
                    "the level of a step where Init takes none",
                ),
            };
        }
        self.require_effects()?;
        Ok(self.b.read_level(of))
    }

    /// Declines a register read where the runtime cannot read as TLC does. A check of a state
    /// reads the registers afresh each time, as TLC does, so its read needs no number
    fn read_gate(&self, reg: RunRegister, mode: Mode) -> R<()> {
        self.effect_gate(mode)?;
        match self.phase {
            EffectPhase::State | EffectPhase::Step => {
                // startup can leave a value which the integer runtime cannot represent, even
                // when Init overwrites it before Next
                if self.input.startup.registers.iter().any(|(key, value)| {
                    run_register(key) == Some(reg) && LeftByInit::of(value) == LeftByInit::Other
                }) {
                    return Err(Halt::from(DeclineReason::UnsupportedEffect {
                        op: None,
                        why: format!(
                            "a check reads register {reg:?}, which holds a non-integer at startup"
                        ),
                    }));
                }
                Ok(())
            }
            EffectPhase::Init | EffectPhase::InitCheck | EffectPhase::Successor => Ok(()),
        }
    }

    pub(super) fn tlc_set(
        &mut self,
        key: CoreVal,
        value: CoreVal,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if matches!(&key, CoreVal::Static(k) if static_str(k).as_deref() == Some("exit")) {
            return self.request_exit(&key, value, id);
        }
        let reg = self.register(RegisterOp::Set, &key, id)?;
        self.write_register(reg, value, st.mode)?;
        Ok(self.bool(true))
    }

    /// `TLCSet("exit", value)`, which stops TLC where `value` is `TRUE` and does nothing for any
    /// other. A step that asks to stop traps
    fn request_exit(&mut self, key: &CoreVal, value: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let asks = match sorts::of(&value) {
            Sort::Bool => value,
            Sort::Dynamic | Sort::Bottom => self.bool(true),
            Sort::Int
            | Sort::Str
            | Sort::Symbol
            | Sort::Model
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. } => self.bool(false),
        };
        self.cond(
            asks,
            |s| {
                s.register(RegisterOp::Set, key, id)?;
                Ok(s.bool(true))
            },
            |s| Ok(s.bool(true)),
        )
    }

    /// Counts one more state or step in `"s:_possible"` where `predicate`, the cfg's `_POSSIBLE`
    /// predicate at `place`, holds, as TLC's `_Possible!_Track` does
    pub(in crate::pipeline::specialize) fn count_witness(
        &mut self,
        place: u32,
        predicate: &'a Expr,
        st: &St<'a>,
    ) -> R<()> {
        let startup_wrote = (self.input.startup.registers.iter())
            .any(|(key, _)| matches!(key, StartupRegister::Named(n) if n == TRACKED));
        if startup_wrote {
            return Err(Halt::from(DeclineReason::UnsupportedEffect {
                op: None,
                why: format!("the named TLC register {TRACKED:?}, which startup sets"),
            }));
        }
        let held = self.truth(predicate, &None, st, "an IF condition")?;
        let reg = RunRegister::Witnesses(place);
        let before = match &self.regs {
            Some(regs) => match regs.values.get(&reg) {
                Some(Ok(v)) => CoreVal::Static(v.clone()),
                Some(Err(err)) => {
                    return Err(super::super::admission(format!("register {reg:?}"), err));
                }
                None => self.int(0)?,
            },
            None => {
                self.require_effects()?;
                self.effect_gate(st.mode)?;
                let site = self.effect_site();
                self.b.read_register(reg, site)
            }
        };
        let more = self.cond(held, |s| s.int(1), |s| s.int(0))?;
        let count = self.arith(CoreBinOp::Add, before, more, None)?;
        self.write_register(reg, count, st.mode)
    }

    fn write_register(&mut self, reg: RunRegister, value: CoreVal, mode: Mode) -> R<()> {
        match (&self.regs, &value) {
            (Some(_), CoreVal::Static(v)) => {
                self.effect(
                    Effect::WriteRegister {
                        key: reg,
                        value: value.clone(),
                    },
                    mode,
                )?;
                let regs = &mut self.regs.as_mut().expect("Init register write").values;
                let previous = regs.insert(reg, Ok(v.clone()));
                if let Some(log) = &mut self.changes {
                    log.registers.push((reg, previous));
                }
            }
            (Some(_), CoreVal::Dynamic(..)) => {
                return unsupported(
                    DeclineRule::RuntimeOperand,
                    "TLCSet in Init of a value known only at run time",
                );
            }
            // a register read as the search runs is read as an integer, which only holds
            // while every write the search makes is one
            (None, _) if sorts::of(&value) != Sort::Int => {
                return Err(Halt::from(DeclineReason::UnsupportedEffect {
                    op: None,
                    why: "TLCSet of a value that is no integer as the run reaches it".into(),
                }));
            }
            (None, _) => self.effect(Effect::WriteRegister { key: reg, value }, mode)?,
        }
        Ok(())
    }
}
