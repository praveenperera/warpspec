//! The expressions a check walks: Init, Next, the invariants, the properties and the VIEW

use std::collections::{BTreeMap, HashMap};

use env::Env;
use warpspec_abi::{FaultStage, RunRegister};
use warpspec_sema::hir::{Expr, VarId};
use warpspec_sema::startup::{ActiveCheck, ActiveConstraint, TemporalAtom, TemporalTest};

use super::super::analysis;
use super::super::analysis::{Scoped, SearchPlan};
use super::super::control::ControlledError;
use super::super::core_ir::{
    Action, AtomEval, AtomSource, Block, CoreExpr, EffectPhase, End, Initial, Invariant,
    LiveProgram, Slot, StateAtom, StateValue, StepAtom, action_raises, registers_set, run_register,
};
use super::super::types::{CoreVal, DeclineReason, DeclineRule};
use super::action::ActionLevels;
use super::outcome::{Fails, declined, judge_prefix, refused, unsupported};
use super::sites::Raising;
use super::{
    InitRegisters, LeftByInit, MAX_UNROLL, Mode, NodeBudget, R, RegisterValue, Spec, St, env,
    static_bool,
};

/// One conjunct of a fully bound initial predicate. A short circuit can read
/// different subsets of the slots. Index each result by exactly the inputs
/// observed on its path, using the product's mixed-radix row number.
pub(super) struct InitTest<'a> {
    pub(super) expr: &'a Expr,
    pub(super) env: Env<'a>,
    pub(super) tables: Vec<(Vec<usize>, HashMap<usize, bool>)>,
}

impl<'a> InitTest<'a> {
    pub(super) fn holds(&mut self, s: &mut Spec<'a>, st: &St<'a>, digits: &[usize]) -> R<bool> {
        let key = |slots: &[usize]| slots.iter().map(|&i| digits[i]).sum::<usize>();
        for (slots, table) in &self.tables {
            if let Some(answer) = table.get(&key(slots)) {
                return Ok(*answer);
            }
        }
        // Only the memo entry survives. All evaluations together spend the
        // same trial allowance as the loops that supplied the domains.
        std::mem::swap(&mut s.budget, &mut s.init_trials.work);
        let result = s.trial(|s| {
            s.open();
            let (answer, reads) =
                s.track_primed_reads(|s| s.truth(self.expr, &self.env, st, "an initial predicate"));
            let statements = s.close();
            let answer = answer?;
            if !statements.is_empty() {
                return unsupported(DeclineRule::RuntimeOperand, "a residual initial predicate");
            }
            match static_bool(&answer) {
                Some(b) => Ok((b, reads)),
                None => unsupported(DeclineRule::RuntimeOperand, "a dynamic initial predicate"),
            }
        });
        std::mem::swap(&mut s.budget, &mut s.init_trials.work);
        let (answer, reads) = result?;
        s.charge(1)?;
        let slots: Vec<_> = match reads.into_deps(st, s.changing) {
            env::PrimedDeps::None => vec![],
            env::PrimedDeps::Slots { slots, .. } => slots.into_iter().map(|(i, _)| i).collect(),
        };
        let index = key(&slots);
        if let Some((_, table)) = self.tables.iter_mut().find(|(seen, _)| *seen == slots) {
            table.insert(index, answer);
        } else {
            // Bound the cost of looking up a short circuit with many paths.
            if self.tables.len() >= 16 {
                return unsupported(
                    DeclineRule::LoweringCapacityLimit,
                    "too many initial predicate projections",
                );
            }
            s.charge(slots.len())?;
            self.tables.push((slots, HashMap::from([(index, answer)])));
        }
        Ok(answer)
    }
}

/// How many members of a known set the walk of Init writes out one by one. It runs once, so a
/// small program comes first, then a loop over every set, then a region for each member where
/// only that lets the walk be written
const INIT_UNROLLS: [usize; 3] = [16, 1, MAX_UNROLL];

/// What `registers` hold, as a compiled search can read it
fn held(registers: &BTreeMap<RunRegister, RegisterValue>) -> BTreeMap<RunRegister, LeftByInit> {
    (registers.iter())
        .map(|(key, v)| (*key, LeftByInit::of(v)))
        .collect()
}

impl<'a> Spec<'a> {
    /// The registers startup left that a compiled search can read
    fn startup_registers(&self) -> BTreeMap<RunRegister, RegisterValue> {
        (self.input.startup.registers.iter())
            .filter_map(|(key, value)| Some((run_register(key)?, value.clone())))
            .collect()
    }

    /// The registers as the walk of `init` finds them
    pub(super) fn init_registers(&self, init: &'a Expr) -> InitRegisters {
        InitRegisters {
            values: self.startup_registers(),
            change: self.effects_of(init, &None).writes_registers,
        }
    }

    pub(super) fn init(&mut self, init: &'a Expr) -> Result<Action, ControlledError> {
        self.regs = Some(self.init_registers(init));
        self.phase = EffectPhase::Init;
        let st = St {
            mode: Mode::Init,
            primed: vec![None; self.vars()],
        };
        let r = self.action_root(init, &None, st).map_err(refused);
        let left = self.regs.take().map(|r| r.values).unwrap_or_default();
        self.init_left = held(&left);
        r
    }

    /// Init as a run walks it: bare states in TLC's order, each judged as the run reaches it. The
    /// walk starts from the registers startup left
    pub(super) fn initial(
        &mut self,
        init: &'a Expr,
    ) -> Result<Result<Initial, DeclineReason>, ControlledError> {
        let startup = held(&self.startup_registers());
        let left = std::mem::replace(&mut self.init_left, startup);
        let initial = self.walked_init(init);
        self.init_left = left;
        initial
    }

    fn walked_init(
        &mut self,
        init: &'a Expr,
    ) -> Result<Result<Initial, DeclineReason>, ControlledError> {
        let walk = match self.init_walk(init)? {
            Ok(walk) => walk,
            Err(why) => return Ok(Err(why)),
        };
        // a run sets only integers
        (self.init_left)
            .extend((registers_set(&walk).into_iter()).map(|key| (key, LeftByInit::Integer)));
        self.phase = EffectPhase::InitCheck;
        self.open();
        let state: Vec<CoreVal> = (0..self.vars())
            .map(VarId::from_index)
            .map(|v| match self.fixed.get(&v) {
                Some(value) => CoreVal::Static(value.clone()),
                None => {
                    let sort = self.var_sort(v);
                    self.bind(CoreExpr::ReadVar(v), sort)
                }
            })
            .collect();
        let constraints = self.constraints();
        let candidate = St {
            mode: Mode::Candidate,
            primed: (state.into_iter())
                .map(|v| Some(super::Binding::Stored.bind(v, 0)))
                .collect(),
        };
        let judge = self.at_levels(Some(ActionLevels::NEXT), |s| {
            s.judge(
                &constraints,
                &candidate,
                &crate::pipeline::core_ir::Judge::Keep,
            )
        });
        let reads = self.close();
        let judge = match judge {
            Ok(judge) => judge_prefix(reads, judge),
            Err(halt) => return declined(halt).map(Err),
        };
        Ok(Ok(Initial { walk, judge }))
    }

    /// The walk of Init under the first limit on unrolling it fits. Init and the search share
    /// neither their limit nor their allowance, so neither takes the other's
    fn init_walk(
        &mut self,
        init: &'a Expr,
    ) -> Result<Result<Action, DeclineReason>, ControlledError> {
        self.phase = EffectPhase::Init;
        let search = (self.budget, self.unroll, self.unrolled);
        // Init gives these variables their values, so its walk cannot read them as known
        let fixed = std::mem::take(&mut self.fixed);
        let mut first = None;
        let mut walk = None;
        for unroll in INIT_UNROLLS {
            self.budget = NodeBudget::default();
            self.unroll = unroll;
            let st = St {
                mode: Mode::Init,
                primed: vec![None; self.vars()],
            };
            match self.region(|s| s.attempt(|s| s.action_root(init, &None, st))) {
                Ok(action) => {
                    walk = Some(action);
                    break;
                }
                Err(halt) => {
                    let why = declined(halt)?;
                    first.get_or_insert(why);
                }
            }
        }
        (self.budget, self.unroll, self.unrolled) = search;
        self.fixed = fixed;
        Ok(match (walk, first) {
            (Some(walk), _) => Ok(walk),
            (None, Some(why)) => Err(why),
            (None, None) => unreachable!("Init is walked under some limit"),
        })
    }

    /// The constraints TLC puts to each candidate state, in order
    pub(super) fn constraints(&self) -> Vec<(ActiveConstraint<'a>, FaultStage, Mode)> {
        (self.input.checks.constraints.iter())
            .map(|c| (*c, FaultStage::Constraint, Mode::Candidate))
            .collect()
    }

    pub(super) fn next(
        &mut self,
        search: &SearchPlan<'a>,
        can_expand: bool,
    ) -> Result<Vec<Slot>, ControlledError> {
        self.phase = EffectPhase::Successor;
        let mut slots = Vec::with_capacity(search.actions.len());
        let mut can_raise = false;
        for action in &search.actions {
            let a = action.root;
            let tlc_action_id = u32::try_from(a.split).map_err(|_| DeclineReason::LayoutLimit {
                var: None,
                why: "a TLC action index past the ABI's range".into(),
            })?;
            let st = St {
                mode: Mode::Next,
                primed: vec![None; self.vars()],
            };
            let env = self.captured(&action.frames, env::Evaluation::ActionLet);
            let body = if !can_expand {
                Action::Disabled
            } else if can_raise {
                // a fault in an earlier action prevents this one from running
                self.conditional(|s| s.action_root(a.expr, &env, st))
                    .map_err(refused)?
            } else {
                self.action_root(a.expr, &env, st).map_err(refused)?
            };
            can_raise |= action_raises(&body);
            slots.push(Slot {
                tlc_action_id,
                split: a.split,
                source: a.expr.id(),
                name: a.name.clone(),
                args: a.args.clone(),
                scope: a.scope.clone(),
                body,
            });
        }
        Ok(slots)
    }

    pub(super) fn invariants(
        &mut self,
        search: &SearchPlan<'a>,
    ) -> Result<Vec<Invariant>, ControlledError> {
        self.phase = EffectPhase::State;
        let mut out = Vec::with_capacity(search.invariants.len());
        for (index, check) in search.invariants.iter().enumerate() {
            let c = check.root;
            let env = self.environment(&check.frames);
            let body = self.atom(Mode::State, |s, st| {
                s.truth(c.expr, &env, st, "an invariant")
            })?;
            out.push(Invariant {
                index,
                name: c.source.name.clone(),
                property: c.source.property.clone(),
                source: c.expr.id(),
                scope: c.scope.clone(),
                body,
            });
        }
        Ok(out)
    }

    /// The atoms the PROPERTIES read, in startup's numbering: the temporal checks' own, then
    /// one per initial-state PROPERTY among the state atoms and one per `[][A]_v` PROPERTY
    /// among the step atoms
    pub(super) fn live(
        &mut self,
        search: &SearchPlan<'a>,
    ) -> Result<Option<LiveProgram>, ControlledError> {
        if !analysis::has_properties(self.input) {
            return Ok(None);
        }
        self.phase = EffectPhase::State;
        let mut state = Vec::new();
        for atom in &search.state_atoms {
            state.push(StateAtom {
                name: atom.root.label.to_owned(),
                value: StateValue::Eval(
                    self.raising(Raising::Liveness, |s| s.test(atom, Mode::Atom))?,
                ),
            });
        }
        let compounds =
            analysis::temporal_plan(self.input).map_or(&[][..], |p| &p.schedule.compounds);
        state.extend(compounds.iter().enumerate().map(|(i, c)| StateAtom {
            name: format!("tableau node predicate {i}"),
            value: StateValue::Compound(*c),
        }));
        let first_init = state.len();
        for check in &search.init_properties {
            state.push(StateAtom {
                name: check.root.source.name.clone(),
                value: StateValue::Eval(self.property(check, Mode::Atom)?),
            });
        }
        let mut step = Vec::new();
        for atom in &search.step_atoms {
            step.push(StepAtom {
                name: atom.root.label.to_owned(),
                eval: self.raising(Raising::Liveness, |s| s.test(atom, Mode::Edge))?,
                guard: match atom.root.test {
                    TemporalTest::Angle { enabled, .. } => enabled,
                    TemporalTest::Pred(_)
                    | TemporalTest::Enabled { .. }
                    | TemporalTest::Square { .. }
                    | TemporalTest::Bare(_)
                    | TemporalTest::Implied { .. } => None,
                },
            });
        }
        let first_action = step.len();
        self.phase = EffectPhase::Step;
        for check in &search.action_properties {
            step.push(StepAtom {
                name: check.root.source.name.clone(),
                eval: self.property(check, Mode::Edge)?,
                guard: None,
            });
        }
        Ok(Some(LiveProgram {
            state,
            step,
            first_init,
            first_action,
        }))
    }

    /// One PROPERTY conjunct TLC checks on each initial state or generated step
    pub(super) fn property(
        &mut self,
        check: &Scoped<'a, ActiveCheck<'a>>,
        mode: Mode,
    ) -> Result<AtomEval, ControlledError> {
        let e = check.root.expr;
        let env = self.environment(&check.frames);
        Ok(AtomEval {
            source: AtomSource::Property(e.id()),
            body: self.atom(mode, |s, st| s.truth(e, &env, st, "a property"))?,
        })
    }

    /// One atom of the temporal checks, its parts in the order TLC evaluates them: `<<A>>_v`
    /// compares v first, so a step that leaves it unchanged never evaluates A, while `[A]_v`
    /// compares it only where A is false
    pub(super) fn test(
        &mut self,
        atom: &Scoped<'a, TemporalAtom<'a>>,
        mode: Mode,
    ) -> Result<AtomEval, ControlledError> {
        let env = self.environment(&atom.frames);
        let (source, body) = match atom.root.test {
            TemporalTest::Pred(p) => (
                TemporalTest::Pred(p.id()),
                self.atom(mode, |s, st| s.truth(p, &env, st, "a state predicate"))?,
            ),
            TemporalTest::Enabled { act, sub } => (
                TemporalTest::Enabled {
                    act: act.id(),
                    sub: sub.id(),
                },
                self.atom(mode, |s, _| s.enabled(act, Some(sub), &env))?,
            ),
            TemporalTest::Angle { act, sub, enabled } => (
                TemporalTest::Angle {
                    act: act.id(),
                    sub: sub.id(),
                    enabled,
                },
                self.atom(mode, |s, st| {
                    let same = s.unchanged_value(sub, &env, st)?;
                    let changed = s.not(same);
                    s.short(true, changed, |s| s.truth(act, &env, st, "an action"))
                })?,
            ),
            TemporalTest::Square { act, sub } => (
                TemporalTest::Square {
                    act: act.id(),
                    sub: sub.id(),
                },
                self.atom(mode, |s, st| s.square(act, sub, &env, st))?,
            ),
            TemporalTest::Bare(act) => (
                TemporalTest::Bare(act.id()),
                self.atom(mode, |s, st| s.truth(act, &env, st, "an action"))?,
            ),
            TemporalTest::Implied { act, sub } => (
                TemporalTest::Implied {
                    act: act.id(),
                    sub: sub.id(),
                },
                self.atom(mode, |s, st| s.square(act, sub, &env, st))?,
            ),
        };
        Ok(AtomEval {
            source: AtomSource::Test(source),
            body,
        })
    }

    /// The block of an invariant or atom `f` evaluates in `mode`, TRUE where the search has no
    /// state to evaluate it on
    pub(super) fn atom(
        &mut self,
        mode: Mode,
        f: impl FnOnce(&mut Self, &St<'a>) -> R<CoreVal>,
    ) -> Result<Block, ControlledError> {
        if !self.reaches_states {
            return Ok(Block {
                stmts: Vec::new(),
                end: End::Yield(self.bool(true)),
            });
        }
        let st = St {
            mode,
            primed: vec![None; self.vars()],
        };
        let block = self.block(|s| {
            let outer = s.b.lift_block();
            let v = f(s, &st);
            s.b.lift_to(outer);
            v
        });
        let mut block = block.map_err(refused)?;
        self.b.drop_unread(&mut block);
        Ok(block)
    }

    pub(super) fn view(&mut self) -> Result<Option<Block>, ControlledError> {
        let Some(e) = &self.input.plan.view else {
            return Ok(None);
        };
        self.phase = EffectPhase::State;
        let st = St {
            mode: Mode::View,
            primed: vec![None; self.vars()],
        };
        let block = self
            .raising(Raising::Fingerprint, |s| {
                s.block(|s| s.value(e, &None, &st))
            })
            .map_err(refused)?;
        if super::super::core_ir::block_needs_runtime(&block) {
            return Err(DeclineReason::UnsupportedEffect {
                op: None,
                why: "a VIEW key cannot use the checker's runtime".into(),
            }
            .into());
        }
        Ok(Some(block))
    }

    /// Runs `f` in a scope of its own, giving the block of what it wrote and how it ended
    pub(super) fn block(&mut self, f: impl FnOnce(&mut Self) -> R<CoreVal>) -> R<Block> {
        self.open();
        let r = f(self);
        let end = match r {
            Ok(v) => Ok(End::Yield(v)),
            Err(h) => self.closed(h).map(Fails::end),
        };
        let stmts = self.close();
        Ok(Block { stmts, end: end? })
    }
}
