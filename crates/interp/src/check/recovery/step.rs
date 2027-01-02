//! TLC's replay of a failing step with its call-stack tool

use warpspec_abi::RaisedKind;
use warpspec_abi::check_order::{CheckMode, ReplayCheck, ReplayFalse, ReplayRule, ViolatedCheck};
use warpspec_abi::trace_recovery as tr;

use crate::EvaluationDiagnostic;
use crate::action::{Label, Succ};
use crate::diagnostic::DiagnosticPass;
use crate::early::Known;
use crate::error::{Fault, R};
use crate::eval::St;
use crate::execution::{NodeLabel, RunningCounts};
use crate::finalize::node_label;
use crate::fingerprint::State;
use crate::list::List;
use crate::regenerated::{Rewritten, RewrittenTo};
use crate::value::Value;

use crate::check::PrintPhase;
use crate::check::dfid::{Batch, ReplayCounts};
use crate::check::failure::{At, Failure, recovery};
use crate::check::judge::{Breach, InModel};
use crate::check::recovery::render::Head;
use crate::check::recovery::{RecoverFrom, replay_stack};
use crate::check::search::Search;
use crate::check::store::Admitted;
use crate::check::verdict::{CheckError, CheckRaised, Replay};
use crate::check::witness::{Evidence, RowStanding, VerifiedFailure, require};

/// The stopped worker and the diagnostic input it left behind
pub(in crate::check) struct Diagnostic<'a> {
    pub(in crate::check) failure: &'a VerifiedFailure,
    pub(in crate::check) decision: &'a tr::DecidedRecovery,
    pub(in crate::check) stack: Replay,
    /// How many functions the search had converted before it expanded the state
    pub(in crate::check) converted: u64,
}

impl<'m, 'p, E: Evidence> Search<'m, 'p, E> {
    /// ModelChecker.doNext builds each action's StateVec in full, then checks it
    /// against the fingerprint set the worker left behind. Only a completed
    /// action can add states to the queue or run successor checks
    pub(in crate::check) fn replay(
        &mut self,
        i: u32,
        s: &List<Value>,
        depth: u64,
        buf: &mut Vec<Option<Value>>,
        diagnostic: Diagnostic<'_>,
    ) -> R<(Replay, Option<EvaluationDiagnostic>)> {
        let Diagnostic {
            failure,
            decision,
            stack,
            converted,
        } = diagnostic;
        let tr::StackReplay::Actions(origin) = decision.stack_replay(replay_stack(decision, stack))
        else {
            return Ok((stack, None));
        };
        self.searched.get_or_insert(self.nodes.len());
        let (met, caught) =
            self.replay_actions(i, s, depth, buf, failure, ReplayCounts::Included)?;
        // only invariant errors carry a separate diagnostic exit in the report
        let expected = match &**failure {
            Failure::Next(b) => Some(b.cause.raised()),
            Failure::ActionPropertyError { raised, .. } => Some(raised.kind()),
            Failure::Deadlock(_)
            | Failure::Invariant(..)
            | Failure::Property(..)
            | Failure::InitPropertyError { .. }
            | Failure::Liveness { .. } => None,
        };
        if let Some(kind) = expected {
            let repeats = matches!(met, Replay::Raised { kind: Some(k), .. } if k == kind);
            // the step may have walked a function that the replay finds built
            let built = met == Replay::Quiet && self.m.functions_converted() != converted;
            if !repeats && !built {
                return Err(recovery("a different failure during the call-stack replay"));
            }
        }
        if matches!(
            origin,
            tr::ReplayOrigin::BeforeAdmission {
                recover_again: true
            }
        ) && self
            .recover(RecoverFrom::Replayed(failure))?
            .decided
            .outcome()
            != decision.outcome()
        {
            return Err(recovery("a different trace during the call-stack replay"));
        }
        Ok((met, caught))
    }

    /// Expands state `i` again as TLC's call-stack tool does, against the states admitted
    /// before the original error. What the pass prints follows the trace in TLC's output, with
    /// `-continue` and without it
    pub(in crate::check) fn replay_actions(
        &mut self,
        i: u32,
        s: &List<Value>,
        depth: u64,
        buf: &mut Vec<Option<Value>>,
        failure: &VerifiedFailure,
        counts: ReplayCounts,
    ) -> R<(Replay, Option<EvaluationDiagnostic>)> {
        self.convert_successor(failure)?;
        let m = self.m;
        let replay = || self.expand_again(i, s, depth, buf, failure, counts);
        m.output.prints.within(PrintPhase::Replay, replay)
    }

    fn expand_again(
        &mut self,
        i: u32,
        s: &List<Value>,
        depth: u64,
        buf: &mut Vec<Option<Value>>,
        failure: &VerifiedFailure,
        counts: ReplayCounts,
    ) -> R<(Replay, Option<EvaluationDiagnostic>)> {
        let m = self.m;
        let rng = m.rng_state();
        let _level = m.at_level(depth);
        if self.prog.uses_random_search {
            m.seed_state_rng(s);
        }
        let actions = m
            .next_actions()
            .map_err(|_| recovery("the diagnostic actions"))?;
        let mut queued = 0;
        let mut step = 0u64;
        m.start_diagnostic(DiagnosticPass::Step);
        let met = 'actions: {
            for (index, action) in actions.iter().enumerate() {
                let mut states = Vec::new();
                let mut collect = |vars: &[Option<Value>], act: &crate::action::Act| {
                    Batch::check_size(states.len(), self.prog.max_set_size)?;
                    if states.len() == states.capacity() {
                        let growth = states.len().max(4);
                        m.limits
                            .memory
                            .admit((growth * std::mem::size_of_val(vars)) as u64, || {
                                "diagnostic successors".into()
                            })?;
                        states
                            .try_reserve(growth)
                            .map_err(|_| recovery("diagnostic successor storage"))?;
                    }
                    states.push((
                        Succ::complete(vars).map(Succ::to_list),
                        act.label(),
                        m.built_sources(),
                    ));
                    Ok(true)
                };
                let built = crate::action::diagnostic_action(m, s, buf, index, &mut collect);
                buf.fill(None);
                if let Err(f) = built {
                    let Some(kind) = CheckRaised::of(&f.fault).map(CheckRaised::kind) else {
                        return Err(f.fault);
                    };
                    break 'actions Replay::Raised {
                        check: ReplayCheck::Next,
                        kind: Some(kind),
                    };
                }
                m.output
                    .regenerated
                    .successors(&action.act.name, states.len() as u64);
                if matches!(counts, ReplayCounts::AddVectors) {
                    self.stats.credit(states.len() as u64)?;
                }
                for (state, label, sources) in states {
                    let t = state.ok_or_else(|| recovery("an incomplete diagnostic successor"))?;
                    step += 1;
                    let saved = self.prog.uses_random_search.then(|| {
                        let r = m.rng_state();
                        m.set_rng_state(
                            r.wrapping_mul(0x9e37_79b9_7f4a_7c15)
                                ^ step.wrapping_mul(0xbf58_476d_1ce4_e5b9),
                        );
                        r
                    });
                    // its checks read the values the walk built it from, with their sources
                    let stop = m.checking_built(sources, || {
                        self.replayed(i, step - 1, s, t, label, depth, failure, &mut queued)
                    })?;
                    if let Some(r) = saved {
                        m.set_rng_state(r);
                    }
                    self.within_limits()?;
                    if let Some(stop) = stop {
                        break 'actions stop;
                    }
                }
            }
            // deadlock depends on generation, not how many states survived admission
            if self.prog.dfid.is_some() && self.prog.check_deadlock && step == 0 {
                Replay::Deadlock
            } else {
                Replay::Quiet
            }
        };
        let caught = m.finish_diagnostic();
        m.set_rng_state(rng);
        if self.prog.dfid.is_none() {
            self.stats.queue(self.stats.queue + queued);
        }
        Ok((met, caught))
    }

    /// Checks successor `t` in TLC's replay of the step from kept state `i` at depth
    /// `depth`, keeping it if TLC does and counting it in `queued` if TLC queues it: where
    /// the replay stops at it, what it met and the count TLC queued
    #[allow(clippy::too_many_arguments)]
    pub(in crate::check) fn replayed(
        &mut self,
        i: u32,
        succ_seq: u64,
        s: &List<Value>,
        t: List<Value>,
        label: Label,
        depth: u64,
        failure: &VerifiedFailure,
        queued: &mut u64,
    ) -> R<Option<Replay>> {
        // constraints and fingerprinting (including VIEW and symmetry) are
        // part of admitting a successor, before any invariant is evaluated
        let admission_error = |f: Fault| match CheckRaised::of(&f).map(CheckRaised::kind) {
            Some(kind) => Ok(Some(Replay::Raised {
                check: ReplayCheck::Next,
                kind: Some(kind),
            })),
            None => Err(f),
        };
        // an error whose class the interpreter does not tell, which gives TLC's exit
        let refused = |why: &dyn std::fmt::Display| {
            Fault::unsupported(format!(
                "an error in TLC's replay of the step an invariant failed to evaluate on, whose \
                 exit TLC takes from its Java class: {why}"
            ))
        };
        let on_false = self.replay_false();
        let placed = |f: Fault| match f {
            u if u.is_refusal() => u,
            f => refused(&f),
        };
        let stop = |met| Ok(Some(met));
        let kept = match self.in_model(Some(s), St::Full(&t), depth + 1, &Known::NONE) {
            Ok(InModel::Kept) => true,
            Ok(InModel::Pruned) => false,
            Ok(InModel::NotBoolean(_, fault)) => {
                self.m.freeze(fault, None);
                return stop(Replay::Raised {
                    check: ReplayCheck::Next,
                    kind: Some(RaisedKind::Core),
                });
            }
            Err(f) => return admission_error(f),
        };
        if kept {
            self.room(None)?;
        }
        // TLC checks the invariants of a successor the constraints prune every time
        let mut t = t;
        let visit = if !kept {
            tr::ReplayVisit::pruned()
        } else {
            let derived = match self.derived_key(State::Built(&t), depth + 1) {
                Ok(key) => key,
                Err(f) => return admission_error(f),
            };
            let norm = derived.state.clone();
            let found = label.name.clone();
            let repeated = match self.evidence.standing(self.m.budget(), succ_seq, &t)? {
                RowStanding::New => None,
                RowStanding::CheckedRepeat => Some(None),
                RowStanding::Repeats(prior) => {
                    let prior_key = self.derived_key(State::Built(&prior), depth + 1)?;
                    require(derived.same_state(State::Built(&t), &prior_key, &prior))?;
                    Some(Some(prior))
                }
            };
            let admitted = match &repeated {
                Some(_) => None,
                None => Some(self.admit(
                    State::Built(&t),
                    derived,
                    Some(i),
                    || Some(label.clone()),
                    depth + 1,
                )?),
            };
            let seen = !matches!(admitted, Some(Admitted::New(_)));
            if !seen {
                self.m.output.regenerated.found(&found);
            }
            let stands = match admitted {
                Some(Admitted::New(id) | Admitted::Seen(id)) => {
                    Some(self.nodes[id as usize].state.clone())
                }
                // nothing but the state itself stands for it where no key merges states
                None if self.perms.is_empty() && self.prog.plan.view.is_none() => Some(t.clone()),
                None => repeated.flatten(),
            };
            self.write_again(s, succ_seq, &label, depth + 1, stands, seen, *queued)?;
            if let Some(norm) = norm {
                t = norm;
            }
            tr::ReplayVisit::admitted(seen)
        };
        if let Some(check) = visit.invariant() {
            match self.invariants(St::Full(&t), depth + 1).map_err(placed)? {
                None => {}
                Some((k, Breach::False)) => match on_false {
                    ReplayFalse::Ends => return stop(Replay::Violated(ViolatedCheck::Invariant)),
                    // `-continue` reports it and goes on, queueing the state
                    ReplayFalse::PassesOver => {
                        let name = self.props.invariants[k].name.clone();
                        let at = match kept {
                            true => At::Seen {
                                parent: i,
                                state: t.clone(),
                                action: label,
                            },
                            false => At::Pruned {
                                parent: Some(i),
                                state: t.clone(),
                                action: Some(label),
                            },
                        };
                        let steps = self.path(&at);
                        let passed = Failure::Invariant(k, at, Breach::False);
                        let step = failure.replayed_step();
                        let (decision, display) = self.recover_repeated(&passed, step)?;
                        let mut trace = self.render(&steps, Head::Violated(&name))?;
                        trace.recovery = Some(decision);
                        self.convert_successor(&passed)?;
                        if let Some(cont) = &mut self.cont {
                            cont.diagnostic(name, trace, display);
                        }
                    }
                },
                Some((_, Breach::Error { raised, message })) => {
                    self.place_non_boolean(raised, message);
                    return stop(Replay::Raised {
                        check,
                        kind: Some(raised.kind()),
                    });
                }
            }
        }
        if let Some((_, breach)) = self.action_properties(s, St::Full(&t), depth)? {
            match breach {
                Breach::False if on_false == ReplayFalse::Ends => {
                    return stop(Replay::Violated(ViolatedCheck::ActionProperty));
                }
                Breach::Error { raised, message } => {
                    self.place_non_boolean(raised, message);
                    return stop(Replay::Raised {
                        check: ReplayCheck::ActionProperty,
                        kind: Some(raised.kind()),
                    });
                }
                Breach::False => {}
            }
        }
        if visit.enqueue() {
            *queued += 1;
        }
        Ok(None)
    }

    /// Places a check whose value is no Boolean outside the expressions of the replay, since
    /// TLC tests the value once its evaluation has returned. An error inside the evaluation
    /// has its place already
    fn place_non_boolean(&self, raised: CheckRaised, message: CheckError) {
        match raised {
            CheckRaised::NotBoolean => self.m.freeze(message, None),
            CheckRaised::Undefined
            | CheckRaised::Method
            | CheckRaised::Tlc
            | CheckRaised::Sourced
            | CheckRaised::Runtime
            | CheckRaised::Module
            | CheckRaised::Overflow
            | CheckRaised::Assert => {}
        }
    }

    /// Writes successor `at` of `from`, by the action `act`, to the dump again, which `state` of
    /// `level` stands for. TLC has queued `queued` states more than the search did
    #[allow(clippy::too_many_arguments)]
    fn write_again(
        &self,
        from: &List<Value>,
        at: u64,
        act: &Label,
        level: u64,
        state: Option<List<Value>>,
        seen: bool,
        queued: u64,
    ) -> R<()> {
        let m = self.m;
        if self.prog.dump.is_none() || (seen && !self.prog.draws_graph()) {
            return Ok(());
        }
        let to = match state {
            Some(state) if !seen => {
                let label = match self.prog.node_alias() {
                    Some(alias) => {
                        let stop = self.stop_counts();
                        let counts = Some(RunningCounts {
                            generated: stop.generated,
                            queue: stop.queue.saturating_add(queued),
                            diameter: stop.diameter,
                        });
                        node_label(m, alias, &state, NodeLabel { level, counts })?
                    }
                    None => None,
                };
                RewrittenTo::New(state, label)
            }
            state => RewrittenTo::Seen(state),
        };
        let (from, act) = (from.clone(), act.clone());
        m.output
            .regenerated
            .write(m, Rewritten::Step { from, at, act, to })
    }

    /// What a false check does to TLC's replay in this search's mode: it ends it, or under
    /// `-continue` is reported and passed over
    fn replay_false(&self) -> ReplayFalse {
        let mode = match self.cont {
            Some(_) => CheckMode::Continue,
            None => CheckMode::Bfs,
        };
        match mode.replay_rule() {
            ReplayRule::Override { on_false } => on_false,
            // both modes replay to place the error
            ReplayRule::Recorded | ReplayRule::Off => ReplayFalse::Ends,
        }
    }
}
