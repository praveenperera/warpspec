//! Walks that may be given up, and what undoing one restores

use std::cell::Cell;
use std::rc::Rc;

use warpspec_sema::hir::ExprId;
use warpspec_sema::startup::StartupRegister;

use super::super::analysis::ShapeId;
use super::super::core_ir::{Mark, TempId};
use super::outcome::Halt;
use super::{InitExpansion, R, RegisterValue, Spec, env};

/// Nested walks append to the same log so an outer rollback includes their changes.
#[derive(Default)]
pub(super) struct Changes {
    pub(super) arguments: Vec<env::ArgumentChange>,
    pub(super) built: Vec<Rc<Cell<bool>>>,
    pub(super) registers: Vec<(StartupRegister, Option<RegisterValue>)>,
    pub(super) held: Vec<(TempId, Option<ShapeId>)>,
    pub(super) narrowed: Vec<TempId>,
    pub(super) fingerprinted: Vec<TempId>,
    pub(super) branches: Vec<ExprId>,
    pub(super) unjoined: Vec<ExprId>,
}

#[must_use]
pub(super) struct SpecMark {
    core: Mark,
    outer: Option<usize>,
    built: usize,
    registers: usize,
    held: usize,
    narrowed: usize,
    fingerprinted: usize,
    branches: usize,
    unjoined: usize,
    joined: u32,
    overflows: usize,
    init_reads: bool,
    init_expansion: InitExpansion,
    primed: Option<env::ReadMark>,
}

/// A proof describes a walk that will run separately. A folded result
/// replaces the walk, so its argument reads still count. A kept walk is the evaluation itself
pub(super) enum Trial<T> {
    Proof(T),
    Folded(T),
    Kept(T),
}

impl<'a> Spec<'a> {
    /// Inspect a walk without performing its reads on the current path
    pub(super) fn trial<T>(&mut self, f: impl FnOnce(&mut Self) -> R<T>) -> R<T> {
        self.probe(|s| f(s).map(Trial::Proof))
    }

    /// Only a successful fold replaces the original evaluation
    pub(super) fn try_fold<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> R<Option<T>>,
    ) -> R<Option<T>> {
        self.probe(|s| match f(s)? {
            Some(value) => Ok(Trial::Folded(Some(value))),
            None => Ok(Trial::Proof(None)),
        })
    }

    pub(super) fn probe<T>(&mut self, f: impl FnOnce(&mut Self) -> R<Trial<T>>) -> R<T> {
        let mark = self.mark();
        let (names, levels, entries) = (self.names.len(), self.levels.len(), self.entries);
        self.open();
        let r = f(self);
        if !matches!(r, Ok(Trial::Kept(_))) {
            self.names.truncate(names);
            self.levels.truncate(levels);
            self.entries = entries;
        }
        match r {
            Ok(Trial::Folded(value)) => {
                self.discard_code(mark);
                Ok(value)
            }
            Ok(Trial::Proof(value)) => {
                self.forget(mark);
                Ok(value)
            }
            Ok(Trial::Kept(value)) => {
                self.keep(mark);
                self.merge_scope();
                Ok(value)
            }
            Err(h) => {
                self.forget(mark);
                Err(h)
            }
        }
    }

    /// What `f` gives, none where it declines, with its code taken back so that the caller can do
    /// the same another way. A caller that has none runs `f` again: what TLC checks before the
    /// point that declines must still come before it
    pub(super) fn or_declined<T>(&mut self, f: impl Fn(&mut Self) -> R<T>) -> R<Option<T>> {
        match self.probe(|s| f(s).map(Trial::Kept)) {
            Ok(v) => Ok(Some(v)),
            Err(Halt::Decline(_)) => Ok(None),
            // the trial took its fault sites back with it
            Err(Halt::Fails(_)) => f(self).map(Some),
            Err(h @ Halt::Halted(_)) => Err(h),
        }
    }

    /// Runs `f` on the current path, and takes back what it did where `undo` says so
    pub(super) fn attempt_unless<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> R<T>,
        undo: impl FnOnce(&mut Self, &R<T>) -> bool,
    ) -> Option<R<T>> {
        let (names, levels, entries) = (self.names.len(), self.levels.len(), self.entries);
        let mark = self.mark();
        self.open();
        let value = f(self);
        if undo(self, &value) {
            self.names.truncate(names);
            self.levels.truncate(levels);
            self.entries = entries;
            self.forget(mark);
            return None;
        }
        self.merge_scope();
        self.keep(mark);
        Some(value)
    }

    /// Keep a shared Init body only if it can run for every member. Charge the
    /// selected code to the model and never refund the separate trial allowance
    pub(super) fn init_trial<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> R<Option<T>>,
    ) -> R<Option<T>> {
        if self.init_trials.work.charge(1).is_err() {
            return Ok(None);
        }
        let outer = std::mem::replace(&mut self.init_trials.active, true);
        let mark = self.mark();
        let saved = (self.budget, self.unrolled);
        let result = f(self);
        self.init_trials.active = outer;
        if let Ok(Some(body)) = result {
            self.keep(mark);
            return Ok(Some(body));
        }
        self.forget(mark);
        (self.budget, self.unrolled) = saved;
        match result {
            Err(h @ Halt::Halted(_)) => Err(h),
            _ => Ok(None),
        }
    }

    pub(super) fn mark(&mut self) -> SpecMark {
        let outer = self.changes.as_ref().map(|log| log.arguments.len());
        let log = self.changes.get_or_insert_default();
        SpecMark {
            core: self.b.mark(),
            outer,
            built: log.built.len(),
            registers: log.registers.len(),
            held: log.held.len(),
            narrowed: log.narrowed.len(),
            fingerprinted: log.fingerprinted.len(),
            branches: log.branches.len(),
            unjoined: log.unjoined.len(),
            joined: self.joined,
            overflows: self.overflows.len(),
            init_reads: self.init_reads,
            init_expansion: self.init_expansion,
            primed: self.primed_reads.last().map(env::PrimedReads::mark),
        }
    }

    /// Keep the changes visible to any enclosing trial
    pub(super) fn keep(&mut self, mark: SpecMark) {
        if mark.outer.is_none() {
            self.changes = None;
        }
    }

    /// The folded value survives, but none of its temporaries can dominate later uses
    pub(super) fn discard_code(&mut self, mark: SpecMark) {
        self.b.rewind(mark.core);
        self.joined = mark.joined;
        self.overflows.truncate(mark.overflows);
        self.init_expansion = mark.init_expansion;
        let log = self.changes.as_mut().expect("active mark");
        for (key, previous) in log.registers.drain(mark.registers..).rev() {
            let regs = self.regs.as_mut().expect("Init register write");
            if let Some(value) = previous {
                regs.insert(key, value);
            } else {
                regs.remove(&key);
            }
        }
        for (t, previous) in log.held.drain(mark.held..).rev() {
            if let Some(shape) = previous {
                self.held.insert(t, shape);
            } else {
                self.held.remove(&t);
            }
        }
        for t in log.narrowed.drain(mark.narrowed..) {
            self.narrowed.remove(&t);
        }
        for t in log.fingerprinted.drain(mark.fingerprinted..) {
            self.fingerprinted.remove(&t);
        }
        for id in log.branches.drain(mark.branches..) {
            self.branching.remove(&id);
        }
        for id in log.unjoined.drain(mark.unjoined..) {
            self.unjoined.remove(&id);
        }
        self.keep(mark);
    }

    /// Undo the discarded walk, including reads through aliases in enclosing scopes
    pub(super) fn forget(&mut self, mark: SpecMark) {
        self.init_reads = mark.init_reads;
        if let Some(reads) = mark.primed {
            self.primed_reads
                .last_mut()
                .expect("active recorder")
                .rewind(reads);
        }
        let log = self.changes.as_mut().expect("active mark");
        for change in log.arguments.drain(mark.outer.unwrap_or(0)..).rev() {
            change.undo();
        }
        for set in log.built.drain(mark.built..) {
            set.set(false);
        }
        self.discard_code(mark);
    }
}

#[cfg(test)]
mod tests {
    use crate::pipeline::analysis;
    use crate::pipeline::control::{self, Polling};
    use crate::pipeline::core_ir::Action;
    use crate::pipeline::specialize::{Halt, InitExpansion, Mode, Spec, St};
    use crate::pipeline::{CompileOptions, CompileRequest, CompileTarget, EffectGrant, schema};
    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};
    use warpspec_sema::startup::StartupRegister;
    use warpspec_value::canon::Node;

    #[test]
    fn a_discarded_outer_trial_undoes_inner_register_reads_and_writes() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("NestedWrites.tla");
        let cfg = path.with_extension("cfg");
        std::fs::write(
            &path,
            r"---- MODULE NestedWrites ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(1, 0)
Init == TLCSet(1, 1) /\ TLCSet(2, TLCGet(1)) /\ x = TLCGet(2)
Next == UNCHANGED x
Inv == x = 1
====",
        )
        .unwrap();
        std::fs::write(
            &cfg,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap();
        let snapshot = startup(
            &path,
            &cfg,
            RunConfig::recorded(Options::default(), Limits::default()),
            |outcome| match outcome {
                StartupOutcome::Ready(ready) => Ok(ready.snapshot().unwrap().clone()),
                StartupOutcome::Settled(_) => panic!("expected a search"),
            },
        )
        .unwrap();
        for grant in [EffectGrant::Runtime, EffectGrant::Denied] {
            let input = snapshot
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(grant)))
                .unwrap();
            let layout =
                schema::infer_schema(analysis::analyze(&input, CompileOptions::default()).unwrap())
                    .unwrap();
            let polls = control::PollState::default();
            let control = Polling::new(&control::Unbounded, &polls);
            let facts = layout.program();
            let mut s = Spec::new(facts, layout.plan(), InitExpansion::Standard, control);
            s.regs = Some(input.startup.registers.iter().cloned().collect());
            let before = s.regs.clone();
            let st = St::new(Mode::Init, vec![None]);
            if grant == EffectGrant::Denied {
                assert!(matches!(
                    s.action_root(facts.search.init, &None, st),
                    Err(Halt::Decline(_))
                ));
            } else {
                let result = s
                    .init_trial(|s| {
                        let kept = s.init_trial(|s| {
                            s.action_root(facts.search.init, &None, st).map(Some)
                        })?;
                        assert!(kept.is_some() && s.init_reads);
                        let regs = s.regs.as_ref().unwrap();
                        for index in [1, 2] {
                            let value = regs[&StartupRegister::Index(index)].as_ref().unwrap();
                            assert!(matches!(value.node(), Node::Int(1)));
                        }
                        Ok(None::<Action>)
                    })
                    .unwrap();
                assert!(result.is_none());
            }
            assert_eq!(s.regs, before);
            assert!(!s.init_reads);
        }
    }
}
