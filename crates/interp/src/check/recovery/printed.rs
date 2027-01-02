//! The functions TLC builds as it prints a trace, before the search or a replay goes on

use crate::action::{Act, diagnostic_action};
use crate::error::{Fault, R};
use crate::eval::Deferral;
use crate::fingerprint::State;
use crate::list::List;
use crate::value::{self, LazyFunId, Value};

use crate::check::failure::Failure;
use crate::check::recovery::Step;
use crate::check::search::Search;
use crate::check::witness::Evidence;

/// A trace as `TLCTrace.printTrace` takes it
pub(super) struct Printed<'a> {
    /// The states up to the one being expanded, or up to the initial state that failed
    path: &'a [Step],
    /// The successor that failed
    successor: Option<List<Value>>,
}

impl<'a> Printed<'a> {
    /// The trace to `failure`, whose states are `path`
    pub(super) fn of(failure: &Failure, path: &'a [Step]) -> Self {
        let (path, successor) = match failure {
            Failure::Deadlock(_) | Failure::Liveness { .. } => (path, None),
            Failure::Next(b) => {
                let values = b
                    .successor
                    .as_ref()
                    .map(|(values, _)| values.iter().cloned());
                let complete = values.and_then(Iterator::collect::<Option<Vec<_>>>);
                (path, complete.map(List::from))
            }
            Failure::Invariant(..)
            | Failure::Property(..)
            | Failure::InitPropertyError { .. }
            | Failure::ActionPropertyError { .. } => match path {
                [before @ .., (violating, ..)] if !before.is_empty() => {
                    (before, Some(violating.clone()))
                }
                initial => (initial, None),
            },
        };
        Printed { path, successor }
    }
}

impl<E: Evidence> Search<'_, '_, E> {
    /// Converts what TLC converts as it prints the states of `printed` it expanded, before it
    /// looks for the action into the last. It prints an initial state as the search holds it,
    /// and any other as it computed it again, which then shares only the functions startup
    /// keeps. Depth-first search prints every state as it holds it. An ALIAS is printed in the
    /// state's place, and its own row converts what it shows
    pub(super) fn convert_path(&self, printed: &Printed<'_>) -> R<()> {
        let states = || printed.path.iter().map(|(state, ..)| state);
        let unbuilt: Vec<LazyFunId> = states().flat_map(|state| self.unbuilt(state)).collect();
        let deepens = self.prog.dfid.is_some();
        let prints_alias = self.prog.plan.alias.is_some() || self.prog.view_trace.is_some();
        if unbuilt.is_empty() || (prints_alias && !deepens) {
            return Ok(());
        }
        if printed.path.len() == 1 || deepens {
            return states().try_for_each(|state| self.convert_state(state));
        }
        let kept = self.m.startup_functions();
        let shared = unbuilt.into_iter().filter(|id| kept.contains(id));
        self.convert_functions(shared.collect())
    }

    /// Converts what TLC converts as it finds the action into the successor `failure` names and
    /// prints that state, once [`Self::recover`] printed the states before it
    pub(in crate::check) fn convert_successor(&self, failure: &Failure) -> R<()> {
        let path = self.failed_path(failure);
        let printed = Printed::of(failure, &path);
        let (Some((parent, ..)), Some(successor)) = (printed.path.last(), &printed.successor)
        else {
            return Ok(());
        };
        if self.prog.dfid.is_none() && !self.unbuilt(parent).is_empty() {
            self.match_successor(parent, successor)?;
        }
        self.convert_state(successor)
    }

    fn convert_functions(&self, functions: Vec<LazyFunId>) -> R<()> {
        for id in functions {
            self.m.convert_printed(id)?;
        }
        Ok(())
    }

    fn unbuilt(&self, state: &List<Value>) -> Vec<LazyFunId> {
        let functions = self.m.unbuilt_functions(State::Built(state));
        functions.into_iter().map(|(_, id)| id).collect()
    }

    fn convert_state(&self, state: &List<Value>) -> R<()> {
        self.convert_functions(self.unbuilt(state))?;
        // a function built already can still hold one that is not
        state
            .iter()
            .try_for_each(|v| v.convert_shown(self.m.budget()).map(drop))
    }

    /// Compares `successor` with each state `parent` leads to until one is equal, as
    /// `Tool.getState` does to find the action between them, all of an action's states built
    /// before any is compared. Comparing two functions converts both, and `parent` shares
    /// those an action leaves as they were
    fn match_successor(&self, parent: &List<Value>, successor: &List<Value>) -> R<()> {
        let unrepeated = || {
            Fault::unsupported(
                "printing a trace whose last step does not repeat beside a stored function",
            )
        };
        let m = self.m;
        let _deferred = m.defer(Deferral::Verification);
        let actions = m.next_actions().map_err(|_| unrepeated())?;
        let mut next = vec![None; self.prog.hir.vars.len()];
        for index in 0..actions.len() {
            let mut states = Vec::new();
            let mut collect = |vars: &[Option<Value>], _: &Act| {
                states.push(vars.to_vec());
                Ok(true)
            };
            let built = diagnostic_action(m, parent, &mut next, index, &mut collect);
            next.fill(None);
            built.map_err(|f| match f.fault.is_refusal() {
                true => f.fault,
                false => unrepeated(),
            })?;
            for state in &states {
                if self.held_equals(successor, state)? {
                    return Ok(());
                }
            }
        }
        Err(unrepeated())
    }

    /// `TLCStateMut.equals`, which stops at the first variable that differs. `Tool.getState`
    /// passes over a state whose values do not compare
    fn held_equals(&self, held: &List<Value>, state: &[Option<Value>]) -> R<bool> {
        for &var in &self.prog.state_order {
            let Some(value) = &state[var] else {
                return Ok(false);
            };
            match value::eq(&held[var], value, self.m.budget()) {
                Ok(true) => {}
                Ok(false) => return Ok(false),
                Err(f) if f.is_tlc_error() => return Ok(false),
                Err(f) => return Err(f),
            }
        }
        Ok(true)
    }
}
