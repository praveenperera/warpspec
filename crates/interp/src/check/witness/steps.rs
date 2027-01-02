//! What TLC's liveness steps generate again of a claimed search, counted from the log of the
//! search's own steps

use std::collections::{HashMap, HashSet};

use warpspec_abi::wire::graph::{Entry, GraphLog, InvalidGraph, Unread};

use crate::action::{Sink, Succ, action_states, enumerate_init};
use crate::check::Permutations;
use crate::check::judge::{Checks, InModel};
use crate::early::Known;
use crate::error::{Fault, R};
use crate::eval::{Machine, St, Stage};
use crate::fingerprint::{State, state_key};
use crate::list::List;
use crate::live::{NumberedWalk, Plan, Regenerated, RowEnd};
use crate::regenerated::ActionRows;
use crate::value::Value;
use warpspec_sema::hir::Expr;

/// What TLC's liveness step met on the last state a claimed search expanded
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LastStep {
    /// Every successor of the state
    Whole,
    /// Every successor, where an atom raised
    Raised,
    /// The successors before the failure the search stopped at, where an atom `raised` or not
    Stopped { raised: bool },
    /// The search stopped there and the claim has no step of TLC's
    Unknown,
}

/// The log of a claimed search with what reads its states
pub(super) struct Logged<'a> {
    pub(super) log: &'a GraphLog,
    pub(super) words: usize,
    pub(super) decode: &'a dyn Fn(&[u64]) -> R<Vec<Value>>,
}

impl Logged<'_> {
    fn each(&self, m: &Machine<'_>, mut f: impl FnMut(Entry<'_>) -> R<()>) -> R<()> {
        let actions = m.actions.get().map_or(0, Vec::len);
        let read = self.log.read(self.words, actions, |entry| {
            m.budget().tick()?;
            f(entry)
        });
        read.map(|_| ()).map_err(|e| match e {
            Unread::Invalid(InvalidGraph(why)) => missing(why),
            Unread::Reader(fault) => fault,
        })
    }

    /// Reads the states in the order the search found them
    fn states(&self, m: &Machine<'_>, mut f: impl FnMut(u32, &[u64]) -> R<()>) -> R<()> {
        let mut id = 0;
        self.each(m, |entry| {
            if let Entry::Root(state) | Entry::New { state, .. } = entry {
                f(id, state.ok_or_else(|| missing("no states"))?)?;
                id += 1;
            }
            Ok(())
        })
    }

    /// The states numbered `ids`
    pub(super) fn numbered(&self, m: &Machine<'_>, ids: &[u32]) -> R<Vec<List<Value>>> {
        let wanted: HashSet<u32> = ids.iter().copied().collect();
        let mut found = HashMap::with_capacity(wanted.len());
        self.states(m, |id, words| {
            if wanted.contains(&id) {
                found.insert(id, List::from((self.decode)(words)?));
            }
            Ok(())
        })?;
        let state = |id| {
            let state: Option<&List<Value>> = found.get(id);
            state.cloned().ok_or_else(|| missing("no such state"))
        };
        ids.iter().map(state).collect()
    }
}

fn missing(why: &str) -> Fault {
    Fault::Internal(format!("the log of a state graph has {why}"))
}

/// Counts what TLC's liveness steps for `plan` generate again after the search of `logged`,
/// whose last one is as `last` says. The search has given the verdict already, so what
/// evaluating the steps would print or write is dropped
pub(super) fn count<'p>(
    m: &Machine<'p>,
    plan: &Plan<'p>,
    perms: &Permutations,
    logged: &Logged<'_>,
    last: LastStep,
) -> R<()> {
    let Some(walk) = NumberedWalk::of(plan) else {
        return Ok(());
    };
    let mut steps = Steps {
        m,
        plan,
        walk,
        counts: ActionRows::default(),
        found: 0,
        expanded: 0,
        level: 0,
        level_end: 0,
        row: Row::Ended,
    };
    m.recounting(|| {
        m.in_stage(Stage::Search, || {
            logged.each(m, |entry| steps.take(entry, logged.decode))?;
            steps.close(perms, logged, last)
        })
    })
}

/// Counts the candidates Init rejects, which a claimed search leaves out of its totals
pub(super) fn rejected<'p>(m: &Machine<'p>, init: &'p Expr) -> R<()> {
    let mut next = vec![None; m.prog.hir.vars.len()];
    let mut emit = |_: Succ<'_>, _: &crate::action::Act, _: &Known| -> R<bool> {
        m.budget().tick()?;
        Ok(true)
    };
    let mut sink = Sink::new(&mut emit);
    let walk = || enumerate_init(m, init, &mut next, &mut sink, None);
    m.recounting(|| {
        m.in_stage(Stage::Init, || {
            m.with_levels(0, None, || m.output.regenerated.of_init(true, walk))
        })
    })
    .map_err(|f| f.fault)
}

/// Where the reader stands in a state's expansion
#[derive(Clone, Copy, PartialEq, Eq)]
enum Row {
    Open,
    /// At its end, whose liveness step waits until the log shows whether it is the last one
    Closing,
    Ended,
}

struct Steps<'m, 'p> {
    m: &'m Machine<'p>,
    plan: &'m Plan<'p>,
    walk: NumberedWalk,
    counts: ActionRows,
    found: u32,
    expanded: u32,
    /// The level of the state being expanded, and how many states there are through that level
    level: u64,
    level_end: u32,
    row: Row,
}

impl Steps<'_, '_> {
    fn take(&mut self, entry: Entry<'_>, decode: &dyn Fn(&[u64]) -> R<Vec<Value>>) -> R<()> {
        let (m, plan) = (self.m, self.plan);
        if let Entry::Root(state) = entry {
            let state = decode(state.ok_or_else(|| missing("no states"))?)?;
            self.found += 1;
            return self.walk.state(m, plan, &state, 1, true);
        }
        if self.row == Row::Closing {
            self.walk
                .expanded(m, plan, &self.counts, RowEnd::default())?;
        }
        if self.row != Row::Open {
            if self.expanded == self.level_end {
                self.level_end = self.found;
                self.level += 1;
            }
            self.expanded += 1;
            self.counts.begin(m)?;
            self.row = Row::Open;
        }
        let (action, to) = match entry {
            Entry::Root(_) => return Ok(()),
            Entry::New { action, state } => {
                let state = decode(state.ok_or_else(|| missing("no states"))?)?;
                self.walk.state(m, plan, &state, self.level + 1, false)?;
                self.found += 1;
                (action, Some(self.found - 1))
            }
            Entry::Seen { action, discovery } => {
                let to = discovery.and_then(|to| u32::try_from(to).ok());
                (action, Some(to.ok_or_else(|| missing("no targets"))?))
            }
            Entry::Pruned { action } => (action, None),
            Entry::End(_) => {
                self.row = Row::Closing;
                return Ok(());
            }
        };
        self.walk.step(to);
        self.counts.step(m, action as u32)
    }

    /// Takes TLC's step on the last state the search expanded
    fn close(mut self, perms: &Permutations, logged: &Logged<'_>, last: LastStep) -> R<()> {
        if self.row != Row::Closing {
            return Ok(());
        }
        let (m, level) = (self.m, self.level);
        let from = self.expanded - 1;
        let again = || regenerated(m, perms, logged, from, level);
        let read = |ids: &[u32]| logged.numbered(m, ids);
        let (stopped, raised) = match last {
            LastStep::Whole => (false, false),
            LastStep::Raised => (false, true),
            LastStep::Stopped { raised } => (true, raised),
            LastStep::Unknown => return Ok(()),
        };
        let end = RowEnd {
            stopped: stopped.then_some(&again),
            raised: raised.then_some(&read),
        };
        let _level = m.at_level(level);
        self.walk.expanded(m, self.plan, &self.counts, end)
    }
}

/// The whole expansion of the state numbered `from`, which the search stopped in: how many
/// successors each action gives and which states of the search they are. One that the search
/// never reached has no step of its own, so TLC generates nothing from it
fn regenerated(
    m: &Machine<'_>,
    perms: &Permutations,
    logged: &Logged<'_>,
    from: u32,
    level: u64,
) -> R<Regenerated> {
    let state = logged.numbered(m, &[from])?;
    let state = state.first().ok_or_else(|| missing("no such state"))?;
    if m.prog.uses_random_search {
        m.seed_state_rng(state);
    }
    let actions = m.actions.get().map_or(0, Vec::len);
    let mut buf = vec![None; m.prog.hir.vars.len()];
    let (mut counts, mut kept) = (Vec::new(), Vec::new());
    let mut raised = false;
    let error = |fault: Fault| match fault.is_tlc_error() {
        true => Ok(()),
        false => Err(fault),
    };
    'next: for action in 0..actions {
        let mut successors = Vec::new();
        let mut emit = |t: Succ<'_>, _: &crate::action::Act, _: &Known| -> R<bool> {
            successors.push(t.to_list());
            Ok(true)
        };
        buf.fill(None);
        if let Err(f) = action_states(m, state, &mut buf, action, &mut Sink::new(&mut emit)) {
            error(f.fault)?;
            raised = true;
            break;
        }
        counts.push((action, successors.len() as u64));
        for t in successors {
            let st = St::Full(&t);
            match m.judge(Some(state), st, level + 1, &Known::NONE, Checks::All) {
                Ok(InModel::Kept) => kept.push(t),
                Ok(InModel::Pruned) => {}
                Ok(InModel::NotBoolean(..)) => {
                    raised = true;
                    break 'next;
                }
                Err((_, fault)) => {
                    error(fault)?;
                    raised = true;
                    break 'next;
                }
            }
        }
    }
    let mut targets: Vec<u32> = (reached(m, perms, logged, &kept, level + 1)?.into_iter())
        .flatten()
        .collect();
    targets.sort_unstable();
    targets.dedup();
    Ok(Regenerated {
        counts,
        targets,
        raised,
    })
}

/// The state of the search each of `successors`, at `level`, is, none for one it never found
pub(super) fn reached(
    m: &Machine<'_>,
    perms: &Permutations,
    logged: &Logged<'_>,
    successors: &[List<Value>],
    level: u64,
) -> R<Vec<Option<u32>>> {
    let wanted = successors
        .iter()
        .map(|t| {
            let key = state_key(m, m.prog, perms, State::Built(t), level)?;
            Ok((key.hash(State::Built(t)), key, t))
        })
        .collect::<R<Vec<_>>>()?;
    let mut found = vec![None; wanted.len()];
    if wanted.is_empty() {
        return Ok(found);
    }
    logged.states(m, |id, words| {
        let state = List::from((logged.decode)(words)?);
        let key = state_key(m, m.prog, perms, State::Built(&state), level)?;
        let hash = key.hash(State::Built(&state));
        for ((h, k, t), found) in wanted.iter().zip(&mut found) {
            if *h == hash && k.same_state(State::Built(t), &key, &state) {
                *found = Some(id);
            }
        }
        Ok(())
    })?;
    Ok(found)
}
