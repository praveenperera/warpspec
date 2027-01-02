//! The states TLC generates again outside its search, which its coverage counts beside the
//! search's own: stepping its liveness graph over a state it expanded, rebuilding a
//! counterexample from fingerprints and replaying an error to place it
//!
//! TLC counts in `Tool.getInitStates` and `Tool.getNextStates`, so every call counts whoever
//! makes it. Init counts each state as it gives it, and beside them each candidate it rejects:
//! one whose variables all have a value where a conjunct left to take is false. An action counts
//! its successors once it has built them all, those a CONSTRAINT would prune included, and none
//! where building them raises

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;

use crate::action::{Act, Label};
use crate::error::R;
use crate::eval::Machine;
use crate::list::List;
use crate::memory::BudgetedVec;
use crate::value::Value;

/// How many states a run generated again, by what gave them
#[derive(Default)]
pub(crate) struct Regenerated {
    init: Cell<u64>,
    rejected: Cell<u64>,
    /// A walk of Init under way is one TLC makes too, for a run that reports its coverage
    counts_rejected: Cell<bool>,
    actions: RefCell<HashMap<Rc<str>, Again>>,
    /// What TLC's liveness steps over orbits gave, as the graph of orbits counts them
    recorded: RefCell<HashMap<Rc<str>, Again>>,
    /// The same as the walk by number counts them, which stands in for a graph that gave up
    numbered: RefCell<HashMap<Rc<str>, Again>>,
    /// Whose steps over orbits are under way
    orbits: Cell<Option<OrbitWalk>>,
    gave_up: Cell<bool>,
    written: RefCell<BudgetedVec<Rewritten>>,
}

/// Who walks TLC's liveness graph of the orbits a SYMMETRY keeps
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OrbitWalk {
    /// The graph that evaluates each step, which may give up
    Recorded,
    /// The walk over the numbers of the states that stand for the orbits
    Numbered,
}

/// What the replay of the error a search stopped at writes to the state dump again, which comes
/// after all the search wrote
pub(crate) enum Rewritten {
    /// Every step the search took from the state it stopped at
    Row,
    /// Successor `at` of the state `from`, by the action `act`, which went `to`
    Step {
        from: List<Value>,
        at: u64,
        act: Label,
        to: RewrittenTo,
    },
}

/// Where a step written again went
pub(crate) enum RewrittenTo {
    /// A state no search had found, with the label the ALIAS gives its node
    New(List<Value>, Option<String>),
    /// A state found before, `None` where only the search's own step there names the one that
    /// stands for it
    Seen(Option<List<Value>>),
}

/// What one action counts again
#[derive(Clone, Copy, Default)]
pub(crate) struct Again {
    pub(crate) generated: u64,
    /// States no search had found, which only the replay of an error meets
    pub(crate) distinct: u64,
}

impl Regenerated {
    /// Init gave one more state again
    pub(crate) fn initial(&self) {
        self.init.set(self.init.get().saturating_add(1));
    }

    /// Makes a walk of Init TLC makes too, its first one included, counting what it rejects
    /// where the run `reports` its coverage
    pub(crate) fn of_init<T>(&self, reports: bool, walk: impl FnOnce() -> T) -> T {
        let was = self.counts_rejected.replace(reports);
        let out = walk();
        self.counts_rejected.set(was);
        out
    }

    /// Init rejected a candidate whose variables all have a value
    pub(crate) fn reject(&self) {
        if self.counts_rejected.get() {
            self.rejected.set(self.rejected.get().saturating_add(1));
        }
    }

    /// The action `name` gave `n` successors again
    pub(crate) fn successors(&self, name: &Rc<str>, n: u64) {
        if n > 0 {
            self.of(name, |a| a.generated = a.generated.saturating_add(n));
        }
    }

    /// One of them is a state the search had not found
    pub(crate) fn found(&self, name: &Rc<str>) {
        self.of(name, |a| a.distinct = a.distinct.saturating_add(1));
    }

    /// Counts what `walk` generates again for TLC's liveness steps over orbits
    pub(crate) fn of_orbits<T>(&self, by: OrbitWalk, walk: impl FnOnce() -> T) -> T {
        let was = self.orbits.replace(Some(by));
        let out = walk();
        self.orbits.set(was);
        out
    }

    /// The graph of orbits gave up, so the walk by number counts all its steps
    pub(crate) fn recorded_gave_up(&self) {
        self.gave_up.set(true);
    }

    /// TLC writes `again` to the dump it has open
    pub(crate) fn write(&self, m: &Machine<'_>, again: Rewritten) -> R<()> {
        let mut written = self.written.borrow_mut();
        written.push(again, Some(&m.limits.memory), || {
            "the steps a dump writes again".into()
        })
    }

    pub(crate) fn take_written(&self) -> BudgetedVec<Rewritten> {
        self.written.take()
    }

    fn of(&self, name: &Rc<str>, add: impl FnOnce(&mut Again)) {
        let mut actions = match self.orbits.get() {
            None => self.actions.borrow_mut(),
            Some(OrbitWalk::Recorded) => self.recorded.borrow_mut(),
            Some(OrbitWalk::Numbered) => self.numbered.borrow_mut(),
        };
        match actions.get_mut(name) {
            Some(again) => add(again),
            None => add(actions.entry(name.clone()).or_default()),
        }
    }

    /// How many states Init gave again
    pub(crate) fn init(&self) -> u64 {
        self.init.get()
    }

    /// How many candidates every walk of Init rejected, the search's own among them
    pub(crate) fn rejected(&self) -> u64 {
        self.rejected.get()
    }

    pub(crate) fn take_actions(&self) -> HashMap<Rc<str>, Again> {
        let (recorded, numbered) = (self.recorded.take(), self.numbered.take());
        let steps = match self.gave_up.replace(false) {
            true => numbered,
            false => recorded,
        };
        for (name, again) in steps {
            self.of(&name, |a| {
                a.generated = a.generated.saturating_add(again.generated);
                a.distinct = a.distinct.saturating_add(again.distinct);
            });
        }
        self.actions.take()
    }
}

/// The successors of one state as a walk builds them again, action by action
pub(crate) struct Rebuilt<'m, 'p> {
    m: &'m Machine<'p>,
    counted: bool,
    /// The action under way, by its split, and how many successors it has given
    run: Option<(u64, Rc<str>, u64)>,
}

impl<'m, 'p> Rebuilt<'m, 'p> {
    /// A walk TLC makes too where `counted`, and else one of this checker's own
    pub(crate) fn new(m: &'m Machine<'p>, counted: bool) -> Self {
        Self {
            m,
            counted,
            run: None,
        }
    }

    /// `act` gave one more successor: how many it has given
    pub(crate) fn next(&mut self, act: &Act) -> u64 {
        if let Some((split, _, n)) = &mut self.run
            && *split == act.split()
        {
            *n += 1;
            return *n;
        }
        self.ended();
        self.run = Some((act.split(), act.name.clone(), 1));
        1
    }

    /// The action under way gave all its successors
    pub(crate) fn ended(&mut self) {
        if let Some((_, name, n)) = self.run.take()
            && self.counted
        {
            self.m.output.regenerated.successors(&name, n);
        }
    }

    /// Building the successors of action `split` raised, so TLC counts none of its own
    pub(crate) fn raised(&mut self, split: Option<u64>) {
        let raised = |s: u64| split.is_none_or(|split| split == s);
        if self.run.as_ref().is_some_and(|(s, ..)| raised(*s)) {
            self.run = None;
        }
        self.ended();
    }
}

/// How many successors each action gave each state the search expanded, in the order it expanded
/// them: what TLC counts where it expands one again
#[derive(Default)]
pub(crate) struct ActionRows {
    starts: BudgetedVec<usize>,
    counts: BudgetedVec<(u32, u32)>,
}

impl ActionRows {
    /// The search expands its next state
    pub(crate) fn begin(&mut self, m: &Machine<'_>) -> R<()> {
        let at = self.counts.len();
        self.starts
            .push(at, Some(&m.limits.memory), || "coverage by state".into())
    }

    /// `action` gave that state one more successor
    pub(crate) fn step(&mut self, m: &Machine<'_>, action: u32) -> R<()> {
        let start = (self.starts.as_slice().last().copied()).unwrap_or(0);
        if let Some((last, n)) = self.counts.as_mut_slice()[start..].last_mut()
            && *last == action
            && *n < u32::MAX
        {
            *n += 1;
            return Ok(());
        }
        self.counts.push((action, 1), Some(&m.limits.memory), || {
            "coverage by state".into()
        })
    }

    /// TLC expands state `state` again and generates every successor it has
    pub(crate) fn again(&self, m: &Machine<'_>, state: u32) {
        let (starts, state) = (self.starts.as_slice(), state as usize);
        let Some(&start) = starts.get(state) else {
            return;
        };
        let end = starts.get(state + 1).copied().unwrap_or(self.counts.len());
        let actions = m.actions.get().map_or(&[][..], |a| a);
        for &(action, n) in &self.counts.as_slice()[start..end] {
            let name = &actions[action as usize].act.name;
            m.output.regenerated.successors(name, u64::from(n));
        }
    }
}
