//! What the machine is computing: TLC's stage, its queue and the evaluation's context

use std::cell::Cell;

use crate::error::R;
use crate::eval::Machine;
use crate::value::{Atom, Value};

#[derive(Clone, Copy, Debug)]
pub(super) struct StartupEnd {
    pub(super) prints: usize,
    pub(super) interned: usize,
}

/// The current stage and the inputs available at the end of startup
/// Only [`Machine::enter_stage`] moves it, so wherever startup ends the boundary is kept
#[derive(Debug, Default)]
pub(crate) struct StageCell {
    pub(super) now: Cell<Stage>,
    pub(super) startup_end: Cell<Option<StartupEnd>>,
}

impl StageCell {
    pub(crate) fn get(&self) -> Stage {
        self.now.get()
    }
}

/// Whether the BFS checker can accept another dequeue
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Queue {
    Absent,
    Running,
    Finished,
}

/// What TLC is computing
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Stage {
    /// Sequential BFS enumeration including inline state checks, outside replay
    Ordered,
    /// The constant definitions, constant checks and ASSUMEs, each evaluated once
    #[default]
    Startup,
    /// Computing initial states from Init
    Init,
    /// Exploring successor states from Next
    Search,
}

impl<'p> Machine<'p> {
    /// Moves evaluation to `stage`. The first move out of startup marks how many prints
    /// startup made, which TLC prints whatever the check that follows gives
    pub(crate) fn enter_stage(&self, stage: Stage) {
        let cell = &self.stage;
        if cell.now.get() == Stage::Startup
            && stage != Stage::Startup
            && cell.startup_end.get().is_none()
        {
            cell.startup_end.set(Some(StartupEnd {
                prints: self.prints.borrow().len(),
                interned: self.prog.interner.ranked(),
            }));
        }
        cell.now.set(stage);
    }

    /// How many of the prints made so far startup made: all of them while evaluation has
    /// not left it
    pub(crate) fn startup_prints(&self) -> usize {
        let made = self.prints.borrow().len();
        self.stage
            .startup_end
            .get()
            .map_or(made, |end| end.prints.min(made))
    }

    /// Runs `f` in `context`, then puts back the context it replaced
    pub(crate) fn in_context<T>(
        &self,
        context: crate::execution::Context,
        f: impl FnOnce() -> T,
    ) -> T {
        let was = self.context.replace(context);
        let out = f();
        *self.context.borrow_mut() = was;
        out
    }

    /// The context of the evaluation in progress
    pub(crate) fn context(&self) -> std::cell::Ref<'_, crate::execution::Context> {
        self.context.borrow()
    }

    /// The 0-based index of model value `name` in TLC's model value table
    pub(crate) fn model_index(&self, name: &str) -> usize {
        if let Some(pos) = self.prog.model_order.iter().position(|m| m == name) {
            return pos;
        }
        let made = self.made_models_order.borrow();
        if let Some(pos) = made.iter().position(|m| m == name) {
            return self.prog.model_order.len() + pos;
        }
        drop(made);
        let mut made = self.made_models_order.borrow_mut();
        let idx = self.prog.model_order.len() + made.len();
        made.push(name.to_string());
        idx
    }

    /// All known model value names in 0-based TLC model index order
    pub(crate) fn all_models(&self) -> Vec<String> {
        let mut all = self.prog.model_order.clone();
        all.extend(self.made_models_order.borrow().iter().cloned());
        all
    }

    /// Builds a state record `[v1 |-> s[0], ...]` for `TLCExt!Trace`, unnormalized in the
    /// variables' order as TLC's `RecordValue(TLCState)` builds it
    pub(crate) fn state_record(&self, vals: &[Value]) -> R<Value> {
        crate::render::check_width(self.prog, vals.len())?;
        let i = &self.prog.interner;
        let fields: Vec<(Atom, Value)> = self
            .prog
            .hir
            .vars
            .iter()
            .zip(vals)
            .map(|(name, v)| (i.atom(name), v.clone()))
            .collect();
        if fields.is_empty() {
            return Ok(Value::empty_seq());
        }
        Value::insertion_record(fields, self.budget())
    }
}
