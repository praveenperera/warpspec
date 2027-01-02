//! Whether an effect may run where it is evaluated, and what defers it

use std::cell::Cell;

use crate::eval::Machine;

/// Whether a builtin with an effect or a varying value (`Print`, `PrintT`, `TLCSet`,
/// `TLCGet`, `RandomElement`, `JavaTime`) may run
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effects {
    /// It runs, as TLC runs it there
    Run,
    /// The steps of a compiled search run again to confirm its claim. A register write runs, on
    /// the registers the claim says the step started from, and a print makes its text and shows
    /// nothing. Accepting the claim makes the effects, once
    Rehearsed,
    /// Evaluation TLC defers that the interpreter does in full, so the effect would run at
    /// another time or for values TLC never evaluates
    Deferred(Deferral),
}

/// What TLC evaluates later than the interpreter does
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Deferral {
    /// Checking a compiled witness before accepting its result
    Verification,
    /// The entries of a function built in full, which TLC builds lazily and evaluates only at
    /// the entries it applies, or once it must list them
    FunctionEntries,
    /// The predicate of a filter TLC keeps lazy (`{x \in S : P}` over a set it does not
    /// list), which TLC tests only on the members a later walk or membership test reaches,
    /// in that walk's order
    FilterPredicate,
    /// A liveness atom or a constant part of a temporal formula, which TLC evaluates as it
    /// builds the behavior graph and its tableau, at times the interpreter does not follow
    Liveness,
    /// A walk made for what it counts alone, which puts back the prints, registers and random
    /// numbers it changes, so only what reaches the host is refused
    Recount,
    /// The rest of an evaluation that took one of two readings of a record TLC misreads, which
    /// TLC may not reach, or one made again under the other
    Reading,
    /// The search over every state that checks the temporal PROPERTIES under a SYMMETRY once
    /// the search by orbits is done, which TLC never makes
    Unreduced,
}

impl Deferral {
    /// Where the effect stands, for the refusal
    pub fn site(self) -> &'static str {
        match self {
            Deferral::FunctionEntries => {
                "the entries of a function built in full, which TLC evaluates only at the entries it applies"
            }
            Deferral::FilterPredicate => {
                "the predicate of a filter TLC keeps lazy, which TLC tests only on the members a later use reaches"
            }
            Deferral::Liveness => {
                "a liveness atom or temporal formula, which TLC evaluates as it builds the behavior graph"
            }
            Deferral::Verification => "compiled witness verification",
            Deferral::Recount => "a walk that only counts what TLC generates again",
            Deferral::Reading => {
                "an evaluation that depends on a record field whose name TLC sorted away from its value"
            }
            Deferral::Unreduced => {
                "the search over every state that checks the temporal PROPERTIES under a SYMMETRY, which TLC never makes"
            }
        }
    }
}

/// Restores the setting it replaced on every way out, including `?`
#[must_use = "the setting holds only as long as the scope"]
pub(crate) struct EffectScope<'m> {
    cell: &'m Cell<Effects>,
    was: Effects,
}

impl<'m> EffectScope<'m> {
    fn enter(cell: &'m Cell<Effects>, effects: Effects) -> Self {
        Self {
            cell,
            was: cell.replace(effects),
        }
    }
}

impl Drop for EffectScope<'_> {
    fn drop(&mut self) {
        self.cell.set(self.was);
    }
}

impl Machine<'_> {
    /// Whether an effect may run now
    pub(crate) fn effects(&self) -> Effects {
        match self.took_reading() {
            true => Effects::Deferred(Deferral::Reading),
            false => self.effects.get(),
        }
    }

    /// Defers effects for `why` where they would run. An outer deferral keeps its own,
    /// stricter reason
    pub(crate) fn defer(&self, why: Deferral) -> EffectScope<'_> {
        let effects = match self.effects.get() {
            Effects::Run | Effects::Rehearsed | Effects::Deferred(Deferral::Recount) => {
                Effects::Deferred(why)
            }
            outer @ Effects::Deferred(_) => outer,
        };
        EffectScope::enter(&self.effects, effects)
    }

    /// Defers effects for `why`, over an outer deferral's reason: a phase of the check says
    /// what it is itself, whatever it runs in
    pub(crate) fn defer_as(&self, why: Deferral) -> EffectScope<'_> {
        EffectScope::enter(&self.effects, Effects::Deferred(why))
    }

    /// Runs the steps of a compiled search again to confirm its claim
    pub(crate) fn rehearse_effects(&self) -> EffectScope<'_> {
        EffectScope::enter(&self.effects, Effects::Rehearsed)
    }

    /// Runs effects again inside a phase that defers them
    pub(crate) fn run_effects(&self) -> EffectScope<'_> {
        EffectScope::enter(&self.effects, Effects::Run)
    }

    /// Moves the rest of the run to `effects`, which no scope puts back
    pub(crate) fn set_effects(&self, effects: Effects) {
        self.effects.set(effects);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::error::{Fault, R};

    #[test]
    fn a_scope_restores_the_effects_when_an_error_leaves_it() {
        fn fails(cell: &Cell<Effects>) -> R<()> {
            let _scope = EffectScope::enter(cell, Effects::Deferred(Deferral::FilterPredicate));
            assert_eq!(cell.get(), Effects::Deferred(Deferral::FilterPredicate));
            Err(Fault::unsupported("a predicate that raises"))?;
            unreachable!("the error left the scope")
        }

        for outer in [Effects::Run, Effects::Deferred(Deferral::Liveness)] {
            let cell = Cell::new(outer);
            assert!(fails(&cell).is_err());
            assert_eq!(cell.get(), outer);
        }
    }

    #[test]
    fn nested_scopes_unwind_in_order_on_early_error() {
        fn inner_fails(cell: &Cell<Effects>) -> R<()> {
            let _inner = EffectScope::enter(cell, Effects::Run);
            assert_eq!(cell.get(), Effects::Run);
            Err(Fault::eval("inner failure"))
        }

        fn outer_fails(cell: &Cell<Effects>) -> R<()> {
            let _outer = EffectScope::enter(cell, Effects::Deferred(Deferral::FilterPredicate));
            assert_eq!(cell.get(), Effects::Deferred(Deferral::FilterPredicate));
            inner_fails(cell)?;
            unreachable!("inner error propagated")
        }

        let cell = Cell::new(Effects::Deferred(Deferral::Liveness));
        assert!(outer_fails(&cell).is_err());
        assert_eq!(cell.get(), Effects::Deferred(Deferral::Liveness));
    }
}
