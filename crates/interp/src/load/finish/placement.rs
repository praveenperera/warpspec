//! Where TLC's startup computes each definition and what shows when it does, decided once for the
//! module walk, the refusals of a second computation and the definitions computed at each use
//!
//! TLC computes a definition at startup only where [`computed_at_startup`] says so. Whatever a
//! state-level definition prints or writes belongs to the search, so [`StartupFacts::recomputed`]
//! gives [`Recomputed::Never`] for it and no startup refusal can name it

use warpspec_sema::hir::{ExprKind, OpId};

use super::super::effects::{
    is_draw_bi, is_writer_bi, op_effects, op_makes_strings, op_repeat_shows, op_unevaluated,
    ops_reaching, ops_reaching_expr,
};
use super::sharing::{Sharing, SharingPlan};
use crate::reach::{ActiveCode, Reader, computed_at_startup};
use crate::value::{Interner, Value, holds_unsorted};

/// A computation of a definition by TLC's startup beyond the one in the definition's own place
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Again {
    /// In the place of a definition the cfg replaces by it, where the walk of that definition's
    /// module computes whatever the walk computes of any definition
    ReplacedDefinition,
    /// For a declared constant the cfg substitutes it for, whatever it reads: TLC stops on one
    /// above constant level only by computing it
    SubstitutedConstant,
    /// For the SYMMETRY, whose original expression TLC evaluates after the walk
    Symmetry,
}

/// What a computation by startup beyond the definition's own shows
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Recomputed {
    /// Startup does not compute the definition, whose effects happen where the search or a
    /// finalizer uses it
    Never,
    /// Nothing: it gives the same value again
    Silently,
    /// It prints, sets a register, draws, or reads a file something that runs may write
    Visibly,
    /// It writes a file again
    WritesFile,
}

/// Why startup computes a definition in its place rather than leaving it to its first use
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum InPlace {
    /// It prints, sets a register, or reaches the world outside the check
    Effect,
    /// It makes a string, which TLC ranks as it makes it
    String,
    /// It draws at random
    Draw,
    /// It may reach what the interpreter does not evaluate, which is refused only if reached
    Unevaluated,
    /// It builds or reads a function another definition sees
    SharedFunction,
    /// It reads a cfg value TLC has yet to sort
    UnsortedConstant,
}

/// When startup computes a definition whose value TLC keeps
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Placement {
    InPlace(InPlace),
    /// At its first use, as no code can tell when a pure value is computed
    Deferrable,
}

/// What startup's schedule reads of every definition, by id
pub(super) struct StartupFacts {
    computed: Vec<bool>,
    effects: Vec<bool>,
    makes_strings: Vec<bool>,
    repeat_shows: Vec<bool>,
    writes: Vec<bool>,
    draws: Vec<bool>,
    unevaluated: Vec<bool>,
    sorts: Vec<bool>,
    sharing: SharingPlan,
}

impl StartupFacts {
    /// The facts of the code that runs under the cfg values `constants`, with TLC's random
    /// stream fixed where `seeded`
    pub(super) fn of(
        active: &ActiveCode<'_>,
        constants: &[Value],
        interner: &Interner,
        seeded: bool,
    ) -> Self {
        let ops = active.ops();
        let makes_strings = op_makes_strings(ops, interner);
        // a cfg value TLC has yet to sort is sorted by the first definition to read its
        // order, used or not
        let unsorted: Vec<bool> = constants.iter().map(holds_unsorted).collect();
        let effects = op_effects(ops);
        let draws = ops_reaching(ops, is_draw_bi);
        let unevaluated = op_unevaluated(ops);
        let sorts = ops_reaching_expr(
            ops,
            |e| matches!(e.kind, ExprKind::Const(c) if unsorted[c.index()]),
        );
        let sharing = SharingPlan::of(active, |id| {
            let i = id.index();
            effects[i] || makes_strings[i] || draws[i] || unevaluated[i] || sorts[i]
        });
        Self {
            computed: ops.iter().map(computed_at_startup).collect(),
            repeat_shows: op_repeat_shows(active, seeded, &makes_strings),
            writes: ops_reaching(ops, is_writer_bi),
            effects,
            makes_strings,
            draws,
            unevaluated,
            sorts,
            sharing,
        }
    }

    /// Whether startup computes the definition in its own place
    pub(super) fn computed(&self, id: OpId) -> bool {
        self.computed[id.index()]
    }

    /// Whether evaluating the definition prints, sets a register or reaches the outside world
    pub(super) fn has_effect(&self, id: OpId) -> bool {
        self.effects[id.index()]
    }

    pub(super) fn writes_file(&self, id: OpId) -> bool {
        self.writes[id.index()]
    }

    /// Whether the order startup computes the definition in can show: it has an effect or makes
    /// a string
    pub(super) fn order_shows(&self, id: OpId) -> bool {
        self.effects[id.index()] || self.makes_strings[id.index()]
    }

    /// What startup shows by computing the written definition `by` once more for `again`. An
    /// uncached invocation of `by` is no answer: startup computes none
    pub(super) fn recomputed(&self, by: OpId, again: Again) -> Recomputed {
        let computes = match again {
            Again::ReplacedDefinition => self.computed(by),
            Again::SubstitutedConstant | Again::Symmetry => true,
        };
        match (
            computes,
            self.writes_file(by),
            self.repeat_shows[by.index()],
        ) {
            (false, _, _) => Recomputed::Never,
            (true, true, _) => Recomputed::WritesFile,
            (true, false, true) => Recomputed::Visibly,
            (true, false, false) => Recomputed::Silently,
        }
    }

    /// What reads the definition's value whole ([`SharingPlan::whole_reader`])
    pub(super) fn whole_reader(&self, id: OpId) -> Option<Reader> {
        self.sharing.whole_reader(id)
    }

    /// When startup computes the definition, whose module is one of TLC's `library` or not. TLC
    /// computes what a library definition reaches in Java, so what the interpreter cannot
    /// evaluate there waits for a use
    pub(super) fn placement(&self, id: OpId, library: bool) -> Placement {
        let i = id.index();
        let shared = match self.sharing.sharing(id) {
            Sharing::SharedLazy => true,
            Sharing::Inline => false,
        };
        [
            (self.effects[i], InPlace::Effect),
            (self.makes_strings[i], InPlace::String),
            (self.draws[i], InPlace::Draw),
            (self.unevaluated[i] && !library, InPlace::Unevaluated),
            (shared, InPlace::SharedFunction),
            (self.sorts[i], InPlace::UnsortedConstant),
        ]
        .into_iter()
        .find_map(|(holds, why)| holds.then_some(Placement::InPlace(why)))
        .unwrap_or(Placement::Deferrable)
    }
}
