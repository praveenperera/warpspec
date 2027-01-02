//! Which sizes of a layout are guesses, and how a stopped run names the variable that outgrew one
//!
//! A store that cannot hold its value leaves [`site_of`] its variable. [`Guesses`] then tells
//! which room a wider layout could give that variable. Where nothing was guessed, no wider layout
//! holds the value

use serde::{Deserialize, Serialize};
use std::num::NonZeroU64;
use warpspec_abi::{SiteRef, classify_site};
use warpspec_sema::hir::VarId;

use super::decision::{LayoutDecision, LayoutPlan, LossKind, StateSchema};

/// The guessed sizes behind one variable's storage
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Guess {
    /// The variable, or the VIEW's slot
    pub name: String,
    /// The room past an integer's open side
    pub int: bool,
    /// The length of a sequence no fact bounds
    pub seq: bool,
    /// The size of a sparse set no fact bounds
    pub set: bool,
    /// That one of those sets has members of a short range, where one bit for each holds any set
    pub set_range: bool,
    /// That a sequence a CONSTRAINT bounds never holds the element past its cap, which TLC still
    /// reads in the successor it prunes
    pub seq_cap: bool,
}

impl Guess {
    fn of(decision: &LayoutDecision) -> Self {
        let mut guess = Self {
            name: decision.name.clone(),
            seq_cap: decision.capped && decision.bounds.holds_known_length(),
            ..Self::default()
        };
        for loss in decision.losses() {
            match loss.kind {
                LossKind::OpenInteger { .. } => guess.int = true,
                LossKind::OpenSequence { .. } => guess.seq = true,
                LossKind::OpenSet { in_range, .. } => {
                    guess.set = true;
                    guess.set_range |= in_range;
                }
                LossKind::Interned => {}
            }
        }
        guess
    }

    /// The guesses of either
    #[must_use]
    pub fn or(self, other: &Self) -> Self {
        Self {
            name: self.name,
            int: self.int || other.int,
            seq: self.seq || other.seq,
            set: self.set || other.set,
            set_range: self.set_range || other.set_range,
            seq_cap: self.seq_cap || other.seq_cap,
        }
    }
}

/// The guessed sizes of a whole layout
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Guesses {
    /// By [`VarId`]
    vars: Vec<Guess>,
    view: Vec<Guess>,
}

impl Guesses {
    /// The guesses of the variable `site` names, none where the site names no variable
    pub fn at(&self, site: NonZeroU64) -> Option<&Guess> {
        match classify_site(site.get()) {
            SiteRef::Table(id) => self.vars.get(usize::try_from(id.checked_sub(1)?).ok()?),
            SiteRef::EvalError
            | SiteRef::Generated
            | SiteRef::Composed
            | SiteRef::Incomplete
            | SiteRef::Fork
            | SiteRef::Truncated
            | SiteRef::None => None,
        }
    }

    /// Whether a wider layout could hold what stopped a run at `site`
    pub fn layout_decides(&self, site: NonZeroU64) -> bool {
        site.get() != ROW_SITE
    }

    /// Every guess of the layout, for a value whose variable the run did not name
    pub fn all(&self) -> Guess {
        (self.vars.iter().chain(&self.view)).fold(Guess::default(), Guess::or)
    }
}

impl LayoutPlan {
    /// The guessed sizes of the state's layout and the VIEW's
    pub fn guesses(&self) -> Guesses {
        let of = |schema: &StateSchema| schema.vars.iter().map(Guess::of).collect();
        Guesses {
            vars: of(&self.schema),
            view: self.view.as_ref().map(of).unwrap_or_default(),
        }
    }
}

/// The site a run leaves where a store of `var` cannot hold its value
pub(in crate::pipeline) fn site_of(var: VarId) -> u64 {
    var.index() as u64 + 1
}

/// The site a run leaves where one state has more successors than a search keeps at once. They
/// are counted, not packed, so no layout keeps more
pub(in crate::pipeline) const ROW_SITE: u64 = u32::MAX as u64;
