//! What the layout pass decided for each state variable, with the evidence it decided on
//!
//! A [`LayoutDecision`] names the storage chosen, why ([`Reason`]), how far the bounds behind
//! it can be relied on ([`BoundProof`]), what the storage may fail to hold ([`Loss`]) and where
//! it sits. The position comes from the [`Placement`] alone, and a [`StateSchema`]'s words,
//! bits and arena use from its decisions ([`StateSchema::of`]), so they cannot disagree.
//! No evidence makes a store safe: every stored value is checked against its storage

use warpspec_sema::hir::VarId;

use super::placement::Placement;
use super::repr::bits_hold;
use super::sort::Size;
use super::sort::{Bounds, Sort, VarRepr, Width};
use crate::pipeline::admission::DeclineReason;
pub use crate::pipeline::analysis::BoundProof;

/// Why a variable is stored as it is
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reason {
    /// Its bounds give every part a fixed width
    Packed,
    /// A function of open sequences of handles, interned a sequence at a time so an append
    /// works on one handle
    WholeSequences,
    /// Some part has no packed form, and only that part is a handle
    InternedParts,
    /// The value as a whole has no packed form
    Interned,
}

/// A step from a variable to a part of its value
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Part {
    /// Any member of a set or sequence
    Element,
    /// What a function gives at any key
    Range,
    /// A tuple's component, from zero
    Component(usize),
    Field(String),
}

/// What the storage of a part cannot hold although the bounds allow it, or what it costs
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LossKind {
    /// No fact bounds the integer on some side, which `min..=max` leaves finite room past
    OpenInteger { min: i64, max: i64 },
    /// No fact bounds the sequence's length
    OpenSequence { room: u32 },
    /// No fact bounds the set's size
    OpenSet {
        room: u32,
        /// The members come from a range so short that one bit for each holds every set
        in_range: bool,
    },
    /// A handle into the run's arena, whose contents the schema says nothing of
    Interned,
}

/// A part whose storage lost precision, with the path to it
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Loss {
    pub at: Vec<Part>,
    pub kind: LossKind,
}

/// The storage chosen for one state variable or view slot, and the evidence for it
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayoutDecision {
    pub var: VarId,
    pub name: String,
    pub sort: Sort,
    pub bounds: Bounds,
    pub proof: BoundProof,
    pub repr: VarRepr,
    pub reason: Reason,
    /// Whether a CONSTRAINT reads its length and it has no room past the cap
    pub capped: bool,
    placement: Placement,
}

/// A decision waiting for its place in the state
pub(super) struct Unplaced {
    pub var: VarId,
    pub name: String,
    pub sort: Sort,
    pub bounds: Bounds,
    pub proof: BoundProof,
    pub repr: VarRepr,
    /// Whether the layout gave up a function's packed sequences for whole handles
    pub whole_sequences: bool,
    pub capped: bool,
}

impl Unplaced {
    /// The decision placed from bit `start`, which is less than `u32::MAX`
    pub fn place(&self, start: Width) -> Result<LayoutDecision, DeclineReason> {
        let repr = self.repr.without_own_slots();
        let placement = Placement::of(&repr, start, Some(self.var))?;
        Ok(self.decided(repr, placement))
    }

    /// The decision to store the variable as `repr` at `placement`
    fn decided(&self, repr: VarRepr, placement: Placement) -> LayoutDecision {
        let reason = match &repr {
            _ if self.whole_sequences => Reason::WholeSequences,
            VarRepr::Interned => Reason::Interned,
            repr if repr.uses_intern() => Reason::InternedParts,
            _ => Reason::Packed,
        };
        LayoutDecision {
            var: self.var,
            name: self.name.clone(),
            sort: self.sort.clone(),
            bounds: self.bounds.clone(),
            proof: self.proof,
            repr,
            reason,
            capped: self.capped,
            placement,
        }
    }
}

impl LayoutDecision {
    /// Positions for this variable, in representation order
    pub fn placement(&self) -> &Placement {
        &self.placement
    }

    /// Bits from the variable's first bit to its last, with the padding between its parts
    pub fn bit_width(&self) -> Width {
        self.placement.width()
    }

    /// The first bit reserved for the variable
    pub fn bit_offset(&self) -> Width {
        self.placement.first()
    }

    /// Every part whose storage lost precision, in representation order
    pub fn losses(&self) -> Vec<Loss> {
        let mut found = Vec::new();
        lost(&self.bounds, &self.repr, &mut Vec::new(), &mut found);
        found
    }
}

#[cfg(feature = "fixtures")]
impl LayoutDecision {
    /// A variable placed from `start`, for pass-isolation tests
    pub fn placed(
        var: VarId,
        name: String,
        sort: Sort,
        bounds: Bounds,
        repr: VarRepr,
        start: Width,
    ) -> Result<Self, DeclineReason> {
        Unplaced {
            var,
            name,
            sort,
            bounds,
            proof: BoundProof::Stated,
            repr,
            whole_sequences: false,
            capped: false,
        }
        .place(start)
    }
}

/// Walks a storage beside the bounds it was chosen from, which mirror it part by part
fn lost(bounds: &Bounds, repr: &VarRepr, at: &mut Vec<Part>, out: &mut Vec<Loss>) {
    let mut inside = |part: Part, bounds: &Bounds, repr: &VarRepr, out: &mut Vec<Loss>| {
        at.push(part);
        lost(bounds, repr, at, out);
        at.pop();
    };
    let kind = match (bounds, repr) {
        (_, VarRepr::Interned) => LossKind::Interned,
        (
            Bounds::IntRange {
                open_low: false,
                open_high: false,
                ..
            },
            VarRepr::Int { .. },
        ) => return,
        (_, VarRepr::Int { min, max, .. }) => LossKind::OpenInteger {
            min: *min,
            max: *max,
        },
        (
            Bounds::SeqLen { max_len, elem, .. },
            VarRepr::Seq {
                max_len: room,
                elem: r,
                ..
            },
        ) => {
            inside(Part::Element, elem, r, out);
            match *max_len {
                Size::Open { .. } => LossKind::OpenSequence { room: *room },
                Size::Within(_) => return,
            }
        }
        (Bounds::SetCap { max_len, elem }, VarRepr::SparseSet { cap, elem: r }) => {
            inside(Part::Element, elem, r, out);
            match *max_len {
                Size::Open { .. } => LossKind::OpenSet {
                    room: *cap,
                    in_range: bits_hold(elem),
                },
                Size::Within(_) => return,
            }
        }
        (Bounds::Function { range, .. }, VarRepr::Function { range: r, .. }) => {
            return inside(Part::Range, range, r, out);
        }
        (Bounds::Map { range, .. }, VarRepr::Map { range: r, .. }) => {
            return inside(Part::Range, range, r, out);
        }
        (Bounds::Tuple(parts), VarRepr::Tuple(rs)) => {
            for (i, (b, r)) in parts.iter().zip(rs).enumerate() {
                inside(Part::Component(i), b, r, out);
            }
            return;
        }
        (Bounds::Record(fields), VarRepr::Record(rs)) => {
            for (name, r) in rs {
                if let Some(b) = fields.get(name) {
                    inside(Part::Field(name.clone()), b, r, out);
                }
            }
            return;
        }
        (
            _,
            VarRepr::Bool
            | VarRepr::Enum { .. }
            | VarRepr::BitSet { .. }
            | VarRepr::SparseSet { .. }
            | VarRepr::Seq { .. }
            | VarRepr::Tuple(_)
            | VarRepr::Record(_)
            | VarRepr::Function { .. }
            | VarRepr::Map { .. },
        ) => return,
    };
    out.push(Loss {
        at: at.clone(),
        kind,
    });
}

/// Complete fixed-word layout of a state (or `VIEW`)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StateSchema {
    /// One decision per variable, by [`VarId`], whatever order they are placed in
    pub vars: Vec<LayoutDecision>,
    pub state_words: u64,
    pub total_bits: Width,
    pub uses_intern: bool,
}

impl StateSchema {
    /// The state that holds `vars`, as wide as the last of them ends
    pub fn of(vars: Vec<LayoutDecision>) -> Self {
        let total_bits = (vars.iter().map(|v| v.placement.last()))
            .max()
            .unwrap_or(Width::ZERO);
        Self {
            // a state of only zero-bit variables still has a word to hash and store
            state_words: total_bits.words_u64().max(1),
            total_bits,
            uses_intern: vars.iter().any(|v| v.repr.uses_intern()),
            vars,
        }
    }

    /// Places `vars`, given by [`VarId`], in the fewest words of the orders tried
    ///
    /// A set of more than 64 members takes whole words, so one placed after narrower variables
    /// wastes the rest of their word. The wide sets go first where that saves a word, and
    /// otherwise every variable keeps its declared place. A state still wider than it has to be
    /// gives each slot of a sequence or function its own width, and each leaf the first word with
    /// room for it
    pub(super) fn pack(vars: &[Unplaced]) -> Result<Self, DeclineReason> {
        let mut best = Self::placed_in(vars, |_| true)?;
        if vars.iter().any(|v| v.repr.holds_wide_set()) {
            let wide_first = Self::placed_in(vars, |v| v.repr.holds_wide_set())?;
            if wide_first.state_words < best.state_words {
                best = wide_first;
            }
        }
        if best.state_words == 1 {
            return Ok(best);
        }
        let reprs: Vec<&VarRepr> = vars.iter().map(|v| &v.repr).collect();
        Ok(match Placement::first_fit(&reprs, best.state_words)? {
            Some(placed) => Self::of(
                (vars.iter().zip(placed))
                    .map(|(v, at)| v.decided(v.repr.clone(), at))
                    .collect(),
            ),
            None => best,
        })
    }

    /// `vars` placed one after another, those `first` picks before the others
    fn placed_in(
        vars: &[Unplaced],
        first: impl Fn(&Unplaced) -> bool,
    ) -> Result<Self, DeclineReason> {
        let (early, late): (Vec<_>, Vec<_>) = vars.iter().partition(|v| first(v));
        let mut end = Width::ZERO;
        let mut placed = Vec::with_capacity(vars.len());
        for var in early.into_iter().chain(late) {
            let decision = var.place(end)?;
            end = decision.placement.last();
            placed.push(decision);
        }
        placed.sort_by_key(|v| v.var);
        Ok(Self::of(placed))
    }
}

/// Immutable output of the monotone schema and layout pass
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayoutPlan {
    pub schema: StateSchema,
    pub view: Option<StateSchema>,
    /// Whether TLC reduces by the cfg's SYMMETRY, which one that moves no value leaves unset
    pub has_symmetry: bool,
    pub has_constraints: bool,
    pub has_action_constraints: bool,
    pub has_pruned_checks: bool,
    pub has_liveness: bool,
}
