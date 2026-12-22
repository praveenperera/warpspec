//! State schema and layout selection pass
//!
//! [`infer_schema`] encodes the covers [`crate::pipeline::analysis::analyze`] solved: each
//! variable's cover of every value a generated state gives it, and the VIEW's of every value
//! a kept state gives it, mapped once to `Sort -> Bounds -> VarRepr` with a checked
//! [`Width`] (`repr`). It evaluates nothing and solves nothing again: no generated code, no
//! retry, no feedback from a later pass. `repr::place` then places every packed leaf in the
//! order the lowering reads it, starting a leaf on the next 64-bit word where it would span
//! two, so the offsets and widths in the plan are where the lowering finds each leaf, and a
//! state has at least one word. A layout past a checked width, or one the target cannot
//! hold, is a [`DeclineReason::LayoutLimit`]
//!
//! Under a SYMMETRY the covers hold every image of the values the search generates, so a
//! layout holds each image of a state it holds. A value of no fixed shape is a handle the
//! arena compares, so TLC must order any two images of it
//!
//! Before any variable is laid out, [`state_shape`] says what the check's states hold. A check
//! of no variables and a check whose Init generates no state both give no state to pack, and
//! neither is laid out as a state of zero words: TLC generates no initial state from a spec of
//! no variables, so one packed state of no variables would count a state TLC never has, and
//! an Init that generates nothing leaves its variables with no value to size

pub(crate) mod repr;

use std::num::NonZeroUsize;

use warpspec_sema::hir::VarId;
use warpspec_sema::plan::CheckPlan;
use warpspec_sema::startup::CompilerInput;
use warpspec_value::canon::Tree;

pub use self::repr::{OPEN_LEN, Placement, Position, placement};
use crate::pipeline::analysis::{Cover, Solved};
#[cfg(feature = "fixtures")]
use crate::pipeline::types::{Bounds, Sort, VarRepr};
use crate::pipeline::types::{
    CompileOptions, DeclineReason, LayoutPlan, StateSchema, VarLayout, Width,
};

/// The name of the layout slot a VIEW's value occupies
pub const VIEW_SLOT: &str = "VIEW";

/// A solved check with its state layout: what [`infer_schema`] hands the specializer, and the
/// only way a layout reaches it, so the layout a model is specialized and lowered for is the
/// one its own solve sized
pub struct Layout<'i, 's> {
    solved: Solved<'i, 's>,
    plan: LayoutPlan,
}

impl<'i, 's> Layout<'i, 's> {
    /// The solved check the layout is for
    pub fn solved(&self) -> &Solved<'i, 's> {
        &self.solved
    }

    /// The input the check was solved for
    pub fn input(&self) -> &'i CompilerInput<'s> {
        self.solved.input()
    }

    /// The state layout, and the VIEW's
    pub fn plan(&self) -> &LayoutPlan {
        &self.plan
    }
}

#[cfg(feature = "fixtures")]
impl<'i, 's> Layout<'i, 's> {
    /// A layout of `input` from parts a test states: the classes `analysis` gives and the
    /// layout `plan`, with no solve behind them, to check one later pass apart from the rest
    pub fn from_parts(
        input: &'i CompilerInput<'s>,
        opts: CompileOptions,
        analysis: crate::pipeline::types::Analysis,
        plan: LayoutPlan,
    ) -> Result<Self, DeclineReason> {
        Ok(Layout {
            solved: Solved::from_parts(input, opts, analysis)?,
            plan,
        })
    }

    /// A fixture layout whose solved applications skip the analysis state walk so later-pass
    /// tests can directly exercise constructs that analysis still declines
    pub fn from_parts_unsolved(
        input: &'i CompilerInput<'s>,
        opts: CompileOptions,
        analysis: crate::pipeline::types::Analysis,
        plan: LayoutPlan,
    ) -> Result<Self, DeclineReason> {
        Ok(Layout {
            solved: Solved::from_parts_unsolved(input, opts, analysis)?,
            plan,
        })
    }
}

impl std::fmt::Debug for Layout<'_, '_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Layout")
            .field("plan", &self.plan)
            .finish_non_exhaustive()
    }
}

/// What the states of a check hold, before any is laid out
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StateShape {
    /// The check declares no state variable. TLC generates no initial state from it, not one
    /// state of no variables
    NoVariables,
    /// No state the search generates gives `var` a value, so Init generates no state the
    /// layout could size, though the check declares `vars` variables
    Unassigned { vars: NonZeroUsize, var: String },
    /// Every one of the `vars` variables has a value in some state the search generates
    Assigned { vars: NonZeroUsize },
}

/// What the states of the solved check hold
pub fn state_shape(solved: &Solved<'_, '_>) -> StateShape {
    let names = &solved.input().program.vars;
    let Some(vars) = NonZeroUsize::new(names.len()) else {
        return StateShape::NoVariables;
    };
    match names
        .iter()
        .zip(solved.generated())
        .find(|(_, c)| c.is_none())
    {
        Some((name, _)) => StateShape::Unassigned {
            vars,
            var: name.to_string(),
        },
        None => StateShape::Assigned { vars },
    }
}

/// The state layout of a solved check, and of its VIEW
pub fn infer_schema<'i, 's>(solved: Solved<'i, 's>) -> Result<Layout<'i, 's>, DeclineReason> {
    let input = solved.input();
    let opts = solved.options();
    let target = input.request.target();
    match state_shape(&solved) {
        StateShape::Assigned { .. } => {}
        StateShape::NoVariables => {
            return Err(DeclineReason::UnsupportedFeature {
                why: "a check of no variables, from which TLC generates no initial state".into(),
            });
        }
        StateShape::Unassigned { var, .. } => {
            return Err(DeclineReason::UnsupportedFeature {
                why: format!("no state the search generates gives variable {var} a value"),
            });
        }
    }
    if target.is_gpu() && !solved.analysis().gpu_eligible {
        return Err(DeclineReason::UnsupportedEffect {
            op: None,
            why: "the analysis found effects a GPU target cannot perform".into(),
        });
    }
    let tree = &input.startup.tree;
    let symmetry = solved.symmetry();
    let mut vars = Vec::with_capacity(input.program.vars.len());
    let mut end = Width::ZERO;
    for (i, (name, c)) in input
        .program
        .vars
        .iter()
        .zip(solved.generated())
        .enumerate()
    {
        let Some(c) = c else {
            return Err(DeclineReason::UnsupportedFeature {
                why: format!("no state the search generates gives variable {name} a value"),
            });
        };
        let var = VarId::from_index(i);
        let mut options = *opts;
        options.seq_cap_room &= solved.applications.constrained_sequences.contains(&var);
        let slot = Slot {
            var,
            name,
            kept: solved.applications.kept_sets.get(&var).copied(),
        };
        let placed = layout(slot, c, tree, &options, input, &mut end)?;
        if let Some(group) = symmetry
            && placed.repr.uses_intern()
            && !c.ordered(group, tree)?
        {
            return Err(DeclineReason::IdentitySensitive {
                op: None,
                expr: None,
                why: format!(
                    "a SYMMETRY under which TLC may not order two images of variable {name}"
                ),
            });
        }
        vars.push(placed);
    }
    let schema = pack(vars, end);
    let view = match solved.view() {
        // the VIEW's value occupies one slot past the state's variables
        Some(v) => {
            if repr::holds_map(&repr::project(v, tree, repr::Maps::Stored).1) {
                return Err(DeclineReason::UnsupportedFeature {
                    why: "a VIEW of a function whose domain changes".into(),
                });
            }
            let slot = VarId::from_index(input.program.vars.len());
            let mut end = Width::ZERO;
            let slot = Slot {
                var: slot,
                name: VIEW_SLOT,
                kept: None,
            };
            let view = layout(slot, v, tree, opts, input, &mut end)?;
            Some(pack(vec![view], end))
        }
        None => None,
    };
    let plan = input.plan;
    let has_constraints = !input.checks.constraints.is_empty();
    let has_action_constraints = !input.checks.action_constraints.is_empty();
    let plan = LayoutPlan {
        schema,
        view,
        has_symmetry: symmetry.is_some(),
        has_constraints,
        has_action_constraints,
        has_pruned_checks: has_constraints || has_action_constraints,
        has_liveness: !input.checks.temporal.is_empty() || has_fairness(plan),
    };
    Ok(Layout { solved, plan })
}

/// Every state variable of a GPU target's check whose values no packed type holds, where
/// [`infer_schema`] stops at the first
pub(super) fn unpacked(solved: &Solved<'_, '_>) -> Vec<DeclineReason> {
    let input = solved.input();
    let tree = &input.startup.tree;
    solved
        .generated()
        .iter()
        .enumerate()
        .filter_map(|(i, c)| {
            let (sort, bounds) = repr::project(c.as_ref()?, tree, repr::Maps::of(input));
            let var = Some(VarId::from_index(i));
            match repr::repr_of(&sort, &bounds, solved.options(), input, tree, var) {
                Err(reason @ DeclineReason::InternedHandle { .. }) => Some(reason),
                Err(_) | Ok(_) => None,
            }
        })
        .collect()
}

/// Whether the SPECIFICATION conjoins fairness, which TLC checks as liveness
fn has_fairness(plan: &CheckPlan) -> bool {
    !plan.fairness.is_empty()
}

/// A slot to place: a state variable or the VIEW's value
struct Slot<'n> {
    var: VarId,
    name: &'n str,
    /// The most members the set the slot holds has in a state the search keeps, where it
    /// holds one
    kept: Option<u32>,
}

/// One slot placed after the preceding variables
fn layout(
    slot: Slot<'_>,
    c: &Cover,
    tree: &Tree,
    opts: &CompileOptions,
    input: &CompilerInput<'_>,
    end: &mut Width,
) -> Result<VarLayout, DeclineReason> {
    let Slot { var, name, kept } = slot;
    let (sort, bounds) = repr::project(c, tree, repr::Maps::of(input));
    let (repr, _) = repr::repr_of(&sort, &bounds, opts, input, tree, Some(var))?;
    repr::admit(name, &bounds, &repr, kept, opts, input.config.integers)?;
    let bit_offset = *end;
    let placement = repr::place(&repr, u64::from(bit_offset.bits()), Some(var))?;
    *end = width_of(placement.end(), Some(var))?;
    Ok(VarLayout {
        var,
        name: name.to_string(),
        sort,
        bounds,
        repr,
        bit_offset,
        bit_width: Width::new(end.bits() - bit_offset.bits()),
        placement,
    })
}

impl VarLayout {
    /// Positions for this variable, in representation order
    pub fn placement(&self) -> &Placement {
        &self.placement
    }
}

#[cfg(feature = "fixtures")]
impl VarLayout {
    /// A variable layout placed from `bit_offset`, for pass-isolation tests
    pub fn placed(
        var: VarId,
        name: String,
        sort: Sort,
        bounds: Bounds,
        repr: VarRepr,
        bit_offset: Width,
    ) -> Result<Self, DeclineReason> {
        let placement = repr::place(&repr, u64::from(bit_offset.bits()), Some(var))?;
        let end = width_of(placement.end(), Some(var))?;
        Ok(Self {
            var,
            name,
            sort,
            bounds,
            repr,
            bit_offset,
            bit_width: Width::new(end.bits() - bit_offset.bits()),
            placement,
        })
    }
}

fn pack(vars: Vec<VarLayout>, total_bits: Width) -> StateSchema {
    let uses_intern = vars.iter().any(|v| v.repr.uses_intern());
    StateSchema {
        // a state of only zero-bit variables still has a word to hash and store
        state_words: total_bits.words_u64().max(1),
        total_bits,
        uses_intern,
        vars,
    }
}

fn width_of(bits: u64, var: Option<VarId>) -> Result<Width, DeclineReason> {
    u32::try_from(bits)
        .map(Width::new)
        .map_err(|_| DeclineReason::LayoutLimit {
            var,
            why: format!("a layout of {bits} bits is wider than a 32-bit width holds"),
        })
}
