//! State schema and layout selection pass
//!
//! [`infer_schema`] is the one reader of the analysis's layout hints: it maps each variable's
//! hint once to `Sort -> Bounds -> VarRepr` with a checked [`Width`] (`repr`) and drops the
//! hints, so what it returns, a [`Layout`], tells later passes only how each variable is
//! stored and what holds of every run. A hint too narrow never gives a wrong answer: every
//! store checks its value against the layout and stops the run where it does not fit.
//! `repr::place` places every packed leaf in the order the lowering reads it, starting a leaf
//! on the next 64-bit word where it would span two, so the offsets and widths in the plan are
//! where the lowering finds each leaf, and a state has at least one word. A layout past a
//! checked width, or one the target cannot hold, is a [`DeclineReason::LayoutLimit`]
//!
//! A check of no variables is not laid out as a state of zero words: TLC generates no initial
//! state from it, so one packed state of no variables would count a state TLC never has

pub(crate) mod repr;

use warpspec_abi::MAX_WORDS;
use warpspec_sema::hir::VarId;
use warpspec_sema::startup::CompilerInput;

pub use self::repr::{OPEN_LEN, Placement, Position, placement};
use crate::pipeline::analysis::{PipelineFacts, ProgramFacts};
use crate::pipeline::types::{
    Bounds, DeclineReason, LayoutPlan, Sort, StateSchema, VarLayout, Width,
};
#[cfg(feature = "fixtures")]
use crate::pipeline::types::{CompileOptions, VarRepr};

/// The name of the layout slot a VIEW's value occupies
pub const VIEW_SLOT: &str = "VIEW";

/// A check with its state layout: what [`infer_schema`] hands the specializer. It holds no
/// layout hint, so no later pass can take one for a fact
pub struct Layout<'i, 's> {
    pub(super) program: ProgramFacts<'i, 's>,
    plan: LayoutPlan,
}

impl<'i, 's> Layout<'i, 's> {
    /// What holds of every run of the check
    pub fn program(&self) -> &ProgramFacts<'i, 's> {
        &self.program
    }

    /// The input the layout is for
    pub fn input(&self) -> &'i CompilerInput<'s> {
        self.program.input()
    }

    /// The state layout, and the VIEW's
    pub fn plan(&self) -> &LayoutPlan {
        &self.plan
    }
}

#[cfg(feature = "fixtures")]
impl<'i, 's> Layout<'i, 's> {
    /// A layout of `input` a test states, to check one later pass apart from the rest
    pub fn from_parts(
        input: &'i CompilerInput<'s>,
        opts: CompileOptions,
        plan: LayoutPlan,
    ) -> Result<Self, DeclineReason> {
        Ok(Layout {
            program: crate::pipeline::analysis::checked_facts(input, opts)?,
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

/// The state layout of an analyzed check
pub fn infer_schema<'i, 's>(facts: PipelineFacts<'i, 's>) -> Result<Layout<'i, 's>, DeclineReason> {
    let (program, hints) = facts.into_parts();
    let input = program.input();
    if input.program.vars.is_empty() {
        return Err(DeclineReason::UnsupportedFeature {
            why: "a check of no variables, from which TLC generates no initial state".into(),
        });
    }
    let mut vars = Vec::with_capacity(input.program.vars.len());
    let mut end = Width::ZERO;
    for (i, (name, shape)) in (input.program.vars.iter()).zip(hints.project()).enumerate() {
        let var = VarId::from_index(i);
        let Some(shape) = shape else {
            return Err(DeclineReason::UnsupportedFeature {
                why: format!("no state the search generates gives variable {name} a value"),
            });
        };
        let placed = layout(var, name, shape, &program, &mut end)?;
        if placed.repr.uses_intern() {
            return Err(DeclineReason::InternedHandle {
                variable: Some((var, name.to_string())),
            });
        }
        vars.push(placed);
    }
    if end.words_u64() > MAX_WORDS as u64 {
        return Err(DeclineReason::LayoutLimit {
            var: None,
            why: format!(
                "a state of {} words, past the {MAX_WORDS} a search holds",
                end.words_u64()
            ),
        });
    }
    let has_constraints = !input.checks.constraints.is_empty();
    let has_action_constraints = !input.checks.action_constraints.is_empty();
    let plan = LayoutPlan {
        schema: pack(vars, end),
        view: None,
        has_symmetry: program.symmetry().is_some(),
        has_constraints,
        has_action_constraints,
        has_pruned_checks: has_constraints || has_action_constraints,
        has_liveness: super::analysis::temporal_plan(input)
            .is_some_and(|plan| !plan.schedule.is_vacuous()),
    };
    Ok(Layout { program, plan })
}

/// Every state variable of a check whose values no packed type holds, where [`infer_schema`]
/// stops at the first
pub(super) fn unpacked(facts: PipelineFacts<'_, '_>) -> Vec<DeclineReason> {
    let (program, hints) = facts.into_parts();
    let input = program.input();
    let tree = &input.startup.tree;
    (input.program.vars.iter().zip(hints.project()))
        .enumerate()
        .filter_map(|(i, (name, shape))| {
            let var = VarId::from_index(i);
            let (sort, bounds) = shape?;
            match repr::repr_of(&sort, &bounds, program.options(), input, tree, Some(var)) {
                Ok((repr, _)) if !repr.uses_intern() => None,
                Ok(_) => Some(DeclineReason::InternedHandle {
                    variable: Some((var, name.to_string())),
                }),
                Err(reason @ DeclineReason::InternedHandle { .. }) => Some(reason),
                Err(_) => None,
            }
        })
        .collect()
}

/// One variable placed after the preceding ones
fn layout(
    var: VarId,
    name: &str,
    (sort, bounds): (Sort, Bounds),
    program: &ProgramFacts<'_, '_>,
    end: &mut Width,
) -> Result<VarLayout, DeclineReason> {
    let (input, opts) = (program.input(), program.options());
    let tree = &input.startup.tree;
    let (repr, _) = repr::repr_of(&sort, &bounds, opts, input, tree, Some(var))?;
    repr::admit(name, &bounds, &repr, opts, input.config.integers)?;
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
