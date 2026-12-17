//! State schema and layout selection pass
//!
//! [`infer_schema`] encodes the covers [`crate::pipeline::analysis::analyze`] solved: each
//! variable's cover of every value a generated state gives it, and the VIEW's of every value
//! a kept state gives it, mapped once to `Sort -> Bounds -> VarRepr` with a checked
//! [`Width`] ([`repr`]). It evaluates nothing and solves nothing again: no generated code, no
//! retry, no feedback from a later pass. [`repr::place`] then places every packed leaf in the
//! order the lowering reads it, starting a leaf on the next 64-bit word where it would span
//! two, so the offsets and widths in the plan are where the lowering finds each leaf, and a
//! state has at least one word. A layout past a checked width, or one the target cannot
//! hold, is a [`DeclineReason::LayoutLimit`]

pub(crate) mod repr;

use warpspec_sema::hir::VarId;
use warpspec_sema::plan::CheckPlan;
use warpspec_value::canon::Tree;

pub use self::repr::OPEN_LEN;
use crate::pipeline::analysis::{Cover, Solved};
use crate::pipeline::types::{
    CompileOptions, DeclineReason, LayoutPlan, StateSchema, VarLayout, VarRepr, Width,
};

/// The name of the layout slot a VIEW's value occupies
pub const VIEW_SLOT: &str = "VIEW";

/// The state layout of a solved check, and of its VIEW
pub fn infer_schema(
    solved: &Solved<'_, '_>,
    opts: &CompileOptions,
) -> Result<LayoutPlan, DeclineReason> {
    let input = solved.input();
    if input.program.vars.is_empty() {
        return Err(DeclineReason::UnsupportedFeature {
            why: "a check of no variables has no state to lay out".into(),
        });
    }
    if opts.gpu_target && !solved.analysis().gpu_eligible {
        return Err(DeclineReason::UnsupportedEffect {
            op: None,
            why: "the analysis found effects a GPU target cannot perform".into(),
        });
    }
    let tree = &input.startup.tree;
    let mut vars = Vec::with_capacity(input.program.vars.len());
    for (i, (name, c)) in input
        .program
        .vars
        .iter()
        .zip(solved.generated())
        .enumerate()
    {
        // a variable no generated state gives a value has no layout to size
        let Some(c) = c else {
            return Err(DeclineReason::UnsupportedFeature {
                why: format!("no state the search generates gives variable {name} a value"),
            });
        };
        vars.push(layout(VarId::from_index(i), name, c, tree, opts)?);
    }
    let schema = pack(vars)?;
    let view = match solved.view() {
        // the VIEW's value occupies one slot past the state's variables
        Some(v) => {
            let slot = VarId::from_index(input.program.vars.len());
            Some(pack(vec![layout(slot, VIEW_SLOT, v, tree, opts)?])?)
        }
        None => None,
    };
    let plan = input.plan;
    let has_constraints = !plan.constraints.is_empty();
    let has_action_constraints = !plan.action_constraints.is_empty();
    Ok(LayoutPlan {
        schema,
        view,
        has_symmetry: plan.symmetry.is_some(),
        has_constraints,
        has_action_constraints,
        has_pruned_checks: has_constraints || has_action_constraints,
        has_liveness: ACTIVE_CHECKS_UNSEEN || has_fairness(plan),
    })
}

/// Whether the compiler input leaves out the checks startup made active
///
/// `CompilerInput` carries the cfg's plan but none of its PROPERTYs, so a PROPERTY such as
/// `[](~x)` checked with no fairness leaves no trace a pass can read. Until the input carries
/// startup's active check sets, every plan is marked as needing liveness, so lowering declines
/// rather than search without a check the cfg asked for
const ACTIVE_CHECKS_UNSEEN: bool = true;

/// Whether the SPECIFICATION conjoins fairness, which TLC checks as liveness
fn has_fairness(plan: &CheckPlan) -> bool {
    !plan.fairness.is_empty()
}

/// One slot's layout, before [`pack`] places it
fn layout(
    var: VarId,
    name: &str,
    c: &Cover,
    tree: &Tree,
    opts: &CompileOptions,
) -> Result<VarLayout, DeclineReason> {
    let (sort, bounds) = repr::project(c, tree);
    // the width counts no padding yet: [`pack`] places the leaves
    let (repr, _) = repr::repr_of(&sort, &bounds, opts, tree, Some(var))?;
    Ok(VarLayout {
        var,
        name: name.to_string(),
        sort,
        bounds,
        repr,
        bit_offset: Width::ZERO,
        bit_width: Width::ZERO,
    })
}

/// The slots placed one after another from bit 0, each leaf within one word, in a state of at
/// least one word
fn pack(mut vars: Vec<VarLayout>) -> Result<StateSchema, DeclineReason> {
    let mut end = 0u64;
    for v in &mut vars {
        let start = end;
        end = repr::place(&v.repr, start, Some(v.var))?;
        v.bit_offset = width_of(start, v.var)?;
        v.bit_width = width_of(end - start, v.var)?;
    }
    let total_bits = vars
        .last()
        .map_or(Ok(Width::ZERO), |v| width_of(end, v.var))?;
    let uses_intern = vars.iter().any(|v| v.repr == VarRepr::Interned);
    Ok(StateSchema {
        // a state of only zero-bit variables still has a word to hash and store
        state_words: total_bits.words_u64().max(1),
        total_bits,
        uses_intern,
        vars,
    })
}

fn width_of(bits: u64, var: VarId) -> Result<Width, DeclineReason> {
    u32::try_from(bits)
        .map(Width::new)
        .map_err(|_| DeclineReason::LayoutLimit {
            var: Some(var),
            why: format!("a layout of {bits} bits is wider than a 32-bit width holds"),
        })
}
