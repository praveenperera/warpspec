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
//! For a function whose values are open sequences of handles, the default CPU layout
//! interns each sequence as a whole. An explicit sequence budget or disabled widening
//! retains checked slots for each element
//!
//! A check of no variables is not laid out as a state of zero words: TLC generates no initial
//! state from it, so one packed state of no variables would count a state TLC never has

pub(crate) mod repr;

use warpspec_abi::MAX_WORDS;
use warpspec_sema::hir::{Expr, VarId};
use warpspec_sema::projection::ViewProjection;
use warpspec_sema::startup::CompilerInput;

pub use self::repr::{OPEN_LEN, Placement, Position, placement};
use crate::pipeline::analysis::{Maps, PipelineFacts, ProgramFacts};
use crate::pipeline::symmetry::Group;
#[cfg(feature = "fixtures")]
use crate::pipeline::types::VarRepr;
use crate::pipeline::types::{
    Bounds, CompileOptions, DeclineReason, LayoutPlan, Sort, StateSchema, VarLayout, Width,
};

/// The name of the layout slot a VIEW's value occupies
pub const VIEW_SLOT: &str = "VIEW";

/// A check with its state layout: what [`infer_schema`] hands the specializer. It holds no
/// layout hint, so no later pass can take one for a fact
pub struct Layout<'i, 's> {
    pub(super) program: ProgramFacts<'i, 's>,
    plan: LayoutPlan,
    view_values: Option<Vec<warpspec_value::canon::CanonValue>>,
    /// The first variable no generated state gives a value, whose place in `plan` is never read
    valueless: Option<String>,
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

    /// Finite canonical values of the VIEW projection when bounded, checked at run time
    pub(super) fn view_values(&self) -> Option<&[warpspec_value::canon::CanonValue]> {
        self.view_values.as_deref()
    }

    /// Why no search can run the layout, unless Init fails before it generates a state
    pub(super) fn no_state(&self) -> Option<DeclineReason> {
        let name = self.valueless.as_ref()?;
        Some(DeclineReason::UnsupportedFeature {
            why: format!("no state the search generates gives variable {name} a value"),
        })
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
            program: crate::pipeline::analysis::checked_facts(input, opts.into())?,
            plan,
            view_values: None,
            valueless: None,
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
    let mut valueless = None;
    let (shapes, view, view_values) = hints.project(maps(input), symbols(input));
    for (i, (name, shape)) in (input.program.vars.iter()).zip(shapes).enumerate() {
        let var = VarId::from_index(i);
        let shape = shape.unwrap_or_else(|| {
            valueless.get_or_insert_with(|| name.to_string());
            (Sort::Bool, Bounds::None)
        });
        let mut opts = *program.options();
        opts.seq_cap_room &= program.constrained_sequences().contains(&var);
        let placed = layout(var, name, shape, &program, &opts, &mut end)?;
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
    let schema = pack(vars, end);
    if let (Some(group), Some(view)) = (program.symmetry(), &input.plan.view) {
        view_order(input, group, view, &schema)?;
    }
    let view = match view.flatten() {
        Some((_, bounds)) if repr::holds_map(&bounds) => {
            return Err(DeclineReason::UnsupportedFeature {
                why: "a VIEW of a function whose domain changes".into(),
            });
        }
        // the VIEW's value occupies one slot past the state's variables
        Some(shape) => {
            let slot = VarId::from_index(input.program.vars.len());
            let mut end = Width::ZERO;
            let view = layout(
                slot,
                VIEW_SLOT,
                shape,
                &program,
                program.options(),
                &mut end,
            )?;
            Some(pack(vec![view], end))
        }
        // a run that reaches a state whose VIEW has a value then stops at it
        None => None,
    };
    let has_constraints = !input.checks.constraints.is_empty();
    let has_action_constraints = !input.checks.action_constraints.is_empty();
    let plan = LayoutPlan {
        schema,
        view,
        has_symmetry: program.symmetry().is_some(),
        has_constraints,
        has_action_constraints,
        has_pruned_checks: has_constraints || has_action_constraints,
        has_liveness: super::analysis::temporal_plan(input)
            .is_some_and(|plan| !plan.schedule.is_vacuous()),
    };
    Ok(Layout {
        program,
        plan,
        view_values,
        valueless,
    })
}

/// Only CPU layouts without a VIEW or typed model values can share symbol ranks
fn symbols(input: &CompilerInput<'_>) -> bool {
    !input.request.target().is_gpu()
        && input.plan.view.is_none()
        && input
            .names
            .iter()
            .chain(input.made_models)
            .all(|name| warpspec_value::canon::model_type(name).is_none())
}

/// How the states of `input` hold functions on several domains
fn maps(input: &CompilerInput<'_>) -> Maps {
    match input.plan.symmetry.is_some() || input.request.target().is_gpu() {
        true => Maps::Interned,
        false => Maps::Stored,
    }
}

/// Declines a VIEW whose value may tell which of a state's images it is evaluated on. TLC
/// takes the least image comparing the variables in the order of SANY's symbol table, so with
/// two variables that move, the image the compiled code takes may be another
fn view_order(
    input: &CompilerInput<'_>,
    group: &Group,
    view: &Expr,
    schema: &StateSchema,
) -> Result<(), DeclineReason> {
    let moved: Vec<bool> = schema.vars.iter().map(|v| v.repr.moved(group)).collect();
    if moved.iter().filter(|&&m| m).count() < 2 {
        return Ok(());
    }
    let program = input.program;
    let reads = ViewProjection::analyze(view, program.ops.as_slice(), program.vars.len());
    if reads.order_independent(&moved) {
        return Ok(());
    }
    Err(DeclineReason::IdentitySensitive {
        op: None,
        expr: Some(view.id()),
        why: "a VIEW with SYMMETRY that may tell which image TLC picks by the order of SANY's \
              symbol table"
            .into(),
    })
}

/// Every state variable of a check whose values no packed type holds, where [`infer_schema`]
/// stops at the first
pub(super) fn unpacked(facts: PipelineFacts<'_, '_>) -> Vec<DeclineReason> {
    let (program, hints) = facts.into_parts();
    let input = program.input();
    let tree = &input.startup.tree;
    (input
        .program
        .vars
        .iter()
        .zip(hints.project(maps(input), symbols(input)).0))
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
    (mut sort, mut bounds): (Sort, Bounds),
    program: &ProgramFacts<'_, '_>,
    opts: &CompileOptions,
    end: &mut Width,
) -> Result<VarLayout, DeclineReason> {
    let input = program.input();
    let tree = &input.startup.tree;
    // change the sort with the bounds so Append operates on the handle itself
    if !input.request.target().is_gpu()
        && opts.seq_words.is_none()
        && !opts.no_auto_widen
        && let (Sort::Function { range, .. }, Bounds::Tuple(parts)) = (&mut sort, &mut bounds)
        && let [Bounds::FiniteDomain(_), values] = parts.as_mut_slice()
        && matches!(&**range, Sort::Seq(elem) if **elem == Sort::Dynamic)
        && matches!(
            values,
            Bounds::SeqLen {
                max_len: OPEN_LEN,
                ..
            }
        )
    {
        **range = Sort::Dynamic;
        *values = Bounds::Dynamic;
    }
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
