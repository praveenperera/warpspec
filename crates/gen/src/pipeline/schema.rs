//! State schema and layout selection pass
//!
//! [`infer_schema`] is the one reader of the analysis's layout hints: it maps each variable's
//! hint once to `Sort -> Bounds -> VarRepr` with a checked [`Width`] (`repr`) and drops the
//! hints, so what it returns, a [`Layout`], tells later passes only how each variable is
//! stored and what holds of every run. A hint too narrow never gives a wrong answer: every
//! store checks its value against the layout and stops the run where it does not fit.
//! Each variable's storage, evidence and place is one [`LayoutDecision`] (`decision`), and
//! [`Placement`] (`placement`) is where the lowering finds each of its leaves. A layout past a
//! checked width, or one the target cannot hold, is a [`DeclineReason::LayoutLimit`]
//!
//! For a function whose values are open sequences of handles, the default CPU layout
//! interns each sequence as a whole. An explicit sequence budget or disabled widening
//! retains checked slots for each element
//!
//! A check of no variables is not laid out as a state of zero words: TLC generates no initial
//! state from it, so one packed state of no variables would count a state TLC never has

mod decision;
mod guess;
mod placement;
mod repr;
mod sort;
mod stored;

use warpspec_abi::MAX_WORDS;
use warpspec_sema::hir::{Expr, VarId};
use warpspec_sema::projection::ViewProjection;
use warpspec_sema::startup::CompilerInput;

use self::decision::Unplaced;
pub use self::decision::{LayoutDecision, LayoutPlan, Loss, LossKind, Part, Reason, StateSchema};
pub use self::guess::{Guess, Guesses};
pub(super) use self::guess::{ROW_SITE, site_of};
pub use self::placement::{Placement, Position};
pub(super) use self::repr::length_width;
pub(crate) use self::sort::INT_SET;
pub use self::sort::{Bounds, Size, Slots, Sort, VarRepr, Width};
pub(crate) use self::stored::{
    AtomCounts, SetForm, Stored, StoredForm, StoredLayout, WORD_MEMBERS,
};
use crate::pipeline::admission::DeclineReason;
use crate::pipeline::analysis::{BoundProof, Hint, Maps, PipelineFacts, ProgramFacts, Projection};
use crate::pipeline::options::CompileOptions;
use crate::pipeline::symmetry::Group;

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
    let mut valueless = None;
    let Projection {
        vars: hinted,
        view,
        view_values,
    } = hints.project(maps(input), symbols(input));
    for (i, (name, hint)) in (input.program.vars.iter()).zip(hinted).enumerate() {
        let var = VarId::from_index(i);
        let hint = hint.unwrap_or_else(|| {
            valueless.get_or_insert_with(|| name.to_string());
            Hint {
                sort: Sort::Bool,
                bounds: Bounds::None,
                proof: BoundProof::Settled,
            }
        });
        let mut opts = *program.options();
        let constrained = program.constrained_sequences().contains(&var);
        if !constrained {
            opts.seq_cap_room = false;
            opts.wider.seq_cap = false;
        }
        vars.push(Unplaced {
            capped: constrained && !opts.cap_room(),
            ..choose(var, name, hint, constrained, &program, &opts)?
        });
    }
    let schema = StateSchema::pack(&vars)?;
    if schema.state_words > MAX_WORDS as u64 {
        return Err(DeclineReason::LayoutLimit {
            var: None,
            why: format!(
                "a state of {} words, past the {MAX_WORDS} a search holds",
                schema.state_words
            ),
        });
    }
    if let (Some(group), Some(view)) = (program.symmetry(), &input.plan.view) {
        view_order(input, group, view, &schema)?;
    }
    let view = match view.flatten() {
        Some(hint) if repr::holds_map(&hint.bounds) => {
            return Err(DeclineReason::UnsupportedFeature {
                why: "a VIEW of a function whose domain changes".into(),
            });
        }
        // the VIEW's value occupies one slot past the state's variables
        Some(hint) => {
            let slot = VarId::from_index(input.program.vars.len());
            let view = choose(slot, VIEW_SLOT, hint, false, &program, program.options())?;
            Some(StateSchema::pack(&[view])?)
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
        .zip(hints.project(maps(input), symbols(input)).vars))
    .enumerate()
    .filter_map(|(i, (name, hint))| {
        let var = VarId::from_index(i);
        let Hint { sort, bounds, .. } = hint?;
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

/// Gives the arena each set of no known size whose members the state would list, and says whether
/// there was one. The sort changes with the bounds, so that operators work on the set there
fn whole_sets(
    sort: &mut Sort,
    bounds: &mut Bounds,
    listed: &impl Fn(&Sort, &Bounds) -> bool,
) -> bool {
    let open = matches!(bounds, Bounds::SetCap { max_len, .. } if max_len.is_open());
    if open && listed(sort, bounds) {
        *sort = Sort::Dynamic;
        *bounds = Bounds::Dynamic;
        return true;
    }
    match (sort, bounds) {
        (Sort::Set(sort), Bounds::SetCap { elem, .. }) => whole_sets(sort, elem, listed),
        (Sort::Seq(sort), Bounds::SeqLen { elem: slots, .. })
        | (Sort::Function { range: sort, .. }, Bounds::Function { range: slots, .. }) => {
            // the slots have one sort, so a set in any of them moves from all
            let mut all = (**slots).clone();
            let moved = whole_sets(sort, &mut all, listed);
            if moved {
                *slots = Slots::alike(all);
            }
            moved
        }
        (Sort::Tuple(sorts), Bounds::Tuple(parts)) => (sorts.iter_mut().zip(parts))
            .fold(false, |moved, (sort, part)| {
                whole_sets(sort, part, listed) | moved
            }),
        (Sort::Record(sorts), Bounds::Record(parts)) => (sorts.values_mut())
            .zip(parts.values_mut())
            .fold(false, |moved, (sort, part)| {
                whole_sets(sort, part, listed) | moved
            }),
        _ => false,
    }
}

/// The storage of one variable, before it has a place. `constrained` where a CONSTRAINT bounds its
/// sequences
fn choose(
    var: VarId,
    name: &str,
    hint: Hint,
    constrained: bool,
    program: &ProgramFacts<'_, '_>,
    opts: &CompileOptions,
) -> Result<Unplaced, DeclineReason> {
    let Hint {
        mut sort,
        mut bounds,
        proof,
    } = hint;
    let input = program.input();
    let tree = &input.startup.tree;
    // rounds that came to rest cover every state's lengths, even where they moved an integer's
    // bound out to get there. Rounds cut off do not, and a successor a CONSTRAINT prunes may have
    // another length
    let settled = match proof {
        BoundProof::Settled | BoundProof::Widened => true,
        BoundProof::CutOff | BoundProof::Stated => false,
    };
    if !settled || constrained {
        bounds.vary_lengths();
    }
    let mut whole_sequences = false;
    // change the sort with the bounds so Append operates on the handle itself
    if !input.request.target().is_gpu()
        && opts.seq_words.is_none()
        && !opts.no_auto_widen
        && let (Sort::Function { range, .. }, Bounds::Function { range: values, .. }) =
            (&mut sort, &mut bounds)
        && matches!(&**range, Sort::Seq(elem) if **elem == Sort::Dynamic)
        && matches!(
            &**values,
            Bounds::SeqLen {
                max_len: Size::Open { .. },
                ..
            }
        )
    {
        **range = Sort::Dynamic;
        *values = Slots::alike(Bounds::Dynamic);
        whole_sequences = true;
    }
    if opts.wider.set_whole && !input.request.target().is_gpu() {
        let listed = |sort: &Sort, bounds: &Bounds| {
            let repr = repr::repr_of(sort, bounds, opts, input, tree, Some(var));
            matches!(repr, Ok((VarRepr::SparseSet { .. }, _)))
        };
        whole_sets(&mut sort, &mut bounds, &listed);
    }
    let (repr, _) = repr::repr_of(&sort, &bounds, opts, input, tree, Some(var))?;
    repr::admit(name, &bounds, &repr, opts, input.config.integers)?;
    Ok(Unplaced {
        var,
        name: name.to_string(),
        sort,
        bounds,
        proof,
        repr,
        whole_sequences,
        capped: false,
    })
}
