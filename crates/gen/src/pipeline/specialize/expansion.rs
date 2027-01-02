//! How far quantifiers over known sets are unrolled, and what is tried once a program outgrows the
//! compiler

use std::rc::Rc;

use warpspec_sema::startup::{ActiveConstraint, ConstraintUse};

use super::super::control::{ControlledError, Polling};
<<<<<<< HEAD
use super::super::core_ir::{Action, CoreParts, InitStart, init_start, needs_runtime};
||||||| 3e86a7b80
use super::super::core_ir::{Action, CoreParts, needs_runtime};
=======
use super::super::core_ir::{Action, CoreParts, invariant_writes_registers};
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use super::super::schema::Layout;
use super::super::types::{DeclineReason, LowerError};
use super::outcome::Halt;
use super::{InitExpansion, MAX_UNROLL, Spec, Specialized, UNROLLS};

/// Expand Init with its own unroll limit before trying smaller search expansions.
pub(in crate::pipeline) fn unrolled<'i, 's, T>(
    layout: Rc<Layout<'i, 's>>,
    control: Polling<'_>,
    limits: impl IntoIterator<Item = usize>,
    mut finish: impl FnMut(Specialized<'i, 's>) -> Result<T, ControlledError>,
    fits: impl Fn(&T) -> bool,
    under: impl Fn(&T, &T) -> bool,
) -> Result<T, ControlledError> {
    let mut least: Option<T> = None;
    let mut large = None;
    let mut used = usize::MAX;
    let facts = layout.program();
    let constraints = &layout.input().checks.constraints;
    let counts = |c: &ActiveConstraint<'_>| !matches!(c.asks, ConstraintUse::Prunes);
    let mut expansion = if std::iter::once(facts.search.init)
        .chain(constraints.iter().map(ActiveConstraint::asked))
        .any(|e| facts.effects.at(e.id()).any())
        || constraints.iter().any(counts)
    {
        InitExpansion::UnrollOnly
    } else {
        InitExpansion::Standard
    };
    let mut init_unroll = MAX_UNROLL;
    let mut smaller_init_limits = UNROLLS.into_iter().skip(1);
    for unroll in limits {
        // a program with nothing more to loop over is as large as it was
        if used <= unroll {
            continue;
        }
        let (s, init) = loop {
            match initialize(&layout, &mut expansion, control, init_unroll) {
                Ok(initialized) => break initialized,
                Err(
                    e @ ControlledError::Lower(LowerError::Declined(DeclineReason::Expansion(_))),
                ) => {
                    let Some(smaller) = smaller_init_limits.next() else {
                        return Err(e);
                    };
                    init_unroll = smaller;
                }
                Err(e) => return Err(e),
            }
        };
        let attempt = specialize_search(layout.clone(), s, init, unroll).and_then(|made| {
            // Even if lowering overflows, a higher limit would emit the same code.
            used = made.unrolled;
            finish(made)
        });
        match attempt {
            Ok(made) => {
                if fits(&made) {
                    return Ok(made);
                }
                if least.as_ref().is_none_or(|least| under(&made, least)) {
                    least = Some(made);
                }
            }
            Err(ControlledError::Lower(LowerError::Declined(
                why @ DeclineReason::Expansion(_),
            ))) => {
                large.get_or_insert(why);
            }
            // a program that needs a set's members apart is as large as it was
            Err(ControlledError::Lower(LowerError::Declined(_)))
                if least.is_some() || large.is_some() => {}
            Err(e) => return Err(e),
        }
    }
    match (least, large) {
        (Some(made), _) => Ok(made),
        (None, Some(why)) => Err(why.into()),
        (None, None) => Err(LowerError::Internal("no limit on unrolling was tried".into()).into()),
    }
}

/// Specializes the check `layout` was laid out for into a region program, or declines it
///
/// The layout gives the sort of each state variable, which a read of it carries. The program
/// still has to pass [`verify_core`](super::super::core_ir::verify_core) before lowering
pub fn specialize<'i, 's>(layout: Layout<'i, 's>) -> Result<Specialized<'i, 's>, LowerError> {
    let state = super::super::control::PollState::default();
    let control = Polling::new(&super::super::control::Unbounded, &state);
    unrolled(
        Rc::new(layout),
        control,
        UNROLLS,
        Ok,
        |_| true,
        |_, _| false,
    )
    .map_err(ControlledError::unbounded)
}

/// Init under `layout`. Where no state gives a variable a value, a CPU search still runs an Init
/// that ends without a state or an error
fn initialize<'a>(
    layout: &'a Layout<'_, '_>,
    expansion: &mut InitExpansion,
    control: Polling<'a>,
    unroll: usize,
) -> Result<(Spec<'a>, Action), ControlledError> {
    let made = expand_init(layout, expansion, control, unroll);
    let Some(no_state) = layout.no_state() else {
        return made;
    };
    let (mut s, init) = match made {
        Ok(made) => made,
        Err(e @ ControlledError::Halted(_)) => return Err(e),
        Err(ControlledError::Lower(_)) => return Err(no_state.into()),
    };
    match init_start(&init, control)? {
        InitStart::Error => Err(DeclineReason::InitialEvaluation.into()),
        InitStart::Nothing if !layout.input().request.target().is_gpu() => {
            s.reaches_states = false;
            Ok((s, init))
        }
        InitStart::Nothing | InitStart::State => Err(no_state.into()),
    }
}

fn expand_init<'a>(
    layout: &'a Layout<'_, '_>,
    expansion: &mut InitExpansion,
    control: Polling<'a>,
    unroll: usize,
) -> Result<(Spec<'a>, Action), ControlledError> {
    let input = layout.input();
    let plan = layout.plan();
    let vars = input.program.vars.len();
    if plan.schema.vars.len() != vars {
        return Err(DeclineReason::LayoutLimit {
            var: None,
            why: format!(
                "the layout places {} variables, the program declares {vars}",
                plan.schema.vars.len()
            ),
        }
        .into());
    }
    let facts = layout.program();
    let init = facts.search.init;
    loop {
        control.check()?;
        let mut s = Spec::new(facts, plan, *expansion, control);
        s.unroll = unroll;
        match s.init(init) {
            Ok(action) => return Ok((s, action)),
            Err(ControlledError::Lower(LowerError::Declined(DeclineReason::Expansion(_))))
                if s.init_expansion == InitExpansion::CanShare =>
            {
                *expansion = InitExpansion::ShareStored;
            }
            Err(e @ ControlledError::Lower(LowerError::Declined(DeclineReason::Expansion(_)))) => {
                if *expansion != InitExpansion::UnrollOnly
                    && input.checks.constraints.is_empty()
                    && input.startup.registers.is_empty()
                {
                    let mut compact = Spec::new(facts, plan, InitExpansion::ShareStored, control);
                    compact.unroll = unroll;
                    match compact.product(init) {
                        Ok(Some(action)) => return Ok((compact, action)),
                        Err(Halt::Halted(h)) => return Err(h.into()),
                        Ok(None) | Err(_) => {}
                    }
                }
                return Err(e);
            }
            Err(e) => return Err(e),
        }
    }
}

fn specialize_search<'i, 's>(
    layout: Rc<Layout<'i, 's>>,
    mut s: Spec<'_>,
    init: Action,
    unroll: usize,
) -> Result<Specialized<'i, 's>, ControlledError> {
    let input = layout.input();
    let plan = layout.plan();
    let vars = input.program.vars.len();
    let search = &s.facts.search;
    s.unroll = unroll;
    s.unrolled = 0;
    s.freeze(&init)?;
    // with no possible projected key, Init can only prune every row or stop
    let can_expand = s.reaches_states && (input.plan.view.is_none() || plan.view.is_some());
    s.fold_spent = 0;
    let next = s.next(search, can_expand)?;
    s.fold_spent = 0;
    let invariants = s.invariants(search)?;
    let view = if !can_expand && super::super::core_ir::all_pruned(&init, s.control)? {
        None
    } else {
        s.view()?
    };
    s.fold_spent = 0;
    let live = s.live(search)?;
    s.fold_spent = 0;
    let initial = s.initial(search.init)?;
    let init_reads = s.init_reads;
    let budget = s.budget;
    let unrolled = s.unrolled;
    let (builder, stored) = s.into_stored(&input.startup.tree);
    let program = builder.finish(CoreParts {
        vars,
        init,
        initial,
        next,
        invariants,
        view,
        live,
    });
    // an otherwise valid guard may have a continuation that needs ordinary
    // enumeration. Decline it before handing the program to the verifier
    super::super::core_ir::emission::check_guards(&program).map_err(DeclineReason::from)?;
    // Init is evaluated here, but TLC checks the invariants on each state before Init goes on
    if init_reads && program.invariants.iter().any(invariant_writes_registers) {
        return Err(DeclineReason::UnsupportedEffect {
            op: None,
            why: "an Init that reads registers beside an invariant that writes them".into(),
        }
        .into());
    }
    Ok(Specialized {
        budget,
        layout,
        program,
        stored,
        unrolled,
    })
}
