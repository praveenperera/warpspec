//! How far quantifiers over known sets are unrolled, and what is tried once a program outgrows the
//! compiler

use std::rc::Rc;

use super::super::control::{ControlledError, Polling};
use super::super::core_ir::{Action, CoreParts, needs_runtime};
use super::super::schema::Layout;
use super::super::types::{DeclineReason, LowerError};
use super::outcome::Halt;
use super::{InitExpansion, MAX_UNROLL, Spec, Specialized, UNROLLS};

/// What is written out of the code a program may write once
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Written {
    /// The rest of a path once in each branch of a conditional action, and the body of a short
    /// function once for each key
    Copied,
    /// As [`Self::Copied`], with the body of a long function copied for each key too
    Apart,
    /// The rest of a path once after the branches, where they join, and the body of a function
    /// in a loop
    Once,
    /// As [`Self::Once`], with a recursion no argument of which shrinks unfolded only as far as
    /// the values of its first call allow
    Shallow,
}

/// How many calls of a recursion that nothing bounds are unfolded, one limit after another, where
/// the program with all of them does not fit. Each call writes the body again, so a costly body
/// makes a function too large to compile well before the calls run out
const SHORTER_CHAINS: [usize; 2] = [16, 4];

/// Specializes the check with all code copied that may be, and with less only where no limit
/// gives a program the compiler has room for. A loop over the keys of a function may leave too
/// little known of an entry for what reads it, so a program with one that is declined is tried
/// with the entries written out. A program that does not fit and unfolds a recursion nothing
/// bounds is tried with fewer of its calls
pub(in crate::pipeline) fn unrolled<'i, 's, T>(
    layout: Rc<Layout<'i, 's>>,
    control: Polling<'_>,
    limits: impl IntoIterator<Item = usize> + Clone,
    mut finish: impl FnMut(Specialized<'i, 's>) -> Result<T, ControlledError>,
    fits: impl Fn(&T) -> bool,
    under: impl Fn(&T, &T) -> bool,
) -> Result<T, ControlledError> {
    let mut less = Less::default();
    let mut written = Written::Copied;
    let mut declined = None;
    loop {
        let made = under_limits(
            layout.clone(),
            control,
            limits.clone().into_iter(),
            ((written, None), &mut less),
            &mut finish,
            &fits,
            &under,
        );
        let why = match &made {
            Err(ControlledError::Lower(LowerError::Declined(why))) => why,
            Ok(_) | Err(_) => {
                let mut least = made?;
                for most in SHORTER_CHAINS {
                    if fits(&least) || less.chain < most {
                        break;
                    }
                    let shorter = under_limits(
                        layout.clone(),
                        control,
                        limits.clone().into_iter(),
                        ((written, Some(most)), &mut Less::default()),
                        &mut finish,
                        &fits,
                        &under,
                    );
                    match shorter {
                        Ok(made) if under(&made, &least) => least = made,
                        Ok(_) | Err(ControlledError::Lower(LowerError::Declined(_))) => {}
                        Err(e) => return Err(e),
                    }
                }
                return Ok(least);
            }
        };
        let outgrown = matches!(why, DeclineReason::Expansion(_));
        written = match written {
            Written::Copied if outgrown && less.once => Written::Once,
            Written::Copied | Written::Once if outgrown && less.shallow => Written::Shallow,
            Written::Copied if !outgrown && less.apart => {
                declined = Some(made);
                Written::Apart
            }
            // why the program with its loops is declined says more than its size without them
            Written::Apart => return declined.unwrap_or(made),
            Written::Copied | Written::Once | Written::Shallow => return made,
        };
    }
}

/// What a program that is declined may gain by being written in another way
#[derive(Default)]
struct Less {
    /// [`Written::Apart`], which is not smaller but knows more
    apart: bool,
    /// [`Written::Once`]
    once: bool,
    /// [`Written::Shallow`]
    shallow: bool,
    /// How many calls of one recursion nothing bounds were around the last unfolded
    chain: usize,
}

/// Expand Init with its own unroll limit before trying smaller search expansions. `less`
/// takes what may help a program `written` is declined for
fn under_limits<'i, 's, T>(
    layout: Rc<Layout<'i, 's>>,
    control: Polling<'_>,
    limits: impl Iterator<Item = usize>,
    ((written, chain), less): ((Written, Option<usize>), &mut Less),
    mut finish: impl FnMut(Specialized<'i, 's>) -> Result<T, ControlledError>,
    fits: impl Fn(&T) -> bool,
    under: impl Fn(&T, &T) -> bool,
) -> Result<T, ControlledError> {
    let mut least: Option<T> = None;
    let mut large = None;
    let mut used = usize::MAX;
    let facts = layout.program();
    let mut expansion = if std::iter::once(facts.search.init)
        .chain(layout.input().checks.constraints.iter().map(|c| c.expr))
        .any(|e| facts.effects.at(e.id()).any())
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
        let (mut s, init) = loop {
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
        s.written = written;
        s.chain = chain;
        let parts = searched(&layout, &mut s, init, unroll);
        less.apart |= s.walks_keys;
        less.once |= s.copies;
        less.shallow |= s.deepens;
        less.chain = less.chain.max(s.chained);
        if let Err(ControlledError::Lower(LowerError::Declined(DeclineReason::Expansion(_)))) =
            &parts
        {
            // a limit that unrolls all that was unrolled so far runs out at the same place
            used = s.unrolled;
        }
        let made = parts.and_then(|parts| specialized(layout.clone(), s, parts));
        let attempt = made.and_then(|made| {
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

/// Init under `layout`, unless no state gives a variable a value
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
    Err(match made {
        Ok((s, init)) if super::super::core_ir::init_only_fails(&init, s.tree, control)? => {
            DeclineReason::InitialEvaluation.into()
        }
        Err(e @ ControlledError::Halted(_)) => e,
        Ok(_) | Err(ControlledError::Lower(_)) => no_state.into(),
    })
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

/// The parts of the program `s` specializes after the Init it already walked
fn searched(
    layout: &Layout<'_, '_>,
    s: &mut Spec<'_>,
    init: Action,
    unroll: usize,
) -> Result<CoreParts, ControlledError> {
    let input = layout.input();
    let plan = layout.plan();
    let vars = input.program.vars.len();
    let search = &s.facts.search;
    s.unroll = unroll;
    s.unrolled = 0;
    s.freeze(&init)?;
    // with no possible projected key, Init can only prune every row or stop
    let can_expand = input.plan.view.is_none() || plan.view.is_some();
    s.fold_spent = 0;
    let next = s.next(search, can_expand)?;
    s.fold_spent = 0;
    let invariants = s.invariants(search)?;
    let view = if !can_expand && super::super::core_ir::all_pruned(&init, s.tree, s.control)? {
        None
    } else {
        s.view()?
    };
    s.fold_spent = 0;
    let live = s.live(search)?;
    s.parts_shown()?;
    Ok(CoreParts {
        vars,
        init,
        next,
        invariants,
        view,
        live,
    })
}

fn specialized<'i, 's>(
    layout: Rc<Layout<'i, 's>>,
    s: Spec<'_>,
    parts: CoreParts,
) -> Result<Specialized<'i, 's>, ControlledError> {
    let init_reads = s.init_reads;
    let budget = s.budget;
    let unrolled = s.unrolled;
    let (builder, stored) = s.into_stored(&layout.input().startup.tree);
    let program = builder.finish(parts);
    // an otherwise valid guard may have a continuation that needs ordinary
    // enumeration. Decline it before handing the program to the verifier
    super::super::core_ir::emission::check_guards(&program).map_err(DeclineReason::from)?;
    // a run replays Init's effects, and recovering a trace replays them again from the
    // registers startup left, which an Init that reads one would see differently
    if init_reads && needs_runtime(&program) {
        return Err(DeclineReason::UnsupportedEffect {
            op: None,
            why: "an Init that reads a register, with effects the run replays".into(),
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
