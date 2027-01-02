//! The prints and register writes a run does before its search

use warpspec_abi::InitEffect;
use warpspec_lir::build::{BuildResult, ModuleBuilder, StagedVal};
use warpspec_lir::ir::{HostFn, Int, Particle, RecoveryEffects, Revisits, Tableau, Ty};
use warpspec_sema::startup::{CompilerInput, StartupRegister};
use warpspec_value::canon::{CanonValue, Node, Reader, write_tlc};

use super::super::core_ir::{
    CoreProgram, Effect, InitAction, Shown, ShownPart, Stmt, action_needs_runtime,
    checks_with_effects, each_search_stmt, needs_runtime,
};
use super::super::types::DeclineReason;
use super::walk::write_text;
use super::{init, temporal_plan, unsupported};

/// What the program does with the checker's runtime: Init's effects `rt_start` does again,
/// each at its place in Init's order, and how the search must run
pub(in crate::pipeline) struct RuntimePlan {
    start: Vec<(InitEffect, StartEffect)>,
    pub(super) one_worker: bool,
    pub(super) prints: bool,
    pub(super) recovery: RecoveryEffects,
}

/// One effect `rt_start` does
enum StartEffect {
    Set(i64, i64),
    Print(Vec<String>),
}

/// What TLC writes an operand of a print of Init as
fn printed(shown: &Shown<CanonValue>) -> String {
    let mut out = String::new();
    for part in shown.parts() {
        match part {
            ShownPart::Text(text) => out.push_str(text),
            ShownPart::Value(v) => {
                write_tlc(&Reader, v, &mut out).expect("writing to a String never fails");
            }
        }
    }
    out
}

/// The runtime the program calls, or none when it calls none. `through` holds the last
/// number of each slot's effects, as Core numbered them across the slots
pub(in crate::pipeline) fn runtime_plan(
    program: &CoreProgram,
    input: &CompilerInput<'_>,
    init: &init::InitStates,
    through: &[u64],
) -> Result<Option<RuntimePlan>, DeclineReason> {
    if !needs_runtime(program) {
        return Ok(None);
    }
    let int = |v: &CanonValue| match v.node() {
        Node::Int(i) => Some(i64::from(i)),
        Node::Bool(_)
        | Node::Str(_)
        | Node::Model(_)
        | Node::Set(_)
        | Node::Seq(_)
        | Node::Rec(_)
        | Node::Fun(_) => None,
    };
    let index = |k: &StartupRegister| match k {
        StartupRegister::Index(i) => Some(*i),
        StartupRegister::Named(_) => None,
    };
    // the search starts from the registers startup left; one holding no integer is never
    // read as the search runs (the specializer declines that read), so it is left out
    let mut start: Vec<(InitEffect, StartEffect)> = input
        .startup
        .registers
        .iter()
        .filter_map(|(k, v)| {
            let v = v.as_ref().ok().and_then(int)?;
            Some((InitEffect::Own(0), StartEffect::Set(index(k)?, v)))
        })
        .collect();
    let seeds = start.len();
    for (at, e) in &init.start {
        start.push((
            *at,
            match e {
                InitAction::WriteRegister { key: k, value: v } => match (index(k), int(v)) {
                    (Some(i), Some(v)) => StartEffect::Set(i, v),
                    (Some(_) | None, Some(_) | None) => {
                        return Err(DeclineReason::UnsupportedEffect {
                            op: None,
                            why: "an Init that sets a register to no integer, which the run \
                                  replays"
                                .into(),
                        });
                    }
                },
                InitAction::Print { label, value } => {
                    StartEffect::Print(vec![printed(label), printed(value)])
                }
                InitAction::PrintT { value } => StartEffect::Print(vec![printed(value)]),
            },
        ));
    }
    // Init finishes before workers start, and a search that only reads sees the registers it
    // left, so only search writes serialize the workers; `prints` is the search's alone, as
    // `rt_start` replays Init's before the workers start and the host reads those from it
    let mut search_writes = false;
    let mut prints = false;
    each_search_stmt(program, &mut |s| {
        if let Stmt::Effect { effect, .. } = s {
            match effect {
                Effect::WriteRegister { .. } => search_writes = true,
                Effect::Print { .. } | Effect::PrintT { .. } => prints = true,
            }
        }
    });
    let last = through.last().copied().unwrap_or(0);
    let through = if last == 0 {
        Vec::new()
    } else {
        through
            .iter()
            .map(|&cut| {
                // recovering a trace through the last numbered effect does every one
                if cut == last {
                    Ok(warpspec_abi::trace_recovery::ALL_NUMBERED_EFFECTS)
                } else {
                    u32::try_from(cut).map_err(|_| unsupported("too many effects in Next"))
                }
            })
            .collect::<Result<_, _>>()?
    };
    Ok(Some(RuntimePlan {
        start,
        one_worker: search_writes,
        prints,
        recovery: RecoveryEffects {
            seeds,
            // the specializer declines an Init that reads a register when the run replays it
            init_reads: false,
            through,
            checks: checks_with_effects(program),
            revisits: revisits(program, input),
        },
    }))
}

/// What decides the states TLC expands again, where Next or a constraint shows it
fn revisits(program: &CoreProgram, input: &CompilerInput<'_>) -> Option<Revisits> {
    if !program.next.iter().any(|s| action_needs_runtime(&s.body)) {
        return None;
    }
    let schedule = temporal_plan(input)?.schedule;
    let tableaux: Vec<Tableau> = (schedule.solutions)
        .iter()
        .filter(|s| !s.particles.is_empty())
        .map(|s| Tableau {
            init: s.init_particles,
            safety: s.safety,
            particles: s
                .particles
                .iter()
                .map(|p| Particle {
                    literals: p.literals.clone(),
                    blocked: p.blocked,
                    next: p.next.clone(),
                    accepting: p.accepting,
                })
                .collect(),
        })
        .collect();
    (!tableaux.is_empty()).then(|| Revisits {
        counters: schedule.counters.clone(),
        tableaux,
    })
}

/// `rt_start`: Init's effects in Init's order, each numbered by its place there
pub(in crate::pipeline) fn rt_start(
    out: &mut ModuleBuilder,
    plan: &RuntimePlan,
) -> BuildResult<()> {
    out.func("rt_start", Ty::Int(Int::U64), false, |f| {
        let mut b = f.body();
        let on = || StagedVal::bool(true);
        for (at, e) in &plan.start {
            match e {
                StartEffect::Set(i, v) => b.host_stmt(
                    HostFn::RegSet,
                    vec![
                        on(),
                        StagedVal::u64(at.number()),
                        StagedVal::u64(0),
                        StagedVal::i64(*i),
                        StagedVal::i64(*v),
                    ],
                )?,
                StartEffect::Print(parts) => {
                    let tok = b.let_val(
                        "tok",
                        StagedVal::host(
                            HostFn::PrBegin,
                            vec![on(), StagedVal::u64(at.number()), StagedVal::u64(0)],
                        )?,
                    )?;
                    for (k, part) in parts.iter().enumerate() {
                        if k > 0 {
                            b.assign_local(
                                &tok,
                                StagedVal::host(HostFn::PrNext, vec![tok.get(), on()])?,
                            )?;
                        }
                        write_text(&mut b, &tok, part)?;
                    }
                    b.host_stmt(HostFn::PrEnd, vec![tok.get(), on()])?;
                }
            }
        }
        b.ret(StagedVal::u64(0))
    })?;
    Ok(())
}
