//! The successor `-generate` chooses for a step

use super::checks::{check_action_constraint, check_constraint};
use crate::action::{Act, NextFault, Sink, Succ, action_states};
use crate::check::{Cursor, Stop, stop_without_verdict};
use crate::early::Known;
use crate::error::R;
use crate::eval::Machine;
use crate::value::Value;
use warpspec_abi::walk::Rng;

pub(super) fn generation_effects() -> Stop {
    Stop::Unsupported(
        "warpspec -generate cannot reproduce TLC's per-successor TLCSet/Print/PrintT side effects"
            .into(),
    )
}

pub(super) struct Draw<'a> {
    pub(super) rng: &'a mut Rng,
    pub(super) retries: &'a mut Rng,
    pub(super) refuse: bool,
    /// Whether the constraints on every candidate may run before the draw, as nothing shows it
    pub(super) classify: bool,
}

/// Keep choice and retry draws separate so pruning cannot shift a later kept-state draw. TLC
/// evaluates the choices it tries and no other, so a step has effects, or constraints that show
/// when they run, only where it has one choice
pub(super) fn generate_one(
    m: &Machine<'_>,
    cur: &[Value],
    buf: &mut Vec<Option<Value>>,
    level: u64,
    draw: Draw<'_>,
    visit: &mut impl FnMut(Vec<Value>, &Act, u64) -> R<bool>,
) -> Result<Result<u64, (NextFault, Cursor)>, Stop> {
    let mut kept = Vec::new();
    let mut other = Vec::new();
    let mut emitted = 0usize;
    for index in 0..m.actions.get().expect("startup split").len() {
        buf.fill(None);
        let mut cursor = Cursor::default();
        let mut collect = |t: Succ<'_>, act: &Act, _: &Known| {
            m.budget().tick()?;
            emitted += 1;
            let state: Vec<_> = t.iter().cloned().collect();
            // the selected check owns any error
            let eligible = draw.classify
                && matches!(check_constraint(m, &state, level + 1), Ok(true))
                && matches!(check_action_constraint(m, cur, &state, level), Ok(true));
            let _level = m.at_level(level);
            let item = (state, act.clone(), cursor.advance(act.split())?);
            if eligible {
                kept.push(item);
            } else {
                other.push(Ok(item));
            }
            Ok(true)
        };
        if let Err(e) = action_states(m, cur, buf, index, &mut Sink::new(&mut collect)) {
            if e.fault.is_refusal() {
                return Err(crate::check::stop(e.fault));
            }
            other.push(Err((e, cursor)));
        }
    }
    let next_shows = (m.prog.plan.next.as_ref()).is_some_and(|e| m.prog.uses.expr(e).observable());
    if emitted > 1 && next_shows || !draw.classify && kept.len() + other.len() > 1 {
        return Err(generation_effects());
    }
    if draw.refuse && kept.len() + other.len() > 1 {
        return Err(Stop::Unsupported("warpspec does not reproduce the draws of TLC's simulator for -seed: multiple generation candidates".into()));
    }
    let chosen = draw.rng.pick(kept.len());
    while let Some(i) = draw.retries.retry(kept.len(), other.len()) {
        let (state, act, emission) = match other.swap_remove(i) {
            Ok(pair) => pair,
            Err(fault) => return Ok(Err(fault)),
        };
        if !visit(state, &act, emission).map_err(stop_without_verdict)? {
            return Ok(Ok(0));
        }
    }
    if !kept.is_empty() {
        let (state, act, emission) = kept.swap_remove(chosen);
        visit(state, &act, emission).map_err(stop_without_verdict)?;
    }
    Ok(Ok(0))
}
