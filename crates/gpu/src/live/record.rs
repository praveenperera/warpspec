//! Recording the state graph level by level, with Init's states checked in Init's order

use std::borrow::Cow;
use std::collections::HashSet;

use warpspec_lir::meta::{
    AtomPhase, InitCutoff, InitItem, InitPropCheck, LIVE_TRAPPED, PrunedFail, Stop,
};

use crate::Totals;
use crate::abi::{
    ERR_DEADLOCK, ERR_ENCODING, ERR_INIT, ERR_INVARIANT, ERR_TABLE_FULL, LIVE_FULL, inv_code,
};
use crate::error::LiveError;
use crate::live::product::{Band, State};
use crate::live::{LiveDevice, RecCtl, Verdict, checker};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Order {
    Up,
    Down,
}

fn failures(c: &RecCtl, kind: usize) -> Option<(u64, u64)> {
    let (lo, hi) = c.act_minmax[kind];
    (hi != 0).then_some((lo, hi))
}

/// Refuses the recording when an atom trapped, before any of its codes is read as an atom's error
fn refuse_trap(codes: impl IntoIterator<Item = u64>) -> Result<(), LiveError> {
    if codes.into_iter().any(|c| c == u64::from(LIVE_TRAPPED)) {
        return Err(checker("evaluating a liveness atom trapped on the device"));
    }
    Ok(())
}

pub(super) fn record<D: LiveDevice>(
    run: &mut State<D>,
    tot: &mut Totals,
    deadlock: bool,
) -> Result<Option<Verdict>, LiveError> {
    let live = run.live;
    let meta = run.meta;
    let slots = run.dev.slots();
    let check_capacity = |err: u64| -> Result<(), LiveError> {
        if err & LIVE_FULL == ERR_TABLE_FULL {
            return Err(LiveError::TableFull { slots });
        }
        if err & LIVE_FULL != 0 {
            return Err(checker(format!(
                "the liveness recording outgrew the safety search's sizes (error bits {err:#x})"
            )));
        }
        if err & ERR_INIT != 0 {
            return Err(checker("two initial states share a fingerprint"));
        }
        Ok(())
    };
    let stop = |c: &RecCtl| -> Result<Option<Verdict>, LiveError> {
        check_capacity(c.err)?;
        Ok((c.err & (ERR_INVARIANT | ERR_DEADLOCK | ERR_ENCODING) != 0)
            .then(|| Verdict::Stopped(Stop::new(c.err, inv_code(u64::from(c.inv_key))))))
    };
    let atom = |base: u32, code: u64, phase: AtomPhase| {
        Verdict::AtomError(live.atom_error(base, code as u32, phase))
    };

    // Init, in Init's order, at ids 0..n_init.
    run.dev.reset_act_mins()?;
    let n_init = u64::from(run.n_init);
    run.dev.seed(n_init)?;
    let c = run.dev.read_rec_ctl()?;
    // Capacity or duplicate-fingerprint errors abort before reading per-state Init arrays.
    check_capacity(c.err)?;
    tot.init = c.states;
    tot.distinct = tot.init;
    let init_err = run.dev.read_init_err(n_init)?;
    refuse_trap(
        init_err
            .chunks(3)
            .flat_map(|e| e.iter().take(2))
            .map(|&c| c.into()),
    )?;
    let sw = live.state_words();
    let init_bits = if !live.init.is_empty() && n_init > 0 {
        run.dev.read_init_sbits(n_init, sw)?
    } else {
        Cow::Borrowed(&[][..])
    };

    // Walk kept and pruned initial states in Init's generation order (`init_at`), checking
    // temporal state atoms first, then invariants and initial-state PROPERTY predicates as
    // TLC does. A temporal atom's error (`AtomPhase::Initial`) goes to the CPU, which replays
    // TLC's second pass over Init.
    let mut seen_ids = HashSet::with_capacity(n_init as usize);
    let mut kept_seen: u64 = 0;
    let init = meta.init_evidence().map_err(checker)?;
    if init_err.len() != n_init as usize * 3
        || (!live.init.is_empty() && init_bits.len() != n_init as usize * sw)
        || run.kept_id.iter().any(|&id| id >= n_init as usize)
    {
        return Err(checker("invalid Init liveness tables"));
    }
    let codes: Vec<_> = run.kept_id.iter().map(|&id| init_err[3 * id + 2]).collect();
    let codes = init.invariants(&codes).map_err(checker)?;
    let cutoff = |at: u32, distinct: usize| InitCutoff {
        generated: (u64::from(at) + 1).min(meta.init_generated),
        distinct: distinct as u64,
    };
    let apply_cutoff = |tot: &mut Totals, cut: InitCutoff, kept: u64| {
        tot.gen_all = cut.generated;
        tot.gen_in = kept;
        tot.distinct = cut.distinct;
        tot.depth = 1;
    };
    for (at, item) in init.items() {
        match item {
            InitItem::Kept(i) => {
                let id = run.kept_id[i];
                if !seen_ids.insert(id) {
                    continue;
                }
                kept_seen += 1;
                let cut = cutoff(at, seen_ids.len());
                let temp_err = init_err[3 * id];
                let state_err = init_err[3 * id + 1];
                let inv = codes[i];
                if temp_err != 0 {
                    return Ok(Some(atom(0, u64::from(temp_err), AtomPhase::Initial)));
                }
                if inv != 0 {
                    apply_cutoff(tot, cut, kept_seen);
                    return Ok(Some(Verdict::Stopped(Stop::in_init(
                        ERR_INVARIANT,
                        inv,
                        cut,
                    ))));
                }
                if !live.init.is_empty() {
                    let bits = &init_bits[id * sw..(id + 1) * sw];
                    match live.check_init_props(bits, state_err) {
                        InitPropCheck::Holds => {}
                        InitPropCheck::Violated(k) => {
                            apply_cutoff(tot, cut, kept_seen);
                            return Ok(Some(Verdict::InitialViolated {
                                property: live.init[k].0.clone(),
                                at: item,
                            }));
                        }
                        // `temp_err == 0` guarantees every ordinary temporal atom succeeded,
                        // so any error here is in a PROPERTY's initial predicate.
                        InitPropCheck::Error(e) => {
                            apply_cutoff(tot, cut, kept_seen);
                            return Ok(Some(atom(0, u64::from(e), AtomPhase::Init(cut))));
                        }
                    }
                }
                if state_err != 0 {
                    return Ok(Some(atom(0, u64::from(state_err), AtomPhase::Initial)));
                }
            }
            InitItem::Pruned(j) => {
                let cut = cutoff(at, seen_ids.len());
                match init.pruned()[j] {
                    PrunedFail::Invariant(inv) => {
                        apply_cutoff(tot, cut, kept_seen);
                        return Ok(Some(Verdict::Stopped(Stop::in_init(
                            ERR_INVARIANT,
                            inv,
                            cut,
                        ))));
                    }
                    PrunedFail::Truncated => {
                        apply_cutoff(tot, cut, kept_seen);
                        return Ok(Some(Verdict::Stopped(Stop::in_init(ERR_ENCODING, 0, cut))));
                    }
                    PrunedFail::Property {
                        index: k,
                        error: is_err,
                    } => {
                        if is_err {
                            let Some(&(_, a)) = live.init.get(k) else {
                                return Err(LiveError::Failed(format!(
                                    "out-of-range pruned initial property index {k}"
                                )));
                            };
                            apply_cutoff(tot, cut, kept_seen);
                            return Ok(Some(atom(0, u64::from(a + 1), AtomPhase::Init(cut))));
                        }
                        let Some((name, _)) = live.init.get(k) else {
                            return Err(LiveError::Failed(format!(
                                "out-of-range pruned initial property index {k}"
                            )));
                        };
                        apply_cutoff(tot, cut, kept_seen);
                        return Ok(Some(Verdict::InitialViolated {
                            property: name.clone(),
                            at: item,
                        }));
                    }
                }
            }
        }
    }
    if let Some(v) = stop(&c)? {
        return Ok(Some(v));
    }

    let (mut lo, mut hi) = (0u64, c.states);
    let mut edges = 0u64;
    while lo < hi {
        tot.depth += 1;
        tot.widest = tot.widest.max(hi - lo);
        run.dev.reset_act_mins()?;
        run.dev.expand(lo, hi - lo, deadlock)?;
        let c = run.dev.read_rec_ctl()?;
        tot.gen_all = meta.init_generated + c.gen_all;
        tot.gen_in = meta.init_states() as u64 + c.gen_in;
        tot.distinct = c.states;
        let stopped = stop(&c)?;
        let depth = tot.depth;
        let unordered = |a: String, b: String| {
            Verdict::Unordered(format!("at depth {depth} one step {a} and another {b}"))
        };
        // Step failure key: 2k + 1 violates `[][A]_v` conjunct k, 2k + 2 errs in it.
        let step = |key: u64| {
            let (name, at) = &live.action[((key - 1) / 2) as usize];
            if (key - 1).is_multiple_of(2) {
                format!("violates {name}")
            } else {
                format!(
                    "fails evaluating liveness atom {}",
                    live.atom_name(live.state_atoms, at + 1)
                )
            }
        };
        let atom_err_msg = |base: u32, x: u64| {
            format!(
                "fails evaluating liveness atom {}",
                live.atom_name(base, x as u32)
            )
        };
        let step_err = failures(&c, 1);
        let state_err = failures(&c, 2);
        // a level's greatest code, which no atom's code can hide
        refuse_trap(
            [step_err, state_err]
                .into_iter()
                .flatten()
                .map(|(_, hi)| hi),
        )?;
        // TLC evaluates an atom no tableau reads on a state only as it expands the state, an
        // order the recording keeps no record of.
        if let Some((a, b)) = state_err
            && !(live.only_found_on_admission(a as u32) && live.only_found_on_admission(b as u32))
        {
            return Ok(Some(Verdict::Unordered(format!(
                "at depth {depth} a new state {}, which TLC evaluates only as it expands the state",
                atom_err_msg(0, a)
            ))));
        }
        if let Some(v) = stopped {
            if let Some((a, _)) = failures(&c, 0) {
                return Ok(Some(unordered(step(a), "stops the search".into())));
            }
            if let Some((a, _)) = step_err {
                return Ok(Some(unordered(
                    atom_err_msg(live.state_atoms, a),
                    "stops the search".into(),
                )));
            }
            if let Some((a, _)) = state_err {
                return Ok(Some(unordered(
                    atom_err_msg(0, a),
                    "stops the search".into(),
                )));
            }
            return Ok(Some(v));
        }
        if let Some((a, b)) = failures(&c, 0) {
            return Ok(Some(if a != b {
                unordered(step(a), step(b))
            } else {
                Verdict::Unordered(format!(
                    "at depth {depth} a step {}, and TLC counts the states only up to the first that does",
                    step(a)
                ))
            }));
        }
        if let (Some((a, _)), Some((b, _))) = (step_err, state_err) {
            return Ok(Some(unordered(
                atom_err_msg(live.state_atoms, a),
                atom_err_msg(0, b),
            )));
        }
        for (found, base) in [(step_err, live.state_atoms), (state_err, 0)] {
            if let Some((a, b)) = found {
                return Ok(Some(if a == b {
                    atom(base, a, AtomPhase::Search)
                } else {
                    unordered(atom_err_msg(base, a), atom_err_msg(base, b))
                }));
            }
        }
        let e_hi = c.edges;
        run.bands_push(Band {
            states: (lo as u32, hi as u32),
            edges: (edges as u32, e_hi as u32),
        });
        edges = e_hi;
        (lo, hi) = (hi, c.states);
    }
    run.n = hi as u32;
    run.m = edges as u32;
    Ok(None)
}
