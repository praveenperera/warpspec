//! The kernels beyond the BFS levels on the host simulator: the checks on pruned states a
//! search folds in, the counterexample kernels (`ws_tr_*`) against the slot functions as the
//! interpreter runs them, and the simulation kernels (`ws_sim_*`) against the CPU's walks,
//! the interpreter stepping cu/sim.cuh's generator, and its fixed seeded counts

use super::*;
use crate::trace::{NO_SITE, TRUNCATED_SITE};
use warpspec_abi::TracedBuild;
use warpspec_abi::trace_recovery::TraceSlots;
use warpspec_lir::traced::{Event, Outcome, TraceWalk};
use warpspec_lir::{VerifiedModule, VerifyError};

/// Verdict modules with checks on pruned successors
fn models_checking_pruned() -> Vec<(String, VerifiedModule)> {
    packed::corpus()
        .iter()
        .filter(|(_, m, _)| m.meta.pruned_lowered)
        .map(|(n, m, _)| (n.clone(), m.clone()))
        .collect()
}

/// The u32s of the u32 array `a` of `n` elements
fn u32s(mc: &Machine, a: u64, n: u64) -> Vec<u32> {
    mc.mem
        .words(a, n.div_ceil(2))
        .into_iter()
        .flat_map(|w| [w as u32, (w >> 32) as u32])
        .take(n as usize)
        .collect()
}

// ---- pruned checks in the search

/// trace_pruned's Inv fails only at x = 4, which CONSTRAINT x <= 3 prunes: the kernels of a
/// module lowered with the checks stop on it as TLC does, one lowered without them is no
/// verdict module and emits only as a probe, and every model that checks pruned states
/// searches as the interpreter does
#[test]
fn pruned_checks_fold_into_the_search() {
    let target = Target::new(89).expect("sm_89");
    let (m, dropped) = packed::recorded("trace_pruned").expect("trace_pruned");
    assert_eq!(
        verify(dropped.clone().into_module()),
        Err(VerifyError::DroppedPrunedChecks)
    );
    assert!(crate::emit_skipping_pruned_checks(&gpu(&dropped), target).is_ok());

    assert!(m.meta.pruned_lowered && crate::emit(&gpu(&m), target).is_ok());
    let p = ptx(&m);
    let levels = ptx_search(&m, &p, 400, 0, u64::MAX);
    let (st, _) = levels.last().and_then(Clone::clone).expect("a last level");
    assert_eq!(st[3], ERR_INVARIANT, "{levels:?}");
    assert_eq!(st[4], 0xffff_ffff - 1, "Inv is code 1");
    // the search lowered without the checks passes the same states
    let clean = ptx_search(&dropped, &ptx(&dropped), 400, 0, u64::MAX);
    assert!(
        clean.iter().flatten().all(|(st, _)| st[3] == 0),
        "{clean:?}"
    );

    let mut compared = 0;
    for (name, m) in models_checking_pruned() {
        let it = Interp::new(&m).expect("an interpreter");
        let p = ptx(&m);
        let dl = m.meta.check_deadlock;
        let want = interp_search(&m, &it, 400, dl);
        let got = ptx_search(&m, &p, 400, u64::from(dl) * abi::FLAG_DEADLOCK, u64::MAX);
        assert_eq!(got, want, "{name}");
        compared += 1;
    }
    assert!(compared >= 20, "{compared} models");
}

// ---- the counterexample kernels

/// One build that pruned an invariant's failure: its code, slot, cursor and the copies TLC
/// counts
#[derive(Clone, Debug, PartialEq, Eq)]
struct PrunedRec {
    code: u32,
    slot: u32,
    after_kids: u32,
    from: Vec<u64>,
}

/// What the trace kernels give for one state
#[derive(Clone, Debug, PartialEq, Eq)]
struct Traced {
    fp: u64,
    code: u32,
    /// (slot, successor, fingerprint, invariant code), in emission order
    kept: Vec<(u32, Vec<u64>, u64, u32)>,
    generated: u32,
    over: u32,
    /// The overflow site the build at `over` left, `TRUNCATED_SITE` for a sequence its
    /// pruned successor cut short, `NO_SITE` for none
    site: u64,
    pruned: Vec<PrunedRec>,
}

/// The slot functions as the interpreter runs them, in `successors`' order, written apart
/// from the kernels' loop; `None` where a call panics
fn interp_traced(m: &Module, it: &Interp, s: &[u64]) -> Option<Traced> {
    let fam = match it.constant("FAM") {
        Some(Value::Int(_, v)) => Some(*v as usize),
        _ => None,
    };
    let has = |f: &str| m.func(f).is_some();
    let famw = fam.unwrap_or(1).max(1);
    let words = |v: &[u64]| state(v);
    let call = |f: &str, args: &mut [Value]| -> Option<Value> {
        match it.call(f, args, None) {
            Ok(v) => Some(v),
            Err(interp::Error::Panic(_)) => None,
            Err(e) => panic!("{f}: {e}"),
        }
    };
    let one = |f: &str, v: &[u64]| call(f, &mut [words(v)]).map(|v| scalar(&v));
    let mut out = Traced {
        fp: one("fingerprint", s)?,
        code: one("invariants_hold", s)? as u32,
        kept: Vec::new(),
        generated: 0,
        over: u32::MAX,
        site: NO_SITE,
        pruned: Vec::new(),
    };
    let (trunc, prop) = (m.meta.pruned_truncated, m.meta.pruned_property);
    // (r, successor, cursor before the build) of each build
    let mut builds: Vec<(u32, u32, Vec<u64>, Vec<u64>)> = Vec::new();
    let mask = call("enabled", &mut [words(s)])?;
    for (w, word) in words_of(&mask).into_iter().enumerate() {
        let mut bits = word;
        while bits != 0 {
            let k = w as u32 * 64 + bits.trailing_zeros();
            bits &= bits - 1;
            let kv = Value::Int(Int::U32, i128::from(k));
            if has("cursor_done") {
                let mut cursor = vec![0u64; famw];
                loop {
                    let mut args = [words(s), words(s), kv.clone(), words(&cursor)];
                    let r = scalar(&call("build", &mut args)?) as u32;
                    builds.push((k, r, words_of(&args[1]), cursor.clone()));
                    cursor = words_of(&args[3]);
                    if call("cursor_done", &mut [words(&cursor)])?.bits()? != 0 {
                        break;
                    }
                }
            } else {
                let mut args = [words(s), words(s), kv];
                let r = scalar(&call("build", &mut args)?) as u32;
                builds.push((k, r, words_of(&args[1]), vec![0; famw]));
            }
        }
    }
    let mut sink_overflow = false;
    let mut stopped = None;
    for (k, r, t, from) in builds {
        let before = out.generated;
        let mut representative_failed = false;
        // a count past MULT_MAX packs as 0: one copy, and an overflow
        let dec = warpspec_abi::decode_build(r);
        let j = dec.copies;
        if dec.outcome != warpspec_abi::BuildOutcome::Disabled {
            out.generated = warpspec_abi::saturating_copies_add(out.generated, j);
        }
        if dec.outcome == warpspec_abi::BuildOutcome::Built {
            let fp = one("fingerprint", &t)?;
            let code = one("invariants_hold", &t)? as u32;
            representative_failed = code != 0;
            for _ in 0..j {
                out.kept.push((k, t.clone(), fp, code));
            }
        }
        // the first build that overflows or cuts a pruned sequence short names the overflow,
        // as host/src/generated.rs's `overflow_action` names it; a count past MULT_MAX on a
        // build no check of which failed names FORK_SITE
        if dec.stops_search() && out.over == warpspec_abi::NO_SLOT {
            out.over = k;
            out.site = dec.overflow_site(t[0]);
        }
        let mut pruned_stopped = false;
        if dec.outcome == warpspec_abi::BuildOutcome::Constrained && has("pruned") {
            let kv = Value::Int(Int::U32, i128::from(k));
            let code = scalar(&call("pruned", &mut [words(s), kv, words(&from)])?) as u32;
            representative_failed = code != 0;
            pruned_stopped = code != 0;
            if trunc != 0 && code == trunc {
                if out.over == warpspec_abi::NO_SLOT {
                    out.over = k;
                    out.site = TRUNCATED_SITE;
                }
            } else if code != 0 && code & prop == 0 {
                out.pruned.push(PrunedRec {
                    code,
                    slot: k,
                    after_kids: out.kept.len() as u32,
                    from,
                });
            }
        }
        // traces keep the fork site even when the failing representative settles the verdict
        sink_overflow |= dec.outcome == warpspec_abi::BuildOutcome::Overflow
            || (dec.fork_overflow && !representative_failed);
        // the pipeline's search returns at the first failure, but trace kernels
        // enumerate the entire state, including the build that failed before generation
        if stopped.is_none() && (sink_overflow || pruned_stopped) {
            let mut prefix = out.clone();
            let this_site = dec.overflow_site(t[0]);
            if dec.outcome == warpspec_abi::BuildOutcome::Overflow
                && this_site != warpspec_abi::GENERATED_SITE
                && this_site != warpspec_abi::INCOMPLETE_SITE
            {
                prefix.generated = before;
            }
            stopped = Some((prefix, sink_overflow));
        }
    }
    let (search, overflow) = stopped
        .as_ref()
        .map_or((&out, sink_overflow), |(t, o)| (t, *o));
    agrees_with_successors(m, it, s, search, overflow).unwrap_or_else(|e| panic!("{s:x?}: {e}"));
    Some(out)
}

fn words_of(v: &Value) -> Vec<u64> {
    words(v)
}

/// The three trace kernels on state `s` alone, each launched as the host does: count, then
/// emit from offsets that leave a gap before the state's records
fn ptx_traced(p: &Ptx, w: u64, famw: u64, s: &[u64]) -> Option<Traced> {
    let mut mc = Machine::new(p);
    let cur = mc.mem.buffer(w);
    mc.mem.write_words(cur, s);
    let (fp, code) = (mc.mem.buffer(1), mc.mem.buffer(1));
    sim(mc.launch("ws_tr_eval", &[cur, 1, fp, code], 1))?;
    let (fp, code) = (mc.mem.words(fp, 1)[0], u32s(&mc, code, 1)[0]);
    let counts: Vec<u64> = (0..4).map(|_| mc.mem.buffer(1)).collect();
    let site = mc.mem.buffer(1);
    sim(mc.launch(
        "ws_tr_count",
        &[cur, 1, counts[0], counts[1], counts[2], site, counts[3]],
        1,
    ))?;
    let [kids, generated, over, npruned] = [0, 1, 2, 3].map(|k| u32s(&mc, counts[k], 1)[0] as u64);
    let site = mc.mem.words(site, 1)[0];
    // records go from index 2 on, so an offset the kernel ignores would show
    let (at, pat) = (2u64, 3u64);
    let n = at + kids;
    let pn = pat + npruned;
    let (first, pfirst) = (mc.mem.buffer(1), mc.mem.buffer(1));
    mc.mem.write_words(first, &[at]);
    mc.mem.write_words(pfirst, &[pat]);
    let out = mc.mem.buffer(n * w);
    let (fps, codes, slots) = (
        mc.mem.buffer(n),
        mc.mem.buffer(n.div_ceil(2)),
        mc.mem.buffer(n.div_ceil(2)),
    );
    let (pcode, pslot, pafter, pit) = (
        mc.mem.buffer(pn.div_ceil(2)),
        mc.mem.buffer(pn.div_ceil(2)),
        mc.mem.buffer(pn.div_ceil(2)),
        mc.mem.buffer(pn * famw),
    );
    sim(mc.launch(
        "ws_tr_emit",
        &[
            cur, 1, first, out, fps, codes, slots, pfirst, pcode, pslot, pafter, pit,
        ],
        1,
    ))?;
    let states = mc.mem.words(out, n * w);
    let (fps, codes, slots) = (
        mc.mem.words(fps, n),
        u32s(&mc, codes, n),
        u32s(&mc, slots, n),
    );
    let kept = (at..n)
        .map(|i| {
            let i = i as usize;
            let t = states[i * w as usize..(i + 1) * w as usize].to_vec();
            (slots[i], t, fps[i], codes[i])
        })
        .collect();
    let (pcodes, pslots, pafters, pits) = (
        u32s(&mc, pcode, pn),
        u32s(&mc, pslot, pn),
        u32s(&mc, pafter, pn),
        mc.mem.words(pit, pn * famw),
    );
    let pruned = (pat..pn)
        .map(|i| {
            let i = i as usize;
            PrunedRec {
                code: pcodes[i],
                slot: pslots[i],
                after_kids: pafters[i],
                from: pits[i * famw as usize..(i + 1) * famw as usize].to_vec(),
            }
        })
        .collect();
    Some(Traced {
        fp,
        code,
        kept,
        generated: generated as u32,
        over: over as u32,
        site,
        pruned,
    })
}

/// The oracle's builds give what `successors` gives: the same successors in the same order,
/// its count, an overflow where it overflows and each pruned failure once per copy
fn agrees_with_successors(
    m: &Module,
    it: &Interp,
    s: &[u64],
    t: &Traced,
    sink_overflow: bool,
) -> Result<(), String> {
    let mut rec = Rec::default();
    let Some(n) = interp_call(it, "successors", s, Some(&mut rec)) else {
        return Ok(());
    };
    let kept: Vec<Vec<u64>> = t.kept.iter().map(|k| k.1.clone()).collect();
    if kept != rec.emitted {
        return Err(format!("successors {:x?} vs {kept:x?}", rec.emitted));
    }
    if u64::from(t.generated) != scalar(&n) || u64::from(t.generated) != rec.generated {
        return Err(format!("generated {} vs {}", t.generated, scalar(&n)));
    }
    let (trunc, prop) = (m.meta.pruned_truncated, m.meta.pruned_property);
    let mut inv: Vec<u32> = rec
        .pruned
        .iter()
        .copied()
        .filter(|&c| !(trunc != 0 && c == trunc) && c & prop == 0)
        .collect();
    inv.dedup();
    let mut mine: Vec<u32> = t.pruned.iter().map(|p| p.code).collect();
    mine.dedup();
    if inv != mine {
        return Err(format!("pruned codes {inv:?} vs {mine:?}"));
    }
    if rec.overflow != sink_overflow {
        return Err(format!(
            "overflow {} vs expected {sink_overflow}",
            rec.overflow
        ));
    }
    Ok(())
}

/// A mixed invariant uses separate checked indexes for its effect and its ordinary
/// overflow. Its assertion, false result and successful branches keep their own codes
#[test]
fn trace_kernels_preserve_runtime_effect_order() {
    let m = model("runtime_effect");
    let it = Interp::new(&m).expect("an interpreter");
    let p = ptx(&m);
    let codes = [
        0,
        warpspec_abi::INV_EVAL_ERROR | 3,
        warpspec_abi::INV_OVERFLOW | 2,
        warpspec_abi::INV_OVERFLOW | 3,
        3,
        0,
    ];
    for (x, code) in codes.into_iter().enumerate() {
        // the set's one member occupies bit 3, above x
        let s = [8 | x as u64];
        let want = interp_traced(&m, &it, &s).expect("interpreter trace");
        assert_eq!(want.code, code, "x = {x}");
        assert_eq!(want.kept[0].3, codes[(x + 1) % codes.len()]);
        assert_eq!(ptx_traced(&p, m.meta.words, 1, &s), Some(want), "x = {x}");
    }
}

/// The trace kernels give every model's successors in `successors`' order with their slots,
/// fingerprints and codes, and the pruned ones that fail an invariant with their slots and
/// cursors, on reachable states and on flipped ones
#[test]
fn trace_kernels_match_the_slot_functions() {
    let mut all = models();
    all.extend(
        models_checking_pruned()
            .into_iter()
            .map(|(n, m)| (n, m.into())),
    );
    let (mut checked, mut with_pruned, mut families, mut cursors) = (0, 0, 0, 0);
    for (name, m) in all {
        let it = Interp::new(&m).expect("an interpreter");
        let p = ptx(&m);
        let famw = match it.constant("FAM") {
            Some(Value::Int(_, v)) => (*v as u64).max(1),
            _ => 1,
        };
        for s in sample(&m, &it, 25) {
            let want = interp_traced(&m, &it, &s);
            if let Some(t) = &want {
                with_pruned += usize::from(!t.pruned.is_empty());
                cursors += t
                    .pruned
                    .iter()
                    .filter(|p| p.from.iter().any(|&w| w != 0))
                    .count();
            }
            let got = ptx_traced(&p, m.meta.words, famw, &s);
            assert_eq!(got, want, "{name} {s:x?}");
            checked += 1;
        }
        families += usize::from(m.func("cursor_done").is_some());
    }
    assert!(checked > 1500, "{checked} states");
    assert!(
        with_pruned >= 10,
        "{with_pruned} states with pruned failures"
    );
    assert!(families >= 2, "{families} models with families");
    assert!(
        cursors >= 10,
        "{cursors} pruned records from a nonzero cursor"
    );
}

/// trace_pruned from x = 3: Up(1) and Up(2) both reach past the CONSTRAINT and fail Inv, so
/// the state keeps nothing and reports both pruned builds, slot by slot
#[test]
fn trace_kernels_report_trace_pruned_s_pruned_successors() {
    let m = model("trace_pruned");
    let it = Interp::new(&m).expect("an interpreter");
    let x = |s: &[u64]| (s[0] >> 11) & 3;
    let s = sample(&m, &it, 20)
        .into_iter()
        .find(|s| x(s) == 3)
        .expect("a reachable x = 3");
    let got = ptx_traced(&ptx(&m), m.meta.words, 1, &s).expect("no trap");
    assert_eq!((got.kept.len(), got.generated, got.over), (0, 2, u32::MAX));
    let pruned: Vec<(u32, u32)> = got.pruned.iter().map(|p| (p.code, p.slot)).collect();
    assert_eq!(pruned, [(1, 0), (1, 1)]);
}

/// Locate the cursor of the first build on `slot` that stops the search
fn failing_cursor(m: &Module, it: &Interp, s: &[u64], slot: u32) -> Vec<u64> {
    let kv = Value::Int(Int::U32, i128::from(slot));
    if m.func("cursor_done").is_none() {
        let mut args = [state(s), state(s), kv];
        let r = scalar(&it.call("build", &mut args, None).expect("build runs")) as u32;
        assert!(
            warpspec_abi::decode_build(r).stops_search(),
            "slot {slot} finished without stopping the search"
        );
        return vec![0];
    }
    let famw = match it.constant("FAM") {
        Some(Value::Int(_, v)) => (*v as usize).max(1),
        _ => panic!("missing FAM constant for trace fault cursor"),
    };
    let mut cursor = vec![0u64; famw];
    for _ in 0..100_000 {
        let mut args = [state(s), state(s), kv.clone(), state(&cursor)];
        let r = scalar(&it.call("build", &mut args, None).expect("build runs")) as u32;
        if warpspec_abi::decode_build(r).stops_search() {
            return cursor;
        }
        cursor = words_of(&args[3]);
        if it
            .call("cursor_done", &mut [state(&cursor)], None)
            .expect("cursor_done runs")
            .bits()
            .expect("bool")
            != 0
        {
            panic!("slot {slot} finished without stopping the search");
        }
    }
    panic!("slot {slot} did not terminate within cursor bound");
}

/// Use the verifier's uniform fault ABI for scalar and cursor slots
fn fault_code(m: &Module, it: &Interp, s: &[u64], slot: u32) -> u32 {
    let cursor = failing_cursor(m, it, s, slot);
    let mut args = [
        state(s),
        Value::Int(Int::U32, i128::from(slot)),
        state(&cursor),
    ];
    scalar(
        &it.call(warpspec_lir::traced::TRACE_FAULT_FN, &mut args, None)
            .expect("fault runs"),
    ) as u32
}

/// pruning_fault: x = 0 keeps x' = 1 and hits state CONSTRAINT Assert (FAULT_ASSERT |
/// FAULT_CONSTRAINT = 7) on x' = 2; x = 1 hits ACTION_CONSTRAINT div-by-zero (FAULT_EVAL |
/// FAULT_ACTION_CONSTRAINT | FAULT_MODULE = 26, the Integers module raising it) on x' = 3
/// and prunes x' = 4 cleanly. Each names the host's `GENERATED_SITE`, as TLC counted the
/// successor before its CONSTRAINT raised
#[test]
fn trace_kernels_cover_pruning_faults() {
    let m = model("pruning_fault");
    assert_eq!(m.meta.tlc_action_ids, [0, 0, 1, 1]);
    let it = Interp::new(&m).expect("an interpreter");
    let p = ptx(&m);

    let s0 = [0u64];
    let want0 = interp_traced(&m, &it, &s0).expect("interp x = 0");
    let got0 = ptx_traced(&p, m.meta.words, 1, &s0).expect("ptx x = 0");
    assert_eq!(got0, want0);
    // the host's `generated::GENERATED_SITE`
    const GENERATED_SITE: u64 = u64::MAX - 5;
    assert_eq!(
        (got0.kept.len(), got0.generated, got0.site),
        (1, 2, GENERATED_SITE)
    );
    assert_ne!(got0.over, u32::MAX);
    assert_eq!(
        fault_code(&m, &it, &s0, got0.over),
        3 | 4,
        "FAULT_ASSERT | FAULT_CONSTRAINT"
    );

    let s1 = [1u64];
    let want1 = interp_traced(&m, &it, &s1).expect("interp x = 1");
    let got1 = ptx_traced(&p, m.meta.words, 1, &s1).expect("ptx x = 1");
    assert_eq!(got1, want1);
    assert_eq!(
        (got1.kept.len(), got1.generated, got1.site),
        (0, 2, GENERATED_SITE)
    );
    assert_ne!(got1.over, u32::MAX);
    assert_eq!(
        fault_code(&m, &it, &s1, got1.over),
        2 | 8 | 16,
        "FAULT_EVAL | FAULT_ACTION_CONSTRAINT | FAULT_MODULE"
    );
}

#[test]
fn cardinality_faults_distinguish_argument_and_size_errors() {
    use warpspec_abi::FaultKind;
    let m = model("cardinality_fault");
    let it = Interp::new(&m).unwrap();
    let p = ptx(&m);
    for (x, kind) in [
        (0, FaultKind::ModuleError),
        (1, FaultKind::EvalError),
        (2, FaultKind::EvalError),
        (3, FaultKind::EvalError),
        (4, FaultKind::EvalError),
        (5, FaultKind::EvalError),
        (6, FaultKind::EvalError),
        (7, FaultKind::EvalError),
        (8, FaultKind::ModuleError),
        (9, FaultKind::EvalError),
        (10, FaultKind::EvalError),
        (11, FaultKind::ModuleError),
        // comparing the singleton's nested set forces the mixed literal at x = 12
        (12, FaultKind::EvalError),
        (13, FaultKind::EvalError),
        (14, FaultKind::EvalError),
        (15, FaultKind::EvalError),
        (16, FaultKind::EvalError),
        (17, FaultKind::ModuleError),
        (18, FaultKind::ModuleError),
        (19, FaultKind::EvalError),
    ] {
        let s = [x];
        let got = ptx_traced(&p, m.meta.words, 1, &s).unwrap();
        assert_eq!(got, interp_traced(&m, &it, &s).unwrap());
        assert_eq!(got.generated, 1);
        assert!(got.kept.is_empty());
        let code = fault_code(&m, &it, &s, got.over);
        assert_eq!(FaultKind::from_code(code), Some(kind), "x = {x}");
    }
}

/// abi_faults covers every `warpspec_abi::FaultKind` class (`AssertFalse`, `EvalError`,
/// `ModuleError`, `ConstraintError`, `ActionConstraintError`, `EncodingLimit`) across both
/// the PTX trace kernels and the LIR interpreter.
#[test]
fn trace_kernels_cover_all_abi_fault_kinds() {
    use warpspec_abi::{FaultCause, FaultKind, GENERATED_SITE, NO_SITE, NO_SLOT};

    let m = model("abi_faults");
    let it = Interp::new(&m).expect("an interpreter");
    let p = ptx(&m);

    // x = 0: clean kept successor, no overflow
    let s0 = [0u64];
    let want0 = interp_traced(&m, &it, &s0).expect("interp x = 0");
    let got0 = ptx_traced(&p, m.meta.words, 1, &s0).expect("ptx x = 0");
    assert_eq!(got0, want0);
    assert_eq!(
        (got0.kept.len(), got0.over, got0.site),
        (1, NO_SLOT, NO_SITE)
    );

    let cases: [(u64, FaultKind, Option<u64>); 6] = [
        (1, FaultKind::AssertFalse, Some(0)),
        (2, FaultKind::EvalError, Some(0)),
        (3, FaultKind::ModuleError, Some(0)),
        (
            4,
            FaultKind::ConstraintError(FaultCause::AssertFalse),
            Some(GENERATED_SITE),
        ),
        (
            5,
            FaultKind::ActionConstraintError(FaultCause::ModuleError),
            Some(GENERATED_SITE),
        ),
        (6, FaultKind::EncodingLimit, None),
    ];
    for (x, expected_kind, expected_site) in cases {
        let s = [x];
        let want = interp_traced(&m, &it, &s).expect("interp");
        let got = ptx_traced(&p, m.meta.words, 1, &s).expect("ptx");
        assert_eq!(got, want, "x = {x}");
        assert_ne!(got.over, NO_SLOT, "x = {x}");
        let code = fault_code(&m, &it, &s, got.over);
        assert_eq!(
            FaultKind::from_code(code),
            Some(expected_kind),
            "x = {x}, code = {code}"
        );
        assert_eq!(code, expected_kind.to_code(), "x = {x}");
        if let Some(site) = expected_site {
            assert_eq!(got.site, site, "x = {x}");
        } else {
            assert!(
                matches!(
                    warpspec_abi::classify_site(got.site),
                    warpspec_abi::SiteRef::Table(_)
                ),
                "x = {x}: expected table site, got {}",
                got.site
            );
        }
    }

    // Verify FAULT_UNKNOWN round-trips identically through LIR lowering, LIR interpreter, and PTX
    // trace kernels alongside FAULT_MODULE.
    let unk_m = unknown_fault(&m);
    let unk_it = Interp::new(&unk_m).expect("an interpreter");
    let unk_p = ptx(&unk_m);
    let s3 = [3u64];
    let want3 = interp_traced(&unk_m, &unk_it, &s3).expect("interp x = 3");
    let got3 = ptx_traced(&unk_p, unk_m.meta.words, 1, &s3).expect("ptx x = 3");
    assert_eq!(got3, want3);
    let code3 = fault_code(&unk_m, &unk_it, &s3, got3.over);
    assert_eq!(FaultKind::from_code(code3), Some(FaultKind::UnknownError));
    assert_eq!(code3, FaultKind::UnknownError.to_code());
}

/// Exercise an unknown evaluation fault at the failing build of the ABI fixture
fn unknown_fault(base: &VerifiedModule) -> VerifiedModule {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal},
        ir::{Int, Pass, Ty},
    };
    let mut m = base.clone().into_module();
    let mut b = ModuleBuilder::new();
    let state = Ty::Array(Box::new(Ty::Int(Int::U64)), m.meta.words);
    b.func("fault", Ty::Int(Int::U32), false, |f| {
        f.param("s", state.clone(), Pass::Ref)?;
        f.param("t", state, Pass::RefMut)?;
        f.param("k", Ty::Int(Int::U32), Pass::Value)?;
        f.param(
            "it",
            Ty::Array(Box::new(Ty::Int(Int::U64)), 1),
            Pass::RefMut,
        )?;
        f.body().ret(StagedVal::u32(
            warpspec_abi::FaultKind::UnknownError.to_code(),
        ))
    })
    .unwrap();
    *m.funcs.iter_mut().find(|f| f.name == "fault").unwrap() = b.finish().unwrap().funcs.remove(0);
    verify(m).unwrap()
}

/// wide_fork from x = 0 and from x = 2 forks 2^30 copies of one successor, past what `build`
/// packs: the kernels keep or check one copy and name the slot as the overflow, as
/// `successors` emits one copy and reports overflow only if the representative passes
#[test]
fn trace_kernels_count_a_wide_fork_once_and_overflow() {
    let m = model("wide_fork");
    let it = Interp::new(&m).expect("an interpreter");
    let p = ptx(&m);
    let x = |s: &[u64]| s[0] & 3;
    let states = sample(&m, &it, 20);
    // (x, successors kept, pruned failures)
    for (at, kept, pruned) in [(0, 1, 0), (2, 0, 1)] {
        let s = states
            .iter()
            .find(|s| x(s) == at)
            .unwrap_or_else(|| panic!("a reachable x = {at}"));
        let got = ptx_traced(&p, m.meta.words, 1, s).expect("no trap");
        assert_eq!(
            (got.kept.len(), got.generated, got.over, got.pruned.len()),
            (kept, 1, 0, pruned),
            "x = {at}"
        );
        // no check failed, so the successor's first word is no site
        assert_eq!(got.site, TraceSlots::FORK_SITE, "x = {at}");
        let mut rec = Rec::default();
        interp_call(&it, "successors", s, Some(&mut rec)).expect("successors runs");
        assert_eq!((rec.generated, rec.overflow), (1, pruned == 0), "x = {at}");
    }
}

/// sum_count from x = 0 keeps 2^30 - 1 copies in each of four slots and 5 in a fifth, 2^32 + 1
/// in all, which once wrapped to a count of 1 that the emit pass wrote past: the count pass
/// holds kept successors and what `successors` returns at `u32::MAX`, which the host
/// (`warpspec_trace::twopass::Counted::new`) refuses before it lays out the emit pass's
/// buffers, and names no overflow, since every build fits in `build`'s packing
///
/// The model lives in ptx/fixtures/count_only, which the sweeps over every model skip: none
/// could expand 2^32 successors
#[test]
fn trace_count_saturates_kept_successors_past_a_u32() {
    let m = model("sum_count");
    let p = ptx(&m);
    let mut mc = Machine::new(&p);
    // the model's one initial state, x = 0
    let cur = mc.mem.buffer(m.meta.init.len() as u64);
    mc.mem.write_words(cur, &m.meta.init);
    let counts: Vec<u64> = (0..4).map(|_| mc.mem.buffer(1)).collect();
    let site = mc.mem.buffer(1);
    sim(mc.launch(
        "ws_tr_count",
        &[cur, 1, counts[0], counts[1], counts[2], site, counts[3]],
        1,
    ))
    .expect("no trap");
    let got = [0, 1, 2, 3].map(|k| u32s(&mc, counts[k], 1)[0]);
    // kids, generated, over, npruned
    assert_eq!(got, [u32::MAX, u32::MAX, u32::MAX, 0]);
    assert_eq!(mc.mem.words(site, 1)[0], NO_SITE);
}

/// trace_familycut from Init: copy i = 0 of Next's `\E i` appends past s's CONSTRAINT cap,
/// and copy i = 1 then divides by zero. The count kernel names the cut, the first build the
/// walk meets, with TRUNCATED_SITE, as the CPU runner names it, so the host widens the cap's
/// room rather than report the later error as TLC's
#[test]
fn trace_kernels_name_a_cut_before_a_later_error() {
    let m = model("trace_familycut");
    let it = Interp::new(&m).expect("an interpreter");
    let famw = match it.constant("FAM") {
        Some(Value::Int(_, v)) => (*v as u64).max(1),
        _ => 1,
    };
    let s = m.meta.init[..m.meta.words as usize].to_vec();
    let got = ptx_traced(&ptx(&m), m.meta.words, famw, &s).expect("no trap");
    assert_eq!(Some(&got), interp_traced(&m, &it, &s).as_ref());
    assert_eq!((got.over, got.site), (0, TRUNCATED_SITE), "{got:?}");
    assert!(got.kept.is_empty(), "{got:?}");
}

/// lazy_union: Init generates 3 states (2 distinct); from <<0,0>> (word 0), built
/// {<<1,1>>, <<5,5>>} precedes lazy (5..5) \X (5..5) so slot 0 fails Inv at <<1,1>> and
/// <<5,5>> repeats in slots 1 and 2; from <<2,2>> (word 66), <<2,2>> repeats in slots 3 and
/// 4; Inv's lazy-filter ENABLED witness passes on both initial states without evaluating
/// <<TRUE>>[5]
#[test]
fn trace_kernels_preserve_lazy_union_repeats_order_and_filter_witness() {
    let m = model("lazy_union");
    assert_eq!(m.meta.init_generated, 3);
    assert_eq!(m.meta.init, [0, 66]);
    let it = Interp::new(&m).expect("an interpreter");
    let p = ptx(&m);

    // <<0,0>> -> slots 0 (<<1,1>>, fails Inv), 1 (<<5,5>>, ok), 2 (<<5,5>>, ok repeat)
    let got0 = ptx_traced(&p, m.meta.words, 1, &[0]).expect("no trap");
    assert_eq!(Some(&got0), interp_traced(&m, &it, &[0]).as_ref());
    assert_eq!((got0.code, got0.generated, got0.over), (0, 3, u32::MAX));
    let slots0: Vec<(u32, u64, u32)> = got0
        .kept
        .iter()
        .map(|(slot, st, _, code)| (*slot, st[0], *code))
        .collect();
    assert_eq!(slots0, [(0, 33, 1), (1, 165, 0), (2, 165, 0)]);

    // <<2,2>> -> slots 3 and 4 both emit <<2,2>> (word 66, ok)
    let got2 = ptx_traced(&p, m.meta.words, 1, &[66]).expect("no trap");
    assert_eq!(Some(&got2), interp_traced(&m, &it, &[66]).as_ref());
    assert_eq!((got2.code, got2.generated, got2.over), (0, 2, u32::MAX));
    let slots2: Vec<(u32, u64, u32)> = got2
        .kept
        .iter()
        .map(|(slot, st, _, code)| (*slot, st[0], *code))
        .collect();
    assert_eq!(slots2, [(3, 66, 0), (4, 66, 0)]);
}

/// pruned_cup: from x = 0 (word 0), `Left` (slot 0) and `Right` (slot 1) build a union over
/// a lazy intersection TLC fails to list, which the CONSTRAINT prunes before any fingerprint
/// forces it, so neither raises its error, and only `Kept` (slot 2) emits x = 2 (word 2)
#[test]
fn trace_kernels_prune_a_lazy_union_before_forcing_it() {
    let m = model("pruned_cup");
    assert_eq!(m.meta.init, [0]);
    let it = Interp::new(&m).expect("an interpreter");
    let got = ptx_traced(&ptx(&m), m.meta.words, 1, &[0]).expect("no trap");
    assert_eq!(Some(&got), interp_traced(&m, &it, &[0]).as_ref());
    assert_eq!((got.code, got.generated, got.over), (0, 3, u32::MAX));
    let slots: Vec<(u32, u64, u32)> = got
        .kept
        .iter()
        .map(|(slot, st, _, code)| (*slot, st[0], *code))
        .collect();
    assert_eq!(slots, [(2, 2, 0)]);
}

/// cdot_sites from each initial state: the composition's first action divides by zero from
/// x = 0, y = 0, which leaves the generator's composition site, and Part leaves y unassigned
/// from x = 1, which leaves its incomplete site. The kernels name each site as the slot
/// functions do, so the host tells TLC's general error and its incomplete successor apart
/// from the rest of Next's errors
#[test]
fn trace_kernels_name_a_composition_error_and_an_incomplete_successor() {
    // the host's `generated::INCOMPLETE_SITE` and `generated::COMPOSED_SITE`
    const INCOMPLETE_SITE: u64 = u64::MAX - 3;
    const COMPOSED_SITE: u64 = u64::MAX - 4;
    let m = model("cdot_sites");
    let it = Interp::new(&m).expect("an interpreter");
    let p = ptx(&m);
    let w = m.meta.words as usize;
    let mut seen = Vec::new();
    for s in m.meta.init.chunks_exact(w) {
        let (x, y) = (s[0] & 31, s[0] >> 5 & 31);
        let got = ptx_traced(&p, m.meta.words, 1, s).expect("no trap");
        assert_eq!(
            Some(&got),
            interp_traced(&m, &it, s).as_ref(),
            "x = {x}, y = {y}"
        );
        let want = match (x, y) {
            (0, 0) => (0, COMPOSED_SITE),
            (0, _) => (u32::MAX, NO_SITE),
            _ => (3, INCOMPLETE_SITE),
        };
        assert_eq!((got.over, got.site), want, "x = {x}, y = {y}: {got:?}");
        seen.push((x, y));
    }
    seen.sort_unstable();
    assert_eq!(seen, [(0, 0), (0, 1), (1, 0), (1, 1)]);
}

/// generated_site from each initial state: A's successor fails to fingerprint its lazy y from
/// x = 0, B's fails the CONSTRAINT from x = 1 and C's the ACTION_CONSTRAINT from x = 2, each
/// an error TLC raises once it has counted the successor generated. The kernels name the
/// generated site as the slot functions do, so the host counts that successor as TLC does
#[test]
fn trace_kernels_name_an_error_on_a_generated_successor() {
    // the host's `generated::GENERATED_SITE`
    const GENERATED_SITE: u64 = u64::MAX - 5;
    let m = model("generated_site");
    let it = Interp::new(&m).expect("an interpreter");
    let p = ptx(&m);
    let w = m.meta.words as usize;
    let mut seen = Vec::new();
    for s in m.meta.init.chunks_exact(w) {
        let x = s[0] & 31;
        let got = ptx_traced(&p, m.meta.words, 1, s).expect("no trap");
        assert_eq!(Some(&got), interp_traced(&m, &it, s).as_ref(), "x = {x}");
        assert_eq!(
            (got.over, got.site),
            (x as u32, GENERATED_SITE),
            "x = {x}: {got:?}"
        );
        seen.push(x);
    }
    seen.sort_unstable();
    assert_eq!(seen, [0, 1, 2]);
}

// ---- the simulation kernels

const GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;
const SEG: u64 = 32;

fn mix(z: u64) -> u64 {
    let z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

fn below(r: &mut u64, n: u64) -> u64 {
    let mut next = || {
        *r = r.wrapping_add(GAMMA);
        mix(*r)
    };
    let mut x = next();
    let mut lo = x.wrapping_mul(n);
    if lo < n {
        let t = n.wrapping_neg() % n;
        while lo < t {
            x = next();
            lo = x.wrapping_mul(n);
        }
    }
    ((u128::from(x) * u128::from(n)) >> 64) as u64
}

/// How a walk ended, as the kernels' five words give it: status, steps, generated, error
/// bits and code
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ended {
    status: u32,
    steps: u64,
    generated: u64,
    err: u32,
    code: u32,
}

/// Behavior `id` on the interpreter, cu/sim.cuh's walk written apart from the kernels: its
/// end and its states
fn interp_walk(
    m: &Module,
    it: &Interp,
    seed_mix: u64,
    id: u64,
    depth: u64,
    deadlock: bool,
) -> (Ended, Vec<Vec<u64>>) {
    let w = m.meta.words as usize;
    let init: Vec<&[u64]> = m.meta.init.chunks(w).collect();
    let mut rng = seed_mix ^ mix(id.wrapping_add(GAMMA));
    let mut s = init[below(&mut rng, init.len() as u64) as usize].to_vec();
    let mut path = vec![s.clone()];
    let mut e = Ended {
        status: 0,
        steps: 0,
        generated: 0,
        err: 0,
        code: 0,
    };
    let (trunc, prop) = (m.meta.pruned_truncated, m.meta.pruned_property);
    while e.steps < depth {
        let mut rec = Rec::default();
        let n = interp_call(it, "successors", &s, Some(&mut rec)).expect("no panic");
        let (mut code, mut kept, mut pick) = (0, 0u64, None);
        let mut ovf = false;
        let mut stop_gen = 0u64;
        // a branch of `m` copies records its `m` pruned events at one `at_gen`, so each one
        // after the failing one moves the stop back to an earlier copy
        let mut tail: Option<u64> = None;
        for &ev in &rec.events {
            let at = match ev {
                RecEvent::Overflow { at_gen }
                | RecEvent::Pruned { at_gen, .. }
                | RecEvent::Emit { at_gen, .. } => at_gen,
            };
            if tail.is_some_and(|g| g != at || !matches!(ev, RecEvent::Pruned { .. })) {
                tail = None;
            }
            match ev {
                RecEvent::Overflow { at_gen } => {
                    if !ovf && code == 0 {
                        ovf = true;
                        stop_gen = at_gen;
                    }
                }
                RecEvent::Pruned { code: c, at_gen } => {
                    if tail.is_some() {
                        stop_gen -= 1;
                    } else if !ovf && code == 0 {
                        if trunc != 0 && c == trunc {
                            ovf = true;
                            stop_gen = at_gen;
                            tail = Some(at_gen);
                        } else if c & prop == 0 && c != 0 {
                            code = c;
                            stop_gen = at_gen;
                            tail = Some(at_gen);
                        }
                    }
                }
                RecEvent::Emit { idx, at_gen } => {
                    let t = &rec.emitted[idx];
                    if !ovf && code == 0 {
                        let c =
                            scalar(&interp_call(it, "invariants_hold", t, None).expect("no panic"))
                                as u32;
                        if c != 0 {
                            code = c;
                            stop_gen = at_gen;
                        }
                    }
                    kept += 1;
                    if kept == 1 || below(&mut rng, kept) == 0 {
                        pick = Some(t.clone());
                    }
                }
            }
        }
        e.generated += if ovf || code != 0 {
            stop_gen
        } else {
            rec.generated
        };
        let mut err = 0;
        if ovf {
            err |= ERR_ENCODING as u32;
        }
        if code != 0 {
            err |= ERR_INVARIANT as u32;
        }
        if (scalar(&n) == 0 || kept == 0) && !ovf && code == 0 && deadlock {
            err |= ERR_DEADLOCK as u32;
        }
        if err != 0 {
            (e.status, e.err, e.code) = (2, err, code);
            return (e, path);
        }
        let Some(t) = pick else {
            e.status = 1;
            return (e, path);
        };
        s = t;
        e.steps += 1;
        path.push(s.clone());
    }
    e.status = 1;
    (e, path)
}

/// A run's totals (completed, steps, generated, deepest) and its lowest failing behavior
type Run = ((u64, u64, u64, u64), Option<(u64, Ended)>);

fn interp_run(m: &Module, it: &Interp, traces: u64, depth: u64, seed: u64, dl: bool) -> Run {
    let mut t = (0, 0, 0, 0);
    for id in 0..traces {
        let (e, _) = interp_walk(m, it, mix(seed), id, depth, dl);
        if e.status == 2 {
            t.2 += e.generated;
            return (t, Some((id, e)));
        }
        t = (t.0 + 1, t.1 + e.steps, t.2 + e.generated, t.3.max(e.steps));
    }
    (t, None)
}

fn walk_of(w: &[u64]) -> Ended {
    Ended {
        status: w[3] as u32,
        steps: w[2],
        generated: w[1],
        err: (w[3] >> 32) as u32,
        code: w[4] as u32,
    }
}

/// The run as warpspec-cuda's simulator drives the kernels, chunk by chunk, `SEG` steps a
/// launch until no walk of the chunk runs
fn ptx_run(m: &Module, p: &Ptx, traces: u64, depth: u64, seed: u64, dl: bool, chunk: u64) -> Run {
    let w = m.meta.words;
    let n_init = m.meta.init.len() as u64 / w;
    let mut mc = Machine::new(p);
    let init = mc.mem.buffer(m.meta.init.len() as u64);
    mc.mem.write_words(init, &m.meta.init);
    let cur = mc.mem.buffer(chunk * w);
    let walks = mc.mem.buffer(chunk * 5);
    let (stop, alive) = (mc.mem.buffer(1), mc.mem.buffer(1));
    let mut t = (0, 0, 0, 0);
    let mut base = 0;
    while base < traces {
        let n = chunk.min(traces - base);
        mc.mem.write_words(stop, &[u64::MAX]);
        let args = [init, n_init, mix(seed), base, n, cur, walks];
        sim(mc.launch("ws_sim_start", &args, n)).expect("the start runs");
        for launch in 0.. {
            assert!(launch <= depth.div_ceil(SEG), "walks still running");
            mc.mem.zero(alive, 1);
            let args = [cur, walks, n, depth, SEG, u64::from(dl), stop, alive, 0];
            sim(mc.launch("ws_sim_walk", &args, n)).expect("the walks run");
            if mc.mem.words(alive, 1)[0] == 0 {
                break;
            }
        }
        let rows = mc.mem.words(walks, n * 5);
        let low = mc.mem.words(stop, 1)[0];
        for r in rows.chunks(5).take(low.min(n) as usize).map(walk_of) {
            assert_eq!(r.status, 1, "a walk below the lowest failing one");
            t = (t.0 + 1, t.1 + r.steps, t.2 + r.generated, t.3.max(r.steps));
        }
        if low != u64::MAX {
            let r = walk_of(&rows[low as usize * 5..low as usize * 5 + 5]);
            t.2 += r.generated;
            return (t, Some((base + low, r)));
        }
        base += n;
    }
    (t, None)
}

/// `ws_sim_replay` of behavior `id`: its states and its end
fn ptx_replay(
    m: &Module,
    p: &Ptx,
    seed: u64,
    id: u64,
    depth: u64,
    dl: bool,
) -> (Ended, Vec<Vec<u64>>) {
    let w = m.meta.words;
    let mut mc = Machine::new(p);
    let init = mc.mem.buffer(m.meta.init.len() as u64);
    mc.mem.write_words(init, &m.meta.init);
    let n_init = m.meta.init.len() as u64 / w;
    let (path, out) = (mc.mem.buffer((depth + 1) * w), mc.mem.buffer(5));
    let args = [init, n_init, mix(seed), id, depth, u64::from(dl), path, out];
    sim(mc.launch("ws_sim_replay", &args, 1)).expect("the replay runs");
    let e = walk_of(&mc.mem.words(out, 5));
    let states = mc.mem.words(path, (e.steps + 1) * w);
    (e, states.chunks(w as usize).map(<[u64]>::to_vec).collect())
}

fn sim_ptx(m: &Module) -> Ptx {
    let o = warpspec_lir::opt::optimize(m);
    crate::sim::module(&o, Target::new(89).expect("sm_89")).expect("the simulation kernels")
}

/// The walks of host/src/simulate.rs `seeded_counts_are_fixed` and cuda/tests/sim.rs, whatever
/// the chunk, and the failing behavior's replay
#[test]
fn simulation_walks_the_cpu_s_behaviors() {
    let m = model("trace_diehard");
    let p = sim_ptx(&m);
    let dl = m.meta.check_deadlock;
    let run = ptx_run(&m, &p, 2000, 30, 7, dl, 2000);
    let ((completed, _, generated, _), failed) = run;
    let (id, e) = failed.expect("the jugs reach 4 gallons");
    assert_eq!((id, u64::from(e.err)), (141, ERR_INVARIANT));
    assert_eq!(completed, 141);
    assert_eq!(generated + m.meta.init_generated, 25537);
    for chunk in [7, 64, 142] {
        assert_eq!(
            ptx_run(&m, &p, 2000, 30, 7, dl, chunk),
            run,
            "chunk {chunk}"
        );
    }
    let (walk, states) = ptx_replay(&m, &p, 7, id, e.steps + 1, dl);
    assert_eq!((walk.steps, walk.code), (e.steps, e.code));
    // the walk's states, and the CPU's trace adds the successor that failed
    assert_eq!(states.len() + 1, 27);
    let it = Interp::new(&m).expect("an interpreter");
    assert_eq!(
        interp_walk(&m, &it, mix(7), id, e.steps + 1, dl),
        (walk, states)
    );

    let m = model("trace_deadlock");
    let p = sim_ptx(&m);
    let (_, failed) = ptx_run(&m, &p, 50, 100, 1, m.meta.check_deadlock, 16);
    assert_eq!(failed.map(|f| u64::from(f.1.err)), Some(ERR_DEADLOCK));
}

/// The kernels walk the interpreter's behaviors, pruned failures included: trace_pruned stops
/// on Inv at a pruned x = 4, with no deadlock where the CONSTRAINT prunes every successor
#[test]
fn simulation_matches_the_interpreter() {
    let mut runs = 0;
    for (name, traces, depth, seed) in [
        ("trace_pruned", 50, 10, 7),
        ("pruned_seq_prop", 40, 20, 3),
        ("pruned_kept_trace", 40, 20, 5),
        ("trace_overflow", 50, 100, 3),
        ("trace_twoinv", 50, 30, 2),
        ("trace_missionaries", 40, 30, 1),
        ("pruned_family", 40, 10, 4),
        ("sim_pruned_copies", 4, 2, 1),
        ("ewd998_n3", 20, 40, 1),
    ] {
        let m = model(name);
        let it = Interp::new(&m).expect("an interpreter");
        let p = sim_ptx(&m);
        for dl in [false, true] {
            let want = interp_run(&m, &it, traces, depth, seed, dl);
            assert_eq!(
                ptx_run(&m, &p, traces, depth, seed, dl, 16),
                want,
                "{name} {dl}"
            );
            if let Some((id, e)) = want.1 {
                let (got, _) = ptx_replay(&m, &p, seed, id, depth, dl);
                assert_eq!(got, e, "{name}: the replay of {id}");
            }
            runs += 1;
        }
        if name == "trace_pruned" {
            let (_, e) = want_failure(&interp_run(&m, &it, traces, depth, seed, true));
            assert_eq!((u64::from(e.err), e.code), (ERR_INVARIANT, 1));
        }
    }
    assert_eq!(runs, 18);

    let m = model("trace_diehard");
    let p = sim_ptx(&m);
    let it = Interp::new(&m).expect("an interpreter");
    let init: Vec<u64> = m.meta.init.clone();
    let n = init.len() as u64 / m.meta.words;
    let mut mc = Machine::new(&p);
    let (buf, codes) = (mc.mem.buffer(init.len() as u64), mc.mem.buffer(n));
    mc.mem.write_words(buf, &init);
    sim(mc.launch("ws_sim_init", &[buf, n, codes], n)).expect("runs");
    let want: Vec<u64> = init
        .chunks(m.meta.words as usize)
        .map(|s| scalar(&interp_call(&it, "invariants_hold", s, None).expect("a code")))
        .collect();
    assert_eq!(mc.mem.words(codes, n), want);
}

/// A branch of several copies the CONSTRAINT prunes stops on its first copy, as TLC's
/// simulator does: SimPrunedCopies generates `x = 1` eight times from Init, each pruned and
/// failing Inv, and TLC -simulate counts 2 states generated, Init's and the first copy
/// (tlc2 -simulate -depth 2 -seed 1)
#[test]
fn simulation_stops_on_a_pruned_branch_s_first_copy() {
    let m = model("sim_pruned_copies");
    let p = sim_ptx(&m);
    let it = Interp::new(&m).expect("an interpreter");
    for run in [
        ptx_run(&m, &p, 1, 2, 1, true, 1),
        interp_run(&m, &it, 1, 2, 1, true),
    ] {
        let (id, e) = want_failure(&run);
        assert_eq!(
            (id, u64::from(e.err), e.code, e.steps),
            (0, ERR_INVARIANT, 1, 0)
        );
        assert_eq!(e.generated + m.meta.init_generated, 2);
    }
}

/// Direct PTX `ws_tr_eval` paired with `ModelMeta::first_init_failure` resolves depth-0
/// failures in Init's order (`init_at`), both for kept-only (`InitOrderGpu`: invariant B at
/// x = 0 before invariant A at x = 1) and for pruned-before-kept (`InitOrderPruned`: pruned
/// x = 0 failing B at init_at = 0 before kept x = 1 failing A at init_at = 1)
#[test]
fn init_order_resolves_earliest_failing_initial_state() {
    use warpspec_lir::meta::{InitItem, ModelMeta, Stop};

    let eval_init = |name: &str| {
        let m = model(name);
        let meta = ModelMeta::new(name, &m, None);
        let p = ptx(&m);
        let n = meta.init_states() as u64;
        let mut mc = Machine::new(&p);
        let cur = mc.mem.buffer(meta.init.len() as u64);
        mc.mem.write_words(cur, &meta.init);
        let fp = mc.mem.buffer(n.max(1));
        let code = mc.mem.buffer(n.div_ceil(2).max(1));
        sim(mc.launch("ws_tr_eval", &[cur, n, fp, code], n)).expect("ws_tr_eval runs");
        let fps = mc.mem.words(fp, n);
        let codes = u32s(&mc, code, n);
        (meta, fps, codes)
    };

    // InitOrderGpu: x = 0 fails B (code 2), x = 1 fails A (code 1) -> B at Kept(0)
    let (meta, fps, codes) = eval_init("init_order_gpu");
    assert_eq!(codes, vec![2, 1]);
    let first = meta
        .first_init_failure(&codes, &fps)
        .unwrap()
        .expect("init failure");
    assert_eq!(first.item, InitItem::Kept(0));
    assert_eq!(
        first.stop,
        Stop::in_init(
            1,
            2,
            warpspec_lir::meta::InitCutoff {
                generated: 1,
                distinct: 1,
            },
        )
    );
    assert_eq!(meta.invariant_names[(first.stop.inv - 1) as usize], "B");

    // InitOrderPruned: pruned x = 0 fails B (code 2, init_at 0) before kept x = 1 fails A
    // (code 1, init_at 1) -> B at Pruned(0)
    let (meta, fps, codes) = eval_init("init_order_pruned");
    assert_eq!(meta.init_at, vec![1, 2, 0]);
    assert_eq!(codes, vec![1, 0]);
    let first = meta
        .first_init_failure(&codes, &fps)
        .unwrap()
        .expect("pruned init failure");
    assert_eq!(first.item, InitItem::Pruned(0));
    assert_eq!(
        first.stop,
        Stop::in_init(
            1,
            2,
            warpspec_lir::meta::InitCutoff {
                generated: 1,
                distinct: 0,
            },
        )
    );
    assert_eq!(meta.invariant_names[(first.stop.inv - 1) as usize], "B");
}

fn want_failure(r: &Run) -> (u64, Ended) {
    r.1.expect("a failing behavior")
}

/// A failed representative suppresses a second search error, not the trace's fork site
#[test]
fn trace_kernels_keep_the_fork_site_beside_a_false_invariant() {
    let m = model("fork_violation");
    let it = Interp::new(&m).expect("an interpreter");
    let got = ptx_traced(&ptx(&m), m.meta.words, 1, &[0]).expect("no trap");
    assert_eq!(Some(&got), interp_traced(&m, &it, &[0]).as_ref());
    assert_eq!(
        (got.generated, got.over, got.site),
        (1, 0, TraceSlots::FORK_SITE)
    );
    assert_eq!(got.kept.len(), 1);
    assert_ne!(got.kept[0].3, 0);
}

#[test]
fn a_failed_wide_build_reports_only_its_check() {
    let m = model("fork_fault");
    let it = Interp::new(&m).expect("an interpreter");
    let mut args = [
        state(&[0]),
        state(&[0]),
        Value::Int(Int::U32, 0),
        state(&[0]),
    ];
    let raw = it.call("build", &mut args, None).unwrap();
    assert_eq!(scalar(&raw) as u32, warpspec_abi::OVERFLOW);
    let mut sink = Rec::default();
    interp_call(&it, "successors", &[0], Some(&mut sink)).unwrap();
    assert!(matches!(
        sink.events.as_slice(),
        [RecEvent::Overflow { at_gen: 1 }]
    ));
    let got = ptx_traced(&ptx(&m), m.meta.words, 1, &[0]).expect("no trap");
    assert_eq!(Some(&got), interp_traced(&m, &it, &[0]).as_ref());
    assert_eq!((got.generated, got.over, got.site), (1, 0, 0));
}

// ---- the ordered trace kernel

/// The most records a state's ordered expansion may take for the comparison to lay it out
const ORDERED_RECORDS: u64 = 4096;

/// One record `ws_tr_ordered` writes: a copy of a build as the ordered walk reports it, with
/// a kept successor's fingerprint and invariant code
#[derive(Clone, Debug, PartialEq, Eq)]
struct OrderedRec {
    slot: u32,
    copy: u32,
    outcome: u32,
    code: u32,
    site: u64,
    cursor: Vec<u64>,
    state: Vec<u64>,
    key: u64,
    inv: u32,
}

/// One build the ordered walk reports: its slot, copies, outcome, cursor and successor
type Built = (u32, u32, Outcome, Vec<u64>, Vec<u64>);

/// The builds the ordered walk hands the interpreter's sink
#[derive(Default)]
struct Builds(Vec<Built>);

impl interp::Sink for Builds {
    fn generated(&mut self) {}
    fn overflow(&mut self) {}
    fn emit(&mut self, _: Value) {}
    fn pruned(&mut self, _: u32) {}

    fn trace(&mut self, ev: Event<'_>) -> Result<bool, interp::Error> {
        let Event::Build {
            slot,
            copies,
            outcome,
            cursor,
            state,
        } = ev
        else {
            panic!("{ev:?}: an event the ordered walk does not report");
        };
        self.0
            .push((slot, copies, outcome, cursor.to_vec(), state.to_vec()));
        Ok(false)
    }
}

/// The interpreter's ordered walk from `s`: what it returns and its records, one per copy;
/// `None` where a call panics, and no records where they pass [`ORDERED_RECORDS`]
fn interp_ordered(it: &Interp, s: &[u64]) -> Option<(u32, Option<Vec<OrderedRec>>)> {
    let mut builds = Builds::default();
    let n = match it.call(
        TraceWalk::Ordered.name(),
        &mut [state(s)],
        Some(&mut builds),
    ) {
        Ok(v) => scalar(&v) as u32,
        Err(interp::Error::Panic(_)) => return None,
        Err(e) => panic!("{}: {e}", TraceWalk::Ordered.name()),
    };
    if u64::from(n) > ORDERED_RECORDS {
        return Some((n, None));
    }
    let mut out = Vec::new();
    for (slot, copies, outcome, cursor, t) in builds.0 {
        let (key, inv) = if outcome == Outcome::Kept {
            (
                scalar(&interp_call(it, "fingerprint", &t, None)?),
                scalar(&interp_call(it, "invariants_hold", &t, None)?) as u32,
            )
        } else {
            (0, 0)
        };
        let (o, code, site) = outcome.operands();
        out.extend((0..copies).map(|copy| OrderedRec {
            slot,
            copy,
            outcome: o,
            code,
            site,
            cursor: cursor.clone(),
            state: t.clone(),
            key,
            inv,
        }));
    }
    Some((n, Some(out)))
}

/// `ws_tr_count` then `ws_tr_ordered` on state `s` alone, as the host launches them, from an
/// offset that leaves a gap before the state's records
fn ptx_ordered(p: &Ptx, w: u64, famw: u64, s: &[u64]) -> Option<(u32, Option<Vec<OrderedRec>>)> {
    let mut mc = Machine::new(p);
    let cur = mc.mem.buffer(w);
    mc.mem.write_words(cur, s);
    let counts: Vec<u64> = (0..4).map(|_| mc.mem.buffer(1)).collect();
    let site = mc.mem.buffer(1);
    sim(mc.launch(
        "ws_tr_count",
        &[cur, 1, counts[0], counts[1], counts[2], site, counts[3]],
        1,
    ))?;
    let generated = u32s(&mc, counts[1], 1)[0];
    if u64::from(generated) > ORDERED_RECORDS {
        return Some((generated, None));
    }
    let at = 2u64;
    let n = at + u64::from(generated);
    let first = mc.mem.buffer(1);
    mc.mem.write_words(first, &[at]);
    let half = |mc: &mut Machine| mc.mem.buffer(n.div_ceil(2));
    let (slot, copy, outcome, code, inv) = (
        half(&mut mc),
        half(&mut mc),
        half(&mut mc),
        half(&mut mc),
        half(&mut mc),
    );
    let (site, cursor, words, key) = (
        mc.mem.buffer(n),
        mc.mem.buffer(n * famw),
        mc.mem.buffer(n * w),
        mc.mem.buffer(n),
    );
    sim(mc.launch(
        "ws_tr_ordered",
        &[
            cur, 1, first, slot, copy, outcome, code, site, cursor, words, key, inv,
        ],
        1,
    ))?;
    let (slots, copies, outcomes, codes, invs) = (
        u32s(&mc, slot, n),
        u32s(&mc, copy, n),
        u32s(&mc, outcome, n),
        u32s(&mc, code, n),
        u32s(&mc, inv, n),
    );
    let (sites, cursors, states, keys) = (
        mc.mem.words(site, n),
        mc.mem.words(cursor, n * famw),
        mc.mem.words(words, n * w),
        mc.mem.words(key, n),
    );
    let (w, famw) = (w as usize, famw as usize);
    let records = (at as usize..n as usize)
        .map(|i| OrderedRec {
            slot: slots[i],
            copy: copies[i],
            outcome: outcomes[i],
            code: codes[i],
            site: sites[i],
            cursor: cursors[i * famw..(i + 1) * famw].to_vec(),
            state: states[i * w..(i + 1) * w].to_vec(),
            key: keys[i],
            inv: invs[i],
        })
        .collect();
    Some((generated, Some(records)))
}

/// How many records of each kind a comparison met
#[derive(Debug, Default)]
struct Seen {
    states: usize,
    kept: usize,
    passing_pruned: usize,
    failing_pruned: usize,
    failed: usize,
    cursors: usize,
}

/// The ordered kernel on `m`'s sample states against the interpreter's ordered walk, record
/// for record, and its kept records against the slot functions' own successors
fn compare_ordered(name: &str, m: &Module, seen: &mut Seen) {
    let it = Interp::new(m).expect("an interpreter");
    let p = ptx(m);
    let famw = match it.constant("FAM") {
        Some(Value::Int(_, v)) => (*v as u64).max(1),
        _ => 1,
    };
    for s in sample(m, &it, 25) {
        let want = interp_ordered(&it, &s);
        let got = ptx_ordered(&p, m.meta.words, famw, &s);
        assert_eq!(got, want, "{name} {s:x?}");
        let (Some((n, Some(records))), Some(oracle)) = (want, interp_traced(m, &it, &s)) else {
            continue;
        };
        assert_eq!(n as usize, records.len(), "{name} {s:x?}");
        assert_eq!(n, oracle.generated, "{name} {s:x?}");
        let kept: Vec<_> = records
            .iter()
            .filter(|r| r.outcome == TracedBuild::Kept.as_wire())
            .map(|r| (r.slot, r.state.clone(), r.key, r.inv))
            .collect();
        // a count past MULT_MAX is a fork in the ordered walk, though the full one keeps it
        if records
            .iter()
            .all(|r| r.outcome != TracedBuild::Fork.as_wire())
        {
            assert_eq!(kept, oracle.kept, "{name} {s:x?}");
        }
        seen.states += 1;
        for r in &records {
            match TracedBuild::from_wire(r.outcome).expect("an outcome the walk writes") {
                TracedBuild::Kept => seen.kept += 1,
                TracedBuild::Pruned if r.code == 0 => seen.passing_pruned += 1,
                TracedBuild::Pruned => seen.failing_pruned += 1,
                TracedBuild::Failed | TracedBuild::Fork => seen.failed += 1,
            }
            seen.cursors += usize::from(r.cursor.iter().any(|&w| w != 0));
        }
    }
}

/// OrderedTrace reaches every outcome a compiled model's ordered walk reports: the ordered
/// kernel writes the interpreter's records for each of its states, cursors, passing and
/// failing pruned successors and the raising build included
#[test]
fn ordered_trace_kernel_covers_every_outcome() {
    let m = model("ordered_trace");
    let mut seen = Seen::default();
    compare_ordered("ordered_trace", &m, &mut seen);
    assert!(
        seen.states >= 8
            && seen.kept > 0
            && seen.passing_pruned > 0
            && seen.failing_pruned > 0
            && seen.failed > 0
            && seen.cursors > 0,
        "{seen:?}"
    );
}

/// The ordered kernel writes the interpreter's records on every model's sample states, those
/// that check pruned successors included
#[test]
fn ordered_trace_kernel_matches_the_interpreter() {
    let mut all = models();
    all.extend(
        models_checking_pruned()
            .into_iter()
            .map(|(n, m)| (n, m.into())),
    );
    let mut seen = Seen::default();
    for (name, m) in all {
        compare_ordered(&name, &m, &mut seen);
    }
    assert!(seen.states > 1500, "{seen:?}");
    assert!(
        seen.failing_pruned >= 10 && seen.passing_pruned >= 10 && seen.failed > 0,
        "{seen:?}"
    );
}
