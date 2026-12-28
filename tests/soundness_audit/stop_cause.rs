//! Which failure a stopped search reports when several kinds meet, checked against TLC 2.19.
//! TLC finishes each successor before the next one, checking its CONSTRAINT, its invariants and
//! the implied actions `[][A]_v`, and it checks deadlock after a state's successors. For each
//! initial state it evaluates the temporal atoms, then the invariants, then the initial
//! predicates. A search that ranked failures by kind, or took an error from a later state, once
//! reported a different failure than TLC

use serde_json::Value;

use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// The storage and thread modes a safety case runs in; `SPILL` stands for a spill directory
const MODES: [&[&str]; 5] = [
    &["--threads", "1"],
    &["--threads", "1", "--no-trace"],
    &["--threads", "1", "--compact", "16"],
    &[
        "--threads",
        "1",
        "--compact",
        "16",
        "--slots",
        "64",
        "--spill-ram",
        "0",
        "--spill",
        "SPILL",
    ],
    &["--threads", "4"],
];

/// The modes a case with a PROPERTY runs in: the liveness pass keeps its own graph, so
/// `--compact` and `--spill` refuse it
const LIVE_MODES: [&[&str]; 3] = [
    &["--threads", "1"],
    &["--threads", "1", "--no-trace"],
    &["--threads", "4"],
];

/// `warpspec check --json` of the spec `name` on `backend` in `mode`: its exit code and report
fn check(name: &str, tla: &str, cfg: &str, backend: &str, mode: &[&str]) -> (Option<i32>, Value) {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (p, c) = write_spec(dir.path(), name, tla, cfg);
    let spill = dir.path().join("spill");
    let mut args = vec![
        "check",
        arg(&p),
        arg(&c),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ];
    for a in mode {
        args.push(if *a == "SPILL" { arg(&spill) } else { a });
    }
    let out = run(&args);
    (out.status.code(), json(&out))
}

/// The values of x the trace of `v` shows
fn xs(v: &Value) -> Vec<i64> {
    v["trace"]
        .as_array()
        .map(|t| {
            t.iter()
                .map(|s| s["vars"]["x"].as_i64().expect("x"))
                .collect()
        })
        .unwrap_or_default()
}

/// The (generated, distinct, queue, depth) totals the stopped search reported
fn totals(v: &Value) -> [Value; 4] {
    let stop = crate::support::stop_totals(v);
    ["generated", "distinct", "queue", "depth"].map(|k| stop[k].clone())
}

/// What TLC reports for a case
struct Tlc {
    exit: i32,
    /// The JSON pointer and the value there that name the failure
    names: (&'static str, &'static str),
    /// (generated, distinct, queue, depth) when the report carries them
    counts: Option<[u64; 4]>,
    /// x along the trace, when TLC prints one
    trace: Option<&'static [i64]>,
    /// (generated, distinct, depth) of a verdict that carries its totals as `stats`, such as
    /// an action PROPERTY's, where TLC stops on it
    stats: Option<[u64; 3]>,
}

/// Runs `name` on both CPU backends in each of `modes` and checks it against `tlc`
fn agrees(name: &str, tla: &str, cfg: &str, modes: &[&[&str]], tlc: &Tlc) {
    for b in BACKENDS {
        for mode in modes {
            let at = format!("{name} {b} {mode:?}");
            let (code, v) = check(name, tla, cfg, b, mode);
            assert_eq!(code, Some(tlc.exit), "{at}: {v}");
            let (ptr, want) = tlc.names;
            assert_eq!(v.pointer(ptr), Some(&Value::from(want)), "{at}: {v}");
            if let Some(c) = tlc.counts {
                assert_eq!(totals(&v), c.map(Value::from), "{at}: {v}");
            }
            if let Some(c) = tlc.stats {
                let got = ["generated", "distinct", "depth"]
                    .map(|k| crate::harness::closing(&v)[k].clone());
                assert_eq!(got, c.map(Value::from), "{at}: {v}");
            }
            if let Some(t) = tlc.trace
                && !mode.contains(&"--no-trace")
            {
                assert_eq!(xs(&v), t, "{at}: {v}");
            }
        }
    }
}

/// Init makes x = 0 and x = 1. x = 0 steps to x = 2, which fails Inv; x = 1 has no successor.
/// TLC expands x = 0 first and reports Inv with trace x = 0, 2 (exit 12), closing with
/// "3 states generated, 3 distinct states found, 1 states left on queue" at depth 2, not the
/// deadlock of x = 1 that the level also holds
#[test]
fn an_invariant_met_before_a_deadlock_in_one_level_wins() {
    let tla = "---- MODULE MixedInvDeadlock ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..1\nNext == x = 0 /\\ x' = 2\nInv == x # 2\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let tlc = Tlc {
        exit: 12,
        names: ("/violation/property", "Inv"),
        counts: Some([3, 3, 1, 2]),
        trace: Some(&[0, 2]),
        stats: None,
    };
    agrees("MixedInvDeadlock", tla, cfg, &MODES, &tlc);
}

/// Init makes x = 0, which deadlocks, before x = 1, which steps to x = 2 and fails Inv. TLC
/// reports the deadlock at x = 0 (exit 11), closing with "2 states generated, 2 distinct states
/// found, 1 states left on queue" at depth 1
#[test]
fn a_deadlock_met_before_an_invariant_in_one_level_wins() {
    let tla = "---- MODULE MixedDeadlock ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..1\nNext == x = 1 /\\ x' = 2\nInv == x # 2\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let tlc = Tlc {
        exit: 11,
        names: ("/result", "deadlock"),
        counts: Some([2, 2, 1, 1]),
        trace: Some(&[0]),
        stats: None,
    };
    agrees("MixedDeadlock", tla, cfg, &MODES, &tlc);
}

/// A makes x = 1, which fails the implied action SafeStep, before B makes x = 2, which fails
/// Inv. TLC finishes A's successor first and reports SafeStep with trace x = 0, 1 (exit 13),
/// closing with "2 states generated, 2 distinct states found" at depth 2. With a CONSTRAINT
/// that prunes x = 1, the step still fails, and TLC closes with 2 generated, 1 distinct at
/// depth 1, never counting the successors after the step
#[test]
fn an_implied_action_met_before_an_invariant_wins() {
    let tla = "---- MODULE ActionThenInv ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nA == x = 0 /\\ x' = 1\nB == x = 0 /\\ x' = 2\nNext == A \\/ B\nInv == x # 2\nSafeStep == [][x' # 1]_x\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY SafeStep\nCHECK_DEADLOCK FALSE\n";
    let tlc = Tlc {
        exit: 13,
        names: ("/violation/property", "SafeStep"),
        counts: None,
        trace: Some(&[0, 1]),
        stats: Some([2, 2, 2]),
    };
    agrees("ActionThenInv", tla, cfg, &LIVE_MODES, &tlc);

    let pruned = "---- MODULE PrunedActionThenInv ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nA == x = 0 /\\ x' = 1\nB == x = 0 /\\ x' = 2\nNext == A \\/ B\nInv == x # 2\nC == x # 1\nSafeStep == [][x' # 1]_x\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY SafeStep\nCONSTRAINT C\nCHECK_DEADLOCK FALSE\n";
    let tlc = Tlc {
        stats: Some([2, 1, 1]),
        ..tlc
    };
    agrees("PrunedActionThenInv", pruned, cfg, &LIVE_MODES, &tlc);
}

/// Init makes x = 0 and x = 10; x = 0 steps to x = 1, which fails SafeStep, before x = 2 and
/// before x = 10 steps to x = 11. TLC stops on the step, closing with "3 states generated,
/// 3 distinct states found, 1 states left on queue" at depth 2, not the completed level's
/// totals
#[test]
fn an_implied_action_stops_with_tlc_s_totals_at_the_step() {
    let tla = "---- MODULE ActOnly ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in {0, 10}\nNext == \\/ x = 0 /\\ x' = 1\n        \\/ x = 0 /\\ x' = 2\n        \\/ x = 10 /\\ x' = 11\nSafeStep == [][x' # 1]_x\n====\n";
    let cfg = "INIT Init\nNEXT Next\nPROPERTY SafeStep\nCHECK_DEADLOCK FALSE\n";
    let tlc = Tlc {
        exit: 13,
        names: ("/violation/property", "SafeStep"),
        counts: None,
        trace: Some(&[0, 1]),
        stats: Some([3, 3, 2]),
    };
    agrees("ActOnly", tla, cfg, &LIVE_MODES, &tlc);
}

/// On x = 0 the initial predicate P divides by zero; on x = 1, Inv does. TLC checks x = 0 in
/// full first and stops on P's error (exit 75), not on the later state's invariant error
#[test]
fn an_initial_predicate_error_on_an_earlier_state_wins() {
    let tla = "---- MODULE TwoInitErrors ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..1\nNext == UNCHANGED x\nInv == IF x = 1 THEN 1 \\div (x-1) > 0 ELSE TRUE\nP == IF x = 0 THEN 1 \\div x > 0 ELSE TRUE\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY P\nCHECK_DEADLOCK FALSE\n";
    let tlc = Tlc {
        exit: 75,
        names: ("/error/property", "P: initial predicate"),
        counts: None,
        trace: None,
        stats: None,
    };
    agrees("TwoInitErrors", tla, cfg, &LIVE_MODES, &tlc);
}

/// TLC evaluates an initial state's temporal atoms as it adds the state, before its
/// invariants and its initial predicates; an atom's error ends the run with exit 255, even when
/// TLC goes on to print a violation it met afterwards
#[test]
fn a_temporal_atom_error_on_an_initial_state_wins() {
    let earlier = "---- MODULE EarlierInitFault ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..1\nNext == x' = 1\nInv == x # 1\nAtom == 1 \\div x > 0\nEventually == <>Atom\n====\n";
    let atom = "---- MODULE InitAtomOrder ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nInv == x # 0\nP == x # 0\nAtom == IF x = 0 THEN Assert(FALSE, \"atom 0\") ELSE TRUE\nEventually == <>Atom\n====\n";
    let cases = [
        // the atom divides by zero on x = 0, before x = 1 fails Inv
        (
            "EarlierInitFault",
            earlier,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Eventually\nCHECK_DEADLOCK FALSE\n",
        ),
        // on x = 0 the atom's Assert comes before Inv and P, which also fail there
        (
            "InitAtomOrder",
            atom,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTIES P Eventually\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "InitAtomOrder",
            atom,
            "INIT Init\nNEXT Next\nPROPERTIES P Eventually\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "InitAtomOrder",
            atom,
            "INIT Init\nNEXT Next\nPROPERTY Eventually\nCHECK_DEADLOCK FALSE\n",
        ),
    ];
    let tlc = Tlc {
        exit: 255,
        names: ("/error/kind", "temporal_evaluation"),
        counts: None,
        trace: None,
        stats: None,
    };
    for (name, tla, cfg) in cases {
        agrees(name, tla, cfg, &LIVE_MODES, &tlc);
    }
}

/// The atom of P divides by zero on x = 0, and Init's last branch divides by zero after x = 0
/// and x = 1. TLC records the atom's error and goes on: Inv, false on x = 1, stops it with the
/// atom's error still (exit 255), and without Inv the error Init raises is the one it reports
/// (exit 75)
#[test]
fn a_temporal_atom_error_yields_to_inits_own_error_only() {
    let tla = "---- MODULE AtomInvInitErr ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in {0, 1} \\/ x = (2 \\div 0)\nNext == UNCHANGED x\nInv == x # 1\nP == <>((1 \\div x) = 0)\n====\n";
    let atom = Tlc {
        exit: 255,
        names: ("/error/kind", "temporal_evaluation"),
        counts: None,
        trace: None,
        stats: None,
    };
    agrees(
        "AtomInvInitErr",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY P\n",
        &LIVE_MODES,
        &atom,
    );
    let init = Tlc {
        exit: 75,
        names: ("/result", "error"),
        counts: None,
        trace: None,
        stats: None,
    };
    agrees(
        "AtomInvInitErr",
        tla,
        "INIT Init\nNEXT Next\nPROPERTY P\n",
        &LIVE_MODES,
        &init,
    );
}

/// Next makes x = 1, whose CONSTRAINT raises Assert. TLC counts the successor as generated,
/// reports the error with trace x = 0, 1 (exit 14), and closes with "2 states generated,
/// 1 distinct states found, 0 states left on queue" at depth 1: the trace ends in the
/// successor the constraint failed on, which never entered the graph
#[test]
fn a_constraint_error_on_a_successor_prints_that_successor() {
    let tla = "---- MODULE ConstraintNext ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nKeep == IF x = 1 THEN Assert(FALSE, \"next constraint\") ELSE TRUE\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nCHECK_DEADLOCK FALSE\n";
    let tlc = Tlc {
        exit: 14,
        names: ("/error/kind", "assert"),
        counts: Some([2, 1, 0, 1]),
        trace: Some(&[0, 1]),
        stats: None,
    };
    agrees("ConstraintNext", tla, cfg, &MODES, &tlc);
}
