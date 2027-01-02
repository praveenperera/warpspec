//! TLC checks each initial state as Init gives it: its CONSTRAINT (with the CONSTRAINT's
//! prints and errors), then the invariants and the initial PROPERTY conjuncts, and stops at
//! the first that fails. The model once checked every initial state before any check, so an
//! error or a print of a later state came first, and a state the CONSTRAINT pruned was never
//! checked. Every host now checks Init's states in that order and stops at the first
//! failure

use serde_json::Value;

use crate::evaluation_order::{
    Decline, assert_decline_noted, assert_declined, leaves_initial_open,
};
use crate::gen_error_class::{Answer, EVERY_BACKEND, forced};
use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

const INIT_BATCH: Decline = Decline::Runner("incomplete Init batch");
const INIT_WALK: Decline = Decline::Generation(
    "compiled walks require safety checks and a complete initial vector without VIEW",
);
const EFFECT_WALK: Decline = Decline::Generation(
    "this walk requires the interpreter for TLC runtime operations, properties or seeded draws",
);

/// Every search mode TLC's verdict must hold in, with `SPILL` for the spill directory
const MODES: [&[&str]; 6] = [
    &[],
    &["--compact", "16", "--skip-liveness"],
    &[
        "--compact",
        "16",
        "--skip-liveness",
        "--slots",
        "64",
        "--spill-ram",
        "0",
        "--spill",
        "SPILL",
    ],
    &["--dfid", "5", "--skip-liveness"],
    &["--no-trace"],
    &[
        "--simulate",
        "--num-traces",
        "5",
        "--depth",
        "5",
        "--seed",
        "1",
    ],
];

/// `x \in 0..2` checked under `keep`'s CONSTRAINT and `checks`, the cfg's other lines
fn spec(name: &str, keep: &str, defs: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x \\in 0..2\nNext == UNCHANGED x\nKeep == {keep}\n{defs}\n====\n"
    )
}

/// `warpspec check --json` of `tla` on `backend` in `mode`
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

/// The CONSTRAINT prunes x = 0, which fails B; TLC 2.19 checks it before x = 2's false
/// Assert and reports B with trace x = 0 (exit 12), in every mode and in simulation
#[test]
fn a_pruned_initial_state_is_checked_in_inits_order() {
    let tla = spec(
        "PrunedFirst",
        "CASE x = 0 -> FALSE [] x = 1 -> TRUE [] OTHER -> Assert(FALSE, \"late constraint\")",
        "A == x # 1\nB == x # 0",
    );
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nINVARIANTS A B\n";
    for b in EVERY_BACKEND {
        for mode in MODES {
            if b == "interp" && mode.contains(&"--compact") {
                continue;
            }
            let at = format!("{b} {mode:?}");
            let (code, v) = check("PrunedFirst", &tla, cfg, b, mode);
            if forced(b) && (mode.contains(&"--dfid") || mode.contains(&"--simulate")) {
                let why = if mode.contains(&"--dfid") {
                    INIT_BATCH
                } else {
                    INIT_WALK
                };
                if !leaves_initial_open(&v) {
                    assert_declined(&at, code, &v, why);
                    continue;
                }
                assert_decline_noted(&at, &v, why);
            }
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "B", "{at}: {v}");
            if !mode.contains(&"--no-trace") {
                assert_eq!(xs(&v), [0], "{at}: {v}");
            }
        }
    }
}

/// Init and its CONSTRAINT both print each initial state, and x = 0 fails Inv. TLC 2.19's
/// search prints x = 0's Init line, then its CONSTRAINT line, and stops; its `-dfid` computes
/// all of Init first, so prints every Init line, then x = 0's CONSTRAINT line, and stops on
/// Inv with trace x = 0 (exit 12) in both. The lines show tuples, whose text TLC builds from
/// their Java class, so the compiled searches decline
#[test]
fn dfid_prints_all_of_init_before_the_constraint() {
    let tla = "---- MODULE InitPrintDfid ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x \\in 0..2 /\\ PrintT(<<\"init\", x>>)\nNext == UNCHANGED x\nKeep == PrintT(<<\"keep\", x>>)\nInv == x # 0\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nINVARIANT Inv\n";
    for b in EVERY_BACKEND {
        for (mode, prints) in [
            (&[][..], &[r#"<<"init", 0>>"#, r#"<<"keep", 0>>"#][..]),
            (
                MODES[3],
                &[
                    r#"<<"init", 0>>"#,
                    r#"<<"init", 1>>"#,
                    r#"<<"init", 2>>"#,
                    r#"<<"keep", 0>>"#,
                ],
            ),
        ] {
            let at = format!("{b} {mode:?}");
            let (code, v) = check("InitPrintDfid", tla, cfg, b, mode);
            if forced(b) {
                assert_declined(&at, code, &v, Decline::Effects);
                continue;
            }
            let answer = Answer::initial(12, &["x = 0"]).prints(prints);
            answer.assert(&at, code, &v);
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
        }
    }
}

/// x = 0 fails the initial PROPERTY Early before x = 1 fails Inv and x = 2's CONSTRAINT
/// fails an Assert: TLC 2.19 reports Early with trace x = 0 (exit 13). Its simulation checks
/// no initial PROPERTY, so it reports Inv with trace x = 1 (exit 12)
#[test]
fn an_initial_property_is_checked_in_inits_order() {
    let tla = spec(
        "InitProperty",
        "IF x = 2 THEN Assert(FALSE, \"late constraint\") ELSE TRUE",
        "Early == x # 0\nInv == x # 1",
    );
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nPROPERTY Early\nINVARIANT Inv\n";
    for b in EVERY_BACKEND {
        for mode in [&[][..], &["--no-trace"][..], MODES[5]] {
            let at = format!("{b} {mode:?}");
            let (code, v) = check("InitProperty", &tla, cfg, b, mode);
            if mode.contains(&"--simulate") {
                if forced(b) {
                    assert_unsupported(b, code, &v);
                    continue;
                }
                assert_eq!(v["simulation"]["states_generated"], 3, "{at}: {v}");
                assert_eq!(code, Some(12), "{at}: {v}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                assert_eq!(xs(&v), [1], "{at}: {v}");
            } else {
                assert_eq!(code, Some(13), "{at}: {v}");
                assert_eq!(v["violation"]["kind"], "initial", "{at}: {v}");
                assert_eq!(v["violation"]["property"], "Early", "{at}: {v}");
                if mode.is_empty() {
                    assert_eq!(xs(&v), [0], "{at}: {v}");
                }
            }
        }
    }
}

/// The CONSTRAINT prints x for each initial state; x = 0 fails Inv, so TLC 2.19's search
/// prints `0` alone and reports Inv with trace x = 0 (exit 12), never reaching x = 2's
/// Assert. Its simulation checks x = 0's invariant before the CONSTRAINT and prints nothing
/// (exit 12). With `-continue`, TLC reports Inv and stops on the Assert at x = 2. It prints
/// `0`, `1`, `2` twice because it re-evaluates `Init` to build the error trace. TLC exits
/// with code 75 and counts `(2, 3, 1)`. With `--continue`, warpspec records `["0", "1", "2"]`
/// only once. `--spill` refuses the model because its CONSTRAINT prints
#[test]
fn an_initial_violation_stops_before_later_prints() {
    let tla = spec(
        "InitEarlyPrint",
        "PrintT(x) /\\ (IF x = 2 THEN Assert(FALSE, \"late constraint\") ELSE TRUE)",
        "Inv == x # 0",
    );
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nINVARIANT Inv\n";
    for b in EVERY_BACKEND {
        for mode in MODES {
            if b == "interp" && mode.contains(&"--compact") {
                continue;
            }
            let at = format!("{b} {mode:?}");
            let (code, v) = check("InitEarlyPrint", &tla, cfg, b, mode);
            if forced(b) || mode.contains(&"--compact") {
                let why = if mode.contains(&"--simulate") {
                    EFFECT_WALK
                } else {
                    Decline::Effects
                };
                if !leaves_initial_open(&v) {
                    assert_declined(&at, code, &v, why);
                    continue;
                }
                assert_decline_noted(&at, &v, why);
            }
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            let prints: &[&str] = if mode.contains(&"--simulate") {
                &[]
            } else {
                &["0"]
            };
            assert_eq!(v["prints"], serde_json::json!(prints), "{at}: {v}");
            if !mode.contains(&"--no-trace") {
                assert_eq!(xs(&v), [0], "{at}: {v}");
            }
        }
        let at = format!("{b} --continue");
        let (code, v) = check("InitEarlyPrint", &tla, cfg, b, &["--continue"]);
        if forced(b) {
            assert_declined(
                &at,
                code,
                &v,
                Decline::Generation(
                    "continued checks with properties or runtime effects require the interpreter",
                ),
            );
            continue;
        }
        assert_eq!(code, Some(75), "{at}: {v}");
        assert_eq!(v["error"]["kind"], "init_evaluation", "{at}: {v}");
        assert_eq!(counts(&v), (2, 3, 1), "{at}: {v}");
        assert_eq!(v["prints"], serde_json::json!(["0", "1", "2"]), "{at}: {v}");
        let kinds: Vec<&str> = v["violations"]
            .as_array()
            .map(|l| l.iter().filter_map(|f| f["kind"].as_str()).collect())
            .unwrap_or_default();
        assert_eq!(kinds, ["invariant", "init_evaluation"], "{at}: {v}");
    }
}

/// TLC 2.19's simulation does all of Init's prints, then checks each initial state's
/// invariants before its CONSTRAINT: `init` for x = 0, 1 and 2, then `keep` for x = 0 alone,
/// as x = 1 fails Inv (exit 12)
#[test]
fn simulation_checks_an_initial_state_before_its_constraint() {
    let tla = "---- MODULE InitSimOrder ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x \\in 0..2 /\\ PrintT(<<\"init\", x>>)\nNext == x < 3 /\\ x' = x + 1\nKeep == PrintT(<<\"keep\", x>>)\nInv == x # 1\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nINVARIANT Inv\n";
    for b in EVERY_BACKEND {
        let at = format!("{b} --simulate");
        let (code, v) = check("InitSimOrder", tla, cfg, b, MODES[5]);
        if forced(b) {
            assert_walk_declined(b, code, &v, EFFECT_WALK);
            continue;
        }
        assert_eq!(v["simulation"]["states_generated"], 3, "{at}: {v}");
        assert_eq!(code, Some(12), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
        assert_eq!(
            v["prints"],
            serde_json::json!([
                "<<\"init\", 0>>",
                "<<\"init\", 1>>",
                "<<\"init\", 2>>",
                "<<\"keep\", 0>>"
            ]),
            "{at}: {v}"
        );
        assert_eq!(xs(&v), [1], "{at}: {v}");
    }
}

/// Simulation counts the full batch and prints only the passing state's constraint
#[test]
fn simulation_replays_a_pruned_constraint_before_a_later_failure() {
    let tla = r"---- MODULE SimPrune ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in 0..1
Next == UNCHANGED x
Keep == PrintT(x) /\ x # 0
Inv == x # 1
====";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nINVARIANT Inv\n";
    for b in EVERY_BACKEND {
        let (code, v) = check("SimPrune", tla, cfg, b, MODES[5]);
        if forced(b) {
            assert_unsupported(b, code, &v);
            continue;
        }
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        assert_eq!(xs(&v), [1], "{b}: {v}");
        assert_eq!(v["prints"], serde_json::json!(["0"]), "{b}: {v}");
        // the simulator counted both candidates but did not finish selecting the walk
        assert!(v["simulation"]["init"].is_null(), "{b}: {v}");
        assert_eq!(v["simulation"]["states_generated"], 2, "{b}: {v}");
        assert_eq!(v["simulation"]["traces_completed"], 0, "{b}: {v}");
    }
}

/// The second emission is a duplicate, but Next reads its register write
#[test]
fn bfs_replays_a_duplicate_initial_write() {
    let tla = r"---- MODULE DupWrite ----
EXTENDS TLC
VARIABLE x
Init == (TLCSet(1, 3) \/ TLCSet(1, 4)) /\ x = 0
Next == PrintT(TLCGet(1)) /\ UNCHANGED x
====";
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check("DupWrite", tla, "INIT Init\nNEXT Next\n", b, &[]);
        if matches!(b, "jit" | "rustc") {
            assert_unsupported(b, code, &v);
            continue;
        }
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(v["result"], "ok", "{b}: {v}");
        assert_eq!(counts(&v), (1, 3, 1), "{b}: {v}");
        assert_eq!(v["stats"]["init_generated"], 2, "{b}: {v}");
        assert_eq!(v["stats"]["init"], 1, "{b}: {v}");
        assert_eq!(v["prints"], serde_json::json!(["4"]), "{b}: {v}");
        assert!(v["trace"].is_null(), "{b}: {v}");
    }
}

fn assert_walk_declined(b: &str, code: Option<i32>, v: &Value, why: Decline) {
    assert_declined(b, code, v, why);
    assert_eq!(
        v["error"]["kind"],
        crate::harness::refusal_kind(v),
        "{b}: {v}"
    );
}

fn assert_unsupported(b: &str, code: Option<i32>, v: &Value) {
    assert_eq!(code, Some(1), "{b}: {v}");
    assert_eq!(v["result"], "stopped", "{b}: {v}");
    assert_eq!(
        v["error"]["kind"],
        crate::harness::refusal_kind(v),
        "{b}: {v}"
    );
    assert_eq!(v["error"]["reason"], "unsupported", "{b}: {v}");
    assert_eq!(v["prints"], serde_json::json!([]), "{b}: {v}");
    for field in ["stats", "simulation", "violation", "trace"] {
        assert!(v[field].is_null(), "{b} {field}: {v}");
    }
}

/// The CONSTRAINT keeps x = 0 and x = 1, which fail B and A, before x = 2's Assert: TLC
/// 2.19 reports B, the first failure, with trace x = 0 (exit 12), in every mode and in
/// simulation
#[test]
fn a_kept_initial_violation_stops_before_a_later_error() {
    let tla = spec(
        "InitOrderAllKept",
        "IF x = 2 THEN Assert(FALSE, \"late constraint\") ELSE TRUE",
        "A == x # 1\nB == x # 0",
    );
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nINVARIANTS A B\n";
    for b in EVERY_BACKEND {
        for mode in MODES {
            if b == "interp" && mode.contains(&"--compact") {
                continue;
            }
            let at = format!("{b} {mode:?}");
            let (code, v) = check("InitOrderAllKept", &tla, cfg, b, mode);
            if forced(b) && (mode.contains(&"--dfid") || mode.contains(&"--simulate")) {
                let why = if mode.contains(&"--dfid") {
                    INIT_BATCH
                } else {
                    INIT_WALK
                };
                if !leaves_initial_open(&v) {
                    assert_declined(&at, code, &v, why);
                    continue;
                }
                assert_decline_noted(&at, &v, why);
            }
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "B", "{at}: {v}");
            if !mode.contains(&"--no-trace") {
                assert_eq!(xs(&v), [0], "{at}: {v}");
            }
        }
    }
}

/// TLC simulation checks every concrete initial state under SYMMETRY without orbit
/// deduplication: `x = a \/ x = b` with `Inv == x = a` exits 12 on `x = b` in simulation
/// while BFS keeps one orbit and passes (3 generated, 1 distinct)
#[test]
fn simulation_under_symmetry_checks_every_concrete_initial_state() {
    let tla = "---- MODULE SimSymmetry ----\n\
EXTENDS TLC\n\
CONSTANTS S, a\n\
VARIABLE x\n\
Init == x \\in S\n\
Next == x' = a\n\
Sym == Permutations(S)\n\
Inv == x = a\n\
====\n";
    let cfg = "CONSTANTS S = {a, b} a = a\n\
INIT Init\n\
NEXT Next\n\
SYMMETRY Sym\n\
INVARIANT Inv\n\
CHECK_DEADLOCK FALSE\n";
    for b in EVERY_BACKEND {
        let (code, v) = check("SimSymmetry", tla, cfg, b, MODES[5]);
        assert_eq!(v["simulation"]["states_generated"], 2, "{b} sim: {v}");
        assert_eq!(code, Some(12), "{b} sim: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b} sim: {v}");
        assert_eq!(v["trace"][0]["vars"]["x"], "b", "{b} sim: {v}");

        let (code, v) = check("SimSymmetry", tla, cfg, b, &[]);
        assert_eq!(code, Some(0), "{b} bfs: {v}");
        assert_eq!(v["stats"]["distinct"], 1, "{b} bfs: {v}");
        assert_eq!(v["stats"]["generated"], 3, "{b} bfs: {v}");
    }
}

/// BFS and DFID evaluate the constraint first (exit 75). Simulation checks
/// invariants first (exit 12). Compiled walks and DFID need a complete batch, and the
/// interpreter finds the error where DFID has none.
#[test]
fn simulation_checks_initial_invariants_before_a_constraint_error() {
    let cases = [
        (
            "SimConstraint",
            "---- MODULE SimConstraint ----\n\
EXTENDS TLC\n\
VARIABLE x\n\
Init == x = FALSE\n\
Next == UNCHANGED x\n\
Inv == x\n\
Keep == Assert(FALSE, \"constraint error\")\n\
====\n",
            Value::Bool(false),
            1,
        ),
        (
            "SimLaterConstraint",
            "---- MODULE SimLaterConstraint ----\n\
EXTENDS Naturals, TLC\n\
VARIABLE x\n\
Init == x \\in 0..1\n\
Next == UNCHANGED x\n\
Inv == x = 0\n\
Keep == IF x = 1 THEN Assert(FALSE, \"late constraint\") ELSE TRUE\n\
====\n",
            Value::from(1),
            2,
        ),
    ];
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (name, tla, failing, generated) in cases {
        for b in EVERY_BACKEND {
            for mode in [&[][..], &["--dfid", "5"][..]] {
                let (code, v) = check(name, tla, cfg, b, mode);
                assert_eq!(code, Some(75), "{name} {b} {mode:?}: {v}");
                if forced(b) && mode.contains(&"--dfid") {
                    assert!(leaves_initial_open(&v), "{name} {b}: {v}");
                    assert_decline_noted(b, &v, INIT_BATCH);
                }
            }
            let (code, v) = check(name, tla, cfg, b, MODES[5]);
            if forced(b) {
                assert_walk_declined(b, code, &v, INIT_WALK);
                continue;
            }
            assert_eq!(code, Some(12), "{name} {b} sim: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{name} {b} sim: {v}");
            assert_eq!(
                v["simulation"]["states_generated"], generated,
                "{name} {b}: {v}"
            );
            assert_eq!(
                v["trace"].as_array().map(Vec::len),
                Some(1),
                "{name} {b} sim: {v}"
            );
            assert_eq!(v["trace"][0]["vars"]["x"], failing, "{name} {b} sim: {v}");
        }
    }
}

/// A pruned initial state whose initial PROPERTY predicate raises an evaluation error stops
/// with exit 75 (not a false property exit 13), and one where the predicate is false exits 13
/// with the pruned initial state in the trace
#[test]
fn pruned_initial_property_keeps_error_bit_and_trace() {
    let err_tla = "---- MODULE PrunedPropertyError ----\n\
EXTENDS Naturals, TLC\n\
VARIABLE x\n\
Init == x \\in 0..1\n\
Next == UNCHANGED x\n\
Keep == x # 0\n\
P == IF x = 0 THEN Assert(FALSE, \"predicate error\") ELSE TRUE\n\
====\n";
    let false_tla = "---- MODULE PrunedPropertyFalse ----\n\
EXTENDS Naturals, TLC\n\
VARIABLE x\n\
Init == x \\in 0..1\n\
Next == UNCHANGED x\n\
Keep == x # 0\n\
P == x # 0\n\
====\n";
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nPROPERTY P\nCHECK_DEADLOCK FALSE\n";
    for b in EVERY_BACKEND {
        for mode in [&[][..], &["--no-trace"][..]] {
            let (code, v) = check("PrunedPropertyError", err_tla, cfg, b, mode);
            assert_eq!(code, Some(75), "err {b} {mode:?}: {v}");
            assert_eq!(v["result"], "error", "err {b} {mode:?}: {v}");
        }
        // TLC's simulator never starts a behavior from a state the CONSTRAINT prunes, so it
        // checks no PROPERTY there: TLC 2.19's `-simulate num=5 -depth 5 -seed 1` walks its 5
        // behaviors, 27 states generated, and passes (exit 0), whether P raises or is false
        for (name, tla) in [
            ("PrunedPropertyError", err_tla),
            ("PrunedPropertyFalse", false_tla),
        ] {
            let (code, v) = check(name, tla, cfg, b, MODES[5]);
            if forced(b) {
                assert_unsupported(b, code, &v);
                continue;
            }
            assert_eq!(code, Some(0), "sim {name} {b}: {v}");
            let sim = &v["simulation"];
            assert_eq!(sim["traces_completed"], 5, "sim {name} {b}: {v}");
            assert_eq!(sim["states_generated"], 27, "sim {name} {b}: {v}");
        }

        let (code, v) = check("PrunedPropertyFalse", false_tla, cfg, b, &[]);
        assert_eq!(code, Some(13), "false {b}: {v}");
        assert_eq!(v["violation"]["kind"], "initial", "false {b}: {v}");
        assert_eq!(v["violation"]["property"], "P", "false {b}: {v}");
        assert_eq!(xs(&v), [0], "false {b}: {v}");
    }
}

/// TLC checks each initial state's invariants and PROPERTY state predicates before the
/// next's, so the first state that fails either stops it, whatever a later one does. In
/// InitPropLaterError x = 0 makes P false and x = 1 raises an Assert in P: TLC 2.19 reports P
/// violated by x = 0 (exit 13), where the search once checked every state's error first (exit
/// 75). In InitPropThenInv x = 0 fails the PROPERTY Early and x = 1 the invariant Inv: TLC
/// reports Early on x = 0 (exit 13)
#[test]
fn an_initial_property_error_does_not_hide_an_earlier_false_one() {
    let later = "---- MODULE InitPropLaterError ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x \\in 0..1\nNext == UNCHANGED x\nP == IF x = 0 THEN FALSE ELSE Assert(FALSE, \"later property\")\n====\n";
    let then_inv = "---- MODULE InitPropThenInv ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..1\nNext == UNCHANGED x\nEarly == x # 0\nInv == x # 1\n====\n";
    let cases = [
        (
            "InitPropLaterError",
            later,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPROPERTY P\n",
            "P",
        ),
        (
            "InitPropThenInv",
            then_inv,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPROPERTY Early\nINVARIANT Inv\n",
            "Early",
        ),
    ];
    for (name, tla, cfg, property) in cases {
        for b in BACKENDS {
            for mode in [&[][..], &["--no-trace"][..]] {
                let at = format!("{name} {b} {mode:?}");
                let (code, v) = check(name, tla, cfg, b, mode);
                assert_eq!(code, Some(13), "{at}: {v}");
                assert_eq!(v["violation"]["kind"], "initial", "{at}: {v}");
                assert_eq!(v["violation"]["property"], property, "{at}: {v}");
                if mode.is_empty() {
                    assert_eq!(xs(&v), [0], "{at}: {v}");
                }
            }
        }
    }
}

/// On one initial state `x = 0`, `P` is false and `Q` raises Assert. TLC checks PROPERTIES in
/// cfg order per state, so `PROPERTIES P Q` reports `P` (exit 13) while `PROPERTIES Q P`
/// reports `Q`'s error (exit 75). TLC evaluates a state's temporal atoms as it adds it, before
/// any initial predicate, so `PROPERTIES T P`, whose atom errs on `x = 0` where `P` is false,
/// stops on the atom's error (TLC 2.19 exits 255)
#[test]
fn initial_properties_respect_cfg_order_on_one_state() {
    let tla = "---- MODULE InitPropOrder ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x \\in 0..1\nNext == UNCHANGED x\nP == x # 0\nQ == IF x = 0 THEN Assert(FALSE, \"later property\") ELSE TRUE\n====\n";
    let pq_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPROPERTIES P Q\n";
    let qp_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPROPERTIES Q P\n";
    let temp_tla = "---- MODULE InitPropAfterTemporal ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x \\in 0..1\nNext == UNCHANGED x\nT == <>(IF x = 0 THEN Assert(FALSE, \"temporal\") ELSE TRUE)\nP == x # 0\n====\n";
    let temp_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPROPERTIES T P\n";
    for b in BACKENDS {
        for mode in [&[][..], &["--no-trace"][..]] {
            let at = format!("PQ {b} {mode:?}");
            let (code, v) = check("InitPropOrder", tla, pq_cfg, b, mode);
            assert_eq!(code, Some(13), "{at}: {v}");
            assert_eq!(v["violation"]["kind"], "initial", "{at}: {v}");
            assert_eq!(v["violation"]["property"], "P", "{at}: {v}");
            if mode.is_empty() {
                assert_eq!(xs(&v), [0], "{at}: {v}");
            }

            let at = format!("QP {b} {mode:?}");
            let (code, v) = check("InitPropOrder", tla, qp_cfg, b, mode);
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");

            let at = format!("TP {b} {mode:?}");
            let (code, v) = check("InitPropAfterTemporal", temp_tla, temp_cfg, b, mode);
            assert_eq!(code, Some(255), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert_eq!(v["error"]["kind"], "temporal_evaluation", "{at}: {v}");
        }
    }
}

#[test]
fn simulation_counts_no_states_from_a_failed_init_batch() {
    let tla = r#"---- MODULE LateError ----
EXTENDS Integers, TLC
VARIABLE x
Init == (x = 0) \/ (x = 1) \/ (x = 2 /\ Assert(FALSE, "late init"))
Next == UNCHANGED x
Keep == x = 1 => Assert(FALSE, "constraint")
Inv == x # 0
====
"#;
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for b in EVERY_BACKEND {
        let (code, v) = check("LateError", tla, cfg, b, MODES[5]);
        if forced(b) {
            assert_unsupported(b, code, &v);
            continue;
        }
        assert_eq!(code, Some(255), "{b}: {v}");
        assert_eq!(v["error"]["kind"], "init_evaluation", "{b}: {v}");
        assert_eq!(v["simulation"]["states_generated"], 0, "{b}: {v}");
        assert_eq!(v["simulation"]["traces_completed"], 0, "{b}: {v}");
        assert!(v["trace"].is_null(), "{b}: {v}");
    }
}

/// TLC misses the violation and completes 5 traces (27 generated).
/// The retained initial state x = 0 violates P before any behavior starts.
#[test]
fn simulation_checks_kept_initial_state_properties() {
    let tla = "---- MODULE SimProps ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x \\in 0..1\nNext == UNCHANGED x\nP == x # 0\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPROPERTY P\n";
    for b in EVERY_BACKEND {
        let (code, v) = check("SimProps", tla, cfg, b, MODES[5]);
        if forced(b) {
            assert_unsupported(b, code, &v);
            continue;
        }
        assert_eq!(code, Some(13), "{b}: {v}");
        assert_eq!(v["violation"]["kind"], "initial", "{b}: {v}");
        assert_eq!(v["violation"]["property"], "P", "{b}: {v}");
        assert_eq!(xs(&v), [0], "{b}: {v}");
        assert_eq!(v["simulation"]["traces_completed"], 0, "{b}: {v}");
        assert_eq!(v["simulation"]["states_generated"], 2, "{b}: {v}");
    }
}

/// `warpspec conform` requests `--all-init`, so an earlier initial state failing an invariant
/// must not cut `Init` before later initial states that the observation log matches
#[test]
fn conform_preserves_initial_states_past_failing_invariant() {
    let tla = "---- MODULE ConformInit ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..1\nNext == UNCHANGED x\nInv == x = 1\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n";
    let dir = tempfile::tempdir().expect("a temp dir");
    let (p, c) = write_spec(dir.path(), "ConformInit", tla, cfg);
    let log = dir.path().join("log.jsonl");
    std::fs::write(&log, "{\"x\":1}\n").expect("write observation log");
    for b in BACKENDS {
        for extra in [&[][..], &["--no-invariants"][..]] {
            let mut args = vec![
                "conform",
                arg(&p),
                arg(&c),
                arg(&log),
                "--cpu-backend",
                b,
                "--json",
            ];
            args.extend_from_slice(extra);
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{b} {extra:?}: {v}");
            assert_eq!(v["verdict"], "conforms", "{b} {extra:?}: {v}");
            assert_eq!(v["matched"], 1, "{b} {extra:?}: {v}");
        }
    }
}
