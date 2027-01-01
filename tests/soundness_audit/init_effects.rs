//! Effects in TLC's order: TLC checks each initial state as Init finds it, so Init's prints
//! interleave with its invariants' and stop at the first failure, and its liveness checker
//! evaluates an action again for each ENABLED atom, however the atom names it. A check whose
//! effects warpspec cannot run in that order is refused, never run out of it

use serde_json::{Value, json};

use crate::evaluation_order::{self, assert_declined_after};
use crate::gen_error_class::{Answer, Decline, EVERY_BACKEND, forced};
use crate::harness::{json, run};
use crate::support::{BACKENDS, Tlc, arg, assert_report, write_spec};

/// The exit code and report of checking `tla` (module `name`) with `cfg` on `backend`, with
/// `extra` flags
fn check(
    dir: &std::path::Path,
    name: &str,
    tla: &str,
    cfg: &str,
    backend: &str,
    extra: &[&str],
) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let mut args = vec![
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend(extra);
    let out = run(&args);
    (out.status.code(), json(&out))
}

/// The lines the check printed
fn prints(v: &Value) -> Vec<String> {
    v["prints"]
        .as_array()
        .unwrap_or_else(|| panic!("prints: {v}"))
        .iter()
        .map(|p| p.as_str().expect("a printed line").to_string())
        .collect()
}

/// The variables of each state of the report's trace
fn trace(v: &Value) -> Vec<Value> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| s["vars"].clone())
        .collect()
}

/// Asserts automatic selection declined a storage mode only a compiled search has, on a model
/// whose effects no compiled search may run
fn assert_storage_declined(at: &str, code: Option<i32>, v: &Value) {
    let why = evaluation_order::Decline::Generation("require a compiled CPU search");
    assert_declined_after(at, code, v, why, &[]);
}

/// The liveness cfgs, then the same checks with the safety search alone
const WITH_LIVENESS: &str = "PROPERTY P\n";

/// Init prints as it finds each state, and Inv prints as TLC checks that state
const PRINT_ORDER: &str = r"---- MODULE PrintInitOrder ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in 0..2 /\ PrintT(100 + x)
Next == UNCHANGED x
Inv == PrintT(110 + x) /\ x # 1
P == <>(x = 0)
====
";

/// TLC prints 100, 110, 101, 111 and stops on Inv at x = 1 (exit 12), with the liveness
/// pass and with the safety search alone. warpspec once ran all of Init's prints before any
/// invariant's, printing 100, 101, 102, 110, 111; it now checks each initial state as Init
/// generates it
#[test]
fn an_invariant_prints_after_each_init_print_in_tlcs_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        for live in [WITH_LIVENESS, ""] {
            let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{live}");
            let (code, v) = check(dir.path(), "PrintInitOrder", PRINT_ORDER, &cfg, b, &[]);
            let at = format!("{live:?} {b}: {v}");
            if forced(b) {
                Decline::Effects.assert(&at, code, &v);
                continue;
            }
            assert_eq!(code, Some(12), "{at}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}");
            assert_eq!(trace(&v), [json!({"x": 1})], "{at}");
            assert_eq!(prints(&v), ["100", "110", "101", "111"], "{at}");
        }
    }
}

/// Init prints 100 + x for x = 0 to 3, and Check fails at x = 0; `Keep` makes the CONSTRAINT
/// prune x = 0
const INIT_AFTER: &str = r"---- MODULE InitAfterInv ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in 0..3 /\ PrintT(100 + x)
Next == UNCHANGED x
Keep == x > 0
Check == x > 0
P == <>(x > 0)
====
";

/// TLC prints only 100 and stops on Check at x = 0 (exit 12), whether the CONSTRAINT keeps or
/// prunes it, with the liveness pass and with the safety search alone, and spilled where the
/// state is kept; a pruned one stops the check before any search, so no pass spills.
/// warpspec once printed through 103
#[test]
fn init_prints_nothing_after_a_failed_invariant() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    for b in BACKENDS {
        for keep in ["", "CONSTRAINT Keep\n"] {
            let spilled: &[&str] = match keep {
                "" => &["--spill", spill, "--spill-ram", "0"],
                _ => &[],
            };
            for (live, extra) in [
                (WITH_LIVENESS, &[][..]),
                (WITH_LIVENESS, spilled),
                ("", &[]),
            ] {
                let cfg = format!("INIT Init\nNEXT Next\n{keep}INVARIANT Check\n{live}");
                let (code, v) = check(dir.path(), "InitAfterInv", INIT_AFTER, &cfg, b, extra);
                let at = format!("{keep:?} {live:?} {b} {extra:?}: {v}");
                if forced(b) {
                    Decline::Effects.assert(&at, code, &v);
                    continue;
                }
                if !extra.is_empty() {
                    assert_storage_declined(&at, code, &v);
                    continue;
                }
                assert_eq!(code, Some(12), "{at}");
                assert_eq!(v["violation"]["property"], "Check", "{at}");
                assert_eq!(prints(&v), ["100"], "{at}");
                assert_eq!(trace(&v), [json!({"x": 0})], "{at}");
            }
        }
    }
}

/// Inv prints as TLC checks each initial state, and Init prints nothing
const INV_PRINTS: &str = r"---- MODULE InvPrintOnly ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in 0..2
Next == UNCHANGED x
Inv == PrintT(110 + x) /\ x # 1
====
";

/// TLC prints 110 and 111 and stops on Inv at x = 1 (exit 12): with no effect in Init the
/// search runs the invariant's prints in TLC's order. A compiled search asked for by name is
/// granted no effects, so it declines
#[test]
fn an_invariant_that_prints_runs_when_init_prints_nothing() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in EVERY_BACKEND {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let (code, v) = check(dir.path(), "InvPrintOnly", INV_PRINTS, cfg, b, &[]);
        if forced(b) {
            Decline::Effects.assert(b, code, &v);
            continue;
        }
        let answer = Answer::initial(12, &["x = 1"]).prints(&["110", "111"]);
        answer.assert(b, code, &v);
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
    }
}

/// A prints as TLC evaluates it, and the PROPERTY reads `ENABLED A` directly or through `Can`
const PRINT_ENABLED: &str = r"---- MODULE PrintInEnabled ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
A == PrintT(991) /\ x' = 1 - x
Next == A
Can == ENABLED A
P == <>(x = 1 /\ ENABLED A)
PNamed == <>(x = 1 /\ Can)
====
";

/// TLC prints 991 four times, as its liveness checker evaluates A again for the ENABLED atom,
/// and reports P violated (exit 13); warpspec once printed it three times, as only a label
/// naming ENABLED marked the atom. Tier 0 (`AUTO_COLD`) follows TLC's tableau schedule and
/// reproduces all four prints and the violation; the compiled backends still refuse cleanly
#[test]
fn a_printing_action_under_enabled_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        for property in ["P", "PNamed"] {
            let cfg = format!("INIT Init\nNEXT Next\nPROPERTY {property}\n");
            let (code, v) = check(dir.path(), "PrintInEnabled", PRINT_ENABLED, &cfg, b, &[]);
            let at = format!("{property} {b}: {v}");
            if b == crate::harness::AUTO_COLD {
                assert_eq!(code, Some(13), "{at}");
                assert_eq!(v["result"], "violation", "{at}");
                assert_eq!(v["violation"]["property"], property, "{at}");
                assert_eq!(v["stats"]["distinct"], 2, "{at}");
                assert_eq!(v["stats"]["generated"], 3, "{at}");
                assert_eq!(v["stats"]["depth"], 2, "{at}");
                assert_eq!(prints(&v), ["991", "991", "991", "991"], "{at}");
            } else {
                Decline::Effects.assert(&at, code, &v);
            }
        }
    }
}

/// P prints each time TLC's liveness checker evaluates it, on each state it expands
const PRINT_ATOM: &str = r#"---- MODULE SourceAtomOrder ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {0, 1}
Next == PrintT(<<"next", x>>) /\ IF x < 2 THEN x' = x + 2 ELSE UNCHANGED x
P == PrintT(<<"atom", x>>) /\ x = 3
Goal == []<>P
====
"#;

/// TLC prints P's `<<"atom", x>>` as its liveness checker evaluates P, interleaved with
/// Next's prints (once per outgoing edge in `LiveCheck.addNextState` since `<>[]~P` is in
/// `checkAction`). Tier 0 (`AUTO_COLD`) follows TLC's schedule and reproduces every search
/// print in order, then replays Next and the property on the lasso
#[test]
fn a_printing_state_predicate_replays_on_the_lasso() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Goal\n";
    for b in BACKENDS {
        let (code, v) = check(dir.path(), "SourceAtomOrder", PRINT_ATOM, cfg, b, &[]);
        let at = format!("{b}: {v}");
        if b == crate::harness::AUTO_COLD {
            assert_eq!(code, Some(13), "{at}");
            assert_eq!(v["result"], "violation", "{at}");
            assert_eq!(v["violation"]["property"], "Goal", "{at}");
            assert_eq!(v["stats"]["distinct"], 4, "{at}");
            assert_eq!(v["stats"]["generated"], 6, "{at}");
            assert_eq!(v["stats"]["depth"], 2, "{at}");
            assert_eq!(
                prints(&v),
                [
                    "<<\"next\", 0>>",
                    "<<\"atom\", 0>>",
                    "<<\"atom\", 0>>",
                    "<<\"next\", 1>>",
                    "<<\"atom\", 1>>",
                    "<<\"atom\", 1>>",
                    "<<\"next\", 2>>",
                    "<<\"atom\", 2>>",
                    "<<\"next\", 3>>",
                    "<<\"atom\", 3>>",
                    "<<\"next\", 0>>",
                    "<<\"atom\", 0>>",
                    "<<\"atom\", 2>>",
                ],
                "{at}"
            );
        } else {
            Decline::Effects.assert(&at, code, &v);
        }
    }
}

/// Init prints 100 + x while the initial tableau atom for `P` divides by zero at x = 0.
/// TLC prints 100, reports the error, computes Init again (printing 100 and stopping on
/// `Inv`, 1 state) or, with no invariant, printing 100, 101 and 102 (3 states), and exits 255
const INIT_EFFECT_REPLAY: &str = r"---- MODULE InitEffectReplay ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in 0..2 /\ PrintT(100 + x)
Next == UNCHANGED x
Inv == x # 0
P == <>((1 \div x) = 0)
====
";

#[test]
fn init_effects_with_a_failing_initial_tableau_atom_print_both_passes() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    for b in BACKENDS {
        for (inv, violated, states, printed) in [
            (
                "INVARIANT Inv\n",
                json!({"property": "Inv"}),
                1,
                &["100", "100"][..],
            ),
            ("", Value::Null, 3, &["100", "100", "101", "102"]),
        ] {
            for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
                let cfg = format!("INIT Init\nNEXT Next\n{inv}PROPERTY P\n");
                let (code, v) = check(
                    dir.path(),
                    "InitEffectReplay",
                    INIT_EFFECT_REPLAY,
                    &cfg,
                    b,
                    extra,
                );
                let at = format!("{inv:?} {b} {extra:?}: {v}");
                if forced(b) {
                    Decline::Effects.assert(&at, code, &v);
                    continue;
                }
                // a spill budget needs a compiled search, which grants no effects
                if !extra.is_empty() {
                    assert_report(&at, code, v, &Tlc::Unsupported);
                    continue;
                }
                assert_eq!(code, Some(255), "{at}");
                assert_eq!(v["error"]["kind"], "temporal_evaluation", "{at}");
                assert_eq!(
                    v["error"]["message"], r"The second argument of \div is 0.",
                    "{at}"
                );
                assert_eq!(v["violation"], violated, "{at}");
                let stopped = &v["stopped_bfs"];
                assert_eq!(stopped["generated"], states, "{at}");
                assert_eq!(stopped["distinct"], states, "{at}");
                assert_eq!(stopped["depth"], 1, "{at}");
                assert_eq!(prints(&v), printed, "{at}");
            }
        }
    }
}

/// An ASSUME sets register 0, which Inv reads on the initial state beside a liveness PROPERTY
/// (`InitSpecAssumeReg`): TLC sets the register before it checks Init's states, so `Inv`
/// passes where it reads 1 (exit 0, 2 generated, 1 distinct) and is violated where it reads
/// 0 (exit 12 on `x = 0`), and the ASSUME's print appears once. The liveness pass's walk over
/// Init once dropped the ASSUME's write and failed evaluating Inv (exit 75). Confirmed with
/// TLC 2026.11.28
#[test]
fn an_assume_register_reaches_the_initial_invariant_beside_a_liveness_property() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let spec = |name: &str, want: u32| {
        format!(
            "---- MODULE {name} ----
EXTENDS Integers, TLC
VARIABLE x
ASSUME PrintT(\"assumed\") /\\ TLCSet(0, 1)
Init == x = 0
Next == x' = x
Inv == x = 0 /\\ TLCGet(0) = {want}
Goal == <>(x = 0)
====
"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\nPROPERTY Goal\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
            let refused = |at: &str, code, v: &Value| {
                let refused = forced(b) || !extra.is_empty();
                if refused {
                    Decline::Effects.assert_after(at, code, v, &["\"assumed\""]);
                }
                refused
            };
            let _ = std::fs::remove_dir_all(spill);
            let name = "InitSpecAssumeReg";
            let (code, v) = check(dir.path(), name, &spec(name, 1), cfg, b, extra);
            let at = format!("{name} {b} {extra:?}: {v}");
            if refused(&at, code, &v) {
                continue;
            }
            assert_eq!(code, Some(0), "{at}");
            assert_eq!(v["result"], "ok", "{at}");
            assert_eq!(v["stats"]["generated"], 2, "{at}");
            assert_eq!(v["stats"]["distinct"], 1, "{at}");
            assert_eq!(prints(&v), ["\"assumed\""], "{at}");

            let _ = std::fs::remove_dir_all(spill);
            let name = "InitSpecAssumeRegWrong";
            let (code, v) = check(dir.path(), name, &spec(name, 0), cfg, b, extra);
            let at = format!("{name} {b} {extra:?}: {v}");
            if refused(&at, code, &v) {
                continue;
            }
            assert_eq!(code, Some(12), "{at}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}");
            assert_eq!(trace(&v), [json!({"x": 0})], "{at}");
            assert_eq!(prints(&v), ["\"assumed\""], "{at}");
        }
    }
}

/// Effects inside liveness (`Print`, `PrintT`, `TLCSet`, `TLCGet`, `TLCGet("diameter")`) match
/// TLC's exact `OrderOfSolution` schedule on tier 0 (`AUTO_COLD`):
/// - `WF_x(Next)` with `PrintT`: prints 4 times per transition (BFS + `ENABLED` on succ + `<<Next>>` + `ENABLED` on stutter)
/// - `WF_x(Next)` with `TLCSet(42, TLCGet(42) + 1)` + `POSTCONDITION` reading `TLCGet(42)`: reaches 20 (5 * 4), matching TLC `-workers 1`
/// - `<>[]` with `Print` and `TLCGet("diameter")`: evaluates diameter as 1..depth and reproduces TLC's verdict
#[test]
fn effects_and_diameter_in_liveness_match_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");

    // 1. WF_x(Next) with PrintT + Termination (Euclid3 / ULEvenOdd shape)
    let wf_print = r#"---- MODULE WfPrint ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Step == x < 2 /\ x' = x + 1 /\ (x = 1 => PrintT(<<"done", x>>))
Done == x = 2 /\ UNCHANGED x
Next == Step \/ Done
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Termination == <>(x = 2)
====
"#;
    let (code, v) = check(
        dir.path(),
        "WfPrint",
        wf_print,
        "SPECIFICATION Spec\nPROPERTY Termination\n",
        crate::harness::AUTO_COLD,
        &["--tlc-ints"],
    );
    let at = format!("WfPrint: {v}");
    assert_eq!(code, Some(0), "{at}");
    assert_eq!(v["result"], "ok", "{at}");
    assert_eq!(v["stats"]["distinct"], 3, "{at}");
    assert_eq!(v["stats"]["generated"], 4, "{at}");
    assert_eq!(v["stats"]["depth"], 3, "{at}");
    assert_eq!(
        prints(&v),
        [
            "<<\"done\", 1>>",
            "<<\"done\", 1>>",
            "<<\"done\", 1>>",
            "<<\"done\", 1>>"
        ],
        "{at}"
    );

    // 2. WF_x(Next) with TLCSet/TLCGet + POSTCONDITION (Test2 shape): 5 states * 4 = 20
    let wf_reg = r#"---- MODULE WfRegPost ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCSet(42, 0)
Init == x = 0
Next == x' = (x + 1) % 5 /\ TLCSet(42, TLCGet(42) + 1)
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop1 == []<>(x = 1)
PostFail == PrintT(TLCGet(42)) /\ TLCGet(42) \in {1050, 2000}
PostPass == PrintT(TLCGet(42)) /\ TLCGet(42) = 20
====
"#;
    let (code, v) = check(
        dir.path(),
        "WfRegPost",
        wf_reg,
        "SPECIFICATION Spec\nPROPERTY Prop1\nPOSTCONDITION PostFail\n",
        crate::harness::AUTO_COLD,
        &["--tlc-ints"],
    );
    let at = format!("WfRegPost fail: {v}");
    assert_eq!(code, Some(10), "{at}");
    assert_eq!(v["violation"]["kind"], "postcondition", "{at}");
    assert_eq!(v["violation"]["property"], "PostFail", "{at}");
    assert_eq!(v["stats"]["distinct"], 5, "{at}");
    assert_eq!(v["stats"]["generated"], 6, "{at}");
    assert_eq!(v["stats"]["depth"], 5, "{at}");
    assert_eq!(v["postcondition"]["printed"], json!(["20"]), "{at}");

    let (code, v) = check(
        dir.path(),
        "WfRegPostPass",
        &wf_reg.replace("MODULE WfRegPost", "MODULE WfRegPostPass"),
        "SPECIFICATION Spec\nPROPERTY Prop1\nPOSTCONDITION PostPass\n",
        crate::harness::AUTO_COLD,
        &["--tlc-ints"],
    );
    let at = format!("WfRegPostPass: {v}");
    assert_eq!(code, Some(0), "{at}");
    assert_eq!(v["result"], "ok", "{at}");
    assert_eq!(v["postcondition"]["printed"], json!(["20"]), "{at}");

    // 3. Print + TLCGet("diameter") inside <>[] (both short-circuited violation and evaluated pass)
    let dia_fail = r#"---- MODULE DiaFail ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = FALSE
Next == x' = FALSE
Spec == Init /\ [][Next]_<<x>>
Prop == <>[](Print(x, x = TRUE) /\ TLCGet("diameter") > 0)
====
"#;
    let (code, v) = check(
        dir.path(),
        "DiaFail",
        dia_fail,
        "SPECIFICATION Spec\nPROPERTY Prop\n",
        crate::harness::AUTO_COLD,
        &["--tlc-ints"],
    );
    let at = format!("DiaFail: {v}");
    assert_eq!(code, Some(13), "{at}");
    assert_eq!(v["violation"]["property"], "Prop", "{at}");
    assert_eq!(v["stats"]["distinct"], 1, "{at}");
    assert_eq!(v["stats"]["generated"], 2, "{at}");
    assert_eq!(v["stats"]["depth"], 1, "{at}");
    assert_eq!(prints(&v), ["FALSE  FALSE", "FALSE  FALSE"], "{at}");

    let dia_pass = r#"---- MODULE DiaPass ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = IF x < 2 THEN x + 1 ELSE 2
Spec == Init /\ [][Next]_<<x>>
Prop == <>[](Print(x, TLCGet("diameter")) >= 1)
====
"#;
    let (code, v) = check(
        dir.path(),
        "DiaPass",
        dia_pass,
        "SPECIFICATION Spec\nPROPERTY Prop\n",
        crate::harness::AUTO_COLD,
        &["--tlc-ints"],
    );
    let at = format!("DiaPass: {v}");
    assert_eq!(code, Some(0), "{at}");
    assert_eq!(v["result"], "ok", "{at}");
    assert_eq!(v["stats"]["distinct"], 3, "{at}");
    assert_eq!(v["stats"]["generated"], 4, "{at}");
    assert_eq!(v["stats"]["depth"], 3, "{at}");
    // x=0 expanded after x=1 kept (diameter=2); x=1 after x=2 kept (diameter=3); x=2 (diameter=3)
    assert_eq!(prints(&v), ["0  2", "1  3", "2  3"], "{at}");
}

/// Time-varying liveness atoms and order-dependent liveness effects must refuse cleanly
/// instead of returning a verdict that differs from TLC:
/// - `P == <>(x + TLCGet("diameter") = 1)` holds at init (diameter 1) then flips on stutter (diameter 2)
/// - `P == <>(TLCGet("level") = x + 2)` on a self-loop is FALSE at init (level 1) and TRUE at level 2
/// - `P == <>(TLCSet(0, 10*TLCGet(0) + x) /\ x = 1)` depends on TLC's `SetOfStates` hash order
#[test]
fn time_varying_and_order_dependent_liveness_effects_are_refused() {
    let dir = tempfile::tempdir().expect("temp dir");

    let cases = [
        (
            "DiaFlip",
            "---- MODULE DiaFlip ----\n\
             EXTENDS Naturals, TLC\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == x' = 1\n\
             P == <>(x + TLCGet(\"diameter\") = 1)\n\
             ====\n",
            "INIT Init\nNEXT Next\nPROPERTY P\n",
        ),
        (
            "SelfLoopLevel",
            "---- MODULE SelfLoopLevel ----\n\
             EXTENDS Naturals, TLC\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == UNCHANGED x\n\
             P == <>(TLCGet(\"level\") = x + 2)\n\
             ====\n",
            "INIT Init\nNEXT Next\nPROPERTY P\n",
        ),
        (
            "NonCommReg",
            "---- MODULE NonCommReg ----\n\
             EXTENDS Naturals, TLC\n\
             VARIABLE x\n\
             ASSUME TLCSet(0, 0)\n\
             Init == x = 0\n\
             Next == x' = 1\n\
             Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
             P == <>(TLCSet(0, 10 * TLCGet(0) + x) /\\ x = 1)\n\
             Post == TLCGet(0) = 101\n\
             ====\n",
            "SPECIFICATION Spec\nPROPERTY P\nPOSTCONDITION Post\n",
        ),
        (
            "TraceInLive",
            "---- MODULE TraceInLive ----\n\
             EXTENDS Naturals, Sequences, TLC, TLCExt\n\
             VARIABLE x\n\
             Init == x = 0\n\
             Next == x' = 1\n\
             P == <>(x = 1 /\\ Len(Trace) = TLCGet(\"level\"))\n\
             ====\n",
            "INIT Init\nNEXT Next\nPROPERTY P\n",
        ),
        (
            "TlcCacheOrder",
            "---- MODULE TlcCacheOrder ----\n\
             EXTENDS Naturals, TLC, TLCExt\n\
             VARIABLE x\n\
             C(a) == TLCCache(a, 0)\n\
             Init == x = 0\n\
             Next == IF x = 0 THEN (x' = 2 \\/ x' = 1) ELSE x' = 1\n\
             P == <>(x # 0 /\\ C(x) = x)\n\
             ====\n",
            "INIT Init\nNEXT Next\nPROPERTY P\n",
        ),
        (
            "SfOrderDep",
            "---- MODULE SfOrderDep ----\n\
             EXTENDS Naturals, TLC\n\
             VARIABLE x\n\
             ASSUME TLCSet(0, 0)\n\
             Init == x = 0\n\
             A == x' = 1 - x /\\ TLCSet(0, x # x)\n\
             Next == x' = 1 - x\n\
             Spec == Init /\\ [][Next]_x /\\ SF_x(A)\n\
             P == []<>(TLCSet(0, x = x) /\\ x = 1)\n\
             Post == TLCGet(0) = FALSE\n\
             ====\n",
            "SPECIFICATION Spec\nPROPERTY P\nPOSTCONDITION Post\n",
        ),
    ];

    for (name, tla, cfg) in cases {
        let (code, v) = check(
            dir.path(),
            name,
            tla,
            cfg,
            crate::harness::AUTO_COLD,
            &["--tlc-ints"],
        );
        let at = format!("{name}: {v}");
        assert_eq!(code, Some(1), "{at}");
        assert_eq!(v["result"], "stopped", "{at}");
    }
}

/// Interval values stored in TLC registers (top-level or nested inside aggregates) round-trip
/// through postcondition evaluation
#[test]
fn interval_registers_round_trip_to_postcondition() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = r#"---- MODULE RegIntervalPost ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 0 /\ TLCSet(42, 1..2) /\ TLCSet(43, <<1..2, [r |-> -1..0]>>)
PostPass == TLCGet(42) = {1, 2} /\ TLCGet(43) = <<{1, 2}, [r |-> {-1, 0}]>>
PostFail == TLCGet(42) = {1}
====
"#;
    let (code, v) = check(
        dir.path(),
        "RegIntervalPost",
        tla,
        "INIT Init\nNEXT Next\nPOSTCONDITION PostPass\n",
        crate::harness::AUTO_COLD,
        &["--tlc-ints"],
    );
    let at = format!("RegIntervalPost pass: {v}");
    assert_eq!(code, Some(0), "{at}");
    assert_eq!(v["result"], "ok", "{at}");
    assert_eq!(v["stats"]["distinct"], 1, "{at}");

    let (code, v) = check(
        dir.path(),
        "RegIntervalPostFail",
        &tla.replace("MODULE RegIntervalPost", "MODULE RegIntervalPostFail"),
        "INIT Init\nNEXT Next\nPOSTCONDITION PostFail\n",
        crate::harness::AUTO_COLD,
        &["--tlc-ints"],
    );
    let at = format!("RegIntervalPost fail: {v}");
    assert_eq!(code, Some(10), "{at}");
    assert_eq!(v["result"], "violation", "{at}");
    assert_eq!(v["violation"]["kind"], "postcondition", "{at}");
    assert_eq!(v["violation"]["property"], "PostFail", "{at}");
}

/// A POSTCONDITION writes after the search, so its writes take precedence over the
/// search snapshot. An ASSUME supplies the final value only if the search cannot write it
#[test]
fn postcondition_reads_the_latest_numeric_register() {
    let dir = tempfile::tempdir().unwrap();
    for (initial, write, expected, code) in [
        ("ASSUME TLCSet(1, 3)", true, 3, 10),
        ("ASSUME TLCSet(1, 3)", true, 5, 0),
        ("", true, 5, 0),
        ("ASSUME TLCSet(1, 3)", false, 3, 0),
    ] {
        let set = if write { r"TLCSet(1, 5) /\ " } else { "" };
        let tla = format!(
            r"---- MODULE PostReg ----
EXTENDS Naturals, TLC
VARIABLE x
{initial}
Init == x = 0
Next == UNCHANGED x
Post == {set}PrintT(TLCGet(1)) /\ TLCGet(1) = {expected}
====
"
        );
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let (exit, v) = check(
                dir.path(),
                "PostReg",
                &tla,
                "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
                b,
                &["--threads", "1"],
            );
            let at = format!("{tla} {b}: {v}");
            assert_eq!(exit, Some(code), "{at}");
            assert_eq!(crate::harness::counts(&v), (1, 2, 1), "{at}");
            assert_eq!(
                v["postcondition"]["printed"],
                if write { json!(["5"]) } else { json!(["3"]) },
                "{at}"
            );
            if code == 10 {
                assert_eq!(v["violation"]["kind"], "postcondition", "{at}");
                assert_eq!(v["violation"]["property"], "Post", "{at}");
            }
        }
    }

    // TLC prints 5 in each case. A compiled search is granted no register writes, so it
    // declines before the POSTCONDITION could print the startup value of 3
    for (name, init, next, extra, cfg, why) in [
        (
            "RegInit",
            r"x = 0 /\ Write",
            "UNCHANGED x",
            "",
            "",
            Decline::Effects,
        ),
        (
            "RegNext",
            "x = 0",
            r"Write /\ UNCHANGED x",
            "",
            "",
            Decline::Effects,
        ),
        (
            "RegInv",
            "x = 0",
            "UNCHANGED x",
            "Inv == Write",
            "INVARIANT Inv",
            Decline::RegisterOutsideWalk,
        ),
        (
            "RegConstraint",
            "x = 0",
            "UNCHANGED x",
            "Good == Write",
            "CONSTRAINT Good",
            Decline::Effects,
        ),
    ] {
        let tla = format!(
            r"---- MODULE {name} ----
EXTENDS TLC, Naturals
VARIABLE x
ASSUME TLCSet(1, 3)
Write == TLCSet(1, x + 5)
Init == {init}
Next == {next}
{extra}
Post == PrintT(TLCGet(1)) /\ TLCGet(1) = 5
===="
        );
        let cfg = format!("INIT Init\nNEXT Next\n{cfg}\nPOSTCONDITION Post\n");
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(dir.path(), name, &tla, &cfg, b, &["--threads", "1"]);
            let at = format!("{name} {b}: {v}");
            if forced(b) {
                why.assert(&at, code, &v);
                assert!(v["postcondition"].is_null(), "{at}");
            } else {
                let answer = Answer::new(0, (1, 2, 1)).prints(&["5"]);
                answer.assert(&at, code, &v);
                assert_eq!(v["postcondition"]["printed"], json!(["5"]), "{at}");
            }
        }
    }
}

/// A direct TRUE stops Java TLC after Init. A constant that TLC already
/// evaluated before the checker existed leaves it running to x = 2 (exit 12).
/// Neither the integer 1 nor a string denotes the Boolean singleton
#[test]
fn assume_exit_stops_before_a_false_verdict() {
    let dir = tempfile::tempdir().unwrap();
    use crate::harness::{AUTO_COLD, counts};
    enum Exit {
        Active,
        Precomputed,
        Ignored,
    }
    for (setup, exit) in [
        (r#"ASSUME TLCSet("exit", TRUE)"#, Exit::Active),
        (
            r#"Stop == TLCSet("exit", TRUE)
ASSUME Stop"#,
            Exit::Precomputed,
        ),
        (r#"ASSUME TLCSet("exit", FALSE)"#, Exit::Ignored),
        (r#"ASSUME TLCSet("exit", 1)"#, Exit::Ignored),
        (r#"ASSUME TLCSet("exit", "TRUE")"#, Exit::Ignored),
    ] {
        let tla = format!(
            r#"---- MODULE ExitAssume ----
EXTENDS Naturals, TLC
VARIABLE x
{setup}
Init == x = 0
Next == x' = (x + 1) % 4
Inv == x < 2
====
"#
        );
        let cfg = match exit {
            Exit::Ignored => "INIT Init\nNEXT Next\n",
            Exit::Active | Exit::Precomputed => "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        };
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(dir.path(), "ExitAssume", &tla, cfg, b, &["--threads", "1"]);
            let at = format!("{setup} {b}: {v}");
            match exit {
                Exit::Ignored => {
                    assert_eq!(code, Some(0), "{at}");
                    assert_eq!(counts(&v), (4, 5, 4), "{at}");
                    assert_eq!(v["stats"]["queue"], 0, "{at}");
                }
                Exit::Active if !matches!(b, AUTO_COLD | "interp") => {
                    assert_eq!(code, Some(1), "{at}");
                    assert_eq!(v["result"], "stopped", "{at}");
                    for k in ["stats", "violation", "trace", "runner"] {
                        assert!(v[k].is_null(), "{at}");
                    }
                }
                Exit::Active => {
                    assert_eq!(code, Some(0), "{at}");
                    assert_eq!(counts(&v), (1, 1, 1), "{at}");
                    assert_eq!(v["stats"]["queue"], 1, "{at}");
                    assert!(v["trace"].is_null(), "{at}");
                }
                Exit::Precomputed => {
                    assert_eq!(code, Some(12), "{at}");
                    assert_eq!(v["violation"]["property"], "Inv", "{at}");
                    for k in ["generated", "distinct", "depth"] {
                        assert_eq!(crate::support::stop_totals(&v)[k], 3, "{at}");
                    }
                    assert_eq!(crate::support::stop_totals(&v)["queue"], 0, "{at}");
                    assert_eq!(v["trace"][2]["vars"]["x"], 2, "{at}");
                }
            }
        }
    }
}

/// TLC repeats the prefix that ran before the exception, including a failed
/// membership test inside the argument of the next Print
#[test]
fn init_evaluation_error_repeats_only_the_printed_prefix() {
    let dir = tempfile::tempdir().unwrap();
    for (value, fault) in [
        ("\"a\"", "x \\in Nat"),
        ("\"a\"", "x \\in Int"),
        ("1", "x \\in STRING"),
        ("1", "A[1] = 1"),
    ] {
        let tla = format!(
            r#"---- MODULE InitPrint ----
EXTENDS TLC, Integers
CONSTANT A
VARIABLE x
Init == x = {value} /\ Print("before", TRUE) /\ Print({fault}, TRUE) /\ PrintT("after")
Next == UNCHANGED x
===="#
        );
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(
                dir.path(),
                "InitPrint",
                &tla,
                "INIT Init\nNEXT Next\nCONSTANT A = ModelValue\n",
                b,
                &[],
            );
            if forced(b) {
                Decline::Effects.assert(&format!("{fault} {b}"), code, &v);
                continue;
            }
            assert_eq!(code, Some(75), "{b} {fault}: {v}");
            assert_eq!(v["error"]["kind"], "init_evaluation");
            assert_eq!(
                prints(&v),
                ["\"before\"  TRUE", "\"before\"  TRUE"],
                "{b} {fault}: {v}"
            );
            assert!(v["trace"].is_null());
            assert_eq!(v["stopped_bfs"]["generated"], 0, "{v}");
        }
    }
    let tla = r#"---- MODULE Register ----
EXTENDS TLC, Naturals
VARIABLE x
ASSUME TLCSet(1, 0)
Init == /\ x = 1
        /\ Print(TLCGet(1), TRUE)
        /\ TLCSet(1, TLCGet(1) + 1)
        /\ "a" \in Nat
Next == UNCHANGED x
===="#;
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check(
            dir.path(),
            "Register",
            tla,
            "INIT Init\nNEXT Next\n",
            b,
            &[],
        );
        if forced(b) {
            Decline::Effects.assert(b, code, &v);
            continue;
        }
        assert_eq!(code, Some(75), "{b}: {v}");
        assert_eq!(prints(&v), ["0  TRUE", "1  TRUE"], "{b}: {v}");
        assert_eq!(v["stopped_bfs"]["generated"], 0);
        assert!(v["trace"].is_null());
    }
}

#[test]
fn unsupported_lasso_alias_withholds_the_counterexample() {
    let dir = tempfile::tempdir().unwrap();
    let tla = r#"---- MODULE AliasLoop ----
EXTENDS TLC
VARIABLE x
Init == x = FALSE
Next == x' = ~x
Spec == Init /\ [][Next]_x
Fair == Spec /\ WF_x(Next)
Prop == <>(x # x)
Show == [flag |-> x, props |-> TLCGet("spec").impliedtemporals]
===="#;
    for spec in ["Spec", "Fair"] {
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let cfg = format!("SPECIFICATION {spec}\nPROPERTY Prop\nALIAS Show\n");
            let (code, v) = check(dir.path(), "AliasLoop", tla, &cfg, b, &[]);
            assert_eq!(code, Some(1), "{b} {spec}: {v}");
            assert_eq!(v["error"]["kind"], crate::harness::refusal_kind(&v), "{v}");
            assert_eq!(v["result"], "stopped");
            for field in ["lasso_trace", "trace", "violation", "stats"] {
                assert!(v[field].is_null(), "{field}: {v}");
            }
        }
    }
}

#[test]
fn a_powerset_trace_preserves_the_interval_expression() {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\n";
    for expr in [
        "SUBSET (1..7)",
        "<<SUBSET (1..7)>>",
        "[s |-> SUBSET (1..7)]",
    ] {
        let tla = format!(
            r"---- MODULE Power ----
EXTENDS Naturals
VARIABLE x
Init == x = {expr}
Next == x # x /\ UNCHANGED x
===="
        );
        for b in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(dir.path(), "Power", &tla, cfg, b, &[]);
            assert_eq!(code, Some(11), "{b}: {v}");
            assert_eq!(v["trace"][0]["tla"]["x"], expr);
            assert_eq!(v["trace"].as_array().unwrap().len(), 1);
        }
    }
    let nested = r"---- MODULE Nested ----
EXTENDS Naturals
VARIABLE x
Init == x = SUBSET ((SUBSET {1,2,3}) \ {{}})
Next == x # x /\ UNCHANGED x
====";
    let (code, v) = check(dir.path(), "Nested", nested, cfg, "interp", &[]);
    assert_eq!(code, Some(11), "{v}");
    assert_eq!(
        v["trace"][0]["tla"]["x"],
        "SUBSET ({{1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}})"
    );
    let pass = r"---- MODULE Power ----
EXTENDS Naturals
VARIABLE x
Init == x = SUBSET (1..7)
Next == UNCHANGED x
====";
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check(dir.path(), "Power", pass, cfg, b, &[]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(v["stats"]["generated"], 2);
        assert_eq!(v["stats"]["distinct"], 1);
        assert!(v["trace"].is_null());
    }
    let fail = pass.replace("====", "Inv == x # x\n====");
    // TLC: Inv violated by the initial state, then 2 generated and 1 distinct
    for b in EVERY_BACKEND {
        let (code, v) = check(
            dir.path(),
            "Power",
            &fail,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            b,
            &["--continue"],
        );
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        assert_eq!(crate::harness::counts(&v), (1, 2, 1), "{b}: {v}");
        assert_eq!(v["trace"][0]["tla"]["x"], "SUBSET (1..7)", "{b}: {v}");
    }
}

#[test]
fn lasso_recovery_runs_all_initial_states_and_the_closing_action() {
    let dir = tempfile::tempdir().unwrap();
    let tla = r#"---- MODULE Loop ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {0,1} /\ PrintT(<<"init",x>>)
Next == PrintT("next") /\ x' = (x+2)%4
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == []<>(x = 5)
===="#;
    let init = ["<<\"init\", 0>>", "<<\"init\", 1>>"];
    let expected = [init.as_slice(), &["\"next\""; 16], &init, &["\"next\""; 2]].concat();
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check(
            dir.path(),
            "Loop",
            tla,
            "SPECIFICATION Spec\nPROPERTY Prop\n",
            b,
            &[],
        );
        if matches!(b, "jit" | "rustc") {
            assert_eq!(code, Some(1), "{b}: {v}");
            assert_eq!(v["error"]["kind"], "generation");
            assert!(v["lasso_trace"].is_null());
            continue;
        }
        assert_eq!(code, Some(13), "{b}: {v}");
        assert_eq!(prints(&v), expected);
        assert_eq!(v["stats"]["generated"], 6);
        assert_eq!(v["stats"]["distinct"], 4);
        let lasso = &v["lasso_trace"];
        assert_eq!(lasso["cycle"][0]["vars"]["x"], 0);
        assert_eq!(lasso["cycle"][1]["vars"]["x"], 2);
        assert_eq!(lasso["back_to"], json!({"state":1,"action":"Next"}));
    }

    // the first component TLC completes needs a longer stem than stuttering at zero
    let choice = r"---- MODULE ChoicePrint ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == PrintT(x) /\ x' = IF x = 0 THEN 1 ELSE x
Spec == Init /\ [][Next]_x
Prop == []<>(x = 5)
====";
    let (code, v) = check(
        dir.path(),
        "ChoicePrint",
        choice,
        "SPECIFICATION Spec\nPROPERTY Prop\n",
        "interp",
        &[],
    );
    assert_eq!(code, Some(13), "{v}");
    assert_eq!(prints(&v), ["0", "1", "0"]);
    assert_eq!(v["lasso_trace"]["stem"][0]["vars"]["x"], 0);
    assert_eq!(v["lasso_trace"]["cycle"][0]["vars"]["x"], 1);
    assert_eq!(v["lasso_trace"]["back_to"]["action"], "Stuttering");
}

/// TLC (2026.11.28, `-workers 1`): 3 states generated, 2 distinct states, depth 2, and
/// `"init_probe"` printed once. Legacy TypeOK non-tuple sequence probing runs `Init`
/// speculatively and must not leak or duplicate `Init` effects into the checked run. A compiled
/// search asked for by name is granted no effects, so it declines and prints nothing
#[test]
fn typeok_non_tuple_sequence_probe_keeps_init_prints_once() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE TypeOkInitProbeAudit ----\n\
EXTENDS Integers, TLC\n\
VARIABLES x, y\n\
TypeOK == x \\in UNION {[1..n -> {1}] : n \\in 0..2} /\\ y \\in 0..1\n\
Init == x = <<1>> /\\ y = 0 /\\ PrintT(\"init_probe\")\n\
Next == y' = 1 - y /\\ UNCHANGED x\n\
====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check(
            dir.path(),
            "TypeOkInitProbeAudit",
            tla,
            cfg,
            b,
            &["--threads", "1"],
        );
        if forced(b) {
            Decline::Effects.assert(b, code, &v);
            continue;
        }
        let answer = Answer::new(0, (2, 3, 2)).prints(&["\"init_probe\""]);
        answer.assert(b, code, &v);
        assert_eq!(v["result"], "ok", "{b}: {v}");
    }
}
