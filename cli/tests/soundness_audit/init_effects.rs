//! Effects in TLC's order: TLC checks each initial state as Init finds it, so Init's prints
//! interleave with its invariants' and stop at the first failure, and its liveness checker
//! evaluates an action again for each ENABLED atom, however the atom names it. A check whose
//! effects warpspec cannot run in that order is refused, never run out of it

use serde_json::{Value, json};

use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, write_spec};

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
/// pass and with the safety search alone. The search runs all of Init's prints before any
/// invariant's, so warpspec once printed 100, 101, 102, 110, 111; it refuses the check
#[test]
fn an_invariant_that_prints_after_init_prints_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        for live in [WITH_LIVENESS, ""] {
            let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{live}");
            let (code, v) = check(dir.path(), "PrintInitOrder", PRINT_ORDER, &cfg, b, &[]);
            let at = format!("{live:?} {b}: {v}");
            assert_eq!(code, Some(1), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            assert!(prints(&v).is_empty(), "{at}");
            let m = v["error"]["message"].as_str().unwrap_or_default();
            assert!(
                m.contains("invariant Inv on an initial state")
                    && m.contains("runs TLC's TLCGet, TLCSet, Print or PrintT"),
                "{at}"
            );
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
/// search runs the invariant's prints in TLC's order
#[test]
fn an_invariant_that_prints_runs_when_init_prints_nothing() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
        let (code, v) = check(dir.path(), "InvPrintOnly", INV_PRINTS, cfg, b, &[]);
        let at = format!("{b}: {v}");
        assert_eq!(code, Some(12), "{at}");
        assert_eq!(v["violation"]["property"], "Inv", "{at}");
        assert_eq!(prints(&v), ["110", "111"], "{at}");
        assert_eq!(trace(&v), [json!({"x": 1})], "{at}");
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
/// naming ENABLED marked the atom. The lowering records that the atom searches an action, so
/// the check is refused whichever way the PROPERTY names it
#[test]
fn a_printing_action_under_enabled_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        for property in ["P", "PNamed"] {
            let cfg = format!("INIT Init\nNEXT Next\nPROPERTY {property}\n");
            let (code, v) = check(dir.path(), "PrintInEnabled", PRINT_ENABLED, &cfg, b, &[]);
            let at = format!("{property} {b}: {v}");
            assert_eq!(code, Some(1), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            assert!(prints(&v).is_empty(), "{at}");
            let m = v["error"]["message"].as_str().unwrap_or_default();
            assert!(
                m.contains("PrintT with liveness PROPERTIES is not supported"),
                "{at}"
            );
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
/// Next's prints; warpspec once ran P's atom without its print and lost every one. A
/// temporal formula that prints is refused before the search runs, so nothing is printed
#[test]
fn a_printing_state_predicate_in_a_property_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Goal\n";
    for b in BACKENDS {
        let (code, v) = check(dir.path(), "SourceAtomOrder", PRINT_ATOM, cfg, b, &[]);
        let at = format!("{b}: {v}");
        assert_eq!(code, Some(1), "{at}");
        assert_eq!(v["result"], "stopped", "{at}");
        assert!(prints(&v).is_empty(), "{at}");
        let m = v["error"]["message"].as_str().unwrap_or_default();
        assert!(m.contains("calls Print, PrintT or TLCSet"), "{at}");
    }
}

/// Init prints 100 + x while the initial tableau atom for `P` divides by zero at x = 0.
/// TLC prints 100, reports the error, replays Init (printing 100 again), checks `Inv` (or
/// finishes Init when no invariant fails), and exits 255. Because warpspec does not replay
/// Init's effects a second time, it refuses the combination cleanly before printing anything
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
fn init_effects_with_failing_initial_tableau_atom_are_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    for b in BACKENDS {
        for inv in ["INVARIANT Inv\n", ""] {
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
                assert_eq!(code, Some(1), "{at}");
                assert_eq!(v["result"], "stopped", "{at}");
                assert!(prints(&v).is_empty(), "{at}");
                let m = v["error"]["message"].as_str().unwrap_or_default();
                assert!(m.contains("replay Init a second time"), "{at}");
            }
        }
    }
}
