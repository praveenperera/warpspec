//! The first failure TLC meets, in the order it meets them, and the counts up to it: an
//! initial state that SYMMETRY folds into an earlier one is never checked, so a pruned initial
//! state's failure after it still stops the run, a pruned initial state's failed invariant
//! comes before a later kept one's, and a step that violates a `[][A]_v` property stops the
//! search before a later successor's error or failed invariant is reached, in memory and
//! spilled

use std::path::Path;

use serde_json::{Value, json};

use crate::evaluation_order::{Decline, assert_declined, forces_compiled};
use crate::harness::{AUTO_COLD, closing, json, repo, run};
use crate::support::{BACKENDS, arg, write_spec};

/// The exit code and report of checking `tla` (module `name`) with `cfg` on `backend`, with
/// `extra` flags
fn check(
    dir: &Path,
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

/// The variables of each state of the report's trace
fn trace(v: &Value) -> Vec<Value> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| s["vars"].clone())
        .collect()
}

/// `x = b` is a copy of `x = a` under the SYMMETRY, so TLC never checks it, and `x = c`,
/// which the CONSTRAINT prunes, is checked next
const SYM: &str = r"---- MODULE InitSymPruned ----
EXTENDS TLC
CONSTANTS A, B, C
VARIABLE x
Init == x \in {A, B, C}
Next == UNCHANGED x
Con == x # C
Sym == Permutations({A, B})
P == x = A
PPass == x # B
Inv == x # C
InvB == x # B
====
";

const SYM_CFG: &str =
    "CONSTANTS A = a B = b C = c\nINIT Init\nNEXT Next\nCONSTRAINT Con\nSYMMETRY Sym\n";

/// TLC: `P` violated by the initial state x = c (exit 13); with `INVARIANT Inv` and
/// `PROPERTY PPass`, `Inv` violated by it (exit 12), as with `INVARIANT InvB Inv`, where the
/// safety search alone runs. The generator must not judge `x = b` and drop the pruned
/// state's failure on its account
#[test]
fn a_state_symmetry_folds_is_not_checked_before_a_pruned_one() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let liveness: &[&[&str]] = &[&[], &["--spill", spill, "--spill-ram", "0"]];
    let safety: &[&[&str]] = &[
        &[],
        &["--compact", "64"],
        &["--compact", "64", "--spill", spill, "--spill-ram", "0"],
    ];
    let cases: [(&str, i32, &str, &[&[&str]]); 3] = [
        ("PROPERTY P\n", 13, "P", liveness),
        ("INVARIANT Inv\nPROPERTY PPass\n", 12, "Inv", liveness),
        ("INVARIANT InvB Inv\n", 12, "Inv", safety),
    ];
    for b in BACKENDS {
        for (checks, exit, name, modes) in cases {
            for extra in modes {
                let cfg = format!("{SYM_CFG}{checks}");
                let (code, v) = check(dir.path(), "InitSymPruned", SYM, &cfg, b, extra);
                let at = format!("{checks:?} {b} {extra:?}: {v}");
                assert_eq!(code, Some(exit), "{at}");
                assert_eq!(v["violation"]["property"], name, "{at}");
                assert_eq!(trace(&v), [json!({"x": "c"})], "{at}");
            }
        }
    }
}

/// TLC: First's step violates the property (exit 13, trace x = 0, x = 1) before Bad's
/// successor divides by zero, for `[][x' # 1]_x` and for a composition, with 2 states
/// generated and 2 distinct, the count up to that step
#[test]
fn a_failed_step_stops_the_search_before_a_later_error() {
    let regress = repo().join("specs/regress");
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for (module, property, decline) in [
            ("LivePureOrder", "Prop", None),
            (
                "LivePureOrderCdot",
                "CdotProp",
                Some(Decline::Generation(
                    "an action-level or temporal form as a value",
                )),
            ),
        ] {
            for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
                if !extra.is_empty() && (b == "interp" || (b == AUTO_COLD && decline.is_some())) {
                    continue;
                }
                let spec = regress.join(format!("{module}.tla"));
                let cfg = regress.join(format!("{module}.cfg"));
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&cfg),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{module} {b} {extra:?}: {v}");
                if let Some(why) = decline.filter(|_| forces_compiled(b)) {
                    assert_declined(&at, out.status.code(), &v, why);
                    continue;
                }
                assert_eq!(out.status.code(), Some(13), "{at}");
                assert_eq!(v["violation"]["property"], property, "{at}");
                assert_eq!(trace(&v), [json!({"x": 0}), json!({"x": 1})], "{at}");
                assert_eq!(totals(&v), (2, 2), "{at}");
            }
        }
    }
}

/// TLC meets x = 1, which fails Second, before x = 2, which fails First, the cfg's earlier
/// invariant (exit 12, trace x = 0, x = 1); under `LiveSafetyOrderDead.cfg` x = 0's successor
/// x = 2 fails Check before the initial x = 1 deadlocks (exit 12, trace x = 0, x = 2). The
/// liveness pass's replay once stopped there and then reported the level's lowest invariant
/// code or its deadlock: First, and a deadlock at x = 1 (exit 11)
#[test]
fn the_liveness_pass_reports_the_safety_failure_it_stops_at() {
    let regress = repo().join("specs/regress");
    let spec = regress.join("LiveSafetyOrder.tla");
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let cases = [
        ("LiveSafetyOrder.cfg", "Second", 1),
        ("LiveSafetyOrderDead.cfg", "Check", 2),
    ];
    for b in BACKENDS {
        for (cfg, invariant, last) in cases {
            for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
                let cfg_path = regress.join(cfg);
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&cfg_path),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{cfg} {b} {extra:?}: {v}");
                assert_eq!(out.status.code(), Some(12), "{at}");
                assert_eq!(v["violation"]["property"], invariant, "{at}");
                assert_eq!(trace(&v), [json!({"x": 0}), json!({"x": last})], "{at}");
            }
        }
    }
}

/// The report's distinct and generated counts
fn totals(v: &Value) -> (u64, u64) {
    let s = crate::harness::closing(v);
    (
        s["distinct"]
            .as_u64()
            .unwrap_or_else(|| panic!("distinct: {v}")),
        s["generated"]
            .as_u64()
            .unwrap_or_else(|| panic!("generated: {v}")),
    )
}

/// x = 1 comes before x = 2, which fails the invariant
const LATER: &str = r"---- MODULE LaterInvariant ----
VARIABLE x
Init == x = 0
First == x' = 1
Later == x' = 2
Next == First \/ Later
Act == [][x' # 1]_x
Inv == x # 2
====
";

/// TLC: First's step violates Act (exit 13, trace x = 0, x = 1, 2 states generated and 2
/// distinct) before Later's successor, which fails Inv, is added
#[test]
fn a_failed_step_comes_before_a_later_successors_invariant() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Act\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
            let (code, v) = check(dir.path(), "LaterInvariant", LATER, cfg, b, extra);
            let at = format!("{b} {extra:?}: {v}");
            assert_eq!(code, Some(13), "{at}");
            assert_eq!(v["violation"]["property"], "Act", "{at}");
            assert_eq!(trace(&v), [json!({"x": 0}), json!({"x": 1})], "{at}");
            assert_eq!(totals(&v), (2, 2), "{at}");
        }
    }
}

/// The CONSTRAINT prunes x = 0, which fails Zero, and keeps x = 1, which fails One, a lower
/// invariant code
const PRUNED_FIRST: &str = r"---- MODULE PrunedThenKept ----
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
One == x # 1
Zero == x # 0
Keep == x # 0
Live == <>(x = 2)
====
";

/// TLC checks x = 0 first and stops on Zero (exit 12, trace x = 0), with the liveness pass and
/// with the safety search alone; under -continue it reports both
#[test]
fn a_pruned_initial_state_fails_before_a_later_kept_one() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let base = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANTS One Zero\n";
    let liveness: &[&[&str]] = &[&[], &["--spill", spill, "--spill-ram", "0"]];
    let safety: &[&[&str]] = &[
        &[],
        &["--compact", "64"],
        &["--compact", "64", "--spill", spill, "--spill-ram", "0"],
    ];
    for b in BACKENDS {
        for (checks, modes) in [("PROPERTY Live\n", liveness), ("", safety)] {
            for extra in modes {
                let cfg = format!("{base}{checks}");
                let (code, v) = check(dir.path(), "PrunedThenKept", PRUNED_FIRST, &cfg, b, extra);
                let at = format!("{checks:?} {b} {extra:?}: {v}");
                assert_eq!(code, Some(12), "{at}");
                assert_eq!(v["violation"]["property"], "Zero", "{at}");
                assert_eq!(trace(&v), [json!({"x": 0})], "{at}");
            }
        }
        let (code, v) = check(
            dir.path(),
            "PrunedThenKept",
            PRUNED_FIRST,
            base,
            b,
            &["--continue"],
        );
        assert_eq!(code, Some(12), "{b}: {v}");
        let mut names: Vec<&str> = v["violations"]
            .as_array()
            .unwrap_or_else(|| panic!("violations: {v}"))
            .iter()
            .filter_map(|f| f["name"].as_str())
            .collect();
        names.sort_unstable();
        assert_eq!(names, ["One", "Zero"], "{b}: {v}");
    }
}

/// One initial state of six model values whose orbit under the SYMMETRY has 720 images, each
/// as large as the state's values: a safety model has no check whose order needs them, so the
/// generator makes none. TLC: no error, 2 states generated, 1 distinct
#[cfg(target_os = "linux")]
#[test]
fn a_safety_model_keeps_no_initial_orbit() {
    use std::os::unix::process::CommandExt;

    let blob = format!("\"{}\"", "s".repeat(113_000));
    let ink = vec!["Blob"; 64].join(", ");
    let tla = format!(
        "---- MODULE SymOrbit ----\nEXTENDS TLC\nCONSTANTS Models, a, b, c, d, e, f\nVARIABLES ids, ink\nBlob == {blob}\nInit == ids = <<a, b, c, d, e, f>> /\\ ink = <<{ink}>>\nNext == UNCHANGED <<ids, ink>>\nSym == Permutations(Models)\n====\n"
    );
    let cfg = "INIT Init\nNEXT Next\nSYMMETRY Sym\nCONSTANT Models = {a, b, c, d, e, f}\nCONSTANTS a = a b = b c = c d = d e = e f = f\n";
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "SymOrbit", &tla, cfg);
    let mut cmd = crate::harness::warpspec(&[
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
        "--no-cache",
    ]);
    // the 720 images of the state's values took over 4 GiB
    let limit = libc::rlimit {
        rlim_cur: 4 << 30,
        rlim_max: 4 << 30,
    };
    // SAFETY: setrlimit is async-signal-safe and touches no memory of the parent's
    unsafe {
        cmd.pre_exec(move || {
            if libc::setrlimit(libc::RLIMIT_AS, &limit) == 0 {
                Ok(())
            } else {
                Err(std::io::Error::last_os_error())
            }
        });
    }
    let out = cmd.output().expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(totals(&v), (1, 2), "{v}");
}

/// A step that violates `[][x' = 0]_x` is pruned by CONSTRAINT `Keep`: TLC counts the pruned
/// successor before stopping (exit 13, 2 generated and 1 distinct, trace 0 -> 1). The JIT
/// once emitted constrained generation events after pruned checks, reporting 1 generated
const PRUNED_COUNT: &str = r"---- MODULE PrunedCount ----
VARIABLE x
Init == x = 0
Next == x' = 1
Keep == x = 0
P == [][x' = 0]_x
====
";

/// The first action of `A \cdot B` generates an intermediate state before `B` violates `P`:
/// TLC counts that intermediate state before stopping (exit 13, 3 generated and 2 distinct,
/// trace 0 -> 2). The JIT once emitted constrained generation events after kept states,
/// reporting 2 generated
const CDOT_EARLY_STOP: &str = r"---- MODULE CdotEarlyStop ----
VARIABLE x
Init == x = 0
A == x' = 1
B == x' = 2
Next == A \cdot B
P == [][x' = 0]_x
====
";

#[test]
fn constrained_and_cdot_states_before_first_action_failure_are_counted() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let cases = [
        (
            "PrunedCount",
            PRUNED_COUNT,
            "INIT Init\nNEXT Next\nCONSTRAINT Keep\nPROPERTY P\n",
            (1u64, 2u64),
            [json!({"x": 0}), json!({"x": 1})],
            true,
            None,
        ),
        (
            "CdotEarlyStop",
            CDOT_EARLY_STOP,
            "INIT Init\nNEXT Next\nPROPERTY P\n",
            (2u64, 3u64),
            [json!({"x": 0}), json!({"x": 2})],
            false,
            Some(Decline::Generation("an unsupported action entry")),
        ),
    ];
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for (name, tla, cfg, want_totals, want_trace, pruned_last, decline) in &cases {
            for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
                if !extra.is_empty() && (b == "interp" || (b == AUTO_COLD && decline.is_some())) {
                    continue;
                }
                let (code, v) = check(dir.path(), name, tla, cfg, b, extra);
                let at = format!("{name} {b} {extra:?}: {v}");
                if let Some(why) = decline.filter(|_| forces_compiled(b)) {
                    assert_declined(&at, code, &v, why);
                    continue;
                }
                assert_eq!(code, Some(13), "{at}");
                assert_eq!(v["violation"]["property"], "P", "{at}");
                assert_eq!(totals(&v), *want_totals, "{at}");
                assert_eq!(trace(&v), *want_trace, "{at}");
                let last = v["trace"].as_array().expect("trace").last().expect("last");
                assert_eq!(
                    last["pruned"].as_bool().unwrap_or(false),
                    *pruned_last,
                    "{at}"
                );
            }
        }
    }
}

/// Expanding x = 1 generates x = 3, which divides by zero in P's state atom before expanding
/// x = 2 in the same level generates x = 4 violating Inv. TLC stops on P's evaluation error
/// (exit 255, 4 generated, 4 distinct, 2 on queue, depth 3, behavior 0 -> 1); warpspec stops on
/// it too rather than hiding it behind Inv (exit 12, trace 0 -> 2 -> 4)
const ATOM_THIS_LEVEL: &str = r"---- MODULE AtomThisLevel ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == CASE x = 0 -> x' \in {1, 2} [] x = 1 -> x' = 3 [] x = 2 -> x' = 4 [] OTHER -> UNCHANGED x
Inv == x # 4
P == <>(IF x = 3 THEN 1 \div (x - 3) = 0 ELSE FALSE)
====
";

#[test]
fn an_earlier_source_states_atom_error_stops_before_a_later_invariant_in_the_same_level() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY P\n";
    let (spec, conf) = write_spec(dir.path(), "AtomThisLevel", ATOM_THIS_LEVEL, cfg);
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                b,
                "--json",
            ];
            args.extend(extra);
            let out = run(&args);
            let v = json(&out);
            let at = format!("{b} {extra:?}: {v}");
            assert_eq!(out.status.code(), Some(255), "{at}");
            assert_eq!(v["result"], "error", "{at}");
            assert_eq!(v["error"]["kind"], "liveness_evaluation", "{at}");
            assert!(v["violation"].is_null(), "{at}");
            assert_eq!(trace(&v), [json!({"x": 0}), json!({"x": 1})], "{at}");
            assert_eq!(v["error"]["atom"], "P: state predicate 0", "{at}");
            assert_eq!(closing(&v)["generated"], 4, "{at}");
            assert_eq!(closing(&v)["distinct"], 4, "{at}");
            assert_eq!(closing(&v)["queue"], 2, "{at}");
            assert_eq!(closing(&v)["depth"], 3, "{at}");
        }
    }
}

/// x = 0 and x = 1 expand to x = 2 and x = 3. TLC evaluates `[]<>P`'s state predicate on a
/// state when it expands it, not when it finds it, so x = 1's successor x = 3 fails Inv
/// before x = 2, where P divides by zero, is expanded (exit 12, trace 1 -> 3)
const EARLIER_ATOM_LATER_INV: &str = r"---- MODULE EarlierAtomLaterInv ----
EXTENDS Integers
VARIABLE x
Init == x \in {0, 1}
Next == IF x < 2 THEN x' = x + 2 ELSE UNCHANGED x
Inv == x # 3
P == x # 2 \/ 1 \div (x - 2) = 1
Goal == []<>P
====
";

#[test]
fn a_source_state_atom_is_evaluated_when_the_state_is_expanded() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY Goal\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
            let name = "EarlierAtomLaterInv";
            let (code, v) = check(dir.path(), name, EARLIER_ATOM_LATER_INV, cfg, b, extra);
            let at = format!("{b} {extra:?}: {v}");
            assert_eq!(code, Some(12), "{at}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}");
            assert_eq!(trace(&v), [json!({"x": 1}), json!({"x": 3})], "{at}");
            assert!(v["error"].is_null(), "{at}");
        }
    }
}

/// TLC adds an initial state to the liveness graph, evaluating the tableau's state
/// predicates, before it checks the invariants, so x = 0's division by zero in P stops the
/// run (TLC exits 255) and is reported first, then Inv's violation its replay of Init finds
const INIT_GRAPH_BEFORE_INV: &str = r"---- MODULE InitGraphBeforeInv ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x # 0
P == <>(IF x = 0 THEN 1 \div (x - x) = 0 ELSE TRUE)
====
";

#[test]
fn an_initial_tableau_atom_error_comes_before_the_initial_invariant() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY P\n";
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
            let name = "InitGraphBeforeInv";
            let (code, v) = check(dir.path(), name, INIT_GRAPH_BEFORE_INV, cfg, b, extra);
            let at = format!("{b} {extra:?}: {v}");
            assert_eq!(code, Some(255), "{at}");
            assert_eq!(v["result"], "error", "{at}");
            assert_eq!(v["error"]["kind"], "temporal_evaluation", "{at}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}");
            assert_eq!(trace(&v), [json!({"x": 0})], "{at}");
            assert_eq!(v["error"]["invariant"], "P: state predicate 0", "{at}");
        }
    }
}

/// x = 0 divides by zero in P's tableau atom, then Init's second branch divides by zero
const INIT_AFTER_ATOM: &str = r"---- MODULE InitAfterAtom ----
EXTENDS Naturals
VARIABLE x
Init == x = 0 \/ x = (2 \div 0)
Next == UNCHANGED x
Inv == x # 0
P == <>((1 \div x) = 0)
====
";

/// P's tableau atom divides by zero on both initial states, x = 1 failing Inv
const TWO_ATOMS: &str = r"---- MODULE TwoAtoms ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
Inv == x # 1
P == <>((1 \div (x - x)) = 0)
====
";

/// Once an initial state's tableau atom raises, TLC prints the error and computes Init again
/// to find the expression that raised it, checking each state it already found and adding
/// the rest to the liveness graph: a failed invariant there ends the replay, reported after the
/// atom's error (exit 255), and an error there, Init's own or another state's atom's, is the
/// run's error (TLC's exit 75, `init_evaluation` or `property_evaluation`). Confirmed with TLC
/// 2026.11.28
#[test]
fn an_initial_tableau_atom_error_stops_where_tlcs_replay_of_init_does() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        ("InitAfterAtom", INIT_AFTER_ATOM, "", 75, "init_evaluation"),
        (
            "InitAfterAtom",
            INIT_AFTER_ATOM,
            "INVARIANT Inv\n",
            255,
            "temporal_evaluation",
        ),
        ("TwoAtoms", TWO_ATOMS, "", 75, "property_evaluation"),
        (
            "TwoAtoms",
            TWO_ATOMS,
            "INVARIANT Inv\n",
            75,
            "property_evaluation",
        ),
    ];
    for b in BACKENDS {
        for (name, tla, inv, want, kind) in cases {
            let cfg = format!("INIT Init\nNEXT Next\n{inv}PROPERTY P\n");
            let (code, v) = check(dir.path(), name, tla, &cfg, b, &[]);
            let at = format!("{name} {b} {inv:?}: {v}");
            assert_eq!(code, Some(want), "{at}");
            assert_eq!(v["error"]["kind"], kind, "{at}");
            if want == 75 {
                assert!(v["violation"].is_null(), "{at}");
            } else {
                assert_eq!(v["violation"]["property"], "Inv", "{at}");
                assert_eq!(trace(&v), [json!({"x": 0})], "{at}");
            }
        }
    }
}

/// P's tableau atom divides by zero at the kept x = 0, before x = 1 fails Inv, with or without
/// the CONSTRAINT that prunes x = 1
const INIT_ORDER_DIV: &str = r"---- MODULE InitOrderDiv ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in 0..1
Next == UNCHANGED x
Bad == 1 \div x = 1
P == <>Bad
Inv == x # 1
Keep == x # 1
====
";

/// TLC adds x = 0 to the liveness graph, whose tableau atom raises, before it checks the
/// next initial state, so the run stops on the atom's error (exit 255) and then reports the
/// x = 1 that fails Inv in its replay of Init, whether the CONSTRAINT prunes it or keeps it:
/// a pruned state's failed invariant never comes before an earlier kept state's tableau
/// error. In memory and with the liveness graph spilled
#[test]
fn a_kept_initial_states_tableau_error_comes_before_a_later_pruned_failure() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    for b in BACKENDS {
        for constraint in ["", "CONSTRAINT Keep\n"] {
            for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
                let cfg = format!("INIT Init\nNEXT Next\nPROPERTY P\nINVARIANT Inv\n{constraint}");
                let (code, v) = check(dir.path(), "InitOrderDiv", INIT_ORDER_DIV, &cfg, b, extra);
                let at = format!("{constraint:?} {b} {extra:?}: {v}");
                assert_eq!(code, Some(255), "{at}");
                assert_eq!(v["error"]["kind"], "temporal_evaluation", "{at}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}");
                assert_eq!(trace(&v), [json!({"x": 1})], "{at}");
                assert_eq!(v["error"]["invariant"], "P: state predicate 0", "{at}");
            }
        }
    }
}

/// `<>P \/ <>Q` negates to `[]~P /\ []~Q`: TLC's tableau node checks `~P` before `~Q`, so on
/// `x = 0` where `P` holds, `~P` makes the node inconsistent without evaluating `Q`
const TABLEAU_MASKED: &str = r#"---- MODULE TableauMasked ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1
P == x = 0
Q == IF x = 0 THEN Assert(FALSE, "skipped atom") ELSE FALSE
R == IF x = 1 THEN Assert(FALSE, "R evaluated in tableau") ELSE FALSE
Inv == x # 0
Short1 == <>P \/ <>Q
Short2 == <>Q \/ <>P
Short3 == <>P \/ <>R
Short4 == []~P ~> <>Q
Short5 == <>P \/ (P ~> Q)
NonInit == (~P) ~> Q
====
"#;

/// TLC (`LiveCheck.java:640`, `TBGraphNode.java:106`):
/// - `Short1` with `Inv`: `~P` short-circuits on `x = 0`, so `Inv` fails (exit 12, trace `x = 0`)
/// - `Short1` without `Inv`: passes (exit 0, 3 generated, 2 distinct)
/// - `Short2` (`<>Q \/ <>P`): `~Q` runs first on `x = 0`, stopping on `Short2: state predicate 0`
///   with the general error (exit 255) even for `Assert`, since `x = 0` is an initial state
/// - `Short3` (`<>P \/ <>R`): `~P` skips `~R` on `x = 0`; on `x = 1` `~P` holds and `~R`'s
///   `Assert` fails (exit 14, 2 generated, 2 distinct, 1 queued, behavior `x = 0`)
/// - `Short4` (`[]~P ~> <>Q`): `~P` skips `~Q` on `x = 0`; violated at `0 -> 1 -> 1...` (exit 13)
/// - `Short5` (`<>P \/ (P ~> Q)`): `P` and `~P` clash, so `Q` is in no consistent node (exit 0)
/// - `NonInit` (`~P ~> Q`) with `Inv`: `~P` is false on `x = 0` in the initial node, and the
///   non-initial `[~Q]` node is only checked on expansion, so `Inv` still fails first (exit 12)
#[test]
fn a_skipped_tableau_predicate_does_not_mask_an_invariant_or_pass() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
            // with Inv: Inv must win (exit 12, trace x = 0)
            for prop in ["Short1", "NonInit"] {
                let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\nPROPERTY {prop}\n");
                let (code, v) = check(dir.path(), "TableauMasked", TABLEAU_MASKED, &cfg, b, extra);
                let at = format!("{prop}+Inv {b} {extra:?}: {v}");
                assert_eq!(code, Some(12), "{at}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}");
                assert_eq!(trace(&v), [json!({"x": 0})], "{at}");
                assert!(v["error"].is_null(), "{at}");
            }
            // without Inv: Short1 and Short5 pass (exit 0, 3 generated, 2 distinct)
            for prop in ["Short1", "Short5"] {
                let cfg = format!("INIT Init\nNEXT Next\nPROPERTY {prop}\n");
                let (code, v) = check(dir.path(), "TableauMasked", TABLEAU_MASKED, &cfg, b, extra);
                let at = format!("{prop} {b} {extra:?}: {v}");
                assert_eq!(code, Some(0), "{at}");
                assert_eq!(v["result"], "ok", "{at}");
                assert_eq!(v["stats"]["generated"], 3, "{at}");
                assert_eq!(v["stats"]["distinct"], 2, "{at}");
            }
            // Short2: Q comes before P, so Q errors on the initial state
            let (code, v) = check(
                dir.path(),
                "TableauMasked",
                TABLEAU_MASKED,
                "INIT Init\nNEXT Next\nPROPERTY Short2\n",
                b,
                extra,
            );
            let at = format!("Short2 {b} {extra:?}: {v}");
            assert_eq!(code, Some(255), "{at}");
            assert_eq!(v["error"]["kind"], "temporal_evaluation", "{at}");
            assert_eq!(v["error"]["invariant"], "Short2: state predicate 0", "{at}");
            // Short3: R is skipped on x = 0, reached on x = 1 (2 generated, 2 distinct, 1 queued)
            let (code, v) = check(
                dir.path(),
                "TableauMasked",
                TABLEAU_MASKED,
                "INIT Init\nNEXT Next\nPROPERTY Short3\n",
                b,
                extra,
            );
            let at = format!("Short3 {b} {extra:?}: {v}");
            assert_eq!(code, Some(14), "{at}");
            assert_eq!(v["error"]["kind"], "liveness_assert", "{at}");
            assert_eq!(trace(&v), [json!({"x": 0})], "{at}");
            assert_eq!(v["error"]["atom"], "Short3: state predicate 1", "{at}");
            assert_eq!(closing(&v)["generated"], 2, "{at}");
            assert_eq!(closing(&v)["distinct"], 2, "{at}");
            assert_eq!(closing(&v)["queue"], 1, "{at}");
            // Short4: violated (exit 13, 3 generated, 2 distinct)
            let (code, v) = check(
                dir.path(),
                "TableauMasked",
                TABLEAU_MASKED,
                "INIT Init\nNEXT Next\nPROPERTY Short4\n",
                b,
                extra,
            );
            let at = format!("Short4 {b} {extra:?}: {v}");
            assert_eq!(code, Some(13), "{at}");
            assert_eq!(v["violation"]["property"], "Short4", "{at}");
            assert_eq!(v["stats"]["generated"], 3, "{at}");
            assert_eq!(v["stats"]["distinct"], 2, "{at}");
        }
    }
}

/// TLC's `LiveCheck.addNextState` finishes each solution's `checkAction`, `checkState`, and
/// tableau checks before moving on to the next solution, and keeps `<>[]S` state predicates
/// in `checkAction` in property order alongside `<>[]<<A>>_v` step predicates
const ATOM_ORDER: &str = r#"---- MODULE AtomOrder ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = 1
NextLevel == TLCGet("level") >= 1 /\ x' = 1
StepTwo == x' = 1 \/ x' = 2
StateAtom == IF x = 0 THEN Assert(FALSE, "state atom first") ELSE FALSE
StepAtom == x' = 1 /\ Assert(FALSE, "step atom second")
TargetAtom == IF x = 1 THEN Assert(FALSE, "target atom first") ELSE FALSE
StateGoal == []<>StateAtom
StepGoal == []<><<StepAtom>>_x
TargetGoal == <>TargetAtom
====
"#;

/// TLC selects `StateGoal` before `StepGoal` in `AtomOrder` (both in solution 0's
/// `checkAction`, in property order), `TargetGoal` before `StepGoal` in `target-step`
/// (solution 0's tableau finishes before solution 1's `checkAction`), and reverses the choice
/// when the cfg lists `StepGoal` first; holds on exact, forced spill, and the ordered runtime
/// search (`TLCGet("level")` in Next). Each `Assert` stops TLC with exit 14 and the behavior
/// `x = 0`
#[test]
fn liveness_atom_errors_keep_each_solutions_checks_together() {
    check_atom_order(&[
        (
            "Next",
            "StateGoal StepGoal",
            "StateGoal: state predicate 0",
            2,
            2,
            1,
        ),
        ("Next", "StepGoal StateGoal", "StepGoal: <<A>>_v", 2, 2, 1),
        (
            "StepTwo",
            "TargetGoal StepGoal",
            "TargetGoal: state predicate 0",
            3,
            3,
            2,
        ),
        (
            "StepTwo",
            "StepGoal TargetGoal",
            "StepGoal: <<A>>_v",
            3,
            3,
            2,
        ),
    ]);
}

#[test]
fn reading_the_level_keeps_the_first_failing_liveness_atom() {
    let dir = tempfile::tempdir().unwrap();
    let spill = dir.path().join("spill");
    let cfg = "INIT Init\nNEXT NextLevel\nPROPERTIES StateGoal StepGoal\n";
    for b in ["interp", "auto", AUTO_COLD, "jit", "rustc"] {
        for extra in [&[][..], &["--spill", arg(&spill), "--spill-ram", "0"]] {
            if b == "interp" && !extra.is_empty() {
                continue;
            }
            let (code, v) = check(dir.path(), "AtomOrder", ATOM_ORDER, cfg, b, extra);
            let at = format!("NextLevel {b} {extra:?}");
            // spill requires a compiled search even under automatic selection
            if forces_compiled(b) || !extra.is_empty() {
                let message = if forces_compiled(b) {
                    r#"unsupported effect: the named TLC register "level""#
                } else {
                    r#"compact tables, spill budgets and fixed frontiers require a compiled CPU search. Compilation stopped because unsupported effect: the named TLC register "level""#
                };
                assert_declined(&at, code, &v, Decline::Generation(message));
                assert_eq!(v["error"]["message"], message, "{at}: {v}");
            } else {
                assert_atom_error(&at, code, &v, "StateGoal: state predicate 0", (2, 2, 1));
                assert_eq!(closing(&v)["depth"], 2, "{at}: {v}");
            }
        }
    }
}

fn check_atom_order(cases: &[(&str, &str, &str, u64, u64, u64)]) {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    for b in BACKENDS {
        for extra in [&[][..], &["--spill", spill, "--spill-ram", "0"]] {
            for &(next, props, want, generated, dist, queue) in cases {
                let cfg = format!("INIT Init\nNEXT {next}\nPROPERTIES {props}\n");
                let (code, v) = check(dir.path(), "AtomOrder", ATOM_ORDER, &cfg, b, extra);
                let at = format!("{next} [{props}] {b} {extra:?}");
                assert_atom_error(&at, code, &v, want, (generated, dist, queue));
            }
        }
    }
}

fn assert_atom_error(
    at: &str,
    code: Option<i32>,
    v: &Value,
    want: &str,
    (generated, distinct, queue): (u64, u64, u64),
) {
    assert_eq!(code, Some(14), "{at}: {v}");
    assert_eq!(v["result"], "error", "{at}: {v}");
    assert_eq!(v["error"]["kind"], "liveness_assert", "{at}: {v}");
    assert_eq!(trace(v), [json!({"x": 0})], "{at}: {v}");
    assert!(v["violation"].is_null(), "{at}: {v}");
    assert_eq!(v["error"]["atom"], want, "{at}: {v}");
    assert_eq!(closing(v)["generated"], generated, "{at}: {v}");
    assert_eq!(closing(v)["distinct"], distinct, "{at}: {v}");
    assert_eq!(closing(v)["queue"], queue, "{at}: {v}");
}

/// Trace reconstruction selects whichever failing successor `Next` emitted first on the
/// failing level, whether pruned by `CONSTRAINT` or kept:
/// - `CompFuzz41`: pruned `(3, 1)` emitted before kept `(4, 0)` from `(0, 0)` -> trace ends at `(3, 1)`
/// - `KeptBeforePruned`: kept `(4, 0)` emitted before pruned `(3, 1)` from `(0, 0)` -> trace ends at `(4, 0)`
/// - `PrunedBeforeKeptAcrossParents`: pruned `(3, 1)` from parent `(1, 0)` before kept `(4, 0)` from `(2, 0)` -> trace ends at `(3, 1)`
#[test]
fn trace_selection_respects_pruned_and_kept_emission_order() {
    struct OrderCase {
        name: &'static str,
        tla: &'static str,
        cfg: &'static str,
        decline: Option<Decline>,
        totals: (u64, u64, u64, u64),
        trace: Vec<Value>,
    }

    let cases = [
        OrderCase {
            name: "CompFuzz41",
            tla: r#"---- MODULE CompFuzz41 ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
A == x' \in {1, 2} /\ (y' = 0 \/ y' = 1)
B == IF x = 1 THEN x' = 3 /\ y' = 1 ELSE x' = 4 /\ y' = 0
Next == IF x = 0 THEN (A \cdot B) ELSE UNCHANGED <<x, y>>
Inv == x + y < 4
Bound == x # 3
====
"#,
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Bound\n",
            decline: Some(Decline::Generation("an unsupported action entry")),
            totals: (6, 1, 0, 1),
            trace: vec![json!({"x": 0, "y": 0}), json!({"x": 3, "y": 1})],
        },
        OrderCase {
            name: "KeptBeforePruned",
            tla: r#"---- MODULE KeptBeforePruned ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == IF x = 0 THEN ((x' = 4 /\ y' = 0) \/ (x' = 3 /\ y' = 1)) ELSE UNCHANGED <<x, y>>
Inv == x + y < 4
Bound == x # 3
====
"#,
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Bound\n",
            decline: None,
            totals: (2, 2, 0, 2),
            trace: vec![json!({"x": 0, "y": 0}), json!({"x": 4, "y": 0})],
        },
        OrderCase {
            name: "PrunedBeforeKeptAcrossParents",
            tla: r#"---- MODULE PrunedBeforeKeptAcrossParents ----
EXTENDS Integers
VARIABLES x, y
Init == x = 0 /\ y = 0
Next ==
  \/ (x = 0 /\ ((x' = 1 /\ y' = 0) \/ (x' = 2 /\ y' = 0)))
  \/ (x = 1 /\ x' = 3 /\ y' = 1)
  \/ (x = 2 /\ x' = 4 /\ y' = 0)
  \/ (x > 2 /\ UNCHANGED <<x, y>>)
Inv == x + y < 4
Bound == x # 3
====
"#,
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Bound\n",
            decline: None,
            totals: (4, 3, 1, 2),
            trace: vec![
                json!({"x": 0, "y": 0}),
                json!({"x": 1, "y": 0}),
                json!({"x": 3, "y": 1}),
            ],
        },
    ];

    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let modes: &[&[&str]] = &[
        &["--threads", "1"],
        &["--threads", "1", "--no-trace"],
        &["--threads", "1", "--compact", "64"],
        &["--threads", "1", "--compact", "64", "--no-trace"],
        &[
            "--threads",
            "1",
            "--compact",
            "64",
            "--spill",
            spill,
            "--spill-ram",
            "0",
        ],
    ];
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for c in &cases {
            for extra in modes {
                if extra.contains(&"--compact")
                    && (b == "interp" || (b == AUTO_COLD && c.decline.is_some()))
                {
                    continue;
                }
                let _ = std::fs::remove_dir_all(spill);
                let (code, v) = check(dir.path(), c.name, c.tla, c.cfg, b, extra);
                let at = format!("{} {b} {extra:?}: {v}", c.name);
                if let Some(why) = c.decline.filter(|_| forces_compiled(b)) {
                    assert_declined(&at, code, &v, why);
                    continue;
                }
                assert_eq!(code, Some(12), "{at}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}");
                let s = closing(&v);
                let got_totals = (
                    s["generated"].as_u64().expect("generated"),
                    s["distinct"].as_u64().expect("distinct"),
                    s["queue"].as_u64().expect("queue"),
                    s["depth"].as_u64().expect("depth"),
                );
                assert_eq!(got_totals, c.totals, "{at}");
                if extra.contains(&"--no-trace") {
                    assert!(v["trace"].is_null(), "{at}");
                } else {
                    assert_eq!(trace(&v), c.trace, "{at}");
                }
            }
        }
    }
}

/// TLC's diagnostic worker shares fingerprints and the queue, but not its generation count.
/// A compiled witness can omit discoveries outside the path to the failing row
mod invariant_error {
    use super::*;
    use crate::support::{self, modes, tlc};

    enum Keys {
        State,
        View,
        Orbit,
    }

    fn verify(
        name: &str,
        tla: &str,
        cfg: &str,
        keys: Keys,
        exit: i32,
        totals: [u64; 4],
        states: &[Value],
    ) {
        let dir = tempfile::tempdir().unwrap();
        let cfg = match keys {
            Keys::State => cfg,
            Keys::View => &format!("{cfg}VIEW Key\n"),
            Keys::Orbit => &format!("{cfg}SYMMETRY Sym\n"),
        };
        let (spec, config) = write_spec(dir.path(), name, tla, cfg);
        let [generated, distinct, queue, depth] = totals;
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let storage = match (&keys, backend) {
                (_, "interp") => vec![vec![]],
                // VIEW requires exact keys even when the table spills
                (Keys::View, _) => vec![
                    vec![],
                    vec![
                        "--spill".into(),
                        arg(&dir.path().join(backend)).into(),
                        "--spill-ram".into(),
                        "0".into(),
                    ],
                ],
                _ => modes(dir.path(), backend).into(),
            };
            for mut flags in storage {
                // settle parallel rows in the same order as the one-worker TLC run
                flags.extend(["--threads".into(), "4".into()]);
                let (code, v) = support::check(&spec, &config, backend, &flags);
                let at = format!("{name} {backend} {flags:?}: {v}");
                assert_eq!(code, Some(exit), "{at}");
                assert_eq!(v["result"], "error", "{at}");
                assert_eq!(v["error"]["kind"], "evaluation", "{at}");
                let t = closing(&v);
                assert_eq!(
                    ["generated", "distinct", "queue", "depth"].map(|k| t[k].as_u64()),
                    totals.map(Some),
                    "{at}"
                );
                if states.is_empty() {
                    assert!(v["trace"].is_null(), "{at}");
                } else {
                    let trace: Vec<_> = v["trace"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|s| &s["tla"])
                        .collect();
                    assert_eq!(trace, states.iter().collect::<Vec<_>>(), "{at}");
                }
            }
            let (code, text) = tlc(dir.path(), backend, &[name]);
            assert_eq!(code, Some(exit), "{name} {backend}: {text}");
            assert!(text.contains(&format!("{generated} states generated, {distinct} distinct states found, {queue} states left on queue.")), "{text}");
            assert!(
                text.contains(&format!(
                    "The depth of the complete state graph search is {depth}."
                )),
                "{text}"
            );
            let lines: Vec<_> = text
                .lines()
                .filter(|l| l.starts_with("/\\ ") || l.starts_with("x = "))
                .collect();
            let expected: Vec<_> = states
                .iter()
                .flat_map(|s| {
                    let vars = s.as_object().unwrap();
                    let prefix = if vars.len() > 1 { "/\\ " } else { "" };
                    vars.iter()
                        .map(move |(k, v)| format!("{prefix}{k} = {}", v.as_str().unwrap()))
                })
                .collect();
            assert_eq!(lines, expected, "{text}");
        }
    }

    #[test]
    fn replay_preserves_discoveries_outside_the_trace() {
        let tla = r"---- MODULE ReplayMap ----
EXTENDS FiniteSets, Naturals
CONSTANTS a, b, c
VARIABLES f, p
Init == f = [k \in {a,c} |-> {a}] /\ p = a
Next == (\E i \in {a,b,c} : /\ f' = [f EXCEPT ![i] = @ \cup {i}, ![i] = @ \cup {i}] /\ p' = i /\ a \notin f'[a])
     \/ (\E i \in {a,b,c} : /\ i \in DOMAIN f /\ f' = [f EXCEPT ![a] = {z \in f[i] : z # i}, ![p] = @ \cup {i}] /\ p' = i)
Inv == Cardinality(f[p]) < 3
====
";
        verify(
            "ReplayMap",
            tla,
            "CONSTANT a = a b = b c = c\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
            Keys::State,
            76,
            [6, 7, 3, 4],
            &[
                json!({"f":"(a :> {a} @@ c :> {a})","p":"a"}),
                json!({"f":"(a :> {a, c} @@ c :> {a})","p":"c"}),
                json!({"f":"(a :> {c} @@ c :> {a})","p":"a"}),
                json!({"f":"(a :> {c} @@ c :> {a})","p":"b"}),
            ],
        );
    }

    const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    const MODEL: &str = r"---- MODULE Replay ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0,1}
Next == x' \in {2,3,4,5}
Inv == x # 2 \/ (1 \div (x - 2) = 0)
Key == IF x = 4 THEN 3 ELSE x
Keep == x # 5
====
";

    #[test]
    fn replay_counts_only_new_kept_view_keys() {
        verify(
            "Replay",
            MODEL,
            &format!("{CFG}CONSTRAINT Keep\n"),
            Keys::View,
            76,
            [3, 4, 2, 2],
            &[json!({"x":"0"}), json!({"x":"2"})],
        );
    }

    #[test]
    fn replay_counts_only_new_orbits() {
        let tla = r"---- MODULE SymReplay ----
EXTENDS Naturals, TLC
CONSTANTS A,B
VARIABLES x,y
Init == x \in {0,1} /\ y = A
Next == x' \in {2,3} /\ y' \in {A,B}
Inv == x # 2 \/ (1 \div (x - 2) = 0)
Sym == Permutations({A,B})
====
";
        verify(
            "SymReplay",
            tla,
            &format!("CONSTANTS A = a B = b\n{CFG}"),
            Keys::Orbit,
            76,
            [3, 4, 2, 2],
            &[json!({"x":"0","y":"a"}), json!({"x":"2","y":"a"})],
        );
    }

    #[test]
    fn pruned_successor_never_enters_the_queue_or_visited_set() {
        verify(
            "Replay",
            &MODEL.replace("x # 5", "x # 2"),
            &format!("{CFG}CONSTRAINT Keep\n"),
            Keys::State,
            255,
            [3, 2, 1, 1],
            &[json!({"x":"0"}), json!({"x":"2"})],
        );
    }

    #[test]
    fn init_queues_the_state_before_checking_it() {
        verify(
            "Replay",
            &MODEL.replace("{0,1}", "{0,2,3}"),
            CFG,
            Keys::State,
            75,
            [2, 2, 2, 1],
            &[],
        );
    }
}
