//! Branch counts: a primeless `\E` or `\/` that forks one successor many times makes TLC
//! generate it that many times, and `build` packs the count above its 2-bit outcome. A count
//! past 2^30 - 1 once wrapped there to 0 copies, dropping the transition so a violated
//! invariant passed with exit 0; it now emits one copy, enough to check it, and stops the run
//! as an encoding overflow (exit 1) when the invariants hold. Also TLC's `i32::MIN \div -1`,
//! and Init's copies: once Init has assigned every variable TLC reads the rest of it as one
//! Boolean, where a disjunction once counted as two initial states toward `_Counts`

use serde_json::{Value, json};

use crate::evaluation_order::{Decline, assert_declined};
use crate::gen_error_class::{Answer, EVERY_BACKEND, forced};
use crate::harness::AUTO_COLD;
use crate::harness::{closing, json, run};
use crate::support::{BACKENDS, arg, check_all_modes, stop_totals, write_spec};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// A spec whose Next, from x = 0, forks one successor x' = 1 once per combination of `forks`
fn forking(name: &str, forks: &str, inv: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext ==\n    /\\ x = 0\n{forks}    /\\ x' = 1\nInv == {inv}\n====\n"
    )
}

/// Three `\E` over 1..1024 whose bodies hold: 2^30 copies, one past what `build` packs
const WIDE: &str = "    /\\ \\E a \\in 1..1024 : TRUE\n    /\\ \\E b \\in 1..1024 : TRUE\n    /\\ \\E c \\in 1..1024 : TRUE\n";

/// The same 2^30 copies counted at run time, as each body reads the state
const WIDE_RUNTIME: &str = "    /\\ \\E a \\in 1..1024 : a > x\n    /\\ \\E b \\in 1..1024 : b > x\n    /\\ \\E c \\in 1..1024 : c > x\n";

/// 2^31 copies, past TLC's integers, which a branch count never raises an error over
const NESTED: &str = "    /\\ \\A i \\in 1..31 : (TRUE \\/ TRUE)\n";

fn check(tla: &std::path::Path, cfg: &std::path::Path, backend: &str) -> (Option<i32>, Value) {
    let out = run(&[
        "check",
        arg(tla),
        arg(cfg),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ]);
    let v = json(&out);
    (out.status.code(), v)
}

/// The values of `x` along the report's trace
fn xs(v: &Value) -> Vec<i64> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| s["vars"]["x"].as_i64().expect("x"))
        .collect()
}

#[test]
fn a_wide_fork_that_violates_an_invariant_fails_with_its_trace() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for (name, forks) in [
        ("WideConst", WIDE),
        ("WideRuntime", WIDE_RUNTIME),
        ("WideNested", NESTED),
    ] {
        let (tla, cfg) = write_spec(dir.path(), name, &forking(name, forks, "x = 0"), CFG);
        for backend in BACKENDS {
            let (code, v) = check(&tla, &cfg, backend);
            assert_eq!(code, Some(12), "{name} {backend}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{name} {backend}: {v}");
            assert_eq!(v["result"], "violation", "{name} {backend}: {v}");
            assert_eq!(xs(&v), [0], "{name} {backend}: {v}");
            assert_eq!(v["trace_rebuild"], "too_many_next_states", "{v}");
            assert_full_path(&tla, &cfg, backend);
            let counts = v["compiled_bfs"]
                .as_object()
                .or_else(|| v["stopped_bfs"].as_object())
                .expect("search totals");
            assert_eq!(counts["generated"], 2, "{v}");
            assert_eq!(counts["distinct"], 2, "{v}");
            assert_eq!(counts["queue"], 0, "{v}");
            assert_eq!(counts["depth"], 2, "{v}");
            let (code, text) =
                crate::support::tlc(dir.path(), backend, &["-maxSetSize", "1024", name]);
            assert_eq!(code, Some(12), "{name} {backend}: {text}");
            assert_eq!(
                text.lines()
                    .filter(|l| l.starts_with("x = "))
                    .collect::<Vec<_>>(),
                ["x = 0"],
                "{name} {backend}: {text}"
            );
            assert!(
                text.contains("Too many possible next states for the last state in the trace."),
                "{text}"
            );
        }
    }
}

#[test]
fn a_wide_fork_whose_invariants_hold_stops_as_an_overflow() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for (name, forks) in [
        ("SafeConst", WIDE),
        ("SafeRuntime", WIDE_RUNTIME),
        ("SafeNested", NESTED),
    ] {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &forking(name, forks, "x \\in {0, 1}"),
            CFG,
        );
        // without a storage requirement auto hands the overflow to tier 0, which enumerates
        // every copy. With one it must preserve the compiled stop
        for backend in BACKENDS {
            for flags in crate::support::modes(dir.path(), backend) {
                if backend == AUTO_COLD && flags.is_empty() {
                    continue;
                }
                let (code, v) = crate::support::check(&tla, &cfg, backend, &flags);
                assert_eq!(code, Some(1), "{name} {backend}: {v}");
                assert_eq!(v["result"], "stopped", "{name} {backend}: {v}");
                assert_eq!(
                    v["error"]["kind"], "encoding_overflow",
                    "{name} {backend}: {v}"
                );
                assert_eq!(xs(&v), [0], "{name} {backend}: {v}");
                // no check failed, so the overflow names the fork, which no wider layout counts
                assert_eq!(
                    v["error"]["cause"],
                    json!({"kind":"fork"}),
                    "{name} {backend}: {v}"
                );
                assert!(v["stats"].is_null() && v["violation"].is_null(), "{v}");
                assert!(v["auto_widen"].is_null(), "{name} {backend}: {v}");
            }
        }
    }
}

/// A product below the limit still runs the continuation once per successful choice
#[test]
fn nested_choices_count_only_enabled_alternatives() {
    let dir = tempfile::tempdir().unwrap();
    let forks = "    /\\ \\A i \\in 1..3 : (TRUE \\/ FALSE \\/ TRUE)\n";
    let (tla, cfg) = write_spec(
        dir.path(),
        "TinyProduct",
        &forking("TinyProduct", forks, "TRUE"),
        CFG,
    );
    for backend in BACKENDS {
        let (code, v) = check(&tla, &cfg, backend);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(v["stats"]["generated"], 9, "{v}");
        assert_eq!(v["stats"]["distinct"], 2, "{v}");
    }
}

/// Checks `Next == x < 3 /\ x' = x + 1` with `predicates` on every backend and storage mode,
/// expecting the violation of `Inv` whose trace is `violated`, or no error where it is `None`
fn check_witness(name: &str, predicates: &str, config: &str, violated: Option<&[u64]>) {
    let dir = tempfile::tempdir().unwrap();
    let model = format!(
        r"---- MODULE {name} ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
{predicates}
====
"
    );
    check_all_modes(dir.path(), name, &model, config, |at, code, v| {
        let at = format!("{at}: {v}");
        let (exit, result, states) = match violated {
            None => (0, "ok", 4),
            Some(trace) => (12, "violation", trace.len()),
        };
        assert_eq!(code, Some(exit), "{at}");
        assert_eq!(v["result"], result, "{at}");
        if let Some(trace) = violated {
            assert_eq!(v["violation"]["property"], "Inv", "{at}");
            assert_eq!(v["trace"].as_array().unwrap().len(), trace.len(), "{at}");
            for (step, x) in trace.iter().enumerate() {
                assert_eq!(v["trace"][step]["vars"]["x"], *x, "{at}");
            }
        }
        let totals = stop_totals(v);
        for (key, want) in [
            ("generated", states),
            ("distinct", states),
            ("queue", 0),
            ("depth", states),
        ] {
            assert_eq!(totals[key], want, "{key}: {at}");
        }
    });
}

#[test]
fn enabled_needs_one_witness_on_either_side_of_an_assignment() {
    check_witness(
        "EnInv",
        r"Inv == x = 3 \/ ENABLED ((\A i \in 1..31 : (TRUE \/ TRUE)) /\ x' = 1)",
        CFG,
        None,
    );
    check_witness(
        "EnLast",
        r"Inv == x = 3 \/ ENABLED (x' = 1 /\ (\A i \in 1..31 : (TRUE \/ TRUE)))",
        CFG,
        None,
    );
}

/// A witness that exists must also fail an invariant denying it (TLC 2026.12.01: exit 12 at
/// x = 2 with 3 states generated, 3 distinct and depth 3)
#[test]
fn an_enabled_witness_fails_an_invariant_that_denies_it() {
    check_witness(
        "EnFail",
        r"Inv == x < 2 \/ ~ENABLED ((\A i \in 1..31 : (TRUE \/ TRUE)) /\ x' = 1)",
        CFG,
        Some(&[0, 1, 2]),
    );
}

/// At x = 3 no witness exists, so enumerating every guard path would take billions of steps
#[test]
fn fairness_checks_enabledness_without_counting_guard_paths() {
    for (fairness, width) in [("WF", 30), ("WF", 31), ("SF", 31)] {
        check_witness(
            &format!("{fairness}{width}"),
            &format!(
                r"B == (\A i \in 1..{width} : (TRUE \/ TRUE)) /\ x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ {fairness}_x(B)
Live == <>(x = 3)"
            ),
            "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
            None,
        );
    }
}

/// A buffered walk must not enumerate billions of copies before checking the first one.
/// The same continuations on a four-way fork need no packed representation
#[test]
fn universal_products_never_buffer_the_whole_fork_before_a_violation() {
    let dir = tempfile::tempdir().unwrap();
    let ints = [json!({"x":"0"}), json!({"x":"1"})];
    for (shape, large, declarations, init, step, config, states) in [
        // a count that fits still needs the expansion limit: the sink stores every copy
        ("Limit", 29, "VARIABLE x", "x = 0", "x' = 1", "", &ints),
        (
            "Compute",
            31,
            "VARIABLE x",
            "x = 0",
            "x' = x + 1",
            "",
            &ints,
        ),
        (
            "Pair",
            31,
            "VARIABLE x",
            "x = 0",
            r"x' \in {1,2}",
            "",
            &ints,
        ),
        (
            "Bool",
            31,
            "VARIABLE x",
            "x = FALSE",
            "x' = TRUE",
            "",
            &[json!({"x":"FALSE"}), json!({"x":"TRUE"})],
        ),
        (
            "View",
            31,
            "VARIABLE x\nKey == x",
            "x = 0",
            "x' = 1",
            "VIEW Key\n",
            &ints,
        ),
        (
            "Sym",
            31,
            "CONSTANTS a,b\nVARIABLES x,y\nSym == Permutations({a,b})",
            r"x = 0 /\ y = a",
            r"x' = 1 /\ y' = y",
            "CONSTANTS a = a b = b\nSYMMETRY Sym\n",
            &[json!({"x":"0","y":"a"}), json!({"x":"1","y":"a"})],
        ),
    ] {
        let [start, end] = states.each_ref().map(|state| state["x"].as_str().unwrap());
        for width in [2, large] {
            let name = format!("Guard{shape}{width}");
            let model = format!(
                r"---- MODULE {name} ----
EXTENDS Naturals, TLC
{declarations}
Init == {init}
Next == x = {start} /\ (\A i \in 1..{width} : (TRUE \/ TRUE)) /\ {step}
Inv == x # {end}
====
"
            );
            let (tla, cfg) = write_spec(dir.path(), &name, &model, &format!("{CFG}{config}"));
            for backend in BACKENDS {
                let (code, v) = check(&tla, &cfg, backend);
                let at = format!("{name} {backend}: {v}");
                if width == large && forced(backend) {
                    assert_eq!(code, Some(1), "{at}");
                    assert_eq!(v["result"], "stopped", "{at}");
                    assert_eq!(v["error"]["kind"], "generation", "{at}");
                    assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                    for field in ["stats", "violation", "trace", "compiled_bfs", "stopped_bfs"] {
                        assert!(v[field].is_null(), "{at}");
                    }
                    continue;
                }
                assert_eq!(code, Some(12), "{at}");
                assert_eq!(v["result"], "violation", "{at}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}");
                let totals = closing(&v);
                assert_eq!(
                    ["generated", "distinct", "queue", "depth"].map(|key| totals[key].as_u64()),
                    [2, 2, 0, 2].map(Some),
                    "{at}"
                );
                let trace = v["trace"].as_array().unwrap();
                let expected = if width == large {
                    assert_eq!(v["trace_rebuild"], "too_many_next_states", "{at}");
                    &states[..1]
                } else {
                    assert!(v["trace_rebuild"].is_null(), "{at}");
                    &states[..]
                };
                assert!(trace.iter().map(|s| &s["tla"]).eq(expected), "{at}");
            }
        }
    }
}

/// Neither a replayed path nor a recorded graph includes the uncountable successor
#[test]
fn fork_overflow_keeps_the_path_to_the_expanded_parent() {
    let dir = tempfile::tempdir().unwrap();
    let (tla, cfg) = write_spec(
        dir.path(),
        "DeepFork",
        "---- MODULE DeepFork ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \\/ x = 0 /\\ x' = 1
        \\/ /\\ x = 1
           /\\ \\A i \\in 1..31 : (TRUE \\/ TRUE)
           /\\ x' = 2
Inv == x \\in {0, 1, 2}
====
",
        CFG,
    );
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        for args in [
            vec![],
            vec!["--dump-states".into(), arg(&dir.path().join("dump")).into()],
        ] {
            let (code, v) = crate::support::check(&tla, &cfg, backend, &args);
            assert_eq!(code, Some(1), "{backend}: {v}");
            assert_eq!(v["result"], "stopped", "{v}");
            assert_eq!(v["error"]["cause"], json!({"kind":"fork"}), "{v}");
            assert_eq!(xs(&v), [0, 1], "{v}");
        }
    }
}

/// 32767 * 32769 = 2^30 - 1 copies, the most `build` packs, all counted as TLC counts them.
/// Run only on rustc because streaming a billion copies through the JIT takes too long
#[test]
fn the_widest_packed_fork_counts_every_copy_on_rustc() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let forks = "    /\\ \\E a \\in 1..32767 : TRUE\n    /\\ \\E b \\in 1..32769 : TRUE\n";
    let (tla, cfg) = write_spec(
        dir.path(),
        "Widest",
        &forking("Widest", forks, "x \\in {0, 1}"),
        CFG,
    );
    for backend in crate::harness::active_backends(&["rustc"]) {
        let (code, v) = check(&tla, &cfg, backend);
        assert_eq!(code, Some(0), "{v}");
        assert_eq!(v["stats"]["distinct"], 2, "{v}");
        assert_eq!(v["stats"]["generated"], 1 + 1_073_741_823u64, "{v}");
    }
}

/// `Wide` holds for 32767 * 32769 pairs
const COUNT_SUM: &str = "---- MODULE CountSum ----\nEXTENDS Naturals\nVARIABLE x\nWide == (\\E a \\in 1..32767 : TRUE) /\\ (\\E b \\in 1..32769 : TRUE)\nInit == x = 0\nNext ==\n    \\/ x = 0 /\\ Wide /\\ x' = 1\n    \\/ x = 0 /\\ Wide /\\ x' = 2\n    \\/ x = 0 /\\ Wide /\\ x' = 3\n    \\/ x = 0 /\\ Wide /\\ x' = 4\n    \\/ x = 0 /\\ (\\E c \\in 1..4 : TRUE) /\\ x' = 5\n    \\/ x > 0 /\\ x' = x\n====\n";

/// TLC caches the constant `Wide` as TRUE, so each slot under it gives one successor and only
/// the quantifier written in place forks
#[test]
fn slots_counting_past_a_u32_are_no_deadlock() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(dir.path(), "CountSum", COUNT_SUM, "INIT Init\nNEXT Next\n");
    for backend in BACKENDS {
        let (code, v) = check(&tla, &cfg, backend);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(v["stats"]["distinct"], 6, "{backend}: {v}");
        assert_eq!(v["stats"]["generated"], 14, "{backend}: {v}");
    }
}

/// Four slots of 2^30 - 1 copies and one of 4 generate 2^32 successors of x = 0, which a u32
/// count of them once wrapped to 0, a deadlock TLC never reports. Only the rustc runner counts
/// them in time
#[test]
fn copies_past_a_u32_are_no_deadlock_on_rustc() {
    // reading x keeps Wide as an action. Each of its four calls now forks
    // 32767 * 32769 times, so the sum exercises the full counter
    let action = COUNT_SUM.replace("Wide == ", "Wide == x = 0 /\\ ");
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(dir.path(), "CountSum", &action, "INIT Init\nNEXT Next\n");
    for backend in crate::harness::active_backends(&["rustc"]) {
        let (code, v) = check(&tla, &cfg, backend);
        assert_eq!(code, Some(0), "{v}");
        assert_eq!(v["stats"]["distinct"], 6, "{v}");
        // Init, 2^32 successors of x = 0, and one of each other state
        assert_eq!(v["stats"]["generated"], 1 + (1u64 << 32) + 5, "{v}");
    }
}

/// TLC's integers are 32-bit, and `-2147483648 \div -1` leaves them: an ASSUME fails (exit
/// 10), and Next stops the run with the Integers module's error, exit 255 as in TLC
/// 2026.11.28 with --tlc-ints. Without it the quotient is 2147483648: the interpreter and the
/// default backend compute it, and a compiled search, whose values are 32-bit, stops
#[test]
fn min_int_div_minus_one_is_tlc_s_overflow() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "DivConst",
        "---- MODULE DivConst ----\nEXTENDS Integers\nVARIABLE x\nASSUME ((-2147483647 - 1) \\div (-1)) > 0\nInit == x = 0\nNext == UNCHANGED x\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS {
        let out = run(&[
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--tlc-ints",
            "--json",
        ]);
        let (code, v) = (out.status.code(), json(&out));
        assert_eq!(code, Some(10), "{backend}: {v}");
        let m = v["error"]["message"].as_str().unwrap_or_default();
        assert!(
            m.contains("Overflow when computing -2147483648 \\div -1"),
            "{backend}: {v}"
        );
    }
    let (tla, cfg) = write_spec(
        dir.path(),
        "DivRuntime",
        "---- MODULE DivRuntime ----\nEXTENDS Integers\nVARIABLES x, y\nInit == x \\in {-2147483647 - 1, 0} /\\ y \\in {-1, 1}\nNext == x' = (IF (x \\div y) > 0 THEN 0 ELSE x) /\\ UNCHANGED y\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in EVERY_BACKEND {
        let (code, v) = check(&tla, &cfg, backend);
        if forced(backend) {
            assert_eq!(code, Some(1), "{backend}: {v}");
            assert_eq!(v["result"], "stopped", "{backend}: {v}");
            assert_eq!(v["error"]["kind"], "encoding_overflow", "{backend}: {v}");
            assert_eq!(v["error"]["cause"]["kind"], "limit", "{backend}: {v}");
            assert_eq!(v["error"]["cause"]["at"], "capacity", "{backend}: {v}");
            for part in ["stats", "violation", "trace", "lasso_trace"] {
                assert!(v[part].is_null(), "{backend} {part}: {v}");
            }
        } else {
            Answer::new(0, (4, 8, 1)).assert(backend, code, &v);
        }
        let out = run(&[
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--tlc-ints",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(255), "{backend} --tlc-ints: {v}");
    }
}

/// Each Init beside the `_Counts` record TLC prints for `P == x = 0` and `Q == x = 1`, with
/// Next false so the check ends at a deadlock (TLC 2026.11.28, exit 11)
const INIT_COPIES: [(&str, &str, (u64, u64, u64)); 8] = [
    (
        "x \\in {0, 1} /\\ (x = 0 \\/ TRUE)",
        "[P |-> 1, Q |-> 1]",
        (2, 2, 1),
    ),
    ("x = 0 \\/ x = 0", "[P |-> 2, Q |-> 0]", (1, 2, 1)),
    (
        "(x = 0 \\/ TRUE) /\\ x \\in {0, 1}",
        "[P |-> 2, Q |-> 1]",
        (2, 3, 1),
    ),
    (
        "x \\in {0, 1} /\\ (\\E i \\in {1, 2} : x = 0)",
        "[P |-> 1, Q |-> 0]",
        (1, 1, 1),
    ),
    (
        "x \\in {0, 1} /\\ (x = 0 \\/ x = 1 \\/ x = 0)",
        "[P |-> 1, Q |-> 1]",
        (2, 2, 1),
    ),
    ("x = 0 /\\ (TRUE \\/ TRUE)", "[P |-> 1, Q |-> 0]", (1, 1, 1)),
    (
        "x \\in {0, 1} /\\ (x = 0 \\/ x = 0)",
        "[P |-> 1, Q |-> 0]",
        (1, 1, 1),
    ),
    (
        "x \\in {0, 1} /\\ (\\E i \\in {1, 2} : x = 0 \\/ i = 1)",
        "[P |-> 1, Q |-> 1]",
        (2, 2, 1),
    ),
];

/// `_Possible` counts its witnesses in registers, and passes a read of one as an argument that
/// TLC evaluates at each use, which the compiled search does not reproduce
const POSSIBLE_COUNTS: Decline = Decline::Generation(
    "unsupported effect: an argument with effects, which TLC evaluates at each use",
);

#[test]
fn init_forks_copies_only_until_every_variable_is_assigned() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cfg = "INIT Init\nNEXT Next\n_POSSIBLE P Q\nPOSTCONDITION Show\n";
    for (i, (init, counts, totals)) in INIT_COPIES.iter().enumerate() {
        let name = format!("InitCopies{i}");
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, TLC, _Possible\nVARIABLE x\nInit == {init}\nNext == x' = x /\\ FALSE\nP == x = 0\nQ == x = 1\nShow == PrintT(_Counts)\n====\n"
        );
        let (tla, cfg) = write_spec(dir.path(), &name, &tla, cfg);
        for b in EVERY_BACKEND {
            let out = run(&[
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                b,
                "--threads",
                "1",
                "--json",
            ]);
            let v = json(&out);
            if forced(b) {
                assert_declined(
                    &format!("{b} {init}"),
                    out.status.code(),
                    &v,
                    POSSIBLE_COUNTS,
                );
                continue;
            }
            Answer::new(11, *totals)
                .prints(&[counts])
                .trace(&["x = 0"])
                .assert(&format!("{b} {init}"), out.status.code(), &v);
            assert_eq!(
                v["postcondition"]["printed"],
                json!([counts]),
                "{b} {init}: {v}"
            );
        }
    }
}

/// TLC (2026.11.28): `Init == \E i \in 1..2 : (x = 0) \/ (x = 0)` generates 4 initial states
/// (1 distinct), 5 total generated states, and `_Counts["P"] = 5`, so `Count` (expecting
/// `TLCGet("generated") = 2`) is false (exit 10), and `InitialBranchCount` passes (exit 0)
/// with `[P |-> 5]` and 5 generated states
#[test]
fn init_generated_and_possible_agree_on_duplicate_initial_branches() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let count_verdict = "---- MODULE CountVerdict ----
EXTENDS Naturals, TLC, _Possible
VARIABLE x
Init == \\E i \\in 1..2 : (x = 0) \\/ (x = 0)
Next == UNCHANGED x
P == x = 0
Count == /\\ _Counts[\"P\"] = 5 /\\ TLCGet(\"generated\") = 2
====
";
    let count_cfg = "INIT Init\nNEXT Next\n_POSSIBLE P\nPOSTCONDITION Count\n";
    let (cv_tla, cv_cfg) = write_spec(dir.path(), "CountVerdict", count_verdict, count_cfg);

    let branch_count = "---- MODULE InitialBranchCount ----
EXTENDS Naturals, TLC, _Possible
VARIABLE x
Init == \\E i \\in 1..2 : (x = 0) \\/ (x = 0)
Next == UNCHANGED x
P == x = 0
C == PrintT(_Counts)
====
";
    let branch_cfg = "INIT Init\nNEXT Next\n_POSSIBLE P\nPOSTCONDITION C\n";
    let (bc_tla, bc_cfg) = write_spec(dir.path(), "InitialBranchCount", branch_count, branch_cfg);

    for b in EVERY_BACKEND {
        let out = run(&[
            "check",
            arg(&cv_tla),
            arg(&cv_cfg),
            "--cpu",
            "--cpu-backend",
            b,
            "--threads",
            "1",
            "--json",
        ]);
        let v = json(&out);
        if forced(b) {
            assert_declined(
                &format!("{b} CountVerdict"),
                out.status.code(),
                &v,
                POSSIBLE_COUNTS,
            );
        } else {
            let at = format!("{b} CountVerdict");
            Answer::new(10, (1, 5, 1)).assert(&at, out.status.code(), &v);
            assert_eq!(v["violation"]["kind"], "postcondition", "{b}: {v}");
        }

        let out = run(&[
            "check",
            arg(&bc_tla),
            arg(&bc_cfg),
            "--cpu",
            "--cpu-backend",
            b,
            "--threads",
            "1",
            "--json",
        ]);
        let v = json(&out);
        if forced(b) {
            assert_declined(
                &format!("{b} InitialBranchCount"),
                out.status.code(),
                &v,
                POSSIBLE_COUNTS,
            );
            continue;
        }
        let answer = Answer::new(0, (1, 5, 1)).prints(&["[P |-> 5]"]);
        answer.assert(&format!("{b} InitialBranchCount"), out.status.code(), &v);
        assert_eq!(
            v["postcondition"]["printed"],
            json!(["[P |-> 5]"]),
            "{b}: {v}"
        );
    }
}

#[test]
fn default_successor_overflow_keeps_the_module_exit_and_trace() {
    for (cfg, states, computing) in [
        ("Add", &[2147483647][..], "2147483647+1"),
        ("Pow63", &[0], "2^63"),
        ("Level", &[2147483646, 2147483647], "2147483647+1"),
    ] {
        for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
            let out = run(&[
                "check",
                "tests/specs/tlc_ints/Overflow.tla",
                &format!("tests/specs/tlc_ints/{cfg}.cfg"),
                "--cpu",
                "--tlc-ints",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            if cfg == "Level" && forced(backend) {
                // Level picks its branch by TLCGet("level"), which no compiled search reads
                let why =
                    Decline::Generation(r#"unsupported effect: the named TLC register "level""#);
                assert_declined(&format!("{backend} {cfg}"), out.status.code(), &v, why);
                continue;
            }
            assert_eq!(out.status.code(), Some(255), "{backend}: {v}");
            assert_eq!(v["error"]["kind"], "int_overflow", "{v}");
            assert_eq!(v["error"]["computing"], computing, "{v}");
            let totals = if v["stopped_bfs"].is_object() {
                &v["stopped_bfs"]
            } else {
                &v["compiled_bfs"]
            };
            for key in ["depth", "generated", "distinct"] {
                assert_eq!(totals[key], states.len(), "{v}");
            }
            assert_eq!(totals["queue"], 0, "{v}");
            assert_eq!(v["trace"].as_array().unwrap().len(), states.len(), "{v}");
            for (step, x) in states.iter().enumerate() {
                assert_eq!(v["trace"][step]["vars"]["x"], *x, "{v}");
            }
        }
    }
}

/// A random draw needs one cursor per success even when all choices agree
#[test]
fn generation_draws_each_repeated_choice_by_ordinal() {
    let dir = tempfile::tempdir().unwrap();
    let (spec, cfg) = write_spec(
        dir.path(),
        "Repeated",
        r"---- MODULE Repeated ----
EXTENDS Naturals
VARIABLE x
Init == x = 0 \/ x = 128
Next == (\E a \in 1..128 : a > x) /\ (\E b \in 1..128 : b > x) /\ x' = 125
====
",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS {
        let out = run(&[
            "check",
            arg(&spec),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--generate",
            "--num-traces",
            "6",
            "--depth",
            "6",
            "--seed",
            "1",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok");
        assert_eq!(v["simulation"]["states_generated"], 20);
        assert_eq!(v["simulation"]["traces_completed"], 6);
        assert_eq!(v["simulation"]["max_depth_reached"], 6);
    }
}

/// A buffered search must check the first 0 → 1 edge before the fork limit
#[test]
fn the_first_violation_precedes_fork_overflow() {
    let dir = tempfile::tempdir().unwrap();
    let forks = ('a'..='f')
        .map(|i| format!("    /\\ \\E {i} \\in 1..1024 : {i} > x\n"))
        .collect::<String>();
    let (tla, cfg) = write_spec(
        dir.path(),
        "HugeFork",
        &forking("HugeFork", &forks, "x = 0"),
        CFG,
    );
    for backend in BACKENDS {
        let (code, v) = check(&tla, &cfg, backend);
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
        assert_eq!(
            crate::harness::continued_counts(&v),
            (2, 2, 2),
            "{backend}: {v}"
        );
        assert_eq!(
            crate::harness::continued_stop(&v)["queue"],
            0,
            "{backend}: {v}"
        );
        // TLC finds x = 1 but exceeds -maxSetSize rebuilding the action before printing it
        assert_eq!(xs(&v), [0], "{backend}: {v}");
        assert_eq!(v["trace_rebuild"], "too_many_next_states", "{backend}: {v}");

        assert_full_path(&tla, &cfg, backend);
    }
}

/// Check the full path separately so the plain cold check still runs with tier 0
fn assert_full_path(tla: &std::path::Path, cfg: &std::path::Path, backend: &str) {
    let states = tla.with_extension(format!("{backend}.states"));
    let out = run(&[
        "check",
        arg(tla),
        arg(cfg),
        "--cpu",
        "--cpu-backend",
        backend,
        "--dump-states",
        arg(&states),
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(12), "{backend}: {}", json(&out));
    assert_eq!(
        std::fs::read_to_string(states).unwrap(),
        "State 1:\nx = 0\n\nState 2:\nx = 1\n\n",
        "{backend}"
    );
}

/// A violation on either of the first two candidates must fit in bounded memory
#[cfg(target_os = "linux")]
#[test]
fn existential_products_stream_to_the_first_violation() {
    use crate::harness::{limit_address_space, warpspec};

    let dir = tempfile::tempdir().unwrap();
    for (shape, step, bad) in [("Compute", "x' = x + 1", 1), ("Pair", r"x' \in {1,2}", 2)] {
        for width in [3, 1024] {
            let name = format!("Exists{shape}{width}");
            let forks = WIDE.replace("1024", &width.to_string());
            let model = forking(&name, &forks, &format!("x # {bad}")).replace("x' = 1", step);
            let (tla, cfg) = write_spec(dir.path(), &name, &model, CFG);
            for backend in BACKENDS {
                let mut command = warpspec(&[
                    "check",
                    arg(&tla),
                    arg(&cfg),
                    "--cpu",
                    "--threads",
                    "1",
                    "--cpu-backend",
                    backend,
                    "--json",
                ]);
                let out = limit_address_space(&mut command, 5 << 30).output().unwrap();
                let v = json(&out);
                let at = format!("{name} {backend}: {v}");
                assert_eq!(out.status.code(), Some(12), "{at}");
                assert_eq!(v["result"], "violation", "{at}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}");
                let totals = closing(&v);
                assert_eq!(
                    ["generated", "distinct", "queue", "depth"].map(|key| totals[key].as_i64()),
                    [bad + 1, bad + 1, bad - 1, 2].map(Some),
                    "{at}"
                );
                if width == 1024 {
                    assert_eq!(v["trace_rebuild"], "too_many_next_states", "{at}");
                    assert_eq!(xs(&v), [0], "{at}");
                } else {
                    assert!(v["trace_rebuild"].is_null(), "{at}");
                    assert_eq!(xs(&v), [0, bad], "{at}");
                }
            }
        }
    }
}

/// The assertion runs after assignment but before the first successor is complete
#[test]
fn a_non_boolean_assertion_stops_before_counting_the_successor() {
    let dir = tempfile::tempdir().unwrap();
    for (name, condition) in [("BadAssert", "1"), ("StateAssert", "x")] {
        let model = format!(
            r#"---- MODULE {name} ----
EXTENDS TLC
VARIABLE x
Init == x = 0
Next == x' = x /\ Assert({condition}, "bad")
====
"#
        );
        let (tla, cfg) = write_spec(dir.path(), name, &model, "INIT Init\nNEXT Next\n");
        for backend in BACKENDS {
            let (code, v) = check(&tla, &cfg, backend);
            let at = format!("{name} on {backend}: {v}");
            assert_eq!(code, Some(14), "{at}");
            assert_eq!(v["error"]["kind"], "assert", "{at}");
            assert!(
                v["error"]["message"].as_str().unwrap().contains("bad"),
                "{at}"
            );
            assert_eq!(xs(&v), [0], "{at}");
            let totals = closing(&v);
            assert_eq!(
                ["generated", "distinct", "queue", "depth"].map(|key| totals[key].as_u64()),
                [1, 1, 0, 1].map(Some),
                "{at}"
            );
        }
    }
}

/// Evaluating a function's domain can leave another function's entries unbuilt
#[test]
fn a_lazy_domain_produces_one_initial_state_on_the_requested_backend() {
    let dir = tempfile::tempdir().unwrap();
    let (tla, cfg) = write_spec(
        dir.path(),
        "LazyInit",
        r#"---- MODULE LazyInit ----
EXTENDS Integers, TLC, Sequences
VARIABLE x
Variant(tag, val) == [t \in {tag} |-> val]
Get(tag, v, d) == IF tag \in DOMAIN v THEN v[tag] ELSE d
V == Get("A", Variant("B", CASE FALSE -> <<0>>), <<1,2,3>>)
Init == x = LET r[t \in {V}] == Len(t) IN r[<<1,2,3>>]
Next == UNCHANGED x
====
"#,
        "INIT Init\nNEXT Next\n",
    );
    for backend in BACKENDS {
        let (code, v) = check(&tla, &cfg, backend);
        Answer::new(0, (1, 2, 1)).assert(backend, code, &v);
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        if forced(backend) {
            assert_eq!(v["cpu_backend"], backend, "{backend}: {v}");
        }
    }
}

/// A value demand short-circuits the disjunction before the action reaches d.
/// A fresh d still walks each alternative and a conditional demand needs a proof
#[test]
fn an_evaluated_argument_guards_the_action_only_once() {
    let dir = tempfile::tempdir().unwrap();
    let cache = ["--cache-dir", arg(dir.path())].map(String::from);
    // run JIT before the second automatic check to supply a cached image
    let backends = crate::harness::active_backends(&[AUTO_COLD, "jit", "auto", "rustc", "interp"]);
    for (name, body, alternative, generated) in [
        ("LazyCount", r"(d = TRUE) /\ d", "x >= 0", Some(4)),
        (
            "LazyFault",
            r"(d = TRUE) /\ d",
            r#"Assert(FALSE, "boom")"#,
            Some(4),
        ),
        ("LazyForward", r"(d = TRUE) /\ Q(d)", "x >= 0", Some(4)),
        ("LazyAction", "d", "x >= 0", Some(7)),
        ("LazyTrial", r"(d \/ (d = TRUE))", "x >= 0", Some(10)),
        (
            "LazyConditional",
            r"(IF x = 0 THEN d = TRUE ELSE TRUE) /\ d",
            "x >= 0",
            None,
        ),
    ] {
        let model = format!(
            r#"---- MODULE {name} ----
EXTENDS Naturals, TLC
VARIABLE x
Q(t) == t
P(d) == {body} /\ x' = x + 1
Init == x = 0
Next == x < 3 /\ P(x >= 0 \/ {alternative})
====
"#
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &model,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for &backend in &backends {
            let (code, v) = crate::support::check(&tla, &cfg, backend, &cache);
            let at = format!("{name} on {backend}");
            if let Some(generated) = generated {
                Answer::new(0, (4, generated, 4)).assert(&at, code, &v);
                if forced(backend) {
                    assert_eq!(v["cpu_backend"], backend, "{at}: {v}");
                }
                if backend == "auto" {
                    assert_eq!(v["cache"]["hit"], true, "{at}: {v}");
                }
                assert_eq!(v["result"], "ok", "{at}: {v}");
            } else if forced(backend) {
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                assert_eq!(v["error"]["kind"], "generation", "{at}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
                for field in ["stats", "violation", "trace", "compiled_bfs", "stopped_bfs"] {
                    assert!(v[field].is_null(), "{at}: {v}");
                }
            } else {
                // only x = 0 reads d before walking it as an action
                Answer::new(0, (4, 6, 4)).assert(&at, code, &v);
            }
        }
    }

    let model = r"---- MODULE LazyViolation ----
EXTENDS Naturals, TLC
VARIABLE x
Q(t) == t
P(d) == (d = TRUE) /\ ((d /\ x' = x+1) \/ x' = x+2)
Init == x = 0
Next == x < 3 /\ P(x >= 0 \/ x >= 0)
Inv == x # 2
====";
    let (tla, cfg) = write_spec(dir.path(), "LazyViolation", model, CFG);
    for &backend in &backends {
        let (code, v) = crate::support::check(&tla, &cfg, backend, &cache);
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(v["result"], "violation", "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
        assert_eq!(xs(&v), [0, 2], "{backend}: {v}");
        let totals = closing(&v);
        assert_eq!(
            ["generated", "distinct", "queue", "depth"].map(|key| totals[key].as_u64()),
            [3, 3, 1, 2].map(Some),
            "{backend}: {v}"
        );
        if forced(backend) {
            assert_eq!(v["cpu_backend"], backend, "{backend}: {v}");
        }
        if backend == "auto" {
            assert_eq!(v["cache"]["hit"], true, "{backend}: {v}");
        }
    }
}

#[derive(Clone, Copy)]
enum FoldGuard {
    Cached,
    Resolved,
    Uncertain,
}

impl FoldGuard {
    fn prefix(self) -> &'static str {
        match self {
            Self::Cached => r"(d = TRUE) /\ ",
            Self::Resolved | Self::Uncertain => "",
        }
    }
}

fn check_fold_guard(name: &str, defs: &str, extra: &str, guard: FoldGuard, want: Answer<'_>) {
    let dir = tempfile::tempdir().unwrap();
    let model = format!("---- MODULE {name} ----\nEXTENDS Naturals, TLC\n{defs}\n====\n");
    let config = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{extra}\n");
    let (tla, cfg) = write_spec(dir.path(), name, &model, &config);
    let cache = ["--cache-dir", arg(dir.path())].map(String::from);
    for backend in crate::harness::active_backends(&[AUTO_COLD, "jit", "auto", "rustc", "interp"]) {
        let (code, v) = crate::support::check(&tla, &cfg, backend, &cache);
        let at = format!("{name} on {backend}");
        if forced(backend) && matches!(guard, FoldGuard::Uncertain) {
            assert_declined(
                &at,
                code,
                &v,
                Decline::Generation("an action argument evaluated as a value on only some paths"),
            );
            assert!(v["compiled_bfs"].is_null(), "{at}: {v}");
            continue;
        }
        want.assert(&at, code, &v);
        if forced(backend) {
            assert_eq!(v["cpu_backend"], backend, "{at}: {v}");
        }
        if backend == "auto" && !matches!(guard, FoldGuard::Uncertain) {
            assert_eq!(v["cache"]["hit"], true, "{at}: {v}");
        }
        if want.exit == 12 {
            assert_eq!(v["result"], "violation", "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            assert_eq!(v["trace_rebuild"], "too_many_next_states", "{at}: {v}");
        } else {
            assert_eq!(v["result"], "ok", "{at}: {v}");
        }
    }
}

/// Folding a membership test can remove all code for the first read of d
#[test]
fn folded_membership_keeps_argument_reads() {
    use FoldGuard::{Cached, Resolved, Uncertain};
    let branch = r"x >= 0 \/ x >= 0";
    let member = r"1 \in {y \in Nat : d \in BOOLEAN}";
    for (name, test, arg, guard) in [
        ("FoldMember", member, branch, Uncertain),
        (
            "FoldSubset",
            r"{1} \in SUBSET {y \in Nat : d \in BOOLEAN}",
            branch,
            Uncertain,
        ),
        (
            "FoldAssert",
            member,
            r#"x >= 0 \/ Assert(FALSE, "boom")"#,
            Uncertain,
        ),
        ("FoldKnown", member, branch, Cached),
        ("FoldPure", member, "x >= 0", Resolved),
    ] {
        let prefix = guard.prefix();
        let defs = format!(
            r"VARIABLE x
P(d) == {prefix}(IF {test} THEN d /\ x' = x+1 ELSE FALSE)
Init == x = 0
Next == x < 3 /\ P({arg})"
        );
        check_fold_guard(name, &defs, "", guard, Answer::new(0, (4, 4, 4)));
    }
    check_fold_guard(
        "FoldFinite",
        r"CONSTANT None
VARIABLES x, v
P(d) == IF v \in (Nat \cup {IF d \in BOOLEAN THEN None ELSE None})
        THEN d /\ x' = x+1 /\ v' = IF x = 0 THEN 1 ELSE None ELSE FALSE
Init == x = 0 /\ v = None
Next == x < 3 /\ P(x >= 0 \/ x >= 0)",
        "CONSTANT None = None",
        Resolved,
        Answer::new(0, (4, 4, 4)),
    );
}

/// An empty runtime set skips its predicate, so d can still have two paths
#[test]
fn folded_masks_keep_possible_reads_without_assuming_them() {
    use FoldGuard::{Cached, Resolved, Uncertain};
    let branch = r"x >= 0 \/ x >= 0";
    let mask = r"{y \in s : d \in BOOLEAN} = s";
    let all = r"s \subseteq {y \in Nat : d \in BOOLEAN}";
    let partial = r"{y \in s : d \in BOOLEAN /\ y < 3} # {}";
    for (name, test, initial, arg, guard, counts) in [
        ("FoldMask", mask, "{1}", branch, Uncertain, (4, 4, 4)),
        ("FoldPartial", partial, "{1}", branch, Uncertain, (3, 3, 3)),
        ("FoldAll", all, "{1}", branch, Uncertain, (4, 4, 4)),
        ("FoldEmpty", mask, "{}", branch, Uncertain, (4, 5, 4)),
        ("FoldLeftEmpty", all, "{}", branch, Uncertain, (4, 5, 4)),
        ("FoldMaskKnown", mask, "{1}", branch, Cached, (4, 4, 4)),
        ("FoldMaskPure", mask, "{1}", "x >= 0", Resolved, (4, 4, 4)),
    ] {
        let prefix = guard.prefix();
        let defs = format!(
            r"VARIABLES x, s
P(d) == {prefix}(IF {test} THEN d /\ x' = x+1 /\ s' = IF x = 0 THEN {{2}} ELSE {{3}} ELSE FALSE)
Init == x = 0 /\ s = {initial}
Next == x < 3 /\ P({arg})"
        );
        check_fold_guard(name, &defs, "", guard, Answer::new(0, counts));
    }
}

#[test]
fn folded_initial_filters_keep_argument_reads() {
    use FoldGuard::{Cached, Uncertain};
    // the product exceeds the unrolling limit even though only one pair survives
    for (name, guard) in [("FoldProduct", Uncertain), ("FoldProductKnown", Cached)] {
        let prefix = guard.prefix();
        let defs = format!(
            r"VARIABLE x
P(d) == {prefix}({{p \in (0..64) \X (0..64) : d \in BOOLEAN /\ p[1] + p[2] = 0}} = {{<<0,0>>}}) /\ d /\ x = 0
Init == P(TRUE \/ TRUE)
Next == UNCHANGED x"
        );
        check_fold_guard(name, &defs, "", guard, Answer::new(0, (1, 2, 1)));
    }
}

#[test]
fn folded_universal_guards_keep_only_committed_reads() {
    use FoldGuard::{Resolved, Uncertain};
    for (name, bound, body, generated) in [
        ("FoldFirst", 31, "IF i = 1 THEN d = TRUE ELSE d", 2),
        ("FoldRetry", 2, "IF i = 1 THEN d ELSE d = TRUE", 3),
    ] {
        let defs = format!(
            r"VARIABLE x
P(d) == (\A i \in 1..{bound} : {body}) /\ x' = 1
Init == x = 0
Next == x = 0 /\ P(TRUE \/ TRUE)"
        );
        check_fold_guard(name, &defs, "", Resolved, Answer::new(0, (2, generated, 2)));
    }
    check_fold_guard(
        "FoldFactors",
        r"VARIABLE x
P(d) == (\A i \in 1..31 : (d \in BOOLEAN) /\ (TRUE \/ TRUE)) /\ d /\ x' = 1
Inv == x = 0
Init == x = 0
Next == x = 0 /\ P(TRUE \/ TRUE)",
        "INVARIANT Inv",
        Uncertain,
        Answer::new(12, (2, 2, 2)).trace(&["x = 0"]),
    );
}

/// Continued searches retain each generated copy for replay on both runners
#[cfg(target_os = "linux")]
#[test]
fn continued_searches_bound_the_evidence_for_one_parent() {
    use crate::harness::{limit_address_space, warpspec};

    let dir = tempfile::tempdir().unwrap();
    for (name, width, step, bad) in [
        ("PackedFits", 1023, "x' = 1", 1),
        ("ExistsCompute1024", 1024, "x' = x + 1", 1),
        ("ExistsPair1024", 1024, r"x' \in {1,2}", 2),
        ("PackedSmall", 3, "x' = 1", 1),
    ] {
        let forks = WIDE.replace("1024", &width.to_string());
        let model = forking(name, &forks, &format!("x # {bad}")).replace("x' = 1", step);
        let (tla, cfg) = write_spec(dir.path(), name, &model, CFG);
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let mut command = warpspec(&[
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--continue",
                "--json",
            ]);
            let out = limit_address_space(&mut command, 5 << 30).output().unwrap();
            let v = json(&out);
            let at = format!("{name} {backend}: {v}");
            if width == 3 {
                assert_eq!(out.status.code(), Some(12), "{at}");
                assert_eq!(v["result"], "violation", "{at}");
                assert_eq!(crate::harness::counts(&v), (2, 28, 2), "{at}");
                assert_eq!(xs(&v), [0, 1], "{at}");
            } else {
                assert_eq!(out.status.code(), Some(1), "{at}");
                assert_eq!(v["result"], "stopped", "{at}");
                assert_eq!(v["error"]["kind"], "encoding_overflow", "{at}");
                assert_eq!(v["error"]["cause"]["at"], "capacity", "{at}");
                for field in ["stats", "violation", "trace", "compiled_bfs", "stopped_bfs"] {
                    assert!(v[field].is_null(), "{at}");
                }
            }
        }
    }
}

/// Generate the device IR only. Neither the JIT's buffer nor a CPU replay
/// log is part of a device model
fn gpu_lir(tla: &std::path::Path, cfg: &std::path::Path, name: &str) {
    let dir = tempfile::tempdir().unwrap();
    let out = run(&[
        "gen",
        arg(tla),
        arg(cfg),
        arg(dir.path()),
        "--target",
        "gpu-lir",
    ]);
    assert_eq!(out.status.code(), Some(0), "{name}: {out:?}");
    let lir = dir.path().join(format!("{name}.gpu.lir"));
    assert!(lir.metadata().unwrap().len() > 0, "{name}");
}

#[test]
fn an_argument_bound_inside_a_loop_is_fresh_on_each_iteration() {
    let dir = tempfile::tempdir().unwrap();
    for (name, call) in [
        ("LoopLocal", r"\E i \in s : Send(i = x + 1, i)"),
        ("LoopShared", r"Across(x >= 0 \/ x >= 0)"),
    ] {
        let model = format!(
            r"---- MODULE {name} ----
EXTENDS Naturals
VARIABLES x, s
Init == x = 0 /\ s = {{1, 2, 3}}
Send(ok, v) == ok /\ x' = IF ok THEN v ELSE x
Across(ok) == \E i \in s : ok /\ x' = IF i = 1 /\ ok THEN x + 1 ELSE x
Next == x < 5 /\ s' = s \cup {{x + 4}} /\ {call}
====
"
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &model,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        if name == "LoopLocal" {
            gpu_lir(&tla, &cfg, name);
            for backend in crate::harness::active_backends(&[AUTO_COLD, "jit", "rustc"]) {
                let (code, v) = check(&tla, &cfg, backend);
                Answer::new(0, (6, 6, 6)).assert(backend, code, &v);
                assert_eq!(v["result"], "ok", "{backend}: {v}");
            }
        } else {
            // the first iteration can cache ok for subsequent action walks
            for backend in crate::harness::active_backends(&["jit", "rustc"]) {
                let (code, v) = check(&tla, &cfg, backend);
                assert_eq!(code, Some(1), "{backend}: {v}");
                assert_eq!(v["result"], "stopped", "{backend}: {v}");
                assert_eq!(v["error"]["kind"], "generation", "{backend}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{backend}: {v}");
                assert!(
                    v["stats"].is_null() && v["trace"].is_null(),
                    "{backend}: {v}"
                );
            }
        }
    }
}

#[test]
fn large_domains_only_charge_the_successors_the_search_retains() {
    let dir = tempfile::tempdir().unwrap();
    for (name, next, constraint, counts) in [
        (
            "FilterContinue",
            r"x = 0 /\ \E a \in 1..1000, b \in 1..1000 : a + b = 7 /\ a > x /\ x' = a",
            "",
            (7, 7, 2),
        ),
        (
            "GuardRange",
            r"x < 10 /\ \E a \in 1..3000, b \in 1..3000 : a + b = 7 /\ a > x /\ x' = a",
            "",
            (7, 22, 2),
        ),
        (
            "PrunedRange",
            r"x < 1 /\ \E a \in 1..3000, b \in 0..2999 : x' = a + 3000 * b",
            "CONSTRAINT Keep\n",
            (5, 9_000_001, 2),
        ),
        (
            "DenseRange",
            r"x < 1 /\ \E a \in 1..(3000 + x), b \in 0..(2999 + x) : x' = a + 3000 * b",
            "",
            (9_000_001, 9_000_001, 2),
        ),
    ] {
        let model = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == {next}\nKeep == x < 5\n====\n"
        );
        let config = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{constraint}");
        let (tla, cfg) = write_spec(dir.path(), name, &model, &config);
        if name == "GuardRange" {
            gpu_lir(&tla, &cfg, name);
        }
        if name == "FilterContinue" {
            let (code, v) = crate::support::check(&tla, &cfg, "jit", &["--continue".into()]);
            Answer::new(0, counts).assert(name, code, &v);
        }
        if matches!(name, "GuardRange" | "PrunedRange") {
            let out = run(&[
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                "jit",
                "--simulate",
                "--seed",
                "1",
                "--num-traces",
                "1",
                "--depth",
                "1",
                "--threads",
                "1",
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{name}: {v}");
            assert_eq!(v["result"], "ok", "{name}: {v}");
            assert_eq!(v["simulation"]["traces_completed"], 1, "{name}: {v}");
            let generated = if name == "GuardRange" { 7 } else { 9_000_001 };
            assert_eq!(
                v["simulation"]["states_generated"], generated,
                "{name}: {v}"
            );
        }
        let (code, v) = check(&tla, &cfg, "jit");
        Answer::new(0, counts).assert(name, code, &v);
        assert_eq!(v["cpu_backend"], "jit", "{name}: {v}");
        assert_eq!(v["result"], "ok", "{name}: {v}");
    }
}

/// The packed widths put both rows above 64 MiB. A spill into ordered
/// replay would restart the dynamic interval for every state
#[test]
fn wide_successors_fit_in_one_dynamic_row() {
    use std::fmt::Write;

    let dir = tempfile::tempdir().unwrap();
    for (name, functions, n) in [
        ("LargeWideEight", 8, 45000),
        ("LargeWideFifteen", 15, 19000),
    ] {
        let fields = (1..=functions).map(|i| format!("f{i}")).collect::<Vec<_>>();
        let vars = fields.join(",");
        let mut model = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLES x, {vars}\nInit == /\\ x = 0\n"
        );
        for field in &fields {
            writeln!(
                model,
                r"        /\ {field} = [j \in 1..60 |-> IF j = 1 THEN 0 ELSE 2147483647]"
            )
            .unwrap();
        }
        writeln!(
            model,
            r"Next == x = 0 /\ (\E i \in 1..({n} + x) : x' = i) /\ UNCHANGED <<{vars}>>"
        )
        .unwrap();
        model.push_str("====\n");
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &model,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        let (code, v) = crate::support::check(&tla, &cfg, "jit", &["--threads".into(), "1".into()]);
        Answer::new(0, (n + 1, n + 1, 2)).assert(name, code, &v);
        assert_eq!(v["result"], "ok", "{name}: {v}");
        assert_eq!(v["cpu_backend"], "jit", "{name}: {v}");
    }
}

/// A pruned edge has an event tag, but no packed state in the JIT buffer.
/// Keeping all nine million wide states would exceed the row budget
#[test]
fn only_kept_successors_need_state_words() {
    let dir = tempfile::tempdir().unwrap();
    let (tla, cfg) = write_spec(
        dir.path(),
        "PrunedWide",
        r"---- MODULE PrunedWide ----
EXTENDS Naturals
VARIABLES x, f
Init == x = 0 /\ f = [i \in 1..8 |-> IF i = 1 THEN 0 ELSE 2147483647]
Next == UNCHANGED f /\ x < 1 /\ \E a \in 1..3000, b \in 0..2999 : x' = a + 3000 * b
Keep == x < 5
====
",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\n",
    );
    let (code, v) = check(&tla, &cfg, "jit");
    Answer::new(0, (5, 9_000_001, 2)).assert("PrunedWide", code, &v);
    assert_eq!(v["result"], "ok", "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
}

/// The wide function pushes one ordered batch past 256 MiB with few enough
/// successors for the interpreter to match both observations quickly
#[test]
fn conformance_bounds_the_ordered_batch_on_both_compilers() {
    use crate::harness::{wait_for_exit, warpspec};
    use std::process::Stdio;
    use std::time::Duration;

    let dir = tempfile::tempdir().unwrap();
    let (spec, cfg) = write_spec(
        dir.path(),
        "OrderedWide",
        r"---- MODULE OrderedWide ----
EXTENDS Naturals
VARIABLES x, f
Init == x = 0 /\ f = [i \in 1..15 |-> [j \in 1..60 |-> IF i = j THEN 0 ELSE 2147483647]]
Next == x = 0 /\ (\E i \in 1..(80000 + x) : x' = i % 3) /\ UNCHANGED f
====
",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let log = dir.path().join("observed.jsonl");
    std::fs::write(&log, "{\"x\":0}\n{\"x\":1}\n").unwrap();
    for backend in crate::harness::active_backends(&["jit", "rustc", "auto"]) {
        let mut child = warpspec(&[
            "conform",
            arg(&spec),
            arg(&cfg),
            arg(&log),
            "--cpu-backend",
            backend,
            "--json",
        ])
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
        let seconds = if backend == "rustc" { 120 } else { 30 };
        wait_for_exit(&mut child, Duration::from_secs(seconds));
        let out = child.wait_with_output().unwrap();
        let v = json(&out);
        if backend == "auto" {
            assert_eq!(out.status.code(), Some(0), "{v}");
            assert_eq!(v["verdict"], "conforms", "{v}");
            assert_eq!(v["cpu_backend"], "interp", "{v}");
            assert_eq!(v["matched"], 2, "{v}");
            assert_eq!(v["explored"], 80000, "{v}");
        } else {
            assert_eq!(out.status.code(), Some(1), "{v}");
            assert_eq!(v["verdict"], "error", "{v}");
            assert_eq!(v["cpu_backend"], backend, "{v}");
            assert_eq!(v["error"]["kind"], "generation", "{v}");
            assert_eq!(
                v["error"]["message"], "encoding overflow computing a successor of Next",
                "{v}"
            );
            assert!(v.get("matched").is_none(), "{v}");
        }
    }
}

/// A variable-length sequence of records with different fields requires an
/// arena. Replaying every prefix of this row would never reach the limit
#[cfg(target_os = "linux")]
#[test]
fn oversized_arena_replay_can_settle_the_first_candidate() {
    use std::process::Stdio;
    use std::time::Duration;

    use crate::harness::{limit_address_space, wait_for_exit, warpspec};

    let dir = tempfile::tempdir().unwrap();
    let model = r"---- MODULE MixRow ----
EXTENDS Naturals, Sequences
VARIABLES x, q
Init == x = 0 /\ q = <<[a |-> 0]>>
Next == x = 0 /\ q' = Append(q, [b |-> x, c |-> 1])
              /\ \E i \in 1..(3100 + x), j \in 1..3100 : x' = 1
Inv == x = 0
====
";
    for (backend, invariant, continued) in crate::harness::active_rows(
        [
            ("jit", false, false),
            ("jit", true, false),
            ("jit", true, true),
            ("rustc", false, false),
        ],
        |row| row.0,
    ) {
        let config = if invariant {
            CFG
        } else {
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n"
        };
        let (tla, cfg) = write_spec(dir.path(), "MixRow", model, config);
        let mut command = warpspec(&[
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--json",
        ]);
        if continued {
            command.arg("--continue");
        }
        let mut child = limit_address_space(&mut command, 5 << 30)
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let seconds = if backend == "jit" { 30 } else { 120 };
        wait_for_exit(&mut child, Duration::from_secs(seconds));
        let out = child.wait_with_output().unwrap();
        let v = json(&out);
        assert_eq!(v["cpu_backend"], backend, "{v}");
        if invariant && !continued {
            assert_eq!(out.status.code(), Some(12), "{v}");
            let totals = closing(&v);
            assert_eq!(
                ["generated", "distinct", "queue", "depth"].map(|key| totals[key].as_u64()),
                [2, 2, 0, 2].map(Some),
                "{v}"
            );
            assert_eq!(v["result"], "violation", "{v}");
            assert_eq!(v["violation"]["property"], "Inv", "{v}");
            assert_eq!(v["trace_rebuild"], "too_many_next_states", "{v}");
            assert_eq!(xs(&v), [0], "{v}");
            assert_eq!(v["trace"][0]["vars"]["q"], json!([{"a": 0}]), "{v}");
        } else if !continued {
            // TLC: 9,610,001 states generated, 2 distinct, depth 2
            assert_eq!(out.status.code(), Some(0), "{v}");
            assert_eq!(v["result"], "ok", "{v}");
            assert_eq!(crate::harness::counts(&v), (2, 9_610_001, 2), "{v}");
        } else {
            assert_eq!(out.status.code(), Some(1), "{v}");
            assert_eq!(v["result"], "stopped", "{v}");
            assert_eq!(v["error"]["kind"], "encoding_overflow", "{v}");
            assert_eq!(v["error"]["cause"]["at"], "capacity", "{v}");
            for field in ["stats", "violation", "trace", "compiled_bfs", "stopped_bfs"] {
                assert!(v[field].is_null(), "{v}");
            }
        }
    }
}

#[test]
fn a_single_path_predicate_can_be_read_before_or_after_a_branch() {
    let dir = tempfile::tempdir().unwrap();
    let either = r"(~d /\ x' = x+1) \/ (d /\ x' = x+2)";
    for (name, body, predicate, counts) in [
        ("PureGuard", either, "x % 2 = 1", (4, 4, 4)),
        ("PureDevice", either, "x >= y", (3, 3, 3)),
        (
            "PureLoop",
            r"\E i \in 1..(2+y) : d /\ x' = IF d THEN x+i ELSE x",
            "x >= y",
            (6, 9, 4),
        ),
        (
            "PureEither",
            r"(d \/ d = FALSE) /\ x' = x+1",
            "x >= y",
            (5, 5, 5),
        ),
        (
            "PureAll",
            r"(\A i \in 1..2 : d) /\ x' = x+1 /\ d",
            "x >= y",
            (5, 5, 5),
        ),
        (
            "PureNested",
            either,
            r"LET T(z) == IF z = 0 THEN x >= y ELSE CASE x > 0 -> TRUE [] OTHER -> FALSE IN T(x) /\ (\A i \in 1..2 : i > 0)",
            (3, 3, 3),
        ),
    ] {
        let model = format!(
            r"---- MODULE {name} ----
EXTENDS Naturals, TLC
VARIABLES x,y
Init == x = 0 /\ y = 0
P(d) == ({body}) /\ y' = y
Next == x < 4 /\ P({predicate})
====
"
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &model,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        gpu_lir(&tla, &cfg, name);
        for backend in crate::harness::active_backends(&[AUTO_COLD, "jit", "rustc"]) {
            let (code, v) = check(&tla, &cfg, backend);
            Answer::new(0, counts).assert(&format!("{name} {backend}"), code, &v);
            if forced(backend) {
                assert_eq!(v["cpu_backend"], backend, "{name}: {v}");
            }
        }
    }
}

#[test]
fn a_conditional_read_cannot_turn_an_action_into_a_boolean() {
    let dir = tempfile::tempdir().unwrap();
    for (name, predicate) in [
        ("MaybeArgOr", r"TRUE \/ TRUE"),
        ("MaybeArgFault", r"x = 0 \/ (1 \div 0 = 1)"),
        ("MaybeArgExists", r"\E i \in 1..2 : TRUE"),
        ("MaybeArgPrint", "Print(x, TRUE)"),
    ] {
        let model = format!(
            r"---- MODULE {name} ----
EXTENDS Naturals, TLC
VARIABLES x,y
Init == x = 0 /\ y = 0
P(d) == (IF x = 0 THEN d = TRUE ELSE TRUE) /\ d /\ x' = x+1 /\ y' = y
Next == x < 4 /\ P({predicate})
====
"
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &model,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let (code, v) = check(&tla, &cfg, backend);
            assert_eq!(code, Some(1), "{name} {backend}: {v}");
            assert_eq!(v["result"], "stopped", "{v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{v}");
            assert!(v["stats"].is_null() && v["trace"].is_null(), "{v}");
            assert_eq!(v["prints"], json!([]), "{v}");
        }
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_large_repeated_row_streams_past_the_replay_budget() {
    use crate::harness::{limit_address_space, warpspec};

    let dir = tempfile::tempdir().unwrap();
    let model = r"---- MODULE TwentySame ----
EXTENDS Naturals, TLC
VARIABLES x,y
Init == x = 0 /\ y = 0
Next == x = 0 /\ y' = 0 /\ \E i \in 1..(5000+x), j \in 1..4000 : x' = 1
====
";
    let (tla, cfg) = write_spec(
        dir.path(),
        "TwentySame",
        model,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let mut command = warpspec(&[
        "check",
        arg(&tla),
        arg(&cfg),
        "--cpu",
        "--threads",
        "1",
        "--cpu-backend",
        "jit",
        "--json",
    ]);
    let out = limit_address_space(&mut command, 5 << 30).output().unwrap();
    let v = json(&out);
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    Answer::new(0, (2, 20_000_001, 2)).assert("repeated row", out.status.code(), &v);
}

#[test]
fn cached_traces_use_the_same_successor_plan_as_search() {
    let dir = tempfile::tempdir().unwrap();
    let model = r"---- MODULE WarmRow ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 1 /\ \E i \in (-1)..(1 + x), j \in 1..3 : x' = (i+2) + 3*(j-1)
Inv == x # 5
====
";
    let (tla, cfg) = write_spec(dir.path(), "WarmRow", model, CFG);
    for warm in [false, true] {
        let out = run(&[
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            "jit",
            "--threads",
            "1",
            "--cache-dir",
            arg(dir.path()),
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{v}");
        assert_eq!(v["cache"]["hit"], warm, "{v}");
        assert_eq!(v["violation"]["property"], "Inv", "{v}");
        let totals = closing(&v);
        assert_eq!(
            ["generated", "distinct", "queue", "depth"].map(|key| totals[key].as_i64()),
            [6, 6, 4, 2].map(Some),
            "{v}"
        );
        assert_eq!(xs(&v), [0, 5]);
    }
}

/// The first value read of a predicate short-circuits its alternatives. Walking the same
/// argument as an action must neither take the second path nor raise its assertion
#[test]
fn evaluated_predicates_keep_their_counts_on_cold_and_warm_checks() {
    let dir = tempfile::tempdir().unwrap();
    let cache = ["--cache-dir", arg(dir.path())].map(String::from);
    for (name, init, next, guard, counts) in [
        (
            "InitAssertion",
            r#"x \in 0..1 /\ P(x \in 0..1 \/ Assert(FALSE, "boom")) /\ y = 0"#,
            "UNCHANGED <<x, y>>",
            "",
            (2, 4, 1),
        ),
        (
            "InitOverlap",
            r"x \in 0..1 /\ P(x = 0 \/ x < 5) /\ y = 0",
            "UNCHANGED <<x, y>>",
            "",
            (2, 4, 1),
        ),
        (
            "StepOverlap",
            r"x = 0 /\ y = 0",
            r"x' = 1 - x /\ P(x' = 0 \/ x' < 5)",
            r" /\ y' = 0",
            (2, 3, 2),
        ),
        (
            "StepAssertion",
            r"x = 0 /\ y = 0",
            r#"x' = 1 - x /\ P(x \in 0..1 \/ Assert(FALSE, "boom"))"#,
            r" /\ y' = 0",
            (2, 3, 2),
        ),
    ] {
        let model = format!(
            r"---- MODULE {name} ----
EXTENDS Integers, Sequences, TLC
VARIABLES x, y
P(l) == (IF l THEN TRUE ELSE TRUE) /\ l{guard}
Init == {init}
Next == {next}
Inv == TRUE
===="
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &model,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        for (backend, hit) in crate::harness::active_rows(
            [
                (AUTO_COLD, None),
                ("interp", None),
                ("jit", Some(false)),
                ("rustc", Some(false)),
                ("auto", Some(true)),
                ("interp", None),
                ("jit", Some(true)),
                ("rustc", Some(true)),
            ],
            |row| row.0,
        ) {
            let (code, v) = crate::support::check(&tla, &cfg, backend, &cache);
            let at = format!("{name} on {backend}");
            Answer::new(0, counts).assert(&at, code, &v);
            assert_eq!(v["result"], "ok", "{at}: {v}");
            if let Some(hit) = hit {
                assert_eq!(v["cache"]["hit"], hit, "{at}: {v}");
            }
            if backend == "auto" {
                assert_eq!(v["cpu_backend"], "jit", "{at}: {v}");
            } else if backend != AUTO_COLD {
                assert_eq!(v["cpu_backend"], backend, "{at}: {v}");
            }
        }
    }
}

#[test]
fn bakery_checks_exact_counts_on_jit() {
    let root = crate::harness::repo().join("corpus/examples/specifications");
    if !root.is_dir() {
        eprintln!("skipped: no corpus/examples checkout");
        return;
    }
    let path = root.join("Bakery-Boulangerie/MCBakery");
    let (code, v) = crate::support::check(
        &path.with_extension("tla"),
        &path.with_extension("cfg"),
        "jit",
        &["--threads".into(), "4".into()],
    );
    Answer::new(0, (655_200, 3_403_584, 1)).assert("jit", code, &v);
    assert_eq!(v["result"], "ok");
    assert_eq!(v["cpu_backend"], "jit");
    assert_eq!(v["stats"]["init_generated"], 655_200);
}

#[test]
fn continued_fork_reports_the_fatal_step_before_diagnostic_replay() {
    let dir = tempfile::tempdir().unwrap();
    for width in [29, 30] {
        let (tla, cfg) = write_spec(
            dir.path(),
            "FatalFork",
            &format!(
                r"---- MODULE FatalFork ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Fork == \A i \in 1..{width} : (TRUE \/ TRUE)
Next == x = 0 /\ Fork /\ x' \in {{1, 2}}
Inv == 1 \div (1 - x) > 0
====
"
            ),
            CFG,
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = crate::support::check(
                &tla,
                &cfg,
                backend,
                &["--continue".into(), "--tlc-ints".into()],
            );
            assert_eq!(code, Some(255), "{backend} width {width}: {v}");
            assert_eq!(v["error"]["kind"], "evaluation", "{v}");
            assert_eq!(v["error"]["invariant"], "Inv", "{v}");
            assert_eq!(xs(&v), [0, 1]);
            assert_eq!(v["invariants_before_stop"], json!([]));
            assert_eq!(v["violations"].as_array().unwrap().len(), 1);
            assert_eq!(v["violations"][0]["kind"], "evaluation");
            let counts = stop_totals(&v);
            assert_eq!(counts["depth"], 2);
            assert_eq!(counts["generated"], 2);
            assert_eq!(counts["distinct"], 3);
        }
    }
}
