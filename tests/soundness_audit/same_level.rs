//! An overflow beside a violation: a successor that left the encoding in the level where an
//! invariant failed may fail an invariant TLC checks first. The check once reported the narrow
//! run's invariant and trace, which need not be TLC's; it now searches a layout that holds the
//! successor and reports TLC's, and where it may not widen it stops on the overflow, which the
//! default backend hands to tier 0. An error
//! TLC raises beside the violation, such as a false Assert, fails in every layout, so it is
//! settled by the first of the two TLC meets rather than widened for

use serde_json::Value;

use crate::harness::{AUTO_COLD, json, run, tier0};
use crate::support::{BACKENDS, arg, write_spec};

/// Grow appends a 102nd 10-bit element, 1,027 bits past the 16 words a sequence held once, and
/// breaks A; Mark fits and breaks B. TLC 2026.11.28 reports A with Grow's trace (exit 12), at 2
/// states generated, 1 distinct and depth 1
const SPEC: &str = "---- MODULE UnresolvedLevel ----
EXTENDS Naturals, Sequences
VARIABLES s, pc
TypeOK == s \\in Seq(0..1023) /\\ pc \\in 0..1
Init == s = [i \\in 1..101 |-> 1023] /\\ pc = 0
Grow == pc = 0 /\\ s' = Append(s, 1023) /\\ UNCHANGED pc
Mark == pc = 0 /\\ pc' = 1 /\\ UNCHANGED s
Next == Grow \\/ Mark
Bound == Len(s) <= 101
A == Len(s) <= 101
B == pc = 0
====
";

const CFG: &str =
    "INIT Init\nNEXT Next\nINVARIANTS TypeOK A B\nCONSTRAINT Bound\nCHECK_DEADLOCK FALSE\n";

#[test]
fn an_overflow_beside_a_violation_widens_to_tlcs_or_stops_the_check() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(dir.path(), "UnresolvedLevel", SPEC, CFG);
    let spill = dir.path().join("spill");
    let spill = arg(&spill).to_string();
    let modes: [&[&str]; 5] = [
        &[],
        &["--no-auto-widen"],
        &["--compact", "16", "--skip-liveness"],
        &[
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill",
            &spill,
            "--spill-ram",
            "0",
            "--skip-liveness",
        ],
        &["--dfid", "10"],
    ];
    // the default backend hands the overflow to tier 0, which reaches TLC's violation, as the
    // next test checks
    for backend in BACKENDS.into_iter().filter(|b| *b != AUTO_COLD) {
        for (i, mode) in modes.iter().enumerate() {
            let at = format!("{backend} {mode:?}");
            if i == 3 {
                // each spilling run starts from an empty directory
                let _ = std::fs::remove_dir_all(&spill);
            }
            let mut args = vec![
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            args.extend_from_slice(mode);
            let out = run(&args);
            let v = json(&out);
            if mode.contains(&"--no-auto-widen") {
                assert_eq!(out.status.code(), Some(1), "{at}: {v}");
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                assert_eq!(v["error"]["kind"], "encoding_overflow", "{at}: {v}");
                assert_eq!(v["error"]["cause"]["kind"], "seq_len", "{at}: {v}");
                assert_eq!(v["error"]["cause"]["at"], "s", "{at}: {v}");
                for part in ["stats", "violation", "trace", "lasso_trace", "simulation"] {
                    assert!(v[part].is_null(), "{at}: {part}: {v}");
                }
            } else {
                assert_eq!(out.status.code(), Some(12), "{at}: {v}");
                assert_eq!(v["violation"]["property"], "A", "{at}: {v}");
                let counted = match &v["stats"] {
                    Value::Null => &v["compiled_bfs"],
                    stats => stats,
                };
                for (count, tlcs) in [("generated", 2), ("distinct", 1), ("depth", 1)] {
                    assert_eq!(counted[count], tlcs, "{at}: {count}: {v}");
                }
                let trace = v["trace"].as_array().expect("a trace");
                let lengths: Vec<_> = (trace.iter())
                    .map(|state| state["vars"]["s"].as_array().expect("s").len())
                    .collect();
                assert_eq!(lengths, [101, 102], "{at}: {v}");
                assert_eq!(trace[1]["action"], "Grow", "{at}: {v}");
            }
        }
    }
}

/// `x = 0`'s successors in the order `next` lists its actions: `Bad` fails Inv, `Crash`
/// raises `error` before it builds one
fn beside(name: &str, next: &str, error: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nBad == x = 0 /\\ x' = 1\nCrash == x = 0 /\\ {error} /\\ x' = 2\nNext == {next}\nInv == x # 1\n====\n"
    )
}

const BESIDE_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// `warpspec check --json` of `tla`, written as `name`, on `backend` with `mode`
fn check_beside(
    name: &str,
    tla: &str,
    cfg: &str,
    backend: &str,
    mode: &[&str],
) -> (Option<i32>, Value) {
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
        .expect("a trace")
        .iter()
        .map(|s| s["vars"]["x"].as_i64().expect("x"))
        .collect()
}

/// A failed Assert or another error TLC raises fails in every layout, so beside a violation
/// in its level it once widened to no end and stopped as an encoding overflow (exit 75). When
/// the state TLC expands meets the violation first, TLC 2.19 reports Inv (exit 12, trace
/// x = 0, 1), and when it meets the Assert first, the Assert (exit 14, trace x = 0, or under
/// `-dfid` 255, TLC 2026.11.28's exit for any error computing a successor there)
#[test]
fn an_error_beside_a_violation_is_settled_in_the_order_tlc_meets_them() {
    let assert = "Assert(FALSE, \"boom\")";
    let cases = [
        ("BC", beside("BC", "Bad \\/ Crash", assert), 12, None),
        (
            "BE",
            beside("BE", "Bad \\/ Crash", "1 \\div 0 = 1"),
            12,
            None,
        ),
        (
            "CB",
            beside("CB", "Crash \\/ Bad", assert),
            14,
            Some("assert"),
        ),
    ];
    let modes: [&[&str]; 4] = [
        &[],
        &["--compact", "16"],
        &[
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill",
            "SPILL",
            "--spill-ram",
            "0",
        ],
        &["--dfid", "5"],
    ];
    for b in BACKENDS {
        for (name, tla, code, error) in &cases {
            for mode in modes {
                let at = format!("{name} {b} {mode:?}");
                let (got, v) = check_beside(name, tla, BESIDE_CFG, b, mode);
                let dfid = mode.contains(&"--dfid");
                let want = if dfid && error.is_some() { 255 } else { *code };
                assert_eq!(got, Some(want), "{at}: {v}");
                assert_eq!(v["auto_widen"], Value::Null, "{at}: {v}");
                match error {
                    None => {
                        assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                        assert_eq!(xs(&v), [0, 1], "{at}: {v}");
                    }
                    Some(kind) => {
                        assert_eq!(v["error"]["kind"], *kind, "{at}: {v}");
                        assert_eq!(v["error"]["action"], "Crash", "{at}: {v}");
                        assert_eq!(xs(&v), [0], "{at}: {v}");
                    }
                }
            }
        }
    }
}

/// Init's states in the order TLC 2.19 takes them, x = 0 then x = 5, where x = 0 meets
/// `first` and x = 5 the other of Bad's violation and Crash's failed Assert
fn either_order(name: &str, first: &str) -> String {
    let (zero, five, fails) = match first {
        "Bad" => ("Bad \\/ Crash", "Crash \\/ Bad", 5),
        _ => ("Crash \\/ Bad", "Bad \\/ Crash", 0),
    };
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x \\in {{0, 5}}\nBad == x \\in {{0, 5}} /\\ x' = x + 1\nCrash == x \\in {{0, 5}} /\\ Assert(x # {fails}, \"boom\") /\\ x' = 9\nNext == IF x = 0 THEN {zero} ELSE {five}\nInv == x \\notin {{1, 6}}\n====\n"
    )
}

/// When the level's states meet the violation and the error in different orders, TLC reports
/// the one the first state it expands meets: Inv when x = 0 meets Bad first (TLC 2.19, exit
/// 12, trace x = 0, 1), the Assert when it meets Crash first (exit 14, trace x = 0)
#[test]
fn the_first_state_tlc_expands_settles_an_error_beside_a_violation() {
    for b in BACKENDS {
        for mode in [&[][..], &["--compact", "16"][..]] {
            let at = format!("{b} {mode:?}");
            let (code, v) = check_beside("MX", &either_order("MX", "Bad"), BESIDE_CFG, b, mode);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            assert_eq!(xs(&v), [0, 1], "{at}: {v}");
            assert_eq!(v["auto_widen"], Value::Null, "{at}: {v}");

            let (code, v) = check_beside("MR", &either_order("MR", "Crash"), BESIDE_CFG, b, mode);
            assert_eq!(code, Some(14), "{at}: {v}");
            assert_eq!(v["error"]["kind"], "assert", "{at}: {v}");
            assert_eq!(xs(&v), [0], "{at}: {v}");
            assert_eq!(v["auto_widen"], Value::Null, "{at}: {v}");
        }
    }
}

/// `specs/regress/SameLevel.tla`: of level 60's 1891 states, TLC 2.19 expands a = 60 first and
/// reports Bad's violation of Inv (exit 12) with a 62-state trace ending at a = 60, x = 1,
/// though c = 60 divides by zero in the same level; once the check widened three times and
/// stopped as an encoding overflow (exit 75)
#[test]
fn an_error_tlc_meets_later_in_the_level_leaves_its_violation() {
    let tla = include_str!("../../specs/regress/SameLevel.tla");
    let cfg = include_str!("../../specs/regress/SameLevel.cfg");
    let modes: [&[&str]; 2] = [
        &[],
        &[
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill",
            "SPILL",
            "--spill-ram",
            "0",
        ],
    ];
    for b in BACKENDS {
        for mode in modes {
            let at = format!("{b} {mode:?}");
            let (code, v) = check_beside("SameLevel", tla, cfg, b, mode);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            assert_eq!(v["auto_widen"], Value::Null, "{at}: {v}");
            let trace = v["trace"].as_array().expect("a trace");
            assert_eq!(trace.len(), 62, "{at}: {v}");
            assert_eq!(
                trace[61]["vars"],
                serde_json::json!({"a": 60, "b": 0, "c": 0, "x": 1}),
                "{at}: {v}"
            );
        }
    }
}

/// First breaks B (code 2), Second breaks A (code 1), and Crash raises Assert(FALSE) in the
/// same level. TLC exits 12 for B with trace x = 0 -> 1 through First; the search's lowest
/// invariant code is A, so settling the mixed-failure level must replace both the cause and
/// the trace endpoint with B across exact, compact, spill and --no-trace
#[test]
fn first_invariant_in_tlc_order_wins_over_lower_code_beside_error() {
    let tla = "---- MODULE MultiInv ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
First == x = 0 /\\ x' = 1
Second == x = 0 /\\ x' = 2
Crash == x = 0 /\\ Assert(FALSE, \"boom\") /\\ x' = 3
Next == First \\/ Second \\/ Crash
A == x # 2
B == x # 1
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS A B\nCHECK_DEADLOCK FALSE\n";
    let modes: [(&str, &[&str]); 4] = [
        ("exact", &[]),
        ("compact", &["--compact", "16"]),
        (
            "spill",
            &[
                "--compact",
                "16",
                "--slots",
                "64",
                "--spill",
                "SPILL",
                "--spill-ram",
                "0",
            ],
        ),
        ("no-trace", &["--no-trace"]),
    ];
    for b in BACKENDS {
        for (label, mode) in modes {
            let at = format!("{b} {label}");
            let (code, v) = check_beside("MultiInv", tla, cfg, b, mode);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "B", "{at}: {v}");
            assert_eq!(v["auto_widen"], Value::Null, "{at}: {v}");
            if label == "no-trace" {
                assert_eq!(v["trace"], Value::Null, "{at}: {v}");
            } else {
                assert_eq!(xs(&v), [0, 1], "{at}: {v}");
                assert_eq!(v["trace"][1]["action"], "First", "{at}: {v}");
            }
        }
    }
}

/// Which interpreter run must supply a default check's answer
#[derive(Clone, Copy)]
enum Supplier {
    /// The probe or the check's own run, whichever the default race gives
    Either,
    /// Tier 0's probe, whether it ends before or after the compiler declines the spec
    Probe,
    /// The check's own run, after the probe stopped at its limit
    OwnRun,
    /// The compiled search, which runs without a probe at a width given by hand
    Compiled,
}

/// [`SPEC`] beside a function of 1,200 entries that all vary over 31 bits, 601 words where a state
/// holds 512. TLC 2026.11.28 gives the same answer as for `SPEC`
fn past_layouts() -> String {
    SPEC.replace("MODULE UnresolvedLevel", "MODULE PastLayouts")
        .replace(
            "VARIABLES s, pc",
            "VARIABLES s, pc, w\nWide(n) == [i \\in 1..1200 |-> n * 1000000000 + i]",
        )
        .replace("/\\ pc = 0\nGrow", "/\\ pc = 0 /\\ w = Wide(0)\nGrow")
        .replace("UNCHANGED pc", "UNCHANGED pc /\\ w' = Wide(1)")
        .replace("UNCHANGED s", "UNCHANGED s /\\ w' = Wide(1)")
}

/// No layout holds the state of [`past_layouts`]. Both a cold check and a check promoted past the
/// tier limit must report Grow, never Mark, and so must a check of [`SPEC`] kept from widening,
/// or one given the room by hand
#[test]
fn the_default_backend_reaches_tlcs_violation_past_the_overflow() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let past = write_spec(dir.path(), "PastLayouts", &past_layouts(), CFG);
    let held = write_spec(dir.path(), "UnresolvedLevel", SPEC, CFG);
    let base = ["check", arg(&past.0), arg(&past.1), "--cpu", "--json"];
    let jit = run(&[&base[..], &["--cpu-backend", "jit"]].concat());
    assert_eq!(jit.status.code(), Some(1), "{}", json(&jit));
    assert_eq!(json(&jit)["error"]["reason"], "unsupported");
    let promote = &[("WARPSPEC_TIER0_MAX_STATES", "0")][..];
    // a time limit the probe never reaches, so only it can supply the answer
    let ample_time = &[("WARPSPEC_TIER0_MAX_MS", "30000")][..];
    for (at, (tla, cfg), extra, env, supplier) in [
        (
            "default cold race",
            &past,
            &["--no-cache"][..],
            &[][..],
            Supplier::Either,
        ),
        ("cold", &past, &["--no-cache"], ample_time, Supplier::Probe),
        (
            "promoted",
            &past,
            &["--no-cache"],
            promote,
            Supplier::OwnRun,
        ),
        (
            "promoted at a width too small",
            &held,
            &["--no-cache", "--no-auto-widen"],
            promote,
            Supplier::OwnRun,
        ),
        (
            "promoted without widening",
            &held,
            &["--no-cache", "--no-auto-widen", "--seq-words", "16"],
            promote,
            Supplier::Compiled,
        ),
        ("default cached race", &past, &[], &[], Supplier::Either),
        ("cached selection", &past, &[], ample_time, Supplier::Probe),
    ] {
        let base = ["check", arg(tla), arg(cfg), "--cpu", "--json"];
        let out = tier0(&[&base[..], extra].concat())
            .envs(env.iter().copied())
            .output()
            .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{at}: {v}");
        let engine = match supplier {
            Supplier::Either | Supplier::Probe | Supplier::OwnRun => "interp",
            Supplier::Compiled => "jit",
        };
        assert_eq!(v["cpu_backend"], engine, "{at}: {v}");
        let took = (
            v["speculative"].as_str(),
            v["tier0"]["outcome"].as_str(),
            v["tier0"]["fallback_kind"].as_str(),
        );
        let finished_first = (Some("tier0"), Some("checked"), None);
        let declined_first = (Some("tier0"), Some("fallback"), Some("declined"));
        let own_run = (None, Some("fallback"), Some("declined"));
        let expected = match supplier {
            Supplier::Either => &[finished_first, declined_first, own_run][..],
            Supplier::Probe => &[finished_first, declined_first],
            Supplier::OwnRun => &[own_run],
            Supplier::Compiled => &[(None, None, None)],
        };
        assert!(expected.contains(&took), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "A", "{at}: {v}");
        let trace: Vec<(usize, &Value)> = v["trace"]
            .as_array()
            .expect("a trace")
            .iter()
            .map(|s| {
                (
                    s["vars"]["s"].as_array().map_or(0, Vec::len),
                    &s["vars"]["pc"],
                )
            })
            .collect();
        assert_eq!(trace, [(101, &0.into()), (102, &0.into())], "{at}: {v}");
        assert_eq!(v["auto_widen"], Value::Null, "{at}: {v}");
        assert_eq!(crate::harness::continued_counts(&v), (1, 2, 1), "{at}: {v}");
        assert_eq!(v["trace"][1]["action"], "Grow", "{at}: {v}");
        for step in v["trace"].as_array().unwrap() {
            assert!(
                step["vars"]["s"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .all(|x| x == 1023),
                "{at}: {v}"
            );
        }
        let notes = v["notes"].to_string();
        assert!(!notes.contains("B failed in a level"), "{at}: {v}");
    }
}
