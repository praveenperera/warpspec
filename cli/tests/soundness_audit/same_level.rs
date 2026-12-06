//! An overflow beside a violation: a successor that left the encoding in the level where an
//! invariant failed may fail an invariant TLC checks first. When no wider layout holds that
//! successor, the check once reported the narrow run's invariant and trace, which need not
//! be TLC's; it now stops on the overflow, whatever kept the check from widening, and the
//! default backend hands that overflow to tier 0, which reaches TLC's violation

use serde_json::Value;

use crate::harness::{AUTO_COLD, json, run, tier0};
use crate::support::{BACKENDS, arg, write_spec};

/// Grow appends a 102nd 10-bit element, 1,027 bits past the 16-word carrier, and breaks A;
/// Mark fits and breaks B. TLC reports A with Grow's trace (exit 12), which no layout lets
/// warpspec reach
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
fn an_overflow_no_layout_holds_beside_a_violation_stops_the_check() {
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
            assert_eq!(out.status.code(), Some(75), "{at}: {v}");
            assert_eq!(v["error"]["kind"], "encoding_overflow", "{at}: {v}");
            assert_eq!(v["error"]["cause"]["kind"], "same_level", "{at}: {v}");
            assert_eq!(v["violation"], Value::Null, "{at}: {v}");
            assert_eq!(v["trace"], Value::Null, "{at}: {v}");
            if i == 1 {
                assert_eq!(v["auto_widen"], Value::Null, "{at}: {v}");
            } else {
                // every flag widened to its limit without holding Grow's successor
                assert!(
                    v["auto_widen"]["refused"]
                        .as_str()
                        .is_some_and(|r| r.contains("already")),
                    "{at}: {v}"
                );
            }
        }
    }
}

/// One check on the default backend: its extra flags and environment, the tier-0 outcome it
/// reports and whether it widened
struct DefaultRun<'a> {
    at: &'a str,
    extra: &'a [&'a str],
    env: &'a [(&'a str, &'a str)],
    tier0: &'a str,
    widened: bool,
}

/// The default backend's tier 0 reaches the violation no layout lets the compiled check
/// reach: cold, after a promotion past its limit, and warm, where the compiled check widens
/// to every limit and hands the overflow on, with no note of the narrow run's B
#[test]
fn the_default_backend_reaches_tlcs_violation_past_the_overflow() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(dir.path(), "UnresolvedLevel", SPEC, CFG);
    let base = ["check", arg(&tla), arg(&cfg), "--cpu", "--json"];
    // the JIT's run caches the model, so the last check is warm
    let jit = run(&[&base[..], &["--cpu-backend", "jit"]].concat());
    assert_eq!(jit.status.code(), Some(75), "{}", json(&jit));
    let promote = [("WARPSPEC_TIER0_MAX_STATES", "0")];
    let runs = [
        DefaultRun {
            at: "cold",
            extra: &["--no-cache"],
            env: &[],
            tier0: "checked",
            widened: false,
        },
        DefaultRun {
            at: "promoted",
            extra: &["--no-cache"],
            env: &promote,
            tier0: "fallback",
            widened: true,
        },
        DefaultRun {
            at: "promoted without widening",
            extra: &["--no-cache", "--no-auto-widen"],
            env: &promote,
            tier0: "fallback",
            widened: false,
        },
        DefaultRun {
            at: "warm",
            extra: &[],
            env: &[],
            tier0: "fallback",
            widened: true,
        },
    ];
    for DefaultRun {
        at,
        extra,
        env,
        tier0: how,
        widened,
    } in runs
    {
        let out = tier0(&[&base[..], extra].concat())
            .envs(env.iter().copied())
            .output()
            .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{at}: {v}");
        assert_eq!(v["tier0"]["outcome"], how, "{at}: {v}");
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
        let steps = v["auto_widen"]["steps"].as_array().map_or(0, Vec::len);
        assert_eq!(steps > 0, widened, "{at}: {v}");
        let notes = v["notes"].to_string();
        assert!(!notes.contains("B failed in a level"), "{at}: {v}");
    }
}
