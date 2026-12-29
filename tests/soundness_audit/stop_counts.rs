//! The totals TLC prints where a search stops: the states generated, found and left on the
//! queue up to the failing event and the depth searched, not those of the level it stopped in
//! as it started. A composition's intermediate states count as generated, a new state that
//! fails an invariant counts as found but never queued, and a successor whose evaluation
//! raises TLC's error is never generated. The search reports them in memory, in the compact
//! set and spilled, and beside a liveness pass, in `check --json` and as `warpspec tlc`

use std::path::Path;
use std::process::Command;

use serde_json::{Value, json};

use crate::evaluation_order::{Decline as CompiledDecline, assert_declined};
use crate::gen_error_class::{Answer, Decline, EVERY_BACKEND, forced};
use crate::harness::{SelectCpu, cache_dir, json, run, stdout};
use crate::support::{BACKENDS, arg, write_spec};

/// A spec, its cfg's checks, and TLC 2.19's answer with one worker (`-Dtlc2.tool.impl.Tool.
/// cdot=true` for `\cdot`): exit code, (generated, distinct, queue, depth) and the trace's x
struct Case {
    name: &'static str,
    next: &'static str,
    init: &'static str,
    checks: &'static str,
    decline: Option<CompiledDecline>,
    exit: i32,
    totals: (u64, u64, u64, u64),
    trace: &'static [i64],
}

const CASES: [Case; 6] = [
    // A's states 1 and 2 are generated in the composition; B takes x = 2 to 5, which fails
    Case {
        name: "CdotRestGuard",
        decline: Some(CompiledDecline::Generation("an unsupported action entry")),
        init: "x = 0",
        next: r"IF x = 0 THEN ((x' \in 1..2) \cdot (x' = x + 3)) /\ x' # 1 ELSE UNCHANGED x",
        checks: "INVARIANT Inv\n",
        exit: 12,
        totals: (3, 2, 0, 2),
        trace: &[0, 5],
    },
    // C's x = 3 fails after the composition's x = 4 is found and queued
    Case {
        name: "CdotOrTail",
        decline: Some(CompiledDecline::Runner(
            "unsupported construct in compiled model",
        )),
        init: "x = 0",
        next: r"IF x = 0 THEN (((x' = 1 \/ x' = 2) \cdot (x' = x + 2)) \/ x' = 3) /\ x' # 1 ELSE UNCHANGED x",
        checks: "INVARIANT Inv\n",
        exit: 12,
        totals: (4, 3, 1, 2),
        trace: &[0, 3],
    },
    // x = 4 is found and queued before x = 5 fails
    Case {
        name: "PlainTwo",
        decline: None,
        init: "x = 0",
        next: r"IF x = 0 THEN x' \in {4, 6} ELSE UNCHANGED x",
        checks: "INVARIANT InvSix\n",
        exit: 12,
        totals: (3, 3, 1, 2),
        trace: &[0, 6],
    },
    // TLC applies the rest to A's step too, which it refuses, so x = 0 deadlocks
    Case {
        name: "CdotDeadlock",
        decline: Some(CompiledDecline::Generation("an unsupported action entry")),
        init: "x = 0",
        next: r"IF x = 0 THEN ((x' = 1 \/ x' = 1) \cdot (x' = x + 2)) /\ x' # 1 ELSE UNCHANGED x",
        checks: "INVARIANT Inv\n",
        exit: 11,
        totals: (1, 1, 0, 1),
        trace: &[0],
    },
    // x' # 1 reads x' before anything gives it a value: TLC's error, with nothing generated
    Case {
        name: "CdotEvalError",
        decline: None,
        init: "x = 0",
        next: r"IF x = 0 THEN x' # 1 /\ ((x' = 1 \/ x' = 2) \cdot (x' = x + 2)) ELSE UNCHANGED x",
        checks: "INVARIANT Inv\n",
        exit: 75,
        totals: (1, 1, 0, 1),
        trace: &[0],
    },
    // the failure is two levels down, past the levels a compact or spilled search keeps
    Case {
        name: "StopChain",
        decline: None,
        init: r"x \in {0, 1}",
        next: r"x < 9 /\ x' \in {x + 1, x + 2}",
        checks: "INVARIANT InvFour\n",
        exit: 12,
        totals: (8, 5, 1, 3),
        trace: &[0, 2, 4],
    },
];

fn spec(c: &Case, property: bool) -> (String, String) {
    let name = format!("{}{}", c.name, if property { "Live" } else { "" });
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nInit == {}\nNext == {}\nInv == x # 3 /\\ x # 5\nInvSix == x # 6\nInvFour == x # 4\nEv == <>(x > 100)\n====\n",
        c.init, c.next
    );
    (name, tla)
}

fn cfg(c: &Case, property: bool) -> String {
    format!(
        "INIT Init\nNEXT Next\n{}{}",
        c.checks,
        if property { "PROPERTY Ev\n" } else { "" }
    )
}

/// The x of each state of the report's trace
fn trace(v: &Value) -> Vec<Value> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| s["vars"]["x"].clone())
        .collect()
}

/// TLC's totals, where `check --json` reports where the search stopped
fn stopped(v: &Value) -> (u64, u64, u64, u64) {
    let s = crate::harness::closing(v);
    let n = |k: &str| {
        s[k].as_u64()
            .unwrap_or_else(|| panic!("stopped_bfs.{k}: {v}"))
    };
    (n("generated"), n("distinct"), n("queue"), n("depth"))
}

/// TLC's totals for each case, on both CPU backends, in memory, in the compact set and
/// spilled, and with a liveness PROPERTY beside the invariants in memory and spilled
#[test]
fn a_stopped_search_reports_tlcs_totals_at_the_failure() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let safety: &[&[&str]] = &[
        &[],
        &["--compact", "64"],
        &["--compact", "64", "--spill", spill, "--spill-ram", "0"],
    ];
    let liveness: &[&[&str]] = &[&[], &["--spill", spill, "--spill-ram", "0"]];
    for b in EVERY_BACKEND {
        for c in &CASES {
            for (property, modes) in [(false, safety), (true, liveness)] {
                let (name, tla) = spec(c, property);
                let (p, f) = write_spec(dir.path(), &name, &tla, &cfg(c, property));
                for extra in modes {
                    if b == "interp" && !extra.is_empty() {
                        continue;
                    }
                    let mut args = vec![
                        "check",
                        arg(&p),
                        arg(&f),
                        "--cpu",
                        "--threads",
                        "1",
                        "--cpu-backend",
                        b,
                        "--json",
                    ];
                    args.extend(*extra);
                    let out = run(&args);
                    let v = json(&out);
                    let at = format!("{name} {b} {extra:?}: {v}");
                    if let Some(why) = c.decline
                        && (forced(b) || !extra.is_empty())
                    {
                        assert_declined(&at, out.status.code(), &v, why);
                        continue;
                    }
                    assert_eq!(out.status.code(), Some(c.exit), "{at}");
                    assert_eq!(stopped(&v), c.totals, "{at}");
                    let want: Vec<Value> = c.trace.iter().map(|x| json!(x)).collect();
                    assert_eq!(trace(&v), want, "{at}");
                }
            }
        }
    }
}

/// `warpspec tlc` on `name` in `dir`, on `backend`
fn tlc(dir: &Path, name: &str, backend: &str) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(["tlc", "-workers", "1", name])
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .cpu_backend_env(backend)
        .env("WARPSPEC_NO_GPU", "1")
        .current_dir(dir)
        .output()
        .expect("run warpspec tlc")
}

/// `warpspec tlc -tool` on `name` in `dir`, on `backend`
fn tlc_tool(dir: &Path, name: &str, backend: &str) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(["tlc", "-tool", "-workers", "1", name])
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .cpu_backend_env(backend)
        .env("WARPSPEC_NO_GPU", "1")
        .current_dir(dir)
        .output()
        .expect("run warpspec tlc -tool")
}

/// `warpspec tlc` closes with TLC's totals and depth at the failure on both CPU backends
#[test]
fn tlc_closes_a_stopped_search_with_its_totals_at_the_failure() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        for c in &CASES {
            let (name, tla) = spec(c, false);
            write_spec(dir.path(), &name, &tla, &cfg(c, false));
            let out = tlc(dir.path(), &name, b);
            let text = stdout(&out);
            let at = format!("{name} {b}: {text}");
            assert_eq!(out.status.code(), Some(c.exit), "{at}");
            let (generated, distinct, queue, depth) = c.totals;
            assert!(
                text.contains(&format!("{generated} states generated, {distinct} distinct states found, {queue} states left on queue.")),
                "{at}"
            );
            assert!(
                text.contains(&format!(
                    "The depth of the complete state graph search is {depth}."
                )),
                "{at}"
            );
        }
    }
}

/// `StopKindOrder`: level 2 has x = 1 -> 3 failing `Inv` before x = 2 deadlocks.
/// `StopInvariantOrder`: x = 1 fails `Inv2` before x = 2 fails `Inv1`.
/// `StopDeadlockQueue`: x = 1 -> 3 is valid, then x = 2 deadlocks with x = 3 queued.
/// `InitInvOrder`: initial state x = 1 fails `Inv2` before x = 2 fails `Inv1`.
/// All four must match TLC's verdict, violated invariant, trace and totals across exact,
/// `--compact` and `--spill`, and on both JIT and rustc
#[test]
fn safety_stop_selects_tlcs_first_failure_and_counts_in_all_storage_modes() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let safety_modes: &[&[&str]] = &[
        &[],
        &["--compact", "64"],
        &["--compact", "64", "--spill", spill, "--spill-ram", "0"],
    ];

    // 1. StopKindOrder: TLC exits 12 on Inv, trace 0 -> 1 -> 3, (4, 4, 1, 3)
    let kind_tla = r"---- MODULE StopKindOrder ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == \/ /\ x = 0 /\ x' \in {1, 2}
        \/ /\ x = 1 /\ x' = 3
Inv == x # 3
====
";
    let (kind_p, kind_f) = write_spec(
        dir.path(),
        "StopKindOrder",
        kind_tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );

    // 2. StopInvariantOrder: TLC exits 12 on Inv2, trace 0 -> 1, (2, 2, 0, 2)
    let inv_tla = r"---- MODULE StopInvariantOrder ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' \in 1..3
Inv1 == x # 2
Inv2 == x # 1
====
";
    let (inv_p, inv_f) = write_spec(
        dir.path(),
        "StopInvariantOrder",
        inv_tla,
        "INIT Init\nNEXT Next\nINVARIANTS Inv1 Inv2\n",
    );

    // 3. StopDeadlockQueue: TLC exits 11 on deadlock, trace 0 -> 2, (4, 4, 1, 3)
    let dead_tla = r"---- MODULE StopDeadlockQueue ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == \/ /\ x = 0 /\ x' \in {1, 2}
        \/ /\ x = 1 /\ x' = 3
====
";
    let (dead_p, dead_f) = write_spec(
        dir.path(),
        "StopDeadlockQueue",
        dead_tla,
        "INIT Init\nNEXT Next\n",
    );

    // 4. InitInvOrder: TLC exits 12 on Inv2 at initial state x = 1
    let init_tla = r"---- MODULE InitInvOrder ----
EXTENDS Integers
VARIABLE x
Init == x \in 1..3
Next == UNCHANGED x
Inv1 == x # 2
Inv2 == x # 1
====
";
    let (init_p, init_f) = write_spec(
        dir.path(),
        "InitInvOrder",
        init_tla,
        "INIT Init\nNEXT Next\nINVARIANTS Inv1 Inv2\n",
    );

    for b in BACKENDS {
        for extra in safety_modes {
            let run_case = |p: &Path, f: &Path| {
                let mut args = vec![
                    "check",
                    arg(p),
                    arg(f),
                    "--cpu",
                    "--threads",
                    "1",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(*extra);
                let out = run(&args);
                (out.status.code(), json(&out))
            };

            let (code, v) = run_case(&kind_p, &kind_f);
            let at = format!("StopKindOrder {b} {extra:?}: {v}");
            assert_eq!(code, Some(12), "{at}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}");
            assert_eq!(trace(&v), [json!(0), json!(1), json!(3)], "{at}");
            assert_eq!(stopped(&v), (4, 4, 1, 3), "{at}");

            let (code, v) = run_case(&inv_p, &inv_f);
            let at = format!("StopInvariantOrder {b} {extra:?}: {v}");
            assert_eq!(code, Some(12), "{at}");
            assert_eq!(v["violation"]["property"], "Inv2", "{at}");
            assert_eq!(trace(&v), [json!(0), json!(1)], "{at}");
            assert_eq!(stopped(&v), (2, 2, 0, 2), "{at}");

            let (code, v) = run_case(&dead_p, &dead_f);
            let at = format!("StopDeadlockQueue {b} {extra:?}: {v}");
            assert_eq!(code, Some(11), "{at}");
            assert_eq!(v["result"], "deadlock", "{at}");
            assert_eq!(trace(&v), [json!(0), json!(2)], "{at}");
            assert_eq!(stopped(&v), (4, 4, 1, 3), "{at}");

            let (code, v) = run_case(&init_p, &init_f);
            let at = format!("InitInvOrder {b} {extra:?}: {v}");
            assert_eq!(code, Some(12), "{at}");
            assert_eq!(v["violation"]["property"], "Inv2", "{at}");
            assert_eq!(trace(&v), [json!(1)], "{at}");
        }
    }
}

/// `RepeatedAction`: Next emits 1, 1, 2 from x = 0 and `P == [][x' # 2]_x`. TLC exits 13 with
/// trace 0 -> 2 and totals (4, 3, 1, 2). Both JSON and `warpspec tlc -tool` must preserve
/// queue = 1 and depth = 2, in memory and with liveness spill, on both JIT and rustc
#[test]
fn repeated_action_preserves_stop_queue_and_depth_in_json_and_tlc_tool() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let tla = r"---- MODULE RepeatedAction ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == \/ x' = 1
        \/ x' = 1
        \/ x' = 2
P == [][x' # 2]_x
====
";
    let (p, f) = write_spec(
        dir.path(),
        "RepeatedAction",
        tla,
        "INIT Init\nNEXT Next\nPROPERTY P\n",
    );
    let liveness_modes: &[&[&str]] = &[&[], &["--spill", spill, "--spill-ram", "0"]];
    for b in BACKENDS {
        for extra in liveness_modes {
            let mut args = vec![
                "check",
                arg(&p),
                arg(&f),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                b,
                "--json",
            ];
            args.extend(*extra);
            let out = run(&args);
            let v = json(&out);
            let at = format!("RepeatedAction {b} {extra:?}: {v}");
            assert_eq!(out.status.code(), Some(13), "{at}");
            assert_eq!(v["violation"]["kind"], "action", "{at}");
            assert_eq!(v["violation"]["property"], "P", "{at}");
            assert_eq!(trace(&v), [json!(0), json!(2)], "{at}");
            assert_eq!(crate::harness::closing(&v)["generated"], 4, "{at}");
            assert_eq!(crate::harness::closing(&v)["distinct"], 3, "{at}");
            assert_eq!(crate::harness::closing(&v)["depth"], 2, "{at}");
            assert_eq!(stopped(&v), (4, 3, 1, 2), "{at}");
        }

        let out = tlc_tool(dir.path(), "RepeatedAction", b);
        let text = stdout(&out);
        let at = format!("RepeatedAction tlc -tool {b}: {text}");
        assert_eq!(out.status.code(), Some(13), "{at}");
        assert!(
            text.contains("4 states generated, 3 distinct states found, 1 states left on queue."),
            "{at}"
        );
        assert!(
            text.contains("The depth of the complete state graph search is 2."),
            "{at}"
        );
    }
}

/// `AtomInitProgress`: starts with 1 initial state, generates it twice, then raises a liveness
/// atom error during expansion. TLC reports 1 generated initial state with tool code 2190, not
/// 3 with code 2191, and closes with (3, 1, 0, 1)
#[test]
fn expansion_atom_error_preserves_init_progress_counts() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let tla = r"---- MODULE AtomInitProgress ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == (x' = x) \/ (x' = x)
F == 1 \div (x - x) = 0
P == []<> F
====
";
    let (p, f) = write_spec(
        dir.path(),
        "AtomInitProgress",
        tla,
        "INIT Init\nNEXT Next\nPROPERTY P\n",
    );
    let liveness_modes: &[&[&str]] = &[&[], &["--spill", spill, "--spill-ram", "0"]];
    for b in BACKENDS {
        for extra in liveness_modes {
            let mut args = vec![
                "check",
                arg(&p),
                arg(&f),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                b,
                "--json",
            ];
            args.extend(*extra);
            let out = run(&args);
            let v = json(&out);
            let at = format!("AtomInitProgress {b} {extra:?}: {v}");
            assert_eq!(out.status.code(), Some(255), "{at}");
            assert_eq!(v["result"], "error", "{at}");
            assert_eq!(stopped(&v), (3, 1, 0, 1), "{at}");
            assert_eq!(crate::support::stop_totals(&v)["init"], 1, "{at}");
            assert_eq!(crate::support::stop_totals(&v)["init_generated"], 1, "{at}");
        }

        let out = tlc_tool(dir.path(), "AtomInitProgress", b);
        let text = stdout(&out);
        let at = format!("AtomInitProgress tlc -tool {b}: {text}");
        assert!(
            text.contains("@!@!@STARTMSG 2190:0 @!@!@")
                && text.contains("Finished computing initial states: 1 distinct state generated"),
            "{at}"
        );
        assert!(!text.contains("@!@!@STARTMSG 2191:0 @!@!@"), "{at}");
        assert!(
            text.contains("3 states generated, 1 distinct states found, 0 states left on queue."),
            "{at}"
        );
        assert!(
            text.contains("The depth of the complete state graph search is 1."),
            "{at}"
        );
    }
}

/// A spec, its cfg, the storage modes it runs under, TLC's totals and the trace's x
type Ordered<'a> = (
    &'a str,
    &'a Path,
    &'a Path,
    &'a [&'a [&'a str]],
    (u64, u64, u64, u64),
    &'a [i64],
);

/// A search in TLC's order, as a model with TLC's runtime operators runs, stops with TLC's
/// totals at the failure, not those of the level as it started. `LiveFirst` prints in the
/// disjunct after the one whose new x = 2 fails Inv, so TLC stops before it prints, with
/// (3, 3, 1, 2) and trace 0 -> 2, with its liveness PROPERTY or without it (`SafeFirst`).
/// `CdotConstraintLevel`'s ACTION_CONSTRAINT reads `TLCGet("level")'`, and its x = 2 fails
/// Inv two levels down, (3, 3, 0, 3) and trace 0 -> 1 -> 2. In memory, in the compact set and
/// spilled, with and without a trace; a model that prints refuses the compact set and the
/// spill tier on one worker, which check a level's successors out of TLC's order.
/// The action boundary excludes the later print from both recovery walks
#[test]
fn an_ordered_search_reports_tlcs_totals_at_the_failure() {
    let regress = crate::harness::repo().join("specs/regress");
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let spill = arg(&spill);
    let live_first = std::fs::read_to_string(regress.join("LiveFirst.tla")).expect("LiveFirst");
    let safe_first = live_first.replace("MODULE LiveFirst", "MODULE SafeFirst");
    let (safe_p, safe_f) = write_spec(
        dir.path(),
        "SafeFirst",
        &safe_first,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let safety: &[&[&str]] = &[
        &[],
        &["--no-trace"],
        &["--compact", "64"],
        &["--compact", "64", "--no-trace"],
        &["--compact", "64", "--spill", spill, "--spill-ram", "0"],
    ];
    // SafeFirst prints, so the compact set and the spill tier refuse it
    let in_order: &[&[&str]] = &[&[], &["--no-trace"]];
    let liveness: &[&[&str]] = &[
        &[],
        &["--no-trace"],
        &["--spill", spill, "--spill-ram", "0"],
        &["--spill", spill, "--spill-ram", "0", "--no-trace"],
    ];
    let level = regress.join("CdotConstraintLevel.tla");
    let level_cfg = regress.join("CdotConstraintLevel.cfg");
    let live_p = regress.join("LiveFirst.tla");
    let live_f = regress.join("LiveFirst.cfg");
    let cases: [Ordered; 3] = [
        (
            "LiveFirst",
            &live_p,
            &live_f,
            liveness,
            (3, 3, 1, 2),
            &[0, 2],
        ),
        (
            "SafeFirst",
            &safe_p,
            &safe_f,
            in_order,
            (3, 3, 1, 2),
            &[0, 2],
        ),
        (
            "CdotConstraintLevel",
            &level,
            &level_cfg,
            safety,
            (3, 3, 0, 3),
            &[0, 1, 2],
        ),
    ];
    for b in EVERY_BACKEND {
        for (name, p, f, modes, totals, xs) in cases {
            for extra in modes {
                let storage = extra.contains(&"--spill") || extra.contains(&"--compact");
                if b == "interp" && storage {
                    continue;
                }
                let _ = std::fs::remove_dir_all(spill);
                let mut args = vec![
                    "check",
                    arg(p),
                    arg(f),
                    "--cpu",
                    "--threads",
                    "1",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(*extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{name} {b} {extra:?}: {v}");
                if forced(b) || storage {
                    let why = if name == "CdotConstraintLevel" {
                        CompiledDecline::Generation("an action-level or temporal form as a value")
                    } else {
                        CompiledDecline::Effects
                    };
                    assert_declined(&at, out.status.code(), &v, why);
                    continue;
                }
                assert_eq!(out.status.code(), Some(12), "{at}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}");
                assert_eq!(stopped(&v), totals, "{at}");
                if !extra.contains(&"--no-trace") {
                    let want: Vec<Value> = xs.iter().map(|x| json!(x)).collect();
                    assert_eq!(trace(&v), want, "{at}");
                }
                // TLC stops before the disjunct after the failing one prints
                assert_eq!(v["prints"], json!([]), "{at}");
            }
        }
        if b == "interp" {
            continue;
        }
        for extra in &safety[2..] {
            let _ = std::fs::remove_dir_all(spill);
            let mut args = vec![
                "check",
                arg(&safe_p),
                arg(&safe_f),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                b,
                "--json",
            ];
            args.extend(*extra);
            let out = run(&args);
            let v = json(&out);
            let at = format!("SafeFirst {b} {extra:?}: {v}");
            assert_declined(&at, out.status.code(), &v, CompiledDecline::Effects);
        }
    }
}

/// `Next` reads register 0, which `Init` sets to 0, and writes 1 before it assigns x', so the
/// branch it takes differs from the one a recount with the written register would take.
/// `StopAfterWrite0` leaves y' unassigned: TLC's incomplete successor, counted as generated,
/// (2, 1, 0, 1). `StopAfterWrite8` divides by zero: never generated, (1, 1, 0, 1). The JIT
/// once recounted with the register as the failing step left it, so took the ELSE branch and
/// got each the other's count
#[test]
fn a_register_writing_step_recounts_the_branch_it_took() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        (
            "StopAfterWrite0",
            r"TLCSet(0, 1) /\ (x' = 1)",
            "UNCHANGED <<x, y>>",
            "incomplete_successor",
            75,
            (2, 1, 0, 1),
            // TLC rebuilds the second state after the register changed, and fails to show it
            &["x = 0, y = 0", "x = 1, y = null"][..],
        ),
        (
            "StopAfterWrite8",
            r"TLCSet(0, 1) /\ (x' = 1 \div y /\ y' = y)",
            "x' = 0",
            "next_evaluation",
            255,
            (1, 1, 0, 1),
            &["x = 0, y = 0"],
        ),
    ];
    for b in EVERY_BACKEND {
        for (name, then, other, kind, exit, totals, trace) in cases {
            let tla = format!(
                "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLES x, y\n\
                 Init == x = 0 /\\ y = 0 /\\ TLCSet(0, 0)\n\
                 Next == IF TLCGet(0) = 0 THEN {then} ELSE {other}\n====\n"
            );
            let (p, f) = write_spec(dir.path(), name, &tla, "INIT Init\nNEXT Next\n");
            let out = run(&[
                "check",
                arg(&p),
                arg(&f),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                b,
                "--json",
            ]);
            let v = json(&out);
            let at = format!("{name} {b}: {v}");
            if forced(b) {
                Decline::Effects.assert(&at, out.status.code(), &v);
                continue;
            }
            let (generated, distinct, _, depth) = totals;
            let answer = Answer::new(exit, (distinct, generated, depth)).trace(trace);
            answer.assert(&at, out.status.code(), &v);
            // TLC 2.19 exits 255 on StopAfterWrite8's division by zero, which the Integers
            // module raises
            assert_eq!(out.status.code(), Some(exit), "{at}");
            assert_eq!(v["error"]["kind"], kind, "{at}");
            assert_eq!(stopped(&v), totals, "{at}");
            assert_eq!(v["trace"][0]["vars"], json!({"x": 0, "y": 0}), "{at}");
        }
    }
}

/// `InitOrNext4`: the CONSTRAINT prunes x = 0, then x = 1 raises the invariant's Assert, so
/// no initial state is kept. TLC exits 75 with (2, 0, 0, 1), which the in-memory search once
/// dropped, in `check --json` and as `warpspec tlc -tool`'s closing message 2199
#[test]
fn an_init_stop_with_no_state_kept_reports_tlcs_totals() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = r#"---- MODULE InitOrNext4 ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in 0..3
Next == x' \in 0..3
I == Assert(x # 1, "check")
C == x > 1
====
"#;
    let (p, f) = write_spec(
        dir.path(),
        "InitOrNext4",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT I\nCONSTRAINT C\n",
    );
    for b in BACKENDS {
        let out = run(&[
            "check",
            arg(&p),
            arg(&f),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            b,
            "--json",
        ]);
        let v = json(&out);
        let at = format!("InitOrNext4 {b}: {v}");
        assert_eq!(out.status.code(), Some(75), "{at}");
        assert_eq!(v["error"]["kind"], "evaluation", "{at}");
        assert_eq!(stopped(&v), (2, 0, 0, 1), "{at}");

        let out = tlc_tool(dir.path(), "InitOrNext4", b);
        let text = stdout(&out);
        let at = format!("InitOrNext4 tlc -tool {b}: {text}");
        assert_eq!(out.status.code(), Some(75), "{at}");
        assert!(
            text.contains(
                "@!@!@STARTMSG 2199:0 @!@!@\n2 states generated, 0 distinct states found, 0 states left on queue."
            ),
            "{at}"
        );
        assert!(
            text.contains("The depth of the complete state graph search is 1."),
            "{at}"
        );
    }
}

/// Wide levels can finish before a helper wakes. A single path never
/// shares work, even with the same pool size
#[test]
fn worker_counts_measure_shared_batches_not_requested_threads() {
    let dir = tempfile::tempdir().unwrap();
    for (name, body, expected) in [
        (
            "Wide",
            r"VARIABLES x, y, z
Init == x \in 0..31 /\ y \in 0..31 /\ z = 0
Next == x' \in 0..31 /\ y' = y /\ z' = (z + 1) % 5",
            (5120, 164864, 5),
        ),
        (
            "Narrow",
            "VARIABLE x\nInit == x = 0\nNext == x' = 1 - x",
            (2, 3, 2),
        ),
    ] {
        let tla = format!("---- MODULE {name} ----\nEXTENDS Naturals\n{body}\n====\n");
        let (spec, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ["interp", "jit", "rustc"] {
            for threads in ["1", "4"] {
                let out = run(&[
                    "check",
                    arg(&spec),
                    arg(&cfg),
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--threads",
                    threads,
                    "--json",
                ]);
                let v = json(&out);
                assert_eq!(out.status.code(), Some(0), "{v}");
                assert_eq!(v["cpu_backend"], backend, "{v}");
                assert_eq!(crate::harness::counts(&v), expected, "{v}");
                let ran = v["workers_ran"].as_u64().expect("measured workers");
                let batches = v["parallel_batches"].as_u64().expect("measured batches");
                if name == "Wide" && threads == "4" {
                    assert!((1..=4).contains(&ran), "{v}");
                    assert_eq!(ran == 1, batches == 0, "{v}");
                } else {
                    assert_eq!((ran, batches), (1, 0), "{v}");
                }
            }
        }
    }
}
