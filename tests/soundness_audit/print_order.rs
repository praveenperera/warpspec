//! A model that prints but writes no TLC register checks each successor's invariants in the
//! order TLC does, even where the default table fills and grows in the middle of a state's
//! successors, so PrintT output and the first violation match TLC's one worker

use std::path::Path;

use serde_json::{Value, json as value};

use crate::evaluation_order::{Answer, Decline, assert_answer, assert_declined, forces_compiled};
use crate::gen_error_class::EVERY_BACKEND;
use crate::harness::{AUTO_COLD, counts, json, run, stdout};
use crate::support::{BACKENDS, arg, write_spec};

/// 2000 initial states fanning to 8000 more, far past the 4096 slots the default table
/// starts with
fn spec(name: &str, fan: &str, inv: &str) -> String {
    format!(
        "---- MODULE {name} ----
EXTENDS Naturals, TLC
VARIABLES x, y
TypeOK == x \\in 1..2000 /\\ y \\in 0..4
Init == x \\in 1..2000 /\\ y = 0
Fan == y = 0 /\\ PrintT(<<\"fan\", x>>){fan} /\\ y' \\in 1..4 /\\ UNCHANGED x
Stay == y # 0 /\\ UNCHANGED <<x, y>>
Next == Fan \\/ Stay
Inv == PrintT(<<\"inv\", x, y>>){inv}
====
"
    )
}

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANTS TypeOK Inv\n";

/// TLC's prints on one worker: each initial state's invariant, then for each initial state
/// its Fan print followed by the invariants of its four successors
fn tlc_prints() -> Vec<String> {
    let mut out: Vec<String> = (1..=2000).map(|x| format!("<<\"inv\", {x}, 0>>")).collect();
    for x in 1..=2000 {
        out.push(format!("<<\"fan\", {x}>>"));
        out.extend((1..=4).map(|y| format!("<<\"inv\", {x}, {y}>>")));
    }
    out
}

/// The exit code and report of checking `tla` on one worker on `backend` with `extra` flags
fn check(dir: &Path, name: &str, tla: &str, backend: &str, extra: &[&str]) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, name, tla, CFG);
    let mut args = vec![
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    (out.status.code(), json(&out))
}

fn prints(v: &Value) -> Vec<String> {
    v["prints"]
        .as_array()
        .unwrap_or_else(|| panic!("prints: {v}"))
        .iter()
        .map(|p| p.as_str().expect("a print").to_string())
        .collect()
}

/// TLC (2026.11.28, `-workers 1`): 10000 distinct states, 18000 generated, depth 2, and the
/// 12000 prints of `tlc_prints`, under the default growing table and a fixed one alike
#[test]
fn prints_keep_tlc_order_while_the_table_grows() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = spec("PrintLevel", "", "");
    let want = tlc_prints();
    for b in EVERY_BACKEND {
        for extra in [&[][..], &["--slots", "1048576"][..]] {
            let (code, v) = check(dir.path(), "PrintLevel", &tla, b, extra);
            if forces_compiled(b) {
                let at = format!("{b} {extra:?}");
                assert_declined(&at, code, &v, Decline::Effects);
                assert!(prints(&v).is_empty(), "{at}: {v}");
                continue;
            }
            assert_eq!(code, Some(0), "{b} {extra:?}: {v}");
            assert_eq!(counts(&v), (10000, 18000, 2), "{b} {extra:?}: {v}");
            assert!(v["trace"].is_null(), "{b} {extra:?}: {v}");
            let got = prints(&v);
            let first = got.iter().zip(&want).position(|(g, w)| g != w);
            assert_eq!(
                (got.len(), first),
                (want.len(), None),
                "{b} {extra:?}: first difference at {first:?}"
            );
        }
    }
}

/// TLC stops at the state x = 499, y = 3 with exit 12, 3995 distinct and generated states and
/// depth 2, having printed everything up to that
/// state's invariant and nothing of a later state: the Assert on x = 600 never runs. TLC
/// prints Fan of x = 499 twice more for the trace and counterexample walks
#[test]
fn a_violation_mid_growth_prints_nothing_after_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = spec(
        "PrintLevelStop",
        " /\\ Assert(x # 600, \"late error\")",
        " /\\ (x # 499 \\/ y # 3)",
    );
    let all = tlc_prints();
    let end = all
        .iter()
        .position(|p| p == "<<\"inv\", 499, 3>>")
        .expect("the violating state's print");
    let mut want = all[..=end].to_vec();
    want.extend([r#"<<"fan", 499>>"#; 2].map(str::to_owned));
    for b in EVERY_BACKEND {
        for extra in [&[][..], &["--slots", "1048576"][..]] {
            let (code, v) = check(dir.path(), "PrintLevelStop", &tla, b, extra);
            if forces_compiled(b) {
                let at = format!("{b} {extra:?}");
                assert_declined(&at, code, &v, Decline::Effects);
                assert!(prints(&v).is_empty(), "{at}: {v}");
                continue;
            }
            assert_eq!(code, Some(12), "{b} {extra:?}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{b} {extra:?}: {v}");
            assert_eq!(counts(&v), (3995, 3995, 2), "{b} {extra:?}: {v}");
            let trace: Vec<&Value> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {v}"))
                .iter()
                .map(|s| &s["tla"])
                .collect();
            let last = [
                value!({"x": "499", "y": "0"}),
                value!({"x": "499", "y": "3"}),
            ];
            assert_eq!(trace, [&last[0], &last[1]], "{b} {extra:?}: {v}");
            let got = prints(&v);
            let first = got.iter().zip(&want).position(|(g, w)| g != w);
            assert_eq!(
                (got.len(), first),
                (want.len(), None),
                "{b} {extra:?}: first difference at {first:?}"
            );
        }
    }
}

/// Asserts both compiled backends decline the model with no answer and no print: they are
/// granted no effects, and a table past its memory budget would check a chunk's successors
/// only after expanding its states
fn assert_compiled_declines(spec: &Path, conf: &Path, extra: &[&str]) {
    let extra: Vec<String> = extra.iter().map(|flag| flag.to_string()).collect();
    for b in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, v) = crate::support::check(spec, conf, b, &extra);
        assert_eq!(code, Some(1), "{b}: {v}");
        assert_eq!(v["result"], "stopped", "{b}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{b}: {v}");
        assert!(
            v["stats"].is_null() && v["trace"].is_null() && v["violation"].is_null(),
            "{b}: {v}"
        );
        assert!(prints(&v).is_empty(), "{b}: {v}");
    }
}

/// A run that must keep TLC's candidate order — a printing model, or one that writes TLC's
/// registers with TLCSet — is never searched where a full table or a spill would check a
/// chunk's successors after expanding its states, which could flip the first violation (`Late`
/// at x = 600, y = 1 instead of TLC's `Inv` at x = 499, y = 3)
#[test]
fn an_ordered_run_is_never_searched_out_of_order() {
    let dir = tempfile::tempdir().expect("temp dir");

    // a budget the model passes, with a directory the search could move to
    let spill = dir.path().join("spill");
    std::fs::create_dir_all(&spill).expect("spill dir");
    let assert_spills_nothing = |spec: &Path, conf: &Path, threads, bytes| {
        for budget in [
            &["--auto-ram", bytes, "--no-dense-bitmap"][..],
            &["--spill", arg(&spill), "--spill-ram", bytes],
        ] {
            assert_compiled_declines(spec, conf, &[&["--threads", threads], budget].concat());
        }
        assert_eq!(std::fs::read_dir(&spill).expect("spill dir").count(), 0);
    };

    // Late precedes Inv in cfg; TLC (-workers 1) hits Inv at x = 499, y = 3, while checking a
    // batch at a time would hit Late at x = 600, y = 1
    let (spec, conf) = write_spec(
        dir.path(),
        "SpillWrong",
        "---- MODULE SpillWrong ----
EXTENDS Naturals, TLC
VARIABLES x, y
TypeOK == x \\in 1..2000 /\\ y \\in 0..4
Init == x \\in 1..2000 /\\ y = 0
Fan == y = 0 /\\ PrintT(<<\"fan\", x>>) /\\ y' \\in 1..4 /\\ UNCHANGED x
Stay == y # 0 /\\ UNCHANGED <<x, y>>
Next == Fan \\/ Stay
Late == (x # 600 \\/ y # 1)
Inv == PrintT(<<\"inv\", x, y>>) /\\ (x # 499 \\/ y # 3)
====
",
        "INIT Init\nNEXT Next\nINVARIANTS TypeOK Late Inv\n",
    );
    assert_compiled_declines(&spec, &conf, &[]);
    assert_spills_nothing(&spec, &conf, "1", "98304");
    let (code, v) = crate::support::check(&spec, &conf, AUTO_COLD, &[]);
    assert_eq!(code, Some(12), "{v}");
    assert_eq!(v["violation"]["property"], "Inv", "{v}");
    assert_eq!(
        v["trace"][1]["vars"],
        serde_json::json!({"x": 499, "y": 3}),
        "{v}"
    );

    // one state's 1,024 successors, each generated after a register write
    let (spec, conf) = write_spec(
        dir.path(),
        "RegisterFanBudget",
        "---- MODULE RegisterFanBudget ----
EXTENDS Naturals, TLC
VARIABLE x
TypeOK == x \\in 0..1024
Init == x = 0 /\\ TLCSet(0, 0)
Fan == x = 0 /\\ TLCSet(0, x) /\\ x' \\in 1..1024
Stay == x > 0 /\\ UNCHANGED x
Next == Fan \\/ Stay
====
",
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
    );
    assert_compiled_declines(&spec, &conf, &[]);
    assert_spills_nothing(&spec, &conf, "2", "2048");
    let (code, v) = crate::support::check(&spec, &conf, AUTO_COLD, &[]);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(counts(&v), (1025, 2049, 2), "{v}");

    let (spec, conf) = write_spec(
        dir.path(),
        "PrintLevelBudget",
        &self::spec("PrintLevelBudget", "", ""),
        CFG,
    );
    assert_spills_nothing(&spec, &conf, "2", "98304");
}

/// An invariant that prints or writes TLC's registers on an initial state the CONSTRAINT
/// prunes (or on a kept initial state after a failing pruned one) cannot match both TLC's
/// stopping run (which stops at First and prints only `<<"later", 0>>`) and `-continue`
/// (which prints `0, 1, 2` in Init's order), so the generator refuses it instead of printing
/// out of order. A cold check answers from the interpreter, which runs both as TLC does
#[test]
fn a_pruned_initial_state_with_invariant_effects_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        // PrunedPrint: x = 1 pruned, fails First, Later prints on pruned x = 1
        (
            "PrunedPrint",
            "First == x # 1\nLater == PrintT(<<\"later\", x>>)\n",
        ),
        // Passing pruned state whose invariant still prints out of Init's order
        (
            "PrunedPrintPass",
            "First == TRUE\nLater == PrintT(<<\"later\", x>>)\n",
        ),
        // Pruned x = 1 fails without printing, while kept x = 2 after it prints in Later
        (
            "KeptPrintAfterPrunedFail",
            "First == x # 1\nLater == x = 1 \\/ PrintT(<<\"later\", x>>)\n",
        ),
    ];

    let cfg =
        "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANTS First Later\nCHECK_DEADLOCK FALSE\n";
    for (name, invs) in cases {
        let tla = format!(
            "---- MODULE {name} ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \\in 0..2
Next == UNCHANGED x
Small == x # 1
{invs}====
"
        );
        let (spec, conf) = write_spec(dir.path(), name, &tla, cfg);
        for b in EVERY_BACKEND {
            for extra in [&[][..], &["--continue"][..]] {
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&conf),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--threads",
                    "1",
                    "--json",
                ];
                args.extend_from_slice(extra);
                let out = run(&args);
                let v = json(&out);
                if !forces_compiled(b) {
                    // a cold check answers from the interpreter, which checks the initial states
                    // in Init's order, invariants and effects as TLC does, so its stopping run is
                    // TLC's (2026.11.28, -workers 1): the print on x = 0 and First on the pruned
                    // x = 1, or a pass printing each. Its `--continue` is TLC's `-continue`:
                    // each initial state's prints, except where First fails before Later on
                    // KeptPrintAfterPrunedFail's x = 1, with 5 generated, 2 distinct, depth 1,
                    // and exit 12 where an invariant failed, as `check --continue` reports it
                    let all: &[&str] =
                        &["<<\"later\", 0>>", "<<\"later\", 1>>", "<<\"later\", 2>>"];
                    let (exit, printed): (i32, &[&str]) = match (name, extra.is_empty()) {
                        ("PrunedPrintPass", _) => (0, all),
                        (_, true) => (12, &all[..1]),
                        ("KeptPrintAfterPrunedFail", false) => (12, &[all[0], all[2]]),
                        (_, false) => (12, all),
                    };
                    assert_eq!(out.status.code(), Some(exit), "{name} {b} {extra:?}: {v}");
                    assert_eq!(prints(&v), printed, "{name} {b} {extra:?}: {v}");
                    if exit == 0 || !extra.is_empty() {
                        assert_eq!(counts(&v), (2, 5, 1), "{name} {b} {extra:?}: {v}");
                    }
                    if exit != 0 {
                        assert_eq!(
                            v["violation"]["property"], "First",
                            "{name} {b} {extra:?}: {v}"
                        );
                    }
                    continue;
                }
                let why = if extra.is_empty() {
                    Decline::Effects
                } else {
                    Decline::Generation("continued checks with properties or runtime effects")
                };
                assert_declined(&format!("{name} {b} {extra:?}"), out.status.code(), &v, why);
            }
        }
    }
}

/// Two printing initial states that each Fan to one successor, whose invariants fail in
/// opposite orders: Early on (1, 1), Late on (2, 1)
const COMPACT_PRINT: &str = "---- MODULE CompactPrint ----
EXTENDS Naturals, TLC
VARIABLES x, y
TypeOK == x \\in 1..2 /\\ y \\in 0..1
Init == x \\in 1..2 /\\ y = 0
Fan == y = 0 /\\ PrintT(<<\"fan\", x>>) /\\ y' = 1 /\\ UNCHANGED x
Stay == y = 1 /\\ UNCHANGED <<x, y>>
Next == Fan \\/ Stay
Late == (x # 2 \\/ y # 1)
Early == PrintT(<<\"inv\", x, y>>) /\\ (x # 1 \\/ y # 1)
====
";

/// TLC (2026.11.28, `-workers 1`) stops on Early at (1, 1), the first successor it checks,
/// with exit 12, having printed the initial states' invariants and the first Fan. The compact
/// set and the spill tier check a level's successors once it is expanded, which would print
/// the second Fan first and stop on Late, so on one worker they refuse a printing model, on
/// request as at the memory budget
#[test]
fn explicit_compact_and_spill_refuse_a_printing_model_on_one_worker() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    std::fs::create_dir_all(&spill).expect("spill dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS TypeOK Late Early\nCHECK_DEADLOCK FALSE\n";
    // every invariant holds, and TLC gives 6 generated, 4 distinct, depth 2
    let ok = COMPACT_PRINT
        .replace("CompactPrint", "CompactPrintOK")
        .replace("Late == (x # 2 \\/ y # 1)\n", "")
        .replace("Early ==", "Inv ==")
        .replace(" /\\ (x # 1 \\/ y # 1)", "");
    let compact = ["--compact", "65536", "--slots", "65536"];
    let spilled = [
        "--compact",
        "65536",
        "--slots",
        "65536",
        "--spill",
        arg(&spill),
        "--spill-ram",
        "0",
    ];
    for b in EVERY_BACKEND {
        let (spec, conf) = write_spec(dir.path(), "CompactPrint", COMPACT_PRINT, cfg);
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--threads",
            "1",
            "--json",
        ]);
        let v = json(&out);
        if forces_compiled(b) {
            assert_declined(b, out.status.code(), &v, Decline::Effects);
            let (code, v) = check(dir.path(), "CompactPrintOK", &ok, b, &[]);
            assert_declined(b, code, &v, Decline::Effects);
        } else {
            assert_eq!(counts(&v), (3, 3, 2), "{b}: {v}");
            assert_eq!(out.status.code(), Some(12), "{b}: {v}");
            assert_eq!(v["violation"]["property"], "Early", "{b}: {v}");
            let trace: Vec<(i64, i64)> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {v}"))
                .iter()
                .map(|s| {
                    (
                        s["vars"]["x"].as_i64().expect("x"),
                        s["vars"]["y"].as_i64().expect("y"),
                    )
                })
                .collect();
            assert_eq!(trace, vec![(1, 0), (1, 1)], "{b}: {v}");
            assert_eq!(
                prints(&v),
                [
                    "<<\"inv\", 1, 0>>",
                    "<<\"inv\", 2, 0>>",
                    "<<\"fan\", 1>>",
                    "<<\"inv\", 1, 1>>",
                    "<<\"fan\", 1>>",
                    "<<\"fan\", 1>>"
                ],
                "{b}: {v}"
            );

            let (code, v) = check(dir.path(), "CompactPrintOK", &ok, b, &[]);
            assert_eq!(code, Some(0), "{b}: {v}");
            assert_eq!(counts(&v), (4, 6, 2), "{b}: {v}");
            assert_eq!(
                prints(&v),
                [
                    "<<\"inv\", 1, 0>>",
                    "<<\"inv\", 2, 0>>",
                    "<<\"fan\", 1>>",
                    "<<\"inv\", 1, 1>>",
                    "<<\"fan\", 2>>",
                    "<<\"inv\", 2, 1>>"
                ],
                "{b}: {v}"
            );
        }
        if b == "interp" {
            continue;
        }
        for (name, tla) in [
            ("CompactPrint", COMPACT_PRINT),
            ("CompactPrintOK", ok.as_str()),
        ] {
            let cfg = if name == "CompactPrint" { cfg } else { CFG };
            let (spec, conf) = write_spec(dir.path(), name, tla, cfg);
            for extra in [&compact[..], &spilled[..]] {
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&conf),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--threads",
                    "1",
                    "--json",
                ];
                args.extend_from_slice(extra);
                let out = run(&args);
                let (code, v) = (out.status.code(), json(&out));
                assert_declined(&format!("{name} {b} {extra:?}"), code, &v, Decline::Effects);
            }
        }
    }
}

/// A, the first branch of Next, leads to x = 1, which the CONSTRAINT prunes and which fails
/// Inv. TLC (2026.11.28, `-workers 1`) stops there with exit 12 and the trace x = 0, 1,
/// printing "A" in the search and both recovery walks, never the later "B"
#[test]
fn a_pruned_failure_stops_the_prints_of_later_actions() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE PrunedNextPrint ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
A == x = 0 /\\ PrintT(\"A\") /\\ x' = 1
B == x = 0 /\\ PrintT(\"B\") /\\ x' = 2
Stay == x # 0 /\\ UNCHANGED x
Next == A \\/ B \\/ Stay
Small == x # 1
Inv == x = 0
====
";
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let (spec, conf) = write_spec(dir.path(), "PrunedNextPrint", tla, cfg);
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--threads",
            "1",
            "--json",
        ]);
        let v = json(&out);
        if forces_compiled(b) {
            assert_declined(b, out.status.code(), &v, Decline::Effects);
            assert!(prints(&v).is_empty(), "{b}: {v}");
            continue;
        }
        let trace = [value!({"x": "0"}), value!({"x": "1"})];
        let want = Answer::violated("Inv", (1, 2, 1), &trace).printing(&["\"A\""; 3]);
        assert_answer(b, out.status.code(), &v, &want);
        assert_eq!(crate::harness::closing(&v)["queue"], 0, "{b}: {v}");
    }
}

/// One initial state fans out to 500 successors. On two workers under a 4 KiB budget the
/// table grows to 256 slots and the search moves to the compact set and the spill tier in
/// the middle of the level; TLC (2026.11.28) counts 1001 generated, 501 distinct, depth 2,
/// which the hand-off must keep. The same model with an invariant that prints each state,
/// as TLC prints each of the 501 once, never reaches a compiled search
#[test]
fn a_mid_level_spill_checks_each_waiting_state_once() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let tla = |name: &str, inv: &str| {
        format!(
            "---- MODULE {name} ----
EXTENDS Naturals, TLC
VARIABLE x
TypeOK == x \\in 0..500
Init == x = 0
Fan == x = 0 /\\ x' \\in 1..500
Stay == x # 0 /\\ UNCHANGED x
Next == Fan \\/ Stay
Inv == {inv}
====
"
        )
    };
    let quiet = tla("MidSpill", "x # 501");
    let printing = tla("DuplicatePrint", "PrintT(<<\"inv\", x>>)");
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS TypeOK Inv\nCHECK_DEADLOCK FALSE\n";
    let _ = std::fs::remove_dir_all(&spill);
    std::fs::create_dir_all(&spill).expect("spill dir");
    // the runner alone, as tier 0 has no memory budget to spill past, on the hashed table: a
    // one-word model's dense bitmap would fit this budget beside the packed frontier
    let (tla_file, conf) = write_spec(dir.path(), "MidSpill", &quiet, cfg);
    let out = crate::support::run_bfs_files(
        &tla_file,
        &conf,
        &[
            "--threads",
            "2",
            "--auto-ram",
            "4096",
            "--auto-spill-dir",
            arg(&spill),
            "--no-dense-bitmap",
        ],
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stderr}");
    let text = stdout(&out);
    let summary: Value = text
        .lines()
        .last()
        .and_then(|l| serde_json::from_str(l).ok())
        .unwrap_or_else(|| panic!("summary JSON: {text}"));
    assert_eq!(summary["extra"]["index"]["kind"], "spill", "{summary}");
    assert_eq!(
        (
            summary["distinct"].as_u64(),
            summary["generated_all"].as_u64(),
            summary["depth"].as_u64()
        ),
        (Some(501), Some(1001), Some(2)),
        "{summary}"
    );

    let (tla_file, conf) = write_spec(dir.path(), "DuplicatePrint", &printing, cfg);
    assert_compiled_declines(&tla_file, &conf, &[]);
    let (code, v) = crate::support::check(&tla_file, &conf, AUTO_COLD, &[]);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(counts(&v), (501, 1001, 2), "{v}");
    let want: Vec<String> = (0..=500).map(|x| format!("<<\"inv\", {x}>>")).collect();
    assert_eq!(prints(&v), want, "{v}");
}

/// The interpreter reads the level at each state's actual depth. Compiled searches
/// decline the named register even when the model only reads it
#[test]
fn read_only_tlcget_level_requires_the_interpreter() {
    let dir = tempfile::tempdir().expect("temp dir");
    let ok_tla = "---- MODULE ReadOnlyLevel ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == TLCGet(\"level\") <= 2
====
";
    let fail_tla = "---- MODULE ReadOnlyLevelFail ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\\ x' = x + 1
Inv == TLCGet(\"level\") <= 2
====
";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n";
    let spill = dir.path().join("spill");
    std::fs::create_dir_all(&spill).expect("spill dir");
    let compact = ["--compact", "65536", "--slots", "65536"];
    let spilled = [
        "--compact",
        "65536",
        "--slots",
        "65536",
        "--spill",
        arg(&spill),
        "--spill-ram",
        "0",
    ];
    for backend in crate::harness::active_backends(&["auto", AUTO_COLD, "interp", "jit", "rustc"]) {
        let run_case = |name: &str, tla: &str, extra: &[&str]| {
            let (spec, conf) = write_spec(dir.path(), name, tla, cfg);
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--threads",
                "1",
                "--json",
            ];
            if backend != "auto" {
                args.extend_from_slice(&["--cpu-backend", backend]);
            }
            args.extend_from_slice(extra);
            let out = run(&args);
            (out.status.code(), json(&out))
        };

        for extra in [&[][..], &compact[..], &spilled[..]] {
            if backend == "interp" && !extra.is_empty() {
                continue;
            }
            if forces_compiled(backend) || !extra.is_empty() {
                for (name, tla) in [("ReadOnlyLevel", ok_tla), ("ReadOnlyLevelFail", fail_tla)] {
                    let (code, v) = run_case(name, tla, extra);
                    assert_declined(
                        backend,
                        code,
                        &v,
                        Decline::Generation(r#"the named TLC register "level""#),
                    );
                }
                continue;
            }
            let (code, v) = run_case("ReadOnlyLevel", ok_tla, extra);
            assert_eq!(code, Some(0), "ok {backend} {extra:?}: {v}");
            assert_eq!(counts(&v), (1, 2, 1), "ok {backend} {extra:?}: {v}");

            let (code, v) = run_case("ReadOnlyLevelFail", fail_tla, extra);
            assert_eq!(code, Some(12), "fail {backend} {extra:?}: {v}");
            assert_eq!(
                v["violation"]["property"], "Inv",
                "fail {backend} {extra:?}: {v}"
            );
            assert_eq!(counts(&v), (3, 3, 3), "{backend}: {v}");
            assert!(prints(&v).is_empty(), "{backend}: {v}");
            let trace: Vec<i64> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("trace for {backend} {extra:?}: {v}"))
                .iter()
                .map(|s| s["vars"]["x"].as_i64().expect("x"))
                .collect();
            assert_eq!(trace, vec![0, 1, 2], "fail {backend} {extra:?}: {v}");
        }
    }
}

/// TLC prints 100, 101 and 102 once each on two workers. A compiled search
/// must decline before printing anything
#[test]
fn init_invariants_print_once_or_compilation_declines() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE InitPrintTwice ----
EXTENDS TLC, Integers
VARIABLE x
Init == x = 0
Next == IF x < 2 THEN x' = x + 1 ELSE UNCHANGED x
I == PrintT(100 + x)
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT I\nCHECK_DEADLOCK FALSE\n";
    let (spec, conf) = write_spec(dir.path(), "InitPrintTwice", tla, cfg);
    let spill = dir.path().join("spill");
    let compact = ["--compact", "1024", "--slots", "1024"];
    let spilled = [&compact[..], &["--spill", arg(&spill), "--spill-ram", "0"]].concat();
    for b in EVERY_BACKEND {
        let base = [
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--threads",
            "2",
            "--json",
        ];
        for extra in [&[][..], &compact[..], &spilled[..]] {
            if b == "interp" && !extra.is_empty() {
                continue;
            }
            let _ = std::fs::remove_dir_all(&spill);
            let out = run(&[&base[..], extra].concat());
            let v = json(&out);
            if forces_compiled(b) || !extra.is_empty() {
                assert_declined(b, out.status.code(), &v, Decline::Effects);
                continue;
            }
            assert_eq!(out.status.code(), Some(0), "{b} {extra:?}: {v}");
            assert_eq!(counts(&v), (3, 4, 3), "{b} {extra:?}: {v}");
            assert_eq!(prints(&v), ["100", "101", "102"], "{b} {extra:?}: {v}");
        }
    }
}

/// TLC's `-continue` stops at an error computing a successor as its stopping run does, so no
/// state after the failing one prints. TLC (2026.11.28, `-workers 1`, with and without
/// `-continue`) prints `<<"exp", 0>>` and `<<"exp", 1>>`, then fails on x = 1 with exit 75;
/// the compiled `--continue` search once went on to print `<<"exp", 2>>`. TLC also prints
/// `<<"exp", 1>>` again when it expands x = 1 for the call stack
#[test]
fn continue_prints_nothing_past_an_error_computing_a_successor() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE ExpStop ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \\in {0, 1, 2}
Next == /\\ PrintT(<<\"exp\", x>>)
        /\\ x' = IF x = 1 THEN CHOOSE y \\in {} : TRUE ELSE x
====
";
    let (spec, conf) = write_spec(
        dir.path(),
        "ExpStop",
        tla,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for b in crate::harness::active_backends(&["jit", "rustc", "interp", AUTO_COLD]) {
        for extra in [&[][..], &["--continue"][..]] {
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                b,
                "--threads",
                "1",
                "--json",
            ];
            args.extend_from_slice(extra);
            let out = run(&args);
            let v = json(&out);
            if forces_compiled(b) {
                let why = if extra.is_empty() {
                    Decline::Effects
                } else {
                    Decline::Generation("continued checks with properties or runtime effects")
                };
                assert_declined(b, out.status.code(), &v, why);
                continue;
            }
            assert_eq!(out.status.code(), Some(75), "{b} {extra:?}: {v}");
            assert_eq!(
                prints(&v),
                ["<<\"exp\", 0>>", "<<\"exp\", 1>>", "<<\"exp\", 1>>"],
                "{b} {extra:?}: {v}"
            );
        }
    }
}
