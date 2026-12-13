//! A model that prints but writes no TLC register checks each successor's invariants in the
//! order TLC does, even where the default table fills and grows in the middle of a state's
//! successors, so PrintT output and the first violation match TLC's one worker

use std::path::Path;
use std::process::{Command, Output};

use serde_json::Value;

use crate::harness::{AUTO_COLD, counts, gen_cmd, json, run, stdout};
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
    for b in BACKENDS {
        for extra in [&[][..], &["--slots", "1048576"][..]] {
            let (code, v) = check(dir.path(), "PrintLevel", &tla, b, extra);
            assert_eq!(code, Some(0), "{b} {extra:?}: {v}");
            assert_eq!(counts(&v), (10000, 18000, 2), "{b} {extra:?}: {v}");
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

/// TLC stops at the state x = 499, y = 3 with exit 12, having printed everything up to that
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
    for b in BACKENDS {
        for extra in [&[][..], &["--slots", "1048576"][..]] {
            let (code, v) = check(dir.path(), "PrintLevelStop", &tla, b, extra);
            assert_eq!(code, Some(12), "{b} {extra:?}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{b} {extra:?}: {v}");
            let trace: Vec<&Value> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {v}"))
                .iter()
                .map(|s| &s["vars"])
                .collect();
            assert_eq!(trace.len(), 2, "{b} {extra:?}: {v}");
            assert_eq!(trace[1]["x"], 499, "{b} {extra:?}: {v}");
            assert_eq!(trace[1]["y"], 3, "{b} {extra:?}: {v}");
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

/// Runs `gen-cpu-bfs` directly on the built runner for `backend` (`jit` via `warpspec __runner`,
/// `rustc` via the cached runner binary) so tests can pass `--auto-ram` and `--auto-spill-dir`
fn run_bfs_direct(
    dir: &Path,
    name: &str,
    tla: &str,
    cfg: &str,
    backend: &str,
    extra: &[&str],
) -> Output {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    match backend {
        "jit" => {
            let rs = dir.join(format!("{name}.rs"));
            let lir = dir.join(format!("{name}.lir"));
            let desc = dir.join(format!("{name}.json"));
            let gen_out = gen_cmd()
                .args([
                    "--no-effects",
                    "--emit-lir",
                    arg(&lir),
                    arg(&spec),
                    arg(&conf),
                    arg(&rs),
                ])
                .output()
                .expect("run tla-gpu-gen");
            assert!(
                gen_out.status.success(),
                "tla-gpu-gen failed for {name}: {}",
                String::from_utf8_lossy(&gen_out.stderr)
            );
            Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .args([
                    "__runner",
                    "--model",
                    arg(&rs),
                    "--description",
                    arg(&desc),
                    "--",
                    "gen-cpu-bfs",
                    "--installed",
                    "--no-trace",
                ])
                .args(extra)
                .output()
                .expect("run warpspec __runner")
        }
        "rustc" => {
            let built = run(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                "rustc",
                "--build-only",
                "--json",
            ]);
            let v = json(&built);
            assert_eq!(built.status.code(), Some(0), "{name} rustc build: {v}");
            let runner = Path::new(v["cache"]["dir"].as_str().expect("cache dir")).join("runner");
            Command::new(runner)
                .args([
                    "gen-cpu-bfs",
                    "--model",
                    "user_spec",
                    "--skip-liveness",
                    "--no-trace",
                ])
                .args(extra)
                .output()
                .expect("run rustc runner")
        }
        other => panic!("unexpected backend {other}"),
    }
}

/// An auto-sized run that must keep TLC's candidate order — a printing model on one worker,
/// or a model that writes TLC's registers with TLCSet — stops with a capacity error when the
/// table outgrows `--auto-ram` instead of falling back to the compact set and spill tier,
/// which check a chunk's successors after expanding its states and could flip the first
/// violation (`Late` at x = 600, y = 1 instead of TLC's `Inv` at x = 499, y = 3). A printing
/// model on two workers, where TLC's own order is unfixed, stops at the budget too, as the
/// spill tier runs a span again when it overflows and cannot stop the prints at TLC's failure
#[test]
fn an_ordered_run_stops_at_the_memory_budget_instead_of_spilling() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");

    // SpillWrong: Late precedes Inv in cfg; TLC (-workers 1) hits Inv at x = 499, y = 3,
    // while spilling out of order would hit Late at x = 600, y = 1
    let spill_wrong_tla = "---- MODULE SpillWrong ----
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
";
    let spill_wrong_cfg = "INIT Init\nNEXT Next\nINVARIANTS TypeOK Late Inv\n";

    // RegisterFanBudget: writes TLCSet(0, x) and fans 1,024 successors past a tiny 2 KiB budget
    let reg_tla = "---- MODULE RegisterFanBudget ----
EXTENDS Naturals, TLC
VARIABLE x
TypeOK == x \\in 0..1024
Init == x = 0 /\\ TLCSet(0, 0)
Fan == x = 0 /\\ TLCSet(0, x) /\\ x' \\in 1..1024
Stay == x > 0 /\\ UNCHANGED x
Next == Fan \\/ Stay
====
";
    let reg_cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

    let print_level_tla = spec("PrintLevelBudget", "", "");

    // the runners alone, as tier 0 has no memory budget to spill past, on the hashed table:
    // a one-word model's dense bitmap would fit these budgets beside the packed frontier
    for b in ["jit", "rustc"] {
        // 1. Single-worker printing model stops with a capacity error at 96 KiB
        let _ = std::fs::remove_dir_all(&spill);
        std::fs::create_dir_all(&spill).expect("spill dir");
        let out = run_bfs_direct(
            dir.path(),
            "SpillWrong",
            spill_wrong_tla,
            spill_wrong_cfg,
            b,
            &[
                "--threads",
                "1",
                "--auto-ram",
                "98304",
                "--auto-spill-dir",
                arg(&spill),
                "--no-dense-bitmap",
            ],
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "SpillWrong {b}: expected capacity stop:\nstdout: {}\nstderr: {stderr}",
            stdout(&out)
        );
        assert!(
            stderr.contains("checker error:")
                && stderr.contains("memory budget")
                && stderr.contains("Print or PrintT as it searches on one worker")
                && stderr.contains("so the search stops here"),
            "SpillWrong {b}: {stderr}"
        );
        assert!(
            !stderr.contains("moving to the compact set and spilling")
                && !stderr.contains("Invariant Late"),
            "SpillWrong {b}: must not spill or report Late:\n{stderr}"
        );
        assert_eq!(
            std::fs::read_dir(&spill).expect("spill dir").count(),
            0,
            "SpillWrong {b}: spill dir must stay empty"
        );

        // 2. Register-writing model (TLCSet) also stops with a capacity error at 2 KiB even
        //    when asked for 2 threads (rt_begin pins it to 1 worker)
        let _ = std::fs::remove_dir_all(&spill);
        std::fs::create_dir_all(&spill).expect("spill dir");
        let out = run_bfs_direct(
            dir.path(),
            "RegisterFanBudget",
            reg_tla,
            reg_cfg,
            b,
            &[
                "--threads",
                "2",
                "--auto-start",
                "16",
                "--auto-ram",
                "2048",
                "--auto-spill-dir",
                arg(&spill),
                "--no-dense-bitmap",
            ],
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "RegisterFanBudget {b}: expected capacity stop:\n{stderr}"
        );
        assert!(
            stderr.contains("checker error:")
                && stderr.contains("memory budget")
                && stderr.contains("TLCSet")
                && stderr.contains("so the search stops here"),
            "RegisterFanBudget {b}: {stderr}"
        );
        assert!(
            !stderr.contains("moving to the compact set and spilling"),
            "RegisterFanBudget {b}: must not spill:\n{stderr}"
        );
        assert_eq!(
            std::fs::read_dir(&spill).expect("spill dir").count(),
            0,
            "RegisterFanBudget {b}: spill dir must stay empty"
        );

        // 3. Same 96 KiB budget on a printing model with 2 workers stops too, before it
        //    writes anything to the spill directory
        let _ = std::fs::remove_dir_all(&spill);
        std::fs::create_dir_all(&spill).expect("spill dir");
        let out = run_bfs_direct(
            dir.path(),
            "PrintLevelBudget",
            &print_level_tla,
            CFG,
            b,
            &[
                "--threads",
                "2",
                "--auto-ram",
                "98304",
                "--auto-spill-dir",
                arg(&spill),
                "--no-dense-bitmap",
            ],
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "PrintLevelBudget {b}: expected a stop:\n{stderr}"
        );
        assert!(
            stderr.contains("memory budget")
                && stderr.contains("prints with Print or PrintT")
                && stderr.contains("so the search stops here"),
            "PrintLevelBudget {b}: {stderr}"
        );
        assert!(
            !stderr.contains("moving to the compact set and spilling"),
            "PrintLevelBudget {b}: must not spill:\n{stderr}"
        );
        assert_eq!(
            std::fs::read_dir(&spill).expect("spill dir").count(),
            0,
            "PrintLevelBudget {b}: spill dir must stay empty"
        );
    }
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
            "invariant Later runs TLC's TLCSet, Print or PrintT on an initial state the CONSTRAINT prunes",
        ),
        // Passing pruned state whose invariant still prints out of Init's order
        (
            "PrunedPrintPass",
            "First == TRUE\nLater == PrintT(<<\"later\", x>>)\n",
            "invariant Later runs TLC's TLCSet, Print or PrintT on an initial state the CONSTRAINT prunes",
        ),
        // Pruned x = 1 fails without printing, while kept x = 2 after it prints in Later
        (
            "KeptPrintAfterPrunedFail",
            "First == x # 1\nLater == x = 1 \\/ PrintT(<<\"later\", x>>)\n",
            "invariant Later runs TLC's TLCSet, Print or PrintT on a later initial state after an initial state the CONSTRAINT prunes failed",
        ),
    ];

    let cfg =
        "INIT Init\nNEXT Next\nCONSTRAINT Small\nINVARIANTS First Later\nCHECK_DEADLOCK FALSE\n";
    for (name, invs, why) in cases {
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
        for b in BACKENDS {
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
                if b == AUTO_COLD {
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
                assert_eq!(out.status.code(), Some(1), "{name} {b} {extra:?}: {v}");
                assert_eq!(v["result"], "stopped", "{name} {b} {extra:?}: {v}");
                assert_eq!(
                    v["error"]["kind"], "generation",
                    "{name} {b} {extra:?}: {v}"
                );
                let msg = v["error"]["message"].as_str().expect("error message");
                assert!(msg.contains(why), "{name} {b} {extra:?}: {v}");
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
    for b in BACKENDS {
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
                assert_eq!(code, Some(1), "{name} {b} {extra:?}: {v}");
                assert_eq!(v["result"], "stopped", "{name} {b} {extra:?}: {v}");
                let msg = v["error"]["message"]
                    .as_str()
                    .unwrap_or_else(|| panic!("an error: {v}"));
                assert!(
                    msg.contains("Print or PrintT as it searches on one worker")
                        && msg.contains("which --compact and --spill check out of TLC's order"),
                    "{name} {b} {extra:?}: {v}"
                );
                assert!(prints(&v).is_empty(), "{name} {b} {extra:?}: {v}");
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
        assert_eq!(out.status.code(), Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        let xs: Vec<i64> = v["trace"]
            .as_array()
            .unwrap_or_else(|| panic!("a trace: {v}"))
            .iter()
            .map(|s| s["vars"]["x"].as_i64().expect("x"))
            .collect();
        assert_eq!(xs, vec![0, 1], "{b}: {v}");
        assert_eq!(prints(&v), ["\"A\""; 3], "{b}: {v}");
        let counts = if v["compiled_bfs"].is_null() {
            &v["stopped_bfs"]
        } else {
            &v["compiled_bfs"]
        };
        assert_eq!(counts["generated"], 2, "{b}: {v}");
        assert_eq!(counts["distinct"], 1, "{b}: {v}");
        assert_eq!(counts["queue"], 0, "{b}: {v}");
    }
}

/// One initial state fans out to 800 successors. On two workers under a 4 KiB budget the
/// table grows to 256 slots and the search moves to the compact set and the spill tier in
/// the middle of the level; TLC (2026.11.28) counts 1601 generated, 801 distinct, depth 2,
/// which the hand-off must keep. The same model with an invariant that prints each state,
/// as TLC prints each of the 801 once, stops at the budget instead, as the spill tier refuses
/// a model that prints, before it writes anything to the spill directory
#[test]
fn a_mid_level_spill_checks_each_waiting_state_once() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let tla = |name: &str, inv: &str| {
        format!(
            "---- MODULE {name} ----
EXTENDS Naturals, TLC
VARIABLE x
TypeOK == x \\in 0..800
Init == x = 0
Fan == x = 0 /\\ x' \\in 1..800
Stay == x # 0 /\\ UNCHANGED x
Next == Fan \\/ Stay
Inv == {inv}
====
"
        )
    };
    let quiet = tla("MidSpill", "x # 801");
    let printing = tla("DuplicatePrint", "PrintT(<<\"inv\", x>>)");
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS TypeOK Inv\nCHECK_DEADLOCK FALSE\n";
    let budget = |spill: &Path| {
        [
            "--threads".to_string(),
            "2".to_string(),
            "--auto-ram".to_string(),
            "4096".to_string(),
            "--auto-spill-dir".to_string(),
            arg(spill).to_string(),
            "--no-dense-bitmap".to_string(),
        ]
    };
    // the runners alone, as tier 0 has no memory budget to spill past, on the hashed table:
    // a one-word model's dense bitmap would fit these budgets beside the packed frontier
    for b in ["jit", "rustc"] {
        let _ = std::fs::remove_dir_all(&spill);
        std::fs::create_dir_all(&spill).expect("spill dir");
        let args = budget(&spill);
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        let out = run_bfs_direct(dir.path(), "MidSpill", &quiet, cfg, b, &args);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "MidSpill {b}: {stderr}");
        assert!(
            stderr.contains("moving to the compact set and spilling"),
            "MidSpill {b}: expected a spill:\n{stderr}"
        );
        let text = stdout(&out);
        let summary: Value = text
            .lines()
            .last()
            .and_then(|l| serde_json::from_str(l).ok())
            .unwrap_or_else(|| panic!("summary JSON for MidSpill {b}: {text}"));
        assert_eq!(
            (
                summary["distinct"].as_u64(),
                summary["generated_all"].as_u64(),
                summary["depth"].as_u64()
            ),
            (Some(801), Some(1601), Some(2)),
            "MidSpill {b}: {summary}"
        );

        let _ = std::fs::remove_dir_all(&spill);
        std::fs::create_dir_all(&spill).expect("spill dir");
        let out = run_bfs_direct(dir.path(), "DuplicatePrint", &printing, cfg, b, &args);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "DuplicatePrint {b}: expected a stop:\n{stderr}"
        );
        assert!(
            stderr.contains("memory budget")
                && stderr.contains("prints with Print or PrintT")
                && stderr.contains("so the search stops here"),
            "DuplicatePrint {b}: {stderr}"
        );
        assert!(
            !stderr.contains("moving to the compact set and spilling"),
            "DuplicatePrint {b}: must not spill:\n{stderr}"
        );
        assert_eq!(
            std::fs::read_dir(&spill).expect("spill dir").count(),
            0,
            "DuplicatePrint {b}: spill dir must stay empty"
        );
    }
}

/// A model that only reads `TLCGet("level")` neither writes registers nor prints, so `--compact`
/// and `--compact --spill` on one worker must run it instead of refusing it as a printing model,
/// and still evaluate `TLCGet("level")` at each state's actual depth
#[test]
fn read_only_tlcget_runs_under_compact_and_spill_on_one_worker() {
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
    for backend in ["auto", "jit", "rustc"] {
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
            let (code, v) = run_case("ReadOnlyLevel", ok_tla, extra);
            assert_eq!(code, Some(0), "ok {backend} {extra:?}: {v}");
            assert_eq!(counts(&v), (1, 2, 1), "ok {backend} {extra:?}: {v}");

            let (code, v) = run_case("ReadOnlyLevelFail", fail_tla, extra);
            assert_eq!(code, Some(12), "fail {backend} {extra:?}: {v}");
            assert_eq!(
                v["violation"]["property"], "Inv",
                "fail {backend} {extra:?}: {v}"
            );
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

/// On two workers the compact set does Init's invariant prints once: Init's walk in TLC's
/// order prints them as it checks the initial states, and the seed inserts those states
/// without checking them again. TLC (2026.11.28, `-workers 2`): 100, 101, 102, with 4 states
/// generated, 3 distinct, depth 3. The invariant prints on every state, so `--spill` refuses
/// the model before Init runs, printing nothing
#[test]
fn compact_and_spill_print_init_invariants_once() {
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
    for b in BACKENDS {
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
        for extra in [&[][..], &compact[..]] {
            let out = run(&[&base[..], extra].concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(0), "{b} {extra:?}: {v}");
            assert_eq!(counts(&v), (3, 4, 3), "{b} {extra:?}: {v}");
            assert_eq!(prints(&v), ["100", "101", "102"], "{b} {extra:?}: {v}");
        }
        let _ = std::fs::remove_dir_all(&spill);
        let out = run(&[&base[..], &spilled[..]].concat());
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{b} spill: {v}");
        assert!(
            v["error"]["message"]
                .as_str()
                .is_some_and(|m| m.contains("prints with Print or PrintT")),
            "{b} spill: {v}"
        );
        assert!(prints(&v).is_empty(), "{b} spill: {v}");
    }
}

/// TLC's `-continue` stops at an error computing a successor as its stopping run does, so no
/// state after the failing one prints. TLC (2026.11.28, `-workers 1`, with and without
/// `-continue`) prints `<<"exp", 0>>` and `<<"exp", 1>>`, then fails on x = 1 with exit 75;
/// the compiled `--continue` search once went on to print `<<"exp", 2>>`. TLC also prints
/// `<<"exp", 1>>` again as it replays x = 1 for its error trace, which neither run here
/// repeats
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
    for b in BACKENDS {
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
            assert_eq!(out.status.code(), Some(75), "{b} {extra:?}: {v}");
            assert_eq!(
                prints(&v),
                ["<<\"exp\", 0>>", "<<\"exp\", 1>>"],
                "{b} {extra:?}: {v}"
            );
        }
    }
}
