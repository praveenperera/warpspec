//! Failures and effects in TLC's order: TLC checks Init's states one at a time and stops on the
//! first that fails, and it runs a state's invariants, with their `PrintT`s, as the state is
//! admitted. A search that checks a batch of initial states and keeps the lowest-coded failure,
//! that defers checks while its table has no room, or that starts the runtime before refusing
//! a mode, answers or prints differently

use std::path::Path;

use serde_json::{Value, json as value};

use crate::evaluation_order::{Answer, Decline, assert_answer, assert_declined, forces_compiled};
use crate::gen_error_class::EVERY_BACKEND;
use crate::harness::{AUTO_COLD, gen_cmd, json, run};
use crate::support::{arg, write_spec};

/// B fails on x = 1, Init's first state, and A on x = 2: TLC 2026.11.28 with one worker
/// reports B's violation on x = 1 and exits 12
const INIT_RANK_TLA: &str = r#"---- MODULE InitRank ----
EXTENDS Naturals
VARIABLE x
Init == x \in {1, 2}
Next == UNCHANGED x
A == x # 2
B == x # 1
====
"#;
const INIT_RANK_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT A B\nCHECK_DEADLOCK FALSE\n";

/// Init prints once: TLC prints "Init effect" and passes
const PRINT_INIT_TLA: &str = r#"---- MODULE PrintInit ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ PrintT("Init effect")
Next == UNCHANGED x
====
"#;
const PRINT_INIT_CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

/// Init and Next both print: TLC prints "Init effect" and then "step" for each successor
const PRINT_STEP_TLA: &str = r#"---- MODULE PrintStep ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ PrintT("Init effect")
Next == PrintT("step") /\ UNCHANGED x
====
"#;

/// Next prints each successor and Inv each state it checks: TLC 2026.11.28 with one worker
/// prints check 0, then emit i and check i in turn up to 16, where Inv fails (exit 12)
const PRINT_ROOM_TLA: &str = r#"---- MODULE PrintRoom ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ \E i \in 1..20 : PrintT(<<"emit", i>>) /\ x' = i
Inv == PrintT(<<"check", x>>) /\ x # 16
====
"#;
const PRINT_ROOM_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// The lines TLC prints on PrintRoom before it stops
fn print_room_tlc() -> Vec<String> {
    std::iter::once("<<\"check\", 0>>".to_owned())
        .chain((1..=16).flat_map(|i| [format!("<<\"emit\", {i}>>"), format!("<<\"check\", {i}>>")]))
        // the printer and worker each finish the whole action, without Inv
        .chain((0..2).flat_map(|_| (1..=20).map(|i| format!("<<\"emit\", {i}>>"))))
        .collect()
}

fn prints(v: &Value) -> Vec<&str> {
    v["prints"]
        .as_array()
        .expect("prints")
        .iter()
        .map(|p| p.as_str().expect("a line"))
        .collect()
}

/// Asserts the default and interpreted checks of `tla` on four workers give TLC's `want`
fn default_check(at: &str, tla: &Path, cfg: &Path, want: &Answer) {
    for backend in [AUTO_COLD, "interp"] {
        let out = run(&[
            "check",
            arg(tla),
            arg(cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "4",
            "--json",
        ]);
        assert_answer(at, out.status.code(), &json(&out), want);
    }
}

/// A trace of the variable `x` alone, by the values TLC prints
fn x_trace(xs: &[&str]) -> Vec<Value> {
    xs.iter().map(|x| value!({"x": x})).collect()
}

/// Asserts `backend` declined for `why` before it printed anything
fn assert_declined_silently(at: &str, code: Option<i32>, v: &Value, why: Decline) {
    assert_declined(at, code, v, why);
    assert!(prints(v).is_empty(), "{at}: {v}");
}

#[test]
fn the_first_failing_initial_state_in_inits_order_wins() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(dir.path(), "InitRank", INIT_RANK_TLA, INIT_RANK_CFG);
    let spill = dir.path().join("spill");
    let modes: [&[&str]; 4] = [
        &["--threads", "1"],
        &[],
        &["--threads", "1", "--compact", "64"],
        &[
            "--threads",
            "1",
            "--compact",
            "64",
            "--spill",
            arg(&spill),
            "--spill-ram",
            "0",
        ],
    ];
    for backend in EVERY_BACKEND {
        for mode in modes {
            if backend == "interp" && mode.contains(&"--compact") {
                continue;
            }
            let base = [
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            let out = run(&[&base[..], mode].concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{backend} {mode:?}: {v}");
            assert_eq!(v["violation"]["property"], "B", "{backend} {mode:?}: {v}");
            let xs: Vec<_> = v["trace"]
                .as_array()
                .expect("a trace")
                .iter()
                .map(|s| s["vars"]["x"].clone())
                .collect();
            assert_eq!(xs, [Value::from(1)], "{backend} {mode:?}: {v}");
        }

        // under the cfg's VIEW, x = 0's error evaluating A comes before B fails on x = 1 and
        // before the VIEW faults on x = 2: TLC exits 75 on x = 0
        for threads in [&["--threads", "1"][..], &[]] {
            let base = [
                "check",
                "tests/specs/ViewInitRank.tla",
                "tests/specs/ViewInitRank.cfg",
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            let out = run(&[&base[..], threads].concat());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(75), "{backend} {threads:?}: {v}");
            assert_eq!(
                v["error"]["kind"], "evaluation",
                "{backend} {threads:?}: {v}"
            );
            let at = format!("{backend} {threads:?}");
            assert_eq!(v["error"]["invariant"], "A", "{at}: {v}");
            assert_eq!(
                v["error"]["message"], r"The second argument of \div is 0.",
                "{at}: {v}"
            );
            assert_eq!(crate::harness::counts(&v), (1, 1, 1), "{at}: {v}");
            assert!(v["trace"].is_null() && prints(&v).is_empty(), "{at}: {v}");
        }
    }
}

/// The interpreter prints in model order, and with `--compact` or `--spill` as without them. A
/// compiler without permission to print must stop before the first effect in Init
#[test]
fn init_prints_run_compact_and_spill_and_a_refusal_prints_nothing() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(dir.path(), "PrintInit", PRINT_INIT_TLA, PRINT_INIT_CFG);
    let (step_tla, step_cfg) = write_spec(dir.path(), "PrintStep", PRINT_STEP_TLA, PRINT_INIT_CFG);
    let spill = dir.path().join("spill");
    let modes: [&[&str]; 2] = [
        &["--compact", "64"],
        &[
            "--compact",
            "64",
            "--spill",
            arg(&spill),
            "--spill-ram",
            "0",
        ],
    ];
    for (spec, cfg, want) in [
        (&tla, &cfg, &["\"Init effect\""][..]),
        (&step_tla, &step_cfg, &["\"Init effect\"", "\"step\""][..]),
    ] {
        for backend in EVERY_BACKEND {
            for mode in std::iter::once(&[][..]).chain(modes) {
                if backend == "interp" && !mode.is_empty() {
                    continue;
                }
                let _ = std::fs::remove_dir_all(&spill);
                let base = [
                    "check",
                    arg(spec),
                    arg(cfg),
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--threads",
                    "1",
                    "--json",
                ];
                let out = run(&[&base[..], mode].concat());
                let v = json(&out);
                let at = format!("{backend} {mode:?}");
                if forces_compiled(backend) {
                    assert_declined_silently(&at, out.status.code(), &v, Decline::Effects);
                } else {
                    assert_answer(
                        &at,
                        out.status.code(),
                        &v,
                        &Answer::passed((1, 2, 1)).printing(want),
                    );
                }
            }
        }
    }
}

/// The search that finds the violation halfway through a state's successors prints each one's
/// check as it admits it, also while it saves each level
#[test]
fn a_table_short_of_room_keeps_tlcs_print_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(dir.path(), "PrintRoom", PRINT_ROOM_TLA, PRINT_ROOM_CFG);
    let want = print_room_tlc();
    let lines: Vec<_> = want.iter().map(String::as_str).collect();
    let trace = x_trace(&["0", "16"]);
    let answer = Answer::violated("Inv", (17, 17, 2), &trace).printing(&lines);
    for backend in EVERY_BACKEND {
        let ck = dir.path().join(format!("ck-{backend}"));
        let saving = ["--checkpoint", arg(&ck), "--checkpoint-interval", "0"];
        for extra in [&[][..], &saving] {
            let check = ["check", arg(&tla), arg(&cfg), "--cpu"];
            let on = ["--cpu-backend", backend, "--threads", "1", "--json"];
            let out = run(&[&check[..], &on, extra].concat());
            let v = json(&out);
            let at = format!("{backend} {extra:?}");
            if forces_compiled(backend) {
                assert_declined_silently(&at, out.status.code(), &v, Decline::Effects);
                continue;
            }
            assert_answer(&at, out.status.code(), &v, &answer);
            assert_eq!(crate::harness::closing(&v)["queue"], 15, "{at}: {v}");
            assert_eq!(
                v["checkpoint"]["saves"].as_u64(),
                (!extra.is_empty()).then_some(1),
                "{at}: {v}"
            );
        }
    }
}

#[test]
fn each_successor_prints_in_order_or_compilation_stops_before_init() {
    use warpspec_gen::pipeline::{DeclineReason, lower::LowerError};

    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(dir.path(), "PrintRoom", PRINT_ROOM_TLA, PRINT_ROOM_CFG);
    let want = print_room_tlc();
    let lines: Vec<_> = want.iter().map(String::as_str).collect();
    let trace = x_trace(&["0", "16"]);
    let answer = Answer::violated("Inv", (17, 17, 2), &trace).printing(&lines);
    for backend in EVERY_BACKEND {
        let args = [
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--json",
        ];
        let out = run(&args);
        let v = json(&out);
        if forces_compiled(backend) {
            assert_declined_silently(backend, out.status.code(), &v, Decline::Effects);
            assert!(v["compiled_bfs"].is_null(), "{backend}: {v}");
        } else {
            assert_answer(backend, out.status.code(), &v, &answer);
            assert_eq!(crate::harness::closing(&v)["queue"], 15, "{backend}: {v}");
        }
    }

    // the generator reports its typed lowering error on stderr and emits no model
    let model = dir.path().join("model.rs");
    let lir = dir.path().join("model.lir");
    let generated = gen_cmd()
        .arg(&tla)
        .arg(&cfg)
        .arg(&model)
        .arg("--emit-lir")
        .arg(&lir)
        .output()
        .expect("run the generator");
    let refusal = LowerError::Declined(DeclineReason::UnsupportedEffect {
        op: None,
        why: "the compilation is granted no effects".into(),
    });
    assert_eq!(generated.status.code(), Some(1), "{generated:?}");
    assert_eq!(
        String::from_utf8_lossy(&generated.stderr).trim(),
        format!("error: {refusal:?}")
    );
    assert!(generated.stdout.is_empty(), "{generated:?}");
    for artifact in [model, lir, dir.path().join("model.json")] {
        assert!(!artifact.try_exists().unwrap(), "{}", artifact.display());
    }
}

/// Next's first disjunct fails on x = 1 and its second prints: TLC 2026.11.28, with one worker
/// or four, repeats `<<"later", 0>>` for each recovery walk, but never prints x = 1
/// because the later action is not reached. `LaterError` raises an Assert there (exit 14); `LaterInv`
/// reaches x = 7, which violates `Inv` (exit 12), and `LaterPruned` reaches it past the
/// CONSTRAINT, where TLC still checks `Inv` (exit 12)
const LATER_DISJUNCT: [(&str, &str, &str); 3] = [
    (
        "LaterError",
        "(x = 1 /\\ Assert(FALSE, \"boom\") /\\ x' = x)",
        "",
    ),
    ("LaterInv", "(x = 1 /\\ x' = 7)", ""),
    ("LaterPruned", "(x = 1 /\\ x' = 7)", "CONSTRAINT Keep\n"),
];

/// A search on several workers checks no fixed order of a level's states, but no worker runs
/// a state's later actions after it fails, so the compact set, which checks a level's
/// successors once its states are expanded, stops the model's prints at the failure as the
/// exact search does. A forced compiled backend declines the printed tuple in either mode and
/// prints nothing
#[test]
fn no_later_disjunct_prints_after_a_failure_in_exact_or_compact() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (asserted, violated) = (x_trace(&["0", "1"]), x_trace(&["0", "1", "7"]));
    // the search prints the line once and each recovery walk again
    let later = [r#"<<"later", 0>>"#; 3];
    for (name, first, constraint) in LATER_DISJUNCT {
        let want = match name {
            "LaterError" => Answer::error(14, "assert", (2, 2, 2), &asserted).printing(&later[..2]),
            "LaterInv" => Answer::violated("Inv", (3, 3, 3), &violated).printing(&later),
            _ => Answer::violated("Inv", (2, 3, 2), &violated).printing(&later),
        };
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == \\/ {first}\n        \\/ (x < 3 /\\ PrintT(<<\"later\", x>>) /\\ x' = x + 1)\nInv == x # 7\nKeep == x < 5\n====\n"
        );
        let cfg =
            format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{constraint}CHECK_DEADLOCK FALSE\n");
        let (tla, cfg) = write_spec(dir.path(), name, &tla, &cfg);
        let modes: [(&str, &[&str]); 2] = [("exact", &[]), ("compact", &["--compact", "16"])];
        for backend in EVERY_BACKEND {
            for (label, mode) in modes {
                // the named interpreter has no compact table
                if backend == "interp" && label != "exact" {
                    continue;
                }
                let base = [
                    "check",
                    arg(&tla),
                    arg(&cfg),
                    "--cpu",
                    "--cpu-backend",
                    backend,
                    "--threads",
                    "4",
                    "--json",
                ];
                let out = run(&[&base[..], mode].concat());
                let v = json(&out);
                let at = format!("{name} on {backend} {label}");
                if forces_compiled(backend) {
                    assert_declined_silently(&at, out.status.code(), &v, Decline::Effects);
                    continue;
                }
                assert_answer(&at, out.status.code(), &v, &want);
            }
        }
    }
}

/// Checking a new successor's invariants as Next generates it and again in the compact set's
/// filter must not repeat a print. A forced compiled backend declines both models before it
/// prints, and the default check prints as TLC does. TLC 2026.11.28 on four workers prints
/// each of `LevelPrint`'s four states once (exit 0), and only `Stop`'s line at `x = 8`,
/// `y = 20`, which fails `Inv` before `x = 8`'s later action prints (exit 12)
#[test]
fn compact_prints_each_invariant_check_once() {
    let dir = tempfile::tempdir().expect("temp dir");
    let stop = [
        value!({"x": "0", "y": "0"}),
        value!({"x": "8", "y": "0"}),
        value!({"x": "8", "y": "20"}),
    ];
    let cases = [
        (
            "LevelPrint",
            "---- MODULE LevelPrint ----\nEXTENDS Naturals, TLC\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x < 3 /\\ x' = x + 1 /\\ y' = TLCGet(\"level\")' * 10 + TLCGet(\"level\")\nInv == PrintT(<<x, y>>)\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            Decline::Effects,
            Answer::passed((4, 4, 4)).printing(&[
                "<<0, 0>>",
                "<<1, 21>>",
                "<<2, 32>>",
                "<<3, 43>>",
            ]),
        ),
        (
            "Stop",
            "---- MODULE Stop ----\nEXTENDS Naturals, TLC\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == \\/ x = 0 /\\ x' \\in 1..8 /\\ y' = 0\n        \\/ x \\in 1..8 /\\ y = 0 /\\ x' = x /\\ y' \\in 1..20\n        \\/ x = 8 /\\ y = 0 /\\ PrintT(\"later\") /\\ UNCHANGED <<x, y>>\nInv == (x = 8 /\\ y = 20) => (PrintT(\"invariant stopping\") /\\ FALSE)\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            Decline::Effects,
            Answer::violated("Inv", (169, 169, 3), &stop).printing(&["\"invariant stopping\""]),
        ),
    ];
    for (name, tla, cfg, why, want) in cases {
        let (tla, cfg) = write_spec(dir.path(), name, tla, cfg);
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let out = run(&[
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "4",
                "--compact",
                "16",
                "--json",
            ]);
            let v = json(&out);
            assert_declined_silently(&format!("{name} {backend}"), out.status.code(), &v, why);
        }
        default_check(name, &tla, &cfg, &want);
    }
}

/// The spill tier runs a span of states again when their successors overflow its level
/// table, and tells a new successor from a visited one only once the level is expanded, so
/// it cannot print each line once and stop the prints where TLC stops. A forced compiled
/// backend declines a model that prints a tuple before Init runs, whether the model passes
/// (`Rerun`, where TLC 2026.11.28 prints 421 lines once each), fails (`LaterInv`) or prints
/// under a SYMMETRY (`SymPrint`), and the default check prints as TLC does
#[test]
fn the_spill_tier_refuses_a_model_that_prints() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spill = dir.path().join("spill");
    let rerun: Vec<String> = std::iter::once((0, 0))
        .chain((1..=20).map(|y| (1, y)))
        .chain((21..=420).map(|y| (2, y)))
        .map(|(x, y)| format!("<<\"from\", {x}, {y}>>"))
        .collect();
    let rerun: Vec<&str> = rerun.iter().map(String::as_str).collect();
    let violated = x_trace(&["0", "1", "7"]);
    let specs = [
        (
            "Rerun",
            "---- MODULE Rerun ----\nEXTENDS Integers, TLC\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x < 3 /\\ PrintT(<<\"from\", x, y>>) /\\ x' = x + 1 /\\ \\E k \\in 1..20 : y' = y * 20 + k\n====\n".to_string(),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n".to_string(),
            Answer::passed((8421, 8421, 4)).printing(&rerun),
            Decline::Effects,
        ),
        (
            "LaterInv",
            "---- MODULE LaterInv ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == \\/ (x = 1 /\\ x' = 7)\n        \\/ (x < 3 /\\ PrintT(<<\"later\", x>>) /\\ x' = x + 1)\nInv == x # 7\n====\n".to_string(),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n".to_string(),
            // the search prints the line once and each of the two recovery walks again
            Answer::violated("Inv", (3, 3, 3), &violated).printing(&[r#"<<"later", 0>>"#; 3]),
            Decline::Effects,
        ),
        (
            "SymPrint",
            SYM_PRINT_TLA.to_string(),
            SYM_PRINT_CFG.to_string(),
            sym_print_tlc(),
            Decline::Effects,
        ),
    ];
    for (name, tla, cfg, want, why) in specs {
        let (tla, cfg) = write_spec(dir.path(), name, &tla, &cfg);
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let _ = std::fs::remove_dir_all(&spill);
            let out = run(&[
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "4",
                "--int-bits",
                "14",
                "--compact",
                "16",
                "--slots",
                "64",
                "--spill",
                arg(&spill),
                "--spill-ram",
                "0",
                "--json",
            ]);
            let v = json(&out);
            assert_declined_silently(&format!("{name} {backend}"), out.status.code(), &v, why);
        }
        default_check(name, &tla, &cfg, &want);
    }
}

/// `b` is a copy of the visited `a` under the SYMMETRY: TLC never checks `Inv` on it
const SYM_PRINT_TLA: &str = "---- MODULE SymPrint ----\nEXTENDS TLC\nCONSTANTS a, b\nVARIABLE p\nInit == p = \"x\"\nNext == \\/ (p = \"x\" /\\ p' = a)\n        \\/ (p = a /\\ p' = b)\n        \\/ (p = a /\\ PrintT(<<\"after\", p>>) /\\ p' = p)\nInv == p # b\nSym == Permutations({a, b})\n====\n";
const SYM_PRINT_CFG: &str = "CONSTANTS a = a\n b = b\nINIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";

/// TLC's answer on `SymPrint`
fn sym_print_tlc() -> Answer<'static> {
    Answer::passed((2, 4, 2)).printing(&[r#"<<"after", a>>"#])
}

/// `b` is a copy of the visited `a` under the SYMMETRY, so TLC 2026.11.28 never checks `Inv`
/// on it and prints `<<"after", a>>` from the later action (exit 0, 2 distinct states). The
/// default check must not stop the print at the copy, while a forced compiled backend
/// declines the print under `--compact`
#[test]
fn a_symmetric_copy_stops_no_compact_print() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (tla, cfg) = write_spec(dir.path(), "SymPrint", SYM_PRINT_TLA, SYM_PRINT_CFG);
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "4",
            "--compact",
            "16",
            "--json",
        ]);
        let v = json(&out);
        assert_declined_silently(backend, out.status.code(), &v, Decline::Effects);
    }
    default_check("SymPrint", &tla, &cfg, &sym_print_tlc());
}

/// `Budget`'s invariant prints each of up to 512 waiting successors and fails at `x = 130`,
/// where TLC 2026.11.28 stops on four workers (exit 12) having printed `0` to `130`. The
/// default check does the same, while a forced compiled backend under a memory budget too
/// small for them declines before it prints
#[test]
fn a_failing_waiting_state_stops_the_prints() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (budget_tla, budget_cfg) = write_spec(
        dir.path(),
        "Budget",
        "---- MODULE Budget ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x = 0 /\\ x' \\in 1..512\nInv == PrintT(x) /\\ x # 130\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let tlc: Vec<String> = (0..=130).map(|i| i.to_string()).collect();
    let tlc: Vec<&str> = tlc.iter().map(String::as_str).collect();
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let out = run(&[
            "check",
            arg(&budget_tla),
            arg(&budget_cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "4",
            "--auto-ram",
            "2048",
            "--no-dense-bitmap",
            "--json",
        ]);
        let v = json(&out);
        let at = format!("Budget {backend}");
        assert_declined_silently(&at, out.status.code(), &v, Decline::Effects);
    }
    let trace = x_trace(&["0", "130"]);
    let want = Answer::violated("Inv", (131, 131, 2), &trace).printing(&tlc);
    default_check("Budget", &budget_tla, &budget_cfg, &want);
}
