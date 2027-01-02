//! Single-worker TLC results for the Java methods and their TLA+ infix wrappers

#[path = "support/harness.rs"]
mod harness;
#[path = "support/pipeline.rs"]
mod pipeline;

use std::fs;
use std::path::Path;

use harness::{AUTO_COLD, counts, json, repo, run};
use serde_json::Value;
use warpspec_gen::pipeline::{CompileRequest, CompileTarget};
use warpspec_lir::Dialect;

const BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &["jit", "rustc", "interp", AUTO_COLD],
    fast: &["jit", "interp", AUTO_COLD],
};
const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

fn check(spec: &Path, backend: &str, extra: &[&str], exit: i32) -> Value {
    let cfg = spec.with_extension("cfg");
    let mut args = vec![
        "check",
        spec.to_str().unwrap(),
        cfg.to_str().unwrap(),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(exit), "{args:?}: {v}");
    assert_eq!(v["exit_code"], exit, "{args:?}: {v}");
    v
}

fn passed(v: &Value, backend: &str, expected: (u64, u64, u64)) {
    assert_eq!(v["result"], "ok", "{v}");
    if backend != AUTO_COLD {
        assert_eq!(v["cpu_backend"], backend, "{v}");
    }
    assert_eq!(counts(v), expected, "{v}");
    assert!(
        v["trace"].is_null() && v["violation"].is_null() && v["error"].is_null(),
        "{v}"
    );
}

fn storage_modes(spec: &Path, expected: (u64, u64, u64)) {
    for backend in BACKENDS {
        let dir = tempfile::tempdir().unwrap();
        let spill = dir.path().join("spill");
        for storage in [
            &[][..],
            &["--compact", "16", "--skip-liveness"],
            &[
                "--compact",
                "16",
                "--slots",
                "64",
                "--spill",
                spill.to_str().unwrap(),
                "--spill-ram",
                "0",
                "--skip-liveness",
            ],
        ] {
            // compact and spill require a compiled search
            if backend == "interp" && !storage.is_empty() {
                let v = check(spec, backend, storage, 1);
                assert_eq!(v["result"], "stopped", "{v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{v}");
                assert!(v["stats"].is_null() && v["trace"].is_null(), "{v}");
            } else {
                passed(&check(spec, backend, storage, 0), backend, expected);
            }
        }
    }
}

#[test]
fn device_emitters_keep_the_bitwise_invariant() {
    let tla = r"---- MODULE Bits ----
EXTENDS Integers, Bitwise
VARIABLE x
Init == x = 0
Next == x' = (x | 1) ^^ 3
Inv == (x & 3) = x /\ Not(x) = x \div 2 /\ shiftR(-1, x) = IF x = 0 THEN -1 ELSE 1073741823
====
";
    let package = pipeline::Fixture::load("Bits", tla, CFG)
        .unwrap()
        .compile(
            CompileRequest::verdict(CompileTarget::Gpu),
            Default::default(),
        )
        .unwrap();
    for dialect in [Dialect::Msl, Dialect::Cuda] {
        let run = package.runnable_gpu(dialect).unwrap();
        assert_eq!(run.dialect(), dialect);
        assert_eq!(run.meta().invariant_names, ["Inv"]);
        assert!(run.meta().checks.verdict().is_ok() && !run.code().is_empty());
    }
    let target = warpspec_ptx::Target::new(80).unwrap();
    let gpu = package.gpu_module().unwrap();
    assert!(!warpspec_ptx::emit(&gpu, target).unwrap().is_empty());
}

#[test]
fn regression_models_match_tlc_in_each_storage_mode() {
    for (name, expected) in [
        ("BitsFit", (5, 5, 5)),
        ("SanyFront", (20, 36, 8)),
        ("PrunedInit", (5, 12, 1)),
    ] {
        storage_modes(&repo().join(format!("specs/regress/{name}.tla")), expected);
    }
}

fn model(body: &str, cfg: &str, test: impl FnOnce(&Path)) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("Bits.tla");
    fs::write(
        &path,
        format!("---- MODULE Bits ----\nEXTENDS Integers, Bitwise, TLC\n{body}\n====\n"),
    )
    .unwrap();
    fs::write(path.with_extension("cfg"), cfg).unwrap();
    test(&path);
}

#[test]
fn signed_results_and_masked_shifts_in_both_integer_modes() {
    model(
        r"VARIABLE x
Min == -2147483647 - 1
Init == x = (0 & 1)
Next == x < 7 /\ x' = x + 1
View == TLCEval(x | 0)
Inv == /\ (x & 3) = x % 4 /\ (x | 1) = 2 * (x \div 2) + 1
       /\ (x ^^ 7) = 7 - x /\ shiftR(x, 1) = x \div 2
       /\ TLCEval(x | 1) = (x | 1)
       /\ ((-1) & x) = x /\ ((-1) | x) = -1 /\ ((-1) ^^ x) = -x - 1
       /\ shiftR(x, -1) = 0 /\ shiftR(x, 32) = x
       /\ shiftR(-1, x + 32) = IF x = 0 THEN -1 ELSE 2147483647 \div <<1,2,4,8,16,32,64>>[x]
       /\ Not(x) = <<0,0,1,0,3,2,1,0>>[x+1] /\ Not(-x) = 0
       /\ shiftR(Min, x-1) = IF x = 0 THEN 1 ELSE IF x = 1 THEN Min ELSE 1073741824 \div <<1,2,4,8,16,32>>[x-1]
       /\ ((Min + x) ^^ 2147483647) = -x - 1",
        &format!("{CFG}VIEW View\n"),
        |spec| {
            for backend in BACKENDS {
                for flags in [&[][..], &["--tlc-ints"]] {
                    passed(&check(spec, backend, flags, 0), backend, (8, 8, 8));
                }
            }
        },
    );
}

#[test]
fn symmetry_preserves_bitwise_successors() {
    model(
        r"CONSTANT A,B
VARIABLES p,x
Symm == Permutations({A,B})
Init == p \in {A,B} /\ x = 0
Next == p' \in {A,B} /\ x' = (x ^^ 3)
Inv == (x & 3) = x /\ shiftR(x, 32) = x",
        &format!("{CFG}CONSTANT A = A B = B\nSYMMETRY Symm\n"),
        |spec| storage_modes(spec, (2, 6, 2)),
    );
}

fn trace(v: &Value, xs: &[i64]) {
    let actual: Vec<_> = v["trace"]
        .as_array()
        .unwrap()
        .iter()
        .map(|state| state["vars"]["x"].as_i64().unwrap())
        .collect();
    assert_eq!(actual, xs, "{v}");
}

#[test]
fn bitwise_successors_keep_the_first_violation_trace() {
    model(
        r"VARIABLE x
Init == x = (0 | 0)
Next == x < 7 /\ x' = (x | 1) + 1
Inv == x \in 0..7",
        CFG,
        |spec| {
            for backend in BACKENDS {
                let v = check(spec, backend, &[], 12);
                assert_eq!(v["result"], "violation", "{v}");
                assert_eq!(v["violation"]["property"], "Inv", "{v}");
                assert_eq!(counts(&v), (5, 5, 5));
                trace(&v, &[0, 2, 4, 6, 8]);
            }
        },
    );
}

fn next(expr: &str, test: impl FnOnce(&Path)) {
    model(
        &format!("VARIABLE x\nInit == x = 0\nNext == x' = {expr}\nInv == x = 0"),
        CFG,
        test,
    );
}

#[test]
fn arguments_run_left_to_right_before_the_cast_or_comparison() {
    for (expr, exit) in [
        ("TRUE | x", 255),
        ("x & FALSE", 255),
        ("shiftR(x, TRUE)", 75),
        ("Not(FALSE)", 75),
        (r"shiftR(x \div x, TRUE + x)", 255),
        (r"shiftR(FALSE, x \div x)", 255),
        ("TRUE ^^ (x + TRUE)", 75),
    ] {
        next(expr, |spec| {
            for backend in BACKENDS {
                let v = check(spec, backend, &[], exit);
                assert_eq!(v["error"]["kind"], "next_evaluation", "{expr}: {v}");
                assert_eq!(counts(&v), (1, 1, 1));
                trace(&v, &[0]);
            }
        });
    }
}

#[test]
fn a_failed_cast_in_init_precedes_next() {
    model(
        "VARIABLE x\nInit == x = shiftR(1, TRUE)\nNext == x' = TRUE | x\nInv == x = 0",
        CFG,
        |spec| {
            for backend in BACKENDS {
                let v = check(spec, backend, &[], 75);
                assert_eq!(v["error"]["kind"], "init_evaluation", "{v}");
                assert_eq!(counts(&v), (0, 0, 0));
                assert!(v["trace"].is_null(), "{v}");
            }
        },
    );
}

#[test]
fn a_successor_invariant_fault_keeps_both_states() {
    model(
        r"VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x = 0 \/ (x & TRUE) = 0",
        CFG,
        |spec| {
            for backend in BACKENDS {
                let v = check(spec, backend, &[], 76);
                assert_eq!(v["error"]["invariant"], "Inv", "{v}");
                assert_eq!(counts(&v), (2, 2, 2));
                trace(&v, &[0, 1]);
            }
        },
    );
}

#[test]
fn a_wide_operand_is_never_truncated() {
    for (expr, kind) in [
        ("(2147483647 + (x+1)) & 1", "int_overflow"),
        ("shiftR(2147483648, x)", "number_too_big"),
    ] {
        next(expr, |spec| {
            for backend in BACKENDS {
                let v = check(spec, backend, &[], 1);
                assert_eq!(v["result"], "stopped", "{v}");
                assert!(
                    v["stats"].is_null() && v["trace"].is_null() && v["violation"].is_null(),
                    "{v}"
                );
                let v = check(spec, backend, &["--tlc-ints"], 255);
                assert_eq!(v["error"]["kind"], kind, "{v}");
                if kind == "int_overflow" {
                    assert_eq!(counts(&v), (1, 1, 1));
                    trace(&v, &[0]);
                } else {
                    assert!(v["stats"].is_null() && v["trace"].is_null(), "{v}");
                }
            }
        });
    }
}
