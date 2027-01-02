//! Direct-product `SYMMETRY` groups above 40,320 permutations: factored canonicalization
//! matches TLC on `auto`, `jit`, `rustc`, and `interp` across exact, `--compact`, and `--spill`
//! storage whenever the single owner (`warpspec_sema::symmetry::FactorSupport`) proves
//! Independence of Other Factors (IOF), uses the whole group when a coupled state fits within
//! 40,320, and otherwise stops with the exact group order (including past 64 bits) and no
//! partial answer.

use std::path::Path;

use serde_json::Value;

use crate::harness::{AUTO_COLD, counts, json, run};
use crate::support::{arg, check, write_spec};

/// Generates a subset-growth spec over disjoint symmetry sets of the given sizes.
fn disjoint_sets_spec(name: &str, sizes: &[usize]) -> (String, String) {
    let mut consts = Vec::new();
    let mut set_defs = Vec::new();
    let mut set_names = Vec::new();
    let mut perms = Vec::new();
    for (idx, &sz) in sizes.iter().enumerate() {
        let prefix = (b'a' + idx as u8) as char;
        let set_name = (b'A' + idx as u8) as char;
        let members: Vec<String> = (1..=sz).map(|k| format!("{prefix}{k}")).collect();
        set_defs.push(format!("{set_name} == {{{}}}", members.join(", ")));
        set_names.push(set_name.to_string());
        perms.push(format!("Permutations({set_name})"));
        consts.extend(members);
    }
    let tla = format!(
        "---- MODULE {name} ----\n\
         EXTENDS TLC\n\
         CONSTANTS {}\n\
         {}\n\
         S == {}\n\
         VARIABLE s\n\
         Init == s = {{}}\n\
         Next == \\E v \\in S \\ s : s' = s \\cup {{v}}\n\
         Perms == {}\n\
         ====\n",
        consts.join(", "),
        set_defs.join("\n"),
        set_names.join(" \\cup "),
        perms.join(" \\cup ")
    );
    let cfg_consts: Vec<String> = consts.iter().map(|c| format!("{c} = {c}")).collect();
    let cfg = format!(
        "CONSTANTS {}\nINIT Init\nNEXT Next\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n",
        cfg_consts.join("\n")
    );
    (tla, cfg)
}

fn assert_stopped_with_order(at: &str, code: Option<i32>, v: &Value, expected_order: &str) {
    assert_eq!(code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
    let msg = v["error"]["message"].as_str().unwrap_or("");
    assert!(
        msg.contains(expected_order),
        "{at}: expected exact order {expected_order:?} in error message, got {msg:?}\nfull: {v}"
    );
    for key in [
        "stats",
        "violation",
        "trace",
        "lasso_trace",
        "compiled_bfs",
        "stopped_bfs",
    ] {
        assert!(
            v[key].is_null(),
            "{at}: leaked {key} in stopped report: {v}"
        );
    }
    assert_eq!(v["prints"], serde_json::json!([]), "{at}: {v}");
}

fn check_all_storage(
    dir: &Path,
    name: &str,
    spec: &Path,
    cfg: &Path,
    want_counts: (u64, u64, u64),
) {
    let spill = dir.join(format!("spill-{name}"));
    for backend in [AUTO_COLD, "jit", "rustc", "interp"] {
        let storage_modes: Vec<(&str, Vec<String>)> = if backend == "interp" {
            vec![("exact", vec![])]
        } else {
            vec![
                ("exact", vec![]),
                ("compact", vec!["--compact".into(), "64".into()]),
                (
                    "spill",
                    vec![
                        "--compact".into(),
                        "64".into(),
                        "--spill".into(),
                        arg(&spill).into(),
                        "--spill-ram".into(),
                        "0".into(),
                    ],
                ),
            ]
        };
        for (storage, flags) in storage_modes {
            let _ = std::fs::remove_dir_all(&spill);
            let at = format!("{name} {backend} {storage}");
            let (code, v) = check(spec, cfg, backend, &flags);
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(&v), want_counts, "{at}: {v}");
        }
    }
}

/// The three direct-product models above 40,320 permutations match TLC on `auto`, `jit`,
/// `rustc`, and `interp` across exact, `--compact`, and `--spill` storage.
#[test]
fn large_product_groups_match_tlc_across_engines_and_storage() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, sizes, want) in [
        ("Sym553", &[5usize, 5, 3][..], (144, 937, 14)),
        ("Sym4443", &[4, 4, 4, 3][..], (500, 3751, 16)),
        ("Sym65", &[6, 5][..], (42, 232, 12)),
    ] {
        let (tla, cfg) = disjoint_sets_spec(name, sizes);
        let (spec, conf) = write_spec(dir.path(), name, &tla, &cfg);
        check_all_storage(dir.path(), name, &spec, &conf, want);
    }
}

/// Relations (`r \subseteq A \X B`) and cross-factor functions (`f \in [A -> B]`) couple
/// factors: when the whole group fits within 40,320 (`S3 x S3 = 36`), every engine uses the
/// whole group and matches TLC; when the whole group exceeds 40,320 (`S6 x S5 = 86400`),
/// every engine stops with the exact group order and no partial answer.
#[test]
fn cross_factor_relations_use_whole_group_when_small_and_stop_with_order_when_large() {
    let dir = tempfile::tempdir().expect("temp dir");

    let rel_small = r"---- MODULE CoupledRelSmall ----
EXTENDS TLC
CONSTANTS a1, a2, a3, b1, b2, b3
A == {a1, a2, a3}
B == {b1, b2, b3}
P == A \X B
VARIABLE r
Init == r = {}
Next == \E p \in P \ r : r' = r \cup {p}
Perms == Permutations(A) \cup Permutations(B)
====
";
    let cfg_small = "CONSTANTS a1 = a1 a2 = a2 a3 = a3 b1 = b1 b2 = b2 b3 = b3\n\
                     INIT Init\nNEXT Next\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n";
    let (spec, conf) = write_spec(dir.path(), "CoupledRelSmall", rel_small, cfg_small);
    check_all_storage(dir.path(), "CoupledRelSmall", &spec, &conf, (36, 163, 10));

    let fun_small = r"---- MODULE CoupledFunSmall ----
EXTENDS TLC
CONSTANTS a1, a2, a3, b1, b2, b3
A == {a1, a2, a3}
B == {b1, b2, b3}
VARIABLE f
Init == f = [a \in A |-> b1]
Next == \E a \in A, b \in B : f' = [f EXCEPT ![a] = b]
Perms == Permutations(A) \cup Permutations(B)
====
";
    let (spec, conf) = write_spec(dir.path(), "CoupledFunSmall", fun_small, cfg_small);
    check_all_storage(dir.path(), "CoupledFunSmall", &spec, &conf, (3, 30, 2));

    let cfg_big = "CONSTANTS a1 = a1 a2 = a2 a3 = a3 a4 = a4 a5 = a5 a6 = a6\n\
                   b1 = b1 b2 = b2 b3 = b3 b4 = b4 b5 = b5\n\
                   INIT Init\nNEXT Next\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n";

    let rel_big = r"---- MODULE CoupledRelBig ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5
A == {a1, a2, a3, a4, a5, a6}
B == {b1, b2, b3, b4, b5}
P == A \X B
VARIABLE r
Init == r = {}
Next == Cardinality(r) < 2 /\ \E p \in P \ r : r' = r \cup {p}
Perms == Permutations(A) \cup Permutations(B)
====
";
    let (spec, conf) = write_spec(dir.path(), "CoupledRelBig", rel_big, cfg_big);
    for backend in [AUTO_COLD, "jit", "rustc", "interp"] {
        let (code, v) = check(&spec, &conf, backend, &[]);
        assert_stopped_with_order(&format!("CoupledRelBig {backend}"), code, &v, "86400");
    }

    let fun_big = r"---- MODULE CoupledFunBig ----
EXTENDS TLC
CONSTANTS a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5
A == {a1, a2, a3, a4, a5, a6}
B == {b1, b2, b3, b4, b5}
VARIABLE f
Init == f = [a \in A |-> b1]
Next == \E a \in A, b \in B : f' = [f EXCEPT ![a] = b]
Perms == Permutations(A) \cup Permutations(B)
====
";
    let (spec, conf) = write_spec(dir.path(), "CoupledFunBig", fun_big, cfg_big);
    for backend in [AUTO_COLD, "jit", "rustc", "interp"] {
        let (code, v) = check(&spec, &conf, backend, &[]);
        assert_stopped_with_order(&format!("CoupledFunBig {backend}"), code, &v, "86400");
    }
}

/// Overlapping permutation sets merge into a single component rather than factoring: small
/// overlaps (`S3 U S3` sharing one element -> `S5`, order 120) match TLC, and large overlaps
/// (`S5 U S5` sharing one element -> `S9`, order 362880, and single `S9`) stop with `362880`.
#[test]
fn overlapping_sets_do_not_factor_and_oversize_stops_with_exact_order() {
    let dir = tempfile::tempdir().expect("temp dir");

    let small_tla = r"---- MODULE OverlapSmall ----
EXTENDS TLC
CONSTANTS a1, a2, a3, a4, a5
S == {a1, a2, a3, a4, a5}
VARIABLE s
Init == s = {}
Next == \E v \in S \ s : s' = s \cup {v}
Perms == Permutations({a1, a2, a3}) \cup Permutations({a3, a4, a5})
====
";
    let small_cfg = "CONSTANTS a1 = a1 a2 = a2 a3 = a3 a4 = a4 a5 = a5\n\
                     INIT Init\nNEXT Next\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n";
    let (spec, conf) = write_spec(dir.path(), "OverlapSmall", small_tla, small_cfg);
    check_all_storage(dir.path(), "OverlapSmall", &spec, &conf, (6, 16, 6));

    let big_cfg = "CONSTANTS a1 = a1 a2 = a2 a3 = a3 a4 = a4 a5 = a5 a6 = a6 a7 = a7 a8 = a8 a9 = a9\n\
                   INIT Init\nNEXT Next\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n";
    let overlap_big = r"---- MODULE OverlapBig ----
EXTENDS TLC
CONSTANTS a1, a2, a3, a4, a5, a6, a7, a8, a9
S == {a1, a2, a3, a4, a5, a6, a7, a8, a9}
VARIABLE s
Init == s = {}
Next == \E v \in S \ s : s' = s \cup {v}
Perms == Permutations({a1, a2, a3, a4, a5}) \cup Permutations({a5, a6, a7, a8, a9})
====
";
    let (spec, conf) = write_spec(dir.path(), "OverlapBig", overlap_big, big_cfg);
    for backend in [AUTO_COLD, "jit", "rustc", "interp"] {
        let (code, v) = check(&spec, &conf, backend, &[]);
        assert_stopped_with_order(&format!("OverlapBig {backend}"), code, &v, "362880");
    }

    let single_nine = r"---- MODULE SingleNine ----
EXTENDS TLC
CONSTANTS a1, a2, a3, a4, a5, a6, a7, a8, a9
S == {a1, a2, a3, a4, a5, a6, a7, a8, a9}
VARIABLE s
Init == s = {}
Next == \E v \in S \ s : s' = s \cup {v}
Perms == Permutations(S)
====
";
    let (spec, conf) = write_spec(dir.path(), "SingleNine", single_nine, big_cfg);
    for backend in [AUTO_COLD, "jit", "rustc", "interp"] {
        let (code, v) = check(&spec, &conf, backend, &[]);
        assert_stopped_with_order(&format!("SingleNine {backend}"), code, &v, "362880");
    }
}

/// A single generator moving two sets together stays one component (order 2, giving 10
/// distinct states rather than 9 from a spurious `S2 x S2` split), and a generator linking two
/// `S5` sets merges them into `S10` and stops with exact order `3628800`.
#[test]
fn generator_moving_two_sets_together_stays_coupled() {
    let dir = tempfile::tempdir().expect("temp dir");

    let small_tla = r"---- MODULE CoupledGenSmall ----
EXTENDS TLC
CONSTANTS a1, a2, b1, b2
S == {a1, a2, b1, b2}
Swap(x) == IF x = a1 THEN a2 ELSE IF x = a2 THEN a1 ELSE IF x = b1 THEN b2 ELSE b1
Gen == {[x \in S |-> IF id THEN x ELSE Swap(x)] : id \in BOOLEAN}
VARIABLE s
Init == s = {}
Next == \E v \in S \ s : s' = s \cup {v}
Perms == Gen
====
";
    let small_cfg = "CONSTANTS a1 = a1 a2 = a2 b1 = b1 b2 = b2\n\
                     INIT Init\nNEXT Next\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n";
    let (spec, conf) = write_spec(dir.path(), "CoupledGenSmall", small_tla, small_cfg);
    check_all_storage(dir.path(), "CoupledGenSmall", &spec, &conf, (10, 21, 5));

    let big_tla = r"---- MODULE CoupledGenBig ----
EXTENDS TLC
CONSTANTS a1, a2, a3, a4, a5, b1, b2, b3, b4, b5
A == {a1, a2, a3, a4, a5}
B == {b1, b2, b3, b4, b5}
S == A \cup B
Link == [x \in S |-> IF x = a1 THEN b1 ELSE IF x = b1 THEN a1 ELSE x]
VARIABLE s
Init == s = {}
Next == \E v \in S \ s : s' = s \cup {v}
Perms == Permutations(A) \cup Permutations(B) \cup {Link}
====
";
    let big_cfg = "CONSTANTS a1 = a1 a2 = a2 a3 = a3 a4 = a4 a5 = a5\n\
                   b1 = b1 b2 = b2 b3 = b3 b4 = b4 b5 = b5\n\
                   INIT Init\nNEXT Next\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n";
    let (spec, conf) = write_spec(dir.path(), "CoupledGenBig", big_tla, big_cfg);
    for backend in [AUTO_COLD, "jit", "rustc", "interp"] {
        let (code, v) = check(&spec, &conf, backend, &[]);
        assert_stopped_with_order(&format!("CoupledGenBig {backend}"), code, &v, "3628800");
    }
}

/// Asymmetric invariants and invariant violations with exact traces under factored symmetry
/// (`S6 x S5 = 86400`) agree with TLC across exact, `--compact`, `--spill`, and tight `--slots`.
#[test]
fn asymmetric_invariant_and_violation_trace_under_factored_symmetry() {
    let dir = tempfile::tempdir().expect("temp dir");
    let consts = "CONSTANTS a1 = a1 a2 = a2 a3 = a3 a4 = a4 a5 = a5 a6 = a6\n\
                  b1 = b1 b2 = b2 b3 = b3 b4 = b4 b5 = b5\n";

    // Asymmetric invariant holding on the first orbit representative kept by TLC
    let asym_ok = r"---- MODULE AsymInvBig ----
EXTENDS Naturals, FiniteSets, TLC
CONSTANTS a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5
A == {a1, a2, a3, a4, a5, a6}
B == {b1, b2, b3, b4, b5}
S == A \cup B
VARIABLE s
Init == s = {}
Next == Cardinality(s) < 2 /\ \E v \in S \ s : s' = s \cup {v}
Perms == Permutations(A) \cup Permutations(B)
AsymOk == (Cardinality(s \cap A) = 1 => a1 \in s) /\ (Cardinality(s \cap B) = 1 => b1 \in s)
====
";
    let cfg_ok = format!(
        "{consts}INIT Init\nNEXT Next\nSYMMETRY Perms\nINVARIANT AsymOk\nCHECK_DEADLOCK FALSE\n"
    );
    let (spec, conf) = write_spec(dir.path(), "AsymInvBig", asym_ok, &cfg_ok);
    check_all_storage(dir.path(), "AsymInvBig", &spec, &conf, (6, 32, 3));

    // Tight slots under --compact and --spill never treat a dropped copy as a new failing orbit
    let spill = dir.path().join("spill-asym-tight");
    for backend in ["jit", "rustc"] {
        for (label, extra) in [
            ("exact-tight", vec!["--slots", "4"]),
            ("compact-tight", vec!["--compact", "64", "--slots", "4"]),
            (
                "spill-tight",
                vec![
                    "--compact",
                    "64",
                    "--spill",
                    arg(&spill),
                    "--spill-ram",
                    "0",
                    "--slots",
                    "4",
                ],
            ),
        ] {
            let _ = std::fs::remove_dir_all(&spill);
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            args.extend_from_slice(&extra);
            let out = run(&args);
            let v = json(&out);
            let at = format!("AsymInvBig {backend} {label}");
            let ok =
                out.status.code() == Some(0) && v["result"] == "ok" && counts(&v) == (6, 32, 3);
            let full = out.status.code() == Some(1)
                && v["result"] == "stopped"
                && v["error"]["kind"] == "capacity";
            assert!(
                ok || full,
                "{at}: unexpected result ({:?}): {v}",
                out.status.code()
            );
        }
    }

    // Violation with exact TLC counterexample trace under S6 x S5 (86400)
    let viol_tla = r"---- MODULE ViolBig ----
EXTENDS FiniteSets, TLC
CONSTANTS a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5
A == {a1, a2, a3, a4, a5, a6}
B == {b1, b2, b3, b4, b5}
S == A \cup B
VARIABLE s
Init == s = {}
Next == \E v \in S \ s : s' = s \cup {v}
Perms == Permutations(A) \cup Permutations(B)
Safe == ~(Cardinality(s \cap A) = 2 /\ Cardinality(s \cap B) = 1)
====
";
    let cfg_viol = format!(
        "{consts}INIT Init\nNEXT Next\nSYMMETRY Perms\nINVARIANT Safe\nCHECK_DEADLOCK FALSE\n"
    );
    let (spec, conf) = write_spec(dir.path(), "ViolBig", viol_tla, &cfg_viol);
    let want_trace = vec![
        serde_json::json!({"s": []}),
        serde_json::json!({"s": ["a1"]}),
        serde_json::json!({"s": ["a1", "a2"]}),
        serde_json::json!({"s": ["a1", "a2", "b1"]}),
    ];
    let spill_v = dir.path().join("spill-viol");
    for backend in [AUTO_COLD, "jit", "rustc", "interp"] {
        let modes: Vec<(&str, Vec<String>)> = if backend == "interp" {
            vec![("exact", vec![])]
        } else {
            vec![
                ("exact", vec![]),
                ("compact", vec!["--compact".into(), "64".into()]),
                (
                    "spill",
                    vec![
                        "--compact".into(),
                        "64".into(),
                        "--spill".into(),
                        arg(&spill_v).into(),
                        "--spill-ram".into(),
                        "0".into(),
                    ],
                ),
            ]
        };
        for (storage, flags) in modes {
            let _ = std::fs::remove_dir_all(&spill_v);
            let at = format!("ViolBig {backend} {storage}");
            let (code, v) = check(&spec, &conf, backend, &flags);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["result"], "violation", "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Safe", "{at}: {v}");
            assert_eq!(counts(&v), (8, 37, 4), "{at}: {v}");
            let got_trace: Vec<Value> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("{at}: missing trace: {v}"))
                .iter()
                .map(|s| s["vars"].clone())
                .collect();
            assert_eq!(got_trace, want_trace, "{at}: {v}");
        }
    }
}

/// 64 swapped pairs have exact group order 2^64 = 18446744073709551616 (past `usize`):
/// a separable 64-pair BitSet model answers on every engine, and a coupled 64-pair model stops
/// with the exact 64-bit-overflowing order `18446744073709551616`.
#[test]
fn a_symmetry_past_usize_answers_when_separable_and_reports_exact_order_when_coupled() {
    let dir = tempfile::tempdir().expect("temp dir");
    let pairs: Vec<(String, String)> = (1..=64)
        .map(|i| (format!("a{i}"), format!("b{i}")))
        .collect();
    let names: Vec<&str> = pairs
        .iter()
        .flat_map(|(a, b)| [a.as_str(), b.as_str()])
        .collect();
    let perms: Vec<String> = pairs
        .iter()
        .map(|(a, b)| format!("Permutations({{{a}, {b}}})"))
        .collect();
    let consts_cfg: Vec<String> = names.iter().map(|n| format!("{n} = {n}")).collect();
    let cfg = format!(
        "CONSTANTS {}\nINIT Init\nNEXT Next\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n",
        consts_cfg.join("\n")
    );

    // Separable 64-pair BitSet: {} plus 64 distinct pair orbits -> 65 distinct, 129 generated, depth 2
    let sep_tla = format!(
        "---- MODULE FactorOrderSep ----\n\
         EXTENDS TLC\n\
         CONSTANTS {}\n\
         S == {{{}}}\n\
         VARIABLE s\n\
         Init == s = {{}}\n\
         Next == s = {{}} /\\ \\E v \\in S : s' = {{v}}\n\
         Perms == {}\n\
         ====\n",
        names.join(", "),
        names.join(", "),
        perms.join(" \\cup ")
    );
    let (spec, conf) = write_spec(dir.path(), "FactorOrderSep", &sep_tla, &cfg);
    check_all_storage(dir.path(), "FactorOrderSep", &spec, &conf, (65, 129, 2));

    // Coupled 64-pair relation: couples factors 0 and 1, must stop with exact 2^64 order
    let coupled_tla = format!(
        "---- MODULE FactorOrderCoupled ----\n\
         EXTENDS TLC\n\
         CONSTANTS {}\n\
         VARIABLE r\n\
         Init == r = {{}}\n\
         Next == r = {{}} /\\ \\E p \\in {{a1, b1}} \\X {{a2, b2}} : r' = {{p}}\n\
         Perms == {}\n\
         ====\n",
        names.join(", "),
        perms.join(" \\cup ")
    );
    let (spec, conf) = write_spec(dir.path(), "FactorOrderCoupled", &coupled_tla, &cfg);
    for backend in [AUTO_COLD, "jit", "rustc", "interp"] {
        let (code, v) = check(&spec, &conf, backend, &[]);
        assert_stopped_with_order(
            &format!("FactorOrderCoupled {backend}"),
            code,
            &v,
            "18446744073709551616",
        );
    }
}
