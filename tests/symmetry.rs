//! Full symmetric group function canonicalization under exact, `--compact`, and `--spill`
//! storage modes with both symmetric and asymmetric invariants.

#[path = "support/harness.rs"]
mod harness;
#[path = "../crates/gen/tests/support/parity.rs"]
mod parity;
#[path = "support/pipeline.rs"]
mod pipeline;

use std::fs;
use std::path::Path;

use harness::{active_backends, cache_dir, counts, json, run, tier0, warpspec};
use pipeline::Fixture;
use serde_json::{Value, json};
use warpspec_gen::pipeline::{CompileOptions, CompileRequest, CompileTarget, EffectGrant};
use warpspec_lir::VerifiedModule;

/// Writes `<name>.tla` and `<name>.cfg` inside `dir` and returns the `.tla` path
fn write_spec(dir: &Path, name: &str, body: &str, cfg: &str) -> std::path::PathBuf {
    let spec = dir.join(format!("{name}.tla"));
    std::fs::write(
        &spec,
        format!("---- MODULE {name} ----\nEXTENDS Naturals, TLC\n{body}\n====\n"),
    )
    .unwrap();
    std::fs::write(spec.with_extension("cfg"), format!("{cfg}\n")).unwrap();
    spec
}

#[test]
fn full_symmetric_function_canonicalization_agrees_across_storage_modes() {
    // S_4 over a total function N -> 0..3: C(4 + 4 - 1, 4) = 35 distinct orbits
    let orbits_body = r"CONSTANT N
VARIABLE f
Sym == Permutations(N)
Init == f = [n \in N |-> 0]
Next == \E n \in N : f' = [f EXCEPT ![n] = (@ + 1) % 4]
Inv == \A n \in N : f[n] \in 0..3";
    let orbits_cfg =
        "CONSTANT N = {n1, n2, n3, n4}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv";

    // symmetric Next [1,0,0,0] -> [2,0,0,0] with asymmetric invariant violated on n1
    let asym_hit_body = r"CONSTANT N, n1, n2, n3, n4
VARIABLE f
Sym == Permutations(N)
Init == f = [n \in N |-> IF n = n1 THEN 1 ELSE 0]
Next == \E n \in N : f[n] = 1 /\ f' = [f EXCEPT ![n] = 2]
Inv == f[n1] < 2";
    let asym_cfg = "CONSTANT N = {n1, n2, n3, n4}\nCONSTANT n1 = n1\nCONSTANT n2 = n2\nCONSTANT n3 = n3\nCONSTANT n4 = n4\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE";

    // same transition with asymmetric invariant on n4 (must pass even though sorted canon moves 2 into slot 3)
    let asym_pass_body = r"CONSTANT N, n1, n2, n3, n4
VARIABLE f
Sym == Permutations(N)
Init == f = [n \in N |-> IF n = n1 THEN 1 ELSE 0]
Next == \E n \in N : f[n] = 1 /\ f' = [f EXCEPT ![n] = 2]
Inv == f[n4] < 2";

    let dir = tempfile::tempdir().unwrap();
    let orbits_spec = write_spec(dir.path(), "SymSortOrbits", orbits_body, orbits_cfg);
    let asym_hit_spec = write_spec(dir.path(), "SymSortAsymHit", asym_hit_body, asym_cfg);
    let asym_pass_spec = write_spec(dir.path(), "SymSortAsymPass", asym_pass_body, asym_cfg);

    let run_check = |spec: &Path, extra: &[&str]| {
        let mut args = vec!["check", "--json", spec.to_str().unwrap()];
        args.extend_from_slice(extra);
        run(&args)
    };

    // establish interpreter ground truth for counts on the passing cases
    let interp_orbits = json(&run_check(&orbits_spec, &["--cpu-backend", "interp"]));
    assert_eq!(interp_orbits["exit_code"], 0);
    let orbits_counts = counts(&interp_orbits);
    assert_eq!(orbits_counts.0, 35);

    let interp_asym_pass = json(&run_check(&asym_pass_spec, &["--cpu-backend", "interp"]));
    assert_eq!(interp_asym_pass["exit_code"], 0);
    let asym_pass_counts = counts(&interp_asym_pass);
    assert_eq!(asym_pass_counts.0, 2);

    let interp_asym_hit = json(&run_check(&asym_hit_spec, &["--cpu-backend", "interp"]));
    assert_eq!(interp_asym_hit["exit_code"], 12);
    assert_eq!(interp_asym_hit["violation"]["property"], "Inv");

    for threads in ["1", "4"] {
        let spill_orbits = dir.path().join(format!("spill-orbits-{threads}"));
        let spill_hit = dir.path().join(format!("spill-hit-{threads}"));
        let spill_pass = dir.path().join(format!("spill-pass-{threads}"));

        for (mode, spec, spill_dir, want_exit, want_counts) in [
            ("exact", &orbits_spec, None, 0, Some(orbits_counts)),
            ("compact", &orbits_spec, None, 0, Some(orbits_counts)),
            (
                "spill",
                &orbits_spec,
                Some(&spill_orbits),
                0,
                Some(orbits_counts),
            ),
            ("exact", &asym_hit_spec, None, 12, None),
            ("compact", &asym_hit_spec, None, 12, None),
            ("spill", &asym_hit_spec, Some(&spill_hit), 12, None),
            ("exact", &asym_pass_spec, None, 0, Some(asym_pass_counts)),
            ("compact", &asym_pass_spec, None, 0, Some(asym_pass_counts)),
            (
                "spill",
                &asym_pass_spec,
                Some(&spill_pass),
                0,
                Some(asym_pass_counts),
            ),
        ] {
            let mut args = vec!["--cpu-backend", "jit", "--threads", threads];
            let spill_str;
            match mode {
                "exact" => {}
                "compact" => args.extend(["--compact", "1024"]),
                "spill" => {
                    spill_str = spill_dir.unwrap().to_str().unwrap().to_owned();
                    args.extend(["--compact", "64", "--spill", &spill_str, "--spill-ram", "0"]);
                }
                _ => unreachable!(),
            }
            let out = run_check(spec, &args);
            assert_eq!(
                out.status.code(),
                Some(want_exit),
                "{spec:?} mode={mode} threads={threads}: {out:?}"
            );
            let report = json(&out);
            if let Some(expected) = want_counts {
                assert_eq!(
                    counts(&report),
                    expected,
                    "{spec:?} mode={mode} threads={threads}: {report}"
                );
            } else {
                assert_eq!(
                    report["violation"]["property"], "Inv",
                    "{spec:?} mode={mode} threads={threads}: {report}"
                );
            }
        }
    }
}

#[test]
fn directed_edges_keep_their_endpoints_and_the_concrete_witness() {
    let dir = tempfile::tempdir().unwrap();
    let body = r"CONSTANTS Nodes, A, B
VARIABLE f
Sym == Permutations(Nodes)
Init == f = [i,j \in Nodes |-> FALSE]
Next == \E i,j \in Nodes : f' = [f EXCEPT ![i,j] = ~@]
TypeOK == f \in [Nodes \X Nodes -> BOOLEAN]
Asym == ~f[<<B,A>>]";
    let cfg = "CONSTANTS Nodes = {a,b,c} A = a B = b\nINIT Init\nNEXT Next\nSYMMETRY Sym\nINVARIANT TypeOK";
    // the first off-diagonal edge breaks Asym, even when its successor is discarded
    for (name, checks, expected) in [
        ("Edges", "", (104, 937, 10)),
        ("Concrete", "INVARIANT Asym", (3, 3, 2)),
        ("Discarded", "INVARIANT Asym\nCONSTRAINT Asym", (2, 3, 2)),
    ] {
        let spec = write_spec(dir.path(), name, body, &format!("{cfg}\n{checks}"));
        for backend in crate::harness::active_backends(&["interp", "auto", "jit", "rustc"]) {
            let spill = dir.path().join(format!("{name}-{backend}"));
            for storage in [
                &[][..],
                &["--compact", "64"],
                &[
                    "--compact",
                    "64",
                    "--spill",
                    spill.to_str().unwrap(),
                    "--spill-ram",
                    "0",
                ],
            ] {
                let mut args = vec![
                    "check",
                    "--json",
                    "--cpu",
                    "--threads",
                    "1",
                    "--cpu-backend",
                    backend,
                    spec.to_str().unwrap(),
                ];
                args.extend_from_slice(storage);
                let out = run(&args);
                let report = json(&out);
                if backend == "interp" && !storage.is_empty() {
                    assert_eq!(out.status.code(), Some(1), "{report}");
                    assert_eq!(report["error"]["reason"], "unsupported");
                    assert!(report["stats"].is_null() && report["compiled_bfs"].is_null());
                    continue;
                }
                let exit = if checks.is_empty() { 0 } else { 12 };
                assert_eq!(out.status.code(), Some(exit), "{args:?}: {report}");
                assert_eq!(
                    report["cpu_backend"],
                    if backend == "auto" { "jit" } else { backend }
                );
                if backend != "interp" || exit == 0 {
                    assert_eq!(counts(&report), expected, "{args:?}: {report}");
                }
                if exit == 0 {
                    assert_eq!(report["result"], "ok");
                    continue;
                }
                assert_eq!(report["violation"]["property"], "Asym");
                let trace = report["trace"].as_array().unwrap();
                assert_eq!(trace.len(), 2);
                assert_eq!(trace[1]["pruned"] == true, name == "Discarded");
                for (step, state) in trace.iter().enumerate() {
                    let edges = state["vars"]["f"].as_array().unwrap();
                    assert_eq!(edges.len(), 9);
                    for (i, edge) in edges.iter().enumerate() {
                        let nodes = ["a", "b", "c"];
                        let pair = [nodes[i / 3], nodes[i % 3]];
                        assert_eq!(
                            *edge,
                            serde_json::json!([pair, step == 1 && pair == ["b", "a"]])
                        );
                    }
                }
            }
        }
    }
}

fn uses_table_loop(m: &VerifiedModule) -> bool {
    m.consts.iter().any(|c| c.name == "SYMMETRY_IMAGES")
}

#[derive(Debug, PartialEq)]
enum CliEnd {
    Ok((u64, u64, u64)),
    Violates(String, (u64, u64, u64), Vec<Value>),
    Full,
}

fn parse_cli_end(code: Option<i32>, report: &Value) -> CliEnd {
    match (code, report["result"].as_str()) {
        (Some(0), Some("ok")) => CliEnd::Ok((
            report["stats"]["distinct"].as_u64().expect("distinct"),
            report["stats"]["generated"].as_u64().expect("generated"),
            report["stats"]["depth"].as_u64().expect("depth"),
        )),
        (Some(12), Some("violation")) => {
            let counts = if !report["stopped_bfs"].is_null() {
                &report["stopped_bfs"]
            } else {
                &report["compiled_bfs"]
            };
            CliEnd::Violates(
                report["violation"]["property"]
                    .as_str()
                    .expect("property")
                    .to_owned(),
                (
                    counts["distinct"].as_u64().expect("violation distinct"),
                    counts["generated"].as_u64().expect("violation generated"),
                    counts["depth"].as_u64().expect("violation depth"),
                ),
                report["trace"]
                    .as_array()
                    .expect("trace")
                    .iter()
                    .map(|s| s["tla"].clone())
                    .collect(),
            )
        }
        (Some(1), Some("stopped")) if report["error"]["kind"] == "capacity" => CliEnd::Full,
        _ => panic!("unexpected CLI outcome ({code:?}): {report}"),
    }
}

/// Asymmetric invariants over single- and multi-word `BitSet` states under S4 agree across
/// `auto`, `jit`, and `rustc` and across exact, `--compact`, and `--spill` storage modes
/// (including tight `--slots` tables)
#[test]
fn asymmetric_invariants_with_bitsets_agree_across_backends_and_storage() {
    let holds_tla = r"---- MODULE SymBitSetAsymHolds ----
EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, p4
P == {p1, p2, p3, p4}
All == {<<p, k>> : p \in P, k \in 1..18}
Base == {<<p, k>> : p \in P, k \in 1..17}
VARIABLES q, s, m
Sym == Permutations(P)
TypeOK == q \in 0..2 /\ s \subseteq P /\ m \subseteq All
Init == q \in 0..1 /\ s = {} /\ m = Base
Next ==
  \/ q = 0 /\ q' = 2 /\ s' = {p1} /\ m' = Base \cup {<<p1, 18>>}
  \/ q = 1 /\ q' = 2 /\ \E p \in {p2, p3, p4} : s' = {p} /\ m' = Base \cup {<<p, 18>>}
AsymInv == p2 \notin s /\ <<p4, 18>> \notin m
====
";
    let violated_tla = r"---- MODULE SymBitSetAsymViolated ----
EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, p4
P == {p1, p2, p3, p4}
All == {<<p, k>> : p \in P, k \in 1..18}
Base == {<<p, k>> : p \in P, k \in 1..17}
VARIABLES step, s, m
Sym == Permutations(P)
TypeOK == step \in 0..2 /\ s \subseteq P /\ m \subseteq All
Init == step = 0 /\ s = {p1} /\ m = Base \cup {<<p1, 18>>}
Next ==
  /\ step = 0
  /\ step' = 1
  /\ \E p \in {p2, p3, p4} : s' = {p} /\ m' = Base \cup {<<p, 18>>}
AsymInv == s = {p1} /\ <<p1, 18>> \in m
====
";
    let overflow_tla = r"---- MODULE SymBitSetOverflowOrbit ----
EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, p4
P == {p1, p2, p3, p4}
All == {<<p, k>> : p \in P, k \in 1..18}
Base == {<<p, k>> : p \in P, k \in 1..17}
VARIABLES q, i, s, m
Sym == Permutations(P)
TypeOK == q \in 0..2 /\ i \in 0..3 /\ s \subseteq P /\ m \subseteq All
Init == q \in 0..1 /\ i = 0 /\ s = {} /\ m = Base
Wide == q = 0 /\ q' = 2 /\ i' \in 1..3 /\ s' = {p1} /\ m' = Base \cup {<<p1, 18>>}
Copy == q = 1 /\ q' = 2 /\ i' = 3 /\ s' = {p4} /\ m' = Base \cup {<<p4, 18>>}
Next == Wide \/ Copy
AsymInv == p4 \notin s /\ <<p4, 18>> \notin m
====
";
    let cfg = "CONSTANTS p1 = p1 p2 = p2 p3 = p3 p4 = p4\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT AsymInv\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";

    // confirm all three specs compile onto the packed multi-word bitset symmetry path
    for (name, tla) in [
        ("SymBitSetAsymHolds", holds_tla),
        ("SymBitSetAsymViolated", violated_tla),
        ("SymBitSetOverflowOrbit", overflow_tla),
    ] {
        let body = tla
            .lines()
            .filter(|l| !l.starts_with("----") && !l.starts_with("===="))
            .collect::<Vec<_>>()
            .join("\n");
        let compiled = parity::Case::new(name, &body, cfg)
            .compile_only()
            .unwrap_or_else(|e| panic!("{name} declined: {e:?}"));
        let lir = compiled.lir();
        assert!(lir.meta.words >= 2, "{name}");
        assert!(lir.meta.symmetry, "{name} should keep symmetry");
        assert!(
            !uses_table_loop(lir),
            "{name} should use packed symmetry canonicalization without SYMMETRY_IMAGES"
        );
        assert!(lir.intern.is_none(), "{name} should stay arena-free");
        compiled.runs_on_gpus();
    }

    let dir = tempfile::tempdir().expect("tempdir");
    let spill = dir.path().join("spill");
    let spill_str = spill.to_str().expect("UTF-8 spill path").to_owned();
    for (name, tla) in [
        ("SymBitSetAsymHolds", holds_tla),
        ("SymBitSetAsymViolated", violated_tla),
        ("SymBitSetOverflowOrbit", overflow_tla),
    ] {
        fs::write(dir.path().join(format!("{name}.tla")), tla).expect("write tla");
        fs::write(dir.path().join(format!("{name}.cfg")), cfg).expect("write cfg");
    }

    let mut reference_violated: Option<CliEnd> = None;

    let storages: [(&str, Vec<&str>); 3] = [
        ("exact", vec![]),
        ("compact", vec!["--compact", "64"]),
        (
            "spill",
            vec!["--compact", "64", "--spill", &spill_str, "--spill-ram", "0"],
        ),
    ];

    for backend in active_backends(&["auto", "jit", "rustc"]) {
        for (storage_name, storage_flags) in &storages {
            let run_cli = |name: &str, extra: &[&str]| -> CliEnd {
                let _ = fs::remove_dir_all(&spill);
                let mut cmd = tier0(&[
                    "check",
                    &format!("{name}.tla"),
                    &format!("{name}.cfg"),
                    "--cpu",
                    "--threads",
                    "1",
                    "--cpu-backend",
                    backend,
                    "--json",
                ]);
                cmd.current_dir(dir.path())
                    .args(storage_flags)
                    .args(extra)
                    .env("WARPSPEC_NO_GPU", "1")
                    .env("CUDA_VISIBLE_DEVICES", "")
                    .env("WARPSPEC_CACHE_DIR", cache_dir());
                let out = cmd.output().expect("run warpspec CLI");
                let report = json(&out);
                parse_cli_end(out.status.code(), &report)
            };

            let got_holds = run_cli("SymBitSetAsymHolds", &[]);
            assert_eq!(
                got_holds,
                CliEnd::Ok((3, 6, 2)),
                "SymBitSetAsymHolds {backend} {storage_name}"
            );

            for slots in [&[][..], &["--slots", "4"], &["--slots", "2"]] {
                let got_viol = run_cli("SymBitSetAsymViolated", slots);
                match &got_viol {
                    CliEnd::Violates(prop, counts, trace) => {
                        assert_eq!(prop, "AsymInv");
                        assert_eq!(
                            *counts,
                            (2, 2, 2),
                            "SymBitSetAsymViolated counts {backend} {storage_name} {slots:?}"
                        );
                        assert_eq!(trace.len(), 2);
                        assert_eq!(trace[0]["step"], json!("0"));
                        assert_eq!(trace[0]["s"], json!("{p1}"));
                        let m0 = trace[0]["m"].as_str().expect("m0");
                        assert!(m0.contains("<<p1, 18>>") && !m0.contains("<<p2, 18>>"));
                        assert_eq!(trace[1]["step"], json!("1"));
                        assert_eq!(trace[1]["s"], json!("{p2}"));
                        let m1 = trace[1]["m"].as_str().expect("m1");
                        assert!(m1.contains("<<p2, 18>>") && !m1.contains("<<p1, 18>>"));
                        if let Some(want) = &reference_violated {
                            assert_eq!(
                                &got_viol, want,
                                "SymBitSetAsymViolated {backend} {storage_name} {slots:?}"
                            );
                        } else {
                            reference_violated = Some(got_viol);
                        }
                    }
                    CliEnd::Full if *storage_name == "spill" && !slots.is_empty() => {}
                    other => panic!(
                        "SymBitSetAsymViolated {backend} {storage_name} {slots:?}: {other:?}"
                    ),
                }

                let got_over = run_cli("SymBitSetOverflowOrbit", slots);
                if slots.is_empty() {
                    assert_eq!(
                        got_over,
                        CliEnd::Ok((5, 6, 2)),
                        "SymBitSetOverflowOrbit {backend} {storage_name}"
                    );
                } else {
                    assert!(
                        got_over == CliEnd::Ok((5, 6, 2)) || got_over == CliEnd::Full,
                        "SymBitSetOverflowOrbit {backend} {storage_name} {slots:?}: {got_over:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn full_symmetric_function_canonicalization_matches_interpreter() {
    let orbits = (
        "SymFunOrbits",
        r"CONSTANT N
VARIABLE f
Sym == Permutations(N)
Init == f = [n \in N |-> 0]
Next == \E n \in N : f' = [f EXCEPT ![n] = (@ + 1) % 3]",
        "CONSTANT N = {n1, n2, n3}\nSYMMETRY Sym\nINIT Init\nNEXT Next",
    );
    let asym_hit = (
        "SymFunAsymHit",
        r"CONSTANT N, n1, n2, n3
VARIABLE f
Sym == Permutations(N)
Init == f = [n \in N |-> IF n = n1 THEN 1 ELSE 0]
Next == \E n \in N : f[n] = 1 /\ f' = [f EXCEPT ![n] = 2]
Inv == f[n1] < 2",
        "CONSTANT N = {n1, n2, n3}\nCONSTANT n1 = n1\nCONSTANT n2 = n2\nCONSTANT n3 = n3\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE",
    );
    let asym_pass = (
        "SymFunAsymPass",
        r"CONSTANT N, n1, n2, n3
VARIABLE f
Sym == Permutations(N)
Init == f = [n \in N |-> IF n = n1 THEN 1 ELSE 0]
Next == \E n \in N : f[n] = 1 /\ f' = [f EXCEPT ![n] = 2]
Inv == f[n3] < 2",
        "CONSTANT N = {n1, n2, n3}\nCONSTANT n1 = n1\nCONSTANT n2 = n2\nCONSTANT n3 = n3\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE",
    );
    let with_view = (
        "SymFunView",
        r"CONSTANT N
VARIABLE f
Sym == Permutations(N)
Init == f = [n \in N |-> 0]
Next == \E n \in N : f' = [f EXCEPT ![n] = (@ + 1) % 3]
V == f",
        "CONSTANT N = {n1, n2, n3}\nSYMMETRY Sym\nVIEW V\nINIT Init\nNEXT Next",
    );
    let wrap = |name: &str, body: &str| {
        format!("---- MODULE {name} ----\nEXTENDS Naturals, TLC\n{body}\n====\n")
    };
    let req = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let orbits_pkg = Fixture::load(orbits.0, &wrap(orbits.0, orbits.1), orbits.2)
        .unwrap()
        .compile(req, CompileOptions::default())
        .unwrap();
    assert!(
        !uses_table_loop(orbits_pkg.lir().unwrap()),
        "expected S_3 sorting network without SYMMETRY_IMAGES table"
    );
    let view_pkg = Fixture::load(with_view.0, &wrap(with_view.0, with_view.1), with_view.2)
        .unwrap()
        .compile(req, CompileOptions::default())
        .unwrap();
    assert!(
        uses_table_loop(view_pkg.lir().unwrap()),
        "expected VIEW + SYMMETRY to use TLC-ordered group loop"
    );
    for ((name, body, cfg), expected_exit, expected_distinct) in [
        (orbits, 0, Some(10)),
        (asym_hit, 12, None),
        (asym_pass, 0, Some(2)),
        (with_view, 0, Some(10)),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let spec = write_spec(dir.path(), name, body, cfg);
        let mut results = Vec::new();
        for backend in ["jit", "interp"] {
            let out = warpspec(&[
                "check",
                "--json",
                "--cpu-backend",
                backend,
                spec.to_str().unwrap(),
            ])
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .output()
            .unwrap();
            assert_eq!(
                out.status.code(),
                Some(expected_exit),
                "{name} ({backend}): {out:?}"
            );
            let r = json(&out);
            if let Some(d) = expected_distinct {
                assert_eq!(r["stats"]["distinct"], d, "{name} ({backend}): {r}");
            } else {
                assert_eq!(r["violation"]["property"], "Inv", "{name} ({backend}): {r}");
            }
            results.push(r);
        }
        if expected_distinct.is_some() {
            assert_eq!(
                results[0]["stats"]["generated"], results[1]["stats"]["generated"],
                "{name}: generated mismatch"
            );
        }
    }
}
