//! Packed bit-shifted symmetry canonicalization for `Field::BitSet` and larger groups
//!
//! Counts and counterexample traces were confirmed with pinned `tools/tla2tools.jar`
//! (`faafd17`) using `-workers 1 -cleanup -noGenerateSpecTE`

#[path = "../../../tests/support/reference.rs"]
mod reference;

#[path = "support/parity.rs"]
mod parity;

use std::collections::{BTreeSet, HashMap};
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use parity::{Case, Compiled, End, rustc_agrees};
use serde_json::{Value, json};
use warpspec_lir::VerifiedModule;

/// Whether the module fell back to the table-driven symmetry loop instead of packed shifts
fn uses_table_loop(m: &VerifiedModule) -> bool {
    m.consts.iter().any(|c| c.name == "SYMMETRY_IMAGES")
}

fn cli() -> PathBuf {
    let build = Command::new(env!("CARGO"))
        .args([
            "build",
            "--locked",
            "--bin",
            "warpspec",
            "--message-format=json",
        ])
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .output()
        .expect("build warpspec CLI");
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    String::from_utf8(build.stdout)
        .expect("UTF-8 cargo output")
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .find_map(|msg| msg["executable"].as_str().map(PathBuf::from))
        .expect("the compiled warpspec CLI")
}

fn assert_packed(model: &Compiled, name: &str) {
    assert!(model.lir().meta.symmetry, "{name} should keep symmetry");
    assert!(
        !uses_table_loop(model.lir()),
        "{name} should use packed symmetry canonicalization without SYMMETRY_IMAGES"
    );
    assert!(
        model.lir().intern.is_none(),
        "{name} should stay arena-free"
    );
    model.runs_on_gpus();
}

/// Single-word, multi-word, S3 (6 perms), S4 (24 perms), S5 (120 perms), identity-shift
/// bitsets inside functions, partial-width trailing leaves, and full/empty sets all take the
/// packed shift path and match TLC across LIR interp, Cranelift JIT, rustc, and GPU lowering
#[test]
fn packed_bitset_symmetry_covers_single_multiword_and_large_groups() {
    let s3 = Case::new(
        "SymBitSetS3",
        r"EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, k1, k2, k3
P == {p1, p2, p3}
K == {k1, k2, k3}
VARIABLES active, wrote, tag
Sym == Permutations(P)
Init == active = {} /\ wrote = [p \in P |-> {}] /\ tag = 0
Next ==
  \/ \E p \in P : p \notin active /\ active' = active \cup {p} /\ UNCHANGED <<wrote, tag>>
  \/ \E p \in active, k \in K :
       k \notin wrote[p] /\ wrote' = [wrote EXCEPT ![p] = @ \cup {k}] /\ tag' = (tag + 1) % 2 /\ UNCHANGED active
  \/ \E p \in active :
       wrote[p] = K /\ active' = active \ {p} /\ wrote' = [wrote EXCEPT ![p] = {}] /\ UNCHANGED tag",
        "CONSTANTS p1 = p1 p2 = p2 p3 = p3 k1 = k1 k2 = k2 k3 = k3\nINIT Init\nNEXT Next\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (330, 1541, 18));
    assert_packed(&s3, "SymBitSetS3");

    let s4 = Case::new(
        "SymBitSetS4",
        r"EXTENDS Naturals, FiniteSets, TLC
CONSTANTS p1, p2, p3, p4, none
P == {p1, p2, p3, p4}
VARIABLES s, owner, pairs
Sym == Permutations(P)
Init == s = {} /\ owner = none /\ pairs = {}
Next ==
  \/ \E p \in P : p \notin s /\ s' = s \cup {p} /\ owner' = p /\ UNCHANGED pairs
  \/ \E p \in s, q \in P :
       p # q /\ <<p, q>> \notin pairs /\ Cardinality(pairs) < 2 /\ pairs' = pairs \cup {<<p, q>>} /\ owner' = q /\ UNCHANGED s",
        "CONSTANTS p1 = p1 p2 = p2 p3 = p3 p4 = p4 none = none\nINIT Init\nNEXT Next\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (51, 162, 7));
    assert_packed(&s4, "SymBitSetS4");

    // 4 * 18 = 72 universe elements: word 0 holds bits 0..64, word 1 holds bits 64..72 beside
    // `step` and `cur`, exercising cross-word bit moves and partial trailing leaves under S4
    let multiword_s4 = Case::new(
        "SymMultiWordBitSetS4",
        r"EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, p4
P == {p1, p2, p3, p4}
Slots == 1..18
VARIABLES s, step, cur
Sym == Permutations(P)
TypeOK == s \subseteq (P \X Slots) /\ step \in 0..3 /\ cur \in P
Init == s = {} /\ step = 0 /\ cur = p1
Next ==
  /\ step < 3
  /\ \E p \in P, k \in {1, 18} :
       /\ s' = s \cup {<<p, k>>}
       /\ cur' = p
       /\ step' = step + 1",
        "CONSTANTS p1 = p1 p2 = p2 p3 = p3 p4 = p4\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (27, 81, 4));
    assert!(multiword_s4.lir().meta.words >= 2);
    assert_packed(&multiword_s4, "SymMultiWordBitSetS4");

    // empty set -> full 72-bit set -> removals across both words beside scalar `tag`
    let full_empty = Case::new(
        "SymMultiWordFullEmptyS4",
        r"EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, p4
P == {p1, p2, p3, p4}
Slots == 1..18
All == P \X Slots
VARIABLES s, tag
Sym == Permutations(P)
TypeOK == s \subseteq All /\ tag \in 0..3
Init == s = {} /\ tag = 0
Next ==
  \/ tag = 0 /\ s' = All /\ tag' = 1
  \/ tag = 1 /\ \E p \in P : s' = s \ {<<p, 18>>, <<p, 1>>} /\ tag' = 2
  \/ tag = 2 /\ \E p \in P : s' = s \ {<<p, 10>>} /\ tag' = 3",
        "CONSTANTS p1 = p1 p2 = p2 p3 = p3 p4 = p4\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (5, 10, 4));
    assert!(full_empty.lir().meta.words >= 2);
    assert_packed(&full_empty, "SymMultiWordFullEmptyS4");

    // single-word S5 (120 permutations, 119 non-identity members) stays branchless and packed
    let s5 = Case::new(
        "SymBitSetS5",
        r"EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, p4, p5
P == {p1, p2, p3, p4, p5}
VARIABLES s, x
Sym == Permutations(P)
Init == s = {} /\ x = p1
Next == \E p \in P : s' = s \cup {p} /\ x' = p",
        "CONSTANTS p1 = p1 p2 = p2 p3 = p3 p4 = p4 p5 = p5\nINIT Init\nNEXT Next\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (6, 31, 6));
    assert_eq!(s5.lir().meta.words, 1);
    assert_packed(&s5, "SymBitSetS5");

    // S3 (5 non-identity members <= BASE_MAX_MEMBERS) with 7 short queues needs 35 rename
    // loops and must stay on direct packed moves within MAX_TOTAL_UNITS
    let s3_seven_queues = Case::new(
        "SymS3SevenQueues",
        r"EXTENDS Naturals, Sequences, TLC
CONSTANTS p1, p2, p3
P == {p1, p2, p3}
VARIABLES q1, q2, q3, q4, q5, q6, q7
Sym == Permutations(P)
Init ==
  /\ q1 = <<>> /\ q2 = <<>> /\ q3 = <<>> /\ q4 = <<>>
  /\ q5 = <<>> /\ q6 = <<>> /\ q7 = <<>>
Next ==
  \/ q1 = <<>> /\ \E p \in P : q1' = <<p>> /\ UNCHANGED <<q2, q3, q4, q5, q6, q7>>
  \/ q2 = <<>> /\ \E p \in P : q2' = <<p>> /\ UNCHANGED <<q1, q3, q4, q5, q6, q7>>
  \/ q3 = <<>> /\ \E p \in P : q3' = <<p>> /\ UNCHANGED <<q1, q2, q4, q5, q6, q7>>
  \/ q4 = <<>> /\ \E p \in P : q4' = <<p>> /\ UNCHANGED <<q1, q2, q3, q5, q6, q7>>
  \/ q5 = <<>> /\ \E p \in P : q5' = <<p>> /\ UNCHANGED <<q1, q2, q3, q4, q6, q7>>
  \/ q6 = <<>> /\ \E p \in P : q6' = <<p>> /\ UNCHANGED <<q1, q2, q3, q4, q5, q7>>
  \/ q7 = <<>> /\ \E p \in P : q7' = <<p>> /\ UNCHANGED <<q1, q2, q3, q4, q5, q6>>",
        "CONSTANTS p1 = p1 p2 = p2 p3 = p3\nINIT Init\nNEXT Next\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (2795, 15016, 8));
    assert_packed(&s3_seven_queues, "SymS3SevenQueues");

    rustc_agrees(&[&s3, &s4, &multiword_s4, &full_empty, &s5, &s3_seven_queues]);
}

/// `VIEW` and multi-word groups above the unrolled member cap fall back cleanly to the
/// table-driven loop without hitting LIR budgets, preserving exact TLC counts
#[test]
fn view_and_large_multiword_group_fall_back_cleanly() {
    let view_s4 = Case::new(
        "SymBitSetViewS4",
        r"EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, p4
P == {p1, p2, p3, p4}
VARIABLES s, c
Sym == Permutations(P)
V == <<s, c>>
Init == s = {} /\ c = 0
Next == c < 2 /\ \E p \in P : s' = s \cup {p} /\ c' = c + 1",
        "CONSTANTS p1 = p1 p2 = p2 p3 = p3 p4 = p4\nINIT Init\nNEXT Next\nSYMMETRY Sym\nVIEW V\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (4, 9, 3));
    assert!(view_s4.lir().meta.view && view_s4.lir().meta.symmetry);
    assert!(uses_table_loop(view_s4.lir()));
    view_s4.runs_on_gpus();

    // 5 * 15 = 75 elements (2 words) under S5 (119 non-identity members) exceeds the
    // multi-word unroll cap and falls back cleanly to the table loop
    let multiword_s5 = Case::new(
        "SymMultiWordS5Fallback",
        r"EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, p4, p5
P == {p1, p2, p3, p4, p5}
Slots == 1..15
VARIABLES s, step
Sym == Permutations(P)
TypeOK == s \subseteq (P \X Slots) /\ step \in 0..2
Init == s = {} /\ step = 0
Next == step < 2 /\ step' = step + 1 /\ \E p \in P : s' = s \cup {<<p, 1>>, <<p, 15>>}",
        "CONSTANTS p1 = p1 p2 = p2 p3 = p3 p4 = p4 p5 = p5\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (4, 11, 3));
    assert!(multiword_s5.lir().meta.words >= 2);
    assert!(uses_table_loop(multiword_s5.lir()));
    multiword_s5.runs_on_gpus();

    // S4 (23 non-identity members > BASE_MAX_MEMBERS) with 2 queues needs 46 rename loops,
    // exceeding MAX_LARGE_GROUP_SEQ_LOOPS and falling back cleanly to SYMMETRY_IMAGES
    let s4_two_queues = Case::new(
        "SymS4TwoQueues",
        r"EXTENDS Naturals, Sequences, TLC
CONSTANTS p1, p2, p3, p4
P == {p1, p2, p3, p4}
VARIABLES q1, q2
Sym == Permutations(P)
Init == q1 = <<>> /\ q2 = <<>>
Next ==
  \/ q1 = <<>> /\ \E p \in P : q1' = <<p>> /\ UNCHANGED q2
  \/ q2 = <<>> /\ \E p \in P : q2' = <<p>> /\ UNCHANGED q1",
        "CONSTANTS p1 = p1 p2 = p2 p3 = p3 p4 = p4\nINIT Init\nNEXT Next\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (5, 17, 3));
    assert!(uses_table_loop(s4_two_queues.lir()));
    s4_two_queues.runs_on_gpus();

    rustc_agrees(&[&view_s4, &multiword_s5, &s4_two_queues]);
}

/// Every S4 orbit over a 72-bit cross-word bitset and a model scalar maps to one canonical
/// fingerprint pair, with orbit sizes dividing |S4| = 24
#[test]
fn multiword_bitset_orbits_share_exact_canonical_keys() {
    let model = Case::new(
        "SymMultiWordOrbits",
        r"EXTENDS Naturals, FiniteSets, TLC
CONSTANTS p1, p2, p3, p4
P == {p1, p2, p3, p4}
Slots == 1..18
Picked == P \X {1, 18}
VARIABLES m, cur
Sym == Permutations(P)
TypeOK == m \subseteq (P \X Slots) /\ cur \in P
Init == m \in SUBSET Picked /\ Cardinality(m) <= 2 /\ cur \in P
Next == UNCHANGED <<m, cur>>",
        "CONSTANTS p1 = p1 p2 = p2 p3 = p3 p4 = p4\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (14, 162, 1));
    assert!(model.lir().meta.words >= 2);
    assert_packed(&model, "SymMultiWordOrbits");

    let mut orbits: HashMap<(u64, u64), BTreeSet<Vec<u64>>> = HashMap::new();
    for (state, key) in model.keyed_initial_states() {
        orbits.entry(key).or_default().insert(state);
    }
    assert_eq!(orbits.len(), 14);
    assert!(
        orbits
            .values()
            .all(|orbit| [4, 12, 24].contains(&orbit.len())),
        "unexpected S4 orbit sizes: {:?}",
        orbits.values().map(BTreeSet::len).collect::<Vec<_>>()
    );
    assert_eq!(orbits.values().map(BTreeSet::len).sum::<usize>(), 148);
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
    let binary = cli();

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
    for (name, body) in [
        ("SymBitSetAsymHolds", holds_tla),
        ("SymBitSetAsymViolated", violated_tla),
        ("SymBitSetOverflowOrbit", overflow_tla),
    ] {
        let stripped = body
            .lines()
            .filter(|l| !l.starts_with("----") && !l.starts_with("===="))
            .collect::<Vec<_>>()
            .join("\n");
        let compiled = Case::new(name, &stripped, cfg)
            .compile_only()
            .unwrap_or_else(|e| panic!("{name} declined: {e:?}"));
        assert!(compiled.lir().meta.words >= 2, "{name}");
        assert_packed(&compiled, name);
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

    for backend in ["auto", "jit", "rustc"] {
        for (storage_name, storage_flags) in &storages {
            let run_cli = |name: &str, extra: &[&str]| -> CliEnd {
                let _ = fs::remove_dir_all(&spill);
                let mut cmd = Command::new(reference::checker(backend, &binary));
                cmd.current_dir(dir.path())
                    .args([
                        "check",
                        &format!("{name}.tla"),
                        &format!("{name}.cfg"),
                        "--cpu",
                        "--threads",
                        "1",
                        "--cpu-backend",
                        backend,
                        "--json",
                    ])
                    .args(storage_flags)
                    .args(extra)
                    .env("WARPSPEC_NO_GPU", "1")
                    .env("CUDA_VISIBLE_DEVICES", "");
                let out = cmd.output().expect("run warpspec CLI");
                let report: Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
                    panic!(
                        "{name} {backend} {storage_name} {extra:?} invalid JSON: {e}\nstdout: {}\nstderr: {}",
                        String::from_utf8_lossy(&out.stdout),
                        String::from_utf8_lossy(&out.stderr),
                    )
                });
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
