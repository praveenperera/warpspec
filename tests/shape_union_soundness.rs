//! A union whose operand is a set in some states and a model value in others. The compiler
//! once took its values to be those of either operand alone, so a comparison with the set the
//! union really gives folded to a constant: an invariant TLC finds violated passed, a deadlock
//! was missed and states were left out. The other operators whose operand may be of two kinds are
//! checked beside it. TLC gave every exit code and count here

#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, warpspec};
use serde_json::Value;
use std::{fs, path::Path};

/// Every engine and storage mode, each forced so that no other one answers for it
fn runs() -> Vec<(&'static str, &'static str, &'static [&'static str])> {
    harness::active_rows(
        [
            ("interp", "interp", &[][..]),
            ("jit", "jit", &[]),
            ("rustc", "rustc", &[]),
            ("jit --compact", "jit", &["--compact", "1048576"]),
            ("jit --spill", "jit", &["--spill", "spill"]),
            ("rustc --compact", "rustc", &["--compact", "1048576"]),
            ("auto cold", AUTO_COLD, &[]),
        ],
        |run| run.1,
    )
}

struct Tlc {
    exit: i32,
    generated: u64,
    distinct: u64,
}

fn check(dir: &Path, (label, backend, options): (&str, &str, &[&str]), want: &Tlc) -> Value {
    let dir = dir.join(label.replace(' ', "-"));
    fs::create_dir(&dir).unwrap();
    for file in ["M.tla", "M.cfg"] {
        fs::copy(dir.with_file_name(file), dir.join(file)).unwrap();
    }
    let out = warpspec(&[
        "check",
        "M.tla",
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ])
    .args(["--threads", "1"])
    .args(options)
    .current_dir(&dir)
    .output()
    .unwrap();
    let v = json(&out);
    assert_eq!(out.status.code(), Some(want.exit), "{label}: {v}");
    if backend != AUTO_COLD {
        assert_eq!(v["cpu_backend"], backend, "{label}: {v}");
    }
    let (distinct, generated, _) = counts(&v);
    assert_eq!(
        (generated, distinct),
        (want.generated, want.distinct),
        "{label}: {v}"
    );
    v
}

fn check_all(body: &str, cfg: &str, want: &Tlc, witness: impl Fn(&str, &Value)) {
    let dir = tempfile::tempdir().unwrap();
    let module =
        format!("---- MODULE M ----\nEXTENDS Integers, Sequences\nCONSTANT None\n{body}\n====\n");
    fs::write(dir.path().join("M.tla"), module).unwrap();
    let cfg = format!("INIT Init\nNEXT Next\nCONSTANT None = None\n{cfg}\n");
    fs::write(dir.path().join("M.cfg"), cfg).unwrap();
    for run in runs() {
        let v = check(dir.path(), run, want);
        witness(run.0, &v);
    }
}

fn last<'a>(label: &str, v: &'a Value) -> &'a Value {
    let state = v["trace"].as_array().and_then(|t| t.last());
    &state.unwrap_or_else(|| panic!("{label}: no trace in {v}"))["vars"]
}

#[test]
fn an_invariant_the_union_violates_fails() {
    check_all(
        r"VARIABLES p, k, q
w == IF p = 0 THEN None ELSE {p}
Init == p \in 0..2 /\ k = 0 /\ q \in 0..9
Next == k < 2000 /\ k' = k + 1 /\ p' \in 0..2 /\ q' = (q * 3 + p) % 10
Inv == (p # 0 /\ k = 2000 - 5) => (w \cup {3}) # {2,3}",
        "INVARIANT Inv\nCHECK_DEADLOCK FALSE",
        &Tlc {
            exit: 12,
            generated: 179_493,
            distinct: 59_853,
        },
        |label, v| {
            assert_eq!(v["trace"].as_array().map(Vec::len), Some(1996), "{label}");
            let vars = last(label, v);
            assert_eq!((&vars["p"], &vars["k"]), (&2.into(), &1995.into()));
        },
    );
}

#[test]
fn a_step_the_union_disables_deadlocks() {
    check_all(
        r"VARIABLES p, k
w == IF p = 0 THEN None ELSE {p}
Init == p \in 0..2 /\ k = 0
Next == \/ k < 3 /\ k' = k + 1 /\ p' \in 1..2
        \/ k = 3 /\ (w \cup {3}) # {2,3} /\ k' = k /\ p' = p",
        "",
        &Tlc {
            exit: 11,
            generated: 18,
            distinct: 9,
        },
        |label, v| {
            assert_eq!(v["trace"].as_array().map(Vec::len), Some(4), "{label}");
            let vars = last(label, v);
            assert_eq!((&vars["p"], &vars["k"]), (&2.into(), &3.into()));
        },
    );
}

#[test]
fn an_update_the_union_selects_keeps_its_states() {
    check_all(
        r"VARIABLES p, k, m
w == IF p = 0 THEN None ELSE {p}
Init == p \in 0..2 /\ k = 0 /\ m = 0
Next == k < 3 /\ k' = k + 1 /\ p' \in 0..2
        /\ m' = IF p # 0 /\ (w \cup {3}) = {2,3} THEN m + 1 ELSE m",
        "CHECK_DEADLOCK FALSE",
        &Tlc {
            exit: 0,
            generated: 57,
            distinct: 30,
        },
        |label, v| assert!(v["trace"].is_null(), "{label}: {v}"),
    );
}

#[test]
fn the_subsets_of_the_union_are_all_found() {
    check_all(
        r#"VARIABLES p, k, m
w == IF p = 0 THEN None ELSE {p}
Held == p # 0 /\ \E z \in SUBSET (w \cup {3}) : z = {1,3}
Init == p \in 0..2 /\ k = 0 /\ m = 0
Next == k < 3 /\ k' = k + 1 /\ p' \in 0..2 /\ m' = IF Held THEN m + 1 ELSE m"#,
        "CHECK_DEADLOCK FALSE",
        &Tlc {
            exit: 0,
            generated: 57,
            distinct: 30,
        },
        |label, v| assert!(v["trace"].is_null(), "{label}: {v}"),
    );
}

#[test]
fn differences_and_subsets_of_a_listed_set_hold_smaller_sets() {
    check_all(
        r#"VARIABLES p, k, m
w == CASE p = 0 -> None [] p = 1 -> {1,2} [] OTHER -> {3}
Held == p # 0 /\ w \ {1} = {2} /\ {2} \in SUBSET w /\ \E z \in SUBSET w : z = {1}
Init == p \in 0..2 /\ k = 0 /\ m = 0
Next == k < 3 /\ k' = k + 1 /\ p' \in 0..2 /\ m' = IF Held THEN m + 1 ELSE m"#,
        "CHECK_DEADLOCK FALSE",
        &Tlc {
            exit: 0,
            generated: 57,
            distinct: 30,
        },
        |label, v| assert!(v["trace"].is_null(), "{label}: {v}"),
    );
}

#[test]
fn sequence_operators_give_strings_on_strings() {
    check_all(
        r#"VARIABLES p, k, m
s == IF p = 0 THEN "ab" ELSE <<p, 2>>
OnString == /\ Tail(s) = "b" /\ SubSeq(s, 2, 2) = "b"
            /\ s \o "b" = "abb" /\ Len(s \o s) = 4
OnTuple == /\ Tail(s) = <<2>> /\ SubSeq(s, 1, 1) = <<2>>
           /\ s \o <<3>> = <<2, 2, 3>>
Added == IF p = 0 THEN (IF OnString THEN 1 ELSE 0) ELSE IF OnTuple THEN 10 ELSE 0
Init == p \in 0..2 /\ k = 0 /\ m = 0
Next == k < 3 /\ k' = k + 1 /\ p' \in 0..2 /\ m' = m + Added"#,
        "CHECK_DEADLOCK FALSE",
        &Tlc {
            exit: 0,
            generated: 93,
            distinct: 60,
        },
        |label, v| assert!(v["trace"].is_null(), "{label}: {v}"),
    );
}
