//! A SYMMETRY set TLC warns "contains less than two elements" and checks every state under,
//! though a member swaps A and B, where reducing by that swap would merge x = A with x = B:
//! one of a single member, and one with no more members than its definition's outermost
//! operator is written with arguments, as a set whose members are listed has; and a member
//! that is not a permutation, which TLC takes as given and every engine refuses. A set TLC would
//! ignore must still be an enumerated set of functions, as TLC checks that first (TLC 2026.11.28)

use serde_json::json;

use crate::support::{
    Expect, Tlc, assert_every_run, assert_report, check_every_run, check_fixture_with,
};

/// Checks SYMMETRY `Sy == {sy}` beside the definition `{def} == {}` on every run
fn assert_symmetry(def: &str, sy: &str, constant: &str, want: &Tlc) {
    let tla = format!(
        "---- MODULE M ----\nVARIABLE x\n{def} == {{}}\nSy == {sy}\nInit == x = 0\nNext == UNCHANGED x\n====\n"
    );
    let cfg = format!("INIT Init\nNEXT Next\nSYMMETRY Sy\n{constant}");
    for (run, code, v) in check_every_run(&tla, &cfg, &[], &[]) {
        assert_report(&format!("{sy} {constant} on {run:?}"), code, v, want);
    }
}

/// Asserts every run of a spec over `S == {a, b}` whose SYMMETRY is defined as `set` reports `want`
fn assert_symmetry_set(set: &str, want: &Tlc) {
    let tla = format!(
        r"---- MODULE M ----
EXTENDS Integers, Sequences, TLC
CONSTANTS a, b
VARIABLE x
S == {{a, b}}
Init == x = a
Next == x' \in S
Sym == {set}
Safe == x \in S
===="
    );
    let cfg = "INIT Init\nNEXT Next\nCONSTANTS a = a b = b\nSYMMETRY Sym\nINVARIANT Safe\n";
    for (run, code, v) in check_every_run(&tla, cfg, &[], &[]) {
        assert_report(&format!("{set} on {run:?}"), code, v, want);
    }
}

#[test]
fn a_symmetry_set_of_one_permutation_reduces_nothing() {
    // TLC: exit 12, Safe at x = B
    let swap = [json!({ "x": "A" }), json!({ "x": "B" })];
    assert_every_run(
        "SingleSwap",
        &[],
        &Expect::everywhere(Tlc::Violated("Safe", &swap)),
    );
    // the identity beside the swap, listed: still exit 12, Safe at x = B
    assert_every_run(
        "WrittenSwap",
        &[],
        &Expect::everywhere(Tlc::Violated("Safe", &swap)),
    );
    // TLC: 2 distinct states, 4 generated, depth 1
    assert_every_run(
        "SymmetricSingleton",
        &[],
        &Expect::everywhere(Tlc::Passed((2, 4, 1))),
    );
    // TLC reads the written operand of P(1) even where the cfg gives P a value (exit 0,
    // 1 distinct, 2 generated, depth 1)
    for constant in ["CONSTANT P = {}\n", ""] {
        assert_symmetry("P(v)", "P(1)", constant, &Tlc::Passed((1, 2, 1)));
    }
    // functions TLC accepts and then ignores, though they permute no model values: exit 0,
    // 2 distinct states, 5 generated, depth 2, where a reduction would keep one state
    for set in [
        r"{[i \in {1} |-> a]}",
        r#"{[s \in {"f"} |-> a]}"#,
        r"{<<a>> @@ <<b>>}",
    ] {
        assert_symmetry_set(set, &Tlc::Passed((2, 5, 2)));
    }
}

#[test]
fn a_symmetry_member_that_is_not_a_permutation_is_refused() {
    // `[m \in S |-> a]` maps both a and b to a, so reducing by it merges x = b into x = a and
    // hides the violation of Safe on a -> b, which TLC misses (exit 0, 2 generated, 1 distinct)
    assert_every_run("NotPerm", &[], &Expect::everywhere(Tlc::Refused));
    let spill = tempfile::tempdir().expect("a spill directory");
    let spill = spill.path().join("spill");
    let spill = spill.to_str().expect("a UTF-8 path");
    for backend in ["auto", "jit", "rustc"] {
        for storage in [
            &["--compact", "1024"][..],
            &["--compact", "1024", "--spill", spill],
        ] {
            let mut args = vec!["--no-cache", "--cpu-backend", backend];
            args.extend(storage);
            let args: Vec<String> = args.into_iter().map(String::from).collect();
            let (code, v) = check_fixture_with("NotPerm", &args);
            assert_report(&format!("NotPerm {args:?}"), code, v, &Tlc::Refused);
        }
    }
    // TLC checks that the set enumerates functions before it ignores one this small, and exits
    // 255 on each of these before the search
    for set in [
        "{1, 2}",
        r"{[v \in S |-> v], a}",
        "{<<a>>}",
        "{[f |-> a]}",
        "1..0",
        "[{a} -> {a}]",
        r"{f \in [S -> S] : f[a] # f[b]}",
    ] {
        assert_symmetry_set(set, &Tlc::Refused);
    }
}

#[test]
fn a_symmetry_set_tlc_rejects_is_no_pass_though_it_would_reduce_nothing() {
    // TLC exits 255 on both: a record is no function record, and `{}` crashes sizing the group
    for name in ["SymRecordMember", "SymEmptySet"] {
        assert_every_run(name, &[], &Expect::everywhere(Tlc::Refused));
    }
    // TLC exits 255: a name alone has no operands, whatever its cfg value
    assert_symmetry("P", "P", "CONSTANT P = {}\n", &Tlc::Refused);
}
