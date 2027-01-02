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
    for backend in crate::harness::active_backends(&["auto", "jit", "rustc"]) {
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

#[test]
fn view_with_symmetry_does_not_freeze_unchanged_variables() {
    // Under SYMMETRY, VIEW is evaluated on the canonical permuted image of a state, so a
    // variable that never changes in Next can still take a different model value in VIEW.
    // TLC 2026.11.28:
    // - small: exit 0, 9 generated, 2 distinct, depth 1
    // - inv: exit 12, Inv violated, 12 generated, 7 distinct, depth 4
    let small_tla = r"---- MODULE ViewSymFrozenSmall ----
EXTENDS TLC
CONSTANTS p1, p2, p3
VARIABLES y, x
P == {p1, p2, p3}
V == <<y, x>>
Sym == Permutations(P)
Init == x = p2 /\ y \in P
Next == y' \in P /\ x' = x
====";
    let small_cfg = "CONSTANTS p1 = p1 p2 = p2 p3 = p3\nINIT Init\nNEXT Next\nSYMMETRY Sym\nVIEW V\nCHECK_DEADLOCK FALSE\n";
    let inv_tla = r"---- MODULE ViewSymFrozenInv ----
EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3
VARIABLES y, x, c
P == {p1, p2, p3}
V == <<y, x, c>>
Sym == Permutations(P)
Init == x = p2 /\ y = p1 /\ c = 0
Next == c < 3 /\ y' \in P /\ x' = x /\ c' = c + 1
Inv == ~(c = 3 /\ y = x)
====";
    let inv_cfg = "CONSTANTS p1 = p1 p2 = p2 p3 = p3\nINIT Init\nNEXT Next\nSYMMETRY Sym\nVIEW V\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

    let dir = tempfile::tempdir().expect("a temp dir");
    let spill = dir.path().join("spill");
    let spill_arg = crate::support::arg(&spill).to_string();
    let modes: [&[&str]; 2] = [&[], &["--spill", &spill_arg, "--spill-ram", "0"]];

    let (small_spec, small_cfg_path) =
        crate::support::write_spec(dir.path(), "ViewSymFrozenSmall", small_tla, small_cfg);
    let (inv_spec, inv_cfg_path) =
        crate::support::write_spec(dir.path(), "ViewSymFrozenInv", inv_tla, inv_cfg);

    for backend in crate::support::BACKENDS.into_iter().chain(["interp"]) {
        for (i, mode) in modes.iter().enumerate() {
            if backend == "interp" && i > 0 {
                continue;
            }
            if i == 1 {
                let _ = std::fs::remove_dir_all(&spill);
            }
            let at = format!("{backend} {mode:?}");
            let extra: Vec<String> = mode.iter().map(|s| (*s).to_string()).collect();
            let (code, v) = crate::support::check(&small_spec, &small_cfg_path, backend, &extra);
            assert_eq!(code, Some(0), "small {at}: {v}");
            assert_eq!(crate::harness::counts(&v), (2, 9, 1), "small {at}: {v}");

            if i == 1 {
                let _ = std::fs::remove_dir_all(&spill);
            }
            let (code, v) = crate::support::check(&inv_spec, &inv_cfg_path, backend, &extra);
            assert_eq!(code, Some(12), "inv {at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "inv {at}: {v}");
            assert_eq!(crate::harness::counts(&v), (7, 12, 4), "inv {at}: {v}");
        }
    }
}

#[test]
fn symmetry_over_variant_handle_records_does_not_abort() {
    // Variant records with interned handle fields leave inactive variant payloads zeroed;
    // symmetry ordering must not pass inactive Handle(0) payloads to SymLess.
    // TLC: exit 0, 6 generated, 3 distinct, depth 1.
    let tla = r"---- MODULE SymVariantHandle ----
EXTENDS TLC
CONSTANTS p1, p2
VARIABLE x
Sym == Permutations({p1, p2})
Init == x \in {[a |-> 1], [a |-> p1], [b |-> p2]}
Next == x' = x
====";
    let cfg =
        "CONSTANTS p1 = p1 p2 = p2\nINIT Init\nNEXT Next\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    let dir = tempfile::tempdir().expect("a temp dir");
    let (spec, cfg_path) = crate::support::write_spec(dir.path(), "SymVariantHandle", tla, cfg);
    for backend in crate::support::BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = crate::support::check(&spec, &cfg_path, backend, &[]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(crate::harness::counts(&v), (3, 6, 1), "{backend}: {v}");
    }
}
