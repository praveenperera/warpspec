//! A SYMMETRY set TLC warns "contains less than two elements" and checks every state under,
//! though a member swaps A and B, where reducing by that swap would merge x = A with x = B:
//! one of a single member, and one with no more members than its definition's outermost
//! operator is written with arguments, as a set whose members are listed has; and a member
//! that is not a permutation, which TLC takes as given and every engine refuses
//! (TLC 2026.11.28)

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run, assert_report, check_fixture_with};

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
}
