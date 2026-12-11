//! A quantifier's domains past an empty one: TLC computes every bound's domain and asks each
//! for its members before it binds any name, so `\A i \in {}, j \in Nat : TRUE` stops with
//! "TLC encountered the non-enumerable quantifier bound" (exit 75, TLC 2026.11.28), and so does
//! a product with `Nat` in it. The compiled checks stopped asking once a domain was empty and
//! passed the invariant. The interpreter, which lists no `Nat`, refuses both, and the compiled
//! checks refuse a product built at run time with `Nat` in it

use serde_json::Value;

use crate::harness::AUTO_COLD;
use crate::support::{Tlc, assert_report, check, write_spec};

/// Checks `Inv == inv` on a two-state spec on the interpreter and every CPU backend, wanting
/// `tier0` from the interpreter and `compiled` from the rest
fn assert_bound(name: &str, inv: &str, tier0: &Tlc, compiled: &Tlc) {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLES x\nInit == x = 0\n\
         Next == x' = 1 - x\nInv == {inv}\n====\n"
    );
    let (spec, cfg) = write_spec(
        dir.path(),
        name,
        &tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for backend in ["interp", "jit", "rustc", AUTO_COLD] {
        let (code, v): (Option<i32>, Value) = check(&spec, &cfg, backend, &[]);
        let want = if backend == "interp" { tier0 } else { compiled };
        assert_report(&format!("{name} on {backend}"), code, v, want);
    }
}

#[test]
fn a_domain_past_an_empty_one_is_still_enumerated() {
    let stop = Tlc::InitEvaluation;
    assert_bound(
        "PastEmptyNat",
        "\\A i \\in {}, j \\in Nat : TRUE",
        &Tlc::Refused,
        &stop,
    );
    assert_bound(
        "PastEmptyProduct",
        "\\A i \\in {}, j \\in {1} \\X Nat : TRUE",
        &Tlc::Refused,
        &stop,
    );
    // TLC sorts the members of a domain past the empty one too, and cannot compare 1 with "a"
    assert_bound(
        "PastEmptyMixed",
        "\\A i \\in {}, j \\in {1, \"a\"} : TRUE",
        &Tlc::Refused,
        &stop,
    );
    // a product built at run time fails TLC's enumeration or not by its parts in order,
    // which the compiled checks do not settle, so they refuse it
    assert_bound(
        "PastEmptyRuntimeProduct",
        "\\A i \\in {}, j \\in ({x} \\X Nat) : TRUE",
        &Tlc::Refused,
        &Tlc::Refused,
    );
    // a finite domain past the empty one binds nothing, and TLC passes
    let passed = Tlc::Passed((2, 3, 2));
    assert_bound(
        "PastEmptyFinite",
        "\\A i \\in {}, j \\in 1..3 : TRUE",
        &passed,
        &passed,
    );
    assert_bound(
        "PastEmptyRuntimeFinite",
        "\\A i \\in {}, j \\in ({x} \\X {1, 2}) : TRUE",
        &passed,
        &passed,
    );
}
