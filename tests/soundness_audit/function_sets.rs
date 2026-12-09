//! `[D -> R]` with an empty side: no function maps a member of a nonempty domain, `Nat` too,
//! into an empty range, so `[Nat -> {}]` is `{}`, and one function maps the empty domain, so
//! `[{} -> Nat]` is `{<<>>}`. Tier 0 once listed `[Nat -> {}]` and overflowed its stack
//! printing why it could not; the generator refuses both (TLC 2026.11.28: exit 12 at x = 1)

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run};

#[test]
fn a_function_set_with_an_empty_side_is_known_without_listing() {
    let step = [json!({ "x": 0 }), json!({ "x": 1 })];
    for module in ["FuncSubset", "FuncSubsetMore"] {
        let want = Expect {
            tier0: Tlc::Violated("Safe", &step),
            ..Expect::everywhere(Tlc::Refused)
        };
        assert_every_run(module, &[], &want);
    }
}
