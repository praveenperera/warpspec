//! `[D -> R]` with an empty side: no function maps a member of a nonempty domain, `Nat` too,
//! into an empty range, so `[Nat -> {}]` is `{}`, and one function maps the empty domain, so
//! `[{} -> Nat]` is `{<<>>}`. Tier 0 once listed `[Nat -> {}]` and overflowed its stack
//! printing why it could not; the interpreter finds both without listing them (TLC 2026.11.28:
//! exit 12 at x = 1)

use serde_json::json;

use crate::evaluation_order::{Answer, Decline, assert_answer, assert_declined};
use crate::gen_error_class::{check_every_mode, forced_run};
use crate::support::check_fixture;

#[test]
fn a_function_set_with_an_empty_side_is_known_without_listing() {
    let step = [json!({ "x": "0" }), json!({ "x": "1" })];
    let want = Answer::violated("Safe", (2, 2, 2), &step);
    let dir = tempfile::tempdir().unwrap();
    for (name, tla, cfg, why) in [
        (
            "FuncSubset",
            include_str!("../../crates/interp/tests/specs/FuncSubset.tla"),
            include_str!("../../crates/interp/tests/specs/FuncSubset.cfg"),
            Decline::Runner("unsupported construct in compiled model"),
        ),
        (
            "FuncSubsetMore",
            include_str!("../../crates/interp/tests/specs/FuncSubsetMore.tla"),
            include_str!("../../crates/interp/tests/specs/FuncSubsetMore.cfg"),
            Decline::InfiniteSet,
        ),
    ] {
        check_every_mode(dir.path(), name, tla, cfg, |at, code, v| {
            if forced_run(at) {
                assert_declined(at, code, v, why);
            } else {
                assert_answer(at, code, v, &want);
            }
        });
        let (code, v) = check_fixture(name, "auto");
        assert_answer(name, code, &v, &want);
    }
}
