//! `--slots N` without `--compact` is a fixed fingerprint table: a check that keeps more than N
//! distinct states stops with `table full` (exit 1) before it checks the state that does not
//! fit, on tier 0 as on the compiled checker, which once ignored the option there; under
//! `--compact` the slots size the per-level table, and the search goes on

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run};

#[test]
fn slots_fill_on_every_backend_alike() {
    // x = 5 fails Inv as the sixth distinct state (TLC: exit 12, 6 distinct)
    let climb: Vec<_> = (0..=5).map(|x| json!({ "x": x })).collect();
    let fails = Tlc::Violated("Inv", &climb);
    let want = Expect {
        compact: fails,
        ..Expect::everywhere(Tlc::Stopped("capacity"))
    };
    assert_every_run("SlotsFull", &["--slots", "5"], &want);
    assert_every_run("SlotsFull", &["--slots", "6"], &Expect::everywhere(fails));
}
