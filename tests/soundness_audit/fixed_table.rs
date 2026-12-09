//! `--slots N` without `--compact` is a fixed fingerprint table. A check that keeps more than N
//! distinct states still checks the rest of the level in TLC's order, so a failure there is
//! TLC's, and otherwise stops with `table full` (exit 1) at the level's end, on tier 0 as on
//! the compiled checker, which once ignored the option there; under `--compact` the slots
//! size the per-level table, and the search goes on

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run};

#[test]
fn slots_fill_on_every_backend_alike() {
    // x = 5 fails Inv as the sixth distinct state (TLC: exit 12, 6 distinct)
    let climb: Vec<_> = (0..=5).map(|x| json!({ "x": x })).collect();
    let fails = Tlc::Violated("Inv", &climb);
    // x = 5 has no slot, but its invariant is checked before the level ends
    assert_every_run("SlotsFull", &["--slots", "5"], &Expect::everywhere(fails));
    assert_every_run("SlotsFull", &["--slots", "6"], &Expect::everywhere(fails));
    // x = 3 has no slot and passes Inv, so the level ends with the table full
    let want = Expect {
        compact: fails,
        ..Expect::everywhere(Tlc::Stopped("capacity"))
    };
    assert_every_run("SlotsFull", &["--slots", "3"], &want);
}
