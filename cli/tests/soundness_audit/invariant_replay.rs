//! An invariant that fails to evaluate on a successor (TLC 2026.11.28). TLC reports it, then
//! generates the successors of the state it came from again to place the error
//! (`ModelChecker.doNext` with its call-stack tool), keeping each one it had not seen: it
//! exits 75 where an invariant fails to evaluate on one of those too, and otherwise 76, with
//! the states the replay kept in its totals. Tier 0, and every CPU backend after it, once
//! exited 76 with the totals from before the replay. The compiled runners cannot replay the
//! step, so on the default backend tier 0 replaces their answer

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run, assert_promoted, assert_tlc};

#[test]
fn an_invariant_error_on_a_successor_exits_as_tlcs_replay_does() {
    let start = json!({"x": 0});
    let to_empty = [start.clone(), json!({"x": []})];
    let to_one = [start, json!({"x": 1})];
    // the generator refuses x' \subseteq {0}, so tier 0 answers on every run that has it
    let raised = Tlc::InvReplay(75, &to_empty, (3, 0));
    assert_every_run(
        "ReplaySubset",
        &[],
        &Expect {
            tier0: raised,
            compiled: Tlc::Refused,
            compact: Tlc::Refused,
        },
    );
    assert_promoted("ReplaySubset", &raised);
    // the compiled tiers check these; promoted past tier 0, the default backend hands their
    // error to tier 0, which replays the step
    for (module, want) in [
        ("ReplayDomain", Tlc::InvReplay(75, &to_one, (3, 0))),
        ("ReplayQuiet", Tlc::InvReplay(76, &to_one, (3, 1))),
    ] {
        for backend in ["interp", "auto"] {
            assert_tlc(module, backend, &want);
        }
        assert_promoted(module, &want);
    }
}
