//! An invariant that fails to evaluate on a successor (TLC 2026.11.28). TLC reports it, then
//! generates the successors of the state it came from again to place the error
//! (`ModelChecker.doNext` with its call-stack tool), keeping each one it had not seen: it
//! exits 75 where an invariant fails to evaluate on one of those too, and otherwise 76, with
//! the states the replay kept in its totals. Tier 0, and every CPU backend after it, once
//! exited 76 with the totals from before the replay. The compiled runners cannot replay the
//! step, so on the default backend tier 0 replaces their answer. Tier 0's replay once listed
//! every successor first and kept the states past its memory and state limits, so a replay
//! too large for them aborted the process

use std::os::unix::process::CommandExt;

use serde_json::json;

use crate::harness::{json, tier0};
use crate::support::{
    Expect, TIER0_SPECS, Tlc, assert_every_run, assert_promoted, assert_tlc, check_fixture_env,
};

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

#[test]
fn the_replay_keeps_states_within_the_searchs_limits() {
    // x = 0 has 3,000 successors, every one of which TLC's replay keeps
    let trace = [json!({"x": 0}), json!({"x": 1})];
    let want = Tlc::InvReplay(76, &trace, (3001, 2999));
    for backend in ["interp", "auto"] {
        assert_tlc("ReplayFan", backend, &want);
    }
    // past tier 0's state limit, the replay promotes a cold check, and the interpreter that
    // the compiled runner hands its error back to replays the step within its own limit
    let args = ["--no-cache", "--cpu-backend", "auto"].map(String::from);
    let (code, v) = check_fixture_env("ReplayFan", &args, &[("WARPSPEC_TIER0_MAX_STATES", "1000")]);
    let v = crate::support::assert_report("ReplayFan past tier 0's limit", code, v, &want);
    assert_eq!(v["tier0"]["outcome"], "fallback", "{v}");
}

#[test]
fn a_replay_past_the_memory_limit_stops_with_a_report() {
    // ten million successors, which tier 0's replay has no room for under 1.5 GiB of
    // address space: it once listed them all and the allocator aborted the process
    let check = |backend: &str| {
        let s = format!("{TIER0_SPECS}/ReplayRoom.tla");
        let mut cmd = tier0(&[
            "check",
            &s,
            "--cpu",
            "--no-cache",
            "--json",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
        ]);
        // SAFETY: setrlimit is a plain system call, safe between fork and exec
        unsafe {
            cmd.pre_exec(|| {
                let limit = libc::rlimit {
                    rlim_cur: 1536 << 20,
                    rlim_max: 1536 << 20,
                };
                libc::setrlimit(libc::RLIMIT_AS, &limit);
                Ok(())
            });
        }
        let out = cmd.output().expect("run warpspec");
        (out.status.code(), json(&out))
    };
    // the interpreter alone stops with what it held
    let (code, v) = check("interp");
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["error"]["kind"], "capacity", "{v}");
    let message = v["error"]["message"].as_str().expect("a message");
    assert!(message.contains("near its limit of 1536 MiB"), "{v}");
    assert!(
        v["stopped_bfs"].is_null(),
        "no totals of a replay cut short: {v}"
    );
    // the default backend stops with a report too, never with the replay's totals
    let (code, v) = check("auto");
    assert_eq!(code, Some(1), "{v}");
    assert_eq!(v["result"], "stopped", "{v}");
    assert!(v["stopped_bfs"].is_null(), "{v}");
}
