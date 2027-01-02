//! The same message must pass or fail on either side of a process boundary
#[path = "../src/runner.rs"]
pub mod runner;
#[allow(dead_code)]
#[path = "../crates/reference/src/rustc/mod.rs"]
mod rustc;

use serde_json::{Value, json};
#[cfg(unix)]
use std::process::Command;
use warpspec_abi::search_counts::{ClosingTotals, DfidCounts, InitPrefix, WalkStats};
use warpspec_abi::wire::ProposedEffects;
use warpspec_abi::wire::claim::{
    Completion, DfidExit, EngineStop, ExitClaim, Progress, Request, Search, SearchExit,
    SimulationExit, Stop, VERSION as CLAIM_VERSION, WalkEnd, WalkRequest,
};
use warpspec_host::{HostExit, Registers, SeenStates};

#[cfg(unix)]
fn child(request: &Request, command: &mut Command) -> color_eyre::eyre::Result<HostExit> {
    rustc::child::child_pausable(request, command, false, None)
}

fn request(search: Search) -> Request {
    Request {
        startup: warpspec_abi::wire::claim::StartupId::fresh(),
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        encoding: warpspec_abi::wire::claim::Encoding::Scalar,
        model: "counter".to_owned().try_into().unwrap(),
        words: 1.try_into().unwrap(),
        deadlock: false,
        liveness: false,
        seen_states: false,
        search,
    }
}

fn walks() -> HostExit {
    let request = request(Search::Simulate(WalkRequest {
        seed: 1,
        depth: std::num::NonZeroU64::MIN,
        workers: std::num::NonZeroU32::MIN,
        requested: 3.try_into().unwrap(),
        selected_walk: None,
        actions: 1,
        refuse_draws: false,
        keep_behaviors: false,
    }));
    let outcome = SearchExit::Simulate(SimulationExit {
        stats: WalkStats {
            initial: 2,
            generated: 11,
            completed_walks: 3,
            max_depth_reached: 1,
            total_depth: 3,
        },
        end: WalkEnd::Completed,
    });
    HostExit::admit(
        ExitClaim::new(request, outcome).unwrap(),
        Registers::Recorded(ProposedEffects {
            registers: vec![(7, -9), (11, 42)],
            ..Default::default()
        }),
        SeenStates::NotTracked {},
    )
    .unwrap()
}

#[cfg(unix)]
fn output(bytes: &[u8], code: i32) -> Command {
    use std::os::unix::ffi::OsStrExt;
    let mut command = Command::new("sh");
    command
        .args(["-c", r#"printf '%s' "$1"; exit "$2""#, "runner"])
        .arg(std::ffi::OsStr::from_bytes(bytes))
        .arg(code.to_string());
    command
}

fn both(original: HostExit) {
    let expected = original.claim().request();
    let bytes = original.encode().unwrap();
    assert_eq!(
        runner::in_process(expected, |_| Ok(bytes.clone())).unwrap(),
        original
    );
    #[cfg(unix)]
    assert_eq!(child(expected, &mut output(&bytes, 0)).unwrap(), original);
}

fn reject(request: &Request, bytes: &[u8]) {
    assert!(runner::in_process(request, |_| Ok(bytes.to_vec())).is_err());
    #[cfg(unix)]
    assert!(child(request, &mut output(bytes, 0)).is_err());
}

#[test]
fn registers_and_walk_counts_survive_both_transports() {
    let run = walks();
    assert_eq!(run.claim().unverified_totals(), ClosingTotals::Unavailable);
    both(run);
}

#[test]
fn exact_counts_preserve_discoveries_or_verification_obligation() {
    let bound = 4.try_into().unwrap();
    let counts = DfidCounts {
        generated: 17,
        distinct: 2,
    };
    let claim = ExitClaim::new(
        request(Search::Dfid {
            bound,
            max_set_size: 1_000_000.try_into().unwrap(),
        }),
        SearchExit::Dfid(DfidExit::Finished {
            bound,
            completion: Completion::Exhausted,
            depth: 2,
            initial: warpspec_abi::search_counts::InitBatch {
                size: 1,
                inserted: 1,
            },
            counts,
        }),
    )
    .unwrap();
    assert_eq!(claim.unverified_totals(), ClosingTotals::Dfid(counts));
    for seen in [
        SeenStates::Recorded {
            states: vec![vec![42], vec![19]],
        },
        SeenStates::Verify {},
    ] {
        both(HostExit::admit(claim.clone(), Registers::Unchanged {}, seen).unwrap());
    }
}

#[test]
fn stopped_progress_is_not_a_final_count() {
    let claim = ExitClaim::new(
        request(Search::Bfs),
        SearchExit::Stopped(EngineStop {
            reason: Stop::Refusal {
                trap: None,
                stage: None,
                reason: "missing occurrence".to_owned().try_into().unwrap(),
            },
            progress: Progress::InitPrefix(InitPrefix {
                emitted: 9,
                inserted: 3,
            }),
        }),
    )
    .unwrap();
    assert_eq!(claim.unverified_totals(), ClosingTotals::Unavailable);
    both(HostExit::admit(claim, Registers::Unavailable {}, SeenStates::Unavailable {}).unwrap());
}

#[test]
fn both_transports_reject_corruption_and_noncanonical_options() {
    let run = walks();
    let expected = run.claim().request();
    let bytes = run.encode().unwrap();
    let original: Value = serde_json::from_slice(&bytes).unwrap();
    // a register may have one value
    let mut twice = original["registers"].clone();
    assert_eq!(twice["registers"], json!([[7, -9], [11, 42]]));
    twice["registers"] = json!([[7, 5], [7, 7]]);
    let mut inner: Value = serde_json::from_str(original["claim"].as_str().unwrap()).unwrap();
    let walk = inner["request"]["search"]["data"].as_object_mut().unwrap();
    assert_eq!(walk.remove("selected_walk"), Some(Value::Null));
    for (key, value) in [
        ("claim", json!(inner.to_string())),
        (
            "claim",
            json!(original["claim"].as_str().unwrap().replacen(
                "{",
                &format!("{{\"version\":{CLAIM_VERSION},"),
                1
            )),
        ),
        ("version", json!(99)),
        ("report", json!("passed")),
        ("registers", twice),
        ("registers", json!({"kind":"unchanged","extra":1})),
        ("seen_states", json!({"kind":"verify"})),
        ("seen_states", json!({"kind":"not_tracked","states":[]})),
    ] {
        let mut bad = original.clone();
        bad[key] = value;
        reject(expected, &serde_json::to_vec(&bad).unwrap());
    }
    reject(expected, &bytes[..bytes.len() - 1]);
    reject(expected, &[bytes.clone(), bytes.clone()].concat());
    reject(expected, original["claim"].as_str().unwrap().as_bytes());
    let mut wrong = expected.clone();
    wrong.deadlock = true;
    reject(&wrong, &bytes);
    #[cfg(unix)]
    assert!(child(expected, &mut output(&bytes, 1)).is_err());
}

/// serde reads an internally tagged enum from an array whose first element is the tag, a
/// second spelling of the same evidence the host never writes; only the object form decodes
#[test]
fn registers_and_seen_states_decode_only_from_objects() {
    let run = walks();
    let expected = run.claim().request();
    let original: Value = serde_json::from_slice(&run.encode().unwrap()).unwrap();
    let registers = original["registers"].as_object().unwrap();
    assert_eq!(registers["kind"], "recorded");
    assert_eq!(registers["registers"], json!([[7, -9], [11, 42]]));
    let positional: Vec<Value> = registers.values().cloned().collect();
    assert_eq!(positional[0], "recorded");
    assert_eq!(original["seen_states"], json!({"kind":"not_tracked"}));
    for (key, value) in [
        ("registers", json!(positional)),
        ("seen_states", json!(["not_tracked"])),
    ] {
        let mut bad = original.clone();
        bad[key] = value;
        reject(expected, &serde_json::to_vec(&bad).unwrap());
    }
    // the same evidence as objects is the original exit
    let again = serde_json::to_vec(&original).unwrap();
    assert_eq!(
        runner::in_process(expected, |_| Ok(again.clone())).unwrap(),
        run
    );
}
