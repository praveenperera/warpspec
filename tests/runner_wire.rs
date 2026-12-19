//! Exercise both supervisor transports independently of CLI dispatch.
#[path = "../src/runner.rs"]
mod runner;

use runner::{Lookups, Pending};
#[cfg(unix)]
use std::process::Command;
use warpspec_abi::search_counts::{ClosingTotals, WalkStats};
use warpspec_abi::wire::claim::{
    Request, Search, SearchExit, SimulationExit, WalkEnd, WalkRequest,
};
use warpspec_interp::{CompiledRegisters, CompiledSeenStates, StartupRegister};
use warpspec_value::canon::{NameTable, Tree};

fn pending(tree: &Tree) -> Pending<'static> {
    Pending {
        request: Request {
            model: "counter".to_owned().try_into().unwrap(),
            words: 1.try_into().unwrap(),
            deadlock: false,
            liveness: false,
            search: Search::Simulate(WalkRequest {
                requested: 3.try_into().unwrap(),
                selected_walk: None,
            }),
        },
        lookups: Lookups {
            registers: CompiledRegisters::Supplied(vec![(StartupRegister::Index(7), tree.int(-9))]),
            seen: CompiledSeenStates::Replay,
        },
    }
}

fn payload(request: Request) -> color_eyre::Result<Vec<u8>> {
    warpspec_host::claim_bytes(
        request,
        SearchExit::Simulate(SimulationExit {
            stats: WalkStats {
                initial: 2,
                generated: 11,
                completed_walks: 3,
            },
            end: WalkEnd::Completed,
        }),
    )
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

#[test]
fn supervisor_owns_registers_and_seen_requirements() {
    let tree = Tree::new(NameTable::new([]));
    let native = pending(&tree).in_process(payload).unwrap();
    #[cfg(unix)]
    let runs = [
        native,
        pending(&tree)
            .child(&mut output(&payload(pending(&tree).request).unwrap(), 0))
            .unwrap(),
    ];
    #[cfg(not(unix))]
    let runs = [native];
    for run in runs {
        let SearchExit::Simulate(sim) = run.claim.outcome() else {
            panic!("wrong search")
        };
        assert_eq!(
            sim.stats,
            WalkStats {
                initial: 2,
                generated: 11,
                completed_walks: 3
            }
        );
        assert_eq!(run.claim.unverified_totals(), ClosingTotals::Unavailable);
        let CompiledRegisters::Supplied(entries) = run.lookups.registers else {
            panic!("lost registers")
        };
        assert_eq!(entries.len(), 1);
        assert_eq!(entries[0].0, StartupRegister::Index(7));
        assert!(tree.eq(&entries[0].1, &tree.int(-9)).unwrap());
        assert!(matches!(run.lookups.seen, CompiledSeenStates::Replay));
    }
}

#[test]
fn both_transports_reject_corruption_and_noncanonical_options() {
    let tree = Tree::new(NameTable::new([]));
    let bytes = payload(pending(&tree).request).unwrap();
    let mut value: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    let walk = value["request"]["search"]["data"].as_object_mut().unwrap();
    assert_eq!(walk.remove("selected_walk"), Some(serde_json::Value::Null));
    let omitted = serde_json::to_vec(&value).unwrap();
    let mut wrong = pending(&tree).request;
    wrong.deadlock = true;
    for bad in [
        omitted,
        bytes[..bytes.len() - 1].to_vec(),
        payload(wrong).unwrap(),
        [bytes.clone(), bytes.clone()].concat(),
        br#"{"version":2,"verdict":"passed"}"#.to_vec(),
    ] {
        assert!(pending(&tree).in_process(|_| Ok(bad.clone())).is_err());
        #[cfg(unix)]
        assert!(pending(&tree).child(&mut output(&bad, 0)).is_err());
    }
    #[cfg(unix)]
    assert!(pending(&tree).child(&mut output(&bytes, 1)).is_err());
}

#[test]
fn exact_and_unavailable_totals_remain_distinct() {
    use warpspec_abi::search_counts::{DfidCounts, InitPrefix};
    use warpspec_abi::wire::claim::{Completion, DfidExit, EngineStop, Progress, Stop};
    let tree = Tree::new(NameTable::new([]));
    let bound = 4.try_into().unwrap();
    let counts = DfidCounts {
        generated: 17,
        distinct: 5,
    };
    let finished = SearchExit::Dfid(DfidExit::Finished {
        bound,
        completion: Completion::Exhausted,
        counts,
    });
    let stopped = SearchExit::Stopped(EngineStop {
        reason: Stop::Refusal {
            reason: "missing occurrence".to_owned().try_into().unwrap(),
        },
        progress: Progress::InitPrefix(InitPrefix {
            emitted: 9,
            inserted: 3,
        }),
    });
    for (search, outcome, totals) in [
        (
            Search::Dfid { bound },
            finished,
            ClosingTotals::Dfid(counts),
        ),
        (Search::Bfs, stopped, ClosingTotals::Unavailable),
    ] {
        let mut run = pending(&tree);
        run.request.search = search;
        run.lookups.seen = CompiledSeenStates::Supplied(vec![vec![tree.int(42)]]);
        let result = run
            .in_process(|request| warpspec_host::claim_bytes(request, outcome.clone()))
            .unwrap();
        assert_eq!(result.claim.unverified_totals(), totals);
        assert_eq!(result.claim.outcome(), &outcome);
        let CompiledSeenStates::Supplied(states) = result.lookups.seen else {
            panic!("lost states")
        };
        assert_eq!(states.len(), 1);
        assert!(tree.eq(&states[0][0], &tree.int(42)).unwrap());
    }
}
