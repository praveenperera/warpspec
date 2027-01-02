//! Decoding a claim must not build its text as a tree of JSON values
#![cfg(feature = "wire")]

#[path = "support/heap.rs"]
mod heap;

use serde_json::Value;
use std::num::NonZeroU64;
use warpspec_abi::wire::NonEmpty;
use warpspec_abi::wire::claim::*;

const STATES: u64 = 50_000;

/// A chain of `STATES` states, each expanded into the next and back to itself
fn claim() -> ExitClaim {
    let request = Request {
        startup: StartupId::fresh(),
        execution: ExecutionId::fresh(),
        encoding: Encoding::Scalar,
        model: NonEmpty::try_from(String::from("Chain")).unwrap(),
        words: NonZeroU64::new(2).unwrap(),
        deadlock: true,
        liveness: false,
        seen_states: false,
        search: Search::Continue,
    };
    let state = |n: u64| vec![n, n % 7];
    let emission = |slot: u32, n: u64, admission| Emission {
        occurrence: Occurrence {
            action: slot,
            emission: 0,
            slot,
            cursor: vec![0],
            copy: 0,
        },
        candidate: Candidate {
            state: state(n),
            admission,
        },
    };
    let rows = (0..STATES)
        .map(|parent| {
            let mut emissions = vec![emission(0, parent, Admission::Seen { discovery: parent })];
            if parent + 1 < STATES {
                emissions.push(emission(1, parent + 1, Admission::New));
            }
            Expansion {
                intermediates: 0,
                parent,
                visit: Visit::Dequeue,
                emissions,
            }
        })
        .collect();
    let roots = vec![Candidate {
        state: state(0),
        admission: Admission::New,
    }];
    let outcome = SearchExit::Continue(ContinueExit::Finished {
        violations: vec![],
        counts: FinishedCounts::Recorded(History { roots, rows }),
    });
    ExitClaim::new(request, outcome).unwrap()
}

#[test]
fn decoding_holds_a_bounded_number_of_bytes_for_each_state() {
    let claim = claim();
    let bytes = serde_json::to_vec(&claim).unwrap();
    let (decoded, peak) = heap::peak(|| ExitClaim::decode(&bytes, claim.request()).unwrap());
    assert_eq!(decoded, claim);
    drop(decoded);
    let (tree, one_tree) = heap::peak(|| serde_json::from_slice::<Value>(&bytes).unwrap());
    let rows = tree["outcome"]["data"]["data"]["counts"]["data"]["rows"]
        .as_array()
        .unwrap();
    assert_eq!(rows.len() as u64, STATES);
    let per_state = |bytes: usize| bytes as u64 / STATES;
    println!(
        "text {}, decode {}, one tree {} bytes a state",
        per_state(bytes.len()),
        per_state(peak),
        per_state(one_tree)
    );
    // the claim, its admission maps and nothing that grows with the text's shape
    assert!(per_state(peak) < BOUND, "{} bytes a state", per_state(peak));
    // so any tree of the text, even alone, would break the bound
    assert!(
        per_state(one_tree) > BOUND,
        "{} bytes a state",
        per_state(one_tree)
    );
}

const BOUND: u64 = 1_500;
