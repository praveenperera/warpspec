//! Where TLC's one worker stops inside one state's expansion. TLC checks each successor as
//! Next emits it, so the failure that stops it, the failures it reports before that, and its
//! totals all follow the order Next emits successors in, not just the state being expanded.
//! `-continue` once picked its stop by the expanded state and the kind of failure, reporting a
//! false invariant on a successor emitted after the Assert that stops TLC, or stopping on an
//! invariant's error there and then finding no totals for it; it printed the expanded level as
//! the depth where a successor queued before the stop puts TLC a level deeper. A one-worker
//! VIEW search printed its counts from before the failing level, and the JIT counted a pruned
//! successor as generated only once the state's expansion ended. Pinned TLC gives every
//! verdict, count and depth below. WarpSpec shows a repeated Next error and trace once, with
//! the call stack from replay.

use std::process::Command;

use crate::harness::{SelectCpu, cache_dir, repo, stdout};
use crate::support::BACKENDS;

/// What TLC prints at a stop: its exit code, lines it prints, lines it does not
struct Want {
    spec: &'static str,
    args: &'static [&'static str],
    exit: i32,
    has: &'static [&'static str],
    lacks: &'static [&'static str],
}

const CASES: &[Want] = &[
    // Boom's Assert stops TLC before Later emits x = 2, which breaks Inv
    Want {
        spec: "tests/specs/tlc/LaterFalse",
        args: &["-continue"],
        exit: 14,
        has: &[
            "Error: The first argument of Assert evaluated to FALSE",
            "\"first fatal\"",
            "x = 0\n",
            "Error: The error occurred when TLC was evaluating the nested",
            "1 states generated, 1 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 1.",
        ],
        lacks: &["Invariant Inv is violated", "x = 2"],
    },
    // Boom's Assert stops TLC before Inv fails to evaluate on Later's x = 2
    Want {
        spec: "tests/specs/tlc/LaterFatal",
        args: &["-continue"],
        exit: 14,
        has: &[
            "Error: The first argument of Assert evaluated to FALSE",
            "\"first fatal\"",
            "x = 0\n",
            "1 states generated, 1 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 1.",
        ],
        lacks: &["Evaluating invariant Inv failed", "x = 2"],
    },
    // ToFalse queues x = 1, which breaks Inv, before Boom's Assert stops TLC, at x = 1's depth;
    // After's x = 3, which breaks Inv too, is never generated
    Want {
        spec: "tests/specs/tlc/TraceAfterFatal",
        args: &["-continue"],
        exit: 14,
        has: &[
            "Error: Invariant Inv is violated.",
            "x = 1",
            "Error: The first argument of Assert evaluated to FALSE",
            "\"first fatal\"",
            "2 states generated, 2 distinct states found, 1 states left on queue.",
            "The depth of the complete state graph search is 2.",
        ],
        lacks: &["x = 3"],
    },
    // x = 1's successor (1, 1) breaks Inv while x = 2 waits on the queue
    Want {
        spec: "tests/specs/ViewFrontierFail",
        args: &[],
        exit: 12,
        has: &[
            "Error: Invariant Inv is violated.",
            "3 states generated, 3 distinct states found, 1 states left on queue.",
            "The depth of the complete state graph search is 2.",
        ],
        lacks: &[],
    },
    // x = 1's A queues x = 3 before B's Assert, and C's x = 11 is never generated
    Want {
        spec: "tests/specs/tlc/ViewAssertFail",
        args: &[],
        exit: 14,
        has: &[
            "Error: The first argument of Assert evaluated to FALSE",
            "5 states generated, 5 distinct states found, 3 states left on queue.",
            "The depth of the complete state graph search is 2.",
        ],
        lacks: &["x = 11"],
    },
    // the CONSTRAINT prunes x = 101, which still breaks Inv, and x = 0's pruned x = 100
    // counts as generated before it
    Want {
        spec: "tests/specs/tlc/ViewPrunedFail",
        args: &[],
        exit: 12,
        has: &[
            "Error: Invariant Inv is violated.",
            "6 states generated, 4 distinct states found, 2 states left on queue.",
            "The depth of the complete state graph search is 2.",
        ],
        lacks: &[],
    },
];

#[test]
fn one_worker_stops_where_next_emits_the_failure() {
    for backend in ["interp"].into_iter().chain(BACKENDS) {
        for w in CASES {
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .args(["tlc", "-workers", "1"])
                .args(w.args)
                .arg(w.spec)
                .env("WARPSPEC_CACHE_DIR", cache_dir())
                .env("WARPSPEC_NO_GPU", "1")
                .cpu_backend_env(backend)
                .current_dir(repo())
                .output()
                .expect("run warpspec tlc");
            let text = stdout(&out);
            let at = format!("{} {backend}", w.spec);
            assert_eq!(
                out.status.code(),
                Some(w.exit),
                "{at}:\n{text}\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
            for line in w.has {
                assert_eq!(text.matches(line).count(), 1, "{at}: {line}\n{text}");
            }
            for line in w.lacks {
                assert!(!text.contains(line), "{at}: {line}\n{text}");
            }
        }
    }
}
