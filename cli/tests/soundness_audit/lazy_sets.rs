//! Where TLC applies `-maxSetSize` (TLC 1.8.0). TLC lists a set operation's result into a
//! bounded `ValueVec` only when it builds it from a `Reducible`, a set enumeration or an
//! interval: `\cup` of two, `\cap` with either side one, `\` with the left side one, a filter
//! over one, and `UNION` of an enumeration of enumerations, deduplicated as it goes. Any
//! other result it keeps lazy, testing membership and walking `x' \in` with no bound and no
//! comparison of its members, and lists it, with its repeats, only to normalize it. Tier 0
//! once bounded every filter, `\cap`, `\` and `UNION`, stopping where TLC passes, and the
//! generator raised TLC's comparison error on a lazy union of mixed kinds, or answered a
//! filter over an interval past the bound by testing the one member asked about

use std::process::Command;

use crate::harness::{cache_dir, generator, repo, stdout};

/// What `warpspec tlc` gives on one CPU backend: its exit code and lines it prints once
struct Want {
    spec: &'static str,
    max_set_size: &'static str,
    /// The exit code on `interp`, `auto`, `jit` and `rustc`
    exits: [i32; 4],
    /// Lines every run that exits as TLC does prints once
    has: &'static [&'static str],
    /// TLC's exit code
    tlc: i32,
}

const BACKENDS: [&str; 4] = ["interp", "auto", "jit", "rustc"];

const PASSED: &[&str] = &["3 states generated, 2 distinct states found, 0 states left on queue."];

const STOPPED_AT_INIT: &[&str] = &[
    "Error: Evaluating Next failed computing a successor with action Next.",
    "x = 0",
    "1 states generated, 1 distinct states found, 0 states left on queue.",
];

const CASES: &[Want] = &[
    // `\cap` and `\` of two products, `UNION` of intervals and `SUBSET (1..10) \ {{2}}` stay
    // lazy, so membership in each passes under -maxSetSize 50
    Want {
        spec: "LazyCapMem",
        max_set_size: "50",
        exits: [0, 0, 0, 0],
        has: PASSED,
        tlc: 0,
    },
    Want {
        spec: "LazyDiffMem",
        max_set_size: "50",
        exits: [0, 0, 0, 0],
        has: PASSED,
        tlc: 0,
    },
    Want {
        spec: "LazyUnionMem",
        max_set_size: "50",
        exits: [0, 0, 0, 0],
        has: PASSED,
        tlc: 0,
    },
    Want {
        spec: "LazySubsetDiffMem",
        max_set_size: "50",
        exits: [0, 0, 0, 0],
        has: PASSED,
        tlc: 0,
    },
    // a filter over a product, and over a lazy union holding one, tests only the member
    // asked about; tier 0 declines the union, which the compiled tier answers
    Want {
        spec: "LazyFilterProductMem",
        max_set_size: "50",
        exits: [0, 0, 0, 0],
        has: PASSED,
        tlc: 0,
    },
    Want {
        spec: "LazyFilterCupMem",
        max_set_size: "50",
        exits: [1, 0, 0, 0],
        has: PASSED,
        tlc: 0,
    },
    // `x' \in` walks the lazy filter's 200 members with no bound
    Want {
        spec: "LazyFilterProductAssign",
        max_set_size: "50",
        exits: [0, 0, 0, 0],
        has: &["40201 states generated, 201 distinct states found, 0 states left on queue."],
        tlc: 0,
    },
    // UNION of two enumerations of 30 deduplicates to 31 members, under the bound
    Want {
        spec: "LazyUnionDedupCard",
        max_set_size: "50",
        exits: [0, 0, 0, 0],
        has: PASSED,
        tlc: 0,
    },
    Want {
        spec: "LazyUnionDedupMem",
        max_set_size: "50",
        exits: [0, 0, 0, 0],
        has: PASSED,
        tlc: 0,
    },
    // a filter over an interval is listed as TLC builds it, so its 100 members stop TLC
    // whatever member is asked about, a predicate that reads the state too; the compiled
    // tier stops on the bound while generating or refuses, never passing
    Want {
        spec: "LazyFilterIntervalBound",
        max_set_size: "50",
        exits: [75, 75, 1, 1],
        has: STOPPED_AT_INIT,
        tlc: 75,
    },
    Want {
        spec: "LazyFilterIntervalState",
        max_set_size: "50",
        exits: [75, 75, 1, 1],
        has: STOPPED_AT_INIT,
        tlc: 75,
    },
    // Cardinality normalizes UNION {1..30, 31..60}, listing 60 members
    Want {
        spec: "LazyUnionBound",
        max_set_size: "50",
        exits: [75, 75, 1, 1],
        has: STOPPED_AT_INIT,
        tlc: 75,
    },
    // `{0} \cup ((1..2) \X (1..2))` is lazy, so Init walks it without comparing 0 with a
    // tuple; the compiled tier, which lists every constant set, refuses it
    Want {
        spec: "LazyMixedCupInit",
        max_set_size: "1000000",
        exits: [0, 0, 1, 1],
        has: &["10 states generated, 5 distinct states found, 0 states left on queue."],
        tlc: 0,
    },
    // membership in a filter over the lazy union compares nothing, so x = 1 deadlocks
    Want {
        spec: "LazyMixedCupFilter",
        max_set_size: "1000000",
        exits: [1, 11, 11, 11],
        has: &[
            "Error: Deadlock reached.",
            "x = 1",
            // the compiled tier counts the deadlocked state as left on the queue, which TLC
            // does not, on any deadlock
            "2 states generated, 2 distinct states found,",
        ],
        tlc: 11,
    },
    // `x' \in` walks the filter, and the state x = <<1, 1>> stops TLC on its comparison with
    // x = 0's
    Want {
        spec: "LazyMixedCupFilterAssign",
        max_set_size: "1000000",
        exits: [75, 75, 1, 1],
        has: &[
            "x = <<1, 1>>",
            "6 states generated, 5 distinct states found, 3 states left on queue.",
        ],
        tlc: 75,
    },
    // `\E` normalizes the union, comparing 0 with a tuple: TLC's exit 75, which every
    // backend declines rather than answer
    Want {
        spec: "LazyMixedCupExists",
        max_set_size: "1000000",
        exits: [1, 1, 1, 1],
        has: &[],
        tlc: 75,
    },
];

#[test]
fn max_set_size_bounds_only_the_sets_tlc_lists() {
    for w in CASES {
        for (backend, exit) in BACKENDS.into_iter().zip(w.exits) {
            let spec = format!("cli/tests/specs/tlc/{}", w.spec);
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .args(["tlc", "-workers", "1", "-maxSetSize", w.max_set_size, &spec])
                .env("WARPSPEC_CACHE_DIR", cache_dir())
                .env("WARPSPEC_GEN", generator())
                .env("WARPSPEC_NO_GPU", "1")
                .env("WARPSPEC_CPU_BACKEND", backend)
                .current_dir(repo())
                .output()
                .expect("run warpspec tlc");
            let text = stdout(&out);
            let at = format!("{} {backend}", w.spec);
            assert_eq!(
                out.status.code(),
                Some(exit),
                "{at}:\n{text}\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
            // a backend that declines prints none of TLC's report
            if exit != w.tlc {
                continue;
            }
            for line in w.has {
                assert_eq!(text.matches(line).count(), 1, "{at}: {line}\n{text}");
            }
        }
    }
}
