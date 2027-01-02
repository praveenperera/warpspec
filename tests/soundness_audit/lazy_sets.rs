//! Where TLC applies `-maxSetSize` (TLC 1.8.0). TLC lists a set operation's result into a
//! bounded `ValueVec` only when it builds it from a `Reducible`, a set enumeration or an
//! interval: `\cup` of two, `\cap` with either side one, `\` with the left side one, a filter
//! over one, and `UNION` of an enumeration of enumerations, deduplicated as it goes. Any
//! other result it keeps lazy, testing membership and walking `x' \in` with no bound and no
//! comparison of its members, and lists it, with its repeats, only to normalize it. Tier 0
//! once bounded every filter, `\cap`, `\` and `UNION`, stopping where TLC passes, and the
//! generator raised TLC's comparison error on a lazy union of mixed kinds, or answered a
//! filter over an interval past the bound by testing the one member asked about. TLC tests
//! a member of a lazy set against the sets it was built from, and a set kept inside a value
//! stays as TLC built it, so tier 0 keeps both rather than its listing

use std::process::Command;

use crate::harness::{SelectCpu, cache_dir, repo, stdout};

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

const BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &["interp", "auto", "jit", "rustc"],
    fast: &["interp", "auto", "jit"],
};

const PASSED: &[&str] = &["3 states generated, 2 distinct states found, 0 states left on queue."];

const STOPPED_AT_INIT: &[&str] = &[
    "Error: TLC threw an unexpected exception.",
    "x = 0",
    "1 states generated, 1 distinct states found, 0 states left on queue.",
];

/// A successor that stops TLC, which the compiled tier counts as left on the queue
const STOPPED_IN_NEXT: &[&str] = &[
    "Error: TLC threw an unexpected exception.",
    "x = 0",
    "1 states generated, 1 distinct states found,",
];

const CASES: &[Want] = &[
    // `\cap` and `\` of two products, `UNION` of intervals and `SUBSET (1..10) \ {{2}}` stay
    // lazy, so membership in each passes under -maxSetSize 50. A compiled search charges a
    // `UNION` for all it may list, so it stops where that count passes the bound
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
        exits: [0, 0, 1, 1],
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
    // asked about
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
        exits: [0, 0, 0, 0],
        has: PASSED,
        tlc: 0,
    },
    // `x' \in` walks the lazy filter's 200 members with no bound, where a compiled
    // search lists the 400 of the product and stops
    Want {
        spec: "LazyFilterProductAssign",
        max_set_size: "50",
        exits: [0, 0, 1, 1],
        has: &["40201 states generated, 201 distinct states found, 0 states left on queue."],
        tlc: 0,
    },
    // UNION of two enumerations of 30 deduplicates to 31 members, under the bound; a compiled
    // search counts the 60 written and stops
    Want {
        spec: "LazyUnionDedupCard",
        max_set_size: "50",
        exits: [0, 0, 1, 1],
        has: PASSED,
        tlc: 0,
    },
    Want {
        spec: "LazyUnionDedupMem",
        max_set_size: "50",
        exits: [0, 0, 1, 1],
        has: PASSED,
        tlc: 0,
    },
    // a filter over an interval is listed as TLC builds it, so its 100 members stop TLC
    // whatever member is asked about, a predicate that reads the state too
    Want {
        spec: "LazyFilterIntervalBound",
        max_set_size: "50",
        exits: [75, 75, 75, 75],
        has: STOPPED_AT_INIT,
        tlc: 75,
    },
    Want {
        spec: "LazyFilterIntervalState",
        max_set_size: "50",
        exits: [75, 75, 75, 75],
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
    // tuple
    Want {
        spec: "LazyMixedCupInit",
        max_set_size: "1000000",
        exits: [0, 0, 0, 0],
        has: &["10 states generated, 5 distinct states found, 0 states left on queue."],
        tlc: 0,
    },
    // membership in a filter over the lazy union compares nothing, so x = 1 deadlocks; tier 0
    // tests 1 against the union and then the predicate, as TLC does
    Want {
        spec: "LazyMixedCupFilter",
        max_set_size: "1000000",
        exits: [11, 11, 11, 11],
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
    // x = 0's; the compiled tier walks the unbuilt union as TLC does and stops there too
    Want {
        spec: "LazyMixedCupFilterAssign",
        max_set_size: "1000000",
        exits: [75, 75, 75, 75],
        has: &[
            "x = <<1, 1>>",
            "6 states generated, 5 distinct states found, 3 states left on queue.",
        ],
        tlc: 75,
    },
    // `\E` normalizes the union, comparing 0 with a tuple: TLC's exit 75, which a
    // compiled search declines rather than answer
    Want {
        spec: "LazyMixedCupExists",
        max_set_size: "1000000",
        exits: [75, 75, 1, 1],
        has: STOPPED_AT_INIT,
        tlc: 75,
    },
    // TLC tests `<<1, "a">>` against the sets a lazy filter, `\cap` or `\` was built from,
    // reaching `"a" \in 1..2`, never against its listing, which holds no member like it.
    // The filter, intersection and difference test their operands as TLC does: tier 0 tests
    // a filter written in place against its set first, which fails on `"a"` as TLC's does
    Want {
        spec: "LazyFiltProdMemErr",
        max_set_size: "1000000",
        exits: [75, 75, 75, 75],
        has: STOPPED_IN_NEXT,
        tlc: 75,
    },
    Want {
        spec: "LazyCapProdMemErr",
        max_set_size: "1000000",
        exits: [75, 75, 75, 75],
        has: STOPPED_IN_NEXT,
        tlc: 75,
    },
    Want {
        spec: "LazyDiffProdMemErr",
        max_set_size: "1000000",
        exits: [75, 75, 75, 75],
        has: STOPPED_IN_NEXT,
        tlc: 75,
    },
    Want {
        spec: "LazyFiltRecMemErr",
        max_set_size: "1000000",
        exits: [75, 75, 75, 75],
        has: STOPPED_IN_NEXT,
        tlc: 75,
    },
    Want {
        spec: "LazyFiltFunMemErr",
        max_set_size: "1000000",
        exits: [75, 75, 75, 75],
        has: STOPPED_IN_NEXT,
        tlc: 75,
    },
    Want {
        spec: "LazyFiltSubsetMemErr",
        max_set_size: "1000000",
        exits: [75, 75, 75, 75],
        has: STOPPED_IN_NEXT,
        tlc: 75,
    },
    // in Init, where tier 0 once passed with "No error has been found"
    Want {
        spec: "LazyFiltProdInitErr",
        max_set_size: "1000000",
        exits: [75, 75, 75, 75],
        has: &["Error: TLC was unable to fingerprint."],
        tlc: 75,
    },
    // `x' \subseteq` tests the filter as TLC does, where tier 0 once passed
    Want {
        spec: "LazySubEqFiltMemErr",
        max_set_size: "1000000",
        exits: [75, 75, 75, 75],
        has: &[
            "Error: TLC threw an unexpected exception.",
            "x = {}",
            "1 states generated, 1 distinct states found, 0 states left on queue.",
        ],
        tlc: 75,
    },
    // a filter kept in a state is one TLC listed to fingerprint the state, so it tests
    // `<<1, "a">>` against the listing, comparing only first components; a
    // compiled search stops at `"a"` against an integer
    Want {
        spec: "LazyStoredFilt",
        max_set_size: "1000000",
        exits: [11, 11, 1, 1],
        has: &[
            "Error: Deadlock reached.",
            "x = 2",
            "2 states generated, 2 distinct states found,",
        ],
        tlc: 11,
    },
    // a product kept in a tuple or set enumeration is still no set enumeration, so
    // `T[1] \cup T[2]` and `UNION {...}` of products stay lazy past the bound
    Want {
        spec: "LazyTupCupFiltMem",
        max_set_size: "50",
        exits: [11, 11, 1, 1],
        has: &[
            "Error: Deadlock reached.",
            "x = 1",
            "2 states generated, 2 distinct states found,",
        ],
        tlc: 11,
    },
    Want {
        spec: "LazyUnionLitProd",
        max_set_size: "50",
        exits: [11, 11, 1, 1],
        has: &[
            "Error: Deadlock reached.",
            "x = 1",
            "2 states generated, 2 distinct states found,",
        ],
        tlc: 11,
    },
    Want {
        spec: "LazySubEqUnionLit",
        max_set_size: "50",
        exits: [0, 0, 1, 1],
        has: &["17 states generated, 4 distinct states found, 0 states left on queue."],
        tlc: 0,
    },
    // Permutations pre-sizes its 5! = 120 functions, which -maxSetSize never bounds
    Want {
        spec: "LazySubEqPerms5",
        max_set_size: "50",
        exits: [0, 0, 1, 1],
        has: &["17 states generated, 4 distinct states found, 0 states left on queue."],
        tlc: 0,
    },
    Want {
        spec: "LazySymPerms5",
        max_set_size: "50",
        exits: [0, 0, 0, 0],
        has: &["10 states generated, 1 distinct states found, 0 states left on queue."],
        tlc: 0,
    },
];

#[test]
fn max_set_size_bounds_only_the_sets_tlc_lists() {
    for w in CASES {
        for (backend, exit) in BACKENDS.into_iter().zip(w.exits) {
            let spec = format!("tests/specs/tlc/{}", w.spec);
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .args(["tlc", "-workers", "1", "-maxSetSize", w.max_set_size, &spec])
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
                Some(exit),
                "{at}:\n{text}\n{}",
                String::from_utf8_lossy(&out.stderr)
            );
            // a backend that declines prints none of TLC's report
            if exit != w.tlc {
                assert!(!text.contains("states generated"), "{at}:\n{text}");
                continue;
            }
            for line in w.has {
                assert_eq!(text.matches(line).count(), 1, "{at}: {line}\n{text}");
            }
        }
    }
}
