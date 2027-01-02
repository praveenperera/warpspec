//! How many entries TLC lists for a set, against `-maxSetSize`. A bound that is proven keeps a
//! check running, one that is not is counted as the set is built, and a stop that is WarpSpec's
//! own is never reported as TLC's error. Every answer here is TLC's

#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, run};
use serde_json::Value;

fn check(spec: &str, backend: &str, flags: &[&str]) -> (i32, Value) {
    let mut args = vec!["check", spec, "--cpu", "--json", "--cpu-backend", backend];
    args.extend_from_slice(flags);
    let out = run(&args);
    let v = json(&out);
    (out.status.code().unwrap(), v)
}

const TOO_MANY: &str = "Attempted to construct a set with too many elements";

/// The one step from eight members builds a set of `entries` entries, repeats included, and
/// none of them fails. TLC answers from that limit on and raises its size error below it
fn counted(name: &str, entries: u64, compiled: std::ops::RangeInclusive<u64>) {
    let spec = format!("tests/specs/room/{name}.tla");
    for limit in 11..=18 {
        let text = limit.to_string();
        for backend in ["jit", "interp"] {
            if backend == "jit" && !compiled.contains(&limit) {
                continue;
            }
            let what = format!("{name} {limit} {backend}");
            let (code, v) = check(&spec, backend, &["--max-set-size", &text]);
            if limit >= entries {
                assert_eq!(code, 0, "{what}: {v}");
                assert_eq!(counts(&v), (2, 2, 2), "{what}");
            } else {
                assert_eq!(code, 75, "{what}: {v}");
                let message = v["error"]["message"].as_str().unwrap();
                assert!(message.contains(TOO_MANY), "{what}: {message}");
            }
        }
    }
    let (code, v) = check(&spec, "jit", &[]);
    assert_eq!((code, counts(&v)), (0, (2, 2, 2)), "{name}: {v}");
}

#[test]
fn a_set_is_counted_as_tlc_lists_it() {
    let all = 11..=18;
    counted("UnionApart", 16, all.clone());
    counted("UnionOverlap", 12, all.clone());
    counted("UnionSame", 0, all.clone());
    counted("MinusRecord", 15, all.clone());
    counted("MinusTuple", 15, all.clone());
    counted("CapRecord", 15, all);
}

/// Where a receiver's own entries are only bounded, a small limit between the members and the
/// bound stops the compiled search without an answer
#[test]
fn a_receiver_that_is_only_bounded_answers_past_its_bound() {
    counted("UnionChain", 17, 11..=15);
    counted("TwoClauses", 17, 11..=15);
    counted("OtherClause", 16, 11..=15);
    counted("MinusRepeats", 16, 19..=19);
    for name in ["UnionChain", "TwoClauses", "OtherClause", "MinusRepeats"] {
        for limit in 11..=18 {
            let spec = format!("tests/specs/room/{name}.tla");
            let (code, v) = check(&spec, "jit", &["--max-set-size", &limit.to_string()]);
            if code == 1 {
                let message = v["error"]["message"].as_str().unwrap();
                assert!(!message.contains(TOO_MANY), "{name} {limit}: {message}");
                assert!(v["stats"].is_null(), "{name} {limit}: {v}");
            }
        }
    }
}

/// The error is the one TLC reaches first. An operand that fails is evaluated before the union
/// lists anything, and a map's fifteenth member only once the union under it was listed
#[test]
fn the_first_of_a_size_and_a_failing_member_is_reported() {
    for limit in [11, 14, 15, 16, 18] {
        for (name, listed) in [("MemberFails", 0), ("MapFails", 16)] {
            let spec = format!("tests/specs/room/{name}.tla");
            let want = match limit < listed {
                true => TOO_MANY,
                false => "Attempted to access index",
            };
            for backend in ["jit", "interp"] {
                let what = format!("{name} {limit} {backend}");
                let (code, v) = check(&spec, backend, &["--max-set-size", &limit.to_string()]);
                assert_eq!(code, 75, "{what}: {v}");
                let message = v["error"]["message"].as_str().unwrap();
                assert!(message.contains(want), "{what}: {message}");
            }
        }
    }
}

/// At the default limit, the set a function or a local copy gives is as large as what made it
/// lets it be
#[test]
fn a_set_taken_out_of_a_function_keeps_its_bound() {
    for (spec, code, totals) in [
        ("tests/specs/room/VoteFun.tla", 0, (16, 65, 5)),
        ("tests/specs/room/VoteIf.tla", 0, (16, 65, 5)),
        ("tests/specs/room/VoteRecord.tla", 0, (16, 65, 5)),
        ("tests/specs/room/VoteApply.tla", 0, (16, 65, 5)),
        ("tests/specs/room/VoteSym.tla", 0, (10, 41, 5)),
        ("tests/specs/room/VoteBad.tla", 13, (4, 4, 2)),
        ("tests/specs/room/Ring.tla", 0, (27, 55, 5)),
        // the set is narrowed, or built and narrowed, before the next clause adds to it
        ("tests/specs/room/FilterRing.tla", 0, (27, 55, 5)),
        ("tests/specs/room/FilterUnion.tla", 0, (72, 120, 5)),
        ("tests/specs/room/FilterMap.tla", 0, (203, 289, 5)),
        ("tests/specs/room/CapUnion.tla", 0, (51, 142, 5)),
    ] {
        let spill = tempfile::tempdir().unwrap();
        let spill = spill.path().to_str().unwrap();
        for (backend, flags) in [
            ("jit", &[][..]),
            (AUTO_COLD, &[]),
            ("interp", &[]),
            ("jit", &["--compact", "65536"]),
            ("auto", &["--compact", "65536"]),
            ("auto", &["--compact", "65536", "--spill", spill]),
        ] {
            let (found, v) = check(spec, backend, flags);
            assert_eq!(found, code, "{spec} {backend} {flags:?}: {v}");
            assert_eq!(counts(&v), totals, "{spec} {backend} {flags:?}");
            let trace = v["trace"].as_array().map_or(0, Vec::len);
            assert_eq!(trace, if code == 0 { 0 } else { 2 }, "{spec} {backend}");
        }
    }
}

/// TLC lists a product or a record set as `\E` or `\A` starts to walk it, one value for each
/// choice of its parts. The compiled walk holds one at a time, and counts as many
#[test]
fn a_product_a_bound_walks_is_counted_as_tlc_lists_it() {
    for (name, code, totals) in [
        ("WalkDefined", 0, (351, 651, 26)),
        ("WalkRecord", 0, (351, 651, 26)),
        ("WalkTuple", 0, (351, 651, 26)),
        ("WalkBesideRange", 0, (700, 1_876, 26)),
        ("WalkThree", 0, (2_882, 6_556, 21)),
        ("WalkFiltered", 0, (4, 8, 4)),
        ("WalkInvariant", 0, (18, 18, 18)),
        ("WalkViolated", 12, (108, 187, 15)),
        ("WalkFails", 75, (93, 158, 14)),
    ] {
        let spec = format!("tests/specs/room/{name}.tla");
        for (backend, flags) in [
            ("jit", &[][..]),
            (AUTO_COLD, &[]),
            ("auto", &["--compact", "65536"]),
        ] {
            let (got, v) = check(&spec, backend, flags);
            assert_eq!(got, code, "{name} {backend} {flags:?}: {v}");
            assert_eq!(counts(&v), totals, "{name} {backend} {flags:?}");
            let trace = v["trace"].as_array().map_or(0, Vec::len) as u64;
            let length = if code == 0 { 0 } else { totals.2 };
            assert_eq!(trace, length, "{name} {backend} {flags:?}: {v}");
        }
    }
    // the distinct states, states generated and depth TLC reports with its size error
    for (name, limit, code, totals) in [
        ("WalkDefined", 35, 75, (1, 1, 1)),
        ("WalkDefined", 36, 75, (3, 3, 2)),
        ("WalkDefined", 143, 75, (35, 55, 8)),
        ("WalkRecord", 60, 75, (6, 7, 3)),
        ("WalkBesideRange", 143, 75, (54, 112, 7)),
        ("WalkInvariant", 35, 75, (1, 1, 1)),
        ("WalkInvariant", 60, 76, (3, 3, 3)),
        ("WalkThree", 143, 75, (1, 1, 1)),
        ("WalkFiltered", 11, 75, (1, 1, 1)),
        ("WalkFiltered", 35, 0, (4, 8, 4)),
    ] {
        let spec = format!("tests/specs/room/{name}.tla");
        for backend in ["jit", "interp"] {
            let what = format!("{name} {limit} {backend}");
            let (got, v) = check(&spec, backend, &["--max-set-size", &limit.to_string()]);
            assert_eq!(got, code, "{what}: {v}");
            assert_eq!(counts(&v), totals, "{what}");
            if code != 0 {
                let message = v["error"]["message"].as_str().unwrap();
                assert!(message.contains(TOO_MANY), "{what}: {message}");
            }
        }
    }
}

/// Three templates of up to some hundreds of strands each, whose product has few members in
/// every state reached and more than any register holds by their widths alone
#[test]
fn a_product_of_counters_that_stay_small_answers() {
    let spec = "corpus/examples/specifications/glowingRaccoon/product.tla";
    for (backend, flags) in [("jit", &[][..]), ("auto", &["--compact", "65536"])] {
        let (code, v) = check(spec, backend, flags);
        assert_eq!(code, 0, "{backend} {flags:?}: {v}");
        assert_eq!(counts(&v), (305, 376, 23), "{backend} {flags:?}");
    }
}
