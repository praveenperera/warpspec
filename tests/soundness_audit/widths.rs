//! Layout widths and constant sizes past what the generator can hold: a `Len(s) <= N` bound of
//! 2^30 once wrapped the sequence's width in u32, so `Append` overran the word into the length
//! and the check passed where TLC finds a violation, and a constant interval of two billion
//! members was listed until memory ran out

use serde_json::Value;
use tempfile::tempdir;

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// `warpspec check --json` of a spec written as `name` with `extra` flags on `backend`
fn check(name: &str, tla: &str, cfg: &str, backend: &str, extra: &[&str]) -> (Option<i32>, Value) {
    let dir = tempdir().unwrap();
    let (p, c) = write_spec(dir.path(), name, tla, cfg);
    let spill = dir.path().join("spill");
    let mut args = vec![
        "check",
        arg(&p),
        arg(&c),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ];
    for a in extra {
        args.push(if *a == "SPILL" { arg(&spill) } else { a });
    }
    let out = run(&args);
    (out.status.code(), json(&out))
}

const SEQ_WRAP: &str = "---- MODULE SeqWrapConst ----\nEXTENDS Integers, Sequences\nCONSTANT MaxLen\nVARIABLES s\nBound == Len(s) <= MaxLen\nSmall == Len(s) \\notin {15}\nInit == s = <<>>\nNext == \\/ Len(s) < 20 /\\ s' = Append(s, Len(s) % 16)\n        \\/ Len(s) = 20 /\\ UNCHANGED s\n====\n";

const SEQ_WRAP_CFG: &str = "CONSTANT MaxLen = 1073741824\nINIT Init\nNEXT Next\nINVARIANT Small\nINVARIANT Bound\nCHECK_DEADLOCK FALSE\n";

/// TLC 2.19 finds `Small` violated at length 15, 16 distinct of 16 generated states, depth 16,
/// on every backend and storage mode: the bound of 2^30 four-bit elements sizes no layout, so
/// the sequence's length is left to `--seq-words`, which widening grows
#[test]
fn a_sequence_bound_no_layout_holds_does_not_wrap() {
    let modes: [&[&str]; 4] = [
        &[],
        &["--tlc-ints"],
        &["--compact", "16"],
        &["--compact", "16", "--spill", "SPILL"],
    ];
    for b in BACKENDS {
        for extra in modes {
            let (code, v) = check("SeqWrapConst", SEQ_WRAP, SEQ_WRAP_CFG, b, extra);
            assert_eq!(code, Some(12), "{b} {extra:?}: {v}");
            assert_eq!(v["violation"]["property"], "Small", "{b} {extra:?}: {v}");
            let trace = v["trace"].as_array().expect("a trace");
            assert_eq!(trace.len(), 16, "{b} {extra:?}: {v}");
            let last = trace[15]["vars"]["s"].as_array().expect("a sequence");
            let want: Vec<Value> = (0..15).map(Value::from).collect();
            assert_eq!(last, &want, "{b} {extra:?}");
        }
    }
}

/// TLC 2.19 tests `x \in 0..2000000000` without listing the interval: no error, 7 distinct of
/// 8 generated states, depth 7
#[test]
fn a_large_interval_is_tested_without_listing_it() {
    let tla = "---- MODULE RangeOOM ----\nEXTENDS Integers\nVARIABLES x\nInit == x = 5\nNext == x' = (x + 1) % 7\nInv == x \\in 0..2000000000\n====\n";
    for b in BACKENDS {
        let (code, v) = check(
            "RangeOOM",
            tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            b,
            &[],
        );
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (7, 8, 7), "{b}: {v}");
    }
}

/// `Cardinality(0..2^31-1)` asks the size of an interval past TLC's 32-bit integers, which
/// TLC 2026.11.28 raises evaluating the invariant on the initial state (exit 75), and every
/// backend keeps the interval described rather than list it until memory runs out
#[test]
fn an_interval_too_large_to_size_is_tlcs_error() {
    let tla = "---- MODULE P2 ----\nEXTENDS Integers, FiniteSets\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == Cardinality(0..2147483647) > 0\n====\n";
    for b in BACKENDS {
        let (code, v) = check(
            "P2",
            tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            b,
            &["--tlc-ints"],
        );
        assert_eq!(code, Some(75), "{b}: {v}");
        assert_eq!(v["error"]["kind"], "init_evaluation", "{b}: {v}");
        let message = v["error"]["message"].as_str().expect("a message");
        assert!(
            message.contains(
                "Size of interval value exceeds the maximum representable size (32bits): 0..2147483647"
            ),
            "{b}: {message}"
        );
    }
}

/// Sets of records of two shapes, `{a}` and `{b}`, joined with sets of `{a}` records whose
/// field ranges past the one the first sets hold: the union's encoding must widen the existing
/// `{a}` shape's field, which a merge of a variant record type with a plain one once skipped
/// because the shape was already there. TLC 2026.11.28 finds 861 distinct of 1302 generated
/// states at depth 2, and every backend and storage mode the same
#[test]
fn a_union_widens_an_existing_record_shape() {
    let tla = "---- MODULE WidenShape ----\nEXTENDS Naturals\nVARIABLES dst, src\n\
               Init == /\\ dst \\in {{[a |-> 0], [b |-> x]} : x \\in 0..20}\n        \
               /\\ src \\in {{[a |-> x]} : x \\in 0..20}\n\
               Next == dst' = dst \\cup src /\\ src' = src\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let modes: [&[&str]; 3] = [
        &[],
        &["--compact", "1024"],
        &["--compact", "1024", "--spill", "SPILL"],
    ];
    for b in ["interp"].into_iter().chain(BACKENDS) {
        for extra in modes {
            if (b == "interp" || b == crate::harness::AUTO_COLD) && !extra.is_empty() {
                // tier 0 runs no compact or spilled search
                continue;
            }
            let (code, v) = check("WidenShape", tla, cfg, b, extra);
            assert_eq!(code, Some(0), "{b} {extra:?}: {v}");
            assert_eq!(counts(&v), (861, 1302, 2), "{b} {extra:?}: {v}");
        }
    }
}
