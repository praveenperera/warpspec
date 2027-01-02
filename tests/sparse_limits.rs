//! Cross-check the exact search prefix and trace against a one-worker TLC run
#[path = "support/harness.rs"]
mod harness;

use harness::{counts, json, run};
use serde_json::{Value, json};
use std::fs;

const BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &["jit", "rustc", "interp", "auto"],
    fast: &["jit", "interp", "auto"],
};

fn check(body: &str, config: &str, backend: &str, extra: &[&str], exit: i32) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Sparse.tla");
    let cfg = dir.path().join("Sparse.cfg");
    fs::write(
        &spec,
        format!(
            "---- MODULE Sparse ----\nEXTENDS Integers, FiniteSets\nVARIABLE s\n{body}\n====\n"
        ),
    )
    .unwrap();
    fs::write(&cfg, format!("INIT Init NEXT Next {config}\n")).unwrap();
    let mut args = vec![
        "check",
        spec.to_str().unwrap(),
        cfg.to_str().unwrap(),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(exit), "{backend}: {v}");
    if backend != "auto" && exit != 1 {
        assert_eq!(v["cpu_backend"], backend, "{v}");
    }
    v
}

#[test]
fn wide_intermediate_is_filtered_before_storage() {
    let body = r"Init == s = {1000000}
WideSet == (1..65) \cup s
Next == s' = {i \in WideSet : i = 65 \/ i = 1000000}
Inv == /\ Cardinality(WideSet) = 66
       /\ {i % 2 : i \in WideSet} = {0, 1}
       /\ WideSet \ s \subseteq 1..65
       /\ s \cap WideSet = s
       /\ \A i \in WideSet : i > 0
Small == Cardinality(s) = 1";
    for backend in BACKENDS {
        // the states every backend keeps hold two members, but a compiled layout for the
        // successors has a slot for each number up to 1000000
        let compiled = matches!(backend, "jit" | "rustc");
        let exit = if compiled { 1 } else { 0 };
        let pass = check(body, "INVARIANT Inv", backend, &["--set-cap", "2"], exit);
        if compiled {
            assert_eq!(pass["result"], "stopped", "{pass}");
            assert_eq!(pass["error"]["reason"], "unsupported", "{pass}");
            for part in ["stats", "stopped_bfs", "compiled_bfs", "trace", "violation"] {
                assert!(pass[part].is_null(), "{part}: {pass}");
            }
        } else {
            assert_eq!(pass["result"], "ok", "{pass}");
            assert_eq!(counts(&pass), (2, 3, 2));
        }
        let v = check(
            body,
            "INVARIANT Inv Small",
            backend,
            &["--set-cap", "2"],
            12,
        );
        assert_eq!(v["violation"]["property"], "Small", "{v}");
        assert_eq!(counts(&v), (2, 2, 2));
        assert_eq!(v["trace"][0]["vars"]["s"], json!([1000000]));
        assert_eq!(v["trace"][1]["tla"]["s"], "{65, 1000000}");
    }
}

#[test]
fn a_pruned_payload_can_cross_the_mask_boundary() {
    let body = r"Init == s = {1000000}
Next == s' = s \cup 1..65
Keep == Cardinality(s) <= 1
Inv == Cardinality(s) <= 65";
    let expected = (1..=65).chain([1000000]).collect::<Vec<_>>();
    for backend in BACKENDS {
        let v = check(
            body,
            "CONSTRAINT Keep INVARIANT Inv",
            backend,
            &["--set-cap", "1"],
            12,
        );
        assert_eq!(counts(&v), (1, 2, 1), "{v}");
        assert_eq!(v["violation"]["property"], "Inv");
        assert_eq!(v["trace"][1]["pruned"], true);
        assert_eq!(v["trace"][1]["vars"]["s"], json!(expected));
    }
}

const GROW: &str = r"Init == s = {1000000}
Next == s' = s \cup {Cardinality(s), 1000000, Cardinality(s)}
Keep == Cardinality(s) < 3
Small == Cardinality(s) < 3";

#[test]
fn pruned_trace_holds_all_members_independently_of_the_kept_limit() {
    for backend in BACKENDS {
        for flags in [
            &["--set-cap", "2"][..],
            &["--set-cap", "1", "--no-auto-widen"],
        ] {
            let v = check(GROW, "CONSTRAINT Keep INVARIANT Small", backend, flags, 12);
            assert_eq!(counts(&v), (2, 3, 2), "{v}");
            assert_eq!(v["violation"]["property"], "Small");
            let trace = v["trace"].as_array().unwrap();
            assert_eq!(trace.len(), 3);
            assert_eq!(trace[0]["vars"]["s"], json!([1000000]));
            assert_eq!(trace[1]["vars"]["s"], json!([1, 1000000]));
            assert_eq!(trace[2]["vars"]["s"], json!([1, 2, 1000000]));
            assert_eq!(trace[2]["pruned"], true);
        }
    }
}

/// `Keep` no longer proves a capacity, so `--set-cap` gives the room. TLC: Small is violated
/// after 5 distinct states of 6 generated, at depth 5
#[test]
<<<<<<< 8a7564f476a9cb68fcb3bd866ccadc7956451f6e
fn explicit_capacity_stops_at_the_kept_variable_without_publishing_an_answer() {
    for backend in crate::harness::active_backends(&["jit", "rustc", "auto"]) {
        let v = check(
            GROW,
            "CONSTRAINT Keep INVARIANT Small",
            backend,
            &["--set-cap", "1", "--no-auto-widen"],
            1,
        );
        assert_eq!(v["result"], "stopped", "{v}");
        assert_eq!(v["error"]["kind"], "encoding_overflow");
        assert_eq!(v["error"]["cause"]["kind"], "set_cap");
        assert_eq!(v["error"]["cause"]["at"], "s");
        for field in ["stats", "trace", "violation"] {
            assert!(v[field].is_null(), "{v}");
||||||| 7e32ce302
fn explicit_capacity_stops_at_the_kept_variable_without_publishing_an_answer() {
    for backend in ["jit", "rustc", "auto"] {
        let v = check(
            GROW,
            "CONSTRAINT Keep INVARIANT Small",
            backend,
            &["--set-cap", "1", "--no-auto-widen"],
            1,
        );
        assert_eq!(v["result"], "stopped", "{v}");
        assert_eq!(v["error"]["kind"], "encoding_overflow");
        assert_eq!(v["error"]["cause"]["kind"], "set_cap");
        assert_eq!(v["error"]["cause"]["at"], "s");
        for field in ["stats", "trace", "violation"] {
            assert!(v[field].is_null(), "{v}");
=======
fn a_kept_set_past_the_selected_capacity_stops_without_publishing_an_answer() {
    let open = GROW
        .replace("Keep == Cardinality(s) < 3", r"Keep == 5 \notin s")
        .replace("Small == Cardinality(s) < 3", r"Small == 5 \notin s");
    let cfg = "CONSTRAINT Keep INVARIANT Small";
    for lock in [&[][..], &["--no-auto-widen"]] {
        let flags = |cap| [&["--set-cap", cap][..], lock].concat();
        for backend in ["jit", "rustc"] {
            let v = check(&open, cfg, backend, &flags("1"), 1);
            assert_eq!(v["result"], "stopped", "{v}");
            assert_eq!(v["error"]["kind"], "encoding_overflow", "{v}");
            for field in ["stats", "trace", "violation"] {
                assert!(v[field].is_null(), "{v}");
            }
        }
        for (backend, cap) in [("auto", "1"), ("interp", "1"), ("jit", "6")] {
            let v = check(&open, cfg, backend, &flags(cap), 12);
            assert_eq!(counts(&v), (5, 6, 5), "{backend}: {v}");
            assert_eq!(v["violation"]["property"], "Small", "{backend}: {v}");
            assert_eq!(
                v["trace"].as_array().map(Vec::len),
                Some(6),
                "{backend}: {v}"
            );
>>>>>>> 91f62232cf46e4e0d27d8b655573aaa8b28a7d88
        }
    }
}

#[test]
fn function_domains_of_every_scalar_kind_fit_beside_a_smaller_listed_set() {
    // TLC 2026.11.28 passes both (exit 0) with 8 distinct of 16 generated over model value
    // keys and 4 of 8 over Boolean keys, at depth 1. The one-member set literal must not
    // narrow the room DOMAIN s needs for all its keys
    for (body, config, want) in [
        (
            r"CONSTANTS P1, P2, P3
Init == s \in [{P1, P2, P3} -> {P1, P2}]
Next == s' = [s EXCEPT ![P3] = s[P1]]
Inv == /\ {s[P1]} \subseteq DOMAIN s
       /\ Cardinality(DOMAIN s) = 3",
            "CONSTANTS P1 = P1 P2 = P2 P3 = P3 INVARIANT Inv",
            (8, 16, 1),
        ),
        (
            r"Init == s \in [BOOLEAN -> BOOLEAN]
Next == s' = [s EXCEPT ![TRUE] = s[FALSE]]
Inv == /\ {s[FALSE]} \subseteq DOMAIN s
       /\ Cardinality(DOMAIN s) = 2",
            "INVARIANT Inv",
            (4, 8, 1),
        ),
    ] {
        for backend in BACKENDS {
            let v = check(body, config, backend, &[], 0);
            assert_eq!(v["result"], "ok", "{backend}: {v}");
            assert_eq!(counts(&v), want, "{backend}: {v}");
        }
    }
}

#[test]
fn record_set_fields_are_compared_in_tlc_name_order() {
    // TLC 2026.11.28 tests the field b first, as it interned "b" before "a", and raises its
    // comparison error for 1 against "bad" on the initial state (exit 75); written order
    // would find the invariant false (exit 12)
    let body = r#"Init == s = {[b |-> 1, a |-> 2]}
Next == s' = s
Inv == s \subseteq [a : {1}, b : {"bad"}]"#;
    for backend in BACKENDS {
        let v = check(body, "INVARIANT Inv", backend, &[], 75);
        assert_eq!(v["result"], "error", "{v}");
        assert_eq!(v["error"]["kind"], "evaluation", "{v}");
        assert_eq!(counts(&v), (1, 1, 1), "{v}");
    }
}

/// What a backend gives for a [`LimitCase`]: TLC's answer, or a typed decline that reports no
/// part of an answer
#[derive(Clone, Copy, Debug)]
enum Gives {
    Answers,
    Declines,
}
use Gives::{Answers, Declines};

/// A spec over shared lazy definitions checked with `--max-set-size`, with TLC 2026.11.28's
/// exit, generated, distinct and queue counts, the start of its error message and the values
/// of `x` along its counterexample, and what tier 0 and the compiled backends give for it
struct LimitCase {
    name: &'static str,
    defs: &'static str,
    init: &'static str,
    next: &'static str,
    inv: &'static str,
    cfg: &'static str,
    limit: u64,
    exit: i32,
    counts: (u64, u64, u64),
    fault: &'static str,
    trace: &'static str,
    tier0: Gives,
    compiled: Gives,
}

/// `P` is a powerset, `Q` and `U` unions TLC walks with repeats until something converts them,
/// `R` a record holding one, and `D` the enumeration `Q` equals
const LIMIT_DEFS: &str = r"P == SUBSET {1,2}
Q == P \cup P
U == Q \cup P
R == [u |-> (P \cup P) \cup P]
D == {{},{1},{2},{1,2}}";

/// Every case confirmed against TLC 2026.11.28 with `-workers 1 -maxSetSize <limit>`. Exit 255
/// is TLC classifying a size error by the phase that lists a product with repeats, which no
/// backend follows, so all of them decline it
const LIMIT_CASES: &[LimitCase] = &[
    LimitCase {
        name: "A1",
        defs: "C(a) == Cardinality(a)",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "Cardinality(U) = 4",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (1, 1, 1),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "A13",
        defs: "C(a) == Cardinality(a)",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "U = P",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (1, 1, 1),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "A20",
        defs: "C(a) == Cardinality(a)",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "Cardinality(SUBSET U) = 16",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (1, 1, 1),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "A27",
        defs: "C(a) == Cardinality(a)",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "\\A a \\in U: TRUE",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (1, 1, 1),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "A33",
        defs: "C(a) == Cardinality(a)",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "Cardinality(U \\cap P) = 4",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (1, 1, 1),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "A36",
        defs: "C(a) == Cardinality(a)",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "IsFiniteSet(TLCEval(U))",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (1, 1, 1),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "B2",
        defs: "",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "P \\subseteq U",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (2, 1, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "B5",
        defs: "",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "(SUBSET U) \\subseteq (SUBSET P)",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (2, 1, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "B7",
        defs: "",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "Cardinality(SUBSET {U}) = 2",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (2, 1, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "B14",
        defs: "",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "[a \\in U |-> 1][{}] = 1",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (2, 1, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "B19",
        defs: "",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "Cardinality(1..11) = 11",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (2, 1, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "B20",
        defs: "",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "Cardinality({a \\in 1..12 : a <= 10}) = 10",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (2, 1, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "C1",
        defs: "",
        init: "x = U",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (1, 0, 0),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "C6",
        defs: "",
        init: "x \\in U",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (16, 4, 0),
        fault: "",
        trace: "",
        tier0: Declines,
        compiled: Declines,
    },
    LimitCase {
        name: "C8",
        defs: "",
        init: "x \\in SUBSET U",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (0, 0, 0),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "C9",
        defs: "",
        init: "x \\subseteq U",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (0, 0, 0),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "C12",
        defs: "",
        init: "x \\in [U -> {0}]",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (0, 0, 0),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Declines,
    },
    LimitCase {
        name: "C13",
        defs: "",
        init: "x \\in SUBSET P",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (32, 16, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "C14",
        defs: "",
        init: "x \\subseteq P",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (32, 16, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "C16",
        defs: "",
        init: "x = U",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "",
        limit: 12,
        exit: 0,
        counts: (2, 1, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Declines,
    },
    LimitCase {
        name: "CP1",
        defs: "",
        init: "x = P",
        next: "x' = U",
        inv: "TRUE",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (2, 1, 0),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Declines,
    },
    LimitCase {
        name: "CP2",
        defs: "",
        init: "x = {}",
        next: "x' \\in SUBSET U",
        inv: "TRUE",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (1, 1, 0),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Declines,
    },
    LimitCase {
        name: "CP4",
        defs: "Keep == FALSE /\\ x = P",
        init: "x = U",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "CONSTRAINT Keep",
        limit: 10,
        exit: 0,
        counts: (1, 0, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Declines,
    },
    LimitCase {
        name: "CP5",
        defs: "Keep == x # U",
        init: "x = U",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "CONSTRAINT Keep",
        limit: 10,
        exit: 75,
        counts: (1, 0, 0),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "CP6",
        defs: "V == 0 + IF {} \\in x THEN 0 ELSE 1",
        init: "x = U",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "VIEW V",
        limit: 10,
        exit: 0,
        counts: (2, 1, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Declines,
    },
    LimitCase {
        name: "CP7",
        defs: "V == IF x=0 THEN U ELSE P",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "VIEW V",
        limit: 10,
        exit: 75,
        counts: (1, 0, 0),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "CP8",
        defs: "Act == x'=1 /\\ Cardinality(U)=4",
        init: "x = 0",
        next: "x' = 1",
        inv: "TRUE",
        cfg: "ACTION_CONSTRAINT Act",
        limit: 10,
        exit: 75,
        counts: (2, 1, 0),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Declines,
    },
    LimitCase {
        name: "CP9",
        defs: "",
        init: "x = 0",
        next: "x' = 1",
        inv: "x=0 \\/ Cardinality(U)=4",
        cfg: "",
        limit: 10,
        exit: 76,
        counts: (2, 2, 0),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "[0, 1]",
        tier0: Answers,
        compiled: Declines,
    },
    LimitCase {
        name: "D4",
        defs: "",
        init: "Cardinality(Q)=4 /\\ x \\in Q",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (8, 4, 0),
        fault: "",
        trace: "",
        tier0: Declines,
        compiled: Declines,
    },
    LimitCase {
        name: "DX2",
        defs: "",
        init: "x \\in [a:Q,b:{0,1}]",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (24, 8, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Declines,
    },
    LimitCase {
        name: "DX4",
        defs: "",
        init: "x \\in (Q \\cap P) \\cup P",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (16, 4, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Declines,
    },
    LimitCase {
        name: "DA2",
        defs: "",
        init: "x = (Q \\cap P) \\cup P",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (1, 0, 0),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "DA5",
        defs: "",
        init: "x = Q \\X {0,1}",
        next: "UNCHANGED x",
        inv: "TRUE",
        cfg: "",
        limit: 10,
        exit: 255,
        counts: (1, 1, 1),
        fault: "",
        trace: "",
        tier0: Declines,
        compiled: Declines,
    },
    LimitCase {
        name: "E1",
        defs: "",
        init: "x = {}",
        next: "x' \\in (P \\cup P)",
        inv: "TRUE",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (33, 4, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "E2",
        defs: "",
        init: "x = {}",
        next: "x' \\in (TLCEval(SUBSET {1,2}) \\cup TLCEval(SUBSET {1,2}))",
        inv: "TRUE",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (17, 4, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "E3",
        defs: "",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "Cardinality((1..11) \\cup {})=11",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (1, 1, 1),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "E4",
        defs: "",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "Cardinality((1..10) \\cup {})=10",
        cfg: "",
        limit: 1,
        exit: 0,
        counts: (2, 1, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "E6",
        defs: "",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "Len(<<1,2,3,4,5,6,7,8,9,10>> @@ (11 :> 0))=11",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (1, 1, 1),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "E7",
        defs: "",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "Len(<<1,2,3,4,5,6,7,8,9,10>> @@ (10 :> 0))=10",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (2, 1, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "E8",
        defs: "",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "Len(SelectSeq(<<1,2,3,4,5,6,7,8,9,10,11>>, LAMBDA a: TRUE))=11",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (1, 1, 1),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "E9",
        defs: "",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "Len(SelectSeq(<<1,2,3,4,5,6,7,8,9,10,11>>, LAMBDA a: a <= 10))=10",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (2, 1, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "E10",
        defs: "",
        init: "x = 1..2",
        next: "UNCHANGED x",
        inv: "Cardinality(TLCEval((SUBSET x) \\cup (SUBSET x)) \\cup {{3},{4},{5}}) = 7",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (1, 1, 1),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "E11",
        defs: "",
        init: "x = 1..2",
        next: "UNCHANGED x",
        inv: "Cardinality(TLCEval((SUBSET x) \\cup (SUBSET x)) \\cup {{3},{4}}) = 6",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (2, 1, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "E12",
        defs: "",
        init: "x = 1..2",
        next: "UNCHANGED x",
        inv: "Cardinality(TLCEval(P \\cup P) \\cup {{3},{4},{5}}) = 7",
        cfg: "",
        limit: 10,
        exit: 0,
        counts: (2, 1, 0),
        fault: "",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "E13",
        defs: "",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "Cardinality({IF a=12 THEN 1 \\div 0 ELSE 1 : a \\in 1..12}) = 1",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (1, 1, 1),
        fault: "Attempted to construct a set with too many elements (>10).",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "E13 at 12",
        defs: "",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "Cardinality({IF a=12 THEN 1 \\div 0 ELSE 1 : a \\in 1..12}) = 1",
        cfg: "",
        limit: 12,
        exit: 75,
        counts: (1, 1, 1),
        fault: "The second argument of \\div is 0.",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "E14",
        defs: "",
        init: "x = 0",
        next: "UNCHANGED x",
        inv: "Cardinality({IF a=10 THEN 1 \\div 0 ELSE 1 : a \\in 1..12}) = 1",
        cfg: "",
        limit: 10,
        exit: 75,
        counts: (1, 1, 1),
        fault: "The second argument of \\div is 0.",
        trace: "",
        tier0: Answers,
        compiled: Answers,
    },
    LimitCase {
        name: "F1",
        defs: "M == {[zz1 |-> 2, zz2 |-> x]} \\cup [{\"zz1\",\"zz2\"} -> {1}]\nT == [zz1 : {1}, zz2 : {\"bad\"}]",
        init: "x = 0",
        next: "x' = 1",
        inv: "x=0 \\/ M \\subseteq T",
        cfg: "",
        limit: 10,
        exit: 12,
        counts: (2, 2, 0),
        fault: "",
        trace: "[0, 1]",
        tier0: Answers,
        compiled: Declines,
    },
    LimitCase {
        name: "F3",
        defs: "M == {[zz1 |-> 2, zz2 |-> x]} \\cup [{\"zz1\",\"zz2\"} -> {1}]\nT == [zz1 : {1}, zz2 : {\"bad\"}]",
        init: "x = 0",
        next: "x' = 1",
        inv: "x=0 \\/ (SUBSET M) \\subseteq (SUBSET T)",
        cfg: "",
        limit: 10,
        exit: 12,
        counts: (2, 2, 0),
        fault: "",
        trace: "[0, 1]",
        tier0: Answers,
        compiled: Declines,
    },
    LimitCase {
        name: "F4",
        defs: "M == {[zz1 |-> 2, zz2 |-> x]} \\cup [{\"zz1\",\"zz2\"} -> {1}]\nT == [zz1 : {1}, zz2 : {\"bad\"}]",
        init: "x = 0",
        next: "x' = 1",
        inv: "x=0 \\/ (SUBSET TLCEval(M)) \\subseteq (SUBSET T)",
        cfg: "",
        limit: 10,
        exit: 76,
        counts: (2, 2, 0),
        fault: "Attempted to compare integer 1 with non-integer:",
        trace: "[0, 1]",
        tier0: Answers,
        compiled: Declines,
    },
    LimitCase {
        name: "G2",
        defs: "",
        init: "x = {1,1,65,130}",
        next: "x' = {65}",
        inv: "Cardinality(x)>1",
        cfg: "",
        limit: 10,
        exit: 12,
        counts: (2, 2, 0),
        fault: "",
        trace: "[[1, 65, 130], [65]]",
        tier0: Answers,
        compiled: Answers,
    },
];

fn check_limit(case: &LimitCase, backend: &str) {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Limits.tla");
    let cfg = dir.path().join("Limits.cfg");
    fs::write(
        &spec,
        format!(
            "---- MODULE Limits ----\nEXTENDS Integers, FiniteSets, Sequences, TLC\nVARIABLE x\n\
             {LIMIT_DEFS}\n{}\nInit == {}\nNext == {}\nInv == {}\n====\n",
            case.defs, case.init, case.next, case.inv
        ),
    )
    .unwrap();
    fs::write(
        &cfg,
        format!(
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n{}\n",
            case.cfg
        ),
    )
    .unwrap();
    let limit = case.limit.to_string();
    let out = run(&[
        "check",
        spec.to_str().unwrap(),
        cfg.to_str().unwrap(),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
        "--max-set-size",
        &limit,
    ]);
    let v = json(&out);
    let at = format!("{} on {backend}: {v}", case.name);
    let gives = match backend {
        "interp" | "auto" => case.tier0,
        _ => case.compiled,
    };
    match gives {
        Answers => {
            assert_eq!(out.status.code(), Some(case.exit), "{at}");
            let s = harness::closing(&v);
            let counts = (
                s["generated"].as_u64(),
                s["distinct"].as_u64(),
                s["queue"].as_u64(),
            );
            let (g, d, q) = case.counts;
            assert_eq!(counts, (Some(g), Some(d), Some(q)), "{at}");
            if !case.fault.is_empty() {
                let message = v["error"]["message"].as_str().unwrap_or_default();
                assert!(message.starts_with(case.fault), "{at}");
            }
            if case.exit == 12 {
                assert_eq!(v["violation"]["property"], "Inv", "{at}");
            }
            if !case.trace.is_empty() {
                let want: Vec<Value> = serde_json::from_str(case.trace).unwrap();
                let got: Vec<Value> = v["trace"]
                    .as_array()
                    .unwrap_or_else(|| panic!("a trace: {at}"))
                    .iter()
                    .map(|s| s["vars"]["x"].clone())
                    .collect();
                assert_eq!(got, want, "{at}");
            }
        }
        Declines => {
            assert_eq!(out.status.code(), Some(1), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            let kind = if backend != "interp" && case.name == INIT_WALK_DECLINES {
                "runner"
            } else {
                harness::refusal_kind(&v)
            };
            assert_eq!(v["error"]["kind"], kind, "{at}");
            let reason = v["error"]["reason"].as_str().expect("a typed reason");
            assert!(matches!(reason, "unsupported" | "unsettled"), "{at}");
            for field in [
                "stats",
                "stopped_bfs",
                "compiled_bfs",
                "trace",
                "violation",
                "simulation",
            ] {
                assert!(v[field].is_null(), "{field}: {at}");
            }
        }
    }
}

#[test]
fn set_operations_give_tlcs_answer_or_decline_under_max_set_size() {
    // a shared union TLC walks with repeats, converts in place (Cardinality, equality,
    // TLCEval) or lists into a growing vector past -maxSetSize: tier 0 gives TLC's answer
    // except where TLC's answer depends on the shared cache, and the compiled backends never
    // answer differently from TLC
    let cases: Vec<_> = (LIMIT_CASES.iter())
        .filter(|c| !GROWS_A_SEQUENCE.contains(&c.name) && !BUILDS_A_UNION.contains(&c.name))
        .collect();
    std::thread::scope(|s| {
        for part in cases.chunks(cases.len().div_ceil(4)) {
            s.spawn(move || {
                for case in part {
                    for backend in BACKENDS {
                        check_limit(case, backend);
                    }
                }
            });
        }
    });
}

/// The case a compiled backend accepts, whose refusal comes from the walk of `Init` that
/// computes its initial states
const INIT_WALK_DECLINES: &str = "DA5";

/// The cases whose size error comes from the vector `SelectSeq` or `@@` grows
const GROWS_A_SEQUENCE: [&str; 2] = ["E6", "E8"];

/// The case whose union TLC builds as one set, since both operands are already enumerated, so
/// it gives each member once
const BUILDS_A_UNION: [&str; 1] = ["E2"];

/// TLC: 17 states generated, 4 distinct
#[test]
fn a_union_of_enumerated_sets_gives_each_member_once() {
    check_named(&BUILDS_A_UNION);
}

#[test]
fn a_sequence_grown_past_max_set_size_never_passes() {
    check_named(&GROWS_A_SEQUENCE);
}

fn check_named(names: &[&str]) {
    for name in names {
        let case = (LIMIT_CASES.iter().find(|c| c.name == *name)).expect("a case of that name");
        for backend in BACKENDS {
            check_limit(case, backend);
        }
    }
}
