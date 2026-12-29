//! Runtime `k :> v` and `f @@ g`: a key that may be one of values of several kinds is placed
//! without comparing it with the others, `@@` raises TLC's error where it compares two keys
//! TLC cannot compare and nowhere else, a function with no key leaves the other operand as it
//! is held, a key in neither operand's domain converts no value, and a described set compares
//! by its members

use std::path::Path;

use serde_json::{Value, json};

use crate::harness::{AUTO_COLD, counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// The exit code and report of checking `tla` (module `name`) with `cfg` on `backend`
fn check(dir: &Path, name: &str, tla: &str, cfg: &str, backend: &str) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let out = run(&[
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ]);
    (out.status.code(), json(&out))
}

/// The variables of each state of the report's trace
fn trace(v: &Value) -> Vec<Value> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| s["vars"].clone())
        .collect()
}

const MIXED: &str = r"---- MODULE MixedKey ----
EXTENDS Integers, TLC
VARIABLE b
Init == b \in BOOLEAN
Next == b' \in BOOLEAN
K == IF b THEN TRUE ELSE 1
Inv == /\ (K :> 4)[K] = 4
       /\ DOMAIN (K :> 4) = {K}
       /\ ~b => ((K :> 4) @@ (1 :> 5))[1] = 4
====
";

/// TLC: 2 distinct states, 6 generated, depth 1, no error
#[test]
fn a_key_of_mixed_kinds_raises_no_comparison_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        let (code, v) = check(
            dir.path(),
            "MixedKey",
            MIXED,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            b,
        );
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(v["result"], "ok", "{b}: {v}");
        assert_eq!(counts(&v), (2, 6, 1), "{b}: {v}");
    }
}

/// TLC builds `f @@ g` by comparing each key of g with f's keys, so a Boolean key meeting
/// an integer one stops it (exit 75) on the first state that builds it, whether or not the
/// result is applied, while a merge it never evaluates raises nothing
#[test]
fn merging_keys_tlc_cannot_compare_is_its_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = |name: &str, var: &str, init: &str, next: &str, inv: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE {var}\nInit == {init}\nNext == {next}\nK == IF b THEN TRUE ELSE 1\nInv == {inv}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let flip = |name, inv| spec(name, "b", "b = FALSE", "b' = ~b", inv);
    let both = |name, inv| spec(name, "b", r"b \in BOOLEAN", r"b' \in BOOLEAN", inv);
    for b in BACKENDS {
        // constant keys: TLC's error computing the initial states
        let tla = flip("ClashConst", "((TRUE :> 1) @@ (7 :> 2))[7] = 2");
        let (code, v) = check(dir.path(), "ClashConst", &tla, cfg, b);
        assert_eq!(code, Some(75), "{b}: {v}");
        assert_eq!(v["result"], "error", "{b}: {v}");
        assert_eq!(v["error"]["kind"], "init_evaluation", "{b}: {v}");

        // a runtime Boolean key: every state builds the clash, the first one stops
        let tla = flip("ClashRuntime", "((b :> 1) @@ (7 :> 2))[7] = 2");
        let (code, v) = check(dir.path(), "ClashRuntime", &tla, cfg, b);
        assert_eq!(code, Some(75), "{b}: {v}");
        assert_eq!(v["error"]["kind"], "evaluation", "{b}: {v}");
        assert_eq!(v["error"]["invariant"], "Inv", "{b}: {v}");
        assert_eq!(trace(&v), [json!({"b": false})], "{b}: {v}");

        // a key that is TRUE or 1: only the state where it is TRUE meets 1
        let tla = both("ClashMixed", r"((K :> 4) @@ (1 :> 5))[1] \in {4, 5}");
        let (code, v) = check(dir.path(), "ClashMixed", &tla, cfg, b);
        assert_eq!(code, Some(75), "{b}: {v}");
        assert_eq!(v["error"]["kind"], "evaluation", "{b}: {v}");
        assert_eq!(trace(&v), [json!({"b": true})], "{b}: {v}");

        // a LET TLC never evaluates builds nothing
        let tla = flip(
            "ClashUnused",
            r"LET h == (TRUE :> 1) @@ (7 :> 2) IN b \/ ~b",
        );
        let (code, v) = check(dir.path(), "ClashUnused", &tla, cfg, b);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (2, 3, 2), "{b}: {v}");
    }
}

/// TLC compares a described set such as `[1..1 -> 0..1]` by its members, so against
/// `[1..1 -> BOOLEAN]` it stops on 0 against FALSE, as a merge's keys or with `#`: each spec
/// stops on its initial state x = 0 (exit 75), an ASSUME on such sets fails (exit 10), and sets
/// that are equal, or unequal before a pair TLC cannot compare, raise nothing (exit 0)
#[test]
fn described_sets_tlc_cannot_compare_are_its_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = |name: &str, inv: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\nA == [1..1 -> 0..1]\nB == [1..1 -> BOOLEAN]\nK == IF x = 0 THEN A ELSE B\nInit == x = 0\nNext == x < 1 /\\ x' = x + 1\nInv == {inv}\n====\n"
        )
    };
    let assume = |name: &str, assumption: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nASSUME {assumption}\nInit == x = 0\nNext == UNCHANGED x\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let bare = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        for (name, inv) in [
            ("SetKeyRuntime", r"DOMAIN ((K :> x) @@ (B :> x)) # {}"),
            ("SetKeyConst", r"DOMAIN ((A :> x) @@ (B :> x)) # {}"),
            ("SetEqRuntime", "K # B"),
        ] {
            let (code, v) = check(dir.path(), name, &spec(name, inv), cfg, b);
            assert_eq!(code, Some(75), "{name} {b}: {v}");
            assert_eq!(v["error"]["kind"], "evaluation", "{name} {b}: {v}");
            assert_eq!(v["error"]["invariant"], "Inv", "{name} {b}: {v}");
            assert_eq!(trace(&v), [json!({"x": 0})], "{name} {b}: {v}");
        }
        for (name, assumption, exit) in [
            ("FcnSets", r"[1..1 -> 0..1] # [1..1 -> BOOLEAN]", 10),
            ("RcdSets", r"[a: 0..1] # [a: BOOLEAN]", 10),
            ("SameFcnSets", r"[1..2 -> {0}] = [{1, 2} -> {0}]", 0),
            (
                "FirstUnequal",
                r"[a: {1}, b: 0..1] # [a: {2}, b: BOOLEAN]",
                0,
            ),
        ] {
            let (code, v) = check(dir.path(), name, &assume(name, assumption), bare, b);
            assert_eq!(code, Some(exit), "{name} {b}: {v}");
        }
    }
}

const EMPTY: &str = r"---- MODULE EmptyMerge ----
EXTENDS Integers, Sequences, TLC
VARIABLE s
Init == s = <<>>
Next == s' = IF Len(s) < 3 THEN Append(<<>> @@ s, Len(s)) ELSE <<>>
Inv == /\ Len(<<>> @@ s) = Len(s)
       /\ Len(s @@ <<>>) = Len(s)
       /\ (Len(s) > 0 => Head(s @@ <<>>) = 0 /\ Head(<<>> @@ s) = 0)
       /\ Append(s @@ <<>>, 9) = Append(s, 9)
       /\ (<<>> @@ s) = s
Short == Len(<<>> @@ s) < 3
====
";

/// TLC: 4 distinct states, 5 generated, depth 4; with Short, its violation at
/// `<<0, 1, 2>>` (exit 12)
#[test]
fn merging_with_an_empty_function_keeps_a_sequence() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        let (code, v) = check(
            dir.path(),
            "EmptyMerge",
            EMPTY,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            b,
        );
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(v["result"], "ok", "{b}: {v}");
        assert_eq!(counts(&v), (4, 5, 4), "{b}: {v}");

        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv Short\n";
        let (code, v) = check(dir.path(), "EmptyMerge", EMPTY, cfg, b);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Short", "{b}: {v}");
        let want = [json!([]), json!([0]), json!([0, 1]), json!([0, 1, 2])];
        let got: Vec<Value> = trace(&v).iter().map(|s| s["s"].clone()).collect();
        assert_eq!(got, want, "{b}: {v}");
    }
}

const ABSENT: &str = r"---- MODULE AbsentKey ----
EXTENDS Naturals, Sequences, TLC
VARIABLES k, q
TypeOK == q \in Seq({1}) /\ Len(q) <= 1
Init == k \in 0..1 /\ q = <<>>
Next == k' \in 0..1 /\ q' = IF Len(q) < 1 THEN Append(q, 1) ELSE <<>>
Inv == /\ TypeOK
       /\ ((k :> q) @@ (k :> [a |-> 0]))[k] = q
       /\ ((k :> q) @@ ((IF k = 0 THEN 0 ELSE 1) :> [a |-> 0]))[k] = q
====
";

/// The record a key of g maps to fits no sequence, so converting it where the key is in
/// neither domain would stop the run as an overflow; TLC: 4 distinct states, 10
/// generated, depth 2, no error
#[test]
fn a_key_in_neither_domain_converts_no_value() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        let (code, v) = check(
            dir.path(),
            "AbsentKey",
            ABSENT,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            b,
        );
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(v["result"], "ok", "{b}: {v}");
        assert_eq!(counts(&v), (4, 10, 2), "{b}: {v}");
    }
}

const COMBINE: &str = r"---- MODULE MapCombine ----
EXTENDS Naturals, Sequences, TLC
CONSTANT P
VARIABLES s, m, k
Init == s = <<>> /\ m = <<>> /\ k \in P
Next ==
  \/ /\ Len(s) < 2
     /\ s' = Append(s, 1)
     /\ m' = (k :> 2) @@ m
     /\ k' \in P
  \/ /\ s' = <<>>
     /\ m' = <<>> @@ (s @@ (k :> 3))
     /\ k' \in P
Inv == (<<>> @@ m) = m /\ (m @@ <<>>) = m
====
";

/// Maps grown by runtime keys, merged with sequences and the empty function; TLC: 68
/// distinct states, 214 generated, depth 6
#[test]
fn runtime_merges_reach_tlcs_states() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "CONSTANT P = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        let (code, v) = check(dir.path(), "MapCombine", COMBINE, cfg, b);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(v["result"], "ok", "{b}: {v}");
        assert_eq!(counts(&v), (68, 214, 6), "{b}: {v}");
    }
}

/// A spec whose only state x = 0 is checked against `inv`
fn single_state(name: &str, inv: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {inv}\n====\n"
    )
}

/// What TLC does with a spec's single state x = 0
#[derive(Clone, Copy)]
enum Outcome {
    /// 1 distinct state, 2 generated, depth 1, no error
    Passes,
    /// its error while computing the initial states, as a constant invariant raises it
    StopsAtStartup,
    /// its error evaluating Inv on x = 0, with that state as the trace
    StopsOnState,
}

/// Checks each `(name, inv, outcome)` on the single state x = 0
fn check_single_states(cases: &[(&str, &str, Outcome)]) {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        for &(name, inv, outcome) in cases {
            let (code, v) = check(dir.path(), name, &single_state(name, inv), cfg, b);
            match outcome {
                Outcome::Passes => {
                    assert_eq!(code, Some(0), "{name} {b}: {v}");
                    assert_eq!(v["result"], "ok", "{name} {b}: {v}");
                    assert_eq!(counts(&v), (1, 2, 1), "{name} {b}: {v}");
                }
                Outcome::StopsAtStartup => {
                    assert_eq!(code, Some(75), "{name} {b}: {v}");
                    assert_eq!(v["error"]["kind"], "init_evaluation", "{name} {b}: {v}");
                }
                Outcome::StopsOnState => {
                    assert_eq!(code, Some(75), "{name} {b}: {v}");
                    assert_eq!(v["error"]["kind"], "evaluation", "{name} {b}: {v}");
                    assert_eq!(v["error"]["invariant"], "Inv", "{name} {b}: {v}");
                    assert_eq!(trace(&v), [json!({"x": 0})], "{name} {b}: {v}");
                }
            }
        }
    }
}

/// TLC compares two sets of functions by their domains before their ranges, and two sets of
/// records by their field names before their field sets, so a range it never reaches raises
/// nothing; a set it must list compares member by member, and a set compared with itself
/// still compares its members. These invariants are constant, so TLC stops while computing
/// the initial states
#[test]
fn described_sets_compare_in_tlcs_order() {
    check_single_states(&[
        (
            "SetUnusedRange",
            r"[1..2 -> {TRUE, 0}] # [1..3 -> {FALSE}]",
            Outcome::Passes,
        ),
        (
            "RecordUnusedRange",
            "[a: {TRUE, 0}] # [b: {0}]",
            Outcome::Passes,
        ),
        (
            "SetDomainClash",
            "[1..2 -> {0}] # [BOOLEAN -> BOOLEAN]",
            Outcome::StopsAtStartup,
        ),
        (
            "SetSameClash",
            "[a: {TRUE, 0}] = [a: {TRUE, 0}]",
            Outcome::StopsAtStartup,
        ),
    ]);
}

/// TLC's `f @@ g` asks each key of g whether it equals a key of f, so the key's own `equals`
/// decides: a tuple asked about a record is unequal, while a record asked about a tuple, or
/// any function asked about a record, raises TLC's error. A key that meets itself is still
/// compared, so a set holding values TLC cannot compare raises the error too
#[test]
fn merge_keys_compare_in_tlcs_direction() {
    check_single_states(&[
        (
            "EagerTupleRecord",
            "Len(<< (<<0, 0>> :> x) @@ ([a |-> 0] :> x) >>) = 1",
            Outcome::StopsOnState,
        ),
        (
            "EagerRecordTuple",
            "Len(<< ([a |-> 0] :> x) @@ (<<0, 0>> :> x) >>) = 1",
            Outcome::Passes,
        ),
        (
            "EagerFcnRecord",
            "Len(<< ((2 :> 0) :> x) @@ ([a |-> 0] :> x) >>) = 1",
            Outcome::StopsOnState,
        ),
        (
            "EagerRecordFcn",
            "Len(<< ([a |-> 0] :> x) @@ ((2 :> 0) :> x) >>) = 1",
            Outcome::StopsOnState,
        ),
        (
            "KeyRecordTuple",
            "DOMAIN (([a |-> 0] :> x) @@ (<<0, 0>> :> x)) # {}",
            Outcome::StopsOnState,
        ),
        (
            "KeyTupleRecord",
            "DOMAIN ((<<0, 0>> :> x) @@ ([a |-> 0] :> x)) # {}",
            Outcome::StopsOnState,
        ),
        (
            "KeyFcnRecord",
            "DOMAIN (((1 :> 0) :> x) @@ ([a |-> 0] :> x)) # {}",
            Outcome::StopsOnState,
        ),
        (
            "KeyRecordFcn",
            "DOMAIN (([a |-> 0] :> x) @@ ((1 :> 0) :> x)) # {}",
            Outcome::StopsOnState,
        ),
        (
            "KeySetBad",
            "DOMAIN (({TRUE, 0} :> x) @@ ({TRUE, 0} :> x)) # {}",
            Outcome::StopsOnState,
        ),
        (
            "KeyNestedBad",
            "DOMAIN ((<<{TRUE, 0}>> :> x) @@ (<<{TRUE, 0}>> :> x)) # {}",
            Outcome::StopsOnState,
        ),
        (
            "KeySetRange",
            "DOMAIN (([1..2 -> {0}] :> x) @@ ([BOOLEAN -> BOOLEAN] :> x)) # {}",
            Outcome::StopsOnState,
        ),
        (
            "EagerSetDomain",
            "Len(<< ([1..2 -> {0}] :> x) @@ ([BOOLEAN -> BOOLEAN] :> x) >>) = 1",
            Outcome::StopsOnState,
        ),
        (
            "EagerSetSame",
            "Len(<< ({TRUE, 0} :> x) @@ ({TRUE, 0} :> x) >>) = 1",
            Outcome::StopsOnState,
        ),
    ]);
}

/// TLC asks whether a set of tuples or records is empty set by set, in its order of the field
/// names, and stops at the first empty one, so Any after an empty set is never asked: `ASSUME`
/// on such a set passes, and fails (exit 10) once Any comes first, by position or because its
/// field name was interned first
#[test]
fn emptiness_stops_at_the_first_empty_set() {
    let dir = tempfile::tempdir().expect("temp dir");
    let spec = |name: &str, defs: &str, assumption: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, TLC\n{defs}\nVARIABLE x\nASSUME {assumption}\nInit == x = 0\nNext == UNCHANGED x\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for b in BACKENDS {
        for (name, defs, assumption, exit) in [
            ("RecAny", "", "[a: {}, b: Any] = [a: {}, b: Any]", 0),
            ("ProdAny", "", r"({} \X Any) = ({} \X Any)", 0),
            ("ProdAnyRev", "", r"(Any \X {}) = (Any \X {})", 10),
            ("RecAnyRev", "", "[b: Any, a: {}] = [b: Any, a: {}]", 10),
            (
                "RecAnyInterned",
                "B == [b |-> 1]",
                "[a: {}, b: Any] = [a: {}, b: Any]",
                10,
            ),
            ("RecAnyNe", "", "[a: {}, b: Any] # [a: {1}, b: Any]", 10),
        ] {
            let (code, v) = check(dir.path(), name, &spec(name, defs, assumption), cfg, b);
            assert_eq!(code, Some(exit), "{name} {b}: {v}");
            if exit == 0 {
                assert_eq!(counts(&v), (1, 2, 1), "{name} {b}: {v}");
            } else {
                assert_eq!(v["error"]["kind"], "assumption", "{name} {b}: {v}");
                let message = v["error"]["message"].as_str().expect("a message");
                assert!(
                    message.contains("Shouldn't call isEmpty() on value ANY"),
                    "{name} {b}: {message}"
                );
            }
        }
    }
}

/// TLC's `f @@ g` is a function, so merging a record with `<<>>` compares as a function, with
/// unequal domain sizes deciding (exit 0, 1 distinct state, 2 generated), and a value that is
/// no function stops it. A variable holding one of 101 records or a model value is past what
/// the generator tells apart: TLC stops on the model value (exit 75), and the generator
/// stops as unsure (exit 76) rather than pass
#[test]
fn an_empty_merge_is_a_function() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let rec = |name: &str, inv: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nr == IF x = 0 THEN [a |-> 0] ELSE [a |-> 0, b |-> 0]\nInv == {inv}\nInit == x = 0\nNext == UNCHANGED x\n====\n"
        )
    };
    let wide = "---- MODULE EmptyNullableWide ----\nEXTENDS Integers, Sequences, TLC\nCONSTANT Null\nVARIABLES x, r\nInv == (<<>> @@ r) = r\nInit == x = 0 /\\ r \\in ({[a |-> i] : i \\in 0..100} \\cup {Null})\nNext == UNCHANGED <<x, r>>\n====\n";
    for b in BACKENDS {
        for (name, inv) in [
            ("EmptyVarRec", "(<<>> @@ r) # <<0, 0, 0>>"),
            ("EmptyVarRecRight", "(r @@ <<>>) # <<0, 0, 0>>"),
        ] {
            let (code, v) = check(dir.path(), name, &rec(name, inv), cfg, b);
            assert_eq!(code, Some(0), "{name} {b}: {v}");
            assert_eq!(counts(&v), (1, 2, 1), "{name} {b}: {v}");
        }
        let cfg = format!("CONSTANT Null = Null\n{cfg}");
        let (code, v) = check(dir.path(), "EmptyNullableWide", wide, &cfg, b);
        if b == AUTO_COLD {
            // a default check hands the overflow to tier 0, which stops on Null as TLC does
            // (2026.11.28, -workers 1: exit 75, 1 state generated)
            assert_eq!(code, Some(75), "{b}: {v}");
            assert_eq!(v["error"]["kind"], "evaluation", "{b}: {v}");
            assert_eq!(v["trace"][0]["tla"]["r"], "Null", "{b}: {v}");
            continue;
        }
        // the compiled check cannot tell TLC's error from its own limit, so it stops (exit 1)
        // rather than answer with a code TLC does not give
        assert_eq!(code, Some(1), "{b}: {v}");
        assert_eq!(v["result"], "stopped", "{b}: {v}");
        assert_eq!(v["error"]["kind"], "encoding_overflow", "{b}: {v}");
    }
}

fn stop_counts(v: &Value) -> Value {
    let s = v["stopped_bfs"]
        .as_object()
        .or_else(|| v["compiled_bfs"].as_object())
        .expect("search totals");
    json!([s["generated"], s["distinct"], s["depth"]])
}

const HOLES: &str = r"---- MODULE Holes ----
EXTENDS Naturals, TLC
VARIABLE f
Init == f = <<7>>
Next == \/ /\ DOMAIN f = {1}
           /\ f' = (2 :> 8) @@ f
        \/ /\ DOMAIN f = {1, 2}
           /\ f' = [i \in DOMAIN f \ {1} |-> f[i]]
        \/ UNCHANGED f
Prefix == 1 \in DOMAIN f
====
";

/// TLC keeps key 2 when key 1 disappears, even though both earlier states are tuples
#[test]
fn an_inferred_tuple_can_lose_its_first_key() {
    let dir = tempfile::tempdir().unwrap();
    let (spec, cfg) = write_spec(
        dir.path(),
        "Holes",
        HOLES,
        "INIT Init\nNEXT Next\nINVARIANT Prefix\n",
    );
    let safe = dir.path().join("Safe.cfg");
    std::fs::write(&safe, "INIT Init\nNEXT Next\n").unwrap();
    let spill = dir.path().join("spill");
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let mut modes = vec![vec![]];
        if backend != "interp" {
            modes.push(vec!["--compact", "64"]);
            modes.push(vec!["--compact", "16", "--spill", arg(&spill)]);
        }
        for mode in modes {
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--json",
            ];
            args.extend(mode);
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{args:?}: {v}");
            assert_eq!(v["violation"]["property"], "Prefix", "{args:?}: {v}");
            assert_eq!(stop_counts(&v), json!([4, 3, 3]), "{args:?}: {v}");
            assert_eq!(
                trace(&v),
                [json!({"f":[7]}), json!({"f":[7,8]}), json!({"f":{"2":8}})],
                "{args:?}: {v}"
            );
        }
        let out = run(&[
            "check",
            arg(&spec),
            arg(&safe),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (3, 6, 3), "{backend}: {v}");
        assert!(v["trace"].is_null(), "{backend}: {v}");
    }
}

/// A dynamic key or domain need not leave a gap. TLC still accepts Len and Append
#[test]
fn runtime_updates_preserve_sequence_operations() {
    let dir = tempfile::tempdir().unwrap();
    let grow = r"---- MODULE Grow ----
EXTENDS Naturals, Sequences
VARIABLE q
Init == q = <<0>>
Next == \/ /\ Len(q) < 3
           /\ q' = Append(q, 0)
        \/ q' = [i \in DOMAIN q |-> 1]
Inv == Len(q) < 3 \/ q[3] = 0
====
";
    let fixed = r"---- MODULE Fixed ----
EXTENDS Naturals, Sequences, TLC
VARIABLE q
Init == q = <<0, 0>>
Next == q' = ((1 + ((q[1] + q[2]) % 2)) :> 1) @@ q
Inv == Len(q) = 2
====
";
    let plain = "INIT Init\nNEXT Next\n";
    let guarded = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for (name, spec, cfg, expected) in [
            ("Grow", grow, plain, (9, 15, 4)),
            ("Fixed", fixed, guarded, (3, 4, 3)),
        ] {
            let (code, v) = check(dir.path(), name, spec, cfg, b);
            assert_eq!(code, Some(0), "{b}: {v}");
            assert_eq!(counts(&v), expected, "{b}: {v}");
            assert!(v["trace"].is_null(), "{b}: {v}");
        }
        let (spec, cfg) = write_spec(dir.path(), "Grow", grow, guarded);
        let out = run(&[
            "check",
            arg(&spec),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            b,
            "--threads",
            "1",
            "--json",
        ]);
        let (code, v) = (out.status.code(), json(&out));
        assert_eq!(stop_counts(&v), json!([8, 7, 4]), "{b}: {v}");
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        assert_eq!(
            trace(&v),
            [
                json!({"q":[0]}),
                json!({"q":[0,0]}),
                json!({"q":[0,0,0]}),
                json!({"q":[1,1,1]})
            ],
            "{b}: {v}"
        );
    }
}

/// Each compiled mode must keep the receiver and the point at which TLC sorts a domain
#[test]
fn runtime_function_forms_and_domain_errors() {
    enum Expected {
        Pass,
        Error,
        ArenaPass,
        ArenaError,
    }
    use Expected::{ArenaError, ArenaPass, Error, Pass};
    let dir = tempfile::tempdir().unwrap();
    for (name, defs, predicate, expected) in [
        (
            "SelectedTuple",
            "",
            "~((IF x = 0 THEN <<0>> ELSE <<1>>) = (m :> 0))",
            Error,
        ),
        (
            "SelectedInterval",
            "",
            r"~((IF x = 0 THEN [i \in 2..2 |-> 0] ELSE [i \in 2..2 |-> 1]) = (m :> 0))",
            Error,
        ),
        (
            "SelectedFields",
            r#"F0 == CHOOSE f \in [{"a"} -> {0}] : TRUE
F1 == CHOOSE f \in [{"a"} -> {1}] : TRUE"#,
            "~((IF x = 0 THEN F0 ELSE F1) = <<0, 1>>)",
            Pass,
        ),
        (
            "UnusedDomain",
            "",
            "Len(<< DOMAIN (([a |-> 0] :> x) @@ (<<0, 0>> :> x)) >>) = 1",
            Error,
        ),
        (
            "UnusedLongDomain",
            "",
            "Len(<< DOMAIN (([a |-> 1, b |-> 2] :> x) @@ (<<1>> :> x)) >>) = 1",
            Error,
        ),
        (
            "SelectedDomain",
            "Bad == ([a |-> 0] :> 0) @@ (<<0, 0>> :> 0)",
            "Len(<< DOMAIN (IF x = 0 THEN Bad ELSE <<1>>) >>) = 1",
            Error,
        ),
        (
            "ComparedDomain",
            "",
            "DOMAIN (([a |-> 0] :> x) @@ (<<0, 0>> :> x)) # {}",
            Error,
        ),
        (
            "ArenaSet",
            "",
            r#"x = 1 \/ (LET s == IF x = 0 THEN {1, "a"} ELSE {2} IN LET t == {s, h} IN Len(<<t>>) = 1)"#,
            ArenaPass,
        ),
        (
            "ArenaInterval",
            "",
            r"x = 1 \/ (LET f == [i \in 2..2 |-> 0] IN ~((IF x = 0 THEN f ELSE h) = (m :> 0)))",
            ArenaError,
        ),
        (
            "ArenaEmpty",
            "",
            r"x = 1 \/ (LET f == [i \in 1..0 |-> i] IN ~([a |-> 0] = (IF x = 0 THEN f ELSE h)))",
            ArenaError,
        ),
    ] {
        let arena = matches!(expected, ArenaPass | ArenaError);
        let state = if arena {
            r"VARIABLE x, h
Init == x \in {0, 1} /\ h = {}
Next == x' = x /\ h' = IF h = {} THEN {h} ELSE h"
        } else {
            r"VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x"
        };
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nCONSTANT m\n{state}\n{defs}\nInv == {predicate}\n====\n"
        );
        let (spec, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "CONSTANT m = m\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        for (backend, compact) in [
            (AUTO_COLD, false),
            ("interp", false),
            ("jit", false),
            ("jit", true),
            ("rustc", false),
            ("rustc", true),
        ] {
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            if compact {
                args.extend(["--compact", "1024"]);
            }
            let out = run(&args);
            let v = json(&out);
            let context = || format!("{name} {backend} compact={compact} {v}");
            if arena && matches!(backend, "jit" | "rustc") {
                assert_eq!(out.status.code(), Some(1), "{}", context());
                assert_eq!(v["result"], "stopped", "{}", context());
                assert_eq!(v["error"]["kind"], "generation", "{}", context());
                assert!(
                    v["trace"].is_null() && v["stats"].is_null(),
                    "{}",
                    context()
                );
            } else if matches!(expected, Pass | ArenaPass) {
                assert_eq!(out.status.code(), Some(0), "{}", context());
                assert_eq!(v["result"], "ok", "{}", context());
                assert_eq!(
                    counts(&v),
                    if arena { (4, 6, 2) } else { (2, 4, 1) },
                    "{}",
                    context()
                );
                assert!(v["trace"].is_null(), "{}", context());
            } else {
                assert_eq!(out.status.code(), Some(75), "{}", context());
                assert_eq!(v["error"]["kind"], "evaluation", "{}", context());
                assert_eq!(v["error"]["invariant"], "Inv", "{}", context());
                assert_eq!(
                    trace(&v),
                    [if arena {
                        json!({"x":0,"h":[]})
                    } else {
                        json!({"x":0})
                    }],
                    "{}",
                    context()
                );
            }
        }
    }
}

/// Staging never mutates an insertion-order function whose normalization is observable: compiled
/// backends refuse cleanly and cold auto falls back to the interpreter, while canonical small
/// merges match TLC on all six CPU modes. No mode answers where TLC's record fails on an empty
/// function over an interval, whose canonical form is also that of `<<>>`
#[test]
fn insertion_order_immutability_and_runtime_class_parity() {
    enum Expected {
        Pass((u64, u64, u64)),
        /// Every backend stops with no answer: a compiled one cannot tell the values' Java
        /// classes apart, and the interpreter does not know TLC's count of the initial states
        /// after an error on a value whose source it does not track
        Unanswered,
        CompiledRefuses {
            tlc_code: i32,
            counts: Option<(u64, u64, u64)>,
            error_kind: Option<&'static str>,
        },
    }
    use Expected::{CompiledRefuses, Pass, Unanswered};
    let refuse_pass = |counts: (u64, u64, u64)| CompiledRefuses {
        tlc_code: 0,
        counts: Some(counts),
        error_kind: None,
    };
    let refuse_err = |kind: &'static str| CompiledRefuses {
        tlc_code: 75,
        counts: None,
        error_kind: Some(kind),
    };
    let dir = tempfile::tempdir().unwrap();
    let cfg_inv = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let cfg_const_inv = "CONSTANT m = m\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let cfg_next = "INIT Init\nNEXT Next\n";
    let inv_spec = |name: &str, init: &str, inv: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == {init}\nNext == x' = x\nInv == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)\n       IN {inv}\n====\n"
        )
    };
    let cases: Vec<(&str, String, &str, Expected)> = vec![
        // small canonical-order merge stages cleanly on every backend with zero mutation
        (
            "CanonicalMergeInBranch",
            r#"---- MODULE CanonicalMergeInBranch ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {1, 2}
Next == UNCHANGED x
Inv == LET f == (1 :> "a") @@ (2 :> "b")
       IN IF x = 1 THEN DOMAIN f = {1, 2} ELSE f[2] = "b"
====
"#
            .to_string(),
            cfg_inv,
            Pass((2, 4, 1)),
        ),
        // mixed-form empty function key: [i \in 1..0 |-> 0] vs <<>> in a runtime branch
        (
            "MixedEmptyMapKey",
            r"---- MODULE MixedEmptyMapKey ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
Inv == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)
           k == IF x = 0 THEN [i \in 1..0 |-> 0] ELSE <<>>
       IN f[k] = 2
====
"
            .to_string(),
            cfg_inv,
            refuse_err("evaluation"),
        ),
        // SelectSeq and operator call memoization must distinguish structurally equal values
        // with different TLC runtime classes ([i \in {1} |-> 0] vs <<0>>). The first
        // compares 1 with the model value inside SelectSeq, whose Java raises its own error in
        // place of any other, so TLC counts one initial state
        (
            "SelectSeqDistinctRuntimeClass",
            r"---- MODULE SelectSeqDistinctRuntimeClass ----
EXTENDS Integers, Sequences, TLC
CONSTANT m
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
Check(h) == (h = (m :> 0)) \/ (x = 0)
Inv == SelectSeq(<< [i \in {1} |-> 0], <<0>> >>, Check)
         = IF x = 0 THEN << [i \in {1} |-> 0], <<0>> >> ELSE <<>>
====
"
            .to_string(),
            cfg_const_inv,
            refuse_err("evaluation"),
        ),
        // runtime-image out-of-order merge compared for equality must refuse rather than skip norm
        (
            "RuntimeImageOutOfOrderEq",
            r"---- MODULE RuntimeImageOutOfOrderEq ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {1, 2}
Next == UNCHANGED x
Inv == LET f == ([a |-> 1] :> x) @@ (<<>> :> x)
       IN (f = f) /\ f[[i \in 1..0 |-> 0]] = x
====
"
            .to_string(),
            cfg_inv,
            refuse_pass((2, 4, 1)),
        ),
        (
            "IfDomainThenApply",
            inv_spec(
                "IfDomainThenApply",
                r"x \in {1, 2}",
                r"IF x = 1 THEN DOMAIN f /= {} ELSE f[[i \in 1..0 |-> 0]] = 2",
            ),
            cfg_inv,
            refuse_err("evaluation"),
        ),
        (
            "OrDomainThenApply",
            inv_spec(
                "OrDomainThenApply",
                r"x \in {1, 2}",
                r"(x = 1 /\ DOMAIN f /= {}) \/ (x = 2 /\ f[[i \in 1..0 |-> 0]] = 2)",
            ),
            cfg_inv,
            refuse_err("evaluation"),
        ),
        (
            "IfEqThenApply",
            inv_spec(
                "IfEqThenApply",
                r"x \in {1, 2}",
                r"IF x = 1 THEN f = f ELSE f[[i \in 1..0 |-> 0]] = 2",
            ),
            cfg_inv,
            refuse_err("evaluation"),
        ),
        (
            "SwappedIfApplyThenDomain",
            inv_spec(
                "SwappedIfApplyThenDomain",
                r"x \in {1, 2}",
                r"IF x = 1 THEN f[[i \in 1..0 |-> 0]] = 2 ELSE DOMAIN f /= {}",
            ),
            cfg_inv,
            Unanswered,
        ),
        (
            "BothArmsNormalize",
            inv_spec(
                "BothArmsNormalize",
                r"x \in {1, 2}",
                r"(IF x = 1 THEN DOMAIN f /= {} ELSE DOMAIN f /= {}) /\ f[[i \in 1..0 |-> 0]] = 2",
            ),
            cfg_inv,
            refuse_pass((2, 4, 1)),
        ),
        (
            "LetMemoAcrossBranches",
            inv_spec(
                "LetMemoAcrossBranches",
                r"x \in {1, 2}",
                r"LET g == DOMAIN f /= {} IN (IF x = 1 THEN g ELSE TRUE) /\ (IF x = 1 THEN TRUE ELSE f[[i \in 1..0 |-> 0]] = 2)",
            ),
            cfg_inv,
            refuse_err("evaluation"),
        ),
        (
            "SeqConditionalNormPass",
            inv_spec(
                "SeqConditionalNormPass",
                "x = 1",
                r"(IF x = 1 THEN DOMAIN f /= {} ELSE TRUE) /\ f[[i \in 1..0 |-> 0]] = 2",
            ),
            cfg_inv,
            refuse_pass((1, 2, 1)),
        ),
        (
            "SeqConditionalNormError",
            inv_spec(
                "SeqConditionalNormError",
                r"x \in {1, 2}",
                r"(IF x = 1 THEN DOMAIN f /= {} ELSE TRUE) /\ f[[i \in 1..0 |-> 0]] = 2",
            ),
            cfg_inv,
            refuse_err("evaluation"),
        ),
        (
            "RuntimeLoopConditionalNorm",
            inv_spec(
                "RuntimeLoopConditionalNorm",
                r"x \in {0, 1}",
                r"(\A y \in 1..x : DOMAIN f /= {}) /\ f[[i \in 1..0 |-> 0]] = 2",
            ),
            cfg_inv,
            Unanswered,
        ),
        (
            "NextBranchNorm",
            r"---- MODULE NextBranchNorm ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 1
Next == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)
        IN (x = 1 /\ DOMAIN f /= {} /\ x' = 2)
        \/ (x = 2 /\ f[[i \in 1..0 |-> 0]] = 2 /\ x' = 1)
====
"
            .to_string(),
            cfg_next,
            refuse_err("next_evaluation"),
        ),
        (
            "MemoOrderReadAfterBranchNorm",
            r"---- MODULE MemoOrderReadAfterBranchNorm ----
EXTENDS Integers, TLC
VARIABLE y
Init == y \in {1, 2}
Next == UNCHANGED y
Inv == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)
           g == f[[i \in 1..0 |-> 0]] = 2
       IN (IF y = 1 THEN DOMAIN f /= {} /\ g ELSE TRUE)
          /\ (IF y = 1 THEN TRUE ELSE g)
====
"
            .to_string(),
            cfg_inv,
            refuse_err("evaluation"),
        ),
        (
            "MemoIdempotentNormAcrossBranches",
            r"---- MODULE MemoIdempotentNormAcrossBranches ----
EXTENDS Integers, TLC
VARIABLE y
Init == y \in {1, 2}
Next == UNCHANGED y
Inv == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)
           g == DOMAIN f /= {}
       IN (IF y = 1 THEN DOMAIN f /= {} /\ g ELSE TRUE)
          /\ (IF y = 1 THEN TRUE ELSE g /\ f[[i \in 1..0 |-> 0]] = 2)
====
"
            .to_string(),
            cfg_inv,
            refuse_pass((2, 4, 1)),
        ),
        (
            "MemoConditionalNormInBranch",
            r"---- MODULE MemoConditionalNormInBranch ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x \in {1, 2} /\ y \in {1, 2}
Next == UNCHANGED <<x, y>>
Inv == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)
           g == IF x = 1 THEN DOMAIN f /= {} ELSE TRUE
       IN (IF y = 1 THEN g ELSE TRUE)
          /\ (IF y = 1 THEN TRUE ELSE g /\ (IF x = 1 THEN f[[i \in 1..0 |-> 0]] = 2 ELSE TRUE))
====
"
            .to_string(),
            cfg_inv,
            refuse_pass((4, 8, 1)),
        ),
        (
            "QuantSetLoopNormProbe",
            r"---- MODULE QuantSetLoopNormProbe ----
EXTENDS Integers, TLC
VARIABLE s
Init == s \in {1..9, 2..9}
Next == UNCHANGED s
Inv == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)
       IN (\A y \in s : DOMAIN f /= {}) /\ f[[i \in 1..0 |-> 0]] = 2
====
"
            .to_string(),
            cfg_inv,
            refuse_pass((2, 4, 1)),
        ),
        (
            "RecStepLoopNormProbe",
            r"---- MODULE RecStepLoopNormProbe ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {1, 2}
Next == UNCHANGED x
Inv == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)
           RECURSIVE Count(_)
           Count(n) == IF n = 0 THEN 0
                       ELSE IF DOMAIN f /= {} THEN Count(n - 1) ELSE 1
       IN Count(x) = 0 /\ f[[i \in 1..0 |-> 0]] = 2
====
"
            .to_string(),
            cfg_inv,
            refuse_pass((2, 4, 1)),
        ),
        (
            "SetStopsScopedNorm",
            r"---- MODULE SetStopsScopedNorm ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
Inv == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)
           s == IF x = 0 THEN {f} ELSE {}
       IN (s = {} \/ TRUE) /\ (IF x = 1 THEN f[[i \in 1..0 |-> 0]] = 2 ELSE TRUE)
====
"
            .to_string(),
            cfg_inv,
            refuse_err("evaluation"),
        ),
        (
            "EnumConstEqScopedNorm",
            r"---- MODULE EnumConstEqScopedNorm ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
Inv == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)
           g == IF x = 0 THEN f ELSE <<1>>
       IN (g = <<1>> \/ TRUE) /\ (IF x = 1 THEN f[[i \in 1..0 |-> 0]] = 2 ELSE TRUE)
====
"
            .to_string(),
            cfg_inv,
            refuse_err("evaluation"),
        ),
        (
            "EnumDomainScopedNorm",
            r"---- MODULE EnumDomainScopedNorm ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
Inv == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)
           g == IF x = 0 THEN f ELSE (<<>> :> 3)
       IN Len(<< DOMAIN g >>) = 1 /\ (IF x = 0 THEN f[[i \in 1..0 |-> 0]] = 2 ELSE TRUE)
====
"
            .to_string(),
            cfg_inv,
            refuse_pass((2, 4, 1)),
        ),
        (
            "ForceBranchAmbiguousRollback",
            r"---- MODULE ForceBranchAmbiguousRollback ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x \in {1, 2} /\ y \in {1, 2}
Next == TRUE /\ \E f \in { ([a |-> 1] :> 1) @@ (<<>> :> 2) } :
          (x = 1 /\ x' = (IF (IF y = 1 THEN DOMAIN f /= {} ELSE TRUE) THEN 2 ELSE 2) /\ y' = y)
       \/ (x = 2 /\ f[<<>>] = 2 /\ x' = 1 /\ y' = y)
====
"
            .to_string(),
            cfg_next,
            refuse_pass((4, 8, 1)),
        ),
        (
            "MemoForcesInsertionFunctionFirst",
            r"---- MODULE MemoForcesInsertionFunctionFirst ----
EXTENDS Integers, TLC
VARIABLE y
Init == y \in {1, 2}
Next == UNCHANGED y
Inv == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)
           g == f[<<>>] = 2
       IN (IF y = 1 THEN g ELSE TRUE)
          /\ (IF y = 1 THEN TRUE ELSE DOMAIN f /= {} /\ g /\ f[[i \in 1..0 |-> 0]] = 2)
====
"
            .to_string(),
            cfg_inv,
            refuse_pass((2, 4, 1)),
        ),
        (
            "OverlappingBranchOrderReadingLet",
            r"---- MODULE OverlappingBranchOrderReadingLet ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x \in {1, 2} /\ y \in {1, 2}
Next == UNCHANGED <<x, y>>
Inv == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)
           g == f[[i \in 1..0 |-> 0]] = 2
       IN (IF y = 1 THEN DOMAIN f /= {} /\ g ELSE TRUE)
          /\ (IF x = 1 THEN g ELSE TRUE)
====
"
            .to_string(),
            cfg_inv,
            Unanswered,
        ),
        (
            "UncondNormAfterCondNorm",
            r"---- MODULE UncondNormAfterCondNorm ----
EXTENDS Integers, TLC
VARIABLE x
Init == x \in {1, 2}
Next == UNCHANGED x
Inv == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)
       IN (IF x = 1 THEN DOMAIN f /= {} ELSE TRUE)
          /\ DOMAIN f /= {}
          /\ (IF x = 2 THEN f[[i \in 1..0 |-> 0]] = 2 ELSE TRUE)
====
"
            .to_string(),
            cfg_inv,
            refuse_pass((2, 4, 1)),
        ),
        (
            "NestedDisjointBranchPromoteNorm",
            r"---- MODULE NestedDisjointBranchPromoteNorm ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x \in {1, 2} /\ y \in {1, 2}
Next == UNCHANGED <<x, y>>
Inv == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)
       IN (IF x = 1 THEN DOMAIN f /= {} ELSE TRUE)
          /\ (IF x = 2 THEN DOMAIN f /= {} /\ (IF y = 1 THEN f[[i \in 1..0 |-> 0]] = 2 ELSE TRUE) ELSE TRUE)
====
"
            .to_string(),
            cfg_inv,
            refuse_pass((4, 8, 1)),
        ),
        (
            "MixedEmptyMapKeyOneInit",
            r"---- MODULE MixedEmptyMapKeyOneInit ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)
       IN f[[i \in 1..0 |-> x]] = 2
====
"
            .to_string(),
            cfg_inv,
            refuse_err("evaluation"),
        ),
        (
            "MixedTupleMapKey",
            r"---- MODULE MixedTupleMapKey ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
Inv == LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2)
           k == IF x = 0 THEN SubSeq(<<x>>, 2, 1) ELSE <<>>
       IN f[k] = 2
====
"
            .to_string(),
            cfg_inv,
            refuse_pass((2, 4, 1)),
        ),
        (
            "RecordAgainstEmptyInterval",
            r"---- MODULE RecordAgainstEmptyInterval ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == [a |-> 1] # [i \in 1..0 |-> 0]
====
"
            .to_string(),
            cfg_inv,
            refuse_err("evaluation"),
        ),
        (
            "EmptyIntervalInMixedSet",
            r"---- MODULE EmptyIntervalInMixedSet ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == LET s == {[a |-> 1], <<>>} IN [i \in 1..0 |-> x] \in s
====
"
            .to_string(),
            cfg_inv,
            refuse_err("evaluation"),
        ),
        (
            "EmptyIntervalAgainstTuple",
            r"---- MODULE EmptyIntervalAgainstTuple ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
Inv == <<1>> # [i \in 1..0 |-> 0] /\ <<>> = [i \in 1..0 |-> 0]
====
"
            .to_string(),
            cfg_inv,
            Pass((2, 4, 1)),
        ),
    ];
    for (name, tla, cfg, expected) in cases {
        let (spec, cfg_path) = write_spec(dir.path(), name, &tla, cfg);
        for (backend, compact) in [
            (AUTO_COLD, false),
            ("interp", false),
            ("jit", false),
            ("jit", true),
            ("rustc", false),
            ("rustc", true),
        ] {
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&cfg_path),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            if compact {
                args.extend(["--compact", "1024"]);
            }
            let out = run(&args);
            let v = json(&out);
            let ctx = || format!("{name} {backend} compact={compact} {v}");
            match expected {
                Pass(want) => {
                    assert_eq!(out.status.code(), Some(0), "{}", ctx());
                    assert_eq!(v["result"], "ok", "{}", ctx());
                    assert_eq!(counts(&v), want, "{}", ctx());
                    assert!(v["trace"].is_null(), "{}", ctx());
                }
                Unanswered => {
                    assert_eq!(out.status.code(), Some(1), "{}", ctx());
                    assert_eq!(v["result"], "stopped", "{}", ctx());
                    assert_eq!(v["error"]["reason"], "unsupported", "{}", ctx());
                    assert!(v["trace"].is_null() && v["stats"].is_null(), "{}", ctx());
                }
                CompiledRefuses {
                    tlc_code,
                    counts: want_counts,
                    error_kind,
                } => {
                    if matches!(backend, "jit" | "rustc") {
                        assert_eq!(out.status.code(), Some(1), "{}", ctx());
                        assert_eq!(v["result"], "stopped", "{}", ctx());
                        assert_eq!(v["error"]["reason"], "unsupported", "{}", ctx());
                        assert!(v["trace"].is_null() && v["stats"].is_null(), "{}", ctx());
                    } else {
                        assert_eq!(out.status.code(), Some(tlc_code), "{}", ctx());
                        if let Some(want) = want_counts {
                            assert_eq!(v["result"], "ok", "{}", ctx());
                            assert_eq!(counts(&v), want, "{}", ctx());
                            assert!(v["trace"].is_null(), "{}", ctx());
                        } else {
                            assert_eq!(v["result"], "error", "{}", ctx());
                            assert_eq!(
                                v["error"]["kind"],
                                error_kind.expect("error kind"),
                                "{}",
                                ctx()
                            );
                        }
                    }
                }
            }
        }
    }
}
