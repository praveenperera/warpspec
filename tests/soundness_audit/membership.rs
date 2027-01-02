//! `x \in S` and EXCEPT keys TLC cannot compare: TLC stops on comparing an integer with a
//! string or a Boolean, also inside tuples, records and sets, on testing a value against a
//! described set it has no shape for (a record against a product, a non-set against SUBSET),
//! and on an EXCEPT key that is no integer in a function built on an interval. Each such test
//! once read as FALSE, so an invariant held where TLC stops (exit 75). Where whether TLC stops
//! depends on the order it searches a set in, or on how a function's domain was built, the
//! run stops rather than answer (exit 76)

use std::path::Path;

use serde_json::{Value, json};

use crate::evaluation_order::{self as audit, Decline as Stop};
use crate::gen_error_class::{Answer, Decline, check_every_mode, forced_run};
use crate::harness::{counts, json, run};
use crate::support::{
    BACKENDS, Step, StepTlc as Tlc, arg, check_all_modes, steps_follow_tlc, write_spec,
};

/// The exit code and report of checking `Inv` over `VARIABLE v` with `init`, on `backend`
fn check(dir: &Path, name: &str, init: &str, inv: &str, backend: &str) -> (Option<i32>, Value) {
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Naturals, Sequences\nCONSTANT M\nVARIABLE v\nInit == {init}\nNext == UNCHANGED v\nInv == {inv}\n====\n"
    );
    let cfg = "CONSTANT M = M\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let (spec, conf) = write_spec(dir, name, &tla, cfg);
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

/// The value of `v` in the first state of the report's trace, as TLA+ text
fn first(v: &Value) -> Value {
    v["trace"][0]["tla"]["v"].clone()
}

const UNBUILT: Stop = Stop::Runner("unsupported construct in compiled model");
/// A runtime record asked about a `Permutations` the search builds
const UNPLANNED: Stop = Stop::Runner("unsupported builtin in compiled model");
pub(crate) const EMPTY_INTERVAL: Stop = Stop::Identity(
    "testing an empty function whose domain may be an interval against a record set",
);
pub(crate) const MIXED: Stop =
    Stop::Runner("comparison of mixed value kinds depends on TLC's Java class order");

fn declined(dir: &Path, name: &str, tla: &str, cfg: &str, why: Stop, want: audit::Answer) {
    check_every_mode(dir, name, tla, cfg, |at, code, v| {
        if forced_run(at) {
            audit::assert_declined(at, code, v, why);
        } else {
            audit::assert_answer(at, code, v, &want);
        }
    });
}

/// TLC 2.19 stops (exit 75) on the first initial state, which it names
#[test]
fn membership_tlc_cannot_compare_is_its_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check(
            dir.path(),
            "NotSet",
            r"v \in 0..1",
            r"<<v>> \notin SUBSET {1}",
            b,
        );
        if audit::forces_compiled(b) {
            audit::assert_declined(
                b,
                code,
                &v,
                Stop::Generation("membership in a powerset of a value that may be no set"),
            );
        } else {
            audit::assert_answer(
                b,
                code,
                &v,
                &audit::Answer::invariant_error(75, "Inv", (1, 2, 1), &[json!({"v":"0"})]),
            );
        }
    }
    // Seq raises a module error before TLC can print the initial state
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check(dir.path(), "NotSeq", r"v \in 0..1", r"v \notin Seq(Nat)", b);
        audit::assert_answer(
            b,
            code,
            &v,
            &audit::Answer::invariant_error(75, "Inv", (1, 1, 1), &[]),
        );
        assert!(v["trace"].is_null(), "NotSeq {b}: {v}");
    }
    let cases = [
        // the five cases of issue #52
        ("RecCmp", r"v \in 0..1", r#"[a |-> v] /= [a |-> TRUE]"#, "0"),
        (
            "FsRange",
            r#"v \in {{"a"}, {"a", "b"}}"#,
            r"[i \in {0} |-> 1] \notin [{0} -> v]",
            r#"{"a"}"#,
        ),
        (
            "TupExc",
            r"v \in 0..1",
            r"[[i \in {<<1>>} |-> v] EXCEPT ![<<TRUE>>] = 1] = [i \in {<<1>>} |-> v]",
            "0",
        ),
        (
            "ProdNon",
            r"v \in 0..1",
            r"[a |-> v] \notin (Nat \X Nat \X Nat)",
            "0",
        ),
        (
            "ExcIv",
            r"v \in 0..1",
            r"[[k \in 0..1 |-> v] EXCEPT ![M] = 2] /= <<>>",
            "0",
        ),
        // a listed set of another kind, runtime and constant
        (
            "InStrings",
            r#"v \in {{"a"}, {"a", "b"}}"#,
            r"1 \notin v",
            r#"{"a"}"#,
        ),
        ("InIntSet", r"v \in 0..1", r#""a" \notin {v}"#, "0"),
        (
            "ConstIn",
            r"v \in 0..1",
            r#"v \in 0..1 /\ 1 \notin {"a"}"#,
            "0",
        ),
        ("Interval", r"v \in BOOLEAN", r"v \notin 0..3", "FALSE"),
        ("SetOfSets", r"v \in 0..1", r"v \notin {{1}}", "0"),
        // a tuple whose first members are equal reaches the pair TLC cannot compare
        (
            "Nested",
            r"v \in 0..1",
            r#"<<1, v>> \notin {<<1, "a">>}"#,
            "0",
        ),
        // described sets: a field, a sequence's member, a function's value
        (
            "RecField",
            r"v \in 0..1",
            r#"[a |-> v] \notin [a : {"x"}]"#,
            "0",
        ),
        (
            "SeqMember",
            r"v \in 0..1",
            r#"<<v>> \notin Seq({"a"})"#,
            "0",
        ),
        ("NotRecord", r"v \in 0..1", r"<<v>> \notin [a : Nat]", "0"),
        // a sequence's domain 1..1 against a domain of strings
        (
            "SeqDomain",
            r"v \in {<<1>>, <<1, 2>>}",
            r#"v \notin [{"a"} -> Nat]"#,
            "<<1>>",
        ),
        // a function built on an empty interval still takes its key for an integer
        (
            "ExcEmpty",
            r"v \in 0..1",
            r"[[i \in 1..0 |-> v] EXCEPT ![M] = 1] = <<>>",
            "0",
        ),
    ];
    for b in BACKENDS {
        for (name, init, inv, state) in cases {
            let (code, v) = check(dir.path(), name, init, inv, b);
            assert_eq!(code, Some(75), "{name} {b}: {v}");
            assert_eq!(v["result"], "error", "{name} {b}: {v}");
            assert_eq!(first(&v), json!(state), "{name} {b}: {v}");
        }
    }
}

/// TLC shows the initial state for a fingerprint error and omits it for a module error
#[test]
fn membership_tlc_cannot_compare_constants_is_its_error() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        ("ConstNested", r#"<<1, 2>> \notin {<<1, "a">>}"#, true),
        ("ConstNotSeq", r"1 \notin Seq(Nat)", false),
        ("ConstNotRecord", r"<<1>> \notin [a : Nat]", true),
        ("ConstNotSet", r"<<1>> \notin SUBSET {1}", true),
        ("ConstNotString", r"1 \notin STRING", false),
    ];
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for (name, inv, shown) in cases {
            let (code, v) = check(dir.path(), name, "v = 0", inv, b);
            let state = [json!({"v":"0"})];
            let want = audit::Answer::invariant_error(
                75,
                "Inv",
                (1, 1, 1),
                if shown { &state } else { &[] },
            );
            audit::assert_answer(&format!("{name} {b}"), code, &v, &want);
        }
    }
}

/// TLC finds each of these FALSE without stopping (exit 0, 1 or 2 initial states)
#[test]
fn membership_tlc_can_compare_raises_nothing() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        // a tuple of another length, and a record with other fields
        (
            "TupleLen",
            r"v \in 0..1",
            r"<<v>> \notin (Nat \X Nat)",
            (2, 4, 1),
        ),
        (
            "Fields",
            r"v \in 0..1",
            r"[a |-> v] \notin [b : Nat]",
            (2, 4, 1),
        ),
        // an untyped model value is unequal to anything else
        ("ModelProduct", "v = 0", r"M \notin Nat \X Nat", (1, 2, 1)),
        ("ModelRecords", "v = 0", r"M \notin [a : Nat]", (1, 2, 1)),
        (
            "ModelFunctions",
            "v = 0",
            r"M \notin [{1} -> Nat]",
            (1, 2, 1),
        ),
        ("ModelSeq", "v = 0", r"M \notin Seq(Nat)", (1, 2, 1)),
        (
            "ModelRuntimeProduct",
            r"v \in 0..1",
            r"M \notin ({v} \X Nat) /\ M \notin [a : {v}]",
            (2, 4, 1),
        ),
        // TLC stops at a tuple's first member outside, and tests a function's values only
        // where the domains are equal
        (
            "FirstOutside",
            r"v \in {<<1>>, <<1, 2>>}",
            r#"v \notin ({0} \X {"a"})"#,
            (2, 4, 1),
        ),
        (
            "OtherDomain",
            r"v \in 0..1",
            r#"[i \in {0} |-> v] \notin [{v + 1} -> {"a"}]"#,
            (2, 4, 1),
        ),
        (
            "ModelIn",
            "v = 0",
            r"1 \notin {M} /\ M \notin {1}",
            (1, 2, 1),
        ),
        // tuples that differ before the pair TLC cannot compare, or in length
        (
            "FirstDiffers",
            "v = 0",
            r#"<<2, "a">> \notin {<<1, 2>>}"#,
            (1, 2, 1),
        ),
        (
            "Longer",
            "v = 0",
            r#"<<1, 2, 3>> \notin {<<1, "a">>}"#,
            (1, 2, 1),
        ),
        ("EmptySet", "v = 0", r"{} \notin {{1}}", (1, 2, 1)),
        // a function on 1..2 is a pair; the empty tuple is the empty record
        (
            "FcnPair",
            "v = 0",
            r"[x \in {1, 2} |-> 0] \in Nat \X Nat",
            (1, 2, 1),
        ),
        ("EmptyRecord", "v = 0", r"<<>> \notin [a : Nat]", (1, 2, 1)),
        // a function on a listed set finds a model value outside its domain
        (
            "ExcListed",
            r"v \in 0..1",
            r"[[k \in {0, 1} |-> v] EXCEPT ![M] = 2] /= <<>>",
            (2, 4, 1),
        ),
    ];
    for b in BACKENDS {
        for (name, init, inv, want) in cases {
            let (code, v) = check(dir.path(), name, init, inv, b);
            assert_eq!(code, Some(0), "{name} {b}: {v}");
            assert_eq!(v["result"], "ok", "{name} {b}: {v}");
            assert_eq!(counts(&v), want, "{name} {b}: {v}");
        }
    }
}

/// Listed literals preserve TLC's written order (`1 \in {1, "a"}` matches first and passes;
/// `"a" \notin {1, M}` compares `"a"` with `1` and stops with TLC's evaluation error); `EXCEPT`
/// at non-integer key `M` on an interval-domain function stored in `v` stops TLC with exit 75
#[test]
fn membership_tlc_decides_by_its_order_stops_the_run() {
    let dir = tempfile::tempdir().expect("temp dir");
    for b in BACKENDS {
        let (code, v) = check(dir.path(), "Mixed", "v = 0", r#"1 \in {1, "a"}"#, b);
        assert_eq!(code, Some(0), "Mixed {b}: {v}");
        assert_eq!(v["result"], "ok", "Mixed {b}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "Mixed {b}: {v}");

        let (code, v) = check(dir.path(), "MixedModel", "v = 0", r#""a" \notin {1, M}"#, b);
        assert_eq!(code, Some(75), "MixedModel {b}: {v}");
        assert_eq!(v["result"], "error", "MixedModel {b}: {v}");
        audit::assert_answer(
            b,
            code,
            &v,
            &audit::Answer::invariant_error(75, "Inv", (1, 1, 1), &[json!({"v":"0"})]),
        );
    }
    let name = "ExcVariable";
    let (tla, cfg) = spec(
        name,
        "",
        r"v \in {[k \in 0..1 |-> 1], [k \in 0..1 |-> 2]}",
        r"[v EXCEPT ![M] = 2] = v",
    );
    declined(
        dir.path(),
        name,
        &tla,
        &cfg,
        Stop::Identity("an EXCEPT whose key's kind depends on the function's form"),
        audit::Answer::invariant_error(75, "Inv", (1, 1, 1), &[json!({"v":"(0 :> 1 @@ 1 :> 1)"})]),
    );
}

/// TLC has no untyped-model-value exemption for `SUBSET`: testing `M` against a runtime
/// powerset stops with exit 75, whether the base is a literal `{v}` or a variable `v`
#[test]
fn runtime_powerset_rejects_untyped_model_value() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        (
            "ModelRuntimeSubset",
            r"v \in 0..1",
            r"M \notin SUBSET {v}",
            "0",
        ),
        (
            "ModelRuntimeBase",
            r"v \in {{0}, {1}}",
            r"M \notin SUBSET v",
            "{0}",
        ),
    ];
    for (name, init, inv, state) in cases {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, Sequences\nCONSTANT M\nVARIABLE v\nInit == {init}\nNext == UNCHANGED v\nInv == {inv}\n====\n"
        );
        let cfg = "CONSTANT M = M\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
        check_all_modes(dir.path(), name, &tla, cfg, |at, code, v| {
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert_eq!(first(v), json!(state), "{at}: {v}");
        });
    }
    // enum holding M and {0}: guarded away from M passes, reaching M stops with exit 75
    let guarded_tla = "---- MODULE EnumRuntimeSubsetGuarded ----\nEXTENDS Naturals, Sequences\nCONSTANT M\nVARIABLE v, w\nInit == v \\in {M, {0}} /\\ w \\in 0..1\nNext == UNCHANGED <<v, w>>\nTypeOK == v \\in {M, {0}} /\\ w \\in 0..1\nInv == (v = {0}) => v \\in SUBSET {0, w}\n====\n";
    let cfg = "CONSTANT M = M\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n";
    check_all_modes(
        dir.path(),
        "EnumRuntimeSubsetGuarded",
        guarded_tla,
        cfg,
        |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(v), (4, 8, 1), "{at}: {v}");
        },
    );
    let reached_tla = "---- MODULE EnumRuntimeSubsetReached ----\nEXTENDS Naturals, Sequences\nCONSTANT M\nVARIABLE v, w\nInit == v \\in {M, {0}} /\\ w \\in 0..1\nNext == UNCHANGED <<v, w>>\nTypeOK == v \\in {M, {0}} /\\ w \\in 0..1\nInv == (v = M) => v \\notin SUBSET {0, w}\n====\n";
    check_all_modes(
        dir.path(),
        "EnumRuntimeSubsetReached",
        reached_tla,
        cfg,
        |at, code, v| {
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert_eq!(first(v), json!("M"), "{at}: {v}");
        },
    );
}

/// Checks raised by an unreached member of an enum variable must stay guarded by that enum's
/// tag so valid states do not stop on a member the state does not hold
#[test]
fn runtime_membership_guards_unreached_enum_members() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "CONSTANT M = M\nINIT Init\nNEXT Next\nINVARIANT Inv\nINVARIANT TypeOK\n";
    let cases = [
        (
            "EnumGuard",
            "---- MODULE EnumGuard ----\nEXTENDS Naturals, Sequences\nCONSTANT M\nVARIABLE v\nInit == v \\in {M, 1}\nNext == UNCHANGED v\nTypeOK == v \\in {M, 1}\nInv == (v = M) => v \\notin ({v} \\X Nat)\n====\n",
            (2, 4, 1),
        ),
        (
            "ActionEnumGuard",
            "---- MODULE ActionEnumGuard ----\nEXTENDS Naturals, Sequences\nCONSTANT M\nVARIABLE v\nInit == v = M\nNext == v' = 1\nTypeOK == v \\in {M, 1}\nInv == (v = M) => v \\notin ({v} \\X Nat)\n====\n",
            (2, 3, 2),
        ),
    ];
    for (name, tla, want) in cases {
        check_all_modes(dir.path(), name, tla, cfg, |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(v), want, "{at}: {v}");
        });
    }
}

/// The empty packed sequence is the empty record in TLC, outside a nonempty record set
/// without error; only a reached nonempty sequence stops with exit 75
#[test]
fn runtime_record_set_handles_packed_sequences_by_length() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "CONSTANT M = M\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    let guarded = "---- MODULE EnumTupleGuard ----\nEXTENDS Naturals, Sequences\nCONSTANT M\nVARIABLE v\nInit == v \\in {<<>>, <<1>>}\nNext == UNCHANGED v\nInv == Len(v) = 0 => v \\notin [a : {v}]\n====\n";
    check_all_modes(dir.path(), "EnumTupleGuard", guarded, cfg, |at, code, v| {
        assert_eq!(code, Some(0), "{at}: {v}");
        assert_eq!(v["result"], "ok", "{at}: {v}");
        assert_eq!(counts(v), (2, 4, 1), "{at}: {v}");
    });
    let unguarded = "---- MODULE SeqNonemptyRuntimeRecSet ----\nEXTENDS Naturals, Sequences\nCONSTANT M\nVARIABLE v\nInit == v \\in {<<>>, <<1>>}\nNext == UNCHANGED v\nInv == v \\notin [a : {v}]\n====\n";
    check_all_modes(
        dir.path(),
        "SeqNonemptyRuntimeRecSet",
        unguarded,
        cfg,
        |at, code, v| {
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert_eq!(first(v), json!("<<1>>"), "{at}: {v}");
        },
    );
}

/// A spec over `VARIABLE v` and `CONSTANT M` with `defs`, `init` and invariant `inv`, and
/// its cfg, which also checks `TypeOK` where `defs` defines it
fn spec(name: &str, defs: &str, init: &str, inv: &str) -> (String, String) {
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Naturals, Sequences, FiniteSets\nCONSTANT M\nVARIABLE v\n{defs}\nInit == {init}\nNext == UNCHANGED v\nInv == {inv}\n====\n"
    );
    let typeok = if defs.contains("TypeOK ==") {
        "INVARIANT TypeOK\n"
    } else {
        ""
    };
    let cfg = format!("CONSTANT M = M\nINIT Init\nNEXT Next\nINVARIANT Inv\n{typeok}");
    (tla, cfg)
}

/// Each `(name, defs, init, inv, first state)` stops with TLC's exit 75 at that state, on
/// both CPU backends in exact, compact and spilled storage
fn stops_everywhere(dir: &Path, cases: &[(&str, &str, &str, &str, &str)]) {
    stops_or_declines(dir, cases, None);
}

/// Each case stops as [`stops_everywhere`] says. Where `why` is given, only the default cold
/// check and the interpreter stop so, counting and showing the one initial state they stop at,
/// and each compiled backend asked for by name declines the case for that reason instead
fn stops_or_declines(dir: &Path, cases: &[(&str, &str, &str, &str, &str)], why: Option<Decline>) {
    for &(name, defs, init, inv, state) in cases {
        let (tla, cfg) = spec(name, defs, init, inv);
        let stops = |at: &str, code, v: &Value| {
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert_eq!(v["error"]["invariant"], "Inv", "{at}: {v}");
            assert_eq!(first(v), json!(state), "{at}: {v}");
        };
        let Some(why) = why else {
            check_all_modes(dir, name, &tla, &cfg, stops);
            continue;
        };
        let shown = format!("v = {state}");
        check_every_mode(dir, name, &tla, &cfg, |at, code, v| {
            if forced_run(at) {
                why.assert(at, code, v);
                return;
            }
            stops(at, code, v);
            let answer = Answer::new(75, (1, 1, 1));
            answer.trace(&[&shown]).assert(at, code, v);
        });
    }
}

#[test]
fn initial_membership_preserves_the_failing_state_and_counts() {
    let dir = tempfile::tempdir().expect("temp dir");
    let name = "ExceptRecordModel";
    let (tla, cfg) = spec(
        name,
        "",
        "v = 1",
        r"[[a |-> 2] EXCEPT ![M] = 3] = [a |-> 2] /\ v = 1",
    );
    let trace = [json!({"v":"1"})];
    let want = audit::Answer::invariant_error(75, "Inv", (1, 1, 1), &trace);
    check_every_mode(dir.path(), name, &tla, &cfg, |at, code, v| {
        audit::assert_answer(at, code, v, &want)
    });
    let name = "RecShapeVariant";
    let (tla, cfg) = spec(
        name,
        "Unused == [a |-> 0, z |-> 0]",
        r"v \in {[a |-> 0, z |-> 1], [b |-> 0]}",
        r"~(v \in [a : {FALSE}, b : {1}])",
    );
    let trace = [json!({"v":"[a |-> 0, z |-> 1]"})];
    let want = audit::Answer::invariant_error(75, "Inv", (2, 2, 1), &trace);
    check_every_mode(dir.path(), name, &tla, &cfg, |at, code, v| {
        audit::assert_answer(at, code, v, &want)
    });
    for (name, defs, init, inv, state, why, totals) in [
        (
            "RuntimeSubsetOrder",
            "",
            "v = 1",
            r"~({<<v, 1>>, <<0, 2>>} \subseteq {<<0, TRUE>>})",
            "1",
            Stop::Receiver("test inclusion of"),
            (1, 1, 1),
        ),
        (
            "RuntimeSubsetOrderRev",
            "",
            "v = 1",
            r"~({<<0, 2>>, <<v, 1>>} \subseteq {<<0, TRUE>>})",
            "1",
            Stop::Receiver("test inclusion of"),
            (1, 1, 1),
        ),
        (
            "RuntimePowerOrder",
            "",
            "v = 1",
            r"~({<<v, 1>>, <<0, 2>>} \in SUBSET {<<0, TRUE>>})",
            "1",
            Stop::Receiver("test inclusion of"),
            (1, 1, 1),
        ),
        (
            "ConstPowerOrder",
            "",
            "v = 1",
            r"v = 1 /\ ~({<<1, 1>>, <<0, 2>>} \in SUBSET {<<0, TRUE>>})",
            "1",
            Stop::Receiver("test inclusion of"),
            (1, 1, 1),
        ),
        (
            "ConstPowerUnsorted",
            "",
            "v = 1",
            r#"v = 1 /\ ~({100, "a"} \in SUBSET (0..15))"#,
            "1",
            Stop::Incomparable,
            (1, 1, 1),
        ),
        (
            "RuntimePowerUnsorted",
            "",
            "v = 100",
            r#"~({v, "a"} \in SUBSET (0..15))"#,
            "100",
            Stop::Incomparable,
            (1, 1, 1),
        ),
        (
            "BitsetPowerUnsorted",
            "",
            r"v \in {1, 2}",
            r#"~({100, IF v = 2 THEN "a" ELSE 100} \in SUBSET (0..15))"#,
            "2",
            Stop::RuntimeSort,
            (2, 2, 1),
        ),
        (
            "ExceptTwoStepInterval",
            "F == [j \\in {0} |-> [i \\in {} |-> 2]]",
            "v = 1",
            r"[[F EXCEPT ![0] = [i \in 1..0 |-> 2]] EXCEPT ![0][M] = 3] = [F EXCEPT ![0] = [i \in 1..0 |-> 2]] /\ v = 1",
            "1",
            Stop::Identity("an EXCEPT whose key's kind depends on the function's form"),
            (1, 1, 1),
        ),
    ] {
        let (tla, cfg) = spec(name, defs, init, inv);
        declined(
            dir.path(),
            name,
            &tla,
            &cfg,
            why,
            audit::Answer::invariant_error(75, "Inv", totals, &[json!({"v":state})]),
        );
    }
}

/// A run's distinct, generated and depth counts
type Counts = (u64, u64, u64);

/// Each `(name, defs, init, inv, counts)` passes with TLC's counts, on both CPU backends in
/// exact, compact and spilled storage
fn passes_everywhere(dir: &Path, cases: &[(&str, &str, &str, &str, Counts)]) {
    for &(name, defs, init, inv, want) in cases {
        let (tla, cfg) = spec(name, defs, init, inv);
        check_all_modes(dir, name, &tla, &cfg, |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(v), want, "{at}: {v}");
        });
    }
}

/// `\subseteq`, `\cap` and `\` of a sparse set against a function set test each member TLC
/// holds against it, which stops TLC on the integer `1` (exit 75): the generator once tested
/// them without TLC's errors and passed
#[test]
fn sparse_set_operations_raise_membership_errors() {
    let dir = tempfile::tempdir().expect("temp dir");
    let sparse = r"TypeOK == v \in SUBSET (1..100000) /\ Cardinality(v) <= 1";
    stops_everywhere(
        dir.path(),
        &[
            (
                "SparseSubsetFnSet",
                sparse,
                "v = {1}",
                r"~(v \subseteq [{1} -> Nat])",
                "{1}",
            ),
            (
                "SparseCapFnSet",
                sparse,
                "v = {1}",
                r"(v \cap [{1} -> Nat]) = {}",
                "{1}",
            ),
            (
                "SparseDiffFnSet",
                sparse,
                "v = {1}",
                r"(v \ [{1} -> Nat]) = v",
                "{1}",
            ),
        ],
    );
}

/// TLC tests a record against a record set field by field in its order of field names
/// (the order it interned them, here `z` before `a` as the spec spells `z` first), each
/// name with its value, stopping at the first name that differs or value outside its set.
/// The generator once sorted the fields by spelling and matched every name first
#[test]
fn record_set_membership_follows_tlc_field_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    // `z` is outside {1} before TLC reaches `a`, which it cannot compare with FALSE
    passes_everywhere(
        dir.path(),
        &[
            (
                "RecOrderRuntime",
                "",
                "v = 0",
                r"~([z |-> v, a |-> 1] \in [z : {1}, a : {FALSE}])",
                (1, 2, 1),
            ),
            (
                "RecOrderConst",
                "",
                "v = 0",
                r"v = 0 /\ ~([z |-> 0, a |-> 1] \in [z : {1}, a : {FALSE}])",
                (1, 2, 1),
            ),
            (
                "RecOrderRuntimeSet",
                "",
                "v = 0",
                r"~([z |-> v, a |-> 1] \in [z : {v + 1}, a : {FALSE}])",
                (1, 2, 1),
            ),
            (
                "RecOrderVariant",
                "",
                r"v \in {[z |-> 0, a |-> 1], [b |-> 0]}",
                r"~(v \in [z : {1}, a : {FALSE}])",
                (2, 4, 1),
            ),
        ],
    );
    // TLC compares `a` and its value, which it cannot compare with FALSE, before it reaches
    // the names `z` and `b` that differ
    let first_a = "Unused == [a |-> 0, z |-> 0]";
    stops_everywhere(
        dir.path(),
        &[
            (
                "RecShapeRuntime",
                first_a,
                "v = 0",
                r"~([a |-> v, z |-> 1] \in [a : {FALSE}, b : {1}])",
                "0",
            ),
            (
                "RecShapeConst",
                first_a,
                "v = 0",
                r"v = 0 /\ ~([a |-> 0, z |-> 1] \in [a : {FALSE}, b : {1}])",
                "0",
            ),
        ],
    );
}

/// TLC sorts the left side of `\subseteq` before it tests any element, which stops on an
/// integer and a string (exit 75) whatever the right side holds. The generator once tested
/// the elements first and returned FALSE at `0`, and the compiled search now declines the set
#[test]
fn subset_sorts_its_left_side_first() {
    let dir = tempfile::tempdir().expect("temp dir");
    stops_or_declines(
        dir.path(),
        &[
            (
                "SubsetMixedConst",
                "",
                "v = 0",
                r#"v = 0 /\ ~({"a", 0} \subseteq {1})"#,
                "0",
            ),
            (
                "SubsetMixedReverse",
                "",
                "v = 0",
                r#"v = 0 /\ ~({0, "a"} \subseteq {1})"#,
                "0",
            ),
            (
                "SubsetMixedRuntime",
                "",
                "v = 0",
                r#"~({v, "a"} \subseteq {1})"#,
                "0",
            ),
        ],
        Some(Decline::MixedSet),
    );
}

/// An EXCEPT sees how its function's domain was built through definitions of no
/// arguments, a module's or a LET's: a key `M` stops TLC (exit 75) in a function built on
/// an interval, empty or not, or in a tuple, and is merely outside one built on a listed set. The
/// generator once lost the domain behind `D` and passed the first and stopped the last as
/// an encoding overflow (exit 76)
#[test]
fn except_sees_domains_through_definitions() {
    let dir = tempfile::tempdir().expect("temp dir");
    stops_everywhere(
        dir.path(),
        &[
            (
                "ExceptEmptyTuple",
                "",
                "v = 1",
                r"[<<>> EXCEPT ![M] = 3] = <<>> /\ v = 1",
                "1",
            ),
            (
                "ExceptTupleVariable",
                "",
                r"v \in {<<0>>, <<1>>}",
                "[v EXCEPT ![M] = @] = v",
                "<<0>>",
            ),
            (
                "ExceptEmptyAlias",
                "D == 1..0",
                "v = 0",
                r"(DOMAIN [[i \in D |-> v] EXCEPT ![M] = 1]) = {}",
                "0",
            ),
            (
                "ExceptEmptyLetAlias",
                "",
                "v = 0",
                r"LET D == 1..0 IN (DOMAIN [[i \in D |-> v] EXCEPT ![M] = 1]) = {}",
                "0",
            ),
            (
                "ExceptIntervalAlias",
                "D == 0..1",
                "v = 0",
                r"(DOMAIN [[i \in D |-> v] EXCEPT ![M] = 1]) = {0, 1}",
                "0",
            ),
        ],
    );
    passes_everywhere(
        dir.path(),
        &[(
            "ExceptListedAlias",
            "D == {0, 1}",
            "v = 0",
            r"(DOMAIN [[i \in D |-> v] EXCEPT ![M] = 1]) = {0, 1}",
            (1, 2, 1),
        )],
    );
}

/// TLC normalizes the left side of `\subseteq` and `SUBSET` before testing any element,
/// stopping on incomparable elements (exit 75) even when an element is outside the right
/// side, and tests elements in normalized order rather than literal order. A literal set of
/// sets `{{}, {<<0, TRUE>>}}` is compared by set equality rather than as `SUBSET`
#[test]
fn subset_and_powerset_follow_tlc_order_and_sort() {
    let dir = tempfile::tempdir().expect("temp dir");

    for (name, init, inv, operation) in [
        (
            "RuntimeSubsetOrderBefore",
            "v = 0",
            r"~({<<v, 1>>, <<1, 2>>} \subseteq {<<1, TRUE>>})",
            "test inclusion of",
        ),
        (
            "RuntimePowerOrderBefore",
            "v = 0",
            r"~({<<v, 1>>, <<1, 2>>} \in SUBSET {<<1, TRUE>>})",
            "test inclusion of",
        ),
        (
            "LiteralSetOfSets",
            "v = 1",
            r"~({<<v, 1>>, <<0, 2>>} \in {{}, {<<0, TRUE>>}})",
            "check equality of",
        ),
    ] {
        let (tla, cfg) = spec(name, "", init, inv);
        declined(
            dir.path(),
            name,
            &tla,
            &cfg,
            Stop::Receiver(operation),
            audit::Answer::passed((1, 2, 1)),
        );
    }
}

/// TLC represents `[i \in {1} |-> 2]`, `[i \in {1, 2} |-> 2]`, `[i \in {"a"} |-> 2]`, and
/// `[i \in {} |-> 2]` as listed-domain `FcnRcdValue`s where an untyped model key `M` is
/// simply outside the domain (exit 0), whereas tuples (including `<<>>`), records, and
/// interval-domain functions (including nested empty intervals `1..0`) stop with exit 75
#[test]
fn except_listed_domains_and_nested_intervals() {
    let dir = tempfile::tempdir().expect("temp dir");
    passes_everywhere(
        dir.path(),
        &[
            (
                "ExceptListedOne",
                "F == [i \\in {1} |-> 2]",
                "v = 1",
                r"[F EXCEPT ![M] = 3] = F /\ v = 1",
                (1, 2, 1),
            ),
            (
                "ExceptListedMany",
                "F == [i \\in {1, 2} |-> 2]",
                "v = 1",
                r"[F EXCEPT ![M] = 3] = F /\ v = 1",
                (1, 2, 1),
            ),
            (
                "ExceptListedStr",
                r#"F == [i \in {"a"} |-> 2]"#,
                "v = 1",
                r"[F EXCEPT ![M] = 3] = F /\ v = 1",
                (1, 2, 1),
            ),
            (
                "ExceptNestedListed",
                "F == [j \\in {0} |-> [i \\in {1, 2} |-> 2]]",
                "v = 1",
                r"[F EXCEPT ![0][M] = 3] = F /\ v = 1",
                (1, 2, 1),
            ),
            (
                "ExceptEmptySet",
                "F == [i \\in {} |-> 2]",
                "v = 1",
                r"[F EXCEPT ![M] = 3] = F /\ v = 1",
                (1, 2, 1),
            ),
        ],
    );
    stops_everywhere(
        dir.path(),
        &[
            (
                "ExceptNestedInterval",
                "F == [j \\in {0} |-> [i \\in 1..0 |-> 2]]",
                "v = 1",
                r"[F EXCEPT ![0][M] = 3] = F /\ v = 1",
                "1",
            ),
            (
                "ExceptListedStrInt",
                r#"F == [i \in {"a"} |-> 2]"#,
                "v = 1",
                r"[F EXCEPT ![1] = 3] = F /\ v = 1",
                "1",
            ),
        ],
    );
}

/// TLC's `OPCODE_cup` puts a reducible set (`{1}`) ahead of an infinite set (`STRING`), so
/// `1 \in (STRING \cup {1})` passes (exit 0), while two non-reducible sets keep left-to-right
/// order, so `1 \in (STRING \cup Nat)` stops on `STRING` (exit 75, naming no state) and
/// `1 \in (Nat \cup STRING)` passes (exit 0)
#[test]
fn union_with_infinite_set_preserves_tlc_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, inv) in [
        ("UnionInfA", r"v \in (STRING \cup Nat)"),
        ("UnionNestedInf", r"v \in (STRING \cup (Nat \cup {1}))"),
    ] {
        let (tla, cfg) = spec(name, "", "v = 1", inv);
        check_all_modes(dir.path(), name, &tla, &cfg, |at, code, v| {
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert_eq!(v["error"]["invariant"], "Inv", "{at}: {v}");
            assert!(v["trace"].is_null(), "{at}: {v}");
        });
    }
    passes_everywhere(
        dir.path(),
        &[
            (
                "UnionInfB",
                "",
                "v = 1",
                r"v \in (Nat \cup STRING)",
                (1, 2, 1),
            ),
            (
                "UnionBad",
                "",
                "v = 1",
                r"v \in (STRING \cup {1})",
                (1, 2, 1),
            ),
            (
                "UnionGood",
                "",
                "v = 1",
                r"v \in ({1} \cup STRING)",
                (1, 2, 1),
            ),
            (
                "UnionNestedReducible",
                "",
                "v = 1",
                r"v \in ((STRING \cup Nat) \cup {1})",
                (1, 2, 1),
            ),
        ],
    );
}

/// Check a step whose compiled execution must stop before producing an answer
pub(crate) fn declined_step(dir: &Path, case: Step, why: Stop, trace: &[Value]) {
    let (tla, cfg) = case.spec();
    let want = step_answer(&case, trace);
    declined(dir, case.name, &tla, &cfg, why, want);
}

/// Checks every engine in every storage mode gives TLC's whole answer to `case`
fn step_in_every_mode(dir: &Path, case: Step, trace: &[Value]) {
    let (tla, cfg) = case.spec();
    let want = step_answer(&case, trace);
    check_every_mode(dir, case.name, &tla, &cfg, |at, code, v| {
        audit::assert_answer(at, code, v, &want)
    });
}

fn step_answer<'a>(case: &Step, trace: &'a [Value]) -> audit::Answer<'a> {
    match case.want {
        Tlc::Holds(n) => audit::Answer::passed(n),
        Tlc::Errs | Tlc::StopsUnsure => audit::Answer::invariant_error(76, "Inv", (2, 2, 2), trace),
    }
}

#[test]
fn a_lazy_interval_misses_an_untyped_model_key_before_application() {
    let dir = tempfile::tempdir().unwrap();
    steps_follow_tlc(
        dir.path(),
        &[Step::new(
            "ExceptUnionEmptyRT",
            r"[[i \in {} \cup 1..v |-> i] EXCEPT ![m] = 3][1] = 1",
            STEP,
        )],
    );
}

const STEP: Tlc = Tlc::Holds((2, 3, 2));

/// TLC's `OPCODE_cup` builds a reducible operand's union on that operand: `{} \cup S` is S
/// itself, two reducible sets merge with each member of the right tested against the left,
/// and one reducible operand goes first whichever side it is on. So `{1} \cup {"a"}` is
/// TLC's error even where nothing is a member, and `{} \cup ({1} \X {2})` leaves a product
/// whose members TLC compares after `Nat`'s. The generator once merged or reordered by its
/// own rules and passed where TLC stops
#[test]
fn union_follows_tlc_reducible_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    steps_follow_tlc(
        dir.path(),
        &[
            Step::new(
                "UnionFiniteProduct",
                r"<<v, 2>> \in (Nat \cup ({} \cup ({1} \X {2})))",
                Tlc::Errs,
            ),
            Step::new(
                "UnionFiniteProductConst",
                r"<<1, 2>> \in (Nat \cup ({} \cup ({1} \X {2})))",
                Tlc::Errs,
            ),
            Step::new(
                "UnionFiniteSubset",
                r"{} \in ([a : Nat] \cup SUBSET {})",
                Tlc::Errs,
            ),
            Step::new(
                "UnionFiniteSubsetRuntime",
                r"(IF v = 1 THEN {} ELSE {1}) \in ([a : Nat] \cup SUBSET {})",
                Tlc::Errs,
            ),
            Step::new(
                "UnionFoldUntyped",
                r#"~(m \in ({1} \cup {"a"}))"#,
                Tlc::Errs,
            ),
            Step::new(
                "UnionFoldHetero",
                r#"1 \in (({1} \cup {"a"}) \cup Nat)"#,
                Tlc::Errs,
            ),
            Step::new(
                "UnionConstSwitch",
                r"v \in ((STRING \cup {1}) \cup Seq(Nat))",
                STEP,
            ),
            Step::new(
                "UnionConstBefore",
                r"v \in ((STRING \cup Seq(Nat)) \cup {1})",
                STEP,
            ),
            Step::new(
                "UnionConstMiddle",
                r"v \in (STRING \cup ({1} \cup Seq(Nat)))",
                Tlc::Errs,
            ),
            Step {
                f: Some(("<<>>", r"[i \in {0} |-> 1]")),
                ..Step::new(
                    "UnionMapFinitePart",
                    r"IF DOMAIN f = {} THEN TRUE ELSE f \in (Nat \cup ({} \cup [{0} -> {1}]))",
                    Tlc::Errs,
                )
            },
        ],
    );
}

/// TLC tests a function against `[D -> R]` value by value in its own key order (strings in
/// the order it first saw them), stopping at the first outside, so a value it cannot compare
/// with `R`'s members stops it only where no earlier key's value is outside. A function
/// whose keys are integers but no tuple's is simply outside a product. The generator once
/// tested them in its own order, and stopped on such a function
#[test]
fn function_sets_and_products_follow_tlc_key_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    steps_follow_tlc(
        dir.path(),
        &[
            Step::new(
                "FcnRangeOrder",
                r#"~([z |-> 0, a |-> "q"] \in [{"z", "a"} -> {1}])"#,
                STEP,
            ),
            Step::new(
                "FcnRangeOrderRt",
                r#"~([z |-> v, a |-> "q"] \in [{"z", "a"} -> {2}])"#,
                STEP,
            ),
            Step::new(
                "FcnRangeOrderInv",
                r#"~([z |-> "q", a |-> 0] \in [{"z", "a"} -> {1}])"#,
                Tlc::Errs,
            ),
            Step::new(
                "FcnRangeOrderInvRt",
                r#"~([z |-> "q", a |-> v] \in [{"z", "a"} -> {2}])"#,
                Tlc::Errs,
            ),
            Step::new(
                "FcnRangeGeneric",
                r#"~([i \in {"z", "a"} |-> IF i = "z" THEN 0 ELSE "q"] \in [{"z", "a"} -> {1}])"#,
                Tlc::Errs,
            ),
            Step::new(
                "FcnRangeRtDomSet",
                r#"~([z |-> "q", a |-> v] \in [(IF v = 1 THEN {"z", "a"} ELSE {"a"}) -> {v+1}])"#,
                Tlc::Errs,
            ),
            Step::new(
                "MembershipProductKey",
                r"~([i \in {2, 3} |-> 1] \in (Nat \X Nat))",
                STEP,
            ),
        ],
    );
}

/// TLC's EXCEPT key test follows how the function was built: one built on an interval (also
/// `{} \cup 1..2`, which TLC's union leaves an interval) stops on a key that is no integer,
/// even where the interval is empty, a tuple stops on it, and a listed domain compares the
/// key with each member. The generator once judged the domain by its members alone
#[test]
fn except_follows_tlc_domain_kind() {
    let dir = tempfile::tempdir().expect("temp dir");
    steps_follow_tlc(
        dir.path(),
        &[
            Step::new(
                "ExceptMapInterval",
                r"DOMAIN [[i \in 0..v |-> i] EXCEPT ![m] = 3] = 0..v",
                Tlc::Errs,
            ),
            Step::new(
                "ExceptIntervalCupEmpty",
                r"DOMAIN [[i \in {} \cup (1..2) |-> i] EXCEPT ![m] = 3] = {1,2}",
                Tlc::Errs,
            ),
            Step::new(
                "ExceptIntervalCupEmptyRt",
                r"DOMAIN [[i \in {} \cup (0..v) |-> i] EXCEPT ![m] = 3] = 0..v",
                Tlc::Errs,
            ),
            Step::new(
                "ExceptIntervalCupEmptyString",
                r#"DOMAIN [[i \in {} \cup (1..0) |-> i] EXCEPT !["a"] = 3] = {}"#,
                Tlc::Errs,
            ),
            Step::new(
                "ExceptRtDomEmpty",
                r"DOMAIN [[i \in (v+1)..v |-> i] EXCEPT ![m] = 3] = {}",
                Tlc::Errs,
            ),
            Step::new(
                "ExceptModelAbsentRhs",
                r"[[i \in {1} |-> i] EXCEPT ![m] = 1 \div (1-v)][1] = 1",
                STEP,
            ),
        ],
    );
}

/// Equal empty graphs still disagree on whether a model key is legal.
#[test]
fn except_if_empty_declines_mixed_keys_and_falls_back_to_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let case = Step::new(
        "ExceptIfEmpty",
        r"DOMAIN [(IF v = 1 THEN <<>> ELSE [i \in {} |-> i]) EXCEPT ![m] = 3] = {}",
        Tlc::Errs,
    );
    declined_step(
        dir.path(),
        case,
        MIXED,
        &[json!({"v":"0"}), json!({"v":"1"})],
    );

    let tla = "---- MODULE ExceptIfEmptyFallback ----\nEXTENDS Integers, Sequences, TLC\nCONSTANTS m, n, t\nVARIABLES v\nInit == v = 0\nNext == v' = 1\nInv == IF v = 0 THEN TRUE ELSE DOMAIN [(IF v = 1 THEN <<>> ELSE [i \\in {} |-> i]) EXCEPT ![m] = 3] = {}\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANTS\n m = m\n n = n\n t = A_t\n";
    let (spec, conf) = write_spec(dir.path(), "ExceptIfEmptyFallback", tla, cfg);
    for backend in ["auto", "interp"] {
        let (code, v) = crate::support::check(&spec, &conf, backend, &[]);
        assert_eq!(code, Some(76), "{backend}: {v}");
        assert_eq!(v["result"], "error", "{backend}: {v}");
        assert_eq!(v["cpu_backend"], "interp", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "evaluation", "{backend}: {v}");
        assert_eq!(v["error"]["invariant"], "Inv", "{backend}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 2, "{backend}: {v}");
        assert_eq!(trace[1]["tla"]["v"], "1", "{backend}: {v}");
    }
}

/// Finite lazy unions, stored powersets, intersection/difference checks, lazy EXCEPT domains,
/// and written-order listed membership follow TLC's set/function representations without
/// content-based powerset guesses
#[test]
fn set_and_function_representations_follow_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let case = Step {
        defs: r"F == [i \in SUBSET {1} |-> v]",
        ..Step::new("LazyExceptPower", r"[F EXCEPT ![m] = 2] = F", Tlc::Errs)
    };
    let trace = [json!({"v":"0"}), json!({"v":"1"})];
    let want = audit::Answer::invariant_error(76, "Inv", (2, 2, 2), &trace);
    let (tla, cfg) = case.spec();
    check_every_mode(dir.path(), case.name, &tla, &cfg, |at, code, v| {
        audit::assert_answer(at, code, v, &want)
    });
    step_in_every_mode(
        dir.path(),
        Step {
            defs: r"F == [i \in SUBSET {1}, j \in {1} |-> v]",
            ..Step::new("LazyExceptMulti", r"[F EXCEPT ![m] = 2] = F", Tlc::Errs)
        },
        &trace,
    );
    step_in_every_mode(
        dir.path(),
        Step {
            defs: r"F == [i \in SUBSET {1} |-> 0]",
            f: Some(("F", "f")),
            ..Step::new("LazyExceptPowerStored", r"[f EXCEPT ![m] = 2] = f", STEP)
        },
        &[],
    );
    steps_follow_tlc(
        dir.path(),
        &[
            // finite lazy unions preserve reducible-first SetCupValue order
            Step::new(
                "LazyFiniteUnion",
                r"n \notin ({m} \cup SUBSET {1})",
                Tlc::Errs,
            ),
            Step::new(
                "LazyFiniteUnionSwap",
                r"n \notin ((SUBSET {1}) \cup {m})",
                Tlc::Errs,
            ),
            Step::new(
                "LazyFiniteUnionMatched",
                r"v \in ((SUBSET {1}) \cup {1})",
                STEP,
            ),
            Step::new("LazyFiniteUnionSame", r"m \in ({m} \cup SUBSET {1})", STEP),
            Step {
                defs: "Id(s) == s",
                ..Step::new(
                    "LazyFiniteUnionNested",
                    r"n \notin Id({m} \cup SUBSET {1})",
                    Tlc::Errs,
                )
            },
            Step {
                defs: "Id(x) == x",
                ..Step::new(
                    "StaleSetRep",
                    r"n \notin (Id(SUBSET {1}) \cup {m})",
                    Tlc::Errs,
                )
            },
            // state variables preserve SubsetValue / lazy / interval representations
            Step {
                f: Some(("SUBSET {1}", "f")),
                ..Step::new("PackedPower", r"n \notin f", Tlc::Errs)
            },
            Step {
                f: Some(("{{}, {1}}", "f")),
                ..Step::new("ListedPower", r"n \notin f", STEP)
            },
            Step {
                f: Some(("({m} \\cup SUBSET {1})", "f")),
                ..Step::new("StoredCup", r"n \notin f", Tlc::Errs)
            },
            Step {
                f: Some(("1..2", "f")),
                ..Step::new(
                    "StoredInterval",
                    r"[[i \in f |-> 0] EXCEPT ![m] = 1] = [i \in f |-> 0]",
                    Tlc::Errs,
                )
            },
            // intersection and difference enforce TLC membership checks and lazy forms
            Step::new(
                "IntersectBoolError",
                r"n \notin ({TRUE} \cap {v})",
                Tlc::Errs,
            ),
            Step::new("SubsetSetDiff", r#"({v} \ {"a"}) = {v}"#, Tlc::Errs),
            Step::new(
                "LazyDiffEmpty",
                r"m \notin ((SUBSET {1}) \ {{}, {1}})",
                Tlc::Errs,
            ),
            Step::new(
                "LazyCapEmpty",
                r"m \notin ((SUBSET {1}) \cap (SUBSET {2}))",
                Tlc::Errs,
            ),
            Step::new(
                "FilterLazyPower",
                r"m \notin {q \in (SUBSET {1}) : TRUE}",
                Tlc::Errs,
            ),
            // listed membership follows written order and does not guess powersets from contents
            Step::new("MixedListedOrder", r#"v \in {v, "a"}"#, STEP),
            Step::new(
                "RuntimeSetBeforeOrder",
                r#"1 \in {1, IF v = 1 THEN "a" ELSE "b"}"#,
                STEP,
            ),
            Step::new("InitSubsetOrder", r"m \notin {{1}, {}}", STEP),
        ],
    );
}

/// A variant record of a sparse set tested against a listed set of records: TLC compares
/// `[b |-> 0]` with `[b |-> "x"]` and stops at the second state (exit 76), where records
/// whose fields all compare raise nothing (7 distinct states, 7 generated, depth 3). The
/// generator once reported a violation of `Inv` where TLC stops
#[test]
fn variant_record_membership_raises_only_where_fields_clash() {
    let dir = tempfile::tempdir().expect("temp dir");
    let module = |name: &str, b: &str| {
        let body = r"TypeOK == /\ msgs \subseteq ([a : 0..30] \cup [b : 0..30]) /\ Cardinality(msgs) <= 3
          /\ step \in 0..2
Init == msgs = {[a |-> 1]} /\ step = 0
Next == /\ step < 2 /\ step' = step + 1
        /\ \/ msgs' = msgs \cup {[a |-> step + 2]}
           \/ msgs' = msgs \cup {[b |-> step]}
Inv == msgs \subseteq Msg";
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, FiniteSets\nVARIABLES msgs, step\nMsg == [a : 1..30] \\cup [b : {b}]\n{body}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\nCHECK_DEADLOCK FALSE\n";
    let name = "VariantRecordClash";
    check_all_modes(
        dir.path(),
        name,
        &module(name, r#"{"x", "y"}"#),
        cfg,
        |at, code, v| {
            assert_eq!(code, Some(76), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert_eq!(v["error"]["invariant"], "Inv", "{at}: {v}");
            let trace = v["trace"].as_array().expect("a trace");
            assert_eq!(trace.len(), 2, "{at}: {v}");
            assert_eq!(
                trace[1]["tla"]["msgs"], "{[a |-> 1], [b |-> 0]}",
                "{at}: {v}"
            );
        },
    );
    let name = "VariantRecordFits";
    check_all_modes(
        dir.path(),
        name,
        &module(name, "0..30"),
        cfg,
        |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(counts(v), (7, 7, 3), "{at}: {v}");
        },
    );
}
#[test]
fn product_and_sequence_keys_use_their_runtime_kind() {
    let dir = tempfile::tempdir().expect("temp dir");
    declined_step(
        dir.path(),
        Step::new(
            "MembershipProductKeyRt",
            r"~([i \in {2, 3} |-> v] \in (Nat \X Nat))",
            STEP,
        ),
        UNBUILT,
        &[],
    );
    let case = Step::new(
        "MembershipProductMvKeyRt",
        r"~([i \in {m, 1} |-> v] \in (Nat \X Nat))",
        Tlc::Errs,
    );
    let (tla, cfg) = case.spec();
    let trace = [json!({"v":"0"}), json!({"v":"1"})];
    let want = audit::Answer::invariant_error(76, "Inv", (2, 2, 2), &trace);
    check_every_mode(dir.path(), case.name, &tla, &cfg, |at, code, v| {
        audit::assert_answer(at, code, v, &want)
    });
    declined_step(
        dir.path(),
        Step::new(
            "MembershipSeqKeyRt",
            r"~([i \in {2} |-> v] \in Seq(Nat))",
            Tlc::Errs,
        ),
        UNBUILT,
        &[json!({"v":"0"}), json!({"v":"1"})],
    );
}

#[test]
fn except_observes_the_selected_domain() {
    let dir = tempfile::tempdir().expect("temp dir");
    let case = Step::new(
        "ExceptIf",
        r"[[i \in IF v = 1 THEN 1..2 ELSE {1, 2} |-> i] EXCEPT ![m] = 3][1] = 1",
        STEP,
    );
    let (tla, cfg) = case.spec();
    check_every_mode(dir.path(), case.name, &tla, &cfg, |at, code, v| {
        audit::assert_answer(at, code, v, &audit::Answer::passed((2, 3, 2)))
    });
    let case = Step {
        f: Some(("<<>>", "f")),
        ..Step::new(
            "ExceptStateEmpty",
            r"DOMAIN [f EXCEPT ![m] = 3] = {}",
            Tlc::Errs,
        )
    };
    let (tla, cfg) = case.spec();
    let trace = [json!({"f":"<<>>","v":"0"}), json!({"f":"<<>>","v":"1"})];
    let error = audit::Answer::invariant_error(76, "Inv", (2, 2, 2), &trace);
    check_every_mode(dir.path(), case.name, &tla, &cfg, |at, code, v| {
        audit::assert_answer(at, code, v, &error)
    });
}

#[test]
fn membership_keeps_set_representation_and_comparison_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    declined_step(
        dir.path(),
        Step {
            f: Some(("{}", "SUBSET {1}")),
            ..Step::new("SavedPower", r"n \notin f", Tlc::Errs)
        },
        MIXED,
        &[json!({"f":"{}","v":"0"}), json!({"f":"{{}, {1}}","v":"1"})],
    );
    declined_step(
        dir.path(),
        Step {
            f: Some(("{{}, {1}}", "SUBSET {1}")),
            ..Step::new("MixedPowerState", r"n \notin f", Tlc::StopsUnsure)
        },
        MIXED,
        &[
            json!({"f":"{{}, {1}}","v":"0"}),
            json!({"f":"{{}, {1}}","v":"1"}),
        ],
    );
    declined_step(
        dir.path(),
        Step {
            f: Some(("((SUBSET {1}) \\ {{}, {1}})", "f")),
            ..Step::new("StoredDiff", r"m \notin f", Tlc::Errs)
        },
        MIXED,
        &[json!({"f":"{}","v":"0"}), json!({"f":"{}","v":"1"})],
    );
    declined_step(
        dir.path(),
        Step::new(
            "MixedIntervalCap",
            r#"v \notin ((1..2) \cap {"a"})"#,
            Tlc::Errs,
        ),
        Stop::SetOrder,
        &[json!({"v":"0"}), json!({"v":"1"})],
    );
    declined_step(
        dir.path(),
        Step::new(
            "SetDiffIncomparable",
            r#"n \notin ({1, "s"} \ {"s"})"#,
            Tlc::Errs,
        ),
        Stop::SetOrder,
        &[json!({"v":"0"}), json!({"v":"1"})],
    );
    declined_step(
        dir.path(),
        Step::new("CapOrder1", r#"1 \in ({1, "a"} \cap {1})"#, Tlc::Errs),
        Stop::SetOrder,
        &[json!({"v":"0"}), json!({"v":"1"})],
    );
    declined_step(
        dir.path(),
        Step::new("CapOrder2", r#"1 \in ({1} \cap {1, "a"})"#, STEP),
        Stop::SetOrder,
        &[],
    );
}

#[test]
fn lazy_except_uses_the_application_key() {
    let dir = tempfile::tempdir().expect("temp dir");
    let case = Step {
        defs: r"F == [i \in SUBSET {1} |-> v]",
        ..Step::new(
            "LazyExceptPowerApplied",
            r"[F EXCEPT ![m] = 2][{}] = v",
            Tlc::Errs,
        )
    };
    let (tla, cfg) = case.spec();
    let trace = [json!({"v":"0"}), json!({"v":"1"})];
    let want = audit::Answer::invariant_error(76, "Inv", (2, 2, 2), &trace);
    check_every_mode(dir.path(), case.name, &tla, &cfg, |at, code, v| {
        audit::assert_answer(at, code, v, &want)
    });
    let (spec, conf) = write_spec(dir.path(), case.name, &tla, &cfg);
    let (code, v) = crate::support::check(&spec, &conf, "auto", &[]);
    audit::assert_answer(case.name, code, &v, &want);
    step_in_every_mode(
        dir.path(),
        Step {
            defs: r"F == [i \in {1}, j \in {1} |-> v]",
            ..Step::new(
                "ExceptMultiApp",
                r"[F EXCEPT ![m] = 2][<<1, 1>>] = v",
                Tlc::Errs,
            )
        },
        &trace,
    );
}

#[test]
fn typed_membership_observes_receiver_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    declined_step(
        dir.path(),
        Step::new("TypedConstMembership", r#"t \in {t, "a"}"#, STEP),
        Stop::SetOrder,
        &[],
    );
    declined_step(
        dir.path(),
        Step::new("MixedTypedUnion", r#"t \in ({t, "a"} \cup {t})"#, STEP),
        Stop::SetOrder,
        &[],
    );
}

/// TLC searches a set it has just built, a literal or `Permutations` of a nonempty set,
/// member by member, asking each member whether it equals `x`, and a normalized one, such
/// as a constant definition's or a state's, by asking `x`. A function on `1..2` finds itself
/// unequal to a record, while the record stops TLC comparing it with the function, so TLC
/// passes the first (exit 0) and stops on the second (exit 76). The generator once took
/// every set as searched either way and stopped on all of them
#[test]
fn a_set_as_built_is_searched_member_by_member() {
    let dir = tempfile::tempdir().expect("temp dir");
    let holds = Tlc::Holds((2, 3, 2));
    let mut stored_rec = Step::new("PermStoredRec", r"f \notin Permutations(1..2)", holds);
    stored_rec.f = Some(("[a |-> 1]", "[a |-> 1]"));
    let mut def = Step::new("PermDefRec", r"[a |-> 1] \notin P", Tlc::Errs);
    def.defs = "P == Permutations(1..2)";
    let mut stored_set = Step::new("PermStoredSet", r"[a |-> 1] \notin f", Tlc::StopsUnsure);
    stored_set.f = Some(("Permutations(1..2)", "Permutations(1..2)"));
    declined_step(
        dir.path(),
        Step::new("PermRec", r"[a |-> 1] \notin Permutations(1..2)", holds),
        UNPLANNED,
        &[],
    );
    declined_step(dir.path(), stored_rec, UNPLANNED, &[]);
    declined_step(
        dir.path(),
        Step::new("LitTupRec", r"[a |-> 1] \notin {<<1, 2>>, <<2, 1>>}", holds),
        Stop::SetOrder,
        &[],
    );
    declined_step(
        dir.path(),
        Step::new("LitRecTup", r"<<1, 2>> \in {[a |-> 1]}", Tlc::Errs),
        Stop::SetOrder,
        &[json!({"v":"0"}), json!({"v":"1"})],
    );
    declined_step(
        dir.path(),
        Step::new("PermEmptyRec", r"[a |-> 1] \notin Permutations({})", holds),
        Stop::SetOrder,
        &[],
    );
    declined_step(
        dir.path(),
        def,
        UNPLANNED,
        &[json!({"v":"0"}), json!({"v":"1"})],
    );
    declined_step(
        dir.path(),
        stored_set,
        Stop::Generation("the module operator Permutations"),
        &[
            json!({"f":"{<<1, 2>>, <<2, 1>>}","v":"0"}),
            json!({"f":"{<<1, 2>>, <<2, 1>>}","v":"1"}),
        ],
    );
}

#[test]
fn assignment_enumeration_empty_interval_function_is_not_a_record() {
    let dir = tempfile::tempdir().unwrap();
    let tla = r"---- MODULE EmptyDomain ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == [i \in 2..1 |-> x] \notin [a: {0}]
====";
    declined(
        dir.path(),
        "EmptyDomain",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        EMPTY_INTERVAL,
        audit::Answer::invariant_error(75, "Inv", (1, 1, 1), &[json!({"x":"0"})]),
    );
}

#[test]
fn interval_product_domains_precede_ordered_range_checks() {
    let dir = tempfile::tempdir().unwrap();
    for (name, inv, exit) in [
        (
            "TupleDomains",
            r"/\ f \in [(1..2) \X (1..3) -> 2..5]
       /\ f \in [{2,1} \X (1..3) -> 2..5]
       /\ f \notin [(1..2) \X (2..1) -> BOOLEAN]
       /\ f \notin [(1..2) \X (1..3) -> 2..4]
       /\ f \notin [(1..2) \X (1..2) -> SUBSET {1}]",
            0,
        ),
        ("TupleRange", r"f \in [(1..2) \X (1..3) -> SUBSET {1}]", 75),
    ] {
        let tla = format!(
            r"---- MODULE {name} ----
EXTENDS Naturals
VARIABLE f
Init == f = [i \in 1..2, j \in 1..3 |-> i + j]
Next == UNCHANGED f
Inv == {inv}
===="
        );
        check_every_mode(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            |at, code, v| {
                assert_eq!(code, Some(exit), "{at}: {v}");
                if exit == 0 {
                    Answer::new(0, (1, 2, 1)).assert(at, code, v);
                    assert_eq!(v["result"], "ok", "{at}: {v}");
                } else {
                    assert_eq!(v["result"], "error", "{at}: {v}");
                    assert_eq!(v["error"]["invariant"], "Inv", "{at}: {v}");
                    let totals = crate::harness::closing(v);
                    for key in ["generated", "distinct", "depth", "queue"] {
                        assert_eq!(totals[key], 1, "{at}: {v}");
                    }
                    let trace = v["trace"].as_array().unwrap();
                    assert_eq!(trace.len(), 1);
                    assert_eq!(
                        trace[0]["vars"]["f"],
                        json!([
                            [[1, 1], 2],
                            [[1, 2], 3],
                            [[1, 3], 4],
                            [[2, 1], 3],
                            [[2, 2], 4],
                            [[2, 3], 5]
                        ])
                    );
                }
            },
        );
    }
}

#[test]
fn btree_checks_all_invariants_on_the_jit() {
    let root = crate::harness::repo().join("corpus/examples/specifications");
    if !root.is_dir() {
        eprintln!("skipped: no corpus/examples checkout");
        return;
    }
    let path = root.join("btree/MCbtree");
    let (code, v) = crate::support::check(
        &path.with_extension("tla"),
        &path.with_extension("cfg"),
        "jit",
        &["--threads".into(), "4".into()],
    );
    Answer::new(0, (374_727, 2_820_091, 38)).assert("MCbtree", code, &v);
    assert_eq!(v["result"], "ok");
    assert_eq!(v["stats"]["init_generated"], 1);
    assert_eq!(v["cpu_backend"], "jit");
}
