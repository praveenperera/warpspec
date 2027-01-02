//! Tier 0's values against TLC's (TLC 2026.11.28). A LET value or an action argument kept for
//! one successor was once read by an `ENABLED` nested in the same action, which TLC
//! evaluates afresh, so a deadlock went unreported. `TLCEval` once kept an interval lazy,
//! a state listed an interval TLC keeps as written, and a cold check passed on the compiled
//! tier a spec whose evaluation error tier 0 had found. The generator once raised TLC's
//! evaluation error testing `\subseteq` on an interval past the set bound, which TLC walks
//! member by member. Tier 0 once took the first true arm of a disjunct inside ENABLED once
//! every variable was assigned, evaluated an application's argument before the constructor's
//! domain, and dropped TLC's totals for a non-Boolean invariant on an initial state. It
//! walked a union's sides one after the other for `CHOOSE` and the quantifiers, which TLC
//! walk normalized, built `\cap`, `\` and `{x \in S : P}` of a union with its repeats,
//! failed `x \subseteq S` where TLC assigns `x`, listed a function set for a quantifier past
//! `-maxSetSize`, and dropped TLC's totals for a non-Boolean CONSTRAINT on an initial state

use serde_json::{Value, json};

use crate::evaluation_order::{Decline, assert_declined, forces_compiled};
use crate::gen_error_class::{self, Answer, assert_every_run_declined};
use crate::harness::AUTO_COLD;
use crate::support::{
    Expect, Tlc, arg, assert_every_run, assert_report, assert_tlc, check_fixture_with,
};

/// No compiled search evaluates an argument that prints again at each use
const PRINTING_ARGUMENT: Decline = Decline::Generation(
    "unsupported effect: an argument with effects, which TLC evaluates at each use",
);
/// No compiled search reads the level
const LEVEL: Decline = Decline::Generation(r#"unsupported effect: the named TLC register "level""#);

/// Checks the fixture `module` on tier 0 and the default backend, cold and after a compiled
/// run, asserting each gives `want`, and on every compiled search asked for by name, whose exit
/// code and report go to `compiled`
fn check_tier0_only(module: &str, want: &Tlc, compiled: impl Fn(&str, Option<i32>, &Value)) {
    let dir = tempfile::tempdir().expect("a spill directory");
    let spill = dir.path().join("spill");
    let spilled = ["--compact", "1024", "--spill", arg(&spill)];
    let runs = crate::harness::active_rows(
        [
            ("interp", &[][..]),
            (AUTO_COLD, &[]),
            ("jit", &[]),
            ("jit", &["--compact", "1024"]),
            ("jit", &spilled),
            ("rustc", &[]),
            ("auto", &[]),
        ],
        |row| row.0,
    );
    for (backend, flags) in runs {
        let args: Vec<String> = ["--cpu-backend", backend]
            .iter()
            .chain(flags)
            .map(|s| s.to_string())
            .collect();
        let (code, v) = check_fixture_with(module, &args);
        let at = format!("{module} on {backend} {flags:?}");
        if forces_compiled(backend) {
            compiled(&at, code, &v);
        } else {
            assert_report(&at, code, v, want);
        }
    }
}

/// Asserts a compiled search declined for `why` with no part of an answer, a simulation's
/// included
fn assert_compiled_declined(at: &str, code: Option<i32>, v: &Value, why: Decline) {
    assert_declined(at, code, v, why);
    assert!(v["simulation"].is_null(), "{at}: simulation: {v}");
}

/// Asserts the fixture `module` gives `want` on tier 0 and the default backend, while every
/// compiled search asked for by name declines for `why`
fn assert_tier0_only(module: &str, why: Decline, want: &Tlc) {
    check_tier0_only(module, want, |at, code, v| {
        assert_compiled_declined(at, code, v, why);
    });
}

/// Asserts the fixture `module` gives `want` on tier 0 and the default backend, while a
/// compiled search asked for by name stops before it answers, as it would have to list the
/// `size` members of an interval
fn assert_interval_too_large(module: &str, size: u64, want: &Tlc) {
    check_tier0_only(module, want, |at, code, v| {
        assert_eq!(code, Some(1), "{at}: {v}");
        assert_eq!(v["result"], "stopped", "{at}: {v}");
        assert_eq!(v["error"]["kind"], "capacity", "{at}: {v}");
        let message = format!("an interval of {size} is too large");
        assert_eq!(v["error"]["message"], message, "{at}: {v}");
        assert_eq!(v["prints"], json!([]), "{at}: {v}");
        for part in ["stats", "violation", "trace", "lasso_trace", "simulation"] {
            assert!(v[part].is_null(), "{at}: {part}: {v}");
        }
    });
}

#[test]
fn a_nested_enabled_never_reads_a_value_kept_for_its_enclosing_successor() {
    // Test(x') reads its own witness's x', so the ENABLED fails and x = 0 deadlocks
    let deadlock = [json!({ "x": 0 })];
    for module in [
        "NestedEnabledArg",
        "NestedEnabledLet",
        "NestedEnabledLetDirect",
        "NestedEnabledLetPartial",
        "NestedEnabledParamThunk",
        "NestedEnabledPartial",
    ] {
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Deadlock(&deadlock)));
    }
    // an argument the ENABLED reads twice is evaluated once there, printing once
    assert_tier0_only(
        "NestedEnabledReuse",
        PRINTING_ARGUMENT,
        &Tlc::Passed((1, 2, 1)),
    );
    for backend in ["interp", "auto"] {
        let v = assert_tlc("NestedEnabledReuse", backend, &Tlc::Passed((1, 2, 1)));
        assert_eq!(v["prints"], json!(["<<\"p\", 1>>"]), "{backend}: {v}");
    }
}

#[test]
fn tlc_eval_lists_an_interval_and_a_state_keeps_one_as_written() {
    // TLCEval(1..2) is the set {1, 2}, so x = 0 fails Inv. A compiled search asked
    // for by name declines ToString, whose text comes from a value's Java class
    let init = [json!({ "x": 0 })];
    assert_every_run_declined(
        "ForceInterval",
        &[],
        gen_error_class::Decline::ToString,
        Tlc::Violated("Inv", &init),
        &Answer::initial(12, &["x = 0"]),
    );
    // TLC shows x = 1..2 as written, and IntervalTrace's two states as intervals.
    for backend in ["interp", AUTO_COLD, "auto"] {
        let (code, v) = crate::support::check_fixture("KeepInterval", backend);
        Answer::initial(12, &["x = 1..2"]).assert(
            &format!("KeepInterval under {backend}"),
            code,
            &v,
        );
    }
    let trace = [json!({"x": "1..2"}), json!({"x": "1..3"})];
    let answer = crate::evaluation_order::Answer::violated("Inv", (2, 2, 2), &trace);
    for backend in ["interp", AUTO_COLD, "auto", "jit"] {
        let (code, v) = crate::support::check_fixture("IntervalTrace", backend);
        crate::evaluation_order::assert_answer(
            &format!("IntervalTrace under {backend}"),
            code,
            &v,
            &answer,
        );
    }
}

#[test]
fn a_cold_check_never_passes_a_spec_whose_evaluation_error_tier0_found() {
    // `0 \notin {1, TRUE}` is TLC's error (exit 75), as TLC compares 0 with 1 and then TRUE,
    // which tier 0 and the compiled tier both raise
    let v = assert_tlc("TypedSetTail", "interp", &Tlc::Evaluation);
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    let v = assert_tlc("TypedSetTail", AUTO_COLD, &Tlc::Evaluation);
    assert_eq!(v["trace"][0]["vars"]["x"], 0, "{v}");
    // TLC's IsFiniteSet answers for the set enumeration {x, s} without sorting it, and so
    // does tier 0, which holds it unsorted: Inv fails on the initial state on both backends
    let init = [json!({ "x": 0, "s": "a" })];
    for backend in ["interp", AUTO_COLD] {
        assert_tlc("FiniteUnsorted", backend, &Tlc::Violated("Inv", &init));
    }
    // Tier 0 keeps the intersection of two SUBSETs lazy for IsFiniteSet as TLC does, so
    // FiniteDisagrees now matches TLC's exit 12 violation on the second state
    let step = [json!({ "x": 0, "s": "a" }), json!({ "x": 1, "s": "a" })];
    for backend in ["interp", AUTO_COLD] {
        assert_tlc("FiniteDisagrees", backend, &Tlc::Violated("Inv", &step));
    }
    // Tier 0 stops as unsettled (Stop::MaybeEval) when listing an intersection over a lazy
    // filter whose predicate fails: a cold check stops on the dispute, with no verdict,
    // trace or lasso trace, rather than take a compiled answer
    for backend in ["interp", AUTO_COLD] {
        let v = assert_tlc("FilterCapUnsettled", backend, &Tlc::Stopped("runner"));
        assert_eq!(v["error"]["reason"], "unsettled", "{backend}: {v}");
        assert!(v["violation"].is_null(), "{backend}: {v}");
        assert!(
            v["trace"].is_null(),
            "{backend}: rejected trace leaked: {v}"
        );
        assert!(v["lasso_trace"].is_null(), "{backend}: {v}");
    }
    // ToString of a set TLC cannot list is TLC's error, which both tiers raise
    for backend in ["interp", AUTO_COLD] {
        assert_tlc("TlcEvalUnlisted", backend, &Tlc::Evaluation);
    }
}

#[test]
fn enabled_level_singleton_range_set_limits_and_warm_parity_match_tlc() {
    let init = [json!({ "x": 0 })];
    let step = [json!({ "x": 0 }), json!({ "x": 1 })];
    // ENABLED primed level reads the current state's level; ordinary Next reads level + 1
    assert_tier0_only("EnabledPrimedLevel", LEVEL, &Tlc::Violated("Inv", &init));
    assert_tier0_only("EnabledNestedLevel", LEVEL, &Tlc::Passed((1, 2, 1)));
    assert_tier0_only("NextPrimedLevel", LEVEL, &Tlc::Violated("Inv", &step));
    // [Nat -> {1}] is finite with cardinality 1, which every backend and storage mode counts,
    // though a compiled search holds no such set as a value
    assert_tier0_only(
        "FiniteSingletonRange",
        Decline::InfiniteSet,
        &Tlc::Violated("Inv", &init),
    );
    assert_every_run(
        "FiniteSingletonRangeCard",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
    // TLC's default 1,000,000 set construction bound holds everywhere but in a compiled search,
    // which stops at the first long interval it would list, and its mixed-kind union error in
    // every one
    assert_interval_too_large("UnionLimitOutput", 500_001, &Tlc::Evaluation);
    assert_interval_too_large("UnionLeftLarge", 4_000_000, &Tlc::Evaluation);
    assert_every_run(
        "IntervalCardOverLimit",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
    assert_every_run("UnionMixedHit", &[], &Expect::everywhere(Tlc::Evaluation));
    // `[{} -> Nat \ Nat]` holds one function whatever its codomain, which tier 0 sees without
    // asking whether `Nat \ Nat` is finite, as TLC does
    assert_tier0_only(
        "FinitenessUnknownEmpty",
        Decline::InfiniteSet,
        &Tlc::Passed((1, 2, 1)),
    );
    // TLC counts `{} \X 7` and `[a : {}, b : 7]` at their empty first part, as the generator
    // now does too
    for module in [
        "FuncSetBadRange",
        "SeqInBadBase",
        "ProductBadSide",
        "RecordBadField",
    ] {
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Passed((1, 2, 1))));
    }
    // empty set operations visit the empty operand before rejecting a non-set operand, as TLC does
    for module in [
        "SetCompareSub",
        "SetCompareDiff",
        "SetCompareCap",
        "SetCompareIvSub",
    ] {
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Passed((1, 2, 1))));
    }
    // warm and cold auto agree with TLC on ToString(1..3) and CHOOSE over strings
    assert_tier0_only(
        "ToStringInterval",
        Decline::Generation("unsupported feature: the operator ToString"),
        &Tlc::Passed((1, 2, 1)),
    );
    assert_every_run(
        "StringBoundInFunc",
        &[],
        &Expect::everywhere(Tlc::Violated("Inv", &init)),
    );
}

#[test]
fn an_interval_past_the_set_bound_is_walked_never_a_false_error() {
    // TLC walks (1..1000001) and (0..2147483647) member by member with no ValueVec, so
    // both pass with 1 distinct, 2 generated, depth 1. A compiled search would list them
    for (module, size) in [("LargeSubset", 1_000_001), ("SubsetDeadline", 1 << 31)] {
        assert_interval_too_large(module, size, &Tlc::Passed((1, 2, 1)));
    }
}

#[test]
fn let_aliases_assign_variables_identically_across_every_cpu_run() {
    // LET aliases in Next, Init, ENABLED, chained LETs, operator-shadowed LETs, membership
    // assignments, UNCHANGED, and LHS LET wrappers match TLC on every backend and storage mode
    let step = [json!({ "x": 0 }), json!({ "x": 1 })];
    for module in [
        "LetAssign",
        "LetInitAssign",
        "LetChainedAssign",
        "LetLhsAssign",
    ] {
        assert_every_run(
            module,
            &[],
            &Expect::everywhere(Tlc::Violated("Inv", &step)),
        );
    }
    assert_every_run(
        "EnabledLet",
        &[],
        &Expect::everywhere(Tlc::Passed((2, 3, 2))),
    );
    let shadow = [json!({ "x": 0, "y": 0 }), json!({ "x": 1, "y": 2 })];
    assert_every_run(
        "LetArgShadow",
        &[],
        &Expect::everywhere(Tlc::Violated("Inv", &shadow)),
    );
    let in_step = [json!({ "x": 0 }), json!({ "x": 2 })];
    assert_every_run(
        "LetInAssign",
        &[],
        &Expect::everywhere(Tlc::Violated("Inv", &in_step)),
    );
    assert_every_run(
        "LetUnchangedAssign",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 3, 1))),
    );
    assert_every_run(
        "LetLhsUnchanged",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
}

#[test]
fn enabled_walks_each_disjunct_once_every_variable_is_assigned() {
    // TLC's ENABLED has no allAssigned shortcut: once FALSE rejects the first arm's witness
    // it tries the second arm and raises its Assert (exit 75), and a first arm that is a
    // witness never reaches it, so x = 0 violates Inv
    assert_every_run("EnabledLaterArm", &[], &Expect::everywhere(Tlc::Evaluation));
    let init = [json!({ "x": 0 })];
    assert_every_run(
        "EnabledFirstArm",
        &[],
        &Expect::everywhere(Tlc::Violated("Inv", &init)),
    );
}

#[test]
fn a_function_constructor_builds_its_domain_before_its_argument() {
    // TLC builds `[i \in D |-> e]` before it evaluates the argument, so D's Assert (exit
    // 14) comes before `1 \div x` divides by zero, written in place or named, in a value or
    // applied as an action
    let init = [json!({ "x": 0 })];
    let domain_first = Tlc::Successor(14, "assert", &init);
    for module in [
        "ApplyNextDomainFirst",
        "ApplyNextDomainFirstNamed",
        "ApplyActionDomainFirst",
        "ApplyActionDomainFirstNamed",
    ] {
        assert_every_run(module, &[], &Expect::everywhere(domain_first));
    }
}

#[test]
fn a_non_boolean_invariant_on_an_initial_state_keeps_tlcs_totals() {
    // TLC stops at x = 0, the first of Init's three states, with 1 generated, 1 distinct
    // and 1 on the queue at depth 1; the generator refuses the invariant
    for backend in ["interp", "auto"] {
        let v = assert_tlc("InitSourceCount", backend, &Tlc::Evaluation);
        let bfs = &v["stopped_bfs"];
        let totals = ["generated", "distinct", "queue", "depth"].map(|k| bfs[k].clone());
        assert_eq!(
            totals,
            [json!(1), json!(1), json!(1), json!(1)],
            "{backend}: {v}"
        );
    }
}

#[test]
fn choose_and_quantifiers_walk_a_union_normalized() {
    // TLC's CHOOSE, \E, \A and {e : x \in S} walk `(SUBSET {2}) \cup (SUBSET {1})` sorted
    // and without the repeated {}, so CHOOSE takes {1}, the witness {1} comes first and Next
    // generates 10 states, where walking the sides in turn takes {2} and generates 13
    let chosen = [json!({ "x": [1] })];
    assert_every_run(
        "ChooseUnion",
        &[],
        &Expect::everywhere(Tlc::Violated("Inv", &chosen)),
    );
    let trace = [json!({ "x": [] }), json!({ "x": [1] })];
    assert_every_run(
        "QuantUnionTrace",
        &[],
        &Expect::everywhere(Tlc::Violated("Inv", &trace)),
    );
    assert_every_run(
        "QuantUnion",
        &[],
        &Expect::everywhere(Tlc::Passed((3, 10, 2))),
    );
    // the witness {1} divides by zero (TLC's exit 255) before {2} would pass
    let init = [json!({ "x": 0 })];
    for backend in ["interp", "auto"] {
        assert_tlc(
            "WitnessOrder",
            backend,
            &Tlc::Successor(255, "next_evaluation", &init),
        );
    }
    // `x' \in S` walks the sides in turn, {} twice, as TLC's elements() does: 13 generated
    for backend in ["interp", "auto"] {
        assert_tlc("NextInUnion", backend, &Tlc::Passed((3, 13, 2)));
    }
    // \cap, \ and {x \in S : P} of the union hold {} once, so each has 3 members
    assert_every_run(
        "UnionSetOps",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
}

#[test]
fn an_unassigned_subseteq_assigns_each_subset() {
    // TLC assigns x each subset of {1, 2} for `x \subseteq {1, 2}` in Init, Next and
    // ENABLED, as for `x \in SUBSET {1, 2}`
    let cases: &[(&str, (u64, u64, u64))] = &[
        ("InitSubset", (4, 8, 1)),
        ("NextSubset", (4, 17, 2)),
        ("EnabledSubset", (1, 2, 1)),
    ];
    for &(module, counts) in cases {
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Passed(counts)));
    }
}

#[test]
fn a_quantifier_over_a_function_set_past_the_set_bound_is_tlcs_error() {
    // `\E f \in [1..20 -> BOOLEAN]` lists 2^20 functions, past TLC's default bound of
    // 1,000,000 (exit 75, x = 0 traced), which the compiled tier raises too
    let v = assert_tlc("QuantSetCapLarge", "interp", &Tlc::Evaluation);
    assert_eq!(v["trace"][0]["vars"]["x"], 0, "{v}");
    let bfs = &v["stopped_bfs"];
    let totals = ["generated", "distinct", "queue", "depth"].map(|k| bfs[k].clone());
    assert_eq!(totals, [json!(1), json!(1), json!(1), json!(1)], "{v}");
    assert_every_run(
        "QuantSetCapLarge",
        &[],
        &Expect::everywhere(Tlc::Evaluation),
    );
}

#[test]
fn a_non_boolean_constraint_on_an_initial_state_keeps_tlcs_totals() {
    // TLC stops at x = 1, the first of Init's three states, with 1 generated, 0 distinct
    // and 0 on the queue.
    for backend in ["interp", AUTO_COLD, "auto", "jit"] {
        let v = assert_tlc("ConstraintNonBoolCounts", backend, &Tlc::InitEvaluation);
        let bfs = crate::harness::continued_stop(&v);
        let totals = ["generated", "distinct", "queue", "depth"].map(|k| bfs[k].as_u64());
        assert_eq!(
            totals,
            [Some(1), Some(0), Some(0), Some(1)],
            "{backend}: {v}"
        );
        let trace = v["trace"].as_array().expect("initial-state trace");
        assert_eq!(trace.len(), 1, "{backend}: {v}");
        assert_eq!(trace[0]["vars"], json!({"x": 1}), "{backend}: {v}");
    }
}

/// TLC's `UserValue.compareTo` orders `Nat < Int` (and `Nat /= Int`), so normalizing
/// `{{Nat}, {Int}}` inside `CHOOSE` succeeds without enumerating `Nat` or `Int` (TLC: exit 0,
/// 1 distinct, 2 generated, depth 1)
#[test]
fn choose_over_nat_and_int_sets_matches_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, cfg) = crate::support::write_spec(
        dir.path(),
        "NatIntChoose",
        "---- MODULE NatIntChoose ----\nEXTENDS Integers\nVARIABLE x\nInit == x = TRUE\nNext == UNCHANGED x\nInv == \\A i \\in CHOOSE j \\in {{Nat}, {Int}} : \\E k \\in j : -1 \\in k : -4 \\in i\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for b in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        let (code, v) = crate::support::check(&spec, &cfg, b, &[]);
        assert_eq!(code, Some(0), "NatIntChoose on {b}: {v}");
        assert_eq!(
            crate::harness::counts(&v),
            (1, 2, 1),
            "NatIntChoose on {b}: {v}"
        );
    }

    let (neq_spec, neq_cfg) = crate::support::write_spec(
        dir.path(),
        "NatNeqInt",
        "---- MODULE NatNeqInt ----\nEXTENDS Integers\nVARIABLE x\nInit == x = TRUE\nNext == UNCHANGED x\nInv == Nat /= Int /\\ Int /= Nat\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for b in [AUTO_COLD, "interp"] {
        let (code, v) = crate::support::check(&neq_spec, &neq_cfg, b, &[]);
        assert_eq!(code, Some(0), "NatNeqInt on {b}: {v}");
        assert_eq!(
            crate::harness::counts(&v),
            (1, 2, 1),
            "NatNeqInt on {b}: {v}"
        );
    }
}

/// TLC keeps `UNION S` lazy (`UnionValue`) unless `S` is a `SetEnumValue` of `SetEnumValue`s:
/// membership in a record set holding `UNION { [0..3 -> Int \cup {NULL}] }` (as in Disruptor's
/// `RingBuffer.tla`) succeeds without enumerating `Int`, while forcing an unlisted `UNION`
/// (`Cardinality(UNION { Int })`, `1 \in UNION { 1 }`, `IsFiniteSet(UNION { 1 })`) raises TLC's
/// exit 75 evaluation error (confirmed with TLC 2026.11.28)
#[test]
fn lazy_union_over_infinite_function_sets_and_refusals_match_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let ring = "---- MODULE LazyUnionRingBuffer ----\n\
         EXTENDS Integers\n\
         CONSTANTS NULL, Readers, Writers\n\
         VARIABLE ringbuffer\n\
         Init == ringbuffer = [\n\
             slots |-> [i \\in 0..3 |-> NULL],\n\
             readers |-> [i \\in 0..3 |-> {}],\n\
             writers |-> [i \\in 0..3 |-> {}]\n\
         ]\n\
         Next == ringbuffer' = [ringbuffer EXCEPT !.slots[0] = IF @ = NULL THEN 1 ELSE NULL]\n\
         TypeOk == ringbuffer \\in [\n\
             slots: UNION { [0..3 -> Int \\cup {NULL}] },\n\
             readers: UNION { [0..3 -> SUBSET Readers] },\n\
             writers: UNION { [0..3 -> SUBSET Writers] }\n\
         ]\n\
         ====\n";
    let ring_config = "INIT Init\nNEXT Next\nCONSTANTS NULL = NULL\nReaders = {r1, r2}\nWriters = {w1}\nINVARIANT TypeOk\nCHECK_DEADLOCK FALSE\n";
    let (ring_spec, ring_cfg) =
        crate::support::write_spec(dir.path(), "LazyUnionRingBuffer", ring, ring_config);
    let (stray_spec, stray_cfg) = crate::support::write_spec(
        dir.path(),
        "RingBufferStray",
        &ring.replace("LazyUnionRingBuffer", "RingBufferStray").replace(
            "Next == ringbuffer' = [ringbuffer EXCEPT !.slots[0] = IF @ = NULL THEN 1 ELSE NULL]",
            r"Next == \E i \in 0..3, r \in Readers \cup Writers : ringbuffer' = [ringbuffer EXCEPT !.readers[i] = @ \cup {r}]",
        ),
        ring_config,
    );
    for b in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        let (code, v) = crate::support::check(&ring_spec, &ring_cfg, b, &[]);
        assert_eq!(code, Some(0), "LazyUnionRingBuffer on {b}: {v}");
        assert_eq!(
            crate::harness::counts(&v),
            (2, 3, 2),
            "LazyUnionRingBuffer on {b}: {v}"
        );
        let (code, v) = crate::support::check(&stray_spec, &stray_cfg, b, &[]);
        assert_eq!(code, Some(12), "RingBufferStray on {b}: {v}");
        assert_eq!(
            v["violation"]["property"], "TypeOk",
            "RingBufferStray on {b}: {v}"
        );
        assert_eq!(
            crate::harness::counts(&v),
            (10, 10, 2),
            "RingBufferStray on {b}: {v}"
        );
    }

    for (name, inv_expr) in [
        ("UnionCardInt", "Cardinality(UNION { Int }) = 0"),
        ("UnionMemNonSet", "1 \\in UNION { 1 }"),
        ("UnionFinNonSet", "IsFiniteSet(UNION { 1 })"),
        ("UnionScalarMem", "1 \\in UNION 1"),
        ("UnionCombineIncomp", "<<UNION { {1}, {\"a\"} }>> # <<>>"),
    ] {
        let (spec, cfg) = crate::support::write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\n\
                 EXTENDS Integers, FiniteSets\n\
                 VARIABLE x\n\
                 Init == x = 0\n\
                 Next == UNCHANGED x\n\
                 Inv == {inv_expr}\n\
                 ====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        for b in [AUTO_COLD, "interp"] {
            let (code, v) = crate::support::check(&spec, &cfg, b, &[]);
            assert_eq!(code, Some(75), "{name} on {b}: {v}");
        }
    }

    // `~IsFiniteSet(UNION {Nat})` and unused `<<UNION {{}, Nat}>> # <<>>` pass in TLC (exit 0),
    // while `~IsFiniteSet(UNION {{}, Nat})` exits 75 when `UnionValue.isFinite()` normalizes
    // `{{}, Nat}`. A compiled search holds no infinite set as a value, so it declines all three
    for (name, inv_expr, want_exit, compiles) in [
        (
            "UnionOfEmptyAndMixedDomains",
            r"[UNION {1..0} -> Int] = {<<>>} /\ 1 \in UNION ({Int} \cup SUBSET {1})",
            0,
            true,
        ),
        (
            "UnionFinSingletonNat",
            "x = 0 /\\ ~IsFiniteSet(UNION {Nat})",
            0,
            false,
        ),
        (
            "UnionFinMixedEmptyNat",
            "x = 0 /\\ ~IsFiniteSet(UNION {{}, Nat})",
            75,
            false,
        ),
        (
            "UnionUnusedMixedEmptyNat",
            "x = 0 /\\ <<UNION {{}, Nat}>> # <<>>",
            0,
            false,
        ),
    ] {
        let (spec, cfg) = crate::support::write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\n\
                 EXTENDS Integers, FiniteSets\n\
                 VARIABLE x\n\
                 Init == x = 0\n\
                 Next == x' = x\n\
                 Inv == {inv_expr}\n\
                 ====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        for b in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
            let (code, v) = crate::support::check(&spec, &cfg, b, &[]);
            if !compiles && forces_compiled(b) {
                assert_compiled_declined(&format!("{name} on {b}"), code, &v, Decline::InfiniteSet);
                continue;
            }
            assert_eq!(code, Some(want_exit), "{name} on {b}: {v}");
            if want_exit == 0 {
                assert_eq!(crate::harness::counts(&v), (1, 2, 1), "{name} on {b}: {v}");
            }
        }
    }

    // `UNION (IF x = 0 THEN {{1}, {"a"}} ELSE {{1}, {"a"}})` (and the different-sized variant
    // `{{1}, {"a", "b"}}` where outer sets compare by length) have unknown static representation
    // in compiled staging and exit 75 in TLC (mixed-kind equality during eager `UnionValue.union`);
    // compiled backends must refuse cleanly (exit 1, kind "generation") rather than pass
    for (name, inv_expr) in [
        (
            "UnionUnknownIfMixed",
            "x = 0 /\\ <<UNION (IF x = 0 THEN {{1}, {\"a\"}} ELSE {{1}, {\"a\"}})>> # <<>>",
        ),
        (
            "UnionUnknownIfInnerMixed",
            "x = 0 /\\ <<UNION (IF x = 0 THEN {{1}, {\"a\", \"b\"}} ELSE {{1}, {\"a\", \"b\"}})>> # <<>>",
        ),
    ] {
        let (if_spec, if_cfg) = crate::support::write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\n\
                 EXTENDS Integers\n\
                 VARIABLE x\n\
                 Init == x = 0\n\
                 Next == x' = x\n\
                 Inv == {inv_expr}\n\
                 ====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        for b in [AUTO_COLD, "interp"] {
            let (code, v) = crate::support::check(&if_spec, &if_cfg, b, &[]);
            assert_eq!(code, Some(75), "{name} on {b}: {v}");
        }
        for b in crate::harness::active_backends(&["jit", "rustc"]) {
            let (code, v) = crate::support::check(&if_spec, &if_cfg, b, &[]);
            assert_eq!(code, Some(1), "{name} on {b}: {v}");
            assert_eq!(v["error"]["kind"], "generation", "{name} on {b}: {v}");
        }
    }
}
