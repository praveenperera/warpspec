//! How TLC holds a set a state variable stores: a `SubsetValue`, an interval or a lazy union
//! stays as the action built it, where a filter is listed once TLC fingerprints the state.
//! The generator once found this by walking the spec's text apart from the staging, which
//! missed a write through a LET operator and read the initial value in place of the stored
//! one (a false pass), took an equality in an invariant for a write and lost a set field in
//! a sparse membership (a false violation), and kept a stored filter lazy (a false error)

use std::path::Path;

use serde_json::{Value, json};

use crate::evaluation_order::{
    Answer, Decline, assert_answer, assert_declined, check_all_modes_declined,
};
use crate::gen_error_class::{check_every_mode, forced_run};
use crate::harness::{AUTO_COLD, counts};
use crate::membership::MIXED;
use crate::support::{
    BACKENDS, between, check, check_all_modes, modes, stopped_counts, tier0_on, tlc, write_module,
};

/// The cfg every case here is checked with
const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANTS\n m = m\n n = n\n t = A_t\n";

/// A module over `VARIABLES v, f` with `CONSTANTS m, n, t` and `body` defining Init, Next
/// and Inv
fn module(name: &str, body: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC, FiniteSets\nCONSTANTS m, n, t\nVARIABLES v, f\n{body}\n====\n"
    )
}

/// An EXCEPT whose key's test depends on how TLC holds the function's domain
const UNBUILT: Decline = Decline::Runner("unsupported construct in compiled model");

/// Asserts every backend and storage mode gives TLC's `want`
fn answered(dir: &Path, name: &str, tla: &str, want: Answer) {
    check_every_mode(dir, name, tla, CFG, |at, code, v| {
        assert_answer(at, code, v, &want);
    });
}

/// A stored set whose empty value does not show the parts TLC may keep it by
const LOST_PARTS: Decline =
    Decline::Identity("membership in a set TLC may keep by parts an empty set does not show");

/// Asserts `v` reports no error with TLC's `(distinct, generated, depth)`
fn holds(at: &str, code: Option<i32>, v: &Value, want: (u64, u64, u64)) {
    assert_eq!(code, Some(0), "{at}: {v}");
    assert_eq!(v["result"], "ok", "{at}: {v}");
    assert_eq!(counts(v), want, "{at}: {v}");
}

/// TLC 2.19: `Inv is violated` at the second state, `f = {{2}}`, with 2 states generated
/// and 2 distinct. A local operator's `p' = e` sets `f`, which the generator once missed,
/// reading `f` as the cached initial `{{}, {1}}` and passing
#[test]
fn a_write_through_a_local_operator_is_read_back() {
    let dir = tempfile::tempdir().expect("temp dir");
    let body = r"Init == v = 0 /\ f = ((SUBSET {1}) \cap (SUBSET {1}))
Next == v < 1 /\ v' = 1 /\ (LET Put(p, e) == p' = e IN Put(f, {{2}}))
Inv == IF v = 0 THEN TRUE ELSE {1} \in f";
    let name = "LocalSetterStale";
    let trace = [
        json!({"v": "0", "f": "{{}, {1}}"}),
        json!({"v": "1", "f": "{{2}}"}),
    ];
    let want = Answer::violated("Inv", (2, 2, 2), &trace);
    answered(dir.path(), name, &module(name, body), want);
}

/// TLC 2.19: no error, 2 distinct states, 2 generated, depth 2. `t.payload = cur` in the
/// invariant writes nothing, so `cur` stays a listed set and its record fits the sparse set
/// of records; the generator once took it for a write, tagged `cur` and found no record
#[test]
fn a_comparison_is_no_write_and_a_set_field_fits_a_sparse_set() {
    let dir = tempfile::tempdir().expect("temp dir");
    let name = "SparseRecordMember";
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, FiniteSets\nVARIABLES v, cur, tags\n{}\n====\n",
        r"TypeOK == /\ v \in 0..1
          /\ cur \subseteq 1..13
          /\ tags \subseteq [payload : SUBSET (1..13)]
          /\ Cardinality(tags) <= 1
Init == v = 0 /\ cur = {2} /\ tags = {}
Next == v = 0 /\ v' = 1 /\ UNCHANGED cur /\ tags' = {[payload |-> cur]}
Inv == ([payload |-> cur] \in tags) = (\E t \in tags : t.payload = cur)"
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK Inv\nCHECK_DEADLOCK FALSE\n";
    check_all_modes(dir.path(), name, &tla, cfg, |at, code, v| {
        holds(at, code, v, (2, 2, 2));
    });
}

/// TLC 2.19: no error, 2 distinct states, 2 generated, depth 2. TLC lists a stored filter
/// when it fingerprints the state (`SetPredValue.convertAndCache`), so `m \notin f` tests
/// the listed subsets rather than `m \in SUBSET {1}`, which the generator once raised
#[test]
fn a_stored_filter_is_listed() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        (
            "StoredFilterLazy",
            r"Init == v = 0 /\ f = {i \in SUBSET {1} : TRUE}
Next == v < 1 /\ v' = 1 /\ f' = f
Inv == IF v = 0 THEN TRUE ELSE m \notin f",
        ),
        (
            "StoredFilterBeforeAfter",
            r"Init == v = 0 /\ f = {i \in SUBSET {1} : TRUE}
Next == v < 1 /\ v' = 1 /\ f' = f
Inv == IF v = 0 THEN TRUE ELSE ({1} \in f) /\ m \notin f",
        ),
    ];
    for (name, body) in cases {
        check_every_mode(dir.path(), name, &module(name, body), CFG, |at, code, v| {
            assert_answer(at, code, v, &Answer::passed((2, 2, 2)));
        });
    }
}

/// TLC 2.19: `Inv is violated` at the second state, `f = {{2}}`, with 2 states generated
/// and 2 distinct. A cfg override (`Alias <- Update`) changes `f' = Alias` from reading `f`
/// to writing `{{2}}`, which must not be marked as keeping `f` even through nested or `LET`
/// aliases
#[test]
fn a_cfg_override_is_not_mistaken_for_a_keep() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg =
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT Alias <- Update\n";
    let cases = [
        (
            "CfgOverrideSetKeep",
            r"Alias == f
Update == {{2}}
Init == v = 0 /\ f = ((SUBSET {1}) \cap (SUBSET {1}))
Next == v < 1 /\ v' = 1 /\ f' = Alias
Inv == IF v = 0 THEN TRUE ELSE {1} \in f",
        ),
        (
            "CfgOverrideTransitiveSetKeep",
            r"Alias == f
Outer == LET g == Alias IN g
Update == {{2}}
Init == v = 0 /\ f = ((SUBSET {1}) \cap (SUBSET {1}))
Next == v < 1 /\ v' = 1 /\ f' = Outer
Inv == IF v = 0 THEN TRUE ELSE {1} \in f",
        ),
    ];
    for (name, body) in cases {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES v, f\n{body}\n====\n"
        );
        let trace = [
            json!({"v": "0", "f": "{{}, {1}}"}),
            json!({"v": "1", "f": "{{2}}"}),
        ];
        let want = Answer::violated("Inv", (2, 2, 2), &trace);
        check_every_mode(dir.path(), name, &tla, cfg, |at, code, v| {
            assert_answer(at, code, v, &want);
        });
    }
}

/// A lazy difference of a product stored into a set of sets too wide for a bitset, and
/// tested against it first: the sparse set that packs it lists the difference, as TLC lists
/// it normalizing the set. A sparse set once read a set it held lazily as no member, so the
/// guard `S \notin groups` passed where TLC finds `S` and stutters, generating states TLC
/// does not. TLC 2.19: 22 distinct, 37 generated, depth 3, and with SYMMETRY 7, 17, 3
#[test]
fn a_lazy_difference_is_listed_into_a_sparse_set() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE LazyDiffSparse ----\nEXTENDS Naturals, FiniteSets, TLC\nCONSTANT P\nVARIABLE groups\nCells == P \\X (1..5)\nInit == groups = {}\nNext == /\\ Cardinality(groups) < 2\n        /\\ \\E p \\in P, k \\in 1..2 :\n              LET S == Cells \\ {<<p, k>>, <<p, (k % 5) + 1>>}\n              IN /\\ S \\notin groups\n                 /\\ groups' = groups \\cup {S}\nTypeOK == groups \\subseteq SUBSET Cells\nPerms == Permutations(P)\n====\n";
    let cfg =
        "CONSTANT P = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    for (name, cfg, want) in [
        ("LazyDiffSparse", cfg.to_string(), (22, 37, 3)),
        (
            "LazyDiffSparseSym",
            format!("{cfg}SYMMETRY Perms\n"),
            (7, 17, 3),
        ),
    ] {
        let tla = tla.replace("MODULE LazyDiffSparse", &format!("MODULE {name}"));
        let want = Answer::passed(want);
        check_every_mode(dir.path(), name, &tla, &cfg, |at, code, v| {
            assert_answer(at, code, v, &want);
            assert!(
                !v["notes"].to_string().contains("held as handles"),
                "{at}: {v}"
            );
        });
    }
}

/// TLC normalizes a stored filter (`SetPredValue`) when fingerprinting the state's `VIEW`
/// unconditionally fingerprints that variable (`View == <<v, f>>` -> exit 0, 2/2/2), keeps
/// it lazy when `VIEW` omits the variable (`View == v` -> exit 76 evaluation error on
/// `m \notin f`), and lists it in the states whose `VIEW` holds it (exit 0, 2/2/2)
#[test]
fn view_normalizes_filters_it_contains_and_keeps_others_lazy() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = format!("{CFG}VIEW View\n");

    let normalized_cases = [
        (
            "FilterViewSelf",
            r"View == <<v, f>>
Init == v = 0 /\ f = {i \in SUBSET {1} : TRUE}
Next == v = 0 /\ v' = 1 /\ f' = f
Inv == IF v = 0 THEN TRUE ELSE m \notin f",
        ),
        (
            "FilterViewHelperOp",
            r"Pair(a, b) == <<a, b>>
View == Pair(v, f)
Init == v = 0 /\ f = {i \in SUBSET {1} : TRUE}
Next == v = 0 /\ v' = 1 /\ f' = f
Inv == IF v = 0 THEN TRUE ELSE m \notin f",
        ),
    ];
    // a compact run stops at the VIEW before it reads the spec
    let compact = Decline::Generation("--compact under the cfg's VIEW is not supported");
    let check_view = |name: &str, body: &str, declined: Decline, want: Option<Answer>| {
        check_every_mode(
            dir.path(),
            name,
            &module(name, body),
            &cfg,
            |at, code, v| {
                if forced_run(at) {
                    let exact = at.ends_with("exact");
                    assert_declined(at, code, v, if exact { declined } else { compact });
                } else if let Some(want) = want {
                    assert_answer(at, code, v, &want);
                } else {
                    let why = "which TLC answers by whether it has listed the filter";
                    assert_declined(at, code, v, Decline::Runner(why));
                }
            },
        );
    };
    let passed = Answer::passed((2, 2, 2));
    for (name, body) in normalized_cases {
        check_view(name, body, MIXED, Some(passed));
    }

    // VIEW does not contain `f`, so TLC leaves it lazy and fails evaluating `Inv` (exit 76). No
    // engine follows which reads listed the filter, so each stops without an answer
    let omit_body = r"View == v
Init == v = 0 /\ f = {i \in SUBSET {1} : TRUE}
Next == v = 0 /\ v' = 1 /\ f' = f
Inv == IF v = 0 THEN TRUE ELSE m \notin f";
    check_view("FilterViewOmit", omit_body, MIXED, None);

    // the second state's view lists `f` before its invariant reads it
    let cond_body = r"View == IF v = 0 THEN v ELSE <<v, f>>
Init == v = 0 /\ f = {i \in SUBSET {1} : TRUE}
Next == v = 0 /\ v' = 1 /\ f' = f
Inv == IF v = 0 THEN TRUE ELSE m \notin f";
    let shapes = "a conditional whose arms have values of different shapes";
    check_view(
        "FilterViewCond",
        cond_body,
        Decline::Generation(shapes),
        Some(passed),
    );
}

/// TLC's `(0..v) \cup {}` is always a listed `SetEnumValue` regardless of whether `0..v` is
/// empty (empty left returns right `{}`; nonempty left merges into a listed set), so EXCEPT
/// with an untyped model value `m` leaves the function unchanged (exit 0, 2/3/2)
#[test]
fn interval_union_with_enum_infers_listed_domain() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\n";
    let cases = [
        (
            "ExceptIntervalRightEmptyRt",
            r"Inv == IF v = 0 THEN TRUE ELSE DOMAIN [[i \in ((0..v) \cup {}) |-> i] EXCEPT ![m] = 3] = 0..v",
        ),
        (
            "ExceptIntervalRightNamedEmpty",
            r"Empty == {}
Inv == IF v = 0 THEN TRUE ELSE DOMAIN [[i \in ((0..v) \cup Empty) |-> i] EXCEPT ![m] = 3] = 0..v",
        ),
        (
            "ExceptIntervalNestedEmpty",
            r"Inv == IF v = 0 THEN TRUE ELSE DOMAIN [[i \in ({} \cup ((0..v) \cup {})) |-> i] EXCEPT ![m] = 3] = 0..v",
        ),
    ];
    for (name, defs) in cases {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nCONSTANT m\nVARIABLE v\nInit == v = 0\nNext == v' = 1\n{defs}\n====\n"
        );
        check_all_modes(dir.path(), name, &tla, cfg, |at, code, v| {
            holds(at, code, v, (2, 3, 2));
        });
    }
}

/// A set `s \in S` or `s' \in S` stores is held as TLC holds that member of `S`: an interval
/// for a member written `1..2`, listed for one written `{1, 2}`. Init's last conjunct over a
/// constant set of sets once stored every member as listed, so `s \in {1..2, 1..3}` passed
/// where TLC's EXCEPT of a function over the interval `s` tests the model value `m` against
/// it and errs. A variable whose states hold both an interval and a listed set (the members
/// of `{1..2, {1, 2, 3}}`, or `1..2` from Init and a listed set from Next) has no one
/// representation the syntax tells. The compiled search declines an EXCEPT at `m` of a function
/// over a stored `s` in every case but the listed one. TLC 2.19's answers, from `tla2tools.jar`
#[test]
fn a_member_a_variable_stores_keeps_tlc_set_representation() {
    let dir = tempfile::tempdir().expect("temp dir");
    let module = |name: &str, init: &str, next: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\nCONSTANT m\nVARIABLES v, s\nInit == v = 0 /\\ {init}\nNext == v = 0 /\\ v' = 1 /\\ {next}\nInv == IF v = 0 THEN TRUE ELSE LET F == [i \\in s |-> i] IN F = F /\\ [F EXCEPT ![m] = 0][1] = 1\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\n";
    // the invariant errs at v = 1 with s = 1..2, TLC's first failing state
    let trace = ["0", "1"].map(|v| json!({"v": v, "s": "1..2"}));
    // TLC exits 76: the first state whose invariant fails holds an interval
    for (name, init, next, totals) in [
        (
            "MemberIntervals",
            r"s \in {1..2, 1..3}",
            "UNCHANGED s",
            (3, 3, 2),
        ),
        (
            "NextMemberOneInterval",
            "s = 1..2",
            r"s' \in {1..2}",
            (2, 2, 2),
        ),
        (
            "MemberMixed",
            r"s \in {1..2, {1, 2, 3}}",
            "UNCHANGED s",
            (3, 3, 2),
        ),
        (
            "NextMemberMixed",
            "s = 1..2",
            r"s' \in {1..2, {1, 2, 3}}",
            (3, 2, 2),
        ),
    ] {
        let want = Answer::invariant_error(76, "Inv", totals, &trace);
        let tla = module(name, init, next);
        check_all_modes_declined(dir.path(), name, &tla, cfg, UNBUILT, want);
    }
    // TLC exits 0 (4 distinct, 4 generated, depth 2): every member is listed
    let name = "MemberEnums";
    let tla = module(name, r"s \in {{1, 2}, {1, 2, 3}}", "UNCHANGED s");
    check_all_modes(dir.path(), name, &tla, cfg, |at, code, v| {
        holds(at, code, v, (4, 4, 2))
    });
    // TLC exits 0: Next lists each member it stores, where Init stored an interval
    let name = "NextMemberEnums";
    let tla = module(name, "s = 1..2", r"s' \in {{1, 2}, {1, 2, 3}}");
    let passed = Answer::passed((3, 3, 2));
    check_all_modes_declined(dir.path(), name, &tla, cfg, UNBUILT, passed);
    // both successors of the initial state fail the invariant: TLC reports the first, with
    // its trace, and exits 75 as its replay of the expansion raises the second one's error,
    // in an `s` that is the interval `1..3` though the run prints it listed
    let name = "NextMemberIntervals";
    let tla = module(name, "s = 1..2", r"s' \in {1..2, 1..3}");
    let want = Answer::invariant_error(75, "Inv", (3, 2, 2), &trace);
    check_all_modes_declined(dir.path(), name, &tla, cfg, UNBUILT, want);
}

/// The evaluations after a check rebuild a state from its printed text, which lists every
/// set, and read each variable as the model holds it. `LazyCupReplay` stores the constant
/// lazy `(SUBSET {1}) \cup (SUBSET {2})`, which a printed state cannot carry: TLC's replay
/// raises testing `2` against it (exit 75), where reading it listed skipped to the later
/// Assert (exit 14). Both searches must retain the lazy union. An ALIAS reads a variable holding
/// an interval, and the primed `s'` of a function keyed by a set, as the model holds them:
/// TLC prints `{1, 2}` for `s \cup {}` and `{{1}}` for `DOMAIN s'`. TLC 2.19's answers, from
/// `tla2tools.jar`
#[test]
fn a_printed_state_is_read_as_the_model_holds_its_sets() {
    let dir = tempfile::tempdir().expect("temp dir");
    let name = "LazyCupReplay";
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLES v, s\n{}\n====\n",
        r#"Init == v = 0 /\ s = (SUBSET {1}) \cup (SUBSET {2})
Next == v = 0 /\ v' \in {1, 2} /\ UNCHANGED s
Inv == IF v = 0 THEN TRUE ELSE (2 \in s) \/ Assert(FALSE, "later")"#
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    check_all_modes(dir.path(), name, &tla, cfg, |at, code, v| {
        let trace = ["0", "1"].map(|v| json!({"v": v, "s": "{{}, {1}, {2}}"}));
        let want = Answer::invariant_error(75, "Inv", (3, 2, 2), &trace);
        assert_answer(at, code, v, &want);
    });

    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS A\n";
    for (name, init, alias, shown) in [
        (
            "AliasInterval",
            "s = 1..2",
            r"A == [shown |-> s \cup {}, v |-> v]",
            ["{1, 2}", "{1, 2}"],
        ),
        (
            "AliasSetKeyed",
            r"s = [k \in {{1}} |-> SUBSET {1}]",
            r"A == [shown |-> DOMAIN s', v |-> v]",
            ["{{1}}", "{{1}}"],
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLES v, s\nInit == v = 0 /\\ {init}\nNext == v = 0 /\\ v' = 1 /\\ s' = s\nInv == v = 0\n{alias}\n====\n"
        );
        check_all_modes(dir.path(), name, &tla, cfg, |at, code, v| {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["result"], "violation", "{at}: {v}");
            // TLC: 2 distinct, 2 generated, depth 2
            assert_eq!(stopped_counts(v), (2, 2, 2), "{at}: {v}");
            let trace = v["trace"].as_array().expect("trace");
            assert_eq!(trace.len(), 2, "{at}: {v}");
            for (state, shown) in trace.iter().zip(shown) {
                assert_eq!(state["tla"]["shown"], shown, "{at}: {v}");
            }
        });
    }

    // ENABLED inside an ALIAS over a state holding an interval, a SUBSET, or a nested
    // SUBSET accepts the tagged constant state without discarding its set representation
    for (name, init, alias) in [
        (
            "AliasEnabledInterval",
            "s = 1..2",
            r"A == [ok |-> ENABLED (v' = v + 1), v |-> v]",
        ),
        (
            "AliasEnabledSubset",
            r"s = SUBSET {1}",
            r"A == [ok |-> ENABLED (v' = v + 1 /\ {1} \in s), v |-> v]",
        ),
        (
            "AliasEnabledNestedSubset",
            r"s = [a |-> SUBSET {1}]",
            r"A == [ok |-> ENABLED (v' = v + 1 /\ {1} \in s.a), v |-> v]",
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLES v, s\nInit == v = 0 /\\ {init}\nNext == v = 0 /\\ v' = 1 /\\ s' = s\nInv == v = 0\n{alias}\n====\n"
        );
        check_all_modes(dir.path(), name, &tla, cfg, |at, code, v| {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["result"], "violation", "{at}: {v}");
            assert!(v["alias"]["error"].is_null(), "{at}: {v}");
            assert_eq!(stopped_counts(v), (2, 2, 2), "{at}: {v}");
            let trace = v["trace"].as_array().expect("trace");
            assert_eq!(trace.len(), 2, "{at}: {v}");
            assert_eq!(
                trace[0]["tla"],
                json!({"ok": "TRUE", "v": "0"}),
                "{at}: {v}"
            );
            assert_eq!(
                trace[1]["tla"],
                json!({"ok": "TRUE", "v": "1"}),
                "{at}: {v}"
            );
        });
    }

    // reading a SUBSET variable inside ENABLED keeps its SubsetValue tag: testing a model
    // value against it raises TLC's evaluation error (`_ALIASEvalError`) rather than FALSE
    let name = "AliasEnabledSubsetTypeError";
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Integers\nCONSTANTS m\nVARIABLES v, s\nInit == v = 0 /\\ s = SUBSET {{1}}\nNext == v = 0 /\\ v' = 1 /\\ s' = s\nInv == v = 0\nA == [ok |-> ENABLED (v' = 1 /\\ m \\in s), v |-> v]\n====\n"
    );
    let m_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS A\nCONSTANTS\n  m = m\n";
    check_all_modes(dir.path(), name, &tla, m_cfg, |at, code, v| {
        if at.contains(AUTO_COLD) {
            return;
        }
        assert_eq!(code, Some(12), "{at}: {v}");
        assert_eq!(v["result"], "violation", "{at}: {v}");
        assert!(v["alias"]["error"].is_null(), "{at}: {v}");
        let trace = v["trace"].as_array().expect("trace");
        assert_eq!(trace.len(), 2, "{at}: {v}");
        assert!(trace[0]["tla"]["_ALIASEvalError"].is_string(), "{at}: {v}");
    });
}

/// Where the model stops on its own limit reading a variable that holds the constant lazy
/// `(SUBSET {1}) \cup (SUBSET {2})`, every evaluation over a printed state stops there too,
/// rather than go on past it as the staging's placeholder says. TLC raises testing `2`
/// against that set in Next (`LazyNext`) and in the CONSTRAINT (`LazyConstraint`), exit 75,
/// where going on took the `ELSE` branch to an integer past 32 bits (exit 255). TLC's ALIAS
/// (`LazyAlias`) finds `{} \in s` and prints `x = TRUE` (exit 12), where going on reached
/// the `Assert`. The same holds where the first check that fails raises TLC's error: testing
/// the model value `m` against `SUBSET {1}` in Next (`SubsetNext`) and in the CONSTRAINT
/// (`SubsetConstraint`) raises it in TLC (exit 75), before the `ELSE` branch's overflow. A
/// VIEW (`ViewSubset`) lists a set read from a variable, as TLC prints it once fingerprinted.
/// TLC 2.19's answers, from `tla2tools.jar`
#[test]
fn an_evaluation_over_a_printed_state_stops_where_the_model_does() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let lazy = r"s = (SUBSET {1}) \cup (SUBSET {2})";
    let next = r"Next == v = 0 /\ s' = s /\ v' = IF 2 \in s THEN 1 ELSE 2147483647 + 1";
    let constraint = r"Next == v < 2 /\ s' = s /\ v' = v + 1
C == IF v = 0 THEN TRUE ELSE IF 2 \in s THEN TRUE ELSE 2147483647 + 1 > 0";
    let (subset, m) = (r"s = SUBSET {1}", "CONSTANTS\n  m = m\n");
    let model = |body: &str| body.replace(r"2 \in s", r"m \in s");
    for (name, cfg, init, body) in [
        (
            "LazyNext",
            format!("INIT Init\nNEXT Next\n{m}"),
            lazy,
            next.to_string(),
        ),
        (
            "LazyConstraint",
            format!("INIT Init\nNEXT Next\nCONSTRAINT C\n{m}"),
            lazy,
            constraint.to_string(),
        ),
        (
            "SubsetNext",
            format!("INIT Init\nNEXT Next\n{m}"),
            subset,
            model(next),
        ),
        (
            "SubsetConstraint",
            format!("INIT Init\nNEXT Next\nCONSTRAINT C\n{m}"),
            subset,
            model(constraint),
        ),
    ] {
        let tla = format!(
            "EXTENDS Integers\nCONSTANTS m\nVARIABLES v, s\nInit == v = 0 /\\ {init}\n{body}"
        );
        write_module(d, name, &tla);
        let cfg_path = d.join(format!("{name}.cfg"));
        std::fs::write(&cfg_path, cfg).expect("write the cfg");
        for backend in BACKENDS {
            for (mode, extra) in ["exact", "compact", "spill"].iter().zip(modes(d, name)) {
                // tier 0 runs no compact or spilled search, and gives the evaluations after
                // its check no record of how it holds a variable's sets, so they read
                // `SUBSET {1}` listed there yet
                if backend == AUTO_COLD && (*mode != "exact" || init == subset) {
                    continue;
                }
                let mut extra = extra.clone();
                extra.push("--tlc-ints".into());
                let (code, v) = check(&d.join(format!("{name}.tla")), &cfg_path, backend, &extra);
                let at = format!("{name} {backend} {mode}");
                assert_eq!(code, Some(75), "{at}: {v}");
                assert_eq!(v["result"], "error", "{at}: {v}");
                assert_eq!(v["error"]["kind"], "next_evaluation", "{at}: {v}");
            }
        }
    }

    let name = "LazyAlias";
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS TLC\nVARIABLES v, s\nInit == v = 0 /\\ {lazy}\n{}\n====\n",
        r#"Next == v = 0 /\ v' = 1 /\ s' = s
Inv == v = 0
A == [v |-> v, x |-> IF {} \in s THEN TRUE ELSE Assert(FALSE, "unexpected")]"#
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS A\n";
    check_all_modes(d, name, &tla, cfg, |at, code, v| {
        assert_eq!(code, Some(12), "{at}: {v}");
        assert_eq!(v["result"], "violation", "{at}: {v}");
        let trace = v["trace"].as_array().expect("trace");
        assert_eq!(trace.len(), 2, "{at}: {v}");
        assert!(v["alias"]["error"].is_null(), "{at}: {v}");
        assert_eq!(trace[1]["tla"], json!({"v": "1", "x": "TRUE"}), "{at}: {v}");
    });

    let name = "ViewSubset";
    write_module(
        d,
        name,
        r"VARIABLES v, s
Init == v = 0 /\ s = SUBSET {1}
Next == v = 0 /\ v' = 1 /\ s' = s
Inv == v = 0
V == [v |-> v, s |-> s]",
    );
    std::fs::write(
        d.join(format!("{name}.cfg")),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\n",
    )
    .expect("write the cfg");
    for backend in BACKENDS {
        let (code, out) = tlc(d, backend, &["-view", name]);
        assert_eq!(code, Some(12), "{backend}: {out}");
        let trace = between(&out, "State 1:", "states generated");
        assert!(
            trace.contains("[v |-> 0, s |-> {{}, {1}}]")
                && trace.contains("[v |-> 1, s |-> {{}, {1}}]"),
            "{backend}: {out}"
        );
    }
}

/// `s` holds `SUBSET {1}` at a key the model does not follow, so a printed state cannot read
/// it as the model holds it, but neither does the model unless it reads `s`. An ALIAS
/// (`UnreadAlias`) and a VIEW (`UnreadView`) over `v` alone print as TLC does (exit 12), and an
/// invariant over `v` alone raises its Assert on a successor the CONSTRAINT prunes
/// (`UnreadPruned`), exit 14, rather than refuse. TLC 2.19's answers, from `tla2tools.jar`
#[test]
fn a_variable_an_evaluation_never_reads_does_not_stop_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let vars = r"EXTENDS Integers, TLC
VARIABLES v, s
TypeOK == v \in 0..10000
Init == v = 0 /\ s = [x \in {0} |-> SUBSET {1}]";
    let next = r"Next == v < 10000 /\ v' = v + 1 /\ s' = [x \in {v} |-> SUBSET {1}]
Inv == v /= 1";
    let name = "UnreadAlias";
    let tla = format!("---- MODULE {name} ----\n{vars}\n{next}\nA == [v |-> v]\n====\n");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\nALIAS A\n";
    check_all_modes(d, name, &tla, cfg, |at, code, v| {
        assert_eq!(code, Some(12), "{at}: {v}");
        assert!(v["alias"]["error"].is_null(), "{at}: {v}");
        let trace = v["trace"].as_array().expect("trace");
        let shown: Vec<&Value> = trace.iter().map(|s| &s["tla"]).collect();
        assert_eq!(shown, [&json!({"v": "0"}), &json!({"v": "1"})], "{at}: {v}");
    });

    let name = "UnreadView";
    write_module(d, name, &format!("{vars}\n{next}\nV == v"));
    std::fs::write(
        d.join(format!("{name}.cfg")),
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\nVIEW V\n",
    )
    .expect("write the cfg");
    for backend in BACKENDS {
        let (code, out) = tlc(d, backend, &["-view", name]);
        assert_eq!(code, Some(12), "{backend}: {out}");
        let trace = between(&out, "State 1:", "states generated");
        let values: Vec<&str> = trace.lines().filter(|l| !l.starts_with("State")).collect();
        assert_eq!(values[..2], ["0", "1"], "{backend}: {out}");
    }

    let name = "UnreadPruned";
    let tla = format!(
        "---- MODULE {name} ----\n{vars}\n{}\n====\n",
        r#"Next == (v = 0 /\ v' = 1 /\ s' = [x \in {0} |-> SUBSET {1}])
     \/ (v = 2 /\ v' = 3 /\ s' = [x \in {v} |-> SUBSET {1}])
InvPruned == IF v = 0 THEN TRUE ELSE Assert(FALSE, "boom")
C == v = 0"#
    );
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT C\nINVARIANT TypeOK\nINVARIANT InvPruned\n";
    check_all_modes(d, name, &tla, cfg, |at, code, v| {
        assert_eq!(code, Some(14), "{at}: {v}");
        assert_eq!(v["result"], "error", "{at}: {v}");
        assert_eq!(v["error"]["kind"], "evaluation", "{at}: {v}");
    });

    // in `A \cdot B`, A overwrites the unreadable source variable `s` with a known value
    // that B reads before overflowing 32-bit integers: `--explain-error` clears the source
    // state's unreadable entries when switching to A's intermediate state, so B reports
    // TLC's integer overflow (exit 255) rather than refusing on the source state's `s`
    let name = "UnreadCdot";
    write_module(
        d,
        name,
        &format!(
            "{vars}\n{}",
            r#"A == v = 0 /\ v' = 1 /\ s' = [x \in {0} |-> {1}]
B == v = 1 /\ v' = (IF s[0] = {1} THEN 2147483647 + 1 ELSE 2) /\ s' = s
Next == (A \cdot B) \/ (v = 2 /\ v' = 3 /\ s' = [x \in {v} |-> SUBSET {1}])"#
        ),
    );
    let cfg_path = d.join(format!("{name}.cfg"));
    std::fs::write(&cfg_path, "INIT Init\nNEXT Next\nINVARIANT TypeOK\n").expect("write the cfg");
    for backend in BACKENDS {
        for (mode, extra) in ["exact", "compact", "spill"].iter().zip(modes(d, name)) {
            if backend == AUTO_COLD && *mode != "exact" {
                continue;
            }
            let mut extra = extra.clone();
            extra.push("--tlc-ints".into());
            let (code, v) = check(&d.join(format!("{name}.tla")), &cfg_path, backend, &extra);
            let at = format!("{name} {backend} {mode}");
            assert_eq!(code, Some(255), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert_eq!(v["error"]["kind"], "int_overflow", "{at}: {v}");
        }
    }
}

/// A variable whose stored set representations join to `TaggedSet::Unknown` (such as `{}`
/// joined with an empty product `{} \X {}`, empty function set `[{1} -> {}]`, empty record
/// set `[a : {}]`, or `{<<1, 1>>}` joined with `{1} \X {1}`) must never fall through to
/// listed membership, including for set-valued queries (`{} \notin f`) and non-tuple queries
/// (`[a |-> 1] \notin f`). TLC 2.19 exits 76 on each of these; the compiled
/// search declines them rather than giving a false pass. A set returned by applying a function
/// constructor (`[i \in {0} |-> 1..2][0]`) keeps its `Interval` representation (exit 76)
/// while `[i \in {0} |-> {1, 2}][0]` stays listed (exit 0)
#[test]
fn unknown_stored_set_forms_refuse_and_function_stored_intervals_keep_rep() {
    let dir = tempfile::tempdir().expect("temp dir");
    let unknown_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let unknown_cases = [
        (
            "EmptyProductStored",
            "f = {}",
            r"f' = ({} \X {})",
            r"{} \notin f",
            ["{}"; 2],
        ),
        (
            "EmptyProductMember",
            r"f \in {{}}",
            r"f' = ({} \X {})",
            r"{} \notin f",
            ["{}"; 2],
        ),
        (
            "EmptyFuncSetStored",
            "f = {}",
            r"f' = [{1} -> {}]",
            r"{} \notin f",
            ["{}"; 2],
        ),
        (
            "EmptyRecSetStored",
            "f = {}",
            r"f' = [a : {}]",
            r"{} \notin f",
            ["{}"; 2],
        ),
        (
            "NonEmptyProdVsEnumRecQuery",
            "f = {<<1, 1>>}",
            r"f' = ({1} \X {1})",
            r"[a |-> 1] \notin f",
            ["{<<1, 1>>}"; 2],
        ),
    ];
    for (name, init_f, next_f, inv, [first, last]) in unknown_cases {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC, FiniteSets\nVARIABLES v, f\nInit == v = 0 /\\ {init_f}\nNext == v = 0 /\\ v' = 1 /\\ {next_f}\nInv == IF v = 0 THEN TRUE ELSE {inv}\n====\n"
        );
        let trace = [json!({"v": "0", "f": first}), json!({"v": "1", "f": last})];
        let want = Answer::invariant_error(76, "Inv", (2, 2, 2), &trace);
        let why = if inv == r"{} \notin f" {
            LOST_PARTS
        } else {
            MIXED
        };
        check_all_modes_declined(dir.path(), name, &tla, unknown_cfg, why, want);
    }

    // function application returning an interval vs a listed set
    let fn_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\n";
    let fn_tla = |name: &str, rhs: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\nCONSTANT m\nVARIABLES v, f\nInit == v = 0 /\\ f = {rhs}\nNext == v = 0 /\\ v' = 1 /\\ UNCHANGED f\nInv == IF v = 0 THEN TRUE ELSE LET G == [i \\in f |-> i] IN G = G /\\ [G EXCEPT ![m] = 0][1] = 1\n====\n"
        )
    };
    let trace = ["0", "1"].map(|v| json!({"v": v, "f": "1..2"}));
    check_all_modes_declined(
        dir.path(),
        "FunctionStoresInterval",
        &fn_tla("FunctionStoresInterval", r"[i \in {0} |-> 1..2][0]"),
        fn_cfg,
        UNBUILT,
        Answer::invariant_error(76, "Inv", (2, 2, 2), &trace),
    );
    check_all_modes(
        dir.path(),
        "FunctionStoresEnum",
        &fn_tla("FunctionStoresEnum", r"[i \in {0} |-> {1, 2}][0]"),
        fn_cfg,
        |at, code, v| holds(at, code, v, (2, 2, 2)),
    );
}

/// TLC 2026.11.28: `{TRUE} \cup s` with `s = 1..2` stored compares each integer of the
/// interval with `TRUE` and stops: exit 76 at `v = 1` in the invariant, after the states
/// `v = 0` and `v = 1` with `s = 1..2`, and exit 75 on the initial state where Next takes
/// the union. The union once checked the members of a listed right operand alone and
/// passed a stored interval, which a read tags, unchecked (exit 0)
#[test]
fn a_stored_interval_on_the_right_of_a_union_is_compared() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        (
            "StoredIntervalUnion",
            r"Init == v = 0 /\ f = 1..2
Next == v = 0 /\ v' = 1 /\ UNCHANGED f
Inv == IF v = 0 THEN TRUE ELSE Cardinality({TRUE} \cup f) = 3",
        ),
        (
            "StoredIntervalUnionLeft",
            r"Init == v = 0 /\ f = 1..2
Next == v = 0 /\ v' = 1 /\ UNCHANGED f
Inv == IF v = 0 THEN TRUE ELSE Cardinality(f \cup {TRUE}) = 3",
        ),
        (
            "StoredIntervalUnionDynamic",
            r"Init == v = 0 /\ f = 1..2
Next == v = 0 /\ v' = 1 /\ f' = 1..(v + 2)
Inv == IF v = 0 THEN TRUE ELSE Cardinality({TRUE} \cup f) = 3",
        ),
    ];
    let trace = ["0", "1"].map(|v| json!({"v": v, "f": "1..2"}));
    for (name, body) in cases {
        let want = Answer::invariant_error(76, "Inv", (2, 2, 2), &trace);
        answered(dir.path(), name, &module(name, body), want);
    }
    let name = "StoredIntervalUnionNext";
    let body = r"Init == v = 0 /\ f = 1..2
Next == v = 0 /\ v' = Cardinality({TRUE} \cup f) /\ UNCHANGED f
Inv == TRUE";
    let trace = [json!({"v": "0", "f": "1..2"})];
    let want = Answer::error(75, "next_evaluation", (1, 1, 1), &trace);
    answered(dir.path(), name, &module(name, body), want);
}

/// TLC 2026.11.28 keeps `SUBSET {1}` a `SubsetValue` wherever a state stores it, so testing
/// the untyped model value `m` against it in a record field, a tuple slot or a function's
/// image stops: exit 76 at `v = 1`. The same test against a listed image, or a set-valued
/// test against the `SubsetValue`, passes (2 distinct, 2 generated, depth 2). A state read
/// once tagged only the variable's own set and passed the nested cases (exit 0). The
/// compiled search declines each test against the lazy set, whose Java `member` decides it
#[test]
fn sets_inside_stored_values_keep_their_form() {
    let dir = tempfile::tempdir().expect("temp dir");
    // each case with `f` in its two states
    let errs = [
        (
            "NestedSubsetRecord",
            r"Init == v = 0 /\ f = [a |-> SUBSET {1}]
Next == v = 0 /\ v' = 1 /\ UNCHANGED f
Inv == IF v = 0 THEN TRUE ELSE m \notin f.a",
            ["[a |-> {{}, {1}}]"; 2],
        ),
        (
            "NestedSubsetTuple",
            r"Init == v = 0 /\ f = <<SUBSET {1}>>
Next == v = 0 /\ v' = 1 /\ UNCHANGED f
Inv == IF v = 0 THEN TRUE ELSE m \notin f[1]",
            ["<<{{}, {1}}>>"; 2],
        ),
        (
            "NestedSubsetImage",
            r"Init == v = 0 /\ f = [i \in 1..2 |-> SUBSET {i}]
Next == v = 0 /\ v' = 1 /\ UNCHANGED f
Inv == IF v = 0 THEN TRUE ELSE m \notin f[1]",
            ["<<{{}, {1}}, {{}, {2}}>>"; 2],
        ),
        (
            "NestedSubsetMixedImage",
            r"Init == v = 0 /\ f = [i \in {1, 2} |-> IF i = 1 THEN SUBSET {1} ELSE {{}}]
Next == v = 0 /\ v' = 1 /\ UNCHANGED f
Inv == IF v = 0 THEN TRUE ELSE m \notin f[1]",
            ["<<{{}, {1}}, {{}}>>"; 2],
        ),
        (
            "NestedSubsetExcept",
            r"Init == v = 0 /\ f = [a |-> SUBSET {1}, b |-> {1}]
Next == v = 0 /\ v' = 1 /\ f' = [f EXCEPT !.b = {2}]
Inv == IF v = 0 THEN TRUE ELSE m \notin f.a",
            [
                "[a |-> {{}, {1}}, b |-> {1}]",
                "[a |-> {{}, {1}}, b |-> {2}]",
            ],
        ),
    ];
    for (name, body, [first, last]) in errs {
        let trace = [json!({"v": "0", "f": first}), json!({"v": "1", "f": last})];
        check_all_modes_declined(
            dir.path(),
            name,
            &module(name, body),
            CFG,
            MIXED,
            Answer::invariant_error(76, "Inv", (2, 2, 2), &trace),
        );
    }
    let name = "NestedListedImage";
    let body = r"Init == v = 0 /\ f = [i \in {1, 2} |-> IF i = 1 THEN SUBSET {1} ELSE {{}}]
Next == v = 0 /\ v' = 1 /\ UNCHANGED f
Inv == IF v = 0 THEN TRUE ELSE m \notin f[2]";
    check_all_modes_declined(
        dir.path(),
        name,
        &module(name, body),
        CFG,
        MIXED,
        Answer::passed((2, 2, 2)),
    );
    let name = "NestedSubsetSetQuery";
    let body = r"Init == v = 0 /\ f = [a |-> SUBSET {1}]
Next == v = 0 /\ v' = 1 /\ UNCHANGED f
Inv == IF v = 0 THEN TRUE ELSE {1} \in f.a /\ {} \in f.a";
    let passed = Answer::passed((2, 2, 2));
    answered(dir.path(), name, &module(name, body), passed);
    let name = "NestedSubsetRuntimeKey";
    let body = r"Init == v = 0 /\ f = [i \in 1..2 |-> SUBSET {i}]
Next == v < 2 /\ v' = v + 1 /\ UNCHANGED f
Inv == IF v = 0 THEN TRUE ELSE m \notin f[v]";
    check_all_modes(dir.path(), name, &module(name, body), CFG, |at, code, v| {
        if !tier0_on(at) {
            return assert_declined(at, code, v, MIXED);
        }
        let trace = ["0", "1"].map(|v| json!({"v": v, "f": "<<{{}, {1}}, {{}, {2}}>>"}));
        let want = Answer::invariant_error(76, "Inv", (2, 2, 2), &trace);
        assert_answer(at, code, v, &want);
    });
}

/// TLC 2026.11.28 tests `f.a` as the successor stores it, `{{2}}`, once Next writes the
/// listed set over the initial lazy `(SUBSET {1}) \ {{1}}` or `SUBSET {1}`. Testing `{2}`
/// against it is a violation of `\notin` at `v = 1` (exit 12) and holds for `\in` (2
/// distinct, 2 generated, depth 2). A join that took the listed write for no write kept the
/// initial constant at `f.a`: the read replaced `{{2}}` with it and passed the `\notin` case,
/// failed the `\in` case, and tested `m` against `SUBSET {1}` in the successor (exit 76).
/// TLC passes that last case, as `v = 1` holds the listed set. Testing `m` against the two
/// forms differs, so the compiled search, which cannot tell which form a state holds,
/// declines it. Init's `f \in S` stores each member: TLC finds `<<3>>` in the listed member's
/// `f.a` at `v = 1` (exit 12), where a join that left the listed member out read the lazy
/// function set instead and passed. The compiled search declines its powerset test
#[test]
fn a_listed_write_joins_the_lazy_set_it_replaces() {
    let dir = tempfile::tempdir().expect("temp dir");
    let diff = "Init == v = 0 /\\ f = [a |-> (SUBSET {1}) \\ {{1}}]\nNext == v = 0 /\\ v' = 1 /\\ f' = [a |-> {{2}}]\n";
    let name = "NestedListedOverDiff";
    let body = format!("{diff}Inv == IF v = 1 THEN {{2}} \\notin f.a ELSE TRUE");
    let trace = [
        json!({"v": "0", "f": "[a |-> {{}}]"}),
        json!({"v": "1", "f": "[a |-> {{2}}]"}),
    ];
    let violated = Answer::violated("Inv", (2, 2, 2), &trace);
    check_every_mode(
        dir.path(),
        name,
        &module(name, &body),
        CFG,
        |at, code, v| {
            assert_answer(at, code, v, &violated);
        },
    );
    let name = "NestedListedOverDiffHolds";
    let body = format!("{diff}Inv == IF v = 1 THEN {{2}} \\in f.a ELSE TRUE");
    let passed = Answer::passed((2, 2, 2));
    check_every_mode(
        dir.path(),
        name,
        &module(name, &body),
        CFG,
        |at, code, v| {
            assert_answer(at, code, v, &passed);
        },
    );
    let name = "NestedListedOverSubset";
    let body = r"Init == v = 0 /\ f = [a |-> SUBSET {1}]
Next == v = 0 /\ v' = 1 /\ f' = [a |-> {{2}}]
Inv == IF v = 1 THEN m \notin f.a ELSE TRUE";
    check_all_modes(dir.path(), name, &module(name, body), CFG, |at, code, v| {
        // TLC 2026.11.28 (-workers 1) passes
        if tier0_on(at) {
            return assert_answer(at, code, v, &Answer::passed((2, 2, 2)));
        }
        assert_declined(at, code, v, MIXED);
    });
    let name = "NestedListedMember";
    let body = r"Init == v = 0 /\ f \in {[a |-> [{1} -> {1, 2}]], [a |-> {[x \in {1} |-> 3]}]}
Next == v = 0 /\ v' = 1 /\ UNCHANGED f
Inv == /\ f \in [a : SUBSET [{1} -> {1, 2, 3}]]
       /\ IF v = 1 THEN [x \in {1} |-> 3] \notin f.a ELSE TRUE";
    // TLC 2026.11.28 (-workers 1) finds Inv violated on the second state, 3 distinct of 3
    // generated
    let trace = ["0", "1"].map(|v| json!({"v": v, "f": "[a |-> {<<3>>}]"}));
    let violated = Answer::violated("Inv", (3, 3, 2), &trace);
    check_every_mode(dir.path(), name, &module(name, body), CFG, |at, code, v| {
        assert_answer(at, code, v, &violated);
    });
}
