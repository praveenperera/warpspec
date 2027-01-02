//! Membership of a value TLC cannot compare with a set's members (TLC 2026.11.28). TLC tests a
//! value against `Nat`, `Int`, `STRING`, a nonempty interval or a listed set only when it is
//! of the members' kind or an untyped model value, and stops otherwise, as on
//! `FALSE \in 0..1000001`. The generator once answered FALSE, so the compiled tiers and a warm
//! check passed where TLC and a cold check stopped, and it still did for a value it knew while
//! compiling, as each state of `Init` is (`InitPredicateListed`)

use crate::gen_error_class::{Answer, EVERY_BACKEND, forced};
use crate::support::{
    Expect, Tlc, Verdict, arg, assert_every_run, assert_promoted, assert_verdict,
    check_fixture_with,
};

/// Asserts the fixture `module`, checked with the extra flags `extra`, reports `want`, and the
/// whole `answer`, on every engine, the compiled ones under exact, `--compact` and `--spill`
/// storage
pub(crate) fn assert_every_run_answers(
    module: &str,
    extra: &[&str],
    want: Tlc,
    answer: &Answer<'_>,
) {
    let dir = tempfile::tempdir().expect("a temp dir");
    for backend in EVERY_BACKEND {
        let spill = dir.path().join(format!("spill-{backend}"));
        let storages: [&[&str]; 3] = [
            &[],
            &["--compact", "1024"],
            &["--compact", "1024", "--spill", arg(&spill)],
        ];
        let stored = if forced(backend) { 3 } else { 1 };
        for storage in &storages[..stored] {
            let args: Vec<String> = [&["--cpu-backend", backend][..], storage, extra]
                .concat()
                .into_iter()
                .map(String::from)
                .collect();
            let (code, v) = check_fixture_with(module, &args);
            let at = format!("{module} {extra:?} on {backend} {storage:?}");
            answer.assert_on(backend, &at, code, &v);
        }
    }
    assert_every_run(module, extra, &Expect::everywhere(want));
}

#[test]
fn a_value_of_another_kind_is_tlcs_error_on_every_run() {
    for module in [
        "IntervalKind",
        "NatKind",
        "StringKind",
        "EnumIntervalKind",
        "ListedKindBool",
        "ListedKindInt",
    ] {
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Evaluation));
        assert_promoted(module, &Tlc::Evaluation);
    }
    // Init itself tests 2 against {"a"}, where the generator knows each value while compiling
    assert_every_run(
        "InitPredicateListed",
        &[],
        &Expect::everywhere(Tlc::InitEvaluation),
    );
    assert_promoted("InitPredicateListed", &Tlc::InitEvaluation);
    // where a disjunct before it holds, TLC never tests 1 against {"a"}, as once every
    // variable is assigned it evaluates the rest of Init as a Boolean
    assert_every_run(
        "InitShortCircuit",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
    assert_promoted("InitShortCircuit", &Tlc::Passed((1, 2, 1)));
    // an empty interval holds no value, which TLC's IntervalValue.member answers before it
    // asks what the value is
    assert_every_run(
        "EmptyIntervalKind",
        &[],
        &Expect::everywhere(Tlc::Passed((2, 4, 1))),
    );
    // TLC puts the Reducible operand first in `Nat \cup {"hello"}`, so `0 \in` and `\cap {0}`
    // fail with TLC's comparison error (exit 75), while `"hello" \in` and `0 \in (Nat \cup STRING)`
    // pass on every backend and under forced promotion
    assert_every_run("UnionBlocks", &[], &Expect::everywhere(Tlc::Evaluation));
    assert_promoted("UnionBlocks", &Tlc::Evaluation);
    assert_every_run("UnionBlocksIn", &[], &Expect::everywhere(Tlc::Evaluation));
    assert_promoted("UnionBlocksIn", &Tlc::Evaluation);
    for module in ["UnionBlocksHi", "UnionBlocksNatStr"] {
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Passed((1, 2, 1))));
        assert_promoted(module, &Tlc::Passed((1, 2, 1)));
    }
}

/// A set enumeration of several kinds, which TLC cannot sort, is searched in the order
/// written, each member asked to equal the value until one does, wherever a definition, a
/// LET or an argument names it: TLC keeps a definition's value only once it sorts it. Tier 0
/// once sorted a named set and refused it, and the generator, which lists sets sorted,
/// answered FALSE or TRUE where TLC stops on a member it reaches first
#[test]
fn a_set_tlc_cannot_sort_is_searched_as_written() {
    for module in ["NamedMixed", "LetMixed", "ArgMixed"] {
        assert_every_run_answers(
            module,
            &[],
            Tlc::Passed((1, 2, 1)),
            &Answer::new(0, (1, 2, 1)),
        );
        assert_promoted(module, &Tlc::Passed((1, 2, 1)));
    }
    let first = [serde_json::json!({"x": 0})];
    // `2 \in {1, "a"}`, `"a" \in S` with S == {1, "a"}, and `<<"a">> \in {<<1>>}`
    for module in ["MixedStop", "NestedKindStop"] {
        let want = Tlc::Successor(75, "next_evaluation", &first);
        assert_every_run(module, &[], &Expect::everywhere(want));
        assert_promoted(module, &want);
    }
    let want = Tlc::Successor(75, "next_evaluation", &first);
    assert_every_run_answers(
        "NamedMixedStop",
        &[],
        want,
        &Answer::new(75, (1, 1, 1)).trace(&["x = 0"]),
    );
    assert_promoted("NamedMixedStop", &want);
    // x \in {0, 1, "a"} holds for 0 and 1 and stops TLC at x = 2
    let trace = [0, 1, 2].map(|x| serde_json::json!({ "x": x }));
    let want = Tlc::Successor(75, "next_evaluation", &trace);
    assert_every_run_answers(
        "RuntimeMixedStop",
        &[],
        want,
        &Answer::new(75, (3, 3, 3)).trace(&["x = 0", "x = 1", "x = 2"]),
    );
    assert_promoted("RuntimeMixedStop", &want);
}

/// A set enumeration TLC builds in each state is never sorted, so `x \in {...}` compares
/// its members as written even where they read the state, stopping on a member of another
/// kind, inside a tuple too, unless one before it equals `x`. The compiled tiers once passed
/// `x \notin {1, s}` for a string `s` and `<<x>> \notin {<<1>>, <<s>>}`, where TLC stops
#[test]
fn a_set_built_from_the_state_is_searched_as_written() {
    // `x \notin {1, s}`, `x \notin {s, "c"}` and `<<x>> \notin {<<1>>, <<s>>}` on x = 0,
    // s = "a"
    for module in ["StateMixed", "StateKindTail", "StateTupleMixed"] {
        assert_every_run(module, &[], &Expect::everywhere(Tlc::Evaluation));
        assert_promoted(module, &Tlc::Evaluation);
    }
    // `x \in {x, s}` finds x before it reaches s
    assert_every_run(
        "StateFoundFirst",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
    // `x' \notin {x, x' = 1}` compares 1 with 0, then with TRUE
    let first = [serde_json::json!({"x": 0})];
    let want = Tlc::Successor(75, "next_evaluation", &first);
    assert_every_run("StateNextMixed", &[], &Expect::everywhere(want));
    assert_promoted("StateNextMixed", &want);
}

/// TLC normalizes a declared constant's cfg value before it evaluates anything, so a set it
/// cannot sort, such as `{1_x, 2_x}` of two differently typed model values, ends the run with
/// exit 255 even where the spec never reads it. The generator once compiled such a spec and
/// passed it
#[test]
fn a_cfg_set_tlc_cannot_sort_ends_every_run_at_startup() {
    let want = Tlc::ConfigValue("Attempted to compare model value 2_x with model value 1_x");
    assert_every_run("CfgUnsortable", &[], &Expect::everywhere(want));
}

/// A record of either of two field sets compared with, or sought among, values of another kind
/// (TLC 2026.11.28): exit 75 on the initial state, which every run reports, and `m \in [d ->
/// Nat]` is TRUE while `d` is the record's own field set
#[test]
fn a_record_of_several_field_sets_is_compared_as_tlc_compares_it() {
    let spec = |inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals\nCONSTANT P\nVARIABLES m, d\nTypeOK == m \\in [q : Nat] \\cup [who : P]\nInit == m = [q |-> 0] /\\ d = {{\"q\"}}\nNext == m' = [who |-> CHOOSE p \\in P : TRUE] /\\ d' = d\nInv == {inv}\n====\n"
        )
    };
    let cfg = "CONSTANT P = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n";
    for inv in ["m /= 0", "m \\notin Nat", "m # (d = {})"] {
        assert_verdict(inv, &spec(inv), cfg, &[], Verdict::Error(75));
    }
    let held = "m \\in [d -> Nat] \\/ m.who \\in P";
    assert_verdict(held, &spec(held), cfg, &[], Verdict::Ok(2, 3));

    // "val" is sought in Nat before the names x and z are compared
    let fields = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES m, s\nTypeOK == m \\in [a : {\"val\"}, x : Nat] \\cup [a : {\"val\"}, y : BOOLEAN]\nInit == m \\in {[a |-> \"val\", x |-> 0], [a |-> \"val\", y |-> TRUE]} /\\ s = {0}\nNext == UNCHANGED <<m, s>>\nInv == m \\notin [a : Nat, z : s]\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n";
    assert_verdict("fields", fields, cfg, &[], Verdict::Error(75));
}
