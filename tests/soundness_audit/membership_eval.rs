//! Membership as TLC computes it: a listed set is searched in written order asking each
//! member whether it equals the value, a set TLC must normalize sorts its members and fails
//! where they do not compare, `Seq(S)` against `Seq(T)` compares their bases, and a typed
//! model value tested against `Nat`, `Int` or `STRING` is an error

use serde_json::{Value, json};

use crate::evaluation_order::{Answer, Decline, assert_answer, assert_verdict_declined};
use crate::membership::{EMPTY_INTERVAL, MIXED};
use crate::support::{BACKENDS, Verdict, assert_verdict, check_modes};

/// The module `M` checking `Inv == x = 0 /\ inv`, with the constants `a_A` and `u`
fn spec(inv: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, TLC, Sequences, TLCExt\nVARIABLE x\nInit == x = 0\nNext == x' = x\nCONSTANTS a_A, u\nInv == x = 0 /\\ ({inv})\n====\n"
    )
}

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS a_A = a_A u = u\n";

const ANY: Decline = Decline::Generation("unsupported feature: the operator Any");

/// TLC compares Any with the query before it finds the matching model value
/// (exit 0, 1 distinct, 2 generated)
#[test]
fn a_listed_member_is_asked_whether_it_equals_the_value() {
    assert_verdict_declined(
        "Any first",
        &spec("<<a_A>> \\in {<<Any>>, <<a_A>>, 0}"),
        CFG,
        ANY,
        Answer::passed((1, 2, 1)),
    );
}

/// TLC fails evaluating the invariant on the first state (exit 75) for each of these
#[test]
fn membership_errors_as_tlc_does() {
    for inv in [
        "<<{1, TRUE}>> \\in {<<{1, TRUE}>>}",
        "<<{1, TRUE}>> \\notin {<<{1}>>}",
        "\\A s \\in {{0, TRUE}, {0, FALSE}} : 0 \\in s",
        "\\A s \\in {{0, TRUE}, {0, TRUE}} : 0 \\in s",
        "\\E s \\in {{0, TRUE}, {1, TRUE}} : x \\in s",
    ] {
        initial_error(inv, &spec(inv), CFG, Decline::Incomparable);
    }
    let inv = "<<Seq({1})>> \\notin {<<Seq({TRUE})>>}";
    initial_error(inv, &spec(inv), CFG, Decline::InfiniteSet);
    for inv in [
        // a typed model value against a set of numbers or strings
        "a_A \\notin Nat",
        "a_A \\notin Int",
        "a_A \\notin STRING",
    ] {
        assert_verdict(inv, &spec(inv), CFG, &[], Verdict::Error(75));
    }
}

fn initial_error(name: &str, tla: &str, cfg: &str, why: Decline) {
    let trace = first_trace();
    assert_verdict_declined(name, tla, cfg, why, first(&trace));
}

/// The one initial state `x = 0`
fn first_trace() -> [Value; 1] {
    [json!({"x":"0"})]
}

/// TLC's error evaluating `Inv` on the one initial state of `trace`
fn first(trace: &[Value]) -> Answer<'_> {
    Answer::invariant_error(75, "Inv", (1, 1, 1), trace)
}

/// Asserts each backend and storage mode gives TLC's `want`
fn answered(what: &str, tla: &str, cfg: &str, want: Answer) {
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for (at, (code, v)) in check_modes(tla, cfg, &[], b) {
            assert_answer(&format!("{what} on {at}"), code, &v, &want);
        }
    }
}

const NON_SEQUENCE: Decline =
    Decline::Generation("a Seq membership test on a value without a sequence sort");

/// TLC tests set membership by asking `member.equals(query)` even inside aggregates:
/// `Any.equals(a_A)` is FALSE while `a_A.equals(Any)` stops with exit 75
#[test]
fn membership_uses_member_as_left_operand_in_aggregates() {
    let vary = |inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC, Sequences\nCONSTANTS a_A, a_B\nVARIABLES x, y\nInit == x = 0 /\\ y = a_A\nNext == x' = 1 /\\ y' = a_B\nInv == {inv}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS a_A = a_A a_B = a_B\n";
    for inv in [
        "<<y>> \\notin {<<Any>>}",
        "[f |-> y] \\notin {[f |-> Any]}",
        "{y} \\notin {{Any}}",
    ] {
        assert_verdict_declined(inv, &vary(inv), cfg, ANY, Answer::passed((2, 3, 2)));
    }
    let trace = [json!({"x":"0", "y":"a_A"})];
    assert_verdict_declined(
        "member Any then matching y violates",
        &vary("<<a_A>> \\notin {<<Any>>, <<y>>}"),
        cfg,
        ANY,
        Answer::violated_initially("Inv", &trace),
    );
    for inv in [
        "<<Any>> \\notin {<<y>>}",
        "[f |-> Any] \\notin {[f |-> y]}",
        "{Any} \\notin {{y}}",
    ] {
        assert_verdict_declined(
            inv,
            &vary(inv),
            cfg,
            ANY,
            Answer::invariant_error(75, "Inv", (1, 1, 1), &trace),
        );
    }
}

/// TLC checks record-set, function-set, and product membership in its interned field/key
/// order and short-circuits at the first field outside its set: later clashing fields are
/// not tested, while an earlier clashing field raises exit 75
#[test]
fn record_set_membership_follows_tlc_field_order_and_short_circuits() {
    let two_state = |inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nInv == {inv}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for inv in [
        "[zFirst |-> x + 1, aSecond |-> TRUE] \\notin [zFirst: {0}, aSecond: {0}]",
        "[zFirst |-> 1, aSecond |-> TRUE] \\notin [zFirst: {0}, aSecond: {0}]",
        "<<x + 1, TRUE>> \\notin ({0} \\X {0})",
        "[zFirst |-> x + 1, aSecond |-> TRUE] \\notin [{\"zFirst\", \"aSecond\"} -> {0}]",
    ] {
        assert_verdict(inv, &two_state(inv), cfg, &[], Verdict::Ok(2, 3));
    }
    for inv in [
        "[zFirst |-> TRUE, aSecond |-> x + 1] \\notin [zFirst: {0}, aSecond: {0}]",
        "[zFirst |-> TRUE, aSecond |-> 1] \\notin [zFirst: {0}, aSecond: {0}]",
        "<<TRUE, x + 1>> \\notin ({0} \\X {0})",
        "[zFirst |-> TRUE, aSecond |-> x + 1] \\notin [{\"zFirst\", \"aSecond\"} -> {0}]",
    ] {
        assert_verdict(inv, &two_state(inv), cfg, &[], Verdict::Error(75));
    }
}

/// Membership of a powerset in a powerset of a homogeneous set stays O(N log N) instead of
/// scanning every element pairwise
#[test]
fn nested_powerset_membership_stays_fast() {
    let tla = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = x\nASSUME (SUBSET (1..13)) \\in SUBSET {E \\in SUBSET (1..21) : \\A e \\in E : e <= 13}\n====\n";
    let cfg = "INIT Init\nNEXT Next\n";
    assert_verdict("nested powerset", tla, cfg, &[], Verdict::Ok(1, 2));
}

/// A packed sequence's membership in `S1 \X ... \X Sn`, `[D -> S]` and `Seq(S)` tests an
/// element only where the sequence is that long and every element before it was inside, as
/// TLC's `member` stops at a length that differs or the first element outside; a function set
/// compares the sequence's domain 1..Len(s) with D first, which stops on keys TLC cannot
/// compare. Checked against TLC 2.19
#[test]
fn packed_sequence_membership_tests_only_reached_elements() {
    let grow = |inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES s\nInit == s = <<2>>\nNext == s' = IF Len(s) = 1 THEN Append(s, 3) ELSE s\nInv == {inv}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for inv in ["s \\notin ({1} \\X {TRUE})", "s \\notin [1..2 -> {1}]"] {
        assert_verdict(inv, &grow(inv), cfg, &[], Verdict::Ok(2, 3));
    }
    // the second element is reached only in the second state, where `3 \in {TRUE}` stops TLC
    for inv in ["s \\notin ({2} \\X {TRUE})", "s \\notin [1..2 -> {TRUE}]"] {
        assert_verdict(
            inv,
            &grow(inv),
            cfg,
            &[],
            Verdict::ErrorTrace(76, "s", &["<<2>>", "<<2, 3>>"]),
        );
    }
    let inv = "s \\notin [{\"key\"} -> {2}]";
    assert_verdict(inv, &grow(inv), cfg, &[], Verdict::Error(75));
    let empty = "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES s\nInit == s \\in {<<>>, <<2>>}\nNext == s' = IF Len(s) = 0 THEN Append(s, 2) ELSE s\nInv == IF Len(s) = 0 THEN s \\in Seq({TRUE}) ELSE TRUE\n====\n";
    assert_verdict("empty sequence in Seq", empty, cfg, &[], Verdict::Ok(2, 4));
    let model = "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES s\nCONSTANTS a_A, u\nInit == s = <<u>>\nNext == s' = IF Len(s) = 1 THEN Append(s, a_A) ELSE s\nInv == s \\notin Seq(Nat)\n====\n";
    let model_cfg = "INIT Init\nNEXT Next\nCONSTANTS a_A = a_A u = u\nINVARIANT Inv\n";
    assert_verdict_declined(
        "untyped model value first in Seq(Nat)",
        model,
        model_cfg,
        Decline::Runner("unsupported construct in compiled model"),
        Answer::passed((2, 3, 2)),
    );
}

/// TLC's sets of functions take a value only as their own `member` converts it: `Seq(S)` a
/// function on exactly 1..n, `S1 \X S2` one too, finding any other function on integers
/// outside, `[f : S]` a function on strings, and `[D -> S]` any function whose domain equals
/// D, compared member by member. Any other value, and keys TLC cannot compare with D's, stop
/// it, and `x \in SUBSET S` compares each element of x with S's as `x \subseteq S` does.
/// Checked against TLC 2.19
#[test]
fn function_set_membership_converts_values_as_tlc_does() {
    let one = |inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES x\nInit == x = 0\nNext == x' = x\nInv == {inv}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for inv in [
        "[i \\in {2} |-> x] \\notin Seq({0})",
        "[field |-> x] \\notin Seq({0})",
    ] {
        assert_verdict_declined(
            inv,
            &one(inv),
            cfg,
            NON_SEQUENCE,
            Answer::invariant_error(75, "Inv", (1, 1, 1), &[]),
        );
    }
    for inv in [
        "[a |-> x, b |-> x] \\notin ({0} \\X {0})",
        "[i \\in {\"a\", \"b\"} |-> x] \\notin ({0} \\X {0})",
        "[a |-> x, b |-> x] \\notin ({x} \\X {x})",
        "[a |-> x] \\notin [1..1 -> {0}]",
        "x = 0 /\\ ([a |-> 1] \\notin [1..1 -> {0}])",
        "<<x>> \\notin [a: {x}]",
    ] {
        assert_verdict(inv, &one(inv), cfg, &[], Verdict::Error(75));
    }
    for inv in [
        "[i \\in {2, 3} |-> x] \\notin ({0} \\X {0})",
        "[i \\in {\"a\"} |-> x] \\in [a: {0}]",
        "x = 0 /\\ (<<>> \\notin [a: {0}])",
    ] {
        assert_verdict(inv, &one(inv), cfg, &[], Verdict::Ok(1, 2));
    }
    let mask = "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES x\nInit == x = {1}\nNext == x' = {2}\nInv == x \\notin SUBSET {TRUE}\n====\n";
    assert_verdict(
        "bitmask in SUBSET {TRUE}",
        mask,
        cfg,
        &[],
        Verdict::Error(75),
    );
}

/// TLC's `FcnRcdValue` built over an `IntervalValue` (`intv != null`, `domain == null`) returns
/// `null` from `toRcd()` even when the interval is empty (`2..1`, `1..0`, `1..x` at `x = 0`),
/// while `<<>>` (`TupleValue`) and `[i \in {} |-> x]` (`FcnRcdValue` with `domain != null`)
/// convert to `EmptyRcd` and return `FALSE` from `[a : S]` membership. `RecordValue.equals`
/// calls `rhs.toRcd()` before comparing lengths, so `[a |-> 0] # non_rcd` stops while the
/// reversed order returns `TRUE`. Checked against TLC 2.19
#[test]
fn empty_interval_function_to_rcd_and_to_tuple_match_tlc() {
    let two = |inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = IF x = 0 THEN 1 ELSE x\nInv == x \\in 0..1 /\\ ({inv})\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    let inv = "[a |-> 0] # [i \\in 2..1 |-> x]";
    let trace = [json!({"x":"0"})];
    let want = Answer::invariant_error(75, "Inv", (1, 1, 1), &trace);
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in check_modes(&two(inv), cfg, &[], backend) {
            assert_answer(&format!("{inv} on {mode}"), code, &v, &want);
        }
    }
    for inv in [
        "[a |-> 0] # <<0, 1>>",
        "[i \\in 2..1 |-> x] \\notin {[a |-> 0]}",
        "{[a |-> 0]} # {[i \\in 2..1 |-> 0]}",
    ] {
        initial_error(inv, &two(inv), cfg, Decline::Receiver("check equality of"));
    }
    // the run builds this function, so the compiled search declines as it reaches the comparison
    let inv = "[a |-> 0] # [i \\in 2..3 |-> x]";
    initial_error(
        inv,
        &two(inv),
        cfg,
        Decline::RuntimeReceiver("check equality of"),
    );
    let inv = "[i \\in 2..3 |-> x] \\notin Seq({0})";
    assert_verdict_declined(
        inv,
        &two(inv),
        cfg,
        NON_SEQUENCE,
        Answer::invariant_error(75, "Inv", (1, 1, 1), &[]),
    );
    for inv in [
        "[i \\in 2..1 |-> x] # [a |-> 0]",
        "[a |-> 0] # <<>>",
        "<<0, 1>> # [a |-> 0]",
    ] {
        assert_verdict_declined(
            inv,
            &two(inv),
            cfg,
            Decline::Receiver("check equality of"),
            Answer::passed((2, 3, 2)),
        );
    }
    let inv = "[i \\in 2..3 |-> x] \\notin ({0} \\X {0})";
    assert_verdict_declined(
        inv,
        &two(inv),
        cfg,
        Decline::Generation("membership of a function or dynamic value in a Cartesian product"),
        Answer::passed((2, 3, 2)),
    );
    for inv in [
        "<<>> \\notin [a: {0}]",
        "[i \\in {} |-> x] \\notin [a: {0}]",
        "[i \\in 2..1 |-> x] \\notin ({0} \\X {0})",
        "[i \\in 2..1 |-> x] \\in Seq({0})",
        "[i \\in (2..1) \\cup {} |-> x] \\notin [a: {0}]",
        "[i \\in DOMAIN [j \\in {} |-> 0] |-> x] \\notin [a: {0}]",
        "[i \\in 2..1, j \\in {1} |-> x] \\notin [a: {0}]",
        "([i \\in 2..1 |-> x] @@ <<>>) \\notin [a: {0}]",
        "(CHOOSE f \\in [{} -> {0}] : TRUE) \\notin [a: {0}]",
        "[i \\in 2..1 |-> x] = <<>>",
    ] {
        assert_verdict(inv, &two(inv), cfg, &[], Verdict::Ok(2, 3));
    }

    for inv in [
        "[i \\in 2..1 |-> x] \\notin [a: {0}]",
        "[i \\in 1..0 |-> x] \\notin [a: {0}]",
        "[i \\in 2..1 |-> 0] \\notin [a: {0}]",
        "[i \\in CASE x = 0 -> 2..1 [] OTHER -> {} |-> x] \\notin [a: {0}]",
        "LET D == 2..1 IN [i \\in D |-> x] \\notin [a: {0}]",
        "[i \\in {} \\cup (2..1) |-> x] \\notin [a: {0}]",
        "[i \\in DOMAIN <<>> |-> x] \\notin [a: {0}]",
        "[i \\in DOMAIN [j \\in 2..1 |-> 0] |-> x] \\notin [a: {0}]",
        "[[i \\in 2..1 |-> x] EXCEPT ![1] = 0] \\notin [a: {0}]",
        "(CHOOSE f \\in [2..1 -> {0}] : TRUE) \\notin [a: {0}]",
        "{[i \\in 2..1 |-> 0]} \\notin SUBSET [a: {0}]",
        "[r |-> [i \\in 2..1 |-> 0]] \\notin [r: [a: {0}]]",
    ] {
        initial_error(inv, &two(inv), cfg, EMPTY_INTERVAL);
    }
    for inv in [
        "[i \\in 1..x |-> 0] \\notin [a: {0}]",
        "[i \\in IF x = 0 THEN 2..1 ELSE {\"a\"} |-> x] \\in [a: {0, 1}]",
    ] {
        initial_error(inv, &two(inv), cfg, MIXED);
    }

    // Holds on x = 0 (`{}` has `domain != null`), stops on successor x = 1 (`2..1` has `intv != null`)
    assert_verdict_declined(
        "if domain switches to empty interval on successor",
        &two("[i \\in IF x = 0 THEN {} ELSE 2..1 |-> x] \\notin [a: {0}]"),
        cfg,
        EMPTY_INTERVAL,
        Answer::invariant_error(76, "Inv", (2, 2, 2), &[json!({"x":"0"}), json!({"x":"1"})]),
    );

    // Empty interval-domain function stored in a state variable or record field
    for (name, tla, why, state) in [
        (
            "var init empty interval",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE f\nInit == f = [i \\in 2..1 |-> 0]\nNext == f' = f\nInv == f \\notin [a: {0}]\n====\n",
            EMPTY_INTERVAL,
            json!({"f":"<<>>"}),
        ),
        (
            "var init record field empty interval",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE r\nInit == r = [f |-> [i \\in 2..1 |-> 0]]\nNext == r' = r\nInv == r \\notin [f: [a: {0}]]\n====\n",
            EMPTY_INTERVAL,
            json!({"r":"[f |-> <<>>]"}),
        ),
        (
            "var init funcset empty interval",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE f\nInit == f \\in [2..1 -> {0}]\nNext == f' = f\nInv == f \\notin [a: {0}]\n====\n",
            EMPTY_INTERVAL,
            json!({"f":"<<>>"}),
        ),
        (
            "var init empty interval then record",
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE f\nInit == f = [i \\in 2..1 |-> 0]\nNext == f' = [a |-> 0]\nInv == f \\notin [a: {0}]\n====\n",
            MIXED,
            json!({"f":"<<>>"}),
        ),
    ] {
        assert_verdict_declined(
            name,
            tla,
            cfg,
            why,
            Answer::invariant_error(75, "Inv", (1, 1, 1), &[state]),
        );
    }

    // the successor holds an interval function, so its record conversion fails
    let mixed = "---- MODULE M ----\nEXTENDS Integers\nVARIABLES f, s\nInit == f = <<>> /\\ s = 0\nNext == f' = [i \\in 2..1 |-> 0] /\\ s' = 1\nInv == f \\notin [a: {0}]\n====\n";
    assert_verdict_declined(
        "mixed empty tuple and empty interval var",
        mixed,
        cfg,
        EMPTY_INTERVAL,
        Answer::invariant_error(
            76,
            "Inv",
            (2, 2, 2),
            &[json!({"f":"<<>>","s":"0"}), json!({"f":"<<>>","s":"1"})],
        ),
    );
}

/// TLC tests `{} \in SUBSET {1, TRUE}` via `SubsetValue.member` (vacuously TRUE, exit 0) without
/// normalizing `{1, TRUE}`, and searches a literal listed set such as `{{}, {TRUE}, {1},
/// {TRUE, 1}}` in the order it was written. Checked against TLC 2.19
#[test]
fn empty_set_in_subset_of_mixed_set_matches_tlc() {
    let spec = |inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == {inv}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n";
    let reached = r"x = 1 \/ {} \in SUBSET {1, TRUE}";
    assert_verdict_declined(
        reached,
        &spec(reached),
        cfg,
        Decline::Incomparable,
        Answer::passed((1, 2, 1)),
    );
    // TLC searches a literal as it was written, meeting `{}` or `1` first
    for inv in [
        r"{{}} \in SUBSET (SUBSET {1, TRUE})",
        r"{} \in {{}, {TRUE, 1}}",
        r"LET S == {{}, {TRUE}, {1}, {TRUE, 1}} IN {} \in S",
        r"{1} \in SUBSET {1, TRUE}",
    ] {
        assert_verdict(inv, &spec(inv), cfg, &[], Verdict::Ok(1, 2));
    }
    for inv in [r"{2} \in SUBSET {1, TRUE}", r"{} \in {{TRUE, 1}, {}}"] {
        assert_verdict_declined(
            inv,
            &spec(inv),
            cfg,
            Decline::Incomparable,
            Answer::invariant_error(75, "Inv", (1, 1, 1), &[json!({"x": "0"})]),
        );
    }
}

/// Set filters over unsortable listed domains normalize their domain in TLC before filtering,
/// raising exit 75 at runtime (in subsets and products) and exit 10 in `ASSUME`, while a filter
/// over a lazy `SUBSET` stays lazy (exit 0)
#[test]
fn set_filter_normalization_and_union_membership_match_tlc() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let model = |extra: &str, inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC, Sequences\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 2\n{extra}\nInv == {inv}\n====\n"
        )
    };
    for (what, inv) in [
        (
            "lazy_subset_true",
            r"{0} \subseteq {i \in {0, TRUE} : x = x}",
        ),
        (
            "subset_filter_product_empty",
            r"{} \subseteq ({i \in {0, TRUE} : x = x} \X {})",
        ),
    ] {
        initial_error(what, &model("", inv), cfg, Decline::Incomparable);
    }
    let inv = r"{} \in {i \in SUBSET {0, TRUE} : x = x}";
    assert_verdict_declined(
        "filter_over_lazy_subset_stays_lazy",
        &model("", inv),
        cfg,
        Decline::Incomparable,
        Answer::passed((2, 3, 2)),
    );
    for (what, extra, inv, want) in [
        (
            "assume_lazy_filter",
            r"ASSUME {} \in SUBSET {i \in {1, TRUE} : FALSE}",
            "TRUE",
            Verdict::Error(10),
        ),
        (
            "filter_tests_only_the_requested_family",
            r"Families == {p \in SUBSET SUBSET (0..x) : IF p = {} THEN 1 \div 0 = 0 ELSE UNION p = {0}}",
            r"{{0}} \in Families",
            Verdict::Ok(2, 3),
        ),
        (
            "interval_union_true",
            "",
            r"TRUE \in (x..0 \cup {TRUE})",
            Verdict::Error(75),
        ),
        (
            "interval_union_right_true",
            "",
            r"TRUE \in ({TRUE} \cup x..0)",
            Verdict::Error(75),
        ),
        (
            "interval_union_empty_left",
            "",
            r"TRUE \in ((2..1) \cup {TRUE})",
            Verdict::Ok(2, 3),
        ),
        (
            "interval_union_subset_x0",
            "",
            r"{} \in ((x..0) \cup SUBSET {0})",
            Verdict::Error(75),
        ),
        (
            "interval_union_subset_x1",
            "",
            r"x = 0 \/ ({} \in ((x..0) \cup SUBSET {0}))",
            Verdict::Ok(2, 3),
        ),
        (
            "union_subset_true",
            "",
            r"TRUE \in ((SUBSET {0}) \cup {TRUE})",
            Verdict::Ok(2, 3),
        ),
    ] {
        assert_verdict(what, &model(extra, inv), cfg, &[], want);
    }
}

/// The module the r20 cases share: `x` goes from 0 to 1, `Pass` passes its argument through,
/// and `extra` holds further definitions
fn r20_model(extra: &str, inv: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nPass(v) == v\n{extra}\nInv == {inv}\n====\n"
    )
}

const R20_CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n";

/// TLC builds a union with a lazy operand as a lazy `SetCupValue`, also where the lazy set
/// reaches it through a name or an operator call, so `TRUE` is found in `{TRUE}` without
/// comparing it with `SUBSET {2}`'s members. Each passes with 2 distinct and 3 generated
/// states, confirmed with TLC 2026.11.28
#[test]
fn a_union_through_an_operator_or_name_stays_lazy() {
    for (what, extra, inv) in [
        (
            "union_through_an_operator",
            "",
            r"(x = x) /\ (TRUE \in (Pass(SUBSET {2}) \cup {TRUE}))",
        ),
        (
            "union_through_nested_operators",
            "",
            r"(x = x) /\ (TRUE \in (Pass(Pass(SUBSET {2})) \cup {TRUE}))",
        ),
        (
            "union_through_a_name",
            r"S == Pass(SUBSET {2})",
            r"(x = x) /\ (TRUE \in (S \cup {TRUE}))",
        ),
    ] {
        assert_verdict(
            what,
            &r20_model(extra, inv),
            R20_CFG,
            &[],
            Verdict::Ok(2, 3),
        );
    }
}

/// A union keeps a lazy operand lazy where the operand is a conditional whose arms are
/// lazy, a LET or an operator call, and where the union itself is named or returned by an
/// operator, so `TRUE` is found in `{TRUE}` without comparing it with a powerset's members.
/// A conditional with a lazy arm and a listed one is lazy only where the lazy arm is taken.
/// Each passes with 2 distinct and 3 generated states, while a listed `{1, 2}` arm is
/// searched for `3` after the lazy arm stops TLC on `x = 0` (exit 75, trace `x = 0`). Each
/// confirmed with TLC 2026.11.28
#[test]
fn a_union_through_a_conditional_let_or_name_stays_lazy() {
    let ok = Verdict::Ok(2, 3);
    let lazy =
        Decline::Identity("membership in a set whose lazy TLC form the syntax does not tell");
    for (what, extra, inv, why) in [
        (
            "union_if_either",
            "",
            r"TRUE \in ((IF x = 0 THEN SUBSET {2} ELSE {TRUE}) \cup {TRUE})",
            Decline::SetOrder,
        ),
        (
            "union_if_either_named",
            r"S(c) == IF c THEN SUBSET {2} ELSE {TRUE}",
            r"TRUE \in (LET T == S(x = 0) IN T \cup {TRUE})",
            lazy,
        ),
    ] {
        assert_verdict_declined(
            what,
            &r20_model(extra, inv),
            R20_CFG,
            why,
            Answer::passed((2, 3, 2)),
        );
    }
    let inv = r"3 \notin ((IF x = 0 THEN SUBSET {2} ELSE {1, 2}) \cup {4})";
    answered(
        "union_if_either_miss",
        &r20_model("", inv),
        R20_CFG,
        first(&first_trace()),
    );
    for (what, extra, inv, want) in [
        (
            "union_if",
            "",
            r"(x = x) /\ (TRUE \in ((IF x = 0 THEN SUBSET {2} ELSE SUBSET {3}) \cup {TRUE}))",
            ok,
        ),
        (
            "union_apply_if",
            r"S(c) == IF c THEN SUBSET {2} ELSE SUBSET {3}",
            r"TRUE \in (S(x = 0) \cup {TRUE})",
            ok,
        ),
        (
            "union_if_constant",
            "",
            r"(x = x) /\ (TRUE \in ((IF TRUE THEN SUBSET {2} ELSE SUBSET {3}) \cup {TRUE}))",
            ok,
        ),
        (
            "union_let",
            "",
            r"(x = x) /\ (TRUE \in ((LET S == SUBSET {2} IN S) \cup {TRUE}))",
            ok,
        ),
        (
            "union_alias_result",
            r"S == (SUBSET {2}) \cup {TRUE}",
            r"(x = x) /\ (TRUE \in S)",
            ok,
        ),
        (
            "union_param_result",
            r"F(A) == (SUBSET {A}) \cup {TRUE}",
            r"(x = x) /\ (TRUE \in F(2))",
            ok,
        ),
        (
            "union_nested_alias_result",
            r"S == (SUBSET {2}) \cup {TRUE}",
            r"(x = x) /\ (TRUE \in (S \cup (SUBSET {3})))",
            ok,
        ),
        (
            "union_cap",
            "",
            r"(x = x) /\ (TRUE \in (((SUBSET {2}) \cap (SUBSET {3})) \cup {TRUE}))",
            ok,
        ),
    ] {
        assert_verdict(what, &r20_model(extra, inv), R20_CFG, &[], want);
    }
}

/// A set of many tuples or records of one flat shape is searched without testing each
/// member for a comparison TLC cannot make, while a value of another shape still stops TLC
/// (exit 75, trace `x = 0`). The 4,096-pair set passes with 2 distinct and 3 generated
/// states. Each confirmed with TLC 2026.11.28
#[test]
fn membership_in_a_constant_set_of_one_shape_matches_tlc() {
    let inv = r"(x = x) /\ ([a |-> TRUE] \notin T)";
    initial_error(
        "record_wrong_kind",
        &r20_model("T == {[a |-> 1], [a |-> 2]}", inv),
        R20_CFG,
        Decline::SetOrder,
    );
    for (what, extra, inv, want) in [
        (
            "tuple_pairs",
            "T == { <<i, 0>> : i \\in 1..4096 }\nASSUME \\A i \\in 1..4096 : <<i, 0>> \\in T",
            r"(x = x) /\ (<<4097, 0>> \notin T)",
            Verdict::Ok(2, 3),
        ),
        (
            "tuple_vs_string",
            "T == {<<1, 0>>, <<2, 0>>}",
            r#"(x = x) /\ ("a" \notin T)"#,
            Verdict::ErrorTrace(75, "x", &["0"]),
        ),
        (
            "runtime_member",
            "T == {0, 1}",
            r"x \in T",
            Verdict::Ok(2, 3),
        ),
    ] {
        assert_verdict(what, &r20_model(extra, inv), R20_CFG, &[], want);
    }
}

/// TLC compares an untyped model value with a string but stops on a typed one,
/// even when the pair occurs inside a tuple in a record
#[test]
fn nested_model_values_keep_their_comparison_kind() {
    let module = |atom: &str| {
        spec(&format!(
            r#"[key |-> <<{atom}>>] \notin {{[key |-> <<"nil">>]}}"#
        ))
    };
    assert_verdict("u", &module("u"), CFG, &[], Verdict::Ok(1, 2));
    assert_verdict_declined(
        "a_A",
        &module("a_A"),
        CFG,
        Decline::Receiver("test membership of"),
        Answer::invariant_error(75, "Inv", (1, 1, 1), &[json!({"x": "0"})]),
    );
}

/// TLC removes the shorter record first and deadlocks when both packets are gone
#[test]
fn membership_in_a_variant_record_domain() {
    use serde_json::json;

    packet_deadlock(
        "PacketFields",
        (4, 5, 3),
        &[
            json!({"packets": [{"id": 0}, {"id": 1, "ack": true}]}),
            json!({"packets": [{"id": 1, "ack": true}]}),
            json!({"packets": []}),
        ],
    );
}

/// Testing membership reads the packet before the tag guard. Only a request has a low field
#[test]
fn a_later_filter_check_stays_behind_its_guard() {
    use serde_json::json;

    packet_deadlock(
        "GuardedPacket",
        (2, 2, 2),
        &[
            json!({"packets": [{"tag": "request", "low": 1}]}),
            json!({"packets": [{"tag": "answer", "data": [2], "count": 1}]}),
        ],
    );
}

fn packet_deadlock(name: &str, counts: (u64, u64, u64), trace: &[Value]) {
    use crate::harness::AUTO_COLD;
    use crate::support::{Tlc, assert_report, check, modes, stopped_counts};
    use std::path::Path;

    let dir = tempfile::tempdir().unwrap();
    let spec = Path::new("tests/specs").join(format!("{name}.tla"));
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        for mut args in modes(dir.path(), backend) {
            if !args.is_empty() && matches!(backend, "interp" | AUTO_COLD) {
                continue;
            }
            // either parent can reach the empty set, so compare in TLC's queue order
            args.extend(["--threads", "1"].map(String::from));
            let at = format!("{name} {backend} {args:?}");
            let (code, v) = check(&spec, &spec.with_extension("cfg"), backend, &args);
            let v = assert_report(&at, code, v, &Tlc::Deadlock(trace));
            assert_eq!(stopped_counts(&v), counts, "{at}: {v}");
        }
    }
}

#[test]
fn interval_past_max_set_size_is_walked_and_listing_matches_tlc() {
    use crate::harness::{AUTO_COLD, counts};
    use crate::support::{check, write_spec};

    let cfg = "INIT Init\nNEXT Next\n";
    let extra = [
        "--no-cache".to_string(),
        "--max-set-size".to_string(),
        "10".to_string(),
    ];

    let ok_tla = "---- MODULE Main ----\nEXTENDS Integers\nVARIABLE x\n\
        ASSUME (1..1000001) \\subseteq Nat\n\
        ASSUME ~((-1..12) \\subseteq Nat)\n\
        ASSUME (1..12) \\subseteq (0..12)\n\
        ASSUME ~((1..12) \\subseteq (2..12))\n\
        ASSUME (0..2147483647) \\subseteq (Nat \\cup STRING)\n\
        ASSUME (1..12) \\subseteq {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20}\n\
        ASSUME ~((1..22) \\subseteq {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20})\n\
        Init == x = 0\nNext == x' = x\n====\n";
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "Main", ok_tla, cfg);
    for backend in ["interp", AUTO_COLD, "jit"] {
        let (code, v) = check(&spec, &conf, backend, &extra);
        assert_eq!(code, Some(0), "sub_checks on {backend}: {v}");
        assert_eq!(v["result"], "ok", "sub_checks on {backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "sub_checks on {backend}: {v}");
    }

    let err_cases = [
        (
            "str_first",
            "---- MODULE Main ----\nEXTENDS Integers\nVARIABLE x\n\
             ASSUME (0..12) \\subseteq (STRING \\cup Nat)\n\
             Init == x = 0\nNext == x' = x\n====\n",
        ),
        (
            "list_past_bound",
            "---- MODULE Main ----\nEXTENDS Integers, FiniteSets\nVARIABLE x\n\
             ASSUME Cardinality({i \\in 1..12 : TRUE}) = 12\n\
             Init == x = 0\nNext == x' = x\n====\n",
        ),
    ];
    for (name, tla) in err_cases {
        let dir = tempfile::tempdir().expect("temp dir");
        let (spec, conf) = write_spec(dir.path(), "Main", tla, cfg);
        for backend in ["interp", AUTO_COLD, "jit"] {
            let (code, v) = check(&spec, &conf, backend, &extra);
            assert_eq!(code, Some(10), "{name} on {backend}: {v}");
            assert_eq!(v["error"]["kind"], "assumption", "{name} on {backend}: {v}");
        }
    }
}

#[test]
fn choose_and_set_equality_follow_tlc_value_order() {
    use crate::harness::{AUTO_COLD, counts};
    use crate::support::{check, write_spec};

    let cfg = "INIT Init\nNEXT Next\n";
    let wrap = |body: &str| {
        format!("---- MODULE Main ----\n{body}\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n")
    };
    let ok_cases = [
        (
            "tlcorder",
            wrap(
                r#"EXTENDS FiniteSets, Naturals
ASSUME (CHOOSE t \in {<<0, 0>>, <<1>>} : TRUE) = <<1>>
ASSUME (CHOOSE E \in SUBSET {1, 2} : 2 \in E) = {2}
ASSUME (CHOOSE r \in {[a |-> 0, b |-> 0], [z |-> 1]} : TRUE) = [z |-> 1]
ASSUME (CHOOSE f \in {[i \in {2, 3} |-> 0], [i \in {5} |-> 0]} : TRUE) = [i \in {5} |-> 0]
ASSUME (CHOOSE f \in {<<0, 0>>, [i \in {7} |-> 0]} : TRUE) = [i \in {7} |-> 0]
ASSUME [a |-> 0] = [i \in {"a"} |-> 0]
ASSUME Cardinality({[a |-> 0], [i \in {"a"} |-> 0]}) = 1
ASSUME Cardinality({[{} -> Nat], [{1} -> {0, 1}]} \cup {{<<0>>, <<1>>, <<2>>}, [{} -> Nat]}) = 3
ASSUME (CHOOSE S \in {{<<0>>}, [{} -> Nat], [{1} -> {0, 1}]} : TRUE) = {<<>>}"#,
            ),
        ),
        (
            "large",
            wrap(&format!(
                "EXTENDS Naturals\n{}",
                r#"ASSUME (CHOOSE S \in {(1..512) \X (1..256), (2..257) \X (1..512)} : TRUE) # {}"#
            )),
        ),
        (
            "forms",
            wrap(&format!(
                "EXTENDS Naturals\n{}",
                r#"ASSUME <<{0} \X {0}>> \in {<<{<<0, 0>>}>>, <<{<<1, 1>>, <<2, 2>>}>>}"#
            )),
        ),
    ];
    for (name, tla) in ok_cases {
        let dir = tempfile::tempdir().expect("temp dir");
        let (spec, conf) = write_spec(dir.path(), "Main", &tla, cfg);
        for backend in ["interp", AUTO_COLD, "jit"] {
            let (code, v) = check(&spec, &conf, backend, &["--no-cache".to_string()]);
            assert_eq!(code, Some(0), "{name} on {backend}: {v}");
            assert_eq!(v["result"], "ok", "{name} on {backend}: {v}");
            assert_eq!(counts(&v), (1, 2, 1), "{name} on {backend}: {v}");
        }
    }

    let lex_tla = wrap(r#"ASSUME (CHOOSE E \in SUBSET {1, 2} : 2 \in E) = {1, 2}"#);
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "Main", &lex_tla, cfg);
    for backend in ["interp", AUTO_COLD, "jit"] {
        let (code, v) = check(&spec, &conf, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(10), "lexorder on {backend}: {v}");
        assert_eq!(
            v["error"]["kind"], "assumption",
            "lexorder on {backend}: {v}"
        );
        let msg = v["error"]["message"].as_str().expect("error message");
        assert!(
            msg.contains("of module Main is false"),
            "lexorder on {backend}: {msg}"
        );
    }
}

#[test]
fn permutations_past_eight_elements_stay_described() {
    use crate::harness::{AUTO_COLD, counts};
    use crate::support::{check, write_spec};

    let tla = "---- MODULE Main ----\nEXTENDS Naturals, FiniteSets, TLC\nVARIABLE x\n\
        ASSUME <<1, 2, 3, 4, 5, 6, 7, 8, 9>> \\in Permutations(1..9)\n\
        ASSUME <<9, 2, 3, 4, 5, 6, 7, 8, 1>> \\in Permutations(1..9)\n\
        ASSUME ~(<<2, 2, 3, 4, 5, 6, 7, 8, 9>> \\in Permutations(1..9))\n\
        ASSUME Cardinality(Permutations({1, 2})) = 2\n\
        Init == x = 0\nNext == x' = x\n====\n";
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "Main", tla, "INIT Init\nNEXT Next\n");
    for backend in ["interp", AUTO_COLD, "jit"] {
        let (code, v) = check(&spec, &conf, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(0), "perms9 on {backend}: {v}");
        assert_eq!(v["result"], "ok", "perms9 on {backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "perms9 on {backend}: {v}");
    }
}

#[test]
fn powersets_take_one_form_across_representations() {
    use crate::harness::{AUTO_COLD, counts};
    use crate::support::{check, write_spec};

    let cfg = "INIT Init\nNEXT Next\n";
    let main = r#"EXTENDS Naturals, FiniteSets
ASSUME Cardinality({SUBSET {1}, {{}, {1}}}) = 1
ASSUME {E \in SUBSET (1..13) : TRUE} = SUBSET (1..13)
ASSUME Cardinality({{E \in SUBSET (1..13) : TRUE}, SUBSET (1..13)}) = 1
ASSUME (SUBSET {1}) \in SUBSET SUBSET {1, 2}
ASSUME Cardinality({{E \in SUBSET [a : 1..21] : \A e \in E : e.a = 1}, SUBSET [a : {1}]}) = 1
ASSUME (SUBSET (1..13)) \in SUBSET {E \in SUBSET (1..21) : \A e \in E : e <= 13}"#;
    let ok_tla =
        format!("---- MODULE Main ----\n{main}\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n");
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "Main", &ok_tla, cfg);
    for backend in ["interp", AUTO_COLD, "jit"] {
        let (code, v) = check(&spec, &conf, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(0), "powersets on {backend}: {v}");
        assert_eq!(v["result"], "ok", "powersets on {backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "powersets on {backend}: {v}");
    }

    let diff_body = "EXTENDS Naturals\nASSUME SUBSET (1..13) = SUBSET (1..14)";
    let diff_tla = format!(
        "---- MODULE Main ----\n{diff_body}\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n"
    );
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "Main", &diff_tla, cfg);
    for backend in ["interp", AUTO_COLD, "jit"] {
        let (code, v) = check(&spec, &conf, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(10), "powersetsdiffer on {backend}: {v}");
        assert_eq!(
            v["error"]["kind"], "assumption",
            "powersetsdiffer on {backend}: {v}"
        );
        let msg = v["error"]["message"].as_str().expect("error message");
        assert!(
            msg.contains("of module Main is false"),
            "powersetsdiffer on {backend}: {msg}"
        );
    }
}

#[test]
fn sort_seq_follows_tlc_insertion_sort_order() {
    use crate::harness::{AUTO_COLD, counts};
    use crate::support::{check, write_spec};

    let tla = r#"---- MODULE Main ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME SortSeq(<<3, 1, 2, 1>>, <) = <<1, 1, 2, 3>>
ASSUME SortSeq(<<<<1, "a">>, <<0, "b">>, <<1, "c">>>>, LAMBDA a, b : a[1] <= b[1]) = <<<<0, "b">>, <<1, "c">>, <<1, "a">>>>
Init == x = 0
Next == x' = x
====
"#;
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "Main", tla, "INIT Init\nNEXT Next\n");
    for backend in ["interp", AUTO_COLD, "jit"] {
        let (code, v) = check(&spec, &conf, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(0), "sortseq on {backend}: {v}");
        assert_eq!(v["result"], "ok", "sortseq on {backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "sortseq on {backend}: {v}");
    }
}
