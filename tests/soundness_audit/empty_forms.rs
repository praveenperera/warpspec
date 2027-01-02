//! The forms of the empty function: TLC holds it as `<<>>`, as a function over a listed domain
//! or as one over an `IntervalValue`, and only the last stops `toRcd()`. The state encoding and
//! the constant universes keep only the value, so where the form read back is not the one
//! stored, the check stops with an error rather than taking it to be `<<>>`, and staging runs
//! again until the forms it read are the forms it stored

use crate::support::{Verdict, assert_interpreted_verdict, assert_verdict};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

fn spec(body: &str) -> String {
    format!("---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\n{body}\n====\n")
}

/// TLC stops each: exit 75 on the initial state, or 76 on the successor for the
/// record field. The empty interval reaches the function's domain through a state variable,
/// a quantifier, a function value, `CHOOSE` or a record field. A singleton set
/// that holds the function itself preserves its form. Every backend stops as TLC does on the
/// initial state, which the interpreter checks where a compiled search declines. Only the
/// interpreter answers the error past it
#[test]
fn a_dropped_interval_form_never_passes() {
    for (what, body, want) in [
        (
            "state variable set",
            "VARIABLE x\nInit == x = 2..1\nNext == x' = x\nInv == [i \\in x |-> 0] \\notin [a: {0}]",
            Verdict::ErrorTrace(75, "x", &["{}"]),
        ),
        (
            "quantified set",
            "VARIABLE x\nInit == x = 0\nNext == x' = 1\nInv == \\A s \\in {2..1} : [i \\in s |-> 0] \\notin [a: {0}]",
            FIRST,
        ),
        (
            "function value set",
            "VARIABLE x\nInit == x = 0\nNext == x' = 1\nInv == [i \\in ([j \\in {0} |-> 2..1])[0] |-> 0] \\notin [a: {0}]",
            FIRST,
        ),
        (
            "chosen set",
            "VARIABLE x\nInit == x = 0\nNext == x' = 1\nInv == [i \\in (CHOOSE s \\in {2..1} : TRUE) |-> 0] \\notin [a: {0}]",
            FIRST,
        ),
        (
            "record field switching to an interval",
            "VARIABLES x, r\nInit == x = 0 /\\ r = [f |-> {}]\nNext == x' = 1 /\\ r' = [f |-> 2..1]\nInv == [i \\in r.f |-> 0] \\notin [a: {0}]",
            Verdict::ErrorTrace(76, "x", &["0", "1"]),
        ),
    ] {
        assert_form(what, &spec(body), want);
    }
    assert_form(
        "interval-domain function in a stored set",
        &spec(
            "VARIABLES f\nInit == f = {[i \\in 2..1 |-> 0]}\nNext == f' = f\nInv == \\A x \\in f : x \\notin [a: {0}]",
        ),
        Verdict::ErrorTrace(75, "f", &["{<<>>}"]),
    );
}

/// Copying an interval-domain function one variable further per step reaches the invariant
/// only after four passes have each found a new form. TLC stops with exit 76 after 5
/// generated states (9 for eight links); the copies hold `<<>>` or the interval form by step,
/// which the interpreter follows and the compiled searches decline, and none passes on a model
/// staged before the forms settle
#[test]
fn a_copy_chain_settles_before_a_model_is_returned() {
    for (links, steps) in [
        (4usize, &["0", "1", "2", "3", "4"][..]),
        (8, &["0", "1", "2", "3", "4", "5", "6", "7", "8"]),
    ] {
        let vars: Vec<String> = (0..=links).map(|i| format!("v{i}")).collect();
        let init: Vec<String> = std::iter::once("v0 = [i \\in 2..1 |-> 0]".to_string())
            .chain(vars[1..].iter().map(|v| format!("{v} = <<>>")))
            .collect();
        let next: Vec<String> = std::iter::once("v0' = v0".to_string())
            .chain((1..=links).map(|i| format!("v{i}' = v{}", i - 1)))
            .collect();
        let body = format!(
            "VARIABLES {}, step\nInit == {} /\\ step = 0\nNext == {} /\\ step' = IF step < {links} THEN step + 1 ELSE step\nInv == step < {links} \\/ (v{links} \\notin [a: {{0}}])",
            vars.join(", "),
            init.join(" /\\ "),
            next.join(" /\\ "),
        );
        assert_interpreted_verdict(
            &format!("{links}-link copy chain"),
            &spec(&body),
            CFG,
            Verdict::ErrorTrace(76, "step", steps),
        );
    }
}

/// Where every value stored at a place has one form, its reads keep it: TLC passes the
/// listed `DOMAIN` of a named or stored `[i \in {} |-> 0]` (2 distinct, 3 generated with `x`,
/// 1 and 2 with `v`), and stops with exit 75 on an interval-domain function stored as a
/// record's field
#[test]
fn a_form_stored_alone_is_read_back() {
    assert_verdict(
        "named empty function's domain",
        &spec(
            "VARIABLE x\nInit == x = 0\nNext == x' = 1\nEmpty == [i \\in {} |-> 0]\nInv == [i \\in DOMAIN Empty |-> 0] \\notin [a: {0}]",
        ),
        CFG,
        &[],
        Verdict::Ok(2, 3),
    );
    assert_verdict(
        "stored empty function's domain",
        &spec(
            "VARIABLE v\nInit == v = [i \\in {} |-> 0]\nNext == v' = v\nInv == [i \\in DOMAIN v |-> 0] \\notin [a: {0}]",
        ),
        CFG,
        &[],
        Verdict::Ok(1, 2),
    );
    assert_form(
        "interval-domain function under a string key",
        &spec(
            "VARIABLE f\nInit == f = [k \\in {\"a\", \"b\"} |-> [i \\in 2..1 |-> 0]]\nNext == f' = f\nInv == f[\"a\"] \\notin [a: {0}]",
        ),
        Verdict::ErrorTrace(75, "f", &["[a |-> <<>>, b |-> <<>>]"]),
    );
}

/// Domain provenance for empty functions from `Permutations({})`, tuple-binder function
/// constructors, empty-domain function sets, and `<<>> @@ <<>>` (each confirmed against TLC):
/// `Permutations({})`, `[i, j \in 2..1 |-> i]`, `[{} -> {0}]`, and `<<>> @@ <<>>` build listed
/// `FcnRcdValue`s (exit 0, 2 distinct, 3 generated), whereas `[<<i, j>> \in (2..1) |-> i]` and
/// `[2..1 -> {0}]` keep an `IntervalValue` domain so `toRcd()` stops with exit 75
#[test]
fn empty_function_domain_provenance_matches_tlc() {
    let model = |expr: &str| {
        spec(&format!(
            "VARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 2\nInv == [i \\in {expr} |-> x] \\notin [a: {{0}}]"
        ))
    };
    for (what, expr, want) in [
        (
            "forms_domain_of_permutations",
            "DOMAIN (CHOOSE f \\in Permutations({}): TRUE)",
            Verdict::Ok(2, 3),
        ),
        (
            "forms_domain_of_function_tuple_bound",
            "DOMAIN [<<i, j>> \\in (2..1) |-> i]",
            FIRST,
        ),
        (
            "forms_domain_of_function_multi_bound",
            "DOMAIN [i, j \\in (2..1) |-> i]",
            Verdict::Ok(2, 3),
        ),
        (
            "forms_domain_of_empty_funcset_listed",
            "DOMAIN (CHOOSE f \\in [{} -> {0}]: TRUE)",
            Verdict::Ok(2, 3),
        ),
        (
            "forms_domain_of_empty_funcset_interval",
            "DOMAIN (CHOOSE f \\in [2..1 -> {0}]: TRUE)",
            FIRST,
        ),
        (
            "forms_domain_of_empty_atat",
            "DOMAIN (<<>> @@ <<>>)",
            Verdict::Ok(2, 3),
        ),
    ] {
        assert_form(what, &model(expr), want);
    }
}

/// `\cap` and `\` keep the form of the empty function the set they keep members of holds:
/// `[{} -> {0}]`'s and `[i \in {} |-> 0]`'s have a listed domain (exit 0, 2 distinct, 3
/// generated), while `[1..0 -> {0}]`'s and `<<>>` have an interval one whose `toRcd()` stops
/// TLC (exit 75, trace `x = 0`). A second `\cap` or `\` keeps the form the first one kept
#[test]
fn intersection_and_difference_keep_the_empty_function_form() {
    let model = |set: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nInv == [i \\in DOMAIN (CHOOSE f \\in ({set}): x = x) |-> x] \\notin [a: {{0}}]\n====\n"
        )
    };
    for (what, set, want) in [
        (
            "cap_listed_forms",
            r"[{} -> {0}] \cap {[i \in {} |-> 0]}",
            Verdict::Ok(2, 3),
        ),
        (
            "cap_listed_forms_swapped",
            r"{[i \in {} |-> 0]} \cap [{} -> {0}]",
            Verdict::Ok(2, 3),
        ),
        (
            "diff_listed_form",
            r"[{} -> {0}] \ {<<1>>}",
            Verdict::Ok(2, 3),
        ),
        ("cap_interval_form", r"[1..0 -> {0}] \cap {<<>>}", FIRST),
        ("diff_interval_form", r"[1..0 -> {0}] \ {<<1>>}", FIRST),
        (
            "cap_keeps_the_listed_right_members",
            r"[{} -> {0}] \cap {<<>>}",
            FIRST,
        ),
        (
            "cap_twice_keeps_the_listed_form",
            r"([{} -> {0}] \cap {[i \in {} |-> 0]}) \cap {[i \in {} |-> 0]}",
            Verdict::Ok(2, 3),
        ),
        (
            "diff_twice_keeps_the_listed_form",
            r"({[i \in {} |-> 0]} \ {<<1>>}) \ {<<1>>}",
            Verdict::Ok(2, 3),
        ),
        (
            "cap_after_diff_keeps_the_listed_form",
            r"(([{} -> {0}] \cap {[i \in {} |-> 0]}) \ {<<1>>}) \cap {[i \in {} |-> 0]}",
            Verdict::Ok(2, 3),
        ),
        (
            "diff_twice_keeps_the_interval_form",
            r"([1..0 -> {0}] \ {<<1>>}) \ {<<1>>}",
            FIRST,
        ),
    ] {
        assert_form(what, &model(set), want);
    }
}

/// An error on the initial state `x = 0`
const FIRST: Verdict = Verdict::ErrorTrace(75, "x", &["0"]);

/// Every run passes, or stops as TLC does converting an interval-domain function in the
/// initial state. Past it only the interpreter gives TLC's error
fn assert_form(what: &str, tla: &str, want: Verdict) {
    match want {
        Verdict::ErrorTrace(_, _, [_, _, ..]) => assert_interpreted_verdict(what, tla, CFG, want),
        _ => assert_verdict(what, tla, CFG, &[], want),
    }
}

/// Expected result on a two-state model, confirmed with TLC 2026.11.28
#[derive(Clone, Copy)]
enum FormResult {
    Pass,
    /// TLC raises exit 75 looking up a tuple's key or converting an interval-domain function
    Stops,
    /// [`FormResult::Stops`], where a compiled search finds no bound on the size of a stored
    /// set before it starts, which the default check answers through the interpreter
    Unbounded,
    /// TLC raises exit 75 choosing from an empty difference
    EmptyChoice,
}

fn check_form(body: &str, expected: FormResult) {
    use crate::harness::AUTO_COLD;
    use crate::support::{BACKENDS, Tlc, assert_report, check, modes, stopped_counts, write_spec};

    let dir = tempfile::tempdir().unwrap();
    let tla = format!("---- MODULE M ----\nEXTENDS Integers\n{body}\n====\n");
    let (spec, cfg) = write_spec(dir.path(), "M", &tla, CFG);
    for backend in BACKENDS {
        for mode in modes(dir.path(), backend) {
            let at = format!("{body} on {backend} {mode:?}");
            let want = match expected {
                FormResult::Pass => Tlc::Passed((2, 3, 2)),
                FormResult::Unbounded if backend != AUTO_COLD || !mode.is_empty() => {
                    Tlc::Stopped("generation")
                }
                FormResult::Stops | FormResult::Unbounded | FormResult::EmptyChoice => {
                    Tlc::Evaluation
                }
            };
            let (code, report) = check(&spec, &cfg, backend, &mode);
            let report = assert_report(&at, code, report, &want);
            if matches!(want, Tlc::Evaluation) {
                assert_eq!(stopped_counts(&report), (1, 1, 1), "{at}");
                assert_eq!(report["error"]["invariant"], "Inv", "{at}");
                let trace = report["trace"].as_array().expect("initial error trace");
                assert_eq!(trace.len(), 1, "{at}");
                assert_eq!(trace[0]["tla"]["x"], "0", "{at}");
                if matches!(expected, FormResult::EmptyChoice) {
                    assert_eq!(trace[0]["tla"]["s"], "{}", "{at}");
                }
            }
        }
    }
}

#[test]
fn except_selects_from_the_result_of_earlier_updates() {
    use FormResult::{Pass, Stops};
    for (inv, expected) in [
        (
            r#"[<<[i \in {} |-> x]>> EXCEPT ![1] = <<>>, ![1]["a"] = x] = << <<>> >>"#,
            Stops,
        ),
        (
            r#"[<<[i \in {} |-> x]>> EXCEPT ![1]["a"] = x] = << <<>> >>"#,
            Pass,
        ),
        (r#"[<< <<>> >> EXCEPT ![1]["a"] = x] = << <<>> >>"#, Stops),
        (
            r#"[[a |-> [i \in {} |-> x]] EXCEPT !.a = <<>>, !.a["a"] = x] = [a |-> <<>>]"#,
            Stops,
        ),
        (
            r#"[[j \in {1} |-> [i \in {} |-> x]] EXCEPT ![1] = <<>>, ![1]["a"] = x] = << <<>> >>"#,
            Stops,
        ),
        (
            r#"[<< <<[i \in {} |-> x]>> >> EXCEPT ![1] = << <<>> >>, ![1][1]["a"] = x] = << << <<>> >> >>"#,
            Stops,
        ),
        (
            r#"[[<<[i \in {} |-> x]>> EXCEPT ![1] = <<>>] EXCEPT ![1]["a"] = x] = << <<>> >>"#,
            Stops,
        ),
        (
            r#"[<<[i \in {} |-> x]>> EXCEPT ![1] = <<>>, ![1] = [@ EXCEPT !["a"] = x]] = << <<>> >>"#,
            Stops,
        ),
        (
            r#"[<<[i \in {} |-> x]>> EXCEPT ![1] = [@ EXCEPT !["a"] = x]] = << <<>> >>"#,
            Pass,
        ),
        (
            r"[<<{}>> EXCEPT ![1] = 1..0, ![1] = [i \in @ |-> x]][1] \notin [a: {0}]",
            Stops,
        ),
        (
            r"[[a |-> [i \in {} |-> x]] EXCEPT !.a = <<>>, !.a = [i \in DOMAIN @ |-> x]].a \notin [a: {0}]",
            Stops,
        ),
        (
            r"[i \in (<<DOMAIN <<>> >>)[1] |-> x] \notin [a: {0}]",
            Stops,
        ),
    ] {
        check_form(
            &format!("VARIABLE x\nInit == x = 0\nNext == x' = 1\nInv == {inv}"),
            expected,
        );
    }
}

#[test]
fn stored_forms_follow_all_arguments_and_domains() {
    use FormResult::{Pass, Stops, Unbounded};

    let choose = r"t = (CHOOSE f \in (S \cap {[i \in 1..0 |-> 0]}) : TRUE)";
    let from_domain = r"t = (CHOOSE f \in [DOMAIN S -> {0}] : TRUE)";
    let from_set = r"t = (CHOOSE f \in [S -> {0}] : TRUE)";
    let tuple = r"t = (CHOOSE f \in (S \cap {<<>>}) : TRUE)";
    let lazy = "[{} -> {0}]";
    let listed = r"{[i \in {} |-> 0]}";
    let function = r"[j \in {} |-> 0]";
    let converts = r"t \notin [a: {0}]";
    let domain = r"[i \in t |-> x] \notin [a: {0}]";
    let update = r#"[t EXCEPT !["a"] = x] = <<>>"#;
    for (selection, argument, inv, expected) in [
        (choose, lazy, converts, Stops),
        (choose, listed, converts, Pass),
        (
            r"t \in (S \cap {[i \in 1..0 |-> 0]})",
            lazy,
            converts,
            Stops,
        ),
        (
            r"t = (CHOOSE f \in ((DOMAIN S) \cap {[i \in 1..0 |-> 0]}) : TRUE)",
            r"[j \in [{} -> {0}] |-> 0]",
            converts,
            Stops,
        ),
        ("t = DOMAIN S", "<<>>", domain, Stops),
        ("t = DOMAIN S", function, domain, Pass),
        (from_domain, "<<>>", converts, Stops),
        (from_domain, function, converts, Pass),
        (from_set, "1..0", converts, Stops),
        (from_set, "{}", converts, Pass),
        (tuple, lazy, update, Stops),
        (tuple, listed, update, Pass),
    ] {
        check_form(
            &format!(
                r"VARIABLES x, t
Select(S) == {selection}
Init == x = 0 /\ Select({argument})
Next == x' = 1 /\ UNCHANGED t
Inv == {inv}"
            ),
            expected,
        );
    }

    // losing reducibility must propagate through both calls before trusting t
    check_form(
        &format!(
            r"VARIABLES x, t
Select(S) == {choose}
Pass(T) == Select(T)
Init == x = 0 /\ Pass({lazy})
Next == x' = 1 /\ UNCHANGED t
Inv == {converts}"
        ),
        Stops,
    );

    for (set, expected) in [(lazy, Unbounded), (listed, Pass)] {
        check_form(
            &format!(
                r"VARIABLES x, s, t
Init == x = 0 /\ s = {set} /\ t = (CHOOSE f \in (s \cap {{[i \in 1..0 |-> 0]}}) : TRUE)
Next == x' = 1 /\ UNCHANGED <<s, t>>
Inv == {converts}"
            ),
            expected,
        );
    }
}

#[test]
fn stored_intersections_and_differences_keep_the_enumerated_members() {
    use FormResult::{EmptyChoice, Pass, Stops, Unbounded};
    for (set, expected) in [
        (r"[{} -> {0}] \cap {[i \in 1..0 |-> 0]}", Stops),
        (r"{[i \in 1..0 |-> 0]} \cap [{} -> {0}]", Stops),
        (r"[1..0 -> {0}] \cap {[i \in {} |-> 0]}", Pass),
        (r"{[i \in {} |-> 0]} \cap {[i \in 1..0 |-> 0]}", Pass),
        (r"{[i \in 1..0 |-> 0]} \cap {[i \in {} |-> 0]}", Stops),
        (r"[{} -> {0}] \cap [1..0 -> {0}]", Pass),
        (r"[1..0 -> {0}] \cap [{} -> {0}]", Stops),
        (
            r"((<<[{} -> {0}]>>)[1]) \cap {[i \in 1..0 |-> 0]}",
            Unbounded,
        ),
        (r"[{} -> {0}] \ {[i \in 1..0 |-> 0]}", EmptyChoice),
        (r"{[i \in 1..0 |-> 0]} \ [{} -> {0}]", EmptyChoice),
        (r"[{} -> {0}] \ {<<1>>}", Pass),
        (r"{[i \in 1..0 |-> 0]} \ {<<1>>}", Stops),
    ] {
        check_form(
            &format!(
                "VARIABLES x, s\nInit == x = 0 /\\ s = ({set})\nNext == x' = 1 /\\ UNCHANGED s\nInv == (CHOOSE f \\in s : x = x) \\notin [a: {{0}}]"
            ),
            expected,
        );
    }
    check_form(
        r"VARIABLES x, s
Init == x = 0 /\ s = ((SUBSET {}) \cap {1..0})
Next == x' = 1 /\ UNCHANGED s
Inv == [i \in (CHOOSE d \in s : x = x) |-> x] \notin [a: {0}]",
        Stops,
    );
}
