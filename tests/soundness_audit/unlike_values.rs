//! Values of different kinds that TLC never compares, and those it does. A set such as
//! `{FALSE, 1}` has no order, which is an error only where TLC sorts the set: not in a product
//! with an empty factor, but always in a state or a VIEW it fingerprints. Each answer is TLC's

use crate::gen_error_class::Answer;
use crate::harness::AUTO_COLD;
use crate::support::{check, check_modes, write_spec};

struct Case {
    init: &'static str,
    next: &'static str,
    inv: &'static str,
    /// The VIEW, or nothing without one
    view: &'static str,
    exit: i32,
    /// Distinct states, generated states and depth
    counts: (u64, u64, u64),
    trace: &'static [&'static str],
}

fn answers(case: Case) {
    let Case {
        init,
        next,
        inv,
        view,
        exit,
        counts,
        trace,
    } = case;
    let (defined, named) = match view {
        "" => (String::new(), ""),
        view => (format!("View == {view}\n"), "VIEW View\n"),
    };
    let tla = format!(
        "---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\nCONSTANT m\nVARIABLES x, y\nInit == {init}\nNext == {next}\nInv == {inv}\n{defined}====\n"
    );
    let cfg = format!(
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT m = m\nCHECK_DEADLOCK FALSE\n{named}"
    );
    let answer = Answer::new(exit, counts).trace(trace);
    let what = format!("{next} {inv} {view}");
    let dir = tempfile::tempdir().expect("a temp dir");
    let (spec, conf) = write_spec(dir.path(), "M", &tla, &cfg);
    let run = |backend: &str, extra: &[String]| {
        let (code, v) = check(&spec, &conf, backend, extra);
        answer.assert_on(backend, &format!("{what} on {backend} {extra:?}"), code, &v);
    };
    for backend in ["rustc", AUTO_COLD, "interp"] {
        run(backend, &[]);
    }
    if view.is_empty() {
        for (at, (code, v)) in check_modes(&tla, &cfg, &[], "jit") {
            answer.assert_on("jit", &format!("{what} on {at}"), code, &v);
        }
    } else {
        // --compact takes no VIEW
        let spill = dir.path().join("spill").display().to_string();
        run("jit", &[]);
        run("jit", &["--spill".into(), spill]);
    }
}

crate::support::case_tests! {
    /// `{FALSE, 1}` has no order, yet TLC lists no factor of a set of functions, tuples or records
    /// one of whose factors is empty
    an_empty_factor_is_found_before_any_is_sorted, answers;
    product_equal => Case { init: r"x = 1 /\ y = 0", next: "UNCHANGED <<x, y>>", inv: r"{} = ({FALSE, x} \X {})", view: "", exit: 0, counts: (1, 2, 1), trace: &[] },
    functions_equal => Case { init: r"x = 1 /\ y = 0", next: "UNCHANGED <<x, y>>", inv: "[{FALSE, x} -> {}] = {}", view: "", exit: 0, counts: (1, 2, 1), trace: &[] },
    records_counted => Case { init: r"x = 1 /\ y = 0", next: "UNCHANGED <<x, y>>", inv: "Cardinality([a : {FALSE, x}, b : {}]) < 2", view: "", exit: 0, counts: (1, 2, 1), trace: &[] },
    triples_searched => Case { init: r"x = 1 /\ y = 0", next: "UNCHANGED <<x, y>>", inv: r"~ \E z \in ({FALSE, x} \X {FALSE, x} \X {}) : z = 5", view: "", exit: 0, counts: (1, 2, 1), trace: &[] },
    empty_at_run_time => Case { init: r"x = 1 /\ y = 0", next: "UNCHANGED <<x, y>>", inv: r"({FALSE, x} \X (1..y)) \subseteq {5}", view: "", exit: 0, counts: (1, 2, 1), trace: &[] },
    functions_included => Case { init: r"x = 1 /\ y = 0", next: "UNCHANGED <<x, y>>", inv: r"[{FALSE, 1} -> {}] \subseteq {5}", view: "", exit: 0, counts: (1, 2, 1), trace: &[] },
    functions_member => Case { init: r"x = 1 /\ y = 0", next: "UNCHANGED <<x, y>>", inv: r"[{FALSE, x} -> {}] \in {{}, {5}}", view: "", exit: 0, counts: (1, 2, 1), trace: &[] },
    functions_mapped => Case { init: r"x = 1 /\ y = 0", next: "UNCHANGED <<x, y>>", inv: r"{1 : z \in [{FALSE, x} -> {}]} # {3}", view: "", exit: 0, counts: (1, 2, 1), trace: &[] },
    product_stored => Case { init: r"x = 1 /\ y = {}", next: r"x' = x /\ y' = ({FALSE, 1} \X {})", inv: "TRUE", view: "", exit: 0, counts: (1, 2, 1), trace: &[] },
    records_stored => Case { init: r"x = 1 /\ y = {}", next: r"x' = x /\ y' = [a : {FALSE, x}, b : {}]", inv: "TRUE", view: "", exit: 0, counts: (1, 2, 1), trace: &[] },
    one_member_has_one_order => Case { init: r"x = 1 /\ y = 0", next: "UNCHANGED <<x, y>>", inv: r"([{} -> {FALSE, x}] \cup {{1}}) # {3}", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 1, y = 0"] },
    no_factor_is_empty => Case { init: r"x = 1 /\ y = 0", next: "UNCHANGED <<x, y>>", inv: r"({FALSE, x} \X {1}) # {3}", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 1, y = 0"] },
}

crate::support::case_tests! {
    /// Members of different kinds do not compare, whichever of them TLC sorts first
    a_union_of_unlike_members_fails_where_tlc_sorts_it, answers;
    tuple_record_and_set => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 5 /\ y' = y", inv: "Cardinality(UNION {{<<x>>}, {[a |-> x]}, {{x}}}) = 3", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    set_record_and_tuple => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 5 /\ y' = y", inv: "Cardinality(UNION {{{x}}, {[a |-> x]}, {<<x>>}}) = 3", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    record_and_tuple => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 5 /\ y' = y", inv: r"Cardinality({<<x>>} \cup {[a |-> x]}) = 2", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    within_a_record => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 5 /\ y' = y", inv: "Cardinality(UNION {{[b |-> <<x>>]}, {[b |-> [a |-> x]]}, {[b |-> {x}]}}) = 3", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    within_a_set => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 5 /\ y' = y", inv: "Cardinality(UNION {{{<<x>>}}, {{[a |-> x]}}, {{{x}}}}) = 3", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    member_of_it => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 5 /\ y' = y", inv: r"<<x>> \in UNION {{<<x>>}, {[a |-> x]}, {{x}}}", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    after_two_states => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 5 /\ y' = y", inv: r"x < 2 \/ Cardinality(UNION {{<<x>>}, {[a |-> x]}, {{x}}}) = 3", view: "", exit: 76, counts: (3, 3, 3), trace: &["x = 0, y = 0", "x = 1, y = 0", "x = 2, y = 0"] },
}

crate::support::case_tests! {
    /// `[a |-> x, b |-> 0]` fails to compare itself with the shorter `<<x>>`, which TLC asks it
    /// to do only where it sorts the two in that order
    a_record_after_a_shorter_tuple_fails_a_sort, answers;
    counted => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: "Cardinality({<<x>>, [a |-> x, b |-> 0]}) = 2", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    counted_record_first => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: "Cardinality({[a |-> x], <<x, 0>>}) = 2", view: "", exit: 0, counts: (4, 5, 4), trace: &[] },
    searched => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r"<<x>> \in {<<x>>, [a |-> x, b |-> 0]}", view: "", exit: 0, counts: (4, 5, 4), trace: &[] },
    keys_of_an_applied_function => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r"[k \in {<<x>>, [a |-> x, b |-> 0]} |-> 5][<<x>>] = 5", view: "", exit: 0, counts: (4, 5, 4), trace: &[] },
    keys_of_a_listed_function => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r"TLCEval([k \in {<<x>>, [a |-> x, b |-> 0]} |-> 5])[<<x>>] = 5", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    stored => Case { init: r"x = 0 /\ y = {}", next: r"x' = (x + 1) % 4 /\ y' = {<<x>>, [a |-> x, b |-> 0]}", inv: "TRUE", view: "", exit: 75, counts: (1, 2, 1), trace: &["x = 0, y = {}"] },
}

crate::support::case_tests! {
    /// TLC counts a successor that holds a set it cannot sort, and then fails to fingerprint it
    a_successor_is_sorted_after_its_constraints, answers;
    or_a_number => Case { init: r"x = 0 /\ y = 0", next: r"x' = (IF x = 0 THEN {FALSE, 1} ELSE 5) /\ y' = y", inv: "TRUE", view: "", exit: 75, counts: (1, 2, 1), trace: &["x = 0, y = 0"] },
    or_a_model_value => Case { init: r"x = m /\ y = 0", next: r"x' = (IF x = m THEN {FALSE, 1} ELSE x) /\ y' = y", inv: "TRUE", view: "", exit: 75, counts: (1, 2, 1), trace: &["x = m, y = 0"] },
    or_empty => Case { init: r"x = {} /\ y = 0", next: r"x' = (IF x = {} THEN {FALSE, 1} ELSE {}) /\ y' = y", inv: "TRUE", view: "", exit: 75, counts: (1, 2, 1), trace: &["x = {}, y = 0"] },
    in_a_tuple_of_one_step => Case { init: r"x = 0 /\ y = 0", next: r"\E z \in {1, m} : x' = (IF z = 1 THEN <<{FALSE, 1}>> ELSE m) /\ y' = y", inv: "TRUE", view: "", exit: 75, counts: (2, 3, 2), trace: &["x = 0, y = 0"] },
    beside_a_variable => Case { init: r"x \in {0, 1} /\ y = 0", next: r"x' = x /\ y' = <<{FALSE, 1}, x>>", inv: "TRUE", view: "", exit: 75, counts: (2, 3, 1), trace: &["x = 0, y = 0"] },
    outside_the_view => Case { init: r"x = 0 /\ y = {}", next: r"x < 3 /\ x' = x + 1 /\ y' = {FALSE, 1}", inv: "TRUE", view: "x", exit: 75, counts: (1, 2, 1), trace: &["x = 0, y = {}"] },
}

crate::support::case_tests! {
    /// TLC sorts the whole value of the VIEW, whatever the VIEW reads of it
    a_view_is_sorted_whole, answers;
    in_a_tuple => Case { init: r"x \in {0, 1} /\ y = 0", next: r"x' = 1 /\ y' = y", inv: "TRUE", view: "<<{FALSE, 1}, x>>", exit: 75, counts: (0, 1, 1), trace: &["x = 0, y = 0"] },
    in_a_record => Case { init: r"x \in {0, 1} /\ y = 0", next: r"x' = 1 /\ y' = y", inv: "TRUE", view: "<<x, [a |-> {FALSE, 1}]>>", exit: 75, counts: (0, 1, 1), trace: &["x = 0, y = 0"] },
    empty_product => Case { init: r"x \in {0, 1} /\ y = 0", next: r"x' = 1 /\ y' = y", inv: "TRUE", view: r"<<x, {FALSE, 1} \X {}>>", exit: 0, counts: (2, 4, 1), trace: &[] },
    of_stored_maps => Case { init: r"x = <<>> /\ y = 0", next: r"y' = (y + 1) % 2 /\ \E k \in {1, 2} : \E v \in {m, <<k>>} : x' = [z \in DOMAIN x \cup {k} |-> IF z = k THEN v ELSE x[z]]", inv: "TRUE", view: "<<x, y>>", exit: 0, counts: (17, 69, 4), trace: &[] },
}

crate::support::case_tests! {
    /// `EXCEPT` on a member of a set in the state
    an_update_of_a_member_reads_its_own_keys, answers;
    absent_field => Case { init: r#"x \in {{[t |-> "a"]}, {[t |-> "b", q |-> 0]}} /\ y = 0"#, next: r"x' = {[z EXCEPT !.q = 1] : z \in x} /\ y' = y", inv: "TRUE", view: "", exit: 0, counts: (3, 5, 2), trace: &[] },
    two_fields => Case { init: r#"x \in {{[t |-> "a"]}, {[t |-> "b", q |-> 0]}} /\ y = 0"#, next: r#"x' = {[z EXCEPT !.q = 1, !.t = "w"] : z \in x} /\ y' = y"#, inv: "TRUE", view: "", exit: 0, counts: (4, 6, 2), trace: &[] },
    one_member_replaced => Case { init: r#"x = {[t |-> "a", q |-> 0], [t |-> "b"]} /\ y = 0"#, next: r"\E z \in x : x' = (x \ {z}) \cup {[z EXCEPT !.q = 1]} /\ y' = y", inv: "TRUE", view: "", exit: 0, counts: (2, 5, 2), trace: &[] },
    string_key_of_a_sequence => Case { init: r"x = {[i \in 1..2 |-> i]} /\ y = 0", next: r#"x' = {[z EXCEPT !["a"] = 9] : z \in x} /\ y' = y"#, inv: "TRUE", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = {<<1, 2>>}, y = 0"] },
    set_key_of_a_sequence => Case { init: r"x = {[i \in 1..2 |-> i]} /\ y = 0", next: r"x' = {[z EXCEPT ![{}] = 9] : z \in x} /\ y' = y", inv: "TRUE", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = {<<1, 2>>}, y = 0"] },
}

crate::support::case_tests! {
    /// An error that prints a set sorts the set first, so where the set has no order TLC reports
    /// the sort, whose exit is not that of the module's own error
    an_error_that_prints_a_set_sorts_it_first, answers;
    length => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = Len({x, TRUE})", inv: "TRUE", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    length_of_a_set_with_an_order => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = Len({0, 5})", inv: "TRUE", view: "", exit: 255, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    length_of_a_function => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = Len(0 :> x)", inv: "TRUE", view: "", exit: 255, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    length_of_nested => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = Len({{x}, {TRUE}})", inv: "TRUE", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    length_of_functions => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = Len([{x, TRUE} -> {1}])", inv: "TRUE", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    head => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = Head({x, TRUE})", inv: "TRUE", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    tail => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = Tail({x, TRUE})", inv: "TRUE", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    append => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = Append({x, TRUE}, 1)", inv: "TRUE", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    merge => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = ((1 :> 1) @@ {x, TRUE})", inv: "TRUE", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    slice_past_the_end => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = SubSeq(<<{x, TRUE}>>, 2, 3)", inv: "TRUE", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    appended_member => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = Len(Append(<<>>, {x, TRUE}))", inv: "TRUE", view: "", exit: 0, counts: (5, 6, 5), trace: &[] },
}

crate::support::case_tests! {
    /// TLC keeps a domain, a set of functions and a function's keys as written until it lists
    /// them, and only then is a set such as `{0, "a"}` an error
    a_set_tlc_never_lists_needs_no_order, answers;
    domain_beside_what_is_read => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r#"<<DOMAIN [z \in {x, "a"} |-> 1], 2>>[2] = 2"#, view: "", exit: 0, counts: (4, 5, 4), trace: &[] },
    domain_in_an_unread_field => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r#"[a |-> DOMAIN [z \in {x, "a"} |-> 1], b |-> x].b = x"#, view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    domain_that_is_read => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r#"<<DOMAIN [z \in {x, "a"} |-> 1], 2>>[1] = {x, "a"}"#, view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    functions_to_one_value => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: "Cardinality([{x, TRUE} -> {1}]) = 1", view: "", exit: 0, counts: (4, 5, 4), trace: &[] },
    functions_to_two_values => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: "Cardinality([{x, TRUE} -> {1, 2}]) = 4", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    filtered_sets => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r#"{s \in {{x, 1}, {"a"}} : "a" \in s} = {{"a"}}"#, view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    filtered_empty_sets => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r"{s \in {{}, {{}}} \cup {{x}} : s # {x}} = {{}, {{}}}", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
}

crate::support::case_tests! {
    /// `f @@ g` asks each key of `g` whether it equals one of `f`, and lists neither domain
    merged_keys_compare_as_any_two_values, answers;
    unlike_keys => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r#"((x :> 1) @@ ("a" :> 2)) # <<>>"#, view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    unlike_keys_reversed => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r#"(("a" :> 2) @@ (x :> 1)) # <<>>"#, view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    tuple_and_record => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: "((<<x>> :> 5) @@ ([a |-> x, b |-> 0] :> 5)) # <<>>", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    model_value => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: "((m :> 1) @@ (x :> 2))[x] = 2", view: "", exit: 0, counts: (4, 5, 4), trace: &[] },
    injective => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r"x < 2 \/ Cardinality(DOMAIN ((20 :> x) @@ (10 :> TRUE))) = 2", view: "", exit: 0, counts: (4, 5, 4), trace: &[] },
    tuples_of_two_lengths => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: "((<<x>> :> 1) @@ (<<x, TRUE>> :> 2))[<<x>>] = 1", view: "", exit: 0, counts: (4, 5, 4), trace: &[] },
}

crate::support::case_tests! {
    /// TLC compares two described sets that it has not listed by the sets they are made of, and a
    /// listed one member by member. Both meet the same two values of unlike kinds here
    described_sets_compare_as_what_they_are_made_of, answers;
    functions => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: "(IF x = 0 THEN [1..1 -> 0..1] ELSE [1..1 -> BOOLEAN]) # [1..1 -> BOOLEAN]", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    functions_reversed => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: "[1..1 -> BOOLEAN] # (IF x = 0 THEN [1..1 -> 0..1] ELSE [1..1 -> BOOLEAN])", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    functions_later => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: "(IF x = 0 THEN [1..1 -> 0..1] ELSE [1..1 -> BOOLEAN]) # [1..1 -> {5, 6}]", view: "", exit: 76, counts: (2, 2, 2), trace: &["x = 0, y = 0", "x = 1, y = 0"] },
    functions_on_other_keys => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r#"(IF x = 0 THEN [{"a", "b"} -> {1}] ELSE [{"a", "c"} -> {1}]) # [{"a", "b"} -> {TRUE}]"#, view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    records => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: "(IF x = 0 THEN [a : 0..1] ELSE [a : BOOLEAN]) # [a : BOOLEAN]", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    records_second_field => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: "(IF x = 0 THEN [a : {1}, b : {1, 2}] ELSE [a : {2}, b : {1, 2}]) # [a : {1}, b : BOOLEAN]", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    records_of_other_names => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r#"[b : {"bad"}, a : {1}] # [b : {0}, c : {1}]"#, view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    records_of_another_first_name => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r#"[a : {"bad"}, b : {1}] # [b : {0}, c : {1}]"#, view: "", exit: 0, counts: (4, 5, 4), trace: &[] },
    tuples => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r"(IF x = 0 THEN (1..1) \X (0..1) ELSE (1..1) \X BOOLEAN) # ((1..1) \X BOOLEAN)", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    subsets => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: "(IF x = 0 THEN SUBSET (0..1) ELSE SUBSET BOOLEAN) # SUBSET BOOLEAN", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    subsets_of_functions => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: "(IF x = 0 THEN SUBSET [1..1 -> {1, 2}] ELSE SUBSET [1..1 -> {1, 3}]) # SUBSET [1..1 -> {TRUE, FALSE}]", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    functions_to_subsets => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: "(IF x = 0 THEN [1..1 -> SUBSET {1, 2}] ELSE [1..1 -> SUBSET {1}]) # [1..1 -> SUBSET BOOLEAN]", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    subsets_of_nothing => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: "(IF x = 0 THEN SUBSET {} ELSE SUBSET {1}) # SUBSET {TRUE}", view: "", exit: 76, counts: (2, 2, 2), trace: &["x = 0, y = 0", "x = 1, y = 0"] },
}

crate::support::case_tests! {
    /// A constant function whose keys sort only in the order it was written in
    a_constant_keeps_the_order_of_its_keys, answers;
    in_a_set => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r"LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2) IN (IF x = 0 THEN {f} ELSE {}) = {} \/ TRUE", view: "", exit: 0, counts: (4, 5, 4), trace: &[] },
    chosen => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r"LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2) IN (IF x = 0 THEN f ELSE <<1>>) = <<1>> \/ TRUE", view: "", exit: 0, counts: (4, 5, 4), trace: &[] },
    beside_a_value => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r"LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2) IN (IF x = 0 THEN <<f, 1>> ELSE <<1, 2>>)[2] \in {1, 2}", view: "", exit: 0, counts: (4, 5, 4), trace: &[] },
    applied => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r"LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2) IN (IF x = 0 THEN f ELSE <<1>>)[IF x = 0 THEN <<>> ELSE 1] \in {1, 2}", view: "", exit: 0, counts: (4, 5, 4), trace: &[] },
    against_a_number => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 4 /\ y' = y", inv: r"LET f == ([a |-> 1] :> 1) @@ (<<>> :> 2) IN (IF x = 0 THEN {f} ELSE {{}}) # {5}", view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
}

crate::support::case_tests! {
    /// TLC keeps a set of functions, records, tuples or subsets as written, and sorts the sets it
    /// is made of only to list it
    a_described_set_fails_once_listed, answers;
    beside => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"<<(SUBSET {x, "a"}), 2>>[2] = 2"#, view: "", exit: 0, counts: (3, 4, 3), trace: &[] },
    beside_a_known_one => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"<<SUBSET {1, "a"}, 2>>[2] = 2"#, view: "", exit: 0, counts: (3, 4, 3), trace: &[] },
    in_a_field => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"[a |-> [{1} -> {x, "a"}], b |-> x].b = x"#, view: "", exit: 0, counts: (3, 4, 3), trace: &[] },
    appended => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"Len(Append(<<>>, [{x, "a"} -> {1}])) = 1"#, view: "", exit: 0, counts: (3, 4, 3), trace: &[] },
    chosen => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"Len(<<IF x = 0 THEN [a : {x, "a"}] ELSE {}>>) = 1"#, view: "", exit: 0, counts: (3, 4, 3), trace: &[] },
    alone_in_a_set => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"Cardinality({({x, "a"} \X {1})}) = 1"#, view: "", exit: 0, counts: (3, 4, 3), trace: &[] },
    of_subsets => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"Len(<<SUBSET (SUBSET {x, "a"})>>) = 1"#, view: "", exit: 0, counts: (3, 4, 3), trace: &[] },
    joined => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"Len(<<(SUBSET {x, "a"}) \cup {1}>>) = 1"#, view: "", exit: 0, counts: (3, 4, 3), trace: &[] },
    met => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"Len(<<(SUBSET {x, "a"}) \cap (SUBSET {1})>>) = 1"#, view: "", exit: 0, counts: (3, 4, 3), trace: &[] },
    finite => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"IsFiniteSet([{1} -> {x, "a"}])"#, view: "", exit: 0, counts: (3, 4, 3), trace: &[] },
    tested_by_nothing => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"({x, "a"} \X {1}) \notin {}"#, view: "", exit: 0, counts: (3, 4, 3), trace: &[] },
    taken_out => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"<<(SUBSET {x, "a"}), 1>>[1] # {}"#, view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    counted => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"Cardinality([{x, "a"} -> {1}]) = 1"#, view: "", exit: 0, counts: (3, 4, 3), trace: &[] },
    updated_at_a_key => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"LET f == [s \in (SUBSET {1}) \cap ({1} \X {1}) |-> x] IN ([f EXCEPT ![{}] = 5] = f \/ TRUE)"#, view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    updated_at_no_key => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"LET f == [s \in (SUBSET {1}) \cap [{1} -> {}] |-> x] IN ([f EXCEPT ![1] = 5] = f \/ TRUE)"#, view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    compared_in_a_name => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"LET s == [{1} -> {x, "a"}] IN Len(<<s>>) = 1 /\ s # {}"#, view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    asserted => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"Assert(FALSE, SUBSET {x, "a"})"#, view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    counted_over => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"Cardinality([{1} -> {x, "a"}]) = 2"#, view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
    measured => Case { init: r"x = 0 /\ y = 0", next: r"x' = (x + 1) % 3 /\ y' = y", inv: r#"Len([a : {x, "a"}]) = 1"#, view: "", exit: 75, counts: (1, 1, 1), trace: &["x = 0, y = 0"] },
}

/// TLC sorts a successor only once every constraint has let it through, so one that holds a set
/// it cannot list is an error only where it is kept
#[test]
fn a_pruned_successor_is_never_listed() {
    for set in [
        r#"SUBSET {x, "a"}"#,
        r#"SUBSET {0, "a"}"#,
        r#"[{1} -> {x, "a"}]"#,
        r#"[{x, "a"} -> {1}]"#,
        r#"(SUBSET {x, "a"}) \cup {{1}}"#,
        r#"<<{x, "a"}, 1>>"#,
    ] {
        for (constraint, want) in [
            ("x # 1", Answer::new(0, (2, 3, 2))),
            (
                "y = {} \\/ x = 1",
                Answer::new(75, (1, 2, 1)).trace(&["x = 0, y = {}"]),
            ),
        ] {
            let tla = format!(
                "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = {{}}\n\
                 Next == (x = 0 /\\ x' = 1 /\\ y' = {set}) \\/ (x = 0 /\\ x' = 2 /\\ y' = {{}})\n\
                 Con == {constraint}\n====\n"
            );
            let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Con\nCHECK_DEADLOCK FALSE\n";
            for backend in ["jit", "rustc", AUTO_COLD, "interp"] {
                for (at, (code, v)) in check_modes(&tla, cfg, &[], backend) {
                    want.assert_on(
                        backend,
                        &format!("{set} under {constraint} on {at}"),
                        code,
                        &v,
                    );
                }
            }
        }
    }
}

/// `Assert` writes its message before it raises, so a set there that TLC cannot sort is the
/// error it reports. A compiled search stops at any other message known only at run time
#[test]
fn a_failed_assert_sorts_its_message_first() {
    for (next, exit, counts) in [
        ("IF Assert(x > 0, {x, TRUE}) THEN 1 ELSE 2", 75, (1, 1, 1)),
        (
            "IF Assert(FALSE, <<{{x}, {TRUE}}>>) THEN 1 ELSE 2",
            75,
            (1, 1, 1),
        ),
        ("IF Assert(x > 0, {x, 3}) THEN 1 ELSE 2", 14, (1, 1, 1)),
        ("IF Assert(x = 0, {x, TRUE}) THEN 0 ELSE 2", 0, (1, 2, 1)),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = {next}\n====\n"
        );
        let trace: &[&str] = if exit == 0 { &[] } else { &["x = 0"] };
        let answer = Answer::new(exit, counts).trace(trace);
        for backend in [AUTO_COLD, "interp"] {
            for (at, (code, v)) in check_modes(&tla, "INIT Init\nNEXT Next\n", &[], backend) {
                answer.assert_on(backend, &format!("{next} on {at}"), code, &v);
            }
        }
    }
}
