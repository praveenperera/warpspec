//! Values of different kinds that TLC never compares, and those it does. A set such as
//! `{FALSE, 1}` has no order, which is an error only where TLC sorts the set: not in a product
//! with an empty factor, but always in a state or a VIEW it fingerprints. Each answer is TLC's

use crate::gen_error_class::Answer;
use crate::harness::AUTO_COLD;
use crate::support::{check, write_spec};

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
        "---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets\nCONSTANT m\nVARIABLES x, y\nInit == {init}\nNext == {next}\nInv == {inv}\n{defined}====\n"
    );
    let cfg = format!(
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT m = m\nCHECK_DEADLOCK FALSE\n{named}"
    );
    let answer = Answer::new(exit, counts).trace(trace);
    let run = |backend: &str, extra: &[&str]| {
        let dir = tempfile::tempdir().expect("a temp dir");
        let (spec, conf) = write_spec(dir.path(), "M", &tla, &cfg);
        let spill = dir.path().join("spill").display().to_string();
        let extra: Vec<String> = (extra.iter())
            .map(|flag| flag.replace("SPILL", &spill))
            .collect();
        let (code, v) = check(&spec, &conf, backend, &extra);
        let at = format!("{next} {inv} {view} on {backend} {extra:?}");
        answer.assert_on(backend, &at, code, &v);
    };
    for backend in ["jit", "rustc", AUTO_COLD, "interp"] {
        run(backend, &[]);
    }
    run("jit", &["--spill", "SPILL"]);
    // --compact takes no VIEW
    if view.is_empty() {
        run("jit", &["--compact"]);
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
