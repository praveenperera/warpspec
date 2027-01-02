//! The totals of an evaluation error on an initial state, for each operation that can raise it.
//! TLC's second pass over `Init` stops at a `RuntimeException`, and goes past a
//! `FingerprintException`, counting every later initial state. A value's operation raises the
//! second where TLC's call-stack tool gave the value a source. It gives one to the tuples,
//! records and sets it builds and to what `\cup` and `DOMAIN` return, and none to a function it
//! builds. So an error a function raises itself, or one of its scalar or function parts does, has
//! the same totals however the spec is written, unless `{} \cup f` returned the function. One
//! leaving through a tuple, record or set can change when the set holding it is named in a
//! definition, which TLC computes at startup with no source.
//!
//! Every case was checked with TLC 2026.11.28 twice, with Init's set written in place and named.
//! The check gives TLC's totals for each.
//! `soundness_audit::init_error_totals` runs some of them on every engine

use warpspec_interp::{
    InitTotals, InvariantErrorAt, Limits, Options, Report, Stop, Verdict, check,
};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

/// Checks module `M`, which names the sets `K` and `D`, whose `x` starts in `set`, written in Init or `named` in a definition
fn run(set: &str, inv: &str, named: bool) -> Result<Report, Stop> {
    let (definition, init) = match named {
        true => (format!("S == {set}\n"), "S"),
        false => (String::new(), set),
    };
    let text = format!(
        "---- MODULE M ----\nEXTENDS Integers, TLC, Sequences, FiniteSets\nVARIABLE x\n\
         K == {{<<1>>, <<2>>}}\nD == 5..6\n{definition}\
         Init == x \\in {init}\nNext == UNCHANGED x\nInv == {inv}\n====\n"
    );
    let dir = tempfile::tempdir().expect("a temporary directory");
    let (tla, cfg) = (dir.path().join("M.tla"), dir.path().join("M.cfg"));
    std::fs::write(&tla, text).expect("write the spec");
    std::fs::write(&cfg, CFG).expect("write the cfg");
    check(&tla, &cfg, &Options::default(), Limits::default())
}

/// The totals, distinct then generated, the case reports for its error on an initial state
#[track_caller]
fn answered(name: &str, set: &str, inv: &str, named: bool) -> (u64, u64) {
    let at = format!("{name}, named: {named}");
    let r = run(set, inv, named).unwrap_or_else(|stop| panic!("{at}: {stop:?}"));
    let Verdict::InvariantError {
        at: InvariantErrorAt::Initial(totals),
        ..
    } = r.verdict
    else {
        panic!("{at}: {:?}", r.verdict)
    };
    let generated = match totals {
        InitTotals::SoFar | InitTotals::Unrepeated => r.stats.generated,
        InitTotals::Replayed(n) => n,
        InitTotals::Unknown => panic!("{at}: totals the interpreter does not know"),
    };
    (r.stats.distinct, generated)
}

/// The case fails on an initial state with TLC's totals `want`, distinct then generated, however
/// its set is written
#[track_caller]
fn stays(name: &str, set: &str, inv: &str, want: (u64, u64)) {
    for named in [false, true] {
        let got = answered(name, set, inv, named);
        assert_eq!(got, want, "{name}, named: {named}");
    }
}

/// The case passes with the totals `want`, distinct then generated, however its set is written
#[track_caller]
fn passes(name: &str, set: &str, inv: &str, want: (u64, u64)) {
    for named in [false, true] {
        let at = format!("{name}, named: {named}");
        let r = run(set, inv, named).unwrap_or_else(|stop| panic!("{at}: {stop:?}"));
        assert!(
            matches!(r.verdict, Verdict::Passed),
            "{at}: {:?}",
            r.verdict
        );
        assert_eq!((r.stats.distinct, r.stats.generated), want, "{at}");
    }
}

/// The case fails with TLC's totals `want`, distinct then generated, with its set written in Init
/// and with it named, where startup computes the set with no source
#[track_caller]
fn moves(name: &str, set: &str, inv: &str, want: [(u64, u64); 2]) {
    for (named, want) in [false, true].into_iter().zip(want) {
        let got = answered(name, set, inv, named);
        assert_eq!(got, want, "{name}, named: {named}");
    }
}

/// The case fails on an initial state with totals the interpreter says it does not know
#[track_caller]
fn undecided(name: &str, set: &str, inv: &str) {
    for named in [false, true] {
        let at = format!("{name}, named: {named}");
        let r = run(set, inv, named).unwrap_or_else(|stop| panic!("{at}: {stop:?}"));
        assert!(
            matches!(
                r.verdict,
                Verdict::InvariantError {
                    at: InvariantErrorAt::Initial(InitTotals::Unknown),
                    ..
                }
            ),
            "{at}: {:?}",
            r.verdict
        );
    }
}

/// The functions `(0 :> 1)` and `(0 :> 2)`
const FUNCTIONS: &str = r"{[i \in {0} |-> 1], [i \in {0} |-> 2]}";

/// The functions `(0 :> <<1>>)` and `(0 :> <<2>>)`
const OF_TUPLES: &str = r"{[i \in {0} |-> <<1>>], [i \in {0} |-> <<2>>]}";

/// A function refuses a key itself, or one of its scalar keys does, whatever its values hold
#[test]
fn a_function_refusing_a_key_stops_the_count() {
    let sizes = r"{[i \in {0} |-> 0], [i \in {0, 1} |-> 0]}";
    stays("first", sizes, "x[1] = 0", (1, 1));
    let three = r"{[i \in {0} |-> 1], [i \in {0} |-> 2], [i \in {0} |-> 3]}";
    stays("middle", three, "x[0] /= 2 \\/ x[9] = 0", (2, 2));
    stays("last", three, "x[0] /= 3 \\/ x[9] = 0", (3, 3));
    stays("another kind", sizes, "x[\"a\"] = 0", (1, 1));
    stays(
        "on an interval",
        r"{[i \in 0..1 |-> 0], [i \in 0..2 |-> 0]}",
        "x[\"a\"] = 0",
        (1, 1),
    );
    stays("holding tuples", OF_TUPLES, "x[1] = <<1>>", (1, 1));
    stays(
        "tuple keys",
        r"{[i \in {<<1>>} |-> 0], [i \in {<<2>>} |-> 0]}",
        "x[<<3>>] = 0",
        (1, 1),
    );
    stays(
        "inside a tuple",
        r"{<<[i \in {0} |-> 1]>>, <<[i \in {0} |-> 2]>>}",
        "x[1][7] = 0",
        (1, 1),
    );
    stays("a set of functions", r"[{0} -> {1, 2}]", "x[5] = 0", (1, 1));
    stays(
        "unbuilt",
        "{1, 2}",
        r"LET f == [n \in Nat |-> n] IN f[0 - x] = 1",
        (1, 1),
    );
    stays(
        "in a quantifier",
        "{{1}, {1, 2}}",
        r"\E g \in {[i \in x |-> k] : k \in x} : g[9] = 0",
        (1, 1),
    );
}

/// Comparing two functions asks the left one's keys and values in turn, so an error between
/// scalars meets no source
#[test]
fn a_function_refusing_a_comparison_stops_the_count() {
    stays("a value", FUNCTIONS, r#"x = [i \in {0} |-> "a"]"#, (1, 1));
    stays("a key", FUNCTIONS, r#"x = [i \in {"a"} |-> 1]"#, (1, 1));
    stays("a number", FUNCTIONS, "x = 1", (1, 1));
    stays("a set", FUNCTIONS, "x = {1}", (1, 1));
    stays(
        "a tuple",
        r"{[i \in {1} |-> 1], [i \in {1} |-> 2]}",
        r#"x = <<"a">>"#,
        (1, 1),
    );
    stays(
        "a record",
        r#"{[i \in {"a"} |-> 1], [i \in {"a"} |-> 2]}"#,
        r#"x = [a |-> "b"]"#,
        (1, 1),
    );
    stays(
        "a scalar with a tuple",
        FUNCTIONS,
        r"x = [i \in {0} |-> <<1>>]",
        (1, 1),
    );
    let nested = r"{[i \in {0} |-> [j \in {5} |-> 1]], [i \in {0} |-> [j \in {5} |-> 2]]}";
    stays(
        "a function inside",
        nested,
        r#"x = [i \in {0} |-> [j \in {5} |-> "a"]]"#,
        (1, 1),
    );
    stays(
        "a set of functions",
        r"[{0} -> {1, 2}]",
        r#"x = [i \in {0} |-> "a"]"#,
        (1, 1),
    );
    let each = r#"\A g \in {[i \in x |-> k] : k \in x} : g = [i \in x |-> "a"]"#;
    stays("in a quantifier", "{{1}, {1, 2}}", each, (1, 1));
}

/// A product and a set of records make each member as they list it, with no source
#[test]
fn a_member_a_set_makes_holds_no_source() {
    stays("a pair", r"{1, 2} \X {2}", r#"x = <<"a", 2>>"#, (1, 1));
    stays("a pair's index", r"{1, 2} \X {2}", "x[5] = 0", (1, 1));
    stays("a record", "[a : {1, 2}]", r#"x = [a |-> "b"]"#, (1, 1));
}

/// `EXCEPT` looks its path up before it evaluates the right side outside every value
#[test]
fn a_function_refusing_an_update_stops_the_count() {
    stays("a key", FUNCTIONS, r#"[x EXCEPT !["a"] = 1] = x"#, (1, 1));
    let nested = r"{[i \in {0} |-> [j \in {0} |-> 1]], [i \in {0} |-> [j \in {0} |-> 2]]}";
    stays(
        "a deeper key",
        nested,
        r#"[x EXCEPT ![0]["a"] = 1] = x"#,
        (1, 1),
    );
    stays(
        "a number on the path",
        FUNCTIONS,
        "[x EXCEPT ![0][1] = 1] = x",
        (1, 1),
    );
    stays(
        "the right side",
        OF_TUPLES,
        r"[x EXCEPT ![0][1] = @ \div 0] = x",
        (1, 1),
    );
}

/// A tuple, record or set the error leaves through holds a source only where the pass built it
#[test]
fn an_error_leaving_through_a_tuple_record_or_set_is_refused() {
    moves(
        "a tuple value",
        OF_TUPLES,
        r#"x = [i \in {0} |-> <<"a">>]"#,
        [(1, 2), (1, 1)],
    );
    moves(
        "a tuple value with a scalar",
        OF_TUPLES,
        r"x = [i \in {0} |-> 1]",
        [(1, 2), (1, 1)],
    );
    let keys = r"{[i \in {<<0>>} |-> 1], [i \in {<<1>>} |-> 1]}";
    moves(
        "a tuple key",
        keys,
        r#"x = [i \in {<<"a">>} |-> 1]"#,
        [(1, 2), (1, 1)],
    );
    moves(
        "a tuple key's lookup",
        keys,
        r#"x[<<"a">>] = 0"#,
        [(1, 2), (1, 1)],
    );
    moves(
        "a tuple key's update",
        keys,
        r#"[x EXCEPT ![<<"a">>] = 1] = x"#,
        [(1, 2), (1, 1)],
    );
    moves(
        "a tuple on the path",
        OF_TUPLES,
        r#"[x EXCEPT ![0]["a"] = 1] = x"#,
        [(1, 2), (1, 1)],
    );
    moves(
        "a tuple's index",
        OF_TUPLES,
        "x[0][7] = 0",
        [(1, 2), (1, 1)],
    );
    moves(
        "a set of functions",
        r"[{0} -> {<<1>>, <<2>>}]",
        r#"x = [i \in {0} |-> <<"a">>]"#,
        [(1, 2), (1, 1)],
    );
    moves(
        "a pair",
        r"{<<1>>, <<2>>} \X {2}",
        r#"x = <<<<"a">>, 2>>"#,
        [(1, 2), (1, 1)],
    );
    moves(
        "a record",
        "[a : {<<1>>, <<2>>}]",
        r#"x = [a |-> <<"b">>]"#,
        [(1, 2), (1, 1)],
    );
}

/// `Value.select` walks the whole path of an `EXCEPT` under the handler of the value updated, so
/// a tuple or record the pass built decides the class whatever value of the path refuses its key
#[test]
fn an_update_of_a_tuple_or_record_the_pass_built_counts_every_state() {
    let (tuples, records) = ("{<<1>>, <<2>>}", "{[a |-> 1], [a |-> 2]}");
    moves(
        "a tuple",
        tuples,
        r#"[x EXCEPT !["a"] = 1] = x"#,
        [(1, 2), (1, 1)],
    );
    moves(
        "a record",
        records,
        "[x EXCEPT ![1] = 1] = x",
        [(1, 2), (1, 1)],
    );
    let nested = "{<<<<1>>>>, <<<<2>>>>}";
    moves(
        "a tuple in a tuple",
        nested,
        r#"[x EXCEPT ![1]["a"] = 1] = x"#,
        [(1, 2), (1, 1)],
    );
    moves(
        "a number in a tuple",
        tuples,
        "[x EXCEPT ![1][1] = 1] = x",
        [(1, 2), (1, 1)],
    );
}

/// The functions of two arguments that are `k` everywhere, for `k` in `0..2`
const TABLES: &str = r"{[i, j \in 1..2 |-> k] : k \in 0..2}";

/// The pairs `<<k, k>>` for `k` in `1..3`
const SEQUENCES: &str = r"{<<k, k>> : k \in 1..3}";

/// A part of a value from a set of functions, records or tuples is made as that set is listed, so
/// it holds no source however the set is written. The check stopped on each
#[test]
fn a_part_a_set_makes_holds_no_source() {
    let functions = r"[1..2 -> SUBSET {1, 2}]";
    stays("a value", functions, "x[1] = 5", (1, 1));
    stays("any value", functions, r"\A i \in 1..2 : x[i] = 5", (1, 1));
    stays("a LET", functions, "LET y == x[1] IN y = 5", (1, 1));
    stays(
        "an argument",
        functions,
        "LET F(y) == y = 5 IN F(x[1])",
        (1, 1),
    );
    let values = r"x = [i \in 1..2 |-> 5]";
    stays("a compared value", functions, values, (1, 1));
    let records = r"[v : [1..2 -> SUBSET {1, 2}], t : {1, 2} \X {3}]";
    stays("a field's value", records, "x.v[1] = 5", (1, 1));
    stays("a tuple", records, "x.t = 5", (1, 1));
    stays("a tuple's index", records, "x.t[3] = 5", (1, 1));
    stays("a field as a set", records, r"5 \in x.t", (1, 1));
    let mixed = "[a : SUBSET {1}, b : {<<1>>, <<2>>}]";
    stays("a field", mixed, "x.a = 5", (1, 1));
    moves(
        "a field from an enumeration",
        mixed,
        "x.b = 5",
        [(1, 4), (1, 1)],
    );
    moves(
        "a value from one",
        "[1..2 -> K]",
        r#"x[1]["a"] = 5"#,
        [(1, 1), (1, 1)],
    );
    let listed = r"[1..2 -> {<<1>>, <<2>>}]";
    moves(
        "a value from a written one",
        listed,
        "x[1] = 5",
        [(1, 4), (1, 1)],
    );
}

/// A name bound to a member of such a set holds no source either
#[test]
fn a_bound_name_from_such_a_set_holds_no_source() {
    let messages = r#"[msgs : SUBSET [type : {"a"}, to : 1..2], n : 1..2]"#;
    stays("a message", messages, r"\A m \in x.msgs : m = 5", (3, 3));
    stays("its field", messages, r"\A m \in x.msgs : m[1] = 5", (3, 3));
    let sets = "[1..2 -> SUBSET {1, 2}]";
    let filter = r"{s \in {x[1]} : s = 5} = {}";
    stays("a filter", sets, filter, (1, 1));
    let chosen = r"(CHOOSE s \in SUBSET {1, 2} : s = {1}) = 5";
    stays("a CHOOSE", "1..3", chosen, (1, 1));
    let pairs = r"\A <<a, b>> \in {{1}} \X SUBSET {1} : b = 5";
    stays("a pair's second name", "1..3", pairs, (1, 1));
    let pairs = r"\A <<a, b>> \in {{1}} \X SUBSET {1} : a = 5";
    moves("a pair's first name", "1..3", pairs, [(1, 3), (1, 3)]);
}

/// TLC makes the tuple a function of several arguments is applied to, and the tuples a product
/// lists, so the keys of these functions hold no source
#[test]
fn a_tuple_key_tlc_makes_holds_no_source() {
    stays("a number", TABLES, "x[1] = 0", (1, 1));
    stays("a string", TABLES, r#"x["a"] = 0"#, (1, 1));
    stays("an update", TABLES, "[x EXCEPT ![1] = 0] = x", (1, 1));
    stays("a product", r"[{1} \X {2, 3} -> 1..2]", "x[1] = 5", (1, 1));
    stays("subsets", "[SUBSET {1, 2} -> 1..2]", "x[1] = 5", (1, 1));
    stays("records", "[[a : {1}] -> 1..2]", "x[1] = 5", (1, 1));
    moves(
        "written tuples",
        "[{<<1>>, <<2>>} -> 1..2]",
        "x[1] = 5",
        [(1, 4), (1, 1)],
    );
    moves(
        "written records",
        "[{[a |-> 1]} -> 1..2]",
        "x[1] = 5",
        [(1, 2), (1, 1)],
    );
}

/// The operators of `Sequences` give a new tuple with no source, but `\o` gives back one side
/// where the other is empty
#[test]
fn a_sequence_java_makes_holds_no_source() {
    for made in [
        "Append(x, 1)",
        "SubSeq(x, 1, 2)",
        "Tail(x)",
        r"(x \o <<1>>)",
        r"SelectSeq(x, LAMBDA z : z = 1)",
    ] {
        stays(made, SEQUENCES, &format!("{made} = 5"), (1, 1));
        stays(made, SEQUENCES, &format!("{made}[9] = 5"), (1, 1));
    }
    let maybe_empty = "{<<>>, <<1>>}";
    moves(
        "its left side",
        maybe_empty,
        r"(x \o <<>>) = 5",
        [(1, 2), (1, 2)],
    );
    moves(
        "its right side",
        SEQUENCES,
        r"(<<>> \o x) = 5",
        [(1, 3), (1, 1)],
    );
    let second = r"x = <<>> \/ (x \o <<2>>) = 5";
    stays("both sides", maybe_empty, second, (2, 2));
}

/// An `EXCEPT` makes a new value where the one it updates holds the whole path, and gives that one
/// back elsewhere, which keeps its source
#[test]
fn an_update_that_changes_nothing_keeps_the_source() {
    stays(
        "a computed key",
        SEQUENCES,
        "[x EXCEPT ![1 + 0] = 7] = 5",
        (1, 1),
    );
    moves(
        "no such index",
        SEQUENCES,
        "[x EXCEPT ![1 + 6] = 7] = 5",
        [(1, 3), (1, 1)],
    );
    let later = r#"[x EXCEPT ![1] = 5, !["a"] = 1] = x"#;
    stays("a later update", SEQUENCES, later, (1, 1));
    let nested = "{[a |-> [b |-> k]] : k \\in 1..3}";
    stays("a nested field", nested, "[x EXCEPT !.a.b = 1] = 5", (1, 1));
    moves(
        "no such nested field",
        nested,
        "[x EXCEPT !.a.c = 1] = 5",
        [(1, 3), (1, 1)],
    );
}

/// With no initial state after the failing one both exceptions count the same
#[test]
fn an_error_on_the_last_initial_state_is_answered() {
    stays(
        "a tuple",
        "{<<1>>, <<2>>, <<3>>}",
        "x[1] /= 3 \\/ x[9] = 0",
        (3, 3),
    );
    let tuples = r"{[i \in {0} |-> <<1>>], [i \in {0} |-> <<2>>]}";
    stays(
        "a tuple inside",
        tuples,
        r#"x[0][1] = 1 \/ x = [i \in {0} |-> <<"a">>]"#,
        (2, 2),
    );
}

/// A tuple the pass builds inside a function wraps the error in both forms, so the check may
/// not count one initial state, as it did
#[test]
fn a_tuple_built_inside_a_function_is_not_taken_as_unsourced() {
    moves(
        "a constructor",
        "{1, 2}",
        r#"[i \in {x} |-> <<x>>] = [i \in {x} |-> <<"a">>]"#,
        [(1, 2), (1, 2)],
    );
    moves(
        "a pair of TLC",
        "{1, 2}",
        r#"(x :> <<x>>) = (x :> <<"a">>)"#,
        [(1, 2), (1, 2)],
    );
}

/// TLC sorts a function's keys as it builds one, asking a record about a tuple that the set of
/// the keys asked about the record, so the constructor raises the error
#[test]
fn a_function_on_keys_it_cannot_sort_is_an_error() {
    let keys = "{[a |-> 0], <<1, 2>>}";
    let other = r"[k \in {1} |-> 0]";
    stays(
        "built",
        "{1, 2}",
        &format!(r"[k \in {keys} |-> 0] # {other}"),
        (1, 2),
    );
    let nested = "{<<[a |-> 0]>>, <<<<1, 2>>>>}";
    stays(
        "nested",
        "{1, 2}",
        &format!(r"[k \in {nested} |-> 0] # {other}"),
        (1, 2),
    );
}

/// The functions `(5 :> k @@ 6 :> k)` for `k` in `1..3`
const PAIRS: &str = r"{[i \in {5, 6} |-> k] : k \in 1..3}";

/// A function with keys TLC cannot sort
const UNSORTED: &str = r"[k \in {[a |-> 0], <<1, 2>>} |-> x]";

/// TLC evaluates the entries of a function under the control its constructor captured. Under
/// `KeepLazy`, as in a recursive function or one applied where it is written, a function an entry
/// builds stays unbuilt and its keys are never sorted. The check raised the error of that sort
#[test]
fn a_function_held_inside_an_unbuilt_one_sorts_no_keys() {
    let recursive = format!(r"LET h[i \in {{1, 2}}] == IF i = 1 THEN {UNSORTED} ELSE h[1] IN ");
    let different = format!("{recursive} h # <<>>");
    passes("compared", "1..3", &different, (3, 6));
    let counted = format!("{recursive} Len(h) = 2");
    passes("converted to a tuple", "1..3", &counted, (3, 6));
    let taken = format!(r"<<[i \in {{2}} |-> {UNSORTED}]>>[1] # <<>>");
    passes("taken from a tuple", "1..3", &taken, (3, 6));
}

/// The error sorting a function's keys raises leaves through the source of the key asked, which
/// the right operand of a comparison, a key looked up and a function built late hold too
#[test]
fn an_error_sorting_keys_leaves_through_a_key() {
    let keys = "((<<[a |-> 0]>> :> 2) @@ (<<<<1, 2>>>> :> 1))";
    let right = format!("x = {keys}");
    stays("the right operand", PAIRS, &right, (1, 3));
    let key = format!(r"[[i \in {{[j \in {{5, 6}} |-> 1]}} |-> x] EXCEPT ![{keys}] = 1] # x");
    stays("a key looked up", "1..3", &key, (1, 3));
    let late = r"<<[k \in {<<[a |-> 0]>>, <<<<1, 2>>>>} |-> x]>>[1] = <<>>";
    stays("built late", "1..3", late, (1, 3));
    // a number refuses the function before TLC sorts anything
    let value = format!(r"x = [i \in {{5, 6}} |-> {keys}]");
    stays("asked by a number", PAIRS, &value, (1, 1));
}

/// `\cup` with an empty set returns its other operand, whatever that is, and the call-stack tool
/// gives it a source. The check took a function or a number for holding none
#[test]
fn a_value_a_union_returns_holds_a_source() {
    stays(
        "on the left",
        PAIRS,
        r#"({} \cup x) = [i \in {5, 6} |-> "a"]"#,
        (1, 3),
    );
    stays(
        "on the right",
        PAIRS,
        r#"(x \cup {}) = [i \in {5, 6} |-> "a"]"#,
        (1, 3),
    );
    stays("looked up", PAIRS, r"({} \cup x)[9] = 1", (1, 3));
    stays("a number", "1..3", r"({} \cup x) = {1}", (1, 3));
    stays("a set", r"SUBSET {<<1>>, <<2>>}", r"x \cup 5 = {}", (1, 4));
    // the source stays on the state's own value, and on a domain `DOMAIN` hands out
    moves(
        "shared",
        PAIRS,
        r"({} \cup x) = x /\ x[9] = 1",
        [(1, 3), (1, 3)],
    );
    let named = r"LET f == [i \in {5, 6} |-> x] IN ({} \cup f) = f /\ f[9] = 1";
    moves("shared by a LET", "1..3", named, [(1, 3), (1, 3)]);
    let late = r"[x EXCEPT ![(x \cup {})] = 1] = x";
    moves(
        "given by the key of an update",
        "1..3",
        late,
        [(1, 3), (1, 3)],
    );
    let on_d = r"{[i \in D |-> k] : k \in 1..3}";
    // the domain a function shares with `D` is not followed. TLC gives 1 distinct state of 3
    undecided("a shared domain", on_d, r#"DOMAIN x = {5, 6} /\ "a" \in D"#);
    stays("a domain", on_d, r#""a" \in DOMAIN x"#, (1, 3));
}

/// A set, record or tuple that a set made holds no source itself, so what it refuses without
/// asking a part stops the count. The check stopped with no answer
#[test]
fn a_value_refusing_another_kind_itself_stops_the_count() {
    let sets = r"{s \in SUBSET {<<1>>, <<2>>} : s # {}}";
    for inv in [
        "x = 5",
        r"5 \in x",
        r"x \cap 5 = {}",
        r"x \ 5 = {}",
        r"5 \subseteq x",
    ] {
        stays(inv, sets, inv, (1, 1));
    }
    let records = "[a : {<<1>>, <<2>>}]";
    for inv in [
        "x = <<1>>",
        r"x = [i \in {5} |-> 1]",
        "[x EXCEPT ![7] = 1] = x",
    ] {
        stays(inv, records, inv, (1, 1));
    }
}

/// `Tool` itself refuses a bound or a `CHOOSE` over a value that is no set, whatever it holds
#[test]
fn a_bound_that_is_no_set_stops_the_count() {
    for set in [PAIRS, "{<<1>>, <<2>>}", "[a : {<<1>>, <<2>>}]"] {
        for inv in [r"\A y \in x : y = 1", r"(CHOOSE y \in x : y = 1) = 1"] {
            stays(&format!("{inv} over {set}"), set, inv, (1, 1));
        }
    }
}

/// A key from a set startup computed, or the tuple TLC makes of several bounds, holds no source
#[test]
fn an_unsourced_tuple_key_stops_the_count() {
    let named = r#"[[i \in K |-> x] EXCEPT ![<<"a">>] = 1] = x"#;
    stays("keys of a definition", "1..3", named, (1, 1));
    let two = r#"[[i, j \in {1} |-> x] EXCEPT !["a", 1] = 1] = x"#;
    stays("two bounds", "1..3", two, (1, 1));
}

/// A Java method replaces an error of its own work, and a function outside whose domain a key
/// lies is printed as its constructor where printing what it holds fails
#[test]
fn an_error_replaced_as_it_leaves_stops_the_count() {
    let merged = "((<<1, 2>> :> 1) @@ ([a |-> 0] :> 2)) # x";
    stays("`@@`", r"{[i \in {0} |-> k] : k \in 1..3}", merged, (1, 1));
    let printed = r#"[i \in {5} |-> {x, "a"}][6] = 1"#;
    stays("printing", "1..3", printed, (1, 1));
}

/// The nonempty subsets of `1..3`
const SUBSETS: &str = r"{s \in SUBSET (1..3) : s /= {}}";

/// The nonempty sets of the tuples `<<1>>` and `<<2>>`
const TUPLE_SETS: &str = r"{s \in SUBSET {<<1>>, <<2>>} : s /= {}}";

/// A scalar of a set, or an interval, refuses a value of another kind itself
#[test]
fn a_member_refusing_another_kind_stops_the_count() {
    stays("equal", SUBSETS, r#"x = {"a"}"#, (1, 1));
    stays("equal, later", SUBSETS, r#"x /= {"a", "b"}"#, (4, 4));
    stays("equal to a literal", SUBSETS, "x = {x, x}", (1, 1));
    stays(
        "equal to a subset",
        "SUBSET 1..2",
        r#"x /= SUBSET {"a"}"#,
        (4, 4),
    );
    stays("added to", SUBSETS, r#"x \cup {"a"} = x"#, (1, 1));
    stays(
        "sought in tuples",
        TUPLE_SETS,
        r#"x \cup {"a"} = x"#,
        (1, 1),
    );
    stays("held in BOOLEAN", SUBSETS, r"x \subseteq BOOLEAN", (1, 1));
    stays(
        "held in an interval",
        TUPLE_SETS,
        r"x \subseteq 1..1",
        (1, 1),
    );
    moves(
        "a tuple refuses",
        TUPLE_SETS,
        r#"x = {<<"a">>}"#,
        [(1, 3), (1, 1)],
    );
}

/// TLC prints these operands with no error, so nothing leaves through a part of one
#[test]
fn an_operand_tlc_prints_stops_the_count() {
    let functions = "[{5} -> 1..3]";
    stays("a literal", functions, "x = {<<x[5]>>, <<2>>}", (1, 1));
    stays(
        "a literal as a key",
        functions,
        "x[{<<x[5]>>, <<2>>}] = 1",
        (1, 1),
    );
    stays("a subset", functions, "x = SUBSET {x[5], 2}", (1, 1));
    stays("a product", functions, r"x = {x[5], 2} \X {1}", (1, 1));
    stays("records", "[a : 1..3]", "x = [a : {x.a, 2}]", (1, 1));
    moves(
        "a set it cannot sort",
        functions,
        r#"x = {<<x[5]>>, "a"}"#,
        [(1, 3), (1, 3)],
    );
    // TLC takes the function's length for the size of the base, then cannot list it
    moves(
        "a subset of a function",
        functions,
        "x = SUBSET x",
        [(1, 3), (1, 3)],
    );
    stays("a subset of a number", "1..3", "x = SUBSET x", (1, 1));
}

/// TLC refuses these before it runs an operation of a value
#[test]
fn an_error_outside_any_value_stops_the_count() {
    let functions = "[{5} -> 1..3]";
    stays("a sum", functions, "x + 1 = 2", (1, 1));
    stays(
        "a later sum",
        "[1..1 -> 1..3]",
        "x[1] /= 2 \\/ x + 1 = 2",
        (2, 2),
    );
    stays("a negation", "BOOLEAN", "-x = 1", (1, 1));
    stays("a range", SUBSETS, "1..x = {}", (1, 1));
    stays("a domain", "1..3", "DOMAIN x = {}", (1, 1));
}

/// `EXCEPT` at a key the value holds makes a new one, with no source, and at any other key gives
/// the value back
#[test]
fn a_value_an_update_makes_holds_no_source() {
    let (records, tuples) = ("[a : 1..3]", "{<<1, 2>>, <<2, 1>>}");
    stays("a field", records, "[x EXCEPT !.a = 1] = 5", (1, 1));
    stays(
        "a name",
        records,
        r#"[x EXCEPT !["a"] = 1] = <<1>>"#,
        (1, 1),
    );
    stays("applied", records, "[x EXCEPT !.a = 1][7] = 5", (1, 1));
    stays("a component", tuples, "[x EXCEPT ![1] = 7] = 5", (1, 1));
    stays(
        "a component, applied",
        tuples,
        "[x EXCEPT ![1] = 7][9] = 5",
        (1, 1),
    );
}

/// TLC keeps a filter over a value that is no set unevaluated, so an operation that needs none
/// of its members passes. Checks failed there, where the filter is written
#[test]
fn a_filter_over_no_set_fails_only_where_it_is_listed() {
    for (kind, set) in [
        ("a number", "1..3"),
        ("a function", r"{[i \in {5} |-> k] : k \in 1..3}"),
    ] {
        for inv in [
            r"{} \cap {i \in x : i = 1} = {}",
            r"{} \ {i \in x : i = 1} = {}",
            r"<<1, {i \in x : i = 1}>> # <<2, {1}>>",
            r"LET F == {i \in x : i = 1} IN x \in {x}",
        ] {
            passes(&format!("{inv} of {kind}"), set, inv, (3, 6));
        }
        for inv in [
            r"{i \in x : i = 1} = {9}",
            r"{i \in x : i = 1} \cup {} = {}",
            r"1 \in {i \in x : i = 1}",
            r"{i \in x : i = 1}[9] = 1",
            r"\A j \in {i \in x : i = 1} : TRUE",
        ] {
            stays(&format!("{inv} of {kind}"), set, inv, (1, 1));
        }
        // a Java method refuses the filter and prints it as written, or fails listing it
        for inv in [
            r"Len({i \in x : i = 1}) = 1",
            r"Head({i \in x : i = 1}) = 1",
            r"Append({i \in x : i = 1}, 1) = 1",
            r"Len([a |-> {i \in x : i = 1}]) = 1",
            r#"ToString({i \in x : i = 1}) = "a""#,
            r#"ToString(<<{i \in x : i = 1}>>) = "a""#,
            r"PrintT({i \in x : i = 1})",
            r"[{i \in x : i = 1} EXCEPT ![1] = 2] = 1",
        ] {
            stays(&format!("{inv} of {kind}"), set, inv, (1, 1));
        }
        // the error leaves through the other operand, a set the pass builds each time
        for inv in [
            r"{9} = {i \in x : i = 1}",
            r"{1} \cap {i \in x : i = 1} = {}",
            r"<<{i \in x : i = 1}>> = <<{1}>>",
        ] {
            stays(&format!("{inv} of {kind}"), set, inv, (1, 3));
        }
    }
}

/// TLC's `isFinite` is true of a function, and a filter asks it of the value it filters
#[test]
fn a_filter_over_a_function_is_finite() {
    let functions = r"{[i \in {5} |-> k] : k \in 1..3}";
    for inv in [
        r"IsFiniteSet({i \in x : i = 1})",
        "IsFiniteSet(SUBSET x)",
        "IsFiniteSet(UNION {x})",
    ] {
        passes(inv, functions, inv, (3, 6));
    }
    let number = r"IsFiniteSet({i \in x : i = 1})";
    stays("a number", "1..3", number, (1, 1));
}

/// TLC keeps a function constructor over a value that is no set unbuilt. That value refuses a key
/// through its own source, and TLC refuses to walk it, outside every value, once it counted the
/// members of a tuple, record or function
#[test]
fn a_constructor_over_no_set_fails_where_it_is_applied_or_built() {
    let functions = r"{[i \in {5} |-> k] : k \in 1..3}";
    let (tuples, records) = (r"{<<k>> : k \in 1..3}", "[a : 1..3]");
    for inv in [
        r"[i \in x |-> i][9] = 1",
        r"[i \in {1}, j \in x |-> i][1, 2] = 1",
        r"LET G == [i \in x |-> i] IN G[9] = 1",
        r"[[i \in x |-> i] EXCEPT ![1] = 2] = 1",
    ] {
        for set in ["1..3", functions, records] {
            stays(&format!("{inv} over {set}"), set, inv, (1, 1));
        }
        moves(&format!("{inv} over tuples"), tuples, inv, [(1, 3), (1, 1)]);
    }
    for inv in [
        r"[i \in x |-> i] # {}",
        r"[i \in x |-> i] = 5",
        r"{} \cup [i \in x |-> i] = 7",
        r"[i \in x |-> i].a = 1",
    ] {
        for set in ["1..3", functions, records, tuples] {
            stays(&format!("{inv} over {set}"), set, inv, (1, 1));
        }
    }
    let unused = r"{} \cap [i \in x |-> i] = {}";
    passes("a constructor nothing asks", "1..3", unused, (3, 6));
}

/// `UNION` asks the members of its sets whether they are equal, as `=` asks its operands: a
/// function adds no source to an error, and a tuple it holds adds its own
#[test]
fn a_union_of_functions_fails_as_their_equality_does() {
    let text = r#"[i \in {1} |-> "a"]"#;
    for (name, inv) in [
        (
            "in two sets",
            format!(r"UNION {{{{[i \in {{1}} |-> 1]}}, {{{text}}}}} = {{}}"),
        ),
        (
            "in one set",
            format!(r"UNION {{{{[i \in {{1}} |-> 1], {text}}}}} = {{}}"),
        ),
        (
            "reading the state",
            format!(r"UNION {{{{[i \in {{1}} |-> x]}}, {{{text}}}}} = {{}}"),
        ),
        (
            "on keys",
            r#"UNION {{[i \in {1} |-> 1]}, {[i \in {"b"} |-> 1]}} = {}"#.to_owned(),
        ),
    ] {
        stays(name, "1..3", &inv, (1, 1));
    }
    // TLC goes on past these and counts every state
    for (one, other) in [("<<1>>", r#"<<"a">>"#), ("{1}", r#"{"a"}"#)] {
        let function = |value| format!(r"[i \in {{1}} |-> {value}]");
        let inv = format!(
            "UNION {{{{{}}}, {{{}}}}} = {{}}",
            function(one),
            function(other)
        );
        moves(one, "1..3", &inv, [(1, 3); 2]);
    }
}

/// TLC builds a function it kept unbuilt to compare or update it, and the values that gives may
/// hold a source though the function does not. TLC then counts every state
#[test]
fn a_value_an_unbuilt_function_gives_may_hold_a_source() {
    for inv in [
        r"[i \in SUBSET {1} |-> <<1>>] = [i \in SUBSET {1} |-> 5]",
        r"[i \in {1} \X {1} |-> <<1>>] # [i \in {1} \X {1} |-> 5]",
        r"<<[i \in {1} |-> <<1>>]>>[1] = [i \in {1} |-> 5]",
        r#"[[i \in Nat |-> <<1>>] EXCEPT ![1]["a"] = 1] = 5"#,
        r"[[i \in SUBSET {1} |-> <<1>>] EXCEPT ![{}].a = 5] = 5",
    ] {
        stays(inv, "1..2", inv, (1, 2));
    }
    // nothing in these can hold one
    for inv in [
        r#"[i \in SUBSET {1} |-> 1] = [i \in SUBSET {1} |-> "a"]"#,
        r#"[[i \in Nat |-> i] EXCEPT ![1]["a"] = 1] = 5"#,
    ] {
        stays(inv, "1..2", inv, (1, 1));
    }
}

/// `\cup` with an empty set gives its other operand a source, a number or a shared function too,
/// and that operand keeps it inside a later comparison. Which uses of a small number are one
/// object is up to TLC's cache, so the counts stay unknown, where TLC gives 1 distinct state of 2
#[test]
fn a_part_a_union_returned_keeps_its_source() {
    for inv in [
        r#"({} \cup 1) = 1 /\ UNION {{1}, {"a"}} = {}"#,
        r#"({} \cup 1) = 1 /\ [i \in {1} |-> 1] = [i \in {1} |-> "a"]"#,
        // TLC makes each number from 0 to 9 once, so any use of one meets the source
        r#"({} \cup 9) = 9 /\ UNION {{9}, {"a"}} = {}"#,
        r#"({} \cup 1) = 1 /\ UNION {{x + x - x}, {"a"}} = {}"#,
        r#"({} \cup 1) = 1 /\ UNION {{Len(<<7>>)}, {"a"}} = {}"#,
        r#"({} \cup 1) = 1 /\ 1 = "a""#,
    ] {
        stays(inv, "1..2", inv, (1, 2));
    }
    // TLC gives 1 distinct state of 2
    let member = r"LET f == [i \in {1} |-> 1] IN ({} \cup f) = f /\ UNION {{f}, {5}} = {}";
    undecided("a function in a set", "1..2", member);
    let other = r#"({} \cup 1) = 1 /\ UNION {{2}, {"a"}} = {}"#;
    stays("another number", "1..2", other, (1, 1));
    // TLC makes a larger number anew each time, and gives 1 distinct state of 1
    let large = r#"({} \cup 10) = 10 /\ UNION {{10}, {"a"}} = {}"#;
    undecided("a larger number", "1..2", large);
}

/// Following an update of an unbuilt function runs its entry no second time, which would repeat
/// what the entry does
#[test]
fn an_update_of_an_unbuilt_function_runs_its_entry_once() {
    let inv = r"/\ TLCSet(1, 0)
       /\ [[i \in Nat |-> TLCSet(1, TLCGet(1) + 1)] EXCEPT ![0] = 3][0] = 3
       /\ IF TLCGet(1) = 1 THEN Tail(<<0, 1>>) = 5 ELSE <<1>> = 5";
    stays("one run", "1..2", inv, (1, 1));
}
