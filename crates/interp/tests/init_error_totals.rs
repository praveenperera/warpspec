//! The totals of an evaluation error on an initial state, for each operation that can raise it.
//! TLC's second pass over `Init` stops at a `RuntimeException`, and goes past a
//! `FingerprintException`, counting every later initial state. A value's operation raises the
//! second where TLC's call-stack tool gave the value a source, which it gives the tuples,
//! records and sets it builds and never a function (`toFcnRcd` makes a new value). So an error a
//! function raises itself, or one of its scalar or function parts does, has the same totals
//! however the spec is written, and one leaving through a tuple, record or set can change when
//! the set holding it is named in a definition, which TLC computes at startup with no source.
//!
//! Every case was checked with TLC 2026.11.28 twice, with Init's set written in place and named.
//! Where the two agree the check gives that answer both ways, and where they do not it stops.
//! `soundness_audit::init_error_totals` runs some of them on every engine

use warpspec_interp::{
    InitTotals, InvariantErrorAt, Limits, Options, Report, Stop, Verdict, check,
};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

/// Checks module `M` whose `x` starts in `set`, written in Init or `named` in a definition
fn run(set: &str, inv: &str, named: bool) -> Result<Report, Stop> {
    let (definition, init) = match named {
        true => (format!("S == {set}\n"), "S"),
        false => (String::new(), set),
    };
    let text = format!(
        "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\n{definition}\
         Init == x \\in {init}\nNext == UNCHANGED x\nInv == {inv}\n====\n"
    );
    let dir = tempfile::tempdir().expect("a temporary directory");
    let (tla, cfg) = (dir.path().join("M.tla"), dir.path().join("M.cfg"));
    std::fs::write(&tla, text).expect("write the spec");
    std::fs::write(&cfg, CFG).expect("write the cfg");
    check(&tla, &cfg, &Options::default(), Limits::default())
}

/// The case fails on an initial state with TLC's totals `want`, distinct then generated, however
/// its set is written
#[track_caller]
fn stays(name: &str, set: &str, inv: &str, want: (u64, u64)) {
    for named in [false, true] {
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
            InitTotals::SoFar => r.stats.generated,
            InitTotals::Replayed(n) => n,
            InitTotals::Unknown => panic!("{at}: totals the interpreter does not know"),
        };
        assert_eq!((r.stats.distinct, generated), want, "{at}");
    }
}

/// The case has other totals in TLC once its set is named, and the check stops either way
#[track_caller]
fn moves(name: &str, set: &str, inv: &str) {
    for named in [false, true] {
        let got = run(set, inv, named);
        assert!(
            matches!(got, Err(Stop::Unsupported(_))),
            "{name}, named: {named}: {got:?}"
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
    moves("a tuple value", OF_TUPLES, r#"x = [i \in {0} |-> <<"a">>]"#);
    moves(
        "a tuple value with a scalar",
        OF_TUPLES,
        r"x = [i \in {0} |-> 1]",
    );
    let keys = r"{[i \in {<<0>>} |-> 1], [i \in {<<1>>} |-> 1]}";
    moves("a tuple key", keys, r#"x = [i \in {<<"a">>} |-> 1]"#);
    moves("a tuple key's lookup", keys, r#"x[<<"a">>] = 0"#);
    moves(
        "a tuple key's update",
        keys,
        r#"[x EXCEPT ![<<"a">>] = 1] = x"#,
    );
    moves(
        "a tuple on the path",
        OF_TUPLES,
        r#"[x EXCEPT ![0]["a"] = 1] = x"#,
    );
    moves("a tuple's index", OF_TUPLES, "x[0][7] = 0");
    moves(
        "an updated tuple",
        "{<<1>>, <<2>>}",
        r#"[x EXCEPT !["a"] = 1] = x"#,
    );
    moves(
        "an updated record",
        "{[a |-> 1], [a |-> 2]}",
        "[x EXCEPT ![1] = 1] = x",
    );
    moves(
        "a set of functions",
        r"[{0} -> {<<1>>, <<2>>}]",
        r#"x = [i \in {0} |-> <<"a">>]"#,
    );
    moves("a pair", r"{<<1>>, <<2>>} \X {2}", r#"x = <<<<"a">>, 2>>"#);
    moves("a record", "[a : {<<1>>, <<2>>}]", r#"x = [a |-> <<"b">>]"#);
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
    );
    moves(
        "a pair of TLC",
        "{1, 2}",
        r#"(x :> <<x>>) = (x :> <<"a">>)"#,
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
