//! A filter TLC keeps lazy tests a member only when a walk reaches it, so a predicate with an
//! effect runs between the members' continuations. Every answer here is TLC's (tla2tools.jar,
//! one worker)

use warpspec_interp::{Limits, Options, Report, Stop, Verdict, check};

/// Holds <<1,0>> at once and <<2,0>> only once register 1 is set
const ONCE_SET: &str = r"{t \in {1,2} \X {0} : t = <<1,0>> \/ TLCGet(1) = 1}";

/// Prints the first component of each member it tests
const PRINTING: &str = r"{t \in {1,2,3} \X {0} : PrintT(t[1])}";

/// A spec in a directory of its own, removed with it, so tests that run at once and name their
/// cases alike never share one
struct Model {
    dir: tempfile::TempDir,
}

impl Model {
    fn new(name: &str, body: &str, invariant: Option<&str>) -> Self {
        let dir = tempfile::Builder::new()
            .prefix(&format!("warpspec_filter_effects_{name}_"))
            .tempdir()
            .expect("a spec directory");
        let inv = invariant.unwrap_or("TRUE");
        std::fs::write(
            dir.path().join("M.tla"),
            format!(
                "---- MODULE M ----\nEXTENDS Integers, FiniteSets, TLC\nVARIABLES x, y\n\
                 ASSUME TLCSet(1, 0)\n{body}\nInv == {inv}\n====\n"
            ),
        )
        .expect("a spec");
        std::fs::write(
            dir.path().join("M.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        )
        .expect("a cfg");
        Self { dir }
    }

    /// An `Init` that sets register 1 after it assigns `x` a member of `set`
    fn sets_after(name: &str, set: &str, invariant: Option<&str>) -> Self {
        Self::new(
            name,
            &format!("Init == x \\in {set} /\\ TLCSet(1, 1) /\\ y = 0\nNext == UNCHANGED <<x, y>>"),
            invariant,
        )
    }

    /// An `Init` that assigns `x` the value of `expr`
    fn value(name: &str, expr: &str) -> Self {
        Self::new(
            name,
            &format!("Init == y = 0 /\\ x = ({expr})\nNext == UNCHANGED <<x, y>>"),
            None,
        )
    }

    fn run(self) -> Result<Report, Stop> {
        let options = Options {
            no_deadlock: true,
            ..Options::default()
        };
        let dir = self.dir.path();
        check(
            &dir.join("M.tla"),
            &dir.join("M.cfg"),
            &options,
            Limits::default(),
        )
    }

    #[track_caller]
    fn passes(self, generated: u64, distinct: u64) -> Report {
        let report = self.run().expect("an answer");
        assert_eq!(report.verdict, Verdict::Passed);
        assert_eq!(
            (report.stats.generated, report.stats.distinct),
            (generated, distinct)
        );
        report
    }

    /// The states of the counterexample to `Inv`
    #[track_caller]
    fn violates(self) -> Vec<serde_json::Value> {
        let report = self.run().expect("an answer");
        assert_eq!(
            report.verdict,
            Verdict::Violated {
                invariant: "Inv".into()
            }
        );
        let trace = report.trace.expect("a trace").json;
        (trace["trace"].as_array().expect("states").iter())
            .map(|state| state["vars"].clone())
            .collect()
    }

    #[track_caller]
    fn prints(self, want: &str) {
        let report = self.passes(2, 1);
        assert_eq!(report.prints.values().concat().join(" "), want);
    }

    #[track_caller]
    fn refuses(self) {
        let stop = match self.run().expect_err("a refusal") {
            Stop::Startup { stop, .. } => *stop,
            stop => stop,
        };
        assert!(matches!(stop, Stop::Unsupported(_)), "{stop:?}");
    }
}

/// The write that follows the first member lets the second pass, whichever sets enclose the
/// filter
#[test]
fn an_assignment_tests_a_member_after_the_state_of_the_one_before() {
    let product = r"({1,2} \X {0})";
    let bad = serde_json::json!({"x": [2, 0], "y": 0});
    for (name, set, generated, distinct) in [
        ("filter", ONCE_SET.to_string(), 4, 2),
        ("nested", format!(r"{{s \in {ONCE_SET} : TRUE}}"), 4, 2),
        (
            "cup_left",
            format!(r"({ONCE_SET} \cup ({{5}} \X {{5}}))"),
            6,
            3,
        ),
        (
            "cup_right",
            format!(r"(({{5}} \X {{5}}) \cup {{t \in {product} : TLCGet(1) = 1}})"),
            6,
            3,
        ),
        ("diff_left", format!(r"({ONCE_SET} \ {{<<9,9>>}})"), 4, 2),
        (
            "diff_right",
            format!(r"({product} \ {{t \in {product} : TLCGet(1) = 0 /\ t = <<2,0>>}})"),
            4,
            2,
        ),
        ("cap", format!(r"({ONCE_SET} \cap {product})"), 4, 2),
        ("union", format!("UNION {{{ONCE_SET}}}"), 4, 2),
    ] {
        Model::sets_after(name, &set, None).passes(generated, distinct);
        let states = Model::sets_after(name, &set, Some("x # <<2,0>>")).violates();
        assert_eq!(states, std::slice::from_ref(&bad), "{name}");
    }
}

#[test]
fn a_primed_assignment_tests_a_member_after_the_successor_of_the_one_before() {
    let body = format!(
        "Init == x = <<0,0>> /\\ y = 0\nNext == x' \\in {ONCE_SET} /\\ TLCSet(1, 1) /\\ y' = 0"
    );
    Model::new("primed", &body, None).passes(7, 3);
    let states = Model::new("primed_inv", &body, Some("x # <<2,0>>")).violates();
    assert_eq!(
        states,
        [
            serde_json::json!({"x": [0, 0], "y": 0}),
            serde_json::json!({"x": [2, 0], "y": 0})
        ]
    );
}

/// The enumerators of a product, record set and function set draw their next member before they
/// return one, so the write comes too late for the second member of their last part
#[test]
fn a_product_reads_one_member_ahead() {
    for (name, set, generated, distinct) in [
        ("product_left", format!(r"({ONCE_SET} \X {{7}})"), 2, 1),
        ("product_right", format!(r"({{7,8}} \X {ONCE_SET})"), 6, 3),
        ("record", format!("[a : {ONCE_SET}]"), 2, 1),
        ("function", format!("[{{1,2}} -> {ONCE_SET}]"), 2, 1),
    ] {
        Model::sets_after(name, &set, None).passes(generated, distinct);
    }
}

/// A repeat in the filter's base stays one in its walk
#[test]
fn a_filter_keeps_the_repeats_of_its_base() {
    let base = r"(({1,2} \X {0}) \cup ({1,2} \X {0}))";
    let set = format!(r"{{t \in {base} : t = <<1,0>> \/ TLCGet(1) = 1}}");
    Model::sets_after("repeats", &set, None).passes(6, 2);
}

#[test]
fn enabled_and_quantifiers_test_members_in_tlcs_order() {
    let enabled = format!(r"ENABLED (x' \in {ONCE_SET} /\ TLCSet(1, 1) /\ y' = 0 /\ x' = <<2,0>>)");
    Model::new(
        "enabled",
        "Init == x = <<0,0>> /\\ y = 0\nNext == UNCHANGED <<x, y>>",
        Some(&enabled),
    )
    .passes(2, 1);
    // an action's quantifier lists its set before the first instance runs
    Model::sets_after("subsets", &format!("SUBSET {ONCE_SET}"), None).passes(4, 2);
    // the walk of a product tests whether it is empty, and then reads ahead
    Model::value(
        "exists",
        &format!(r"\E p \in {PRINTING} \X {{5}} : p[1][1] = 1"),
    )
    .prints("1 1 2 3");
}

/// `isSubsetEq` stops at the first member outside the other set
#[test]
fn a_subset_test_stops_at_the_first_member_outside() {
    Model::value("subset", &format!(r"{PRINTING} \subseteq {{<<1,0>>}}")).prints("1 2");
}

/// `\cap` and `\` over sets TLC leaves unbuilt test no member until something walks them
#[test]
fn an_unused_difference_runs_no_predicate() {
    let body = |op: &str| {
        format!(
            "Init == x = 0 /\\ y = 0\n\
             Next == x' = (({{1,2}} \\X {{0}}) {op} {PRINTING}) /\\ y' = 1 /\\ x = 5"
        )
    };
    for (name, op) in [("dead_minus", r"\"), ("dead_cap", r"\cap")] {
        let report = Model::new(name, &body(op), None).passes(1, 1);
        assert!(report.prints.is_empty(), "{name}");
    }
}

/// A set of tuples, records or functions compared with a listed set asks each part whether it is
/// empty, in order up to the first that is, and otherwise walks its members reading one ahead
#[test]
fn a_comparison_lists_a_product_one_member_at_a_time() {
    for (name, expr, prints) in [
        ("empty_last", format!(r"({PRINTING} \X {{}}) = {{}}"), "1"),
        ("empty_first", format!(r"({{}} \X {PRINTING}) = {{}}"), ""),
        ("on_the_right", format!(r"{{}} = ({PRINTING} \X {{}})"), "1"),
        (
            "inside_cup",
            format!(r"((({PRINTING} \X {{1,2}}) \cup {{}}) \X {{}}) = {{}}"),
            "1",
        ),
        ("record", format!("[a : {PRINTING}, b : {{}}] = {{}}"), "1"),
        ("domain", format!("[{PRINTING} -> {{}}] = {{}}"), "1"),
        (
            "nonempty",
            format!(r"({PRINTING} \X {{5}}) # {{}}"),
            "1 1 2 3",
        ),
        (
            "function",
            format!("[{{1,2}} -> {PRINTING}] # {{}}"),
            "1 1 1 2 3 1 2 2 3 1 3 2 3 1",
        ),
    ] {
        Model::value(name, &expr).prints(prints);
    }
    // TLC keeps the listing in the set, so comparing it again runs no predicate
    Model::value(
        "compared_twice",
        &format!(r"LET S == {PRINTING} \X {{5}} IN S # {{}} /\ S # {{}}"),
    )
    .refuses();
}

/// TLC may keep a listed filter in place of its predicate, so a use after a listing is refused
/// rather than run the predicate again, while a single use is answered
#[test]
fn a_use_after_a_listing_is_refused() {
    let twice = |body: &str| format!("LET S == {PRINTING} IN {body}");
    Model::value("once", &twice("Cardinality(S)")).prints("1 2 3");
    Model::value("members", &twice(r"<<(<<1,0>> \in S), (<<2,0>> \in S)>>")).prints("1 2");
    Model::value("size_twice", &twice("Cardinality(S) + Cardinality(S)")).refuses();
    Model::value(
        "size_then_member",
        &twice(r"<<Cardinality(S), (<<2,0>> \in S)>>"),
    )
    .refuses();
    // a predicate with no effect can run again
    Model::value(
        "pure_twice",
        r"LET S == {t \in {1,2,3} \X {0} : t[1] < 3} IN Cardinality(S) + Cardinality(S)",
    )
    .passes(2, 1);
}

/// An operation that cannot list a set over a filter with an effect refuses it, where TLC has no
/// error, and answers one with no effect
#[test]
fn a_set_over_a_filter_raises_no_error_of_its_own() {
    for (name, expr) in [
        (
            "cup",
            format!(r"Cardinality({PRINTING} \cup ({{4}} \X {{0}}))"),
        ),
        (
            "cap",
            format!(r"Cardinality({PRINTING} \cap ({{1,2}} \X {{0}}))"),
        ),
        ("minus", format!(r"Cardinality({PRINTING} \ {{<<1,0>>}})")),
    ] {
        Model::value(name, &expr).refuses();
    }
    let pure = r"{t \in {1,2,3} \X {0} : t[1] < 3}";
    for (name, expr, size) in [
        ("pure_cup", format!(r"{pure} \cup ({{4}} \X {{0}})"), 3),
        ("pure_cap", format!(r"{pure} \cap ({{1}} \X {{0}})"), 1),
        ("pure_minus", format!(r"{pure} \ {{<<1,0>>}}"), 1),
    ] {
        let body = format!("Init == y = 0 /\\ x = Cardinality({expr})\nNext == UNCHANGED <<x, y>>");
        let states = Model::new(name, &body, Some("x = 0")).violates();
        assert_eq!(states, [serde_json::json!({"x": size, "y": 0})], "{name}");
    }
}
