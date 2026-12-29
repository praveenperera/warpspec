//! `verify validate-traces` against TLC: genuine counterexamples from the regression fixtures
//! pass, and each kind of corruption fails with a diagnosis naming the state or step. TLC
//! (`tla2tools.jar` and `java`) must be installed, as for every TLC-backed verify task

use std::path::{Path, PathBuf};
use std::time::Duration;

use serde_json::{Value, json};
use tempfile::TempDir;
use xtask::tlc_cache::{CacheSettings, DIR_VAR, TlcCache};
use xtask::verify::trace_validate::oracle::{Failure, Oracle};
use xtask::verify::trace_validate::report::Witness;
use xtask::verify::trace_validate::{
    Expect, Row, RowVerdict, ValidateOpts, report_case, tools_dir, validate_prefix_report,
    validate_report, validate_traces,
};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("xtask has a parent")
        .to_path_buf()
}

fn oracle(work: &Path) -> Oracle {
    let explicit = std::env::var_os("TRACE_VALIDATE_TOOLS").map(PathBuf::from);
    let tools = tools_dir(&root(), explicit).expect("tools dir");
    let settings = CacheSettings::from_vars(|name| {
        (name == DIR_VAR).then(|| work.join("oracle-cache").into_os_string())
    })
    .unwrap();
    Oracle::with_cache(&tools, Duration::from_secs(120), TlcCache::new(settings))
        .unwrap_or_else(|e| panic!("{e}; set TRACE_VALIDATE_TOOLS to the dir holding it"))
}

/// A counter that climbs to 5 and resets, with invariants and properties to violate
const COUNTER: &str = r"---- MODULE Counter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inc == x < 5 /\ x' = x + 1
Reset
    == x = 5 /\ x' = 0
Next == Inc \/ Reset
Low == x < 3
Below3 == x < 3
Tiny == x < 2
AlwaysLow == [](x < 3)
Early == [](x < 2)
EarlyAlias == (Early)
LOCAL Small == x < 2
SmallEarly == [](Small)
Bounded(n) == [](x < n)
ByCall == Bounded(2)
Loose == [](x < 9)
Slow == [][x' <= 1]_x
SmallStep == x' < 3
Below2 == x' < 2
Gate == IF x = 3 THEN 1 \div 0 = 0 ELSE TRUE
StepGate == IF x' = 3 THEN 1 \div 0 = 0 ELSE TRUE
NonZero == x # 0
ZeroGate == 1 \div x > 0
Okay == [](x < 9)
Broken == [](IF x = 1 THEN 1 \div 0 = 0 ELSE TRUE)
Combo == Okay /\ Broken /\ Okay
Fair == Init /\ [][Next]_x /\ WF_x(Next)
Unfair == Init /\ [][Next]_x
ReachesFive == <>(x = 5)
StaysLow == <>[](x < 5)
====
";

/// A spec and cfg in a scratch directory that also holds the TLC runs
struct Counter {
    dir: TempDir,
    name: &'static str,
}

impl Counter {
    /// The Counter spec with `cfg`
    fn new(cfg: &str) -> Self {
        Self::with_spec("Counter", COUNTER, cfg)
    }

    /// The module `name` with text `tla`, and `cfg`
    fn with_spec(name: &'static str, tla: &str, cfg: &str) -> Self {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::write(dir.path().join(format!("{name}.tla")), tla).expect("write spec");
        std::fs::write(dir.path().join(format!("{name}.cfg")), cfg).expect("write cfg");
        Self { dir, name }
    }

    fn check(&self, report: &Value) -> Row {
        self.check_expecting(report, Expect::Any)
    }

    fn check_expecting(&self, report: &Value, expect: Expect) -> Row {
        let d = self.dir.path();
        validate_report(
            &oracle(d),
            &d.join(format!("{}.tla", self.name)),
            &d.join(format!("{}.cfg", self.name)),
            report,
            expect,
            &d.join("work"),
        )
    }
}

/// A regression fixture's report, validated with TLC runs in a scratch directory
fn check_fixture(spec: &str, cfg: &str, report: &Value) -> Row {
    let work = tempfile::tempdir().expect("tempdir");
    let r = root().join("specs/regress");
    validate_report(
        &oracle(work.path()),
        &r.join(spec),
        &r.join(cfg),
        report,
        Expect::Any,
        work.path(),
    )
}

/// Trace steps from (action, tla map) pairs, numbered from 1
fn steps(states: &[(&str, Value)]) -> Vec<Value> {
    states
        .iter()
        .enumerate()
        .map(|(k, (action, tla))| json!({"action": action, "state": k + 1, "tla": tla}))
        .collect()
}

/// Counter states x = 0, 1, ... with `Inc` steps
fn counts(xs: &[i64]) -> Vec<(&'static str, Value)> {
    xs.iter()
        .enumerate()
        .map(|(k, x)| {
            let action = if k == 0 { "Initial predicate" } else { "Inc" };
            (action, json!({"x": x.to_string()}))
        })
        .collect()
}

fn invariant(name: &str, states: &[(&str, Value)]) -> Value {
    json!({"result": "violation", "violation": {"property": name}, "trace": steps(states)})
}

fn lasso(property: &str, stem: &[(&str, Value)], cycle: &[(&str, Value)], back: &str) -> Value {
    let all = steps(&[stem, cycle].concat());
    let (s, c) = all.split_at(stem.len());
    let back_to = if back == "Stuttering" {
        json!({"action": back, "state": stem.len() + 1})
    } else {
        json!({"action": back, "slot": 0, "state": stem.len() + 1})
    };
    json!({
        "result": "violation",
        "violation": {"kind": "temporal", "property": property},
        "lasso_trace": {"stem": s, "cycle": c, "back_to": back_to},
    })
}

fn assert_pass(row: &Row) {
    assert_eq!(row.verdict, RowVerdict::Pass, "{}", row.detail);
}

fn assert_fail(row: &Row, needle: &str) {
    assert_eq!(row.verdict, RowVerdict::Fail, "{}", row.detail);
    assert!(
        row.detail.contains(needle),
        "expected {needle:?} in {:?}",
        row.detail
    );
}

fn trace_rich() -> Vec<(&'static str, Value)> {
    let st =
        |hist: &str, info: &str, msgs: &str, pc: &str, queue: &str, seen: &str, trail: &str| {
            json!({
                "hist": hist, "info": info, "msgs": msgs, "pair": "<<0, \"x\">>", "pc": pc,
                "queue": queue, "seen": seen, "trail": trail,
            })
        };
    let empty = "(p1 :> {} @@ p2 :> {} @@ p3 :> {})";
    let info0 = "[count |-> 0, last |-> p1, ok |-> FALSE]";
    vec![
        (
            "Initial predicate",
            st(
                empty,
                info0,
                "{}",
                r#"(p1 :> "idle" @@ p2 :> "idle" @@ p3 :> "idle")"#,
                "<<>>",
                "<<FALSE, FALSE>>",
                "<<>>",
            ),
        ),
        (
            "Enqueue(p1)",
            st(
                empty,
                info0,
                "{}",
                r#"(p1 :> "wait" @@ p2 :> "idle" @@ p3 :> "idle")"#,
                "<<p1>>",
                "<<TRUE, FALSE>>",
                "<<>>",
            ),
        ),
        (
            "Enqueue(p2)",
            st(
                empty,
                info0,
                "{}",
                r#"(p1 :> "wait" @@ p2 :> "wait" @@ p3 :> "idle")"#,
                "<<p1, p2>>",
                "<<TRUE, FALSE>>",
                "<<>>",
            ),
        ),
        (
            "Enqueue(p3)",
            st(
                empty,
                info0,
                "{}",
                r#"(p1 :> "wait" @@ p2 :> "wait" @@ p3 :> "wait")"#,
                "<<p1, p2, p3>>",
                "<<TRUE, FALSE>>",
                "<<>>",
            ),
        ),
        (
            "Send(p1,0)",
            st(
                "(p1 :> {0, 7} @@ p2 :> {} @@ p3 :> {})",
                "[count |-> 1, last |-> p1, ok |-> TRUE]",
                "{[from |-> p1, val |-> 0]}",
                r#"(p1 :> "done" @@ p2 :> "wait" @@ p3 :> "wait")"#,
                "<<p1, p2, p3>>",
                "<<TRUE, TRUE>>",
                "<<[n |-> 0, who |-> p1]>>",
            ),
        ),
        (
            "Send(p2,0)",
            st(
                "(p1 :> {0, 7} @@ p2 :> {1, 7} @@ p3 :> {})",
                "[count |-> 2, last |-> p2, ok |-> TRUE]",
                "{[from |-> p1, val |-> 0], [from |-> p2, val |-> 1]}",
                r#"(p1 :> "done" @@ p2 :> "done" @@ p3 :> "wait")"#,
                "<<p1, p2, p3>>",
                "<<TRUE, FALSE>>",
                "<<[n |-> 0, who |-> p1], [n |-> 0, who |-> p2]>>",
            ),
        ),
    ]
}

#[test]
fn confirms_an_invariant_trace_with_model_values_and_named_actions() {
    let row = check_fixture(
        "TraceRich.tla",
        "TraceRich.cfg",
        &invariant("Safe", &trace_rich()),
    );
    assert_pass(&row);
    assert_eq!(row.counterexample, "invariant Safe");
    assert_eq!(row.states, "6");
    assert!(
        row.detail.contains("5/5 action names checked"),
        "{}",
        row.detail
    );
}

#[test]
fn refutes_a_step_under_the_wrong_action_name() {
    let mut trace = trace_rich();
    trace[1].0 = "Enqueue(p2)";
    let row = check_fixture("TraceRich.tla", "TraceRich.cfg", &invariant("Safe", &trace));
    assert_fail(&row, "step 1 -> 2 is not the action Enqueue(p2)");
}

#[test]
fn refutes_a_first_state_that_is_not_initial() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\n");
    assert_pass(&c.check(&invariant("Low", &counts(&[0, 1, 2, 3]))));
    assert_fail(
        &c.check(&invariant("Low", &counts(&[1, 2, 3]))),
        "state 1 is not an initial state",
    );
}

#[test]
fn refutes_a_jump_the_next_state_relation_does_not_allow() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\n");
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 3]))),
        "step 2 -> 3 (Inc) is not a step of the model",
    );
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 3]))),
        "x: 1 -> 3",
    );
}

#[test]
fn refutes_a_last_state_that_satisfies_the_invariant() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\n");
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 2]))),
        "state 3 satisfies Low",
    );
}

#[test]
fn refutes_a_trace_that_violates_an_invariant_before_its_end() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Tiny Low\n");
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 2, 3]))),
        "state 3 violates Tiny before the end of the trace",
    );
}

#[test]
fn refutes_an_invariant_tlc_would_not_report_first() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Below3 Low\n");
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 2, 3]))),
        "a check TLC makes before invariant Low already fails in state 4",
    );
}

#[test]
fn checks_a_box_property_tlc_reports_as_an_invariant() {
    let c = Counter::new("INIT Init\nNEXT Next\nPROPERTY AlwaysLow\n");
    assert_pass(&c.check(&invariant("AlwaysLow", &counts(&[0, 1, 2, 3]))));
    assert_fail(
        &c.check(&invariant("AlwaysLow", &counts(&[0, 1, 2]))),
        "state 3 satisfies AlwaysLow",
    );
    assert_fail(
        &c.check(&invariant("AlwaysLow", &counts(&[0, 1, 2, 3, 4]))),
        "state 4 violates AlwaysLow before the end of the trace",
    );
}

#[test]
fn refutes_a_trace_that_revisits_a_state() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\n");
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 0, 1, 2, 3]))),
        "state 3 repeats state 1",
    );
}

#[test]
fn checks_a_deadlock_trace() {
    let st = |owner: &str, pc: &str| json!({"owner": owner, "pc": pc});
    let full = vec![
        (
            "Initial predicate",
            st("[a |-> None, b |-> None]", "(P :> 0 @@ Q :> 0)"),
        ),
        (
            "Acquire(P)",
            st("[a |-> P, b |-> None]", "(P :> 1 @@ Q :> 0)"),
        ),
        ("Acquire(Q)", st("[a |-> P, b |-> Q]", "(P :> 1 @@ Q :> 1)")),
    ];
    let deadlock = |s: &[(&str, Value)]| json!({"result": "deadlock", "trace": steps(s)});
    let row = check_fixture("TraceDeadlock.tla", "TraceDeadlock.cfg", &deadlock(&full));
    assert_pass(&row);
    assert_eq!(row.counterexample, "deadlock");
    assert_fail(
        &check_fixture(
            "TraceDeadlock.tla",
            "TraceDeadlock.cfg",
            &deadlock(&full[..2]),
        ),
        "state 2 is not a deadlock",
    );
}

#[test]
fn checks_an_invariant_evaluation_error() {
    let error = |xs: &[i64]| {
        let s: Vec<(&str, Value)> = xs
            .iter()
            .enumerate()
            .map(|(k, x)| {
                (
                    if k == 0 { "Initial predicate" } else { "Next" },
                    json!({"x": x.to_string()}),
                )
            })
            .collect();
        json!({
            "result": "error",
            "error": {"kind": "evaluation", "invariant": "InvNone"},
            "trace": steps(&s),
        })
    };
    assert_pass(&check_fixture(
        "ChooseNone.tla",
        "ChooseNoneInv.cfg",
        &error(&[0, 1]),
    ));
    assert_fail(
        &check_fixture("ChooseNone.tla", "ChooseNoneInv.cfg", &error(&[0])),
        "TLC evaluates InvNone in state 1 without error",
    );
}

#[test]
fn checks_the_path_to_an_overflow_computing_a_successor() {
    let overflow = |xs: &[i64]| {
        let s: Vec<(&str, Value)> = xs
            .iter()
            .enumerate()
            .map(|(k, x)| {
                (
                    if k == 0 { "Initial predicate" } else { "Inc" },
                    json!({"x": x.to_string()}),
                )
            })
            .collect();
        json!({
            "result": "stopped",
            "error": {"kind": "encoding_overflow", "invariant": null, "action": "Div"},
            "trace": steps(&s),
        })
    };
    // Div divides by zero at x = 2, which TLC reports expanding that state
    let row = check_fixture(
        "TraceOverflow.tla",
        "TraceOverflow.cfg",
        &overflow(&[0, 1, 2]),
    );
    assert_pass(&row);
    assert_eq!(
        row.counterexample,
        "encoding overflow computing a successor by Div"
    );
    assert!(
        row.detail.contains("TLC replays all 3 states"),
        "{}",
        row.detail
    );
    // a corrupted state in the middle of the path
    assert_fail(
        &check_fixture(
            "TraceOverflow.tla",
            "TraceOverflow.cfg",
            &overflow(&[0, 3, 2]),
        ),
        "step 1 -> 2 (Inc) is not a step of the model",
    );
}

#[test]
fn confirms_a_stuttering_lasso_of_an_unfair_spec() {
    let c = Counter::new("SPECIFICATION Unfair\nPROPERTY ReachesFive\n");
    let row = c.check(&lasso(
        "ReachesFive",
        &counts(&[0, 1]),
        &inc(&[2]),
        "Stuttering",
    ));
    assert_pass(&row);
    assert_eq!(row.counterexample, "lasso ReachesFive");
    assert_eq!(row.states, "2+1");
}

fn inc(xs: &[i64]) -> Vec<(&'static str, Value)> {
    xs.iter()
        .map(|x| ("Inc", json!({"x": x.to_string()})))
        .collect()
}

#[test]
fn refutes_a_lasso_that_does_not_start_in_an_initial_state() {
    let c = Counter::new("SPECIFICATION Unfair\nPROPERTY ReachesFive\n");
    assert_fail(
        &c.check(&lasso(
            "ReachesFive",
            &counts(&[1, 2]),
            &inc(&[3]),
            "Stuttering",
        )),
        "state 1 is not an initial state of Unfair",
    );
}

#[test]
fn refutes_a_lasso_with_an_illegal_stem_step() {
    let c = Counter::new("SPECIFICATION Unfair\nPROPERTY ReachesFive\n");
    assert_fail(
        &c.check(&lasso(
            "ReachesFive",
            &counts(&[0, 2]),
            &inc(&[3]),
            "Stuttering",
        )),
        "step 1 -> 2 is not a [Next]_vars step of Unfair",
    );
}

#[test]
fn checks_the_step_that_closes_the_cycle() {
    let c = Counter::new("SPECIFICATION Fair\nPROPERTY StaysLow\n");
    let full = counts(&[0, 1, 2, 3, 4, 5]);
    let row = c.check(&lasso("StaysLow", &[], &full, "Reset"));
    assert_pass(&row);
    assert!(
        row.detail.contains("6/6 action names checked"),
        "{}",
        row.detail
    );
    // 2 -> 0 is no step of the counter
    assert_fail(
        &c.check(&lasso("StaysLow", &[], &counts(&[0, 1, 2]), "Reset")),
        "the closing step 3 -> 1 is not a [Next]_vars step of Fair",
    );
    // 5 -> 0 is a Reset, not an Inc
    assert_fail(
        &c.check(&lasso("StaysLow", &[], &full, "Inc")),
        "the closing step 6 -> 1 is not the action Inc",
    );
}

#[test]
fn refutes_a_lasso_that_is_not_fair() {
    let c = Counter::new("SPECIFICATION Fair\nPROPERTY ReachesFive\n");
    assert_fail(
        &c.check(&lasso(
            "ReachesFive",
            &counts(&[0, 1]),
            &inc(&[2]),
            "Stuttering",
        )),
        "the lasso is not a fair behavior",
    );
}

#[test]
fn refutes_a_lasso_that_satisfies_the_property() {
    let c = Counter::new("SPECIFICATION Fair\nPROPERTY ReachesFive\n");
    assert_fail(
        &c.check(&lasso(
            "ReachesFive",
            &[],
            &counts(&[0, 1, 2, 3, 4, 5]),
            "Reset",
        )),
        "the lasso satisfies ReachesFive",
    );
}

#[test]
fn rejects_malformed_and_missing_counterexamples() {
    let c = Counter::new("SPECIFICATION Fair\nPROPERTY ReachesFive\n");
    let mut bad = lasso("ReachesFive", &[], &counts(&[0, 1, 2, 3, 4, 5]), "Reset");
    bad["lasso_trace"]["back_to"]["state"] = json!(3);
    assert_fail(&c.check(&bad), "malformed: `back_to` returns to state 3");

    // a one-state cycle closes by stuttering, which allows any action name
    let c = Counter::new("SPECIFICATION Unfair\nPROPERTY ReachesFive\n");
    assert_fail(
        &c.check(&lasso("ReachesFive", &counts(&[0]), &inc(&[1]), "Inc")),
        "malformed: a one-state cycle closes with Inc, not a stuttering step",
    );

    let missing = json!({"result": "violation", "violation": {"property": "Low"}});
    assert_fail(
        &c.check_expecting(&missing, Expect::Safety),
        "warpspec printed none",
    );
    // a fixture whose trace cannot be printed by design waives it, but not a wrong one
    let low = || Expect::Untraced(Witness::Invariant("Low".into()));
    let waived = c.check_expecting(&missing, low());
    assert_eq!(waived.verdict, RowVerdict::Skip, "{waived:?}");
    assert_fail(
        &c.check_expecting(
            &lasso("ReachesFive", &[], &counts(&[0, 1, 2, 3, 4, 5]), "Reset"),
            low(),
        ),
        "the other kind of counterexample",
    );
    // the waiver covers the trace, not the verdict: a pass, or a failure of another kind or
    // of another invariant, is still refuted
    assert_fail(
        &c.check_expecting(&json!({"result": "ok"}), low()),
        "TLC finds invariant Low, but warpspec reported result ok",
    );
    let error = json!({"result": "error", "error": {"kind": "encoding_overflow"}});
    assert_fail(
        &c.check_expecting(&error, low()),
        "TLC finds invariant Low, but warpspec reported",
    );
    let deadlock = json!({"result": "deadlock"});
    assert_fail(
        &c.check_expecting(&deadlock, low()),
        "TLC finds invariant Low, but warpspec reported deadlock without a trace",
    );
    let other = json!({"result": "violation", "violation": {"property": "High"}});
    assert_fail(
        &c.check_expecting(&other, low()),
        "TLC finds invariant Low, but warpspec reported invariant High without a trace",
    );
    let waived = c.check_expecting(&deadlock, Expect::Untraced(Witness::Deadlock));
    assert_eq!(waived.verdict, RowVerdict::Skip, "{waived:?}");
    let skipped = c.check(&json!({"result": "ok"}));
    assert_eq!(skipped.verdict, RowVerdict::Skip);
}

#[test]
fn requires_every_state_to_give_exactly_the_specs_variables() {
    let spec = r"---- MODULE Two ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y \in {0, 1}
Next == x' = x + 1 /\ y' = y
Inv == x < 5
====
";
    let c = Counter::with_spec("Two", spec, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let st = |x: i64| json!({"x": x.to_string()});
    // with y left out, both initial states match state 1, and x = 99 is no successor of either
    let partial = invariant("Inv", &[("Initial predicate", st(0)), ("Next", st(99))]);
    assert_fail(&c.check(&partial), "missing: y");
    let extra = invariant(
        "Inv",
        &[("Initial predicate", json!({"x": "0", "y": "0", "z": "0"}))],
    );
    assert_fail(&c.check(&extra), "unknown: z");
}

#[test]
fn reads_model_values_as_values_not_as_the_specs_constants() {
    let spec = r"---- MODULE Alias ----
CONSTANT A
VARIABLE x
Init == x = A
Next == x' = x
Never == FALSE
====
";
    let c = Counter::with_spec(
        "Alias",
        spec,
        "CONSTANT A = a\nINIT Init\nNEXT Next\nINVARIANT Never\n",
    );
    let at = |v: &str| invariant("Never", &[("Initial predicate", json!({"x": v}))]);
    assert_pass(&c.check(&at("a")));
    // `A` names the constant, whose value is the model value `a`, not the model value `A`
    assert_fail(&c.check(&at("A")), "state 1 is not an initial state");
}

#[test]
fn checks_box_properties_before_the_end_of_an_invariant_trace() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\nPROPERTY Early\n");
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 2, 3]))),
        "state 3 violates Early before the end of the trace",
    );
}

#[test]
fn checks_action_names_whose_definition_breaks_the_line() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Tiny\n");
    let mut trace = counts(&[0, 1, 2]);
    trace[1].0 = "Reset";
    assert_fail(
        &c.check(&invariant("Tiny", &trace)),
        "step 1 -> 2 is not the action Reset",
    );
}

#[test]
fn does_not_expand_the_violating_last_state() {
    // Next fails to evaluate at x = 1, but TLC reports Safe on that state before expanding it
    let spec = r"---- MODULE Stop ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = x + 1 /\ 1 \div (1 - x) > 0
Safe == x = 0
====
";
    let c = Counter::with_spec("Stop", spec, "INIT Init\nNEXT Next\nINVARIANT Safe\n");
    let trace = [
        ("Initial predicate", json!({"x": "0"})),
        ("Next", json!({"x": "1"})),
    ];
    assert_pass(&c.check(&invariant("Safe", &trace)));
}

#[test]
fn confirms_a_box_property_on_any_violating_successor() {
    let spec = r"---- MODULE Fork ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' \in {1, 2}
Zero == [](x = 0)
Choice == [](CHOOSE b \in {x < 1} : b)
====
";
    let c = Counter::with_spec("Fork", spec, "INIT Init\nNEXT Next\nPROPERTY Zero Choice\n");
    let to = |x: &str| {
        [
            ("Initial predicate", json!({"x": "0"})),
            ("Next", json!({"x": x})),
        ]
    };
    // TLC's own search may meet x = 1 first; x = 2 violates Zero just as well
    assert_pass(&c.check(&invariant("Zero", &to("2"))));
    let c = Counter::with_spec("Fork", spec, "INIT Init\nNEXT Next\nPROPERTY Choice\n");
    let error = json!({
        "result": "error",
        "error": {"kind": "evaluation", "invariant": "Choice"},
        "trace": steps(&to("1")),
    });
    assert_pass(&c.check(&error));
}

#[test]
fn keeps_apart_cases_whose_names_slug_alike() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\n");
    let d = c.dir.path();
    let mut good = invariant("Low", &counts(&[0, 1, 2, 3]));
    good["spec"] = json!("Counter.tla");
    good["cfg"] = json!("Counter.cfg");
    let mut bad = invariant("Low", &counts(&[1, 2, 3]));
    bad["spec"] = json!("Counter.tla");
    bad["cfg"] = json!("Counter.cfg");
    let (a, b) = (d.join("loop-good.json"), d.join("loop_good.json"));
    std::fs::write(&a, good.to_string()).expect("write");
    std::fs::write(&b, bad.to_string()).expect("write");
    let opts = ValidateOpts {
        cases: vec![
            report_case(&a).expect("case"),
            report_case(&b).expect("case"),
        ],
        warpspec: None,
        oracle: oracle(d),
        jobs: 2,
        work: d.join("work"),
        tsv: None,
    };
    let rows = validate_traces(&opts).expect("validates");
    assert_pass(&rows[0]);
    assert_fail(&rows[1], "state 1 is not an initial state");
}

#[test]
fn refutes_a_deadlock_the_config_does_not_check() {
    let spec = r"---- MODULE Halt ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inc == x < 1 /\ x' = x + 1
Next == Inc
====
";
    let trace = json!({"result": "deadlock", "trace": steps(&counts(&[0, 1]))});
    let checked = Counter::with_spec("Halt", spec, "INIT Init\nNEXT Next\n");
    let row = checked.check(&trace);
    assert_pass(&row);
    assert_eq!(row.counterexample, "deadlock");
    let unchecked =
        Counter::with_spec("Halt", spec, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n");
    assert_fail(
        &unchecked.check(&trace),
        "the config sets CHECK_DEADLOCK FALSE",
    );
}

#[test]
fn refutes_action_names_that_are_no_step_of_the_spec() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\n");
    let mut trace = counts(&[0, 1, 2, 3]);
    trace[2].0 = "Stepp";
    assert_fail(
        &c.check(&invariant("Low", &trace)),
        "step 2 -> 3: `Stepp` names no operator of the spec",
    );
    trace[2].0 = "Inc(1)";
    assert_fail(
        &c.check(&invariant("Low", &trace)),
        "step 2 -> 3: `Inc(1)` gives Inc 1 argument, but it takes 0",
    );

    let c = Counter::new("SPECIFICATION Fair\nPROPERTY StaysLow\n");
    let mut stem = counts(&[0, 1, 2, 3, 4, 5]);
    stem[3].0 = "Stepp";
    assert_fail(
        &c.check(&lasso("StaysLow", &[], &stem, "Reset")),
        "step 3 -> 4: `Stepp` names no operator of the spec",
    );
    assert_fail(
        &c.check(&lasso(
            "StaysLow",
            &[],
            &counts(&[0, 1, 2, 3, 4, 5]),
            "Stepp",
        )),
        "the closing step 6 -> 1: `Stepp` names no operator of the spec",
    );
}

#[test]
fn checks_box_properties_through_aliases_and_local_definitions() {
    for (prop, name) in [
        ("EarlyAlias", "Early (of PROPERTY EarlyAlias)"),
        ("SmallEarly", "Small (of PROPERTY SmallEarly)"),
    ] {
        let c = Counter::new(&format!("INIT Init\nNEXT Next\nPROPERTY {prop}\n"));
        assert_pass(&c.check(&invariant(prop, &counts(&[0, 1, 2]))));
        let c = Counter::new(&format!(
            "INIT Init\nNEXT Next\nINVARIANT Low\nPROPERTY {prop}\n"
        ));
        assert_fail(
            &c.check(&invariant("Low", &counts(&[0, 1, 2, 3]))),
            &format!("state 3 violates {name} before the end of the trace"),
        );
    }
}

#[test]
fn a_hidden_box_property_makes_replay_unavailable() {
    let c = Counter::with_spec(
        "Top",
        "---- MODULE Top ----\nEXTENDS Base\nInit == x = 0\nNext == x' = x + 1\nLow == x < 3\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Low\nPROPERTY Hidden\n",
    );
    std::fs::write(
        c.dir.path().join("Base.tla"),
        "---- MODULE Base ----\nEXTENDS Naturals\nVARIABLE x\nLOCAL Small == x < 2\nHidden == [](Small)\n====\n",
    )
    .expect("write Base");
    let row = c.check(&invariant("Low", &counts(&[0, 1, 2, 3])));
    assert_eq!(row.verdict, RowVerdict::Unavailable);
}

#[test]
fn reads_reserved_cfg_words_and_standard_set_names_as_model_values() {
    let spec = r"---- MODULE Alias ----
EXTENDS Naturals
CONSTANTS A, B
VARIABLE x
Init == x = <<A, B>>
Next == x' = x
Never == FALSE
====
";
    let c = Counter::with_spec(
        "Alias",
        spec,
        "CONSTANT A = NEXT\nCONSTANT B = Nat\nINIT Init\nNEXT Next\nINVARIANT Never\n",
    );
    let at = |v: &str| invariant("Never", &[("Initial predicate", json!({"x": v}))]);
    assert_pass(&c.check(&at("<<NEXT, Nat>>")));
    assert_fail(
        &c.check(&at("<<NEXT, NEXT>>")),
        "state 1 is not an initial state",
    );
}

#[test]
fn checks_box_properties_through_calls_and_config_replacements() {
    let c = Counter::new("INIT Init\nNEXT Next\nPROPERTY ByCall\n");
    assert_pass(&c.check(&invariant("ByCall", &counts(&[0, 1, 2]))));
    // TLC reports the clause by the operator called
    assert_pass(&c.check(&invariant("Bounded", &counts(&[0, 1, 2]))));
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\nPROPERTY ByCall\n");
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 2, 3]))),
        "state 3 violates Bounded (of PROPERTY ByCall) before the end of the trace",
    );
    // TLC reports Loose; WarpSpec can name its replacement Early.
    let c = Counter::new(
        "CONSTANT Loose <- Early\nINIT Init\nNEXT Next\nINVARIANT Low\nPROPERTY Loose\n",
    );
    for name in ["Loose", "Early"] {
        assert_pass(&c.check(&invariant(name, &counts(&[0, 1, 2]))));
    }
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 2, 3]))),
        "state 3 violates Loose before the end of the trace",
    );
}

#[test]
fn checks_action_properties_on_every_step_tlc_expands() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\nPROPERTY Slow\n");
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 2, 3]))),
        "step 2 -> 3 violates the action property Slow before the end of the trace",
    );
    // TLC checks the violating last state's invariants before the step into it
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Tiny\nPROPERTY Slow\n");
    assert_pass(&c.check(&invariant("Tiny", &counts(&[0, 1, 2]))));
}

#[test]
fn lets_the_violating_last_step_break_the_action_constraint() {
    // TLC checks invariants on a successor the ACTION_CONSTRAINT keeps it from exploring
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\nACTION_CONSTRAINT SmallStep\n");
    assert_pass(&c.check(&invariant("Low", &counts(&[0, 1, 2, 3]))));
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\nACTION_CONSTRAINT Below2\n");
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 2, 3]))),
        "step 2 -> 3 violates the ACTION_CONSTRAINT",
    );
}

#[test]
fn refutes_a_lasso_that_stutters_on_a_deadlock() {
    let spec = r"---- MODULE Stuck ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inc == x < 1 /\ x' = x + 1
Keep == UNCHANGED x
Spec == Init /\ [][Inc]_x
ReachesTwo == <>(x = 2)
====
";
    let report = lasso("ReachesTwo", &counts(&[0]), &inc(&[1]), "Stuttering");
    // the same behavior, its stutter on the deadlock written as a step of its own
    let unrolled = lasso(
        "ReachesTwo",
        &counts(&[0]),
        &[("Inc", json!({"x": "1"})), ("Keep", json!({"x": "1"}))],
        "Keep",
    );
    let c = Counter::with_spec("Stuck", spec, "SPECIFICATION Spec\nPROPERTY ReachesTwo\n");
    for report in [&report, &unrolled] {
        assert_fail(
            &c.check(report),
            "lasso state 2, which the lasso repeats, has no successor",
        );
    }
    let c = Counter::with_spec(
        "Stuck",
        spec,
        "SPECIFICATION Spec\nPROPERTY ReachesTwo\nCHECK_DEADLOCK FALSE\n",
    );
    assert_pass(&c.check(&report));
    assert_pass(&c.check(&unrolled));
}

#[test]
fn continued_search_reaches_two_failures_in_the_same_state() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low Below3\n");
    let states = counts(&[0, 1, 2, 3]);
    let mut report = invariant("Low", &states);
    report["violations"] = json!(["Low", "Below3"].map(|name| json!({
        "kind":"invariant", "name":name, "states":1, "depth":4, "trace":steps(&states)
    })));
    assert_pass(&c.check(&report));
    assert_eq!(
        c.check(&invariant("Below3", &states)).verdict,
        RowVerdict::Fail
    );
    let fatal = Counter::new("INIT Init\nNEXT Next\nINVARIANT Gate Low Below3\n");
    assert_eq!(fatal.check(&report).verdict, RowVerdict::Fail);
}

#[test]
fn checks_every_trace_of_a_continued_search() {
    // with --continue, the trace to Low's first failure passes the state that fails Tiny
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low Tiny\n");
    let report = |low: &[i64]| {
        let tiny = steps(&counts(&[0, 1, 2]));
        json!({
            "result": "violation",
            "violation": {"property": "Tiny"},
            "trace": tiny,
            "violations": [
                {"kind": "invariant", "name": "Tiny", "states": 1, "depth": 3, "trace": tiny},
                {"kind": "invariant", "name": "Low", "states": 3, "depth": 4, "trace": steps(&counts(low))},
                {"kind": "encoding_overflow", "name": null, "states": 1, "depth": 2, "trace": null},
            ],
        })
    };
    let row = c.check(&report(&[0, 1, 2, 3]));
    assert_pass(&row);
    assert_eq!(row.counterexample, "invariant Tiny; invariant Low");
    let mut partial = report(&[0, 1, 2, 3]);
    partial["violations"][1]["trace"] = Value::Null;
    assert_fail(&c.check(&partial), "invariant Low without a trace");
    assert!(
        row.detail.starts_with("all 2 traces confirmed"),
        "{}",
        row.detail
    );
    assert_fail(
        &c.check(&report(&[0, 1, 2])),
        "1 of 2 traces fail; invariant Low: state 3 satisfies Low",
    );
    assert_fail(
        &c.check(&report(&[0, 2, 3])),
        "invariant Low: step 1 -> 2 (Inc) is not a step of the model",
    );
}

#[test]
fn reaches_tlc_without_clashing_with_the_specs_definitions() {
    // `Any` is also an operator of TLC, which the spec does not extend
    let spec = r"---- MODULE Clash ----
EXTENDS Naturals
VARIABLE f
Any == 0
Init == f = [p \in {1, 2} |-> Any]
Inc == f[1] < 2 /\ f' = [f EXCEPT ![1] = f[1] + 1]
Next == Inc
Low == f[1] < 2
====
";
    let c = Counter::with_spec("Clash", spec, "INIT Init\nNEXT Next\nINVARIANT Low\n");
    let f = |a: i64| json!({"f": format!("(1 :> {a} @@ 2 :> 0)")});
    let trace = [("Initial predicate", f(0)), ("Inc", f(1)), ("Inc", f(2))];
    assert_pass(&c.check(&invariant("Low", &trace)));
}

#[test]
fn checks_the_top_level_trace_of_a_continued_search() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\n");
    let good = steps(&counts(&[0, 1, 2, 3]));
    let bad = steps(&counts(&[0, 1, 2, 99]));
    let report = |top: &Vec<Value>, list: Value| {
        json!({
            "result": "violation",
            "violation": {"property": "Low"},
            "trace": top,
            "violations": list,
        })
    };
    let entry =
        json!([{"kind": "invariant", "name": "Low", "states": 1, "depth": 4, "trace": good}]);
    let row = c.check(&report(&good, entry.clone()));
    assert_pass(&row);
    assert_eq!(row.counterexample, "invariant Low");
    // a good entry in the list does not vouch for a corrupt top-level trace
    assert_fail(
        &c.check(&report(&bad, entry)),
        "malformed: the top-level `trace` is not the trace of `violations[0]`",
    );
    assert_fail(
        &c.check(&report(&bad, json!([]))),
        "step 3 -> 4 (Inc) is not a step of the model",
    );
}

#[test]
fn rejects_continued_reports_warpspec_does_not_write() {
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Tiny Low\n");
    let tiny = steps(&counts(&[0, 1, 2]));
    let low = steps(&counts(&[0, 1, 2, 3]));
    let entry =
        json!({"kind": "invariant", "name": "Tiny", "states": 1, "depth": 3, "trace": tiny});
    // an empty list is a search that found nothing, so a trace beside it is a first
    // failure's, and Low's passes the state that fails Tiny
    assert_fail(
        &c.check(&json!({
            "result": "violation",
            "violation": {"property": "Low"},
            "trace": low,
            "violations": [],
        })),
        "state 3 violates Tiny before the end of the trace",
    );
    // the top level repeats the list's first failure
    assert_fail(
        &c.check(&json!({
            "result": "violation",
            "violation": {"property": "Low"},
            "violations": [entry],
        })),
        "malformed: the top level reports invariant Low but `violations[0]` lists invariant Tiny",
    );
    assert_fail(
        &c.check(&json!({"result": "ok", "trace": tiny, "violations": [entry]})),
        "malformed: the report's result `ok` is not the failure `violations[0]` lists",
    );
    // a report that passes carries no trace
    assert_fail(
        &c.check(&json!({"result": "ok", "trace": steps(&counts(&[55])), "violations": []})),
        "malformed: a report that passes carries a `trace`",
    );
    assert_eq!(
        c.check(&json!({"result": "ok", "violations": []})).verdict,
        RowVerdict::Skip
    );
}

#[test]
fn finds_the_next_action_beside_parameterized_initial_predicates() {
    let state = |a: u32, b: u32| json!({"a": a.to_string(), "b": b.to_string()});
    let report = lasso(
        "Back",
        &[("Initial predicate", state(0, 0)), ("Next", state(1, 0))],
        &[
            ("Next", state(0, 1)),
            ("Next", state(1, 1)),
            ("Next", state(0, 2)),
        ],
        "Next",
    );
    assert_pass(&check_fixture(
        "ParamStateLive.tla",
        "ParamStateLiveBack.cfg",
        &report,
    ));
}

#[test]
fn refutes_a_lasso_step_that_is_no_step_of_next() {
    // [][Next]_x lets y change, but TLC only takes Next's steps, which never happen
    let spec = r"---- MODULE Partial ----
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x = 1 /\ UNCHANGED <<x, y>>
Up == x' = x /\ y = 0 /\ y' = 1
Down == x' = x /\ y = 1 /\ y' = 0
Spec == Init /\ [][Next]_x
Live == <>(y = 2)
====
";
    let c = Counter::with_spec("Partial", spec, "SPECIFICATION Spec\nPROPERTY Live\n");
    let st = |y: i64| json!({"x": "0", "y": y.to_string()});
    let report = lasso(
        "Live",
        &[],
        &[("Initial predicate", st(0)), ("Up", st(1))],
        "Down",
    );
    assert_fail(
        &c.check(&report),
        "step 1 -> 2 is not a step of the next-state action",
    );
}

#[test]
fn refutes_a_last_state_whose_constraints_fail_to_evaluate() {
    // TLC evaluates the constraints of a new state before its invariants
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\nCONSTRAINT Gate\n");
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 2, 3]))),
        "evaluating CONSTRAINT Gate in state 4 is an error",
    );
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\nACTION_CONSTRAINT StepGate\n");
    assert_fail(
        &c.check(&invariant("Low", &counts(&[0, 1, 2, 3]))),
        "evaluating the ACTION_CONSTRAINT on step 3 -> 4 is an error",
    );
}

#[test]
fn evaluates_constraints_only_as_far_as_tlc_does() {
    let low = invariant("Low", &counts(&[0, 1, 2, 3]));
    // TLC stops at the first CONSTRAINT that is FALSE, and only then reaches the
    // ACTION_CONSTRAINTs, so x = 3 failing Below3 spares Gate and StepGate
    for cfg in [
        "CONSTRAINT Below3 Gate\n",
        "CONSTRAINT Below3\nACTION_CONSTRAINT StepGate\n",
    ] {
        let c = Counter::new(&format!("INIT Init\nNEXT Next\nINVARIANT Low\n{cfg}"));
        assert_pass(&c.check(&low));
    }
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT Low\nCONSTRAINT Gate Below3\n");
    assert_fail(
        &c.check(&low),
        "evaluating CONSTRAINT Gate in state 4 is an error",
    );
    // TLC evaluates the constraints of an initial state before its invariants too
    let zero = invariant("NonZero", &counts(&[0]));
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT NonZero\n");
    assert_pass(&c.check(&zero));
    let c = Counter::new("INIT Init\nNEXT Next\nINVARIANT NonZero\nCONSTRAINT ZeroGate\n");
    assert_fail(
        &c.check(&zero),
        "evaluating CONSTRAINT ZeroGate in state 1 is an error",
    );
}

#[test]
fn follows_a_specification_through_an_instance() {
    let toggler = r"---- MODULE Toggler ----
EXTENDS Naturals
VARIABLE y
Init == y = 0
Toggle == y' = 1 - y
Behavior == Init /\ [][Toggle]_y
====
";
    let spec = r"---- MODULE Wrapped ----
EXTENDS Naturals
VARIABLES x, z
I == INSTANCE Toggler WITH y <- x
Spec == I!Behavior /\ z = 0
Flip == z' = 1 - z /\ x' = x
Live == <>(x = 2)
====
";
    let c = Counter::with_spec("Wrapped", spec, "SPECIFICATION Spec\nPROPERTY Live\n");
    std::fs::write(c.dir.path().join("Toggler.tla"), toggler).expect("write instance");
    let st = |x: i64, z: i64| json!({"x": x.to_string(), "z": z.to_string()});
    assert_pass(&c.check(&lasso(
        "Live",
        &[],
        &[("Initial predicate", st(0, 0)), ("I!Toggle", st(1, 0))],
        "I!Toggle",
    )));
    // the instance's subscript lets z change, but TLC only takes Toggle's steps
    assert_fail(
        &c.check(&lasso(
            "Live",
            &[],
            &[("Initial predicate", st(0, 0)), ("Flip", st(0, 1))],
            "Flip",
        )),
        "step 1 -> 2 is not a step of the next-state action",
    );
}

#[test]
fn pins_an_evaluation_error_on_the_clause_that_raises_it() {
    let c = Counter::new("INIT Init\nNEXT Next\nPROPERTY Combo\n");
    let error = |name: &str| {
        json!({
            "result": "error",
            "error": {"kind": "evaluation", "invariant": name},
            "trace": steps(&counts(&[0, 1])),
        })
    };
    assert_pass(&c.check(&error("Broken")));
    // Okay holds at x = 1; the error is Broken's, which TLC checks before the second Okay
    assert_fail(
        &c.check(&error("Okay")),
        "evaluating a check TLC makes before property Okay (of PROPERTY Combo) is an error in state 2",
    );
}

#[test]
fn an_action_prefix_must_end_on_the_named_failing_step() {
    let c = Counter::new("INIT Init\nNEXT Next\nPROPERTY Slow\n");
    let dir = c.dir.path();
    let check = |property: &str, states: &[i64]| {
        let report = json!({
            "result": "violation",
            "violation": {"kind": "action", "property": property},
            "trace": steps(&counts(states)),
        });
        validate_prefix_report(
            &oracle(dir),
            &dir.join("Counter.tla"),
            &dir.join("Counter.cfg"),
            &report,
            &dir.join("work"),
        )
    };
    assert_eq!(
        check("Slow", &[0, 1, 2]).unwrap(),
        "TLC confirms the last step of 3 states violates Slow"
    );
    for (property, states) in [
        ("Slow", &[0, 1][..]),
        ("Slow", &[0, 1, 3]),
        ("Slow", &[0, 1, 2, 3]),
        ("SmallStep", &[0, 1, 2]),
    ] {
        assert!(matches!(check(property, states), Err(Failure::Refuted(_))));
    }
}

#[test]
fn a_finite_prefix_must_refute_its_property_at_its_last_state() {
    let c = Counter::with_spec(
        "Prefix",
        r"---- MODULE Prefix ----
EXTENDS Naturals
CONSTANT Tag
VARIABLES x, tag
Init == x = 0 /\ tag = Tag
Next == x < 3 /\ x' = x + 1 /\ UNCHANGED tag
Spec == Init /\ [][Next]_<<x, tag>>
StaysLow == []((x = 0) => [](x < 2))
Reaches == <>(x = 3)
====
",
        "CONSTANT Tag = mv\nSPECIFICATION Spec\nPROPERTY StaysLow Reaches\nCHECK_DEADLOCK FALSE\n",
    );
    let d = c.dir.path();
    let check = |property: &str, len: usize| {
        let trace: Vec<_> = (0..len)
            .map(|k| {
                let action = if k == 0 { "Initial predicate" } else { "Next" };
                (action, json!({"x": k.to_string(), "tag": "mv"}))
            })
            .collect();
        let report = json!({
            "result": "violation",
            "violation": {"kind": "safety_temporal", "property": property},
            "trace": steps(&trace),
        });
        validate_prefix_report(
            &oracle(d),
            &d.join("Prefix.tla"),
            &d.join("Prefix.cfg"),
            &report,
            &d.join("work"),
        )
    };
    assert_eq!(
        check("StaysLow", 3).unwrap(),
        "TLC confirms that the prefix of 3 states violates StaysLow"
    );
    for (property, len, why) in [
        (
            "StaysLow",
            2,
            "the prefix of 2 states does not violate StaysLow",
        ),
        ("StaysLow", 4, "state 3 already violates StaysLow"),
        ("Reaches", 3, "TLC needs a cycle after it"),
        ("Init", 1, "Init is not a PROPERTY of the config"),
    ] {
        let Err(Failure::Refuted(detail)) = check(property, len) else {
            panic!("{property} was accepted on {len} states");
        };
        assert!(detail.contains(why), "{detail}");
    }
}

#[test]
fn a_finite_prefix_replays_under_the_models_own_steps_and_view() {
    let check = |tla: &str, cfg: &str, states: &[&str]| {
        let c = Counter::with_spec("Steps", tla, cfg);
        let d = c.dir.path();
        let trace: Vec<_> = states
            .iter()
            .enumerate()
            .map(|(k, x)| {
                let action = if k == 0 { "Initial predicate" } else { "Next" };
                (action, json!({"x": x}))
            })
            .collect();
        let report = json!({
            "result": "violation",
            "violation": {"kind": "safety_temporal", "property": "Prop"},
            "trace": steps(&trace),
        });
        validate_prefix_report(
            &oracle(d),
            &d.join("Steps.tla"),
            &d.join("Steps.cfg"),
            &report,
            &d.join("work"),
        )
    };
    let refuted = |verdict: Result<String, Failure>, why: &str| {
        let Err(Failure::Refuted(detail)) = verdict else {
            panic!("expected a refutation with {why:?}: {verdict:?}");
        };
        assert!(detail.contains(why), "{detail}");
    };

    // the violating step returns to the first state, which TLC has already seen
    let flip = r"---- MODULE Steps ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Prop == []((x = 1) => [](x = 1))
====
";
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    assert_eq!(
        check(flip, cfg, &["0", "1", "0"]).unwrap(),
        "TLC confirms that the prefix of 3 states violates Prop"
    );
    refuted(
        check(flip, cfg, &["0", "1"]),
        "TLC violates it only at state 3",
    );
    // no step of the model leads to the second state
    refuted(
        check(flip, cfg, &["0", "2", "0"]),
        "the prefix of 3 states does not violate Prop",
    );

    // the failing successor has the view of the first state, so TLC prints only that one
    let hidden = r"---- MODULE Steps ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1
View == 0
Prop == [][](x = 0)
====
";
    let cfg = "INIT Init\nNEXT Next\nVIEW View\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
    assert_eq!(
        check(hidden, cfg, &["0"]).unwrap(),
        "TLC confirms that the prefix of 1 state violates Prop"
    );
    refuted(
        check(hidden, cfg, &["0", "1"]),
        "state 1 already violates Prop",
    );

    // the model's constraints still bound the replay
    let bounded = r"---- MODULE Steps ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Low == x < 2
Small == x' < 2
Prop == []((x = 0) => [](x < 2))
====
";
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    assert_eq!(
        check(bounded, cfg, &["0", "1", "2"]).unwrap(),
        "TLC confirms that the prefix of 3 states violates Prop"
    );
    for constraint in ["CONSTRAINT Low", "ACTION_CONSTRAINT Small"] {
        refuted(
            check(bounded, &format!("{cfg}{constraint}\n"), &["0", "1", "2"]),
            "the prefix of 3 states does not violate Prop",
        );
    }
}
