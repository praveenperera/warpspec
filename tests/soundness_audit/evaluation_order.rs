//! TLC counts the states it builds before a check and those it visits again on replay

use std::path::Path;

use serde_json::{Value, json};

use crate::support::{
    BACKENDS, check, check_all_modes, check_modes, modes, stop_totals, tier0_on, write_spec,
};

/// Why a backend declines a check instead of giving an answer
#[derive(Clone, Copy, Debug)]
pub enum Decline {
    /// The compiler cannot plan this operation
    Generation(&'static str),
    /// The compiled runner reached an unsupported operation
    Runner(&'static str),
    /// An infinite set would need a compiled representation
    InfiniteSet,
    /// Difference casts only the matching counts of the right operand
    UncertainBagCount,
    /// A failure depends on which member TLC visits first
    MemberOrder,
    /// A mixed set reaches normalization during the search
    RuntimeSort,
    /// The runner cannot establish Java set enumeration order
    SetOrder,
    /// This operation on two values whose comparison depends on which one is asked
    Receiver(&'static str),
    /// [`Decline::Receiver`] met by values the run built
    RuntimeReceiver(&'static str),
    /// Another dependence on how TLC's heap holds a value, by the start of its message
    Identity(&'static str),
    /// A set or domain whose sort fails or not by the pairs TLC happens to compare
    Incomparable,
    /// `Module!Operator`, whose Java method evaluates its operands in no proven order
    JavaMethod(&'static str),
    /// A Java method the message does not name
    UnnamedJavaMethod,
    /// A print, a register write or IO during the search
    Effects,
}

impl Decline {
    /// The parts of the message that name this reason
    fn phrases(self) -> [String; 2] {
        let one = |s: &str| [s.to_owned(), String::new()];
        match self {
            Decline::Generation(message) | Decline::Runner(message) => one(message),
            Decline::InfiniteSet => one("unsupported feature: an infinite set as a value"),
            Decline::UncertainBagCount => one("bag difference with uncertain count casts"),
            Decline::MemberOrder => {
                one("a test that fails on a member of a set whose order the syntax does not tell")
            }
            Decline::RuntimeSort => one("TLC's order cannot compare every pair of its members"),
            Decline::SetOrder => one("result depends on TLC's Java set enumeration order"),
            Decline::Receiver(op) => [
                format!("identity-sensitive: cannot {op} "),
                " as TLC does whichever is the receiver".into(),
            ],
            Decline::RuntimeReceiver(op) => [
                format!("the value core declined an operation: cannot {op} "),
                " as TLC does whichever is the receiver".into(),
            ],
            Decline::Identity(why) => one(&format!("identity-sensitive: {why}")),
            Decline::Incomparable => one("TLC's order cannot compare every pair of its members"),
            Decline::JavaMethod(name) => {
                assert!(
                    !matches!(name, r"Bags!\oplus" | r"Bags!\ominus"),
                    "the compiled search must compute bag sums and differences"
                );
                one(&format!(
                    "{name}, a Java method without a proven operand plan"
                ))
            }
            Decline::UnnamedJavaMethod => one(": a Java method without a proven operand plan"),
            Decline::Effects => one("the compilation is granted no effects"),
        }
    }
}

/// TLC's whole answer to a check: how it ends, its totals, its prints and its trace. Where the
/// forced compiled backends decline, the default backend must give every part of it
#[derive(Clone, Copy, Debug)]
pub struct Answer<'a> {
    end: End<'a>,
    /// Distinct states, generated states and depth. TLC gives none where an initial state
    /// violates an invariant
    totals: Option<(u64, u64, u64)>,
    prints: &'a [&'a str],
    /// Each state by the value TLC prints for each variable
    trace: &'a [Value],
}

/// How a check ends
#[derive(Clone, Copy, Debug)]
enum End<'a> {
    /// Exit 0
    Passed,
    /// Exit 12 for the invariant of this name
    Violated(&'a str),
    /// An evaluation error: its exit code, the report's error kind, and the invariant whose
    /// evaluation raised it
    Error(i32, &'a str, Option<&'a str>),
}

impl<'a> Answer<'a> {
    fn new(end: End<'a>, totals: Option<(u64, u64, u64)>, trace: &'a [Value]) -> Self {
        Answer {
            end,
            totals,
            prints: &[],
            trace,
        }
    }

    /// No error
    pub fn passed(totals: (u64, u64, u64)) -> Self {
        Self::new(End::Passed, Some(totals), &[])
    }

    /// `invariant` violated on a successor
    pub fn violated(invariant: &'a str, totals: (u64, u64, u64), trace: &'a [Value]) -> Self {
        Self::new(End::Violated(invariant), Some(totals), trace)
    }

    /// `invariant` violated on an initial state, the one state of `trace`
    pub fn violated_initially(invariant: &'a str, trace: &'a [Value]) -> Self {
        Self::new(End::Violated(invariant), None, trace)
    }

    /// An error of `kind` computing the initial states or a successor
    pub fn error(exit: i32, kind: &'a str, totals: (u64, u64, u64), trace: &'a [Value]) -> Self {
        Self::new(End::Error(exit, kind, None), Some(totals), trace)
    }

    /// An error evaluating `invariant`
    pub fn invariant_error(
        exit: i32,
        invariant: &'a str,
        totals: (u64, u64, u64),
        trace: &'a [Value],
    ) -> Self {
        let end = End::Error(exit, "evaluation", Some(invariant));
        Self::new(end, Some(totals), trace)
    }

    /// Whether an initial state fails, before TLC evaluates Next
    fn fails_initially(&self) -> bool {
        match self.end {
            End::Passed => false,
            End::Violated(_) => self.totals.is_none(),
            End::Error(_, kind, invariant) => {
                let first_level = self.totals.is_none_or(|(_, _, depth)| depth <= 1);
                kind == "init_evaluation" || (invariant.is_some() && first_level)
            }
        }
    }

    /// The same answer with `prints` in TLC's order, where it otherwise prints nothing
    pub fn printing(self, prints: &'a [&'a str]) -> Self {
        Answer { prints, ..self }
    }
}

/// The report's prints in order
fn printed(v: &Value) -> Vec<&str> {
    let prints = v["prints"].as_array().expect("prints");
    prints
        .iter()
        .map(|p| p.as_str().expect("a print"))
        .collect()
}

/// Asserts the run `at` gives every part of TLC's `want`
pub fn assert_answer(at: &str, code: Option<i32>, v: &Value, want: &Answer) {
    let totals = match want.end {
        End::Passed => {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            &v["stats"]
        }
        End::Violated(invariant) => {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["result"], "violation", "{at}: {v}");
            assert_eq!(v["violation"]["property"], invariant, "{at}: {v}");
            // the search stopped there, so it has no final statistics
            if want.totals.is_some() {
                crate::harness::closing(v)
            } else {
                stop_totals(v)
            }
        }
        End::Error(exit, kind, invariant) => {
            assert_eq!(code, Some(exit), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert_eq!(v["error"]["kind"], kind, "{at}: {v}");
            assert_eq!(v["error"]["invariant"].as_str(), invariant, "{at}: {v}");
            assert!(v["violation"].is_null(), "{at}: {v}");
            if want.totals.is_some() {
                crate::harness::closing(v)
            } else {
                stop_totals(v)
            }
        }
    };
    let states = v["trace"].as_array().into_iter().flatten();
    let trace: Vec<&Value> = states.map(|s| &s["tla"]).collect();
    assert_eq!(trace, want.trace.iter().collect::<Vec<_>>(), "{at}: {v}");
    assert_eq!(printed(v), want.prints, "{at}: {v}");
    // last, so a report that fails here has every other part right
    let totals = totals
        .as_object()
        .map(|t| ["distinct", "generated", "depth"].map(|k| t[k].as_u64()));
    let want = want.totals.map(|(d, g, depth)| [d, g, depth].map(Some));
    assert_eq!(totals, want, "distinct, generated, depth: {at}: {v}");
}

/// Whether `backend` forces the compiled search, which may decline a check
pub fn forces_compiled(backend: &str) -> bool {
    matches!(backend, "jit" | "rustc")
}

/// Expected refusals when neither the interpreter nor a compiled search can answer
#[derive(Clone, Copy)]
pub(crate) struct Refusals {
    pub interp: Decline,
    pub compiled: Decline,
    pub cold: Decline,
}

impl Refusals {
    pub const fn same(reason: Decline) -> Self {
        Self {
            interp: reason,
            compiled: reason,
            cold: reason,
        }
    }

    pub fn assert(self, at: &str, code: Option<i32>, v: &Value) {
        let why = if crate::gen_error_class::forced_run(at) {
            self.compiled
        } else if crate::support::tier0_on(at) {
            self.cold
        } else {
            self.interp
        };
        assert_declined(at, code, v, why);
    }

    pub fn check(self, dir: &Path, name: &str, tla: &str, cfg: &str) {
        crate::gen_error_class::check_every_mode(dir, name, tla, cfg, |at, code, v| {
            self.assert(at, code, v);
        });
    }
}

/// Asserts the run declined for `why`, with no part of an answer
pub fn assert_declined(at: &str, code: Option<i32>, v: &Value, why: Decline) {
    assert_declined_after(at, code, v, why, &[]);
}

/// Whether the compiler stopped at an expression it cannot tell TLC's handling of, which the
/// initial states may already meet, so the interpreter checks them
pub(crate) fn leaves_initial_open(v: &Value) -> bool {
    let reason = v["compile"]["reason"].as_str();
    match v["compile"]["outcome"].as_str() {
        Some("declined") => matches!(reason, Some("identity_sensitive" | "unsupported_feature")),
        Some("trapped" | "unsupported" | "unsettled") => true,
        _ => false,
    }
}

/// Whether a forced compiled run that declines must give TLC's `want` all the same, since an
/// initial state fails and the interpreter finds that failure. Asserts every part of it, and
/// that the decline came from the runner or from generation as `by_runner` says
pub(crate) fn initial_failure_answered(
    at: &str,
    code: Option<i32>,
    v: &Value,
    by_runner: bool,
    want: &Answer,
) -> bool {
    if !(want.fails_initially() && leaves_initial_open(v)) {
        return false;
    }
    assert_answer(at, code, v, want);
    assert!(v["cpu_backend"].is_null(), "no search ran: {at}: {v}");
    let declined = v["compile"]["outcome"] == "declined";
    assert_eq!(declined, !by_runner, "{at}: {v}");
    true
}

/// Asserts a forced compiled run that declines for `why` stops with no part of an answer, or
/// gives TLC's `want` where [`initial_failure_answered`] says it must
pub fn assert_declined_from(at: &str, code: Option<i32>, v: &Value, why: Decline, want: &Answer) {
    let by_runner = matches!(
        why,
        Decline::Runner(_) | Decline::RuntimeSort | Decline::RuntimeReceiver(_) | Decline::SetOrder
    );
    if !initial_failure_answered(at, code, v, by_runner, want) {
        return assert_declined(at, code, v, why);
    }
    // the decline is not the error here, so the report names it beside the answer
    let named = |note: &Value| {
        let note = note.as_str().unwrap_or_default();
        why.phrases().iter().all(|phrase| note.contains(phrase))
    };
    let notes = v["notes"].as_array().expect("notes");
    assert!(notes.iter().any(named), "{at}: {why:?}: {v}");
}

/// A refusal retains exactly the output of completed startup evaluations
pub(crate) fn assert_declined_after(
    at: &str,
    code: Option<i32>,
    v: &Value,
    why: Decline,
    startup: &[&str],
) {
    assert_eq!(code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    let (kind, reason) = match why {
        Decline::Runner(_) => ("runner", "unsupported"),
        Decline::RuntimeSort | Decline::RuntimeReceiver(_) | Decline::SetOrder => {
            ("runner", "unsettled")
        }
        _ => ("generation", "unsupported"),
    };
    assert_eq!(v["error"]["kind"], kind, "{at}: {v}");
    assert_eq!(v["error"]["reason"], reason, "{at}: {v}");
    let message = v["error"]["message"].as_str().unwrap_or_default();
    for phrase in why.phrases() {
        assert!(message.contains(&phrase), "{at}: {why:?}: {v}");
    }
    assert_eq!(v["prints"], json!(startup), "{at}: {v}");
    for answer in [
        "stats",
        "violation",
        "trace",
        "lasso_trace",
        "simulation",
        "stopped_bfs",
    ] {
        assert!(
            v[answer].is_null(),
            "{answer} is part of an answer: {at}: {v}"
        );
    }
}

/// Asserts checking module `M` with `tla` and `cfg` gives TLC's `want` on the default backend
/// and the interpreter, while the forced compiled backends decline for `why` in every storage
/// mode
pub fn assert_verdict_declined(what: &str, tla: &str, cfg: &str, why: Decline, want: Answer) {
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in check_modes(tla, cfg, &[], backend) {
            let at = format!("{what} on {mode}");
            if forces_compiled(backend) {
                assert_declined_from(&at, code, &v, why, &want);
            } else {
                assert_answer(&at, code, &v, &want);
            }
        }
    }
}

/// Checks `tla` with `cfg` as [`check_all_modes`] does, asserting TLC's `want` on the default
/// backend, while the forced compiled backends decline for `why` in every storage mode.
/// Returns the default backend's report
pub fn check_all_modes_declined(
    dir: &Path,
    name: &str,
    tla: &str,
    cfg: &str,
    why: Decline,
    want: Answer,
) -> Value {
    let mut answered = None;
    check_all_modes(dir, name, tla, cfg, |at, code, v| {
        if tier0_on(at) {
            assert_answer(at, code, v, &want);
            answered = Some(v.clone());
        } else {
            assert_declined_from(at, code, v, why, &want);
        }
    });
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let (code, v) = check(&spec, &conf, "interp", &[]);
    assert_answer(&format!("{name} interp"), code, &v, &want);
    answered.expect("the default backend ran")
}

/// An expression with the exit code TLC gives it, and why the compiled search declines it
/// where it does
struct Case {
    expr: &'static str,
    exit: i32,
    declined: Option<Decline>,
}

impl From<(&'static str, i32)> for Case {
    fn from((expr, exit): (&'static str, i32)) -> Self {
        Case {
            expr,
            exit,
            declined: None,
        }
    }
}

impl From<(&'static str, i32, Decline)> for Case {
    fn from((expr, exit, why): (&'static str, i32, Decline)) -> Self {
        Case {
            expr,
            exit,
            declined: Some(why),
        }
    }
}

fn trace(report: &Value) -> Value {
    let steps = report["trace"].as_array().expect("error trace");
    Value::Array(steps.iter().map(|s| s["tla"].clone()).collect())
}

fn breadth_first(tla: &str, cfg: &str, extra: &[&str], assert_run: impl Fn(&Value, Option<i32>)) {
    breadth_first_past(tla, cfg, extra, None, assert_run);
}

/// Runs [`breadth_first`], where the forced compiled backends decline for `declined` and the
/// others print nothing, as TLC does
fn breadth_first_past(
    tla: &str,
    cfg: &str,
    extra: &[&str],
    declined: Option<Decline>,
    assert_run: impl Fn(&Value, Option<i32>),
) {
    let dir = tempfile::tempdir().unwrap();
    let (p, f) = write_spec(dir.path(), "M", tla, cfg);
    let flags: Vec<_> = extra.iter().map(|s| s.to_string()).collect();
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check(&p, &f, backend, &flags);
        match declined {
            Some(why) if forces_compiled(backend) => assert_declined(backend, code, &v, why),
            Some(_) => {
                assert!(printed(&v).is_empty(), "{backend}: {v}");
                assert_run(&v, code);
            }
            None => assert_run(&v, code),
        }
    }
}

#[test]
fn only_an_unfolded_disjunction_forks_before_the_last_assignment() {
    for (body, init, copies, writes) in [
        (r"TLCSet(1, 3) \/ TLCSet(1, 4)", r"Write /\ x = 0", 2, true),
        (r"TLCSet(1, 3) \/ TLCSet(1, 4)", r"x = 0 /\ Write", 1, true),
        (r"TRUE \/ TRUE", r"Write /\ x = 0", 1, false),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nWrite == {body}\nInit == {init}\nNext == UNCHANGED x\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        let passed = |v: &Value, code| {
            assert_eq!(code, Some(0), "{v}");
            assert_eq!(v["result"], "ok");
            assert_eq!(v["stats"]["init_generated"], copies);
            assert_eq!(v["stats"]["generated"], copies + 1);
            assert_eq!(v["stats"]["distinct"], 1);
            assert_eq!(v["stats"]["depth"], 1);
            assert!(v["trace"].is_null());
        };
        breadth_first_past(&tla, cfg, &[], writes.then_some(Decline::Effects), passed);
        let dir = tempfile::tempdir().unwrap();
        let (p, f) = write_spec(dir.path(), "M", &tla, cfg);
        for backend in ["jit", "rustc"] {
            for flags in modes(dir.path(), backend).into_iter().skip(1) {
                let (code, v) = check(&p, &f, backend, &flags);
                if writes {
                    assert_declined(backend, code, &v, Decline::Effects);
                } else {
                    passed(&v, code);
                }
            }
        }
    }
}

#[test]
fn dfid_exits_at_the_error_on_the_selected_path() {
    let dir = tempfile::tempdir().unwrap();
    let empty = json!([{"x":"0","q":"<<>>"}]);
    let one = json!([{"x":"0","q":"<<1>>"},{"x":"1","q":"<<>>"}]);
    for (init, limit, exit, kind, generated, distinct, path) in [
        ("<<>>", 4, 255, "next_evaluation", 1, 1, &empty),
        // only a deeper bound leaves a level for the diagnostic replay
        ("<<1>>", 2, 76, "evaluation", 3, 2, &one),
        ("<<1>>", 4, 76, "evaluation", 6, 3, &one),
    ] {
        let tla = format!(
            r"---- MODULE M ----
EXTENDS Integers, Sequences
VARIABLES x, q
Init == x = 0 /\ q = {init}
A1 == q' = SubSeq(q, 1, 1) /\ UNCHANGED x
A2 == Len(q) > 0 /\ q' = Tail(q) /\ x' = (x + 1) % 3
A3 == q' = SubSeq(q, 3, Len(q)) /\ UNCHANGED x
Next == A1 \/ A2 \/ A3
Inv == Len(SubSeq(q, Len(q) + 1, x)) <= 1
====
"
        );
        let (p, f) = write_spec(
            dir.path(),
            "M",
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in BACKENDS {
            let (code, v) = check(&p, &f, backend, &["--dfid".into(), limit.to_string()]);
            assert_eq!(code, Some(exit), "{backend}: {v}");
            assert_eq!(v["error"]["kind"], kind);
            assert_eq!(v["stats"]["generated"], generated, "{backend}: {v}");
            assert_eq!(v["stats"]["distinct"], distinct, "{backend}: {v}");
            assert_eq!(&trace(&v), path);
        }
    }
}

#[test]
fn action_counterexample_preserves_assumed_registers() {
    let tla = r#"---- MODULE M ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x
vars == <<x>>
Init == x = 0
Next == x' = (x + 1) % 3 \/ x' = x
Inv == x < 4
Prop == [][x' = x]_vars /\ <>(x = 3)
Draw == RandomElement(1..1000)
Other == RandomElement(1001..2000)
Choice == RandomElement(SUBSET {1, 2})
ASSUME TLCSet(1, <<Draw, Other, Choice>>)
After == TLCGet(1) = <<Draw, Other, Choice>>
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
====
"#;
    let cfg = "SPECIFICATION Spec
INVARIANT Inv
PROPERTY Prop
CHECK_DEADLOCK FALSE
POSTCONDITION After
";
    breadth_first(tla, cfg, &[], |v, code| {
        assert_eq!(code, Some(13), "{v}");
        assert_eq!(v["violation"]["kind"], "action");
        assert_eq!(v["postcondition"]["checked"][0]["outcome"], "true");
        let totals = stop_totals(v);
        assert_eq!(totals["generated"], 2);
        assert_eq!(totals["distinct"], 2);
        assert_eq!(totals["depth"], 2);
        assert_eq!(trace(v), json!([{"x":"0"},{"x":"1"}]));
    });
}

#[test]
fn continued_replay_keeps_the_core_error_exit() {
    let tla = r#"---- MODULE M ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Init == x = 0
A1 == x < 3 /\ x' = <<x, [t \in 0..1 |-> IF t = 0 THEN x + 1 ELSE (1 :> 1)[2]]>>[2][0]
A2 == x < 3 /\ x' = [a |-> x + 1, b |-> [t \in BOOLEAN |-> (1 :> 1)[2]]]["a"]
A3 == x < 3 /\ x' = [a |-> x + 1, b |-> [t \in BOOLEAN |-> (1 :> 1)[2]]].a
Next == A1 \/ A2 \/ A3
Inv == IF x = 1 THEN [t \in BOOLEAN |-> (1 :> 1)[2]][TRUE] ELSE x + 1 <= 3 + 1
====
"#;
    let cfg = "INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
";
    breadth_first(tla, cfg, &["--continue", "--no-deadlock"], |v, code| {
        assert_eq!(code, Some(75), "{v}");
        assert_eq!(v["error"]["invariant"], "Inv");
        assert_eq!(v["invariants_before_stop"], json!([]));
        assert_eq!(interrupted(v), [2, 2, 2, 0]);
        assert_eq!(trace(v), json!([{"x":"0"},{"x":"1"}]));
    });
}

fn interrupted(v: &Value) -> [u64; 4] {
    let totals = if v["compiled_bfs"].is_object() {
        &v["compiled_bfs"]
    } else {
        &v["stopped_bfs"]
    };
    bfs_totals(v, totals)
}

/// TLC's closing totals of a check an error stopped. `compiled_bfs` holds only what the
/// compiled search counted, so it never stands in for them
fn stopped_totals(v: &Value) -> [u64; 4] {
    bfs_totals(v, &v["stopped_bfs"])
}

/// The generated and distinct states, depth and queue in `totals`, a part of the report `v`
fn bfs_totals(v: &Value, totals: &Value) -> [u64; 4] {
    ["generated", "distinct", "depth", "queue"].map(|key| {
        let n = totals[key].as_u64();
        n.unwrap_or_else(|| panic!("no {key} where the check stopped: {v}"))
    })
}

/// How to read the totals of a run that answers a case, by why the forced compiled backends
/// decline it. The runs left then search nothing compiled, so they must give TLC's totals
fn answered_totals(declined: Option<Decline>) -> fn(&Value) -> [u64; 4] {
    match declined {
        Some(_) => stopped_totals,
        None => interrupted,
    }
}

#[test]
fn continued_replay_visits_swapped_function_values() {
    let tla = include_str!("../../crates/ptx/fixtures/SwapKeys.tla")
        .replace("MODULE SwapKeys", "MODULE M");
    let cfg = "INIT Init
NEXT Next
INVARIANT TypeOK
INVARIANT BagCheck
INVARIANT Inv1
INVARIANT Inv2
INVARIANT Inv3
CHECK_DEADLOCK FALSE
";
    breadth_first(&tla, cfg, &["--continue", "--no-deadlock"], |v, code| {
        assert_eq!(code, Some(14), "{v}");
        assert_eq!(v["error"]["invariant"], "BagCheck");
        assert_eq!(v["invariants_before_stop"], json!(["Inv3"]));
        assert_eq!(interrupted(v), [4, 4, 3, 1]);
        assert_eq!(
            trace(v),
            json!([
                {"f":"[a |-> 0]","n":"0"},
                {"f":"[a |-> 0, c |-> 2]","n":"1"},
                {"f":"[a |-> 0, c |-> 2]","n":"2"}
            ])
        );
    });
    // compact and spill run a full search without the failing invariants
    let dir = tempfile::tempdir().unwrap();
    let (p, f) = write_spec(
        dir.path(),
        "M",
        &tla,
        include_str!("../../crates/ptx/fixtures/SwapKeys.cfg"),
    );
    for backend in ["jit", "rustc"] {
        for extra in modes(dir.path(), backend) {
            let (code, v) = check(&p, &f, backend, &extra);
            assert_eq!(code, Some(0), "{backend} {extra:?}: {v}");
            assert_eq!(v["stats"]["distinct"], 7);
            assert_eq!(v["stats"]["generated"], 33);
            assert_eq!(v["stats"]["depth"], 5);
            assert!(v["trace"].is_null());
        }
    }
}

#[test]
fn membership_normalizes_only_the_nested_sets_it_compares() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let pair = "{{1}, {x, TRUE}}";
    let singleton = "{{x, TRUE}}";
    for (initial, needle, members, exit) in [
        (0, "{1}", pair, 0),
        (1, "{0}", pair, 12),
        (0, "{0}", pair, 75),
        (0, "{0}", singleton, 75),
        (0, "{1, 2}", singleton, 75),
    ] {
        let tla = format!(
            r"---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == x = {initial}
Next == x' = 1 - x
Inv == {needle} \in (IF x = 0 THEN {members} ELSE {{{{1}}}})
====
"
        );
        let dir = tempfile::tempdir().unwrap();
        let (p, f) = write_spec(dir.path(), "M", &tla, cfg);
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let compiled = matches!(backend, "jit" | "rustc");
            for mut flags in
                modes(dir.path(), backend)
                    .into_iter()
                    .take(if compiled { 3 } else { 1 })
            {
                flags.push("--no-auto-widen".into());
                let (code, v) = check(&p, &f, backend, &flags);
                if compiled && initial == 0 {
                    assert_declined(backend, code, &v, Decline::RuntimeSort);
                    continue;
                }
                assert_eq!(code, Some(exit), "{backend} {flags:?}: {v}");
                match exit {
                    0 => {
                        assert_eq!(v["result"], "ok");
                        assert_eq!(v["stats"]["generated"], 3);
                        assert_eq!(v["stats"]["distinct"], 2);
                        assert!(v["trace"].is_null());
                    }
                    12 => {
                        assert_eq!(v["result"], "violation");
                        assert_eq!(v["violation"]["property"], "Inv");
                        assert_eq!(trace(&v), json!([{"x":"1"}]));
                    }
                    75 => {
                        assert_eq!(v["error"]["kind"], "evaluation");
                        assert_eq!(interrupted(&v), [1, 1, 1, 1]);
                        assert_eq!(trace(&v), json!([{"x":"0"}]));
                    }
                    _ => unreachable!(),
                }
            }
        }
    }
}

fn later_successor(case: impl Into<Case>) {
    let case = case.into();
    let direct = case.expr == "Cardinality(Nat)";
    module_failure(case, direct);
}

fn union_failure(case: impl Into<Case>) {
    module_failure(case.into(), true);
}

fn module_failure(case: Case, direct: bool) {
    let Case {
        expr,
        exit,
        declined,
    } = case;
    let tla = format!(
        r"---- MODULE M ----
EXTENDS TLC, Integers, Sequences, FiniteSets, Bags, TLCExt, Randomization
VARIABLE x
Identity(t) == t
Init == x = 0
Next == x' = 1 \/ x' = {expr}
Inv == IF x = 1 THEN <<1>>[2] = 1 ELSE TRUE
====
"
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let totals = answered_totals(declined);
    let verify = |v: &Value, code| {
        assert_eq!(code, Some(exit), "{expr}: {v}");
        assert_eq!(v["result"], "error");
        assert_eq!(v["error"]["kind"], "evaluation");
        assert_eq!(v["error"]["invariant"], "Inv");
        assert_eq!(totals(v), [2, 2, 2, 0]);
        assert_eq!(trace(v), json!([{"x":"0"},{"x":"1"}]));
    };
    breadth_first_past(&tla, cfg, &["--tlc-ints"], declined, verify);
    if direct {
        // without the invariant error the second action fails during the original search
        breadth_first_past(
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            &[],
            declined,
            |v, code| {
                assert_eq!(code, Some(exit), "{expr}: {v}");
                assert_eq!(v["result"], "error");
                assert_eq!(v["error"]["kind"], "next_evaluation");
                assert_eq!(totals(v), [2, 2, 2, 1]);
                assert_eq!(trace(v), json!([{"x":"0"}]));
            },
        );
    }
    if matches!(expr, "Cardinality(Nat)" | "Cardinality(UNION {Nat})") {
        let dir = tempfile::tempdir().unwrap();
        let (p, f) = write_spec(dir.path(), "M", &tla, cfg);
        for backend in ["jit", "rustc"] {
            for flags in modes(dir.path(), backend).into_iter().skip(1) {
                let (code, v) = check(&p, &f, backend, &flags);
                match declined {
                    Some(why) => assert_declined(expr, code, &v, why),
                    None => verify(&v, code),
                }
            }
        }
    }
}

fn normalized_members(case: impl Into<Case>) {
    bag_case(case, "", "next_evaluation", &[]);
}

fn bag_order_case(case: impl Into<Case>) {
    bag_case(case, "", "next_evaluation", &["--tlc-ints"]);
}

fn bag_case(case: impl Into<Case>, replacement: &str, error_kind: &str, extra: &[&str]) {
    let Case {
        expr,
        exit,
        declined,
    } = case.into();
    let tla = format!(
        r"---- MODULE M ----
EXTENDS TLC, Integers, FiniteSets, Bags, Sequences
VARIABLE x
Id(a) == a
Zero(a) == a % 1
Neg(a) == -a
K(a) == a % 1
Konst(a) == 0
F(k) == IF k = 2 THEN (IF x = 0 THEN 1 \div 0 ELSE 0) ELSE (IF x = 0 THEN <<1>>[2] ELSE 1)
Show(k) == Print(k, k)
Init == x = 0
Next == x' = {expr}
====
"
    );
    let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{replacement}\n");
    let cfg = cfg.as_str();
    let totals = answered_totals(declined);
    let verify = |v: &Value, code| {
        assert_eq!(code, Some(exit), "{expr}: {v}");
        if exit == 0 {
            // the second state is reached only if the operation returns the expected value
            assert_eq!(v["result"], "ok");
            assert_eq!(v["stats"]["generated"], 3);
            assert_eq!(v["stats"]["distinct"], 2);
            assert_eq!(v["stats"]["depth"], 2);
            assert!(v["trace"].is_null());
        } else if exit == 1 {
            assert_eq!(v["result"], "stopped");
            // a check on the interpreter alone meets the refusal in its search
            assert_eq!(v["error"]["kind"], crate::harness::refusal_kind(v));
            assert!(v["stats"].is_null() && v["compiled_bfs"].is_null());
            assert!(v["violation"].is_null() && v["trace"].is_null());
            assert_eq!(v["prints"], json!([]));
        } else {
            assert_eq!(v["result"], "error");
            assert_eq!(v["error"]["kind"], error_kind);
            assert_eq!(totals(v), [1, 1, 1, 0]);
            assert_eq!(trace(v), json!([{"x":"0"}]));
        }
    };
    breadth_first_past(&tla, cfg, extra, declined, verify);
    let dir = tempfile::tempdir().unwrap();
    let (p, f) = write_spec(dir.path(), "M", &tla, cfg);
    for backend in ["jit", "rustc"] {
        for mut flags in modes(dir.path(), backend).into_iter().skip(1) {
            flags.extend(extra.iter().map(|s| s.to_string()));
            let (code, v) = check(&p, &f, backend, &flags);
            match declined {
                Some(why) => assert_declined(expr, code, &v, why),
                None => verify(&v, code),
            }
        }
    }
}

#[test]
fn cfg_replacement_preserves_the_operator_argument() {
    for cfg in ["CONSTANT K <- Konst", "CONSTANT K <- Zero"] {
        let case = (
            "BagOfAll(K, <<FALSE, 1>>)",
            75,
            Decline::JavaMethod("Bags!BagOfAll"),
        );
        bag_case(case, cfg, "next_evaluation", &[]);
    }
}

#[test]
fn bag_tuple_overflow_precedes_the_invalid_count() {
    let total = Decline::JavaMethod("Bags!BagCardinality");
    for (expr, why) in [
        (
            "BagOfAll(Zero, <<2147483647, 1, FALSE>>)",
            Decline::JavaMethod("Bags!BagOfAll"),
        ),
        ("BagCardinality(<<2147483647, 1, UNION {Nat}>>)", total),
        ("BagCardinality(<<2147483647, 1, {1, TRUE}>>)", total),
        (
            "BagCardinality(IF x = 0 THEN <<2147483647, 1, UNION {Nat}>> ELSE <<1>>)",
            total,
        ),
        (
            "BagCardinality(IF x = 0 THEN <<2147483647, x + 1, UNION {Nat}>> ELSE <<1>>)",
            total,
        ),
    ] {
        bag_case((expr, 255, why), "", "int_overflow", &["--tlc-ints"]);
    }
}

// A backend that cannot keep a lazy set until the diagnostic must stop
// before it reports a different exit or a partial successor count
fn deferred_argument(case: impl Into<Deferred>) {
    let Deferred {
        expr,
        unsupported,
        declined,
    } = case.into();
    checked_argument_with((expr, 75, unsupported), "next_evaluation", declined, &[]);
}

/// An argument TLC fails to print with exit 75, and the backends that refuse it or decline it
struct Deferred {
    expr: &'static str,
    unsupported: &'static [&'static str],
    declined: Option<Decline>,
}

impl<const N: usize> From<(&'static str, &'static [&'static str; N])> for Deferred {
    fn from((expr, unsupported): (&'static str, &'static [&'static str; N])) -> Self {
        Deferred {
            expr,
            unsupported,
            declined: None,
        }
    }
}

impl From<(&'static str, Decline)> for Deferred {
    fn from((expr, why): (&'static str, Decline)) -> Self {
        Deferred {
            expr,
            unsupported: &[],
            declined: Some(why),
        }
    }
}

fn checked_argument((expr, exit, why): (&str, i32, Decline)) {
    checked_argument_with((expr, exit, &[]), "next_evaluation", Some(why), &[]);
}

fn bag_diagnostic(case: (&str, i32, &[&str])) {
    // TLC exits 255 here only where the total overflows before the bad count is printed
    let kind = if case.1 == 255 {
        "int_overflow"
    } else {
        "next_evaluation"
    };
    checked_argument_with(case, kind, None, &["--tlc-ints"]);
}

fn checked_argument_with(
    (expr, exit, unsupported): (&str, i32, &[&str]),
    kind: &str,
    declined: Option<Decline>,
    flags: &[&str],
) {
    let tla = format!(
        "---- MODULE M ----
EXTENDS TLC, Integers, Sequences, FiniteSets, Bags, TLCExt, Randomization
VARIABLE x
Init == x = 0
Next == x' = {expr}
====
"
    );
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in
            crate::support::check_modes_with_args(&tla, cfg, &[], backend, flags)
        {
            if let Some(why) = declined.filter(|_| forces_compiled(backend)) {
                assert_declined(&mode, code, &v, why);
            } else if unsupported.contains(&backend) {
                assert_eq!(code, Some(1), "{mode}: {v}");
                assert_eq!(v["result"], "stopped");
                assert_eq!(v["error"]["kind"], "generation");
                assert!(v["stats"].is_null() && v["compiled_bfs"].is_null());
                assert!(v["violation"].is_null() && v["trace"].is_null());
            } else {
                assert_eq!(code, Some(exit), "{mode}: {v}");
                assert_eq!(v["error"]["kind"], kind, "{mode}: {v}");
                if declined.is_some() {
                    assert!(printed(&v).is_empty(), "{mode}: {v}");
                }
                // where a backend refuses the case, a run that answers without forcing the
                // compiled search must give TLC's own totals
                let refused = declined.is_some() || !unsupported.is_empty();
                let totals = if refused && !forces_compiled(backend) {
                    stopped_totals(&v)
                } else {
                    interrupted(&v)
                };
                assert_eq!(totals, [1, 1, 1, 0]);
                assert_eq!(trace(&v), json!([{"x":"0"}]));
            }
        }
    }
}

crate::support::case_tests! {
    lazy_diagnostics, union_failure;
    power_set => (r"Len((SUBSET {1}) \cup {TRUE})", 255, Decline::Receiver(r"\cup")),
    product => (r"Len(({1} \X {1}) \cup {TRUE})", 255, Decline::MemberOrder),
    records => (r"Len(([a : {1}]) \cup {TRUE})", 255, Decline::MemberOrder),
    functions => (r"Len(([1..1 -> {1}]) \cup {TRUE})", 255, Decline::MemberOrder),
    bag => (r"BagToSet((SUBSET {1}) \cup {TRUE})", 255, Decline::Receiver(r"\cup")),
    union => (r"Len(UNION ((SUBSET {1}) \cup {{TRUE}}))", 75, Decline::Receiver(r"\cup")),
    selected_union => (r"Len(UNION {y \in (SUBSET {1}) \cup {{TRUE, FALSE}} : y = {1} \/ x = 0})", 75, Decline::Receiver(r"\cup")),
    clean_union => (r"Len(UNION ((SUBSET {1}) \cup {{2}}))", 255),
    bad_operand => (r"Len((SUBSET {1, TRUE}) \cup {TRUE})", 75, Decline::Incomparable),
    merge_left => ("(UNION {Nat}) @@ (1 :> 1)", 75, Decline::InfiniteSet),
    merge_unsorted => ("({1, TRUE}) @@ (1 :> 1)", 75, Decline::Incomparable),
    merge_right => ("(1 :> 1) @@ (UNION {Nat})", 75, Decline::InfiniteSet),
    merge_first_only => ("2 @@ (UNION {Nat})", 255, Decline::InfiniteSet),
}

crate::support::case_tests! {
    nested_operations, checked_argument;
    slice => (r"SubSeq(<<(SUBSET {1}) \cup {TRUE}>>, 2, 2)", 255, Decline::Receiver(r"\cup")),
    count => (r"BagCardinality(1 :> ((SUBSET {1}) \cup {TRUE}))", 255, Decline::JavaMethod("Bags!BagCardinality")),
    cardinality => (r"Cardinality(<<((SUBSET {1}) \cup {TRUE})>>)", 255, Decline::Receiver(r"\cup")),
    intersection => (r"Len((SUBSET {1}) \cap (SUBSET {TRUE}))", 255, Decline::MemberOrder),
    difference => (r"Len((SUBSET {1}) \ (SUBSET {TRUE}))", 255, Decline::MemberOrder),
}

crate::support::case_tests! {
    opaque_diagnostics, normalized_members;
    nested_function => (r"SubSeq(<<[y \in {1, TRUE} |-> y]>>, 2, 2)", 75, Decline::Incomparable),
    filter => (r"Len({y \in UNION {Nat} : y = 1})", 1),
    nested_filter => (r"SubSeq(<<{y \in {1, TRUE} : y = 1}>>, 2, 2)", 75, Decline::Incomparable),
}

fn community_argument((module, expr, exit, declined): (&str, &str, i32, Decline)) {
    let tla = format!(
        "---- MODULE M ----
EXTENDS Integers, TLC, {module}
VARIABLE x
Init == x = 0
Next == x' = {expr}
====
"
    );
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in check_modes(&tla, cfg, &[], backend) {
            if forces_compiled(backend) {
                assert_declined(&mode, code, &v, declined);
                continue;
            }
            assert_eq!(code, Some(exit), "{mode}: {v}");
            assert!(printed(&v).is_empty(), "{mode}: {v}");
            if exit == 0 {
                assert_eq!(v["result"], "ok");
                assert_eq!(v["stats"]["generated"], 3);
                assert_eq!(v["stats"]["distinct"], 2);
                assert_eq!(v["stats"]["depth"], 2);
                assert!(v["trace"].is_null());
            } else {
                assert_eq!(v["error"]["kind"], "next_evaluation");
                assert_eq!(stopped_totals(&v), [1, 1, 1, 0]);
                assert_eq!(trace(&v), json!([{"x":"0"}]));
            }
        }
    }
}

crate::support::case_tests! {
    community_diagnostics, community_argument;
    select => ("SequencesExt", "SelectInSubSeq(<<UNION {Nat}>>, 2, 2, LAMBDA a: TRUE)", 75, Decline::UnnamedJavaMethod),
    select_last => ("SequencesExt", "SelectLastInSubSeq(<<UNION {Nat}>>, 2, 2, LAMBDA a: TRUE)", 75, Decline::UnnamedJavaMethod),
    range => ("SequencesExt", "SelectInSubSeq(<<1>>, 2, 2, LAMBDA a: TRUE)", 255, Decline::UnnamedJavaMethod),
    first => ("SequencesExt", "IF SelectInSubSeq(<<2,1,2>>,1,3,LAMBDA k: k=2) = 1 THEN 1 ELSE 0", 0, Decline::UnnamedJavaMethod),
    last => ("SequencesExt", "IF SelectLastInSubSeq(<<2,1,2>>,1,3,LAMBDA k: k=2) = 3 THEN 1 ELSE 0", 0, Decline::UnnamedJavaMethod),
    empty => ("SequencesExt", "IF SelectInSubSeq(<<>>,2,1,LAMBDA k: k=2) = 0 THEN 1 ELSE 0", 0, Decline::UnnamedJavaMethod),
    count => ("BagsExt", "FoldBag(+, 0, 1 :> UNION {Nat})", 75, Decline::InfiniteSet),
    key => ("BagsExt", "FoldBag(+, 0, (UNION {Nat}) :> FALSE)", 75, Decline::InfiniteSet),
}

crate::support::case_tests! {
    deferred_diagnostics, deferred_argument;
    function => (r"Len([y \in UNION {Nat} |-> y])", &["jit", "rustc"]),
    subset => ("SubSeq(<<SUBSET {1, TRUE}>>, 2, 2)", Decline::Incomparable),
    product => (r"SubSeq(<<{1, TRUE} \X {1}>>, 2, 2)", Decline::Incomparable),
    cup => (r"SubSeq(<<Nat \cup {1, TRUE}>>, 2, 2)", Decline::InfiniteSet),
    functions => ("SubSeq(<<[{1, TRUE} -> {1}]>>, 2, 2)", Decline::Incomparable),
    records => ("SubSeq(<<[a : {1, TRUE}]>>, 2, 2)", Decline::Incomparable),
    permutations => ("IF x = 0 THEN IsFiniteSet(Permutations(SUBSET {1, TRUE})) ELSE FALSE", Decline::SetOrder),
    failed_filter => (r"SubSeq(<<{y \in {1} : <<1>>[2] = 1}>>, 2, 2)", &[]),
    register => ("TLCSet({1, TRUE}, 1)", &["jit", "rustc"]),
    model_value => ("TLCModelValue({1, TRUE})", &["jit", "rustc"]),
    random_size => ("RandomSubset({1, TRUE}, {1})", &["jit", "rustc"]),
}

crate::support::case_tests! {
    printed_sets, normalized_members;
    runtime => ("Len({x, TRUE})", 75, Decline::RuntimeSort),
    nested => ("Len({{x}, {TRUE}})", 75, Decline::RuntimeSort),
    guarded => ("Len(IF x = 0 THEN {x, TRUE} ELSE 1..x)", 75, Decline::RuntimeSort),
    inactive => ("Len(IF x = 0 THEN {1, 2} ELSE {x, TRUE})", 255),
    separate => ("Len(IF x = 0 THEN {x} ELSE {TRUE})", 255),
    bag => ("BagToSet({x, TRUE})", 75, Decline::RuntimeSort),
    slice => ("SubSeq({1, TRUE}, 1, 1)", 75, Decline::Incomparable),
    bound => ("SubSeq(<<1>>, {1, TRUE}, 1)", 75, Decline::Incomparable),
    range => ("SubSeq(<<{1, TRUE}>>, 2, 2)", 75, Decline::Incomparable),
    record => ("SubSeq(<<[a |-> {1, TRUE}]>>, 2, 2)", 75, Decline::Incomparable),
    sequences => ("SubSeq(<<Seq({1, TRUE})>>, 2, 2)", 75, Decline::InfiniteSet),
    string_concat => (r#""a" \o {1, TRUE}"#, 75, Decline::Incomparable),
    concat => (r"<<1>> \o {1, TRUE}", 75, Decline::Incomparable),
    copies => ("CopiesIn(1, <<FALSE, {1, TRUE}>>)", 75, Decline::JavaMethod("Bags!CopiesIn")),
    sum => ("(1 :> FALSE @@ 2 :> {1, TRUE}) (+) EmptyBag", 75, Decline::Incomparable),
    difference => (r"{1, TRUE} \ominus EmptyBag", 75, Decline::Incomparable),
    subset => (r"({1, TRUE} \sqsubseteq EmptyBag)", 75, Decline::JavaMethod(r"Bags!\sqsubseteq")),
    cardinality => ("Cardinality(<<{1, TRUE}>>)", 75, Decline::Incomparable),
    permutations => ("Permutations(<<{1, TRUE}>>)", 75, Decline::Incomparable),
    first_count => ("BagCardinality(<<{1, TRUE}, 2147483647, 1>>)", 75, Decline::JavaMethod("Bags!BagCardinality")),
    copied_function => ("BagOfAll(LAMBDA k : k, (1 :> {1, TRUE}))", 1),
    copied_tuple => ("BagOfAll(LAMBDA k : k, <<{1, TRUE}>>)", 1),
    subset_size => ("Cardinality(SUBSET {1, TRUE})", 75, Decline::Incomparable),
    product_size => (r"Cardinality({1, TRUE} \X {1})", 75, Decline::Incomparable),
    singleton_range => ("Cardinality([{1, TRUE} -> {1}])", 0, Decline::Incomparable),
    filtered_union => (r"Len(UNION {y \in (SUBSET {1}) \cup {{TRUE, FALSE}} : y = {1} \/ x = 1})", 255, Decline::Receiver(r"\cup")),
}

#[test]
fn a_selected_function_needs_a_known_count_order() {
    let tla = r"---- MODULE M ----
EXTENDS Integers, Bags, TLC
VARIABLE x
Init == x = 0
Next == x' = BagCardinality(IF x = 0 THEN
    [i \in 1..3 |-> IF i = 1 THEN 2147483647 ELSE IF i = 2 THEN x + 1 ELSE UNION {Nat}]
    ELSE (1 :> 1))
====
";
    let dir = tempfile::tempdir().unwrap();
    let (p, f) = write_spec(
        dir.path(),
        "M",
        tla,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let compiled = matches!(backend, "jit" | "rustc");
        for mut flags in modes(dir.path(), backend)
            .into_iter()
            .take(if compiled { 3 } else { 1 })
        {
            flags.push("--tlc-ints".into());
            let (code, v) = check(&p, &f, backend, &flags);
            if compiled {
                assert_eq!(code, Some(1), "{v}");
                assert_eq!(v["result"], "stopped");
                assert_eq!(v["error"]["kind"], "generation");
                assert_eq!(v["error"]["reason"], "unsupported", "{v}");
                assert!(v["stats"].is_null() && v["trace"].is_null() && v["violation"].is_null());
            } else {
                assert_eq!(code, Some(255), "{v}");
                assert_eq!(v["error"]["kind"], "int_overflow");
                assert_eq!(stopped_totals(&v), [1, 1, 1, 0]);
                assert_eq!(trace(&v), json!([{"x":"0"}]));
            }
        }
    }
}

/// `RandomSubset(0, S)` still builds `S`'s enumerator, which fails where `S` does not
/// normalize. The size of `SUBSET (1..50)` overflows only TLC's 32-bit integers, so the default
/// 64-bit ones draw the empty sample
#[test]
fn empty_sample_still_constructs_the_set_enumerator() {
    for (set, math) in [
        ("SUBSET {1, TRUE}", 10),
        ("SUBSET (1..50)", 0),
        (r"{1, TRUE} \X {1}", 10),
        ("[a : {1, TRUE}]", 10),
        ("[{1, TRUE} -> {1}]", 10),
    ] {
        let tla = format!(
            "---- MODULE M ----
EXTENDS Integers, Randomization
VARIABLE x
Init == x = 0
Next == UNCHANGED x
ASSUME RandomSubset(0, {set}) = {{}}
====
"
        );
        for (flags, want) in [(&["--tlc-ints"][..], 10), (&[][..], math)] {
            breadth_first(&tla, "INIT Init\nNEXT Next\n", flags, |v, code| {
                assert_eq!(code, Some(want), "{set} {flags:?}: {v}");
                if want == 0 {
                    assert_eq!(v["result"], "ok");
                    assert_eq!(v["stats"]["distinct"], 1);
                    return;
                }
                assert_eq!(v["result"], "error");
                assert_eq!(v["error"]["kind"], "assumption");
                assert!(v["stats"].is_null() && v["trace"].is_null());
            });
        }
    }
}

#[test]
fn permutations_normalize_the_domain_during_startup() {
    let tla = "---- MODULE M ----
EXTENDS Integers, FiniteSets, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
ASSUME IsFiniteSet(Permutations({1, TRUE}))
====
";
    breadth_first(tla, "INIT Init\nNEXT Next\n", &[], |v, code| {
        assert_eq!(code, Some(10), "{v}");
        assert_eq!(v["result"], "error");
        assert_eq!(v["error"]["kind"], "assumption");
        assert!(v["stats"].is_null() && v["trace"].is_null());
    });
}

crate::support::case_tests! {
    sequence_arguments, normalized_members;
    length => ("Len(0 :> UNION {Nat})", 75, Decline::InfiniteSet),
    head => ("Head(0 :> UNION {Nat})", 75, Decline::InfiniteSet),
    tail => ("Tail(0 :> UNION {Nat})", 75, Decline::InfiniteSet),
    append => ("Append(0 :> UNION {Nat}, 1)", 75, Decline::InfiniteSet),
    slice => ("SubSeq(0 :> UNION {Nat}, 1, 1)", 75, Decline::InfiniteSet),
    slice_range => ("SubSeq(<<UNION {Nat}>>, 2, 2)", 75, Decline::InfiniteSet),
    start => ("SubSeq(<<1>>, UNION {Nat}, 1)", 75, Decline::InfiniteSet),
    end => ("SubSeq(<<1>>, 1, UNION {Nat})", 75, Decline::InfiniteSet),
    sequence_first => ("SubSeq(UNION {Nat}, TRUE, 1)", 75, Decline::InfiniteSet),
    unlisted => ("Len(UNION {Nat})", 75, Decline::InfiniteSet),
    sort => ("SortSeq(UNION {Nat}, <)", 75, Decline::UnnamedJavaMethod),
    select => ("SelectSeq(0 :> UNION {Nat}, LAMBDA a: TRUE)", 75, Decline::InfiniteSet),
    concat_left => (r"(0 :> UNION {Nat}) \o <<1>>", 75, Decline::InfiniteSet),
    concat_right => (r"<<1>> \o (0 :> UNION {Nat})", 75, Decline::InfiniteSet),
    only_bad_argument => (r"Len(<<UNION {Nat}>> \o FALSE)", 255, Decline::InfiniteSet),
    valid_element => ("Len(Append(<<>>, UNION {Nat}))", 0, Decline::InfiniteSet),
}

// TLC visits the combined function in creation order. The interpreter keeps
// that order, so an earlier overflow can precede a failure printing a count
crate::support::case_tests! {
    bag_diagnostics, bag_diagnostic;
    selected_unordered => ("BagCardinality(IF x = 0 THEN ((1 :> 2147483647) @@ (2 :> 1) @@ (3 :> UNION {Nat})) ELSE (1 :> 1))", 255, &["jit", "rustc"]),
    unordered_first => ("BagCardinality((3 :> {1, TRUE}) @@ (1 :> 2147483647) @@ (2 :> 1))", 75, &["jit", "rustc"]),
    unordered_last => ("BagCardinality((1 :> 2147483647) @@ (2 :> 1) @@ (3 :> {1, TRUE}))", 255, &["jit", "rustc"]),
    unordered_total => ("BagCardinality((3 :> UNION {Nat}) @@ (1 :> 2147483647) @@ (2 :> 1))", 75, &["jit", "rustc"]),
}

crate::support::case_tests! {
    bag_order, bag_order_case;
    selected_invalid_first => ("BagCardinality(IF x = 0 THEN <<UNION {Nat}, 1, 2147483647>> ELSE <<1>>)", 75, Decline::JavaMethod("Bags!BagCardinality")),
    // TLC calls F(2) first (255). Sorting would call F(1) first (75)
    combined => ("BagOfAll(F, (2 :> 1) @@ (1 :> 1))", 1),
    sum => ("BagOfAll(F, (2 :> 1) (+) (1 :> 1))", 1),
    union => ("BagOfAll(F, BagUnion({(2 :> 1) @@ (1 :> 1)}))", 1),
    prints => ("BagOfAll(Show, (2 :> 1) @@ (1 :> 1))", 1),
    // Neg reverses the sorted order, but TLC still visits keys -1, -2, -3
    overflow_before_cast => ("BagOfAll(Zero, BagOfAll(Neg, <<2147483647, 1, FALSE>>))", 1),
    cast_before_overflow => ("BagOfAll(Zero, BagOfAll(Neg, <<FALSE, 1, 2147483647>>))", 1),
    tuple_cast => ("BagOfAll(Zero, <<FALSE, 1, 2147483647>>)", 75, Decline::JavaMethod("Bags!BagOfAll")),
    missing_zero => (r"IF ((1 :> 0) \sqsubseteq EmptyBag) THEN 1 ELSE 0", 0, Decline::JavaMethod(r"Bags!\sqsubseteq")),
    missing_negative => (r"IF ((1 :> -1) \sqsubseteq EmptyBag) THEN 1 ELSE 0", 0, Decline::JavaMethod(r"Bags!\sqsubseteq")),
    missing_runtime => (r"IF ((1 :> (x-1)) \sqsubseteq EmptyBag) THEN 1 ELSE 0", 0, Decline::JavaMethod(r"Bags!\sqsubseteq")),
    runtime_wrap => (r"IF ((1 :> (-2147483647 - 1 + x)) \sqsubseteq (1 :> 1)) THEN x ELSE 1", 0, Decline::JavaMethod(r"Bags!\sqsubseteq")),
    unmatched_count => (r"IF ((1 :> 0) \sqsubseteq (2 :> FALSE)) THEN 1 ELSE 0", 0, Decline::JavaMethod(r"Bags!\sqsubseteq")),
    subset_wrap => (r"IF ((1 :> (-2147483647 - 1)) \sqsubseteq (1 :> 1)) THEN 0 ELSE 1", 0, Decline::JavaMethod(r"Bags!\sqsubseteq")),
    subset_wrap_negative => (r"IF ((1 :> 2147483647) \sqsubseteq (1 :> -1)) THEN 1 ELSE 0", 0, Decline::JavaMethod(r"Bags!\sqsubseteq")),
    difference_wrap => (r"IF ((1 :> (-2147483647 - 1)) \ominus (1 :> 1)) = (1 :> 2147483647) THEN 1 ELSE 0", 0, Decline::UncertainBagCount),
    difference_wrap_negative => (r"IF ((1 :> 2147483647) \ominus (1 :> -1)) = EmptyBag THEN 1 ELSE 0", 0, Decline::UncertainBagCount),
    invalid_count_diagnostic => ("BagCardinality(<<x, UNION {Nat}>>)", 75, Decline::JavaMethod("Bags!BagCardinality")),
    diagnostic_before_overflow => ("BagCardinality(<<UNION {Nat}, 2147483647, 1>>)", 75, Decline::JavaMethod("Bags!BagCardinality")),
    symbolic_result => ("BagOfAll(Id, <<UNION {Nat}>>)", 1),
}

crate::support::case_tests! {
    normalized_sets, normalized_members;
    permutations => ("IsFiniteSet(Permutations({1, TRUE}))", 75, Decline::Incomparable),
    permutations_nested => ("IsFiniteSet(Permutations({{1, TRUE}, {2}}))", 75, Decline::Incomparable),
    permutations_runtime => ("IsFiniteSet(Permutations({x, TRUE}))", 75, Decline::Generation("the module operator Permutations")),
    nested_same_size => ("Cardinality(IF x = 0 THEN {{x}, {TRUE}} ELSE {{1}})", 75, Decline::RuntimeSort),
    nested_bad_member => ("Cardinality(IF x = 0 THEN {{x, TRUE}, {0}} ELSE {{1}})", 75, Decline::RuntimeSort),
    nested_three => ("Cardinality(IF x = 0 THEN {{x, TRUE}, {0}, {1}} ELSE {{1}})", 75, Decline::RuntimeSort),
    nested_different_sizes => ("IF Cardinality(IF x = 0 THEN {{x}, {TRUE, FALSE}} ELSE {{1}}) >= 1 THEN 1 ELSE 0", 0, Decline::RuntimeSort),
    nested_lone_member => ("Cardinality(IF x = 0 THEN {{x, TRUE}} ELSE {{1}})", 0, Decline::RuntimeSort),
    nested_separate => ("Cardinality(IF x = 0 THEN {{x}} ELSE {{TRUE}})", 0),
    union_empty => ("IF BagUnion({EmptyBag, (1 :> FALSE)}) = <<FALSE>> THEN 1 ELSE 0", 0, Decline::JavaMethod("Bags!BagUnion")),
    union_disjoint => ("IF BagUnion({(1 :> FALSE), (2 :> 1)}) = <<FALSE, 1>> THEN 1 ELSE 0", 0, Decline::JavaMethod("Bags!BagUnion")),
    image_copy => ("IF BagOfAll(Id, (1 :> FALSE)) = <<FALSE>> THEN 1 ELSE 0", 0, Decline::JavaMethod("Bags!BagOfAll")),
    image_sum => ("IF BagOfAll(Zero, <<1, 2>>) = (0 :> 3) THEN 1 ELSE 0", 0, Decline::JavaMethod("Bags!BagOfAll")),
    image_signed => ("IF BagOfAll(Zero, <<-1, 0>>) = (0 :> -1) THEN 1 ELSE 0", 0, Decline::JavaMethod("Bags!BagOfAll")),
    union_sort => ("BagUnion({(1 :> FALSE), (1 :> 1)})", 75, Decline::JavaMethod("Bags!BagUnion")),
    union_cast => ("BagUnion({(1 :> FALSE), (1 :> TRUE)})", 75, Decline::JavaMethod("Bags!BagUnion")),
    image_cast => ("BagOfAll(Zero, <<FALSE, 1>>)", 75, Decline::JavaMethod("Bags!BagOfAll")),
    literal_image => ("BagOfAll(LAMBDA k: 0, <<FALSE, 1>>)", 255, Decline::JavaMethod("Bags!BagOfAll")),
    cardinality_tagged => ("Cardinality(IF x = 0 THEN {0, TRUE} ELSE SUBSET {1})", 75, Decline::SetOrder),
    cardinality_range => ("Cardinality(IF x = 0 THEN {x, TRUE} ELSE 1..x)", 75, Decline::RuntimeSort),
    cardinality_separate => ("Cardinality(IF x = 0 THEN {x} ELSE {TRUE})", 0),
    set_to_bag_tagged => ("IF IsABag(SetToBag(IF x = 0 THEN {0, TRUE} ELSE SUBSET {1})) THEN 1 ELSE 0", 75, Decline::JavaMethod("Bags!IsABag")),
    set_to_bag_range => ("IF IsABag(SetToBag(IF x = 0 THEN {x, TRUE} ELSE 1..x)) THEN 1 ELSE 0", 75, Decline::JavaMethod("Bags!IsABag")),
}

crate::support::case_tests! {
    union_module_errors, union_failure;
    conditional_argument => ("BagCardinality(IF x = 0 THEN UNION {Nat} ELSE (1 :> 1))", 75, Decline::JavaMethod("Bags!BagCardinality")),
    conditional_count => ("BagIn(1, <<IF x = 0 THEN UNION {Nat} ELSE 1>>)", 75, Decline::JavaMethod("Bags!BagIn")),
    bad_selected_count => ("CopiesIn(1, 1 :> UNION {Nat})", 75, Decline::JavaMethod("Bags!CopiesIn")),
    bad_sibling_count => ("BagIn(1, <<FALSE, UNION {Nat}>>)", 75, Decline::JavaMethod("Bags!BagIn")),
    bad_left_count => ("(1 :> UNION {Nat}) (+) EmptyBag", 75, Decline::InfiniteSet),
    bad_right_count => ("EmptyBag (+) (1 :> UNION {Nat})", 75, Decline::InfiniteSet),
    bad_left_first => ("(1 :> FALSE) (+) (2 :> UNION {Nat})", 255, Decline::InfiniteSet),
    cardinality_tuple => ("Cardinality(<<x, UNION {Nat}>>)", 75, Decline::InfiniteSet),
    permutations_tuple => ("Permutations(<<x, UNION {Nat}>>)", 75, Decline::InfiniteSet),
    set_to_bag_tuple => ("SetToBag(<<x, UNION {Nat}>>)", 75, Decline::InfiniteSet),
    bag_union_tuple => ("BagUnion(<<x, UNION {Nat}>>)", 75, Decline::JavaMethod("Bags!BagUnion")),
    sample_size => ("RandomSubset(UNION {Nat}, {1})", 75, Decline::JavaMethod("Randomization!RandomSubset")),
    sample_count => ("RandomSetOfSubsets(UNION {Nat}, 1, {1})", 75, Decline::JavaMethod("Randomization!RandomSetOfSubsets")),
    sample_mean => ("RandomSetOfSubsets(1, UNION {Nat}, {1})", 75, Decline::JavaMethod("Randomization!RandomSetOfSubsets")),
    sample_negative_count => ("RandomSetOfSubsets(-1, UNION {Nat}, {1})", 255, Decline::JavaMethod("Randomization!RandomSetOfSubsets")),
    bag_to_set => ("BagToSet(UNION {Nat})", 75, Decline::InfiniteSet),
    total => ("BagCardinality(UNION {Nat})", 75, Decline::JavaMethod("Bags!BagCardinality")),
    total_count => ("BagCardinality(1 :> UNION {Nat})", 75, Decline::JavaMethod("Bags!BagCardinality")),
    difference => (r"(UNION {Nat}) \ominus EmptyBag", 75, Decline::InfiniteSet),
    difference_right => (r"EmptyBag \ominus (UNION {Nat})", 75, Decline::InfiniteSet),
    subset => (r"((UNION {Nat}) \sqsubseteq EmptyBag)", 75, Decline::JavaMethod(r"Bags!\sqsubseteq")),
    subset_right => (r"(EmptyBag \sqsubseteq (UNION {Nat}))", 75, Decline::JavaMethod(r"Bags!\sqsubseteq")),
    image => ("BagOfAll(Identity, UNION {Nat})", 75, Decline::JavaMethod("Bags!BagOfAll")),
    register => ("TLCSet(UNION {Nat}, TRUE)", 75, Decline::InfiniteSet),
    model_value => ("TLCModelValue(UNION {Nat})", 75, Decline::JavaMethod("TLCExt!TLCModelValue")),
    to_trace => ("ToTrace(UNION {Nat})", 75, Decline::JavaMethod("TLCExt!ToTrace")),
    sum_without_formatting => ("(UNION {Nat}) (+) EmptyBag", 255, Decline::InfiniteSet),
    bag_in_without_formatting => ("BagIn(1, UNION {Nat})", 255, Decline::JavaMethod("Bags!BagIn")),
    copies_without_formatting => ("CopiesIn(1, UNION {Nat})", 255, Decline::JavaMethod("Bags!CopiesIn")),
    naturals => ("Cardinality(UNION {Nat})", 75, Decline::InfiniteSet),
    integers => ("Cardinality(UNION {Int})", 75, Decline::InfiniteSet),
    sequences => ("Cardinality(UNION {Seq({1})})", 75, Decline::InfiniteSet),
    named => ("Cardinality(LET S == UNION {Nat} IN S)", 75, Decline::InfiniteSet),
    permutations => ("Permutations(UNION {Nat})", 75, Decline::InfiniteSet),
    set_to_bag => ("SetToBag(UNION {Nat})", 75, Decline::InfiniteSet),
    bag_union => ("BagUnion(UNION {Nat})", 75, Decline::JavaMethod("Bags!BagUnion")),
    sample => ("RandomSubset(1, UNION {Nat})", 75, Decline::JavaMethod("Randomization!RandomSubset")),
    sample_subsets => ("RandomSetOfSubsets(1, 1, UNION {Nat})", 75, Decline::JavaMethod("Randomization!RandomSetOfSubsets")),
    finite_non_enumerable => ("Cardinality(UNION {Seq({})})", 75, Decline::InfiniteSet),
    repeated_operand => (r"Cardinality(Nat \cup Nat)", 75, Decline::InfiniteSet),
    empty_operand => (r"Cardinality({} \cup Nat)", 255, Decline::InfiniteSet),
    empty_interval => (r"Cardinality((2..1) \cup Nat)", 255, Decline::InfiniteSet),
    sample_binary => (r"RandomSubset(1, Nat \cup Nat)", 255, Decline::JavaMethod("Randomization!RandomSubset")),
    sample_nested => (r"RandomSubset(1, (UNION {Nat}) \cup {1})", 75, Decline::JavaMethod("Randomization!RandomSubset")),
}

crate::support::case_tests! {
    replay_module_errors, later_successor;
    unsorted_argument => ("Len({x, TRUE})", 75, Decline::RuntimeSort),
    filtered_union => (r"Len(UNION {y \in (SUBSET {1}) \cup {{TRUE, FALSE}} : y = {1} \/ x = 1})", 255, Decline::Receiver(r"\cup")),
    selected_overflow => ("BagCardinality(IF x = 0 THEN <<2147483647, 1, UNION {Nat}>> ELSE <<1>>)", 255, Decline::JavaMethod("Bags!BagCardinality")),
    subseq_argument => ("SubSeq(<<UNION {Nat}>>, 2, 2)", 75, Decline::InfiniteSet),
    cardinality_nat => ("Cardinality(Nat)", 255, Decline::InfiniteSet),
    cardinality_sequence_set => ("Cardinality(Seq({}))", 255, Decline::InfiniteSet),
    cardinality_nested => ("Cardinality(SUBSET Nat)", 75, Decline::InfiniteSet),
    cardinality_sort => ("Cardinality({x, TRUE})", 75, Decline::RuntimeSort),
    permutations => ("Permutations(Nat)", 255, Decline::InfiniteSet),
    bag_union => ("BagUnion({1, 2})", 255, Decline::JavaMethod("Bags!BagUnion")),
    bag_to_set => ("BagToSet(1)", 255),
    set_to_bag => ("SetToBag(Nat)", 255, Decline::InfiniteSet),
    bag_difference => (r"EmptyBag \ominus 1", 255, Decline::UncertainBagCount),
    bag_subset => (r"(1 \sqsubseteq EmptyBag)", 255, Decline::JavaMethod(r"Bags!\sqsubseteq")),
    bag_cast => (r"((1 :> FALSE) \sqsubseteq (1 :> 1))", 75, Decline::JavaMethod(r"Bags!\sqsubseteq")),
    bag_of_all => ("BagOfAll(Identity, 1)", 255, Decline::JavaMethod("Bags!BagOfAll")),
    model_value => ("TLCModelValue(1)", 255, Decline::JavaMethod("TLCExt!TLCModelValue")),
    to_trace => ("ToTrace(1)", 255, Decline::JavaMethod("TLCExt!ToTrace")),
    register_key => ("TLCSet(TRUE, 0)", 255, Decline::Generation("a register key that is neither an integer nor a string")),
    sample_set => ("RandomSubset(1, Nat)", 255, Decline::JavaMethod("Randomization!RandomSubset")),
    sample_size => ("RandomSubset(-1, {})", 75, Decline::JavaMethod("Randomization!RandomSubset")),
    sample_subsets => ("RandomSetOfSubsets(1, 0, 0)", 255, Decline::JavaMethod("Randomization!RandomSetOfSubsets")),
}

#[test]
fn all_sub_seqs_rejects_a_record_in_the_initial_invariant() {
    let tla = "---- MODULE M ----\nEXTENDS SequencesExt\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == AllSubSeqs([a |-> 1]) /= {}\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in check_modes(tla, cfg, &[], backend) {
            if forces_compiled(backend) {
                let why = Decline::JavaMethod("SequencesExt!AllSubSeqs");
                assert_declined(&mode, code, &v, why);
                continue;
            }
            assert_eq!(code, Some(75), "{mode}: {v}");
            assert_eq!(v["result"], "error", "{mode}: {v}");
            assert_eq!(v["error"]["invariant"], "Inv");
            assert!(printed(&v).is_empty(), "{mode}: {v}");
            assert_eq!(stopped_totals(&v), [1, 1, 1, 1]);
            assert!(v["trace"].is_null(), "{mode}: {v}");
        }
    }
}

#[test]
fn arena_singleton_shape_preserves_runtime_invariant_errors() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let empty_trace = [json!({"s": "<<>>"})];
    let apply_trace = [json!({"s": "<<5>>"})];
    let head_trace = [json!({"s": "<<5>>"}), json!({"s": "<<>>"})];
    let first_trace = [json!({"s": "{5}"}), json!({"s": "{}"})];
    let cases = [
        (
            "ArenaTwoInit",
            "---- MODULE M ----\nVARIABLE s\nInit == s \\in {<<>>, <<5>>}\nNext == s' = s\nInv == s[\"a\"] = 5\n====\n",
            Answer::invariant_error(75, "Inv", (1, 2, 1), &empty_trace),
        ),
        (
            "ArenaBindApply",
            "---- MODULE M ----\nVARIABLE s\nInit == s = <<5>>\nNext == s' = <<>>\nInv == s[\"a\"] = 5\n====\n",
            Answer::invariant_error(75, "Inv", (1, 1, 1), &apply_trace),
        ),
        (
            "ArenaBindHead",
            "---- MODULE M ----\nEXTENDS Sequences\nVARIABLE s\nInit == s = <<5>>\nNext == s' = <<>>\nInv == Head(s) = 5\n====\n",
            Answer::invariant_error(76, "Inv", (2, 2, 2), &head_trace),
        ),
        (
            "ArenaBindFirst",
            "---- MODULE M ----\nVARIABLE s\nInit == s = {5}\nNext == s' = {}\nInv == (CHOOSE x \\in s : TRUE) = 5\n====\n",
            Answer::invariant_error(76, "Inv", (2, 2, 2), &first_trace),
        ),
    ];
    for (name, tla, want) in cases {
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            for (mode, (code, v)) in check_modes(tla, cfg, &[], backend) {
                assert_answer(&format!("{name} {mode}"), code, &v, &want);
            }
        }
    }
}

#[test]
fn negative_divisor_div_and_mod_match_tlc() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let neg_trace = [json!({"y": "-2"})];
    // TLC: -7 \div -2 = 3 (floor division, not Euclidean 4), violating Inv at y = -2 (exit 12)
    let neg_div = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE y\nInit == y \\in {-2, -1, 0}\nNext == UNCHANGED y\nInv == y = 0 \\/ (0 - 7) \\div y >= 4\n====\n";
    let want_div = Answer::violated_initially("Inv", &neg_trace);
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in check_modes(neg_div, cfg, &[], backend) {
            assert_answer(&format!("NegDiv {mode}"), code, &v, &want_div);
        }
    }
    // TLC: second argument of % must be positive, raising EvalError at y = -2 (exit 75, 1/1/1)
    let neg_mod = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE y\nInit == y \\in {-2, -1, 0}\nNext == UNCHANGED y\nInv == y = 0 \\/ (0 - 7) % y >= 0\n====\n";
    let want_mod = Answer::invariant_error(75, "Inv", (1, 1, 1), &[]);
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in check_modes(neg_mod, cfg, &[], backend) {
            assert_answer(&format!("NegMod {mode}"), code, &v, &want_mod);
            assert!(v["trace"].is_null(), "{mode}: {v}");
        }
    }
}

#[test]
fn subseteq_on_non_set_raises_eval_error() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    // TLC: 0 \subseteq 0 raises EvalError ('S was not enumerable', exit 75, 1/1/1)
    let static_non_set = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == x \\subseteq x\n====\n";
    let static_trace = [json!({"x": "0"})];
    let want_static = Answer::invariant_error(75, "Inv", (1, 1, 1), &static_trace);
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in check_modes(static_non_set, cfg, &[], backend) {
            assert_answer(&format!("NonSetSubset {mode}"), code, &v, &want_static);
        }
    }
    // TLC: guarded non-set x \subseteq x raises on successor x = 1 (exit 76, 2/2/2) across
    // every compiled and interpreter backend
    let later_non_set = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == x = 0 \\/ x \\subseteq x\n====\n";
    let later_trace = [json!({"x": "0"}), json!({"x": "1"})];
    let want_later = Answer::invariant_error(76, "Inv", (2, 2, 2), &later_trace);
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in check_modes(later_non_set, cfg, &[], backend) {
            assert_answer(&format!("NonSetSubsetLater {mode}"), code, &v, &want_later);
        }
    }
    // TLC: dynamic x transitions from {1} (valid) to 0 (non-set -> exit 76, 2/2/2)
    let dyn_non_set = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = {1}\nNext == x' = 0\nInv == x \\subseteq x\n====\n";
    let dyn_trace = [json!({"x": "{1}"}), json!({"x": "0"})];
    let want_dyn = Answer::invariant_error(76, "Inv", (2, 2, 2), &dyn_trace);
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in check_modes(dyn_non_set, cfg, &[], backend) {
            assert_answer(&format!("DynamicNonSetSubset {mode}"), code, &v, &want_dyn);
        }
    }
}

#[test]
fn unchanged_tuple_short_circuits_incomparable_dynamic_tail() {
    let tla = "---- MODULE M ----\nVARIABLES x, y\nInit == x = 0 /\\ y = 1\nNext == (x' = 1 /\\ y' = \"a\" /\\ ~UNCHANGED <<x, y>>) \\/ (x' = x /\\ y' = y)\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        for (mode, (code, v)) in check_modes(tla, cfg, &[], backend) {
            assert_answer(
                &format!("UnchangedShortCircuit {mode}"),
                code,
                &v,
                &Answer::passed((2, 4, 2)),
            );
        }
    }
}

/// A filter TLC lists and a function graph it builds read the first parts of a longer tuple,
/// where a quantifier and a set map refuse one
#[test]
fn a_tuple_of_names_takes_a_longer_member_only_where_tlc_builds_the_result() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let long = "<<1,2,3>>";
    let mapped = [json!({"x": "0", "s": "{<<1, 2, 3>>}"})];
    let short = [json!({"x": "0", "s": "{<<1>>}"})];
    let failed = |trace| Answer::invariant_error(75, "Inv", (1, 1, 1), trace);
    let passed = Answer::passed((3, 3, 2));
    for (name, member, inv, want) in [
        ("Filter", long, r"{<<a,b>> \in s : a = 1} = s", passed),
        ("FilterOut", long, r"{<<a,b>> \in s : b = 3} = {}", passed),
        (
            "FilterFixed",
            long,
            r"{<<a,b>> \in {F} : a = 1} = {F}",
            passed,
        ),
        (
            "Graph",
            long,
            r"DOMAIN [<<a,b>> \in s |-> a + b] = s",
            passed,
        ),
        (
            "GraphFixed",
            long,
            r"[<<a,b>> \in {F} |-> a] = (F :> 1)",
            passed,
        ),
        (
            "FilterShort",
            "<<1>>",
            r"{<<a,b>> \in s : a = 1} = s",
            failed(&short),
        ),
        (
            "Quantifier",
            long,
            r"\A <<a,b>> \in s : a = 1",
            failed(&mapped),
        ),
        ("Map", long, r"{a : <<a,b>> \in s} = {1}", failed(&mapped)),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLES x, s\nF == {member}\n\
             Init == x = 0 /\\ s = {{F}}\n\
             Next == x = 0 /\\ x' = 1 /\\ s' \\in {{{{F}}, {{F, <<1,2>>}}}}\nInv == {inv}\n====\n"
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            for (mode, (code, v)) in check_modes(&tla, cfg, &[], backend) {
                assert_answer(&format!("{name} {mode}"), code, &v, &want);
            }
        }
    }
}
