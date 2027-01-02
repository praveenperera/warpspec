//! Reduced safety counts and full-state temporal verdicts under SYMMETRY

use serde_json::{Value, json};

use crate::evaluation_order::{Answer, assert_answer};
use crate::harness::{AUTO_COLD, counts, json, repo, run};
use crate::support::{self, BACKENDS, arg, modes, write_spec};

/// How a check ends: exit 0 with its counts, or exit 13 for the named PROPERTY with its counts
#[derive(Clone, Copy, Debug, PartialEq)]
enum End {
    Holds((u64, u64, u64)),
    Violated(&'static str, (u64, u64, u64)),
}

impl End {
    /// The violated PROPERTY, if any, and the counts
    fn parts(self) -> (Option<String>, (u64, u64, u64)) {
        match self {
            End::Holds(c) => (None, c),
            End::Violated(p, c) => (Some(p.to_string()), c),
        }
    }
}

/// A verdict and its concrete counterexample
struct Run {
    end: Option<(Option<String>, (u64, u64, u64))>,
    lasso: Vec<(Value, Value)>,
    back_to: Value,
}

fn check_with(spec: &str, cfg: &str, backend: &str, threads: &str, extra: &[&str]) -> (Run, Value) {
    let tla = repo().join(format!("specs/regress/{spec}.tla"));
    let conf = repo().join(format!("specs/regress/{cfg}.cfg"));
    let mut args = vec![
        "check",
        arg(&tla),
        arg(&conf),
        "--cpu",
        "--threads",
        threads,
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    let v = json(&out);
    let end = match (out.status.code(), v["result"].as_str()) {
        (Some(0), Some("ok")) => Some((None, counts(&v))),
        (Some(13), Some("violation")) => {
            let p = v["violation"]["property"].as_str().expect("a property");
            Some((Some(p.to_string()), counts(&v)))
        }
        _ => None,
    };
    let lasso = ["stem", "cycle"]
        .iter()
        .flat_map(|k| v["lasso_trace"][k].as_array().cloned().unwrap_or_default())
        .map(|s| (s["vars"].clone(), s["action"].clone()))
        .collect();
    let r = Run {
        end,
        lasso,
        back_to: v["lasso_trace"]["back_to"]["action"].clone(),
    };
    (r, v)
}

fn check(spec: &str, cfg: &str, backend: &str) -> (Run, Value) {
    check_with(spec, cfg, backend, "1", &[])
}

/// Verdict without symmetry, counts from the reduced safety search
const CASES: [(&str, &str, End); 12] = [
    ("SymLive", "SymLiveLive", End::Holds((9, 17, 6))),
    (
        "SymLive",
        "SymLiveFail",
        End::Violated("NeverAllDone", (9, 17, 6)),
    ),
    ("SymMutex", "SymMutexWFSome", End::Holds((21, 55, 11))),
    ("SymMutex", "SymMutexWFFreed", End::Holds((21, 55, 11))),
    (
        "SymMutex",
        "SymMutexWFStarve",
        End::Violated("Starve", (21, 55, 11)),
    ),
    ("SymMutex", "SymMutexSFStarve", End::Holds((21, 55, 11))),
    (
        "SymMutex",
        "SymMutexSFServed",
        End::Violated("ServedCycles", (21, 55, 11)),
    ),
    // TLC's check over the orbits misses the violation
    ("SymEdges", "SymEdges", End::Violated("Prop", (2, 5, 2))),
    // TLC's check over the orbits reports a violation no behavior has
    ("SymFairExit", "SymFairExit", End::Holds((4, 8, 3))),
    ("SymReplay", "SymReplay", End::Violated("Prop", (3, 7, 3))),
    ("SymTwist", "SymTwist", End::Violated("Prop", (3, 5, 3))),
    ("SymTableau", "SymTableau", End::Violated("Prop", (2, 5, 2))),
];

/// Every CPU backend gives the full-state temporal verdict and witness with reduced safety counts
#[test]
fn tier0_checks_every_state_as_the_compiled_pipeline_does() {
    for (spec, cfg, want) in CASES {
        let (reference, v) = check(spec, cfg, "interp");
        assert_eq!(reference.end, Some(want.parts()), "{cfg}: {v}");
        assert_eq!(
            reference.lasso.is_empty(),
            matches!(want, End::Holds(_)),
            "{cfg}: {v}"
        );
        for backend in BACKENDS {
            let (r, v) = check(spec, cfg, backend);
            assert_eq!(r.end, Some(want.parts()), "{cfg} ({backend}): {v}");
            assert_eq!(r.lasso, reference.lasso, "{cfg} ({backend}): {v}");
            assert_eq!(r.back_to, reference.back_to, "{cfg} ({backend}): {v}");
        }
    }
}

/// No backend can select the reduced graph for temporal verdicts
#[test]
fn tier0_leaves_the_check_over_orbits_to_the_compiled_pipeline() {
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            "specs/regress/SymEdges.tla",
            "--cpu-backend",
            backend,
            "--unsafe-symmetry-liveness",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{v}");
        assert_eq!(v["error"]["kind"], "usage", "{v}");
        assert!(v["stats"].is_null() && v["violation"].is_null(), "{v}");
    }
}

/// `Next` divides by zero from `x = {p2}`, a state only the search over every state keeps, as
/// `{p1}` stands for its orbit. TLC (2026.11.28, `-workers 1 -fp 0`) never meets the error there:
/// with `WF_x(Next)` Full holds (3 distinct states, 4 generated), and without it Full is violated,
/// stuttering at `{p1}`. Without the SYMMETRY it exits 255 on `{p2}` both times. The fairness
/// condition raises that error, so it is the answer, with the counts of the search by orbits. An
/// error of `Next` itself stops the check, as the search by orbits owns what Next gives
const SYM_ERR: &str = "---- MODULE SymErr ----
EXTENDS TLC, Integers
CONSTANT P
VARIABLE x
Init == x = {}
Next == \\E p \\in P \\ x : /\\ x' = x \\cup {p}
                         /\\ IF x = {CHOOSE q \\in P : q # p} /\\ p = CHOOSE q \\in P : TRUE THEN 1 \\div 0 = 0 ELSE TRUE
Fair == Init /\\ [][Next]_x /\\ WF_x(Next)
Unfair == Init /\\ [][Next]_x
Full == <>(x = P)
Sym == Permutations(P)
====
";

#[test]
fn an_error_on_a_state_only_the_search_over_every_state_keeps_stops_the_check() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for spec in ["Fair", "Unfair"] {
        let cfg = format!(
            "CONSTANT P = {{p1, p2}}\nSYMMETRY Sym\nSPECIFICATION {spec}\nPROPERTY Full\nCHECK_DEADLOCK FALSE\n"
        );
        let name = format!("SymErr{spec}");
        let text = SYM_ERR.replace("MODULE SymErr ", &format!("MODULE {name} "));
        let (tla, conf) = write_spec(dir.path(), &name, &text, &cfg);
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let args = [
                "check",
                arg(&tla),
                arg(&conf),
                "--cpu",
                "--threads",
                "1",
                "--cpu-backend",
                backend,
                "--json",
            ];
            let out = run(&args);
            let v = json(&out);
            let at = format!("{spec} {backend}");
            assert_eq!(out.status.code(), Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["lasso_trace"], Value::Null, "{at}: {v}");
            // without fairness no ENABLED meets the error first, so the interpreter's
            // second search does
            if backend == "interp" && spec == "Unfair" {
                let message = v["error"]["message"].as_str().unwrap_or_default();
                assert!(
                    message.contains("a state the search by orbits did not stand for"),
                    "{at}: {v}"
                );
            }
        }
    }
}

/// A safety part of a temporal PROPERTY, `~<>P` beside `<>[]Q` here, that names two of the
/// symmetric values. TLC asks it on the states it keeps for their classes, where `x = {b}` never
/// comes up and a step from `x = {a}` can be taken for one from `x = {b}`. TLC `-workers 1
/// -deadlock` passes `MissedPath` and exits 12 on `SpuriousPath` with a path through `x = {a}`,
/// 6 states generated, 3 distinct, depth 3 both times. Without the SYMMETRY it exits 12 on
/// `MissedPath`, 9 generated, 7 distinct, with the path below, and passes `SpuriousPath`, 10
/// generated, 7 distinct. Every engine gives the verdict of the concrete states and TLC's
/// reduced counts
#[test]
fn a_safety_part_under_symmetry_is_checked_on_every_state() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spec = |name: &str, never: &str| {
        let module = format!(
            r"---- MODULE {name} ----
EXTENDS Naturals, TLC
CONSTANTS S, a, b
VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = S /\ y = {{}} /\ n = 0
Next == \/ n = 0 /\ n' = 1 /\ \E v \in S : x' = {{v}} /\ y' = {{}}
        \/ n = 1 /\ n' = 2 /\ y' = x /\ x' = {{}}
        \/ n = 2 /\ UNCHANGED vars
Spec == Init /\ [][Next]_vars
Perms == Permutations(S)
Prop == (~<>({never})) /\ <>[](n < 9)
====
"
        );
        let cfg = "CONSTANTS a = a b = b S = {a, b, c}\nSPECIFICATION Spec\nSYMMETRY Perms\n\
                   PROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
        write_spec(dir.path(), name, &module, cfg)
    };
    let missed = spec("MissedPath", r"x = {b} /\ <>(y = {b})");
    let spurious = spec("SpuriousPath", r"x = {b} /\ <>(y = {a})");
    let path = json!([
        {"x": ["a", "b", "c"], "y": [], "n": 0},
        {"x": ["b"], "y": [], "n": 1},
        {"x": [], "y": ["b"], "n": 2},
    ]);
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let spill = dir.path().join(format!("spill-{backend}"));
        let storages: &[&[&str]] = if backend == "interp" {
            &[&[]]
        } else {
            &[&[], &["--spill", arg(&spill)], &["--compact", "16"]]
        };
        for storage in storages {
            let at = format!("{backend} {storage:?}");
            let check = |(tla, cfg): &(std::path::PathBuf, std::path::PathBuf)| {
                let args = ["check", arg(tla), arg(cfg), "--cpu", "--threads", "1"];
                let engine = ["--cpu-backend", backend, "--json"];
                let out = run(&[&args[..], &engine, storage].concat());
                (out.status.code(), json(&out))
            };
            let (code, v) = check(&missed);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["kind"], "safety_temporal", "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Prop", "{at}: {v}");
            assert_eq!(counts(&v), (3, 6, 3), "{at}: {v}");
            let states = v["trace"].as_array().expect("a trace");
            let shown: Value = states.iter().map(|s| s["vars"].clone()).collect();
            assert_eq!(shown, path, "{at}: {v}");
            let (code, v) = check(&spurious);
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(counts(&v), (3, 6, 3), "{at}: {v}");
        }
    }
}

/// Asymmetric initial, state and action safety checks run only on the reduced search, never on
/// non-representative concrete states visited during the full-state temporal pass
#[test]
fn asymmetric_safety_checks_do_not_run_on_the_unreduced_graph() {
    for (spec, want) in [
        ("SymMixed", End::Violated("Live", (1, 3, 1))),
        ("SymInitError", End::Violated("Live", (1, 3, 1))),
        ("SymActError", End::Violated("Live", (2, 4, 2))),
    ] {
        let (reference, v) = check(spec, spec, "interp");
        assert_eq!(reference.end, Some(want.parts()), "{spec}: {v}");
        for backend in BACKENDS {
            let (r, v) = check(spec, spec, backend);
            assert_eq!(r.end, Some(want.parts()), "{spec} ({backend}): {v}");
            assert_eq!(r.lasso, reference.lasso, "{spec} ({backend}): {v}");
            assert_eq!(r.back_to, reference.back_to, "{spec} ({backend}): {v}");
        }
    }
}

/// A spec of one orbit a level: `{}`, then the sets of one of `P`, and so on, with `n` their size.
/// `Bad` is the action of its fairness condition
fn sets_of(name: &str, bad: &str, spec: &str, prop: &str) -> String {
    format!(
        "---- MODULE {name} ----
EXTENDS TLC, Integers
CONSTANT P
VARIABLES x, n
vars == <<x, n>>
Init == x = {{}} /\\ n = 0
Add(p) == p \\notin x /\\ x' = x \\cup {{p}} /\\ n' = n + 1
Stay == x = P /\\ UNCHANGED vars
Next == (\\E p \\in P : Add(p)) \\/ Stay
Bad == {bad}
Spec == Init /\\ [][Next]_vars /\\ {spec}
Prop == {prop}
Inv == n < 2
Perms == Permutations(P)
====
"
    )
}

/// What a check of [`sets_of`] gives: its exit, `counts` and the states of its trace
type Stopped = (i32, (u64, u64, u64), usize);

/// Checks that every engine and storage mode stops as `want`, and gives each one's report
fn stopped_under_symmetry(name: &str, text: &str, cfg: &str, want: Stopped) -> Vec<Value> {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, conf) = write_spec(dir.path(), name, text, cfg);
    let spill = dir.path().join("spill");
    let spilling = ["--spill", arg(&spill), "--spill-ram", "1M"];
    let runs = (BACKENDS.into_iter().chain(["interp"]).map(|b| (b, &[][..])))
        .chain([("jit", &spilling[..]), ("auto", &spilling[..])]);
    runs.map(|(backend, storage)| {
        let mut args = vec![
            "check",
            arg(&tla),
            arg(&conf),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ];
        args.extend(storage);
        let out = run(&args);
        let v = json(&out);
        let at = format!("{name} ({backend} {storage:?}): {v}");
        let trace = v["trace"].as_array().map_or(0, Vec::len);
        let got = (out.status.code().unwrap_or(-1), counts(&v), trace);
        assert_eq!(got, want, "{at}");
        v
    })
    .collect()
}

/// TLC (2026.11.28, `-workers 1 -fp 0`) makes its liveness step on the states a SYMMETRY keeps,
/// so an error evaluating a temporal predicate there ends its search as without the SYMMETRY:
/// exit 255, or 14 for an Assert, with the path to the state expanded
#[test]
fn an_error_in_a_temporal_predicate_on_a_state_the_symmetry_keeps_is_the_answer() {
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\nCONSTANT P = {p1, p2}\nCHECK_DEADLOCK FALSE\nSYMMETRY Perms\n";
    let wf = "WF_vars(Bad)";
    let one = (255, (3, 4, 3), 2);
    for (name, bad, spec, prop, want) in [
        (
            "WfLater",
            "Next /\\ 1 \\div (1 - n) = 1",
            wf,
            "<>(x = P)",
            one,
        ),
        (
            "WfHead",
            "Next /\\ (n = 1 => <<1>>[2] = 1)",
            wf,
            "<>(x = P)",
            one,
        ),
        (
            "WfAssert",
            "Next /\\ Assert(n # 1, \"no\")",
            wf,
            "<>(x = P)",
            (14, one.1, 2),
        ),
        (
            "WfInit",
            "Next /\\ 1 \\div n = 1",
            wf,
            "<>(x = P)",
            (255, (2, 3, 2), 1),
        ),
        (
            "WfLast",
            "Next /\\ 1 \\div (2 - n) = 1",
            wf,
            "[]<>(n < 3)",
            (255, (3, 5, 3), 3),
        ),
        (
            "SfLater",
            "Next /\\ 1 \\div (1 - n) = 1",
            "SF_vars(Bad)",
            "x = {} ~> x = P",
            one,
        ),
        (
            "WfGuard",
            "1 \\div (1 - n) = 1 /\\ Next",
            wf,
            "[]<>(n < 3)",
            one,
        ),
        (
            "PropLater",
            "TRUE",
            "WF_vars(Next)",
            "[]<>(1 \\div (1 - n) = 1)",
            one,
        ),
    ] {
        stopped_under_symmetry(name, &sets_of(name, bad, spec, prop), cfg, want);
    }
}

/// An invariant false under a SYMMETRY is the answer beside a temporal PROPERTY too, whether
/// TLC's liveness step on the state it stopped at passes or raises
#[test]
fn a_violated_invariant_beside_a_temporal_property_under_symmetry_is_the_answer() {
    let cfg = "SPECIFICATION Spec\nPROPERTY Prop\nCONSTANT P = {p1, p2}\nCHECK_DEADLOCK FALSE\n\
               SYMMETRY Perms\nINVARIANT Inv\n";
    for (name, bad) in [
        ("InvOnly", "Next"),
        ("InvAfter", "Next /\\ 1 \\div (1 - n) = 1"),
    ] {
        let text = sets_of(name, bad, "WF_vars(Bad)", "<>(x = P)");
        stopped_under_symmetry(name, &text, cfg, (12, (3, 4, 3), 3));
    }
}

/// A spec of two orbits' worth of steps a level, `x` either of two values the SYMMETRY merges
/// and `n` the level. `Act`, `Inv` and the second part of `Next` stop it, beside `Live`
fn two_values(name: &str, [guard, also, act, inv]: [&str; 4], live: &str) -> String {
    format!(
        "---- MODULE {name} ----
EXTENDS Integers, TLC
CONSTANTS a, b
VARIABLES x, n
vars == <<x, n>>
Init == x = a /\\ n = 0
Step == {guard} /\\ x' \\in {{a, b}} /\\ n' = n + 1
Next == Step \\/ ({also})
Spec == Init /\\ [][Next]_vars
Live == {live}
Act == [][{act}]_vars
Inv == {inv}
Perms == Permutations({{a, b}})
====
"
    )
}

const TWO_VALUES: &str = "CONSTANTS\na = a\nb = b\nSYMMETRY Perms\nSPECIFICATION Spec\nINVARIANT Inv\n\
                          PROPERTIES Act Live\n";

/// Every way a search stops keeps its exit, counts and trace beside a temporal PROPERTY under
/// SYMMETRY, as TLC (2026.11.28, `-workers 1 -fp 0`) gives them, whether its liveness step on
/// the state it stopped at passes or raises an error of its own
#[test]
fn every_stop_beside_a_temporal_property_under_symmetry_is_the_answer() {
    let raises = "n = 2 /\\ 1 \\div (n - 2) = 1 /\\ UNCHANGED vars";
    let asserts = "n = 2 /\\ Assert(FALSE, \"stop\") /\\ UNCHANGED vars";
    let last_raises = "n = 3 => 1 \\div (n - 3) = 1";
    for (stop, spec, at, want) in [
        (
            "Inv",
            ["n < 9", "FALSE", "TRUE", "n < 3"],
            2,
            (12, (4, 6, 4), 4),
        ),
        (
            "Act",
            ["n < 9", "FALSE", "n' # 3", "TRUE"],
            2,
            (13, (4, 6, 4), 4),
        ),
        (
            "Dead",
            ["n < 3", "FALSE", "TRUE", "TRUE"],
            3,
            (11, (4, 7, 4), 4),
        ),
        (
            "Next",
            ["n < 9", raises, "TRUE", "TRUE"],
            2,
            (255, (4, 7, 4), 3),
        ),
        (
            "InvErr",
            ["n < 9", "FALSE", "TRUE", last_raises],
            2,
            (76, (4, 6, 4), 4),
        ),
        (
            "Assert",
            ["n < 9", asserts, "TRUE", "TRUE"],
            2,
            (14, (4, 7, 4), 3),
        ),
    ] {
        let next = at + 1;
        for (step, live) in [
            ("Quiet", "<>[](n >= 0)".to_owned()),
            ("Raise", format!("<>[](n = {at} => 1 \\div (n - {at}) = 1)")),
            ("Later", format!("[](n = 0 => [](n # {next}))")),
            ("Lead", "n = 0 ~> n = 7".to_owned()),
            (
                "LeadRaise",
                format!("n = 0 ~> (IF n = {next} THEN 1 \\div (n - {next}) = 1 ELSE n = 7)"),
            ),
        ] {
            let name = format!("{stop}{step}");
            stopped_under_symmetry(&name, &two_values(&name, spec, &live), TWO_VALUES, want);
        }
    }
}

/// TLC's liveness step on the state it stopped at can complete a finite counterexample through
/// orbits, its second error, after every kind of stop (2026.11.28, `-workers 1 -fp 0`). The
/// report names it where the states the search kept violate it: in `Other` TLC prints a trace of
/// kept states that satisfies the PROPERTY it names
#[test]
fn a_violation_through_orbits_after_a_stop_is_named_only_where_it_is_a_behavior() {
    let seven = "n = 2 /\\ n' = 7 /\\ UNCHANGED x";
    let raises = "n = 2 /\\ 1 \\div (n - 2) = 1 /\\ UNCHANGED vars";
    let asserts = "n = 2 /\\ Assert(FALSE, \"stop\") /\\ UNCHANGED vars";
    let seven_raises = "n = 7 => 1 \\div (n - 7) = 1";
    let inv = ["n < 9", seven, "TRUE", "n # 7"];
    let never_two = "[][](n # 2)";
    for (name, spec, live, want, also) in [
        ("TwoInv", inv, never_two, (12, (5, 8, 4), 4), Some("Live")),
        (
            "TwoImp",
            inv,
            "[](n = 0 => [](n # 2))",
            (12, (5, 8, 4), 4),
            Some("Live"),
        ),
        (
            "TwoOther",
            inv,
            "[][](n = 2 => x = a)",
            (12, (5, 8, 4), 4),
            None,
        ),
        (
            "TwoMerged",
            inv,
            "[][](n = 2 => x = b)",
            (12, (5, 8, 4), 4),
            Some("Live"),
        ),
        (
            "TwoAct",
            ["n < 9", seven, "n' # 7", "TRUE"],
            never_two,
            (13, (5, 8, 4), 4),
            Some("Live"),
        ),
        (
            "TwoErr",
            ["n < 9", seven, "TRUE", seven_raises],
            never_two,
            (76, (5, 8, 4), 4),
            Some("Live"),
        ),
        (
            "TwoDead",
            ["n < 2", "FALSE", "TRUE", "TRUE"],
            never_two,
            (11, (3, 5, 3), 3),
            Some("Live"),
        ),
        (
            "TwoNext",
            ["n < 9", raises, "TRUE", "TRUE"],
            never_two,
            (255, (4, 7, 4), 3),
            Some("Live"),
        ),
        (
            "TwoAssert",
            ["n < 9", asserts, "TRUE", "TRUE"],
            never_two,
            (14, (4, 7, 4), 3),
            Some("Live"),
        ),
    ] {
        for v in stopped_under_symmetry(name, &two_values(name, spec, live), TWO_VALUES, want) {
            assert_eq!(v["also_violated"].as_str(), also, "{name}: {v}");
        }
    }
}

/// A finite counterexample TLC's liveness step meets through the kept states ends its search
/// with exit 12, its trace and the counts so far (2026.11.28, `-workers 1 -fp 0`), ahead of the
/// deadlock every path here ends in. A compiled search makes no graph of orbits before it stops,
/// so it declines, and so does every engine for `Other`, whose trace of kept states satisfies
/// the PROPERTY TLC names
#[test]
fn a_violation_through_orbits_ends_the_search_where_it_is_a_behavior() {
    let spec = ["n < 4", "FALSE", "TRUE", "TRUE"];
    for (name, live, want) in [
        ("AloneFirst", "[][](n # 0)", Some(((2, 3, 2), 1))),
        ("AloneNever", "[][](n # 2)", Some(((4, 7, 4), 3))),
        ("AloneLater", "[](n = 0 => [](n # 3))", Some(((5, 9, 5), 4))),
        ("AloneMerged", "[][](n = 2 => x = b)", Some(((4, 7, 4), 3))),
        ("AloneOther", "[][](n = 2 => x = a)", None),
    ] {
        let dir = tempfile::tempdir().expect("a temp dir");
        let (tla, cfg) = write_spec(dir.path(), name, &two_values(name, spec, live), TWO_VALUES);
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = support::check(&tla, &cfg, backend, &[]);
            let at = format!("{name} ({backend}): {v}");
            let Some((reached, steps)) = want.filter(|_| !matches!(backend, "jit" | "rustc"))
            else {
                assert_eq!(v["result"], "stopped", "{at}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                continue;
            };
            assert_eq!((code, counts(&v)), (Some(12), reached), "{at}");
            assert_eq!(v["violation"]["property"], "Live", "{at}");
            assert_eq!(v["trace"].as_array().map(Vec::len), Some(steps), "{at}");
        }
    }
}

/// The same counterexamples in a search that no deadlock stops. TLC (2026.11.28, `-workers 1
/// -fp 0`) still ends it there, so the counts are not those of the whole graph. Compiled code
/// declines unless TLC met the counterexample on its last step. In `EndOther` TLC ends at 7
/// generated, 4 distinct and prints a trace, `x` being `a`, that satisfies the PROPERTY, so the
/// verdict is the one of every state with the counts of the whole search
#[test]
fn a_violation_through_orbits_ends_a_search_that_would_finish() {
    let spec = ["n < 4", "n = 4 /\\ UNCHANGED vars", "TRUE", "TRUE"];
    for (name, live, reached, steps, compiled) in [
        ("EndFirst", "[][](n # 0)", (2, 3, 2), 1, false),
        ("EndNever", "[][](n # 2)", (4, 7, 4), 3, false),
        ("EndLater", "[](n = 0 => [](n # 3))", (5, 9, 5), 4, false),
        ("EndMerged", "[][](n = 2 => x = b)", (4, 7, 4), 3, false),
        ("EndOther", "[][](n = 2 => x = a)", (5, 10, 5), 3, true),
        ("EndLast", "[][](n # 4)", (5, 10, 5), 5, true),
    ] {
        let dir = tempfile::tempdir().expect("a temp dir");
        let (tla, cfg) = write_spec(dir.path(), name, &two_values(name, spec, live), TWO_VALUES);
        let spill = dir.path().join("spill");
        let spilling = ["--spill", arg(&spill), "--spill-ram", "1M"].map(String::from);
        let runs = (BACKENDS.into_iter().chain(["interp"]).map(|b| (b, &[][..])))
            .chain([("jit", &spilling[..]), ("auto", &spilling[..])]);
        for (backend, storage) in runs {
            let (code, v) = support::check(&tla, &cfg, backend, storage);
            let at = format!("{name} ({backend} {storage:?}): {v}");
            if !compiled && matches!(backend, "jit" | "rustc") {
                assert_eq!(v["result"], "stopped", "{at}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                continue;
            }
            assert_eq!((code, counts(&v)), (Some(12), reached), "{at}");
            assert_eq!(v["violation"]["property"], "Live", "{at}");
            assert_eq!(v["trace"].as_array().map(Vec::len), Some(steps), "{at}");
        }
    }
}

/// Init steps to three states of one orbit, and a stop comes as the search steps from the one it
/// kept. TLC (2026.11.28, `-workers 1 -fp 0`) expands the other two only for a step to them after
/// that, which none of these models makes, so an error they would raise as well never comes first
#[test]
fn states_of_one_orbit_found_by_one_step_leave_the_stop_after_it_the_answer() {
    for (name, next, inv, deadlock, want) in [
        (
            "GrownRaise",
            "1 \\div (1 - Cardinality(s)) >= 0 /\\ s' = s \\cup {p}",
            "TRUE",
            "FALSE",
            (255, (2, 4, 2), 2),
        ),
        (
            "GrownInv",
            "s' = s \\cup {p}",
            "Cardinality(s) < 2",
            "FALSE",
            (12, (3, 5, 3), 3),
        ),
        (
            "GrownDead",
            "Cardinality(s) < 2 /\\ s' = s \\cup {p}",
            "TRUE",
            "TRUE",
            (11, (3, 6, 3), 3),
        ),
    ] {
        let text = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC, FiniteSets\nCONSTANT P\nVARIABLE s\n\
             Init == s = {{}}\nNext == \\E p \\in P \\ s : {next}\nInv == {inv}\n\
             Spec == Init /\\ [][Next]_s /\\ WF_s(Next)\nSym == Permutations(P)\nLive == <>(s = P)\n====\n"
        );
        let cfg = format!(
            "SPECIFICATION Spec\nCONSTANT P = {{p1, p2, p3}}\nSYMMETRY Sym\nPROPERTY Live\n\
             INVARIANT Inv\nCHECK_DEADLOCK {deadlock}\n"
        );
        stopped_under_symmetry(name, &text, &cfg, want);
    }
}

/// `{p1}` stands for `{p2}`, where the fairness condition divides by zero. From `b` the search by
/// orbits steps to `{p2}` after it expanded `{p1}`, so TLC (2026.11.28, `-workers 1`, `-fp` 0, 7, 23
/// and 61) expands it again as `{p2}` and exits 255 there, with 6 states generated and 4 distinct,
/// before the search meets the false invariant. Without the SYMMETRY it exits 255 too, with 6 and 6
fn merged_raise(name: &str, next: &str) -> String {
    format!(
        "---- MODULE {name} ----
EXTENDS TLC, Integers
CONSTANTS P, p2
VARIABLES x, n, b
vars == <<x, n, b>>
Init == x = {{}} /\\ n = 0 /\\ b = FALSE
Add == x = {{}} /\\ ~b /\\ \\E p \\in P : x' = {{p}} /\\ UNCHANGED <<n, b>>
Mark == x = {{}} /\\ ~b /\\ b' = TRUE /\\ UNCHANGED <<x, n>>
AddOther == b /\\ b' = FALSE /\\ x' = {{p2}} /\\ UNCHANGED n
Count == x # {{}} /\\ n < 3 /\\ n' = n + 1 /\\ UNCHANGED <<x, b>>
Next == {next}
Bad == Next /\\ 1 \\div (IF x = {{p2}} THEN 0 ELSE 1) = 1
Spec == Init /\\ [][Next]_vars /\\ WF_vars(Bad)
Prop == b ~> n = 9
Inv == n < 3
Perms == Permutations(P)
====
"
    )
}

const MERGED_RAISE: &str = "SPECIFICATION Spec\nPROPERTY Prop\nCONSTANTS\nP = {p1, p2}\np2 = p2\n\
                            CHECK_DEADLOCK FALSE\n";

#[test]
fn an_error_on_a_merged_state_tlc_expands_again_is_the_answer() {
    let text = merged_raise("BackAgain", "Add \\/ Mark \\/ AddOther \\/ Count");
    for inv in ["", "INVARIANT Inv\n"] {
        for (symmetry, want, step) in [
            ("SYMMETRY Perms\n", (255, (4, 6, 3), 2), "Mark"),
            ("", (255, (6, 6, 3), 2), "Add"),
        ] {
            let cfg = format!("{MERGED_RAISE}{symmetry}{inv}");
            for v in stopped_under_symmetry("BackAgain", &text, &cfg, want) {
                assert_eq!(v["trace"][1]["action"], step, "{v}");
            }
        }
    }
}

/// Without the steps through `b` TLC never expands `{p2}` under the SYMMETRY. It then exits 0 with
/// 6 states generated and 5 distinct, though it exits 255 for the same error without the SYMMETRY
/// (5 and 5). The error is on a behavior of the spec, so the check over every state gives it, with
/// the counts of the search by orbits. That search meets a false invariant first, as TLC's does
#[test]
fn an_error_on_a_merged_state_tlc_never_expands_is_the_answer() {
    let text = merged_raise("BackNever", "Add \\/ Count");
    for (rest, want) in [
        ("SYMMETRY Perms\n", (255, (5, 6, 5), 2)),
        ("SYMMETRY Perms\nINVARIANT Inv\n", (12, (5, 6, 5), 5)),
        ("", (255, (5, 5, 3), 2)),
        ("INVARIANT Inv\n", (255, (5, 5, 3), 2)),
    ] {
        let cfg = format!("{MERGED_RAISE}{rest}");
        stopped_under_symmetry("BackNever", &text, &cfg, want);
    }
}

/// A violated PROPERTY beside that error changes nothing. TLC never meets the error under the
/// SYMMETRY and exits 13 on a genuine lasso, with 6 states generated and 5 distinct, but it exits
/// 255 without the SYMMETRY (5 and 5), which is the verdict of the check over every state
#[test]
fn an_error_on_a_merged_state_comes_before_a_lasso_over_orbits() {
    let text = merged_raise("BackUnmet", "Add \\/ Count").replace("b ~> n = 9", "<>(n = 9)");
    for (symmetry, want) in [
        ("SYMMETRY Perms\n", (255, (5, 6, 5), 2)),
        ("", (255, (5, 5, 3), 2)),
    ] {
        let cfg = format!("{MERGED_RAISE}{symmetry}");
        stopped_under_symmetry("BackUnmet", &text, &cfg, want);
    }
}

/// `--dump-states`, `--dump-dot` and `--coverage` leave the full-state lasso and the reduced
/// counts of a SYMMETRY temporal check alone, and every engine writes the same files
#[test]
fn graph_options_keep_the_answer_of_symmetry_liveness() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = repo().join("specs/regress/SymEdges.tla");
    let cfg = repo().join("specs/regress/SymEdges.cfg");
    let (reference, _) = check("SymEdges", "SymEdges", "interp");
    let want = End::Violated("Prop", (2, 5, 2));

    let file = dir.path().join("graph");
    let spill_dir = dir.path().join("spill");
    let spill = ["--spill", arg(&spill_dir), "--spill-ram", "1M"];
    for flags in [
        &["--dump-states", arg(&file)][..],
        &["--dump-dot", arg(&file)],
        &["--coverage"],
    ] {
        let mut first = None;
        for (engine, ran, extra) in [
            ("interp", "interp", &[][..]),
            ("jit", "jit", &[]),
            ("auto", "jit", &[]),
            ("auto", "jit", &spill),
        ] {
            let at = format!("{engine} {flags:?} {extra:?}");
            let mut args = vec!["check", arg(&tla), arg(&cfg), "--cpu", "--threads", "1"];
            args.extend(["--json", "--cpu-backend", engine]);
            args.extend(flags.iter().chain(extra));
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(13), "{at}: {v}");
            assert_eq!(v["result"], "violation", "{at}: {v}");
            assert_eq!(v["cpu_backend"], ran, "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Prop", "{at}: {v}");
            assert_eq!(counts(&v), want.parts().1, "{at}: {v}");
            let lasso: Vec<(Value, Value)> = ["stem", "cycle"]
                .iter()
                .flat_map(|k| v["lasso_trace"][k].as_array().cloned().unwrap_or_default())
                .map(|s| (s["vars"].clone(), s["action"].clone()))
                .collect();
            assert_eq!(lasso, reference.lasso, "{at}: {v}");
            assert_eq!(
                v["lasso_trace"]["back_to"]["action"], reference.back_to,
                "{at}: {v}"
            );
            let written = (std::fs::read(&file).ok(), v["coverage"].clone());
            assert!(
                *first.get_or_insert_with(|| written.clone()) == written,
                "{at}: {v}"
            );
        }
        let _ = std::fs::remove_file(&file);
    }
}

/// A temporal check that passes over every state still writes the dump of the search by orbits,
/// whose 9 states TLC (2026.12.27, `-workers 1`) dumps, and its `--coverage` counts the successors
/// TLC's liveness step generates again. Its plain list shows each of the 9 once more, as the
/// liveness step adds the expanded state to its successors
#[test]
fn a_passing_symmetry_liveness_check_dumps_the_search_by_orbits() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (dot, states) = (dir.path().join("graph.dot"), dir.path().join("states.dump"));
    let spill = dir.path().join("spill");
    let spilling = ["--spill", arg(&spill), "--spill-ram", "1M"];
    let runs = (BACKENDS.into_iter().map(|b| (b, &[][..])))
        .chain([("jit", &spilling[..]), ("auto", &spilling[..])]);
    for (backend, storage) in runs {
        for (flag, path, state, listed) in [
            ("--dump-dot", &dot, "[label=\"/\\", 9),
            ("--dump-states", &states, "State ", 18),
        ] {
            let extra = [&[flag, arg(path)], storage].concat();
            let (r, v) = check_with("SymLive", "SymLiveLive", backend, "1", &extra);
            assert_eq!(
                r.end,
                Some(End::Holds((9, 17, 6)).parts()),
                "{backend} {extra:?}: {v}"
            );
            let dump = std::fs::read_to_string(path).expect("the dump");
            let dumped = dump.lines().filter(|l| l.contains(state)).count();
            assert_eq!(dumped, listed, "{backend} {extra:?}: {dump}");
            std::fs::remove_file(path).expect("to remove the dump");
        }
    }
    for (backend, storage) in (BACKENDS.into_iter().chain(["interp"]).map(|b| (b, &[][..])))
        .chain([("jit", &spilling[..]), ("auto", &spilling[..])])
    {
        let extra = [&["--coverage"], storage].concat();
        let (r, v) = check_with("SymLive", "SymLiveLive", backend, "1", &extra);
        let at = format!("{backend} {extra:?}: {v}");
        assert_eq!(r.end, Some(End::Holds((9, 17, 6)).parts()), "{at}");
        let rows = v["coverage"].as_array().expect("coverage rows").iter();
        let rows: Vec<_> = rows
            .map(|row| {
                let count = |field: &str| row[field].as_u64().expect("a count");
                let action = row["action"].as_str().expect("a name");
                (action, count("distinct"), count("generated"))
            })
            .collect();
        let want = [
            ("Init", 2, 2),
            ("Go", 5, 10),
            ("Done", 2, 6),
            ("Pass", 1, 7),
        ];
        assert_eq!(rows, want, "{at}");
    }
}

/// Representative passing and violated SYMMETRY liveness cases reused across JIT storage and
/// parallelism modes
const JIT_MATRIX_CASES: [(&str, &str, End); 9] = [
    ("SymLive", "SymLiveLive", End::Holds((9, 17, 6))),
    (
        "SymLive",
        "SymLiveFail",
        End::Violated("NeverAllDone", (9, 17, 6)),
    ),
    ("SymMutex", "SymMutexWFSome", End::Holds((21, 55, 11))),
    (
        "SymMutex",
        "SymMutexWFStarve",
        End::Violated("Starve", (21, 55, 11)),
    ),
    ("SymMutex", "SymMutexWFFreed", End::Holds((21, 55, 11))),
    ("SymMutex", "SymMutexSFStarve", End::Holds((21, 55, 11))),
    ("SymTableau", "SymTableau", End::Violated("Prop", (2, 5, 2))),
    ("SymEdges", "SymEdges", End::Violated("Prop", (2, 5, 2))),
    ("SymTwist", "SymTwist", End::Violated("Prop", (3, 5, 3))),
];

/// Compiled JIT SYMMETRY liveness matches the single-thread reference under multi-threading,
/// 128-bit fingerprints, and real disk spilling
#[test]
fn jit_symmetry_liveness_matches_reference_across_threads_fp128_and_spill() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill_dir = dir.path().join("spill");
    std::fs::create_dir_all(&spill_dir).expect("create spill dir");
    let spill_arg = arg(&spill_dir);

    for (spec, cfg, want) in JIT_MATRIX_CASES {
        let (reference, ref_v) = check(spec, cfg, "interp");
        assert_eq!(reference.end, Some(want.parts()), "{cfg} interp: {ref_v}");
        assert_eq!(
            reference.lasso.is_empty(),
            matches!(want, End::Holds(_)),
            "{cfg} interp: {ref_v}"
        );

        let configs: [(&str, &str, &[&str], &str); 4] = [
            ("threads=4", "4", &[], "narrow"),
            ("fp128", "1", &["--fp128"], "wide"),
            ("threads=4 fp128", "4", &["--fp128"], "wide"),
            (
                "threads=4 spill",
                "4",
                &["--spill", spill_arg, "--spill-ram", "0"],
                "spill",
            ),
        ];

        for (label, threads, extra, expected_index_kind) in configs {
            let (r, v) = check_with(spec, cfg, "jit", threads, extra);
            assert_eq!(r.end, Some(want.parts()), "{cfg} ({label}): {v}");
            assert_eq!(r.lasso, reference.lasso, "{cfg} ({label}): {v}");
            assert_eq!(r.back_to, reference.back_to, "{cfg} ({label}): {v}");
            assert_eq!(
                v["runner"]["index"]["kind"], expected_index_kind,
                "{cfg} ({label}): unexpected index kind in {v}"
            );
            if extra.contains(&"--spill") {
                assert_eq!(
                    std::fs::read_dir(&spill_dir)
                        .expect("read spill dir")
                        .count(),
                    0,
                    "{cfg} ({label}): spill files left behind in {}",
                    spill_dir.display()
                );
            }
        }
    }
}

/// Strings and model values that meet in one variable are ranked together, and a permutation
/// moves only the model values
#[test]
fn strings_beside_model_values_stay_where_a_permutation_moves_those() {
    let state =
        |owner: &str, seen: &str, msg: &str| json!({"owner": owner, "seen": seen, "msg": msg});
    let witness = [
        state("\"none\"", "{}", "[type |-> \"idle\"]"),
        state("p1", "{p1}", "[type |-> \"one\", to |-> p1]"),
        state(
            "p2",
            "{p1, p2}",
            "[type |-> \"two\", to |-> p2, from |-> p1]",
        ),
        state(
            "p3",
            "{p1, p2, p3}",
            "[type |-> \"two\", to |-> p3, from |-> p1]",
        ),
    ];
    let dir = tempfile::tempdir().expect("a temp dir");
    for (name, body, want) in [
        (
            "SymSymbols",
            r#"EXTENDS Naturals, FiniteSets, TLC
CONSTANTS p1, p2, p3
P == {p1, p2, p3}
Sym == Permutations(P)
VARIABLES owner, seen, held, msgs
Init == owner = "none" /\ seen = {"none"} /\ held = [q \in P \cup {"lock"} |-> "free"] /\ msgs = {}
Next == \/ \E p \in P : /\ owner = "none" /\ owner' = p /\ seen' = seen \cup {p}
                        /\ held' = [held EXCEPT !["lock"] = p] /\ msgs' = msgs \cup {[type |-> "req", from |-> p]}
        \/ \E p \in P : /\ owner = p /\ owner' = "none" /\ seen' = seen \ {"none"}
                        /\ held' = [held EXCEPT !["lock"] = "free", ![p] = "done"]
                        /\ msgs' = msgs \cup {[type |-> "ack"]}
Inv == /\ (owner = "none") = (held["lock"] = "free")
       /\ \A m \in msgs : m.type = "req" => m.from \in seen"#,
            Answer::passed((10, 19, 8)),
        ),
        (
            "SymViolated",
            r#"EXTENDS Naturals, FiniteSets, TLC
CONSTANTS p1, p2, p3
P == {p1, p2, p3}
Sym == Permutations(P)
VARIABLES owner, seen, msg
Init == owner = "none" /\ seen = {} /\ msg = [type |-> "idle"]
Next == \E p, q \in P : /\ owner # p /\ owner' = p /\ seen' = seen \cup {p}
                        /\ msg' = IF p = q THEN [type |-> "one", to |-> p] ELSE [type |-> "two", to |-> p, from |-> q]
Inv == ~(Cardinality(seen) = 3 /\ msg.type = "two" /\ msg.from = owner) /\ Cardinality(seen) < 3"#,
            Answer::violated("Inv", (7, 24, 4), &witness),
        ),
    ] {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!("---- MODULE {name} ----\n{body}\n====\n"),
            "CONSTANTS p1 = p1 p2 = p2 p3 = p3\nINIT Init\nNEXT Next\nSYMMETRY Sym\n\
             INVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
            for (i, mode) in modes(dir.path(), name).iter().enumerate() {
                if i > 0 && backend == "interp" {
                    continue;
                }
                let (code, v) = support::check(&tla, &cfg, backend, mode);
                assert_answer(&format!("{name} mode {i} {backend}"), code, &v, &want);
            }
        }
    }
}

/// TLC's liveness step on the state a search stopped at expands a merged state again, whose
/// successors can lie in orbits the stopped expansion never reached, and whose atoms can differ
/// from those of the state kept for its orbit (2026.11.28, `-workers 1 -fp 0`)
#[test]
fn a_stop_beside_orbits_only_tlc_s_step_reaches_is_the_answer() {
    let raised = "[](n = 0 => [](IF n = 2 THEN 1 \\div (n - n) = 1 ELSE TRUE))";
    let fair = " /\\ WF_vars(Next /\\ t' = b)";
    for (name, fairness, inv, prop, want) in [
        ("UnkeptInv", "", "n # 1", raised, (12, (2, 3, 2), 2)),
        (
            "UnkeptFair",
            fair,
            "n # 1",
            "[](t = a => <>(s[b] = 1))",
            (12, (2, 3, 2), 2),
        ),
        (
            "UnkeptAtom",
            "",
            "n # 2",
            "[](t = a => <>(t = b))",
            (12, (4, 6, 3), 3),
        ),
    ] {
        let text = format!(
            r#"---- MODULE {name} ----
EXTENDS Integers, TLC
CONSTANTS a, b, P
VARIABLES s, t, n
vars == <<s, t, n>>
Init == s = [p \in P |-> 0] /\ t \in P /\ n = 0
Go(p) == s[p] = 0 /\ t = p /\ s' = [s EXCEPT ![p] = 1] /\ UNCHANGED t
Pass(p) == t' = p /\ UNCHANGED s
Next == n < 5 /\ n' = n + 1 /\ \E p \in P : Go(p) \/ Pass(p)
Spec == Init /\ [][Next]_vars{fairness}
Perms == Permutations(P)
Inv == {inv}
Prop == {prop}
====
"#
        );
        let cfg = "SPECIFICATION Spec\nSYMMETRY Perms\nINVARIANT Inv\nPROPERTY Prop\nCONSTANTS\na = a\nb = b\nP = {a, b}\n";
        for v in stopped_under_symmetry(name, &text, cfg, want) {
            assert_eq!(v["violation"]["property"], "Inv", "{name}: {v}");
            assert!(v["also_violated"].is_null(), "{name}: {v}");
        }
    }
}

/// TLC's liveness step visits successors in the order of their fingerprints. With `PrintT(t)` it
/// prints b b a a b b a with `-fp 0` and a b b a b b a with `-fp 1` (2026.11.28, `-workers 1`),
/// exit 11 both times. `PrintT(n)` prints the same line for every state, in any order
#[test]
fn lines_printed_in_fingerprint_order_stop_the_check() {
    for (name, shown, want) in [
        ("PrintOrder", "t", None),
        ("PrintSame", "n", Some((11, (3, 5, 2), 2))),
    ] {
        let text = format!(
            r#"---- MODULE {name} ----
EXTENDS Integers, TLC
CONSTANTS a, b, P
VARIABLES s, t, n
vars == <<s, t, n>>
Init == s = [p \in P |-> 0] /\ t \in P /\ n = 0
Go(p) == s' = [s EXCEPT ![p] = 1 - @] /\ t' = p
Pass(p) == t = p /\ t' \in P \ {{p}} /\ UNCHANGED s
Step == n < 1 /\ n' = n + 1 /\ \E p \in P : Go(p) \/ Pass(p)
Next == FALSE \/ Step
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Perms == Permutations(P)
Prop == [](n = 0 => [](IF n > 0 THEN PrintT({shown}) ELSE n < 3))
====
"#
        );
        let cfg = "SPECIFICATION Spec\nSYMMETRY Perms\nPROPERTY Prop\nCONSTANTS\na = a\nb = b\nP = {a, b}\n";
        let dir = tempfile::tempdir().expect("a temp dir");
        let (tla, conf) = write_spec(dir.path(), name, &text, cfg);
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = support::check(&tla, &conf, backend, &[]);
            let at = format!("{name} ({backend}): {v}");
            let compiled = ["jit", "rustc"].contains(&backend);
            if let Some(want) = want.filter(|_| !compiled) {
                let trace = v["trace"].as_array().map_or(0, Vec::len);
                assert_eq!((code.unwrap_or(-1), counts(&v), trace), want, "{at}");
                assert_eq!(v["prints"], json!(vec!["1"; 7]), "{at}");
                continue;
            }
            assert_eq!(code, Some(1), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}");
            assert_eq!(v["prints"], json!([]), "{at}");
            assert!(v["trace"].is_null(), "{at}");
            if compiled {
                assert_eq!(v["compile"]["reason"], "unsupported_effect", "{at}");
            }
        }
    }
}
