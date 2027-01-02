//! TLC's exit code for an error depends on who raised it and how TLC searched. A breadth-first
//! check exits 255 for a standard module's operator (`\div` by zero), 75 for TLC's core
//! evaluator (a function applied outside its domain) and 14 for a false `Assert`, wherever in
//! an action, a CONSTRAINT, an ACTION_CONSTRAINT or a `[][A]_v` property it happens.
//! Simulation and `-dfid` exit 255 for any error computing a successor and 13 for any error in
//! a `[][A]_v` property, and simulation 255 for an error computing the initial states. warpspec
//! once exited 75 for all of them. Each case's codes were verified against TLC rev faafd17
//! with one worker, `-simulate num=1 -depth 5 -seed 1` and `-dfid 3`

use tempfile::tempdir;

use crate::evaluation_order::{Answer, assert_answer, leaves_initial_open};
use crate::harness::{AUTO_COLD, SelectCpu, closing, json, run, stdout, tier0};
use crate::support::{BACKENDS, arg, left_to_interpreter, write_spec};

/// A finite function forced while replaying Next catches the body's error with its source
#[test]
fn deferred_finite_function_errors_in_next_replay() {
    for expr in [
        r"\E f \in {[k \in {1} |-> y']} : f = f",
        r"\E f \in {[k \in {1, 2} |-> 1 \div 0]} : f[1] = 0",
        r"\E f \in {[k \in {1} |-> 1 \div 0]} : f = f",
    ] {
        let dir = tempdir().unwrap();
        let tla = format!(
            r"---- MODULE FunctionReplay ----
EXTENDS Naturals, Sequences
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == ({expr}) /\ x' = x /\ y' = y
====
"
        );
        let (spec, cfg) = write_spec(dir.path(), "FunctionReplay", &tla, "INIT Init\nNEXT Next\n");
        for backend in ["interp", AUTO_COLD] {
            let (code, v) =
                crate::support::check(&spec, &cfg, backend, &["--threads".into(), "1".into()]);
            let at = format!("{expr} on {backend}: {v}");
            assert_eq!(code, Some(75), "{at}");
            assert_eq!(v["result"], "error", "{at}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{at}");
            let totals = crate::support::stop_totals(&v);
            let got = ["generated", "distinct", "queue", "depth"].map(|k| totals[k].as_u64());
            assert_eq!(got, [1, 1, 0, 1].map(Some), "{at}");
            let trace = v["trace"].as_array().unwrap();
            assert_eq!(trace.len(), 1, "{at}");
            assert_eq!(
                trace[0]["tla"],
                serde_json::json!({"x":"0","y":"0"}),
                "{at}"
            );

            let out = tier0(&["tlc", "-workers", "1", "-config", arg(&cfg)])
                .cpu_backend_arg(backend)
                .arg(&spec)
                .env("WARPSPEC_NO_GPU", "1")
                .output()
                .unwrap();
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(75), "{at}\n{text}");
            assert!(
                text.lines().any(|line| line == "Fingerprint Stack Trace:"),
                "{at}\n{text}"
            );
        }
    }
}

/// The error an expression raises
#[derive(Clone, Copy, Debug)]
enum Raise {
    /// A standard module's operator: `\div` by zero
    Module,
    /// TLC's core evaluator: a function applied outside its domain
    Core,
    /// A false `Assert`
    Assert,
}

impl Raise {
    fn expr(self) -> &'static str {
        match self {
            Self::Module => "1 \\div (x - x) = 1",
            Self::Core => "[i \\in {5} |-> i][x] = 1",
            Self::Assert => "Assert(FALSE, \"boom\")",
        }
    }
}

/// Where the error is raised
#[derive(Clone, Copy, Debug)]
enum Site {
    /// In Next, on the step from x = 1
    Next,
    /// In the CONSTRAINT, on the successor x = 1
    Constraint,
    /// In the ACTION_CONSTRAINT, on the step to x = 1
    ActionConstraint,
    /// In a `[][A]_v` PROPERTY, on the step to x = 2
    ActionProperty,
    /// In the CONSTRAINT, on the initial state x = `at` of 0, 1 and 2
    InitConstraint { at: u8 },
}

impl Site {
    /// The spec and cfg that raise `raise` here
    fn spec(self, name: &str, raise: Raise) -> (String, String) {
        let e = raise.expr();
        let head = format!("---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\n");
        let step = "Next == x < 2 /\\ x' = x + 1\n";
        let (body, cfg) = match self {
            Self::Next => (
                format!("Init == x = 0\nNext == x < 2 /\\ x' = x + 1 /\\ (x = 1 => {e})\n"),
                "INIT Init\nNEXT Next\n".to_string(),
            ),
            Self::Constraint => (
                format!("Init == x = 0\n{step}C == x = 1 => {e}\n"),
                "INIT Init\nNEXT Next\nCONSTRAINT C\n".to_string(),
            ),
            Self::ActionConstraint => (
                format!("Init == x = 0\n{step}C == x' = 1 => {e}\n"),
                "INIT Init\nNEXT Next\nACTION_CONSTRAINT C\n".to_string(),
            ),
            Self::ActionProperty => (
                format!(
                    "Init == x = 0\n{step}Spec == Init /\\ [][Next]_x\nP == [][x' = 2 => {e}]_x\n"
                ),
                "SPECIFICATION Spec\nPROPERTY P\n".to_string(),
            ),
            Self::InitConstraint { at } => (
                format!(
                    "Init == x \\in 0..2\nNext == UNCHANGED x\nC == x = {at} => {e}\nInv == x < 3\n"
                ),
                "INIT Init\nNEXT Next\nCONSTRAINT C\nINVARIANT Inv\n".to_string(),
            ),
        };
        (
            format!("{head}{body}====\n"),
            format!("{cfg}CHECK_DEADLOCK FALSE\n"),
        )
    }
}

/// How the check searches, with the error `kind` warpspec's JSON report gives there
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Bfs,
    Compact,
    Spill,
    Simulate,
    Dfid,
}

/// TLC's exit codes for one case: breadth-first (also `--compact` and `--spill`),
/// simulation and `-dfid`
struct Case {
    site: Site,
    raise: Raise,
    tlc: [i32; 3],
}

// only a successor is also checked with compact and spilled storage
macro_rules! successor_cases {
    ($($name:ident => $case:expr),+ $(,)?) => {
        crate::support::case_tests! {
            /// Each case's exit code in every search mode, on both CPU backends
            errors_exit_with_tlc_s_code_for_their_raiser_and_mode, check_search;
            $($name => $case,)+
            first_init_constraint => Case {
                site: Site::InitConstraint { at: 0 },
                raise: Raise::Module,
                tlc: [75, 255, 75],
            },
            second_init_constraint => Case {
                site: Site::InitConstraint { at: 1 },
                raise: Raise::Module,
                tlc: [75, 255, 75],
            },
        }
        crate::support::case_tests! {
            /// A successor's errors exit with the same codes whichever store holds the visited states
            successor_errors_exit_alike_in_every_storage_mode, check_storage;
            $($name => $case,)+
        }
    };
}

successor_cases! {
    next_module => Case {
        site: Site::Next,
        raise: Raise::Module,
        tlc: [255, 255, 255],
    },
    next_core => Case {
        site: Site::Next,
        raise: Raise::Core,
        tlc: [75, 255, 255],
    },
    next_assert => Case {
        site: Site::Next,
        raise: Raise::Assert,
        tlc: [14, 255, 255],
    },
    constraint_module => Case {
        site: Site::Constraint,
        raise: Raise::Module,
        tlc: [255, 255, 255],
    },
    constraint_core => Case {
        site: Site::Constraint,
        raise: Raise::Core,
        tlc: [75, 255, 255],
    },
    constraint_assert => Case {
        site: Site::Constraint,
        raise: Raise::Assert,
        tlc: [14, 255, 255],
    },
    action_constraint_module => Case {
        site: Site::ActionConstraint,
        raise: Raise::Module,
        tlc: [255, 255, 255],
    },
    action_constraint_core => Case {
        site: Site::ActionConstraint,
        raise: Raise::Core,
        tlc: [75, 255, 255],
    },
    action_property_module => Case {
        site: Site::ActionProperty,
        raise: Raise::Module,
        tlc: [255, 13, 13],
    },
    action_property_core => Case {
        site: Site::ActionProperty,
        raise: Raise::Core,
        tlc: [75, 13, 13],
    },
    action_property_assert => Case {
        site: Site::ActionProperty,
        raise: Raise::Assert,
        tlc: [14, 13, 13],
    },
}

fn check(case: &Case, backend: &str, mode: Mode) {
    let dir = tempdir().unwrap();
    let name = "ExitCode";
    let (tla, cfg) = case.site.spec(name, case.raise);
    let (p, c) = write_spec(dir.path(), name, &tla, &cfg);
    let spill = dir.path().join("spill");
    let mut args = vec![
        "check",
        arg(&p),
        arg(&c),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ];
    match mode {
        Mode::Bfs => {}
        Mode::Compact => args.extend(["--compact", "16"]),
        Mode::Spill => args.extend([
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill-ram",
            "0",
            "--spill",
            arg(&spill),
        ]),
        Mode::Simulate => args.extend(["--simulate", "--num-traces", "1", "--depth", "5"]),
        Mode::Dfid => args.extend(["--dfid", "3"]),
    }
    let out = run(&args);
    let v = json(&out);
    let what = format!("{:?} {:?} {backend} {mode:?}", case.site, case.raise);
    // simulation and DFID need a complete initial vector. Where the search declines one that
    // an initial state's CONSTRAINT stops, the interpreter finds that error
    let interpreter_only = match mode {
        Mode::Bfs | Mode::Compact | Mode::Spill => false,
        Mode::Simulate => matches!(
            case.site,
            Site::ActionProperty | Site::InitConstraint { .. }
        ),
        Mode::Dfid => match case.site {
            Site::Constraint | Site::ActionConstraint => true,
            Site::InitConstraint { .. } => !leaves_initial_open(&v),
            _ => false,
        },
    };
    if left_to_interpreter(
        &what,
        (backend, &[]),
        interpreter_only,
        out.status.code(),
        &v,
    ) {
        return;
    }
    let want = match mode {
        Mode::Bfs | Mode::Compact | Mode::Spill => case.tlc[0],
        Mode::Simulate => case.tlc[1],
        Mode::Dfid => case.tlc[2],
    };
    if let (Mode::Bfs, Site::InitConstraint { at }) = (mode, case.site) {
        let kept = u64::from(at);
        assert_answer(
            &what,
            out.status.code(),
            &v,
            &Answer::error(75, "init_evaluation", (kept, kept + 1, 1), &[]),
        );
        assert_eq!(closing(&v)["queue"], kept, "{what}: {v}");
        return;
    }
    if matches!(case.site, Site::ActionProperty)
        && matches!(mode, Mode::Bfs | Mode::Compact | Mode::Spill)
    {
        let kind = match case.raise {
            Raise::Module | Raise::Core => "action_property_evaluation",
            Raise::Assert => "action_property_assert",
        };
        let trace = ["0", "1", "2"].map(|x| serde_json::json!({"x": x}));
        assert_answer(
            &what,
            out.status.code(),
            &v,
            &Answer::error(want, kind, (3, 3, 3), &trace),
        );
        assert_eq!(v["error"]["property"], "P", "{what}: {v}");
        assert_eq!(closing(&v)["queue"], 0, "{what}: {v}");
        return;
    }
    assert_eq!(out.status.code(), Some(want), "{what}: {v}");
    // every case stops on its error, never on a violation or a stop of warpspec's own
    assert_eq!(v["result"], "error", "{what}: {v}");
}

fn check_search(case: Case) {
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for mode in [Mode::Bfs, Mode::Simulate, Mode::Dfid] {
            check(&case, b, mode);
        }
    }
}

fn check_storage(case: Case) {
    for b in BACKENDS {
        for mode in [Mode::Compact, Mode::Spill] {
            check(&case, b, mode);
        }
    }
}

/// A deferred function propagates a module error in Next. SetPredValue.member
/// converts it to a runtime error. Both stop Init replay at the first failing state
#[test]
fn deferred_predicate_errors_follow_the_operation_and_check() {
    let dir = tempdir().unwrap();
    for (body, apply_exit) in [(r"1 \div 0 = k", 255), (r#"1 < "a""#, 255), ("k = y'", 75)] {
        let apply = format!(r"\E f \in {{[k \in Nat |-> {body}]}} : f[1] = TRUE");
        let member = format!(r"\E s \in {{{{k \in Nat : {body}}}}} : 1 \in s");
        for (expr, next_exit) in [(apply, apply_exit), (member, 75)] {
            let tla = format!(
                r"---- MODULE DeferredError ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Many == x \in 0..2 /\ y = 0
Step == x' = x /\ y' = y
BadInit == Init /\ ENABLED ({expr})
BadNext == ({expr}) /\ Step
BadEnabled == ENABLED ({expr}) /\ Step
Inv == x = 0 /\ ENABLED ({expr})
V == <<x, ENABLED ({expr})>>
====
"
            );
            for (cfg, kind, exit, totals) in [
                (
                    "INIT BadInit\nNEXT Step",
                    "init_evaluation",
                    75,
                    [0, 0, 0, 0],
                ),
                (
                    "INIT Init\nNEXT BadNext",
                    "next_evaluation",
                    next_exit,
                    [1, 1, 0, 1],
                ),
                (
                    "INIT Init\nNEXT BadEnabled",
                    "next_evaluation",
                    next_exit,
                    [1, 1, 0, 1],
                ),
                (
                    "INIT Many\nNEXT Step\nINVARIANT Inv",
                    "evaluation",
                    75,
                    [1, 1, 1, 1],
                ),
                (
                    "INIT Many\nNEXT Step\nVIEW V",
                    "init_evaluation",
                    75,
                    [1, 0, 0, 1],
                ),
            ] {
                let (p, c) = write_spec(dir.path(), "DeferredError", &tla, cfg);
                for backend in ["interp", crate::harness::AUTO_COLD] {
                    let (code, v) =
                        crate::support::check(&p, &c, backend, &["--threads".into(), "1".into()]);
                    let at = format!("{expr} in {cfg} on {backend}: {v}");
                    assert_eq!(code, Some(exit), "{at}");
                    assert_eq!(v["result"], "error", "{at}");
                    assert_eq!(v["error"]["kind"], kind, "{at}");
                    assert!(v["violation"].is_null(), "{at}");
                    let t = crate::support::stop_totals(&v);
                    let got = ["generated", "distinct", "queue", "depth"].map(|k| t[k].as_u64());
                    assert_eq!(got, totals.map(Some), "{at}");
                }
            }
        }
    }
}

/// How TLC raises an error a filter's predicate meets inside another operation, checking an
/// initial state that two more follow
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Route {
    /// Through a value holding a source, as a `FingerprintException` its second pass over Init
    /// goes past, counting every initial state
    Fingerprint,
    /// Where it is, which stops that pass at the first state
    Nested,
}

impl Route {
    fn generated(self) -> u64 {
        match self {
            Route::Fingerprint => 3,
            Route::Nested => 1,
        }
    }
}

/// Runs the check of `expr` as an INVARIANT and as a CONSTRAINT, and gives each run's name,
/// spec and cfg to `each`
fn nested_filter_specs(
    expr: &str,
    mut each: impl FnMut(&str, bool, &std::path::Path, &std::path::Path),
) {
    let tla = format!(
        r"---- MODULE NestedFilter ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x, y
S == {{1, 2}}
F == {{k \in Nat : 1 \div y = k}}
G == {{k \in SUBSET {{1}} : 1 \div y = 1}}
Init == x \in 0..2 /\ y = 0
Next == UNCHANGED <<x, y>>
Check == {expr}
====
"
    );
    for (keyword, invariant) in [("INVARIANT", true), ("CONSTRAINT", false)] {
        let dir = tempdir().unwrap();
        let cfg = format!("INIT Init\nNEXT Next\n{keyword} Check\n");
        let (spec, cfg) = write_spec(dir.path(), "NestedFilter", &tla, &cfg);
        each(&format!("{keyword} {expr}"), invariant, &spec, &cfg);
    }
}

/// Asserts that `v` is TLC's error for a check raised by `route`
fn assert_nested_filter(
    at: &str,
    invariant: bool,
    route: Route,
    code: Option<i32>,
    v: &serde_json::Value,
) {
    assert_eq!(code, Some(75), "{at}: {v}");
    assert_eq!(v["result"], "error", "{at}: {v}");
    assert!(v["violation"].is_null(), "{at}: {v}");
    let t = crate::support::stop_totals(v);
    let got = ["generated", "distinct", "queue"].map(|k| t[k].as_u64());
    let kept = u64::from(invariant);
    assert_eq!(got, [route.generated(), kept, kept].map(Some), "{at}: {v}");
}

/// An error in a filter's predicate goes past an enclosing operation as TLC raises it there. A
/// value the expression built wraps it in a `FingerprintException`, and an interval, a set
/// computed at startup, the filter itself and a Java method do not. The totals differ, and a
/// check that cannot tell which has to stop with no answer
#[test]
fn nested_filter_errors_follow_the_receivers_source() {
    use Route::{Fingerprint, Nested};
    let cases = [
        // the filter tested or listed directly
        (r"1 \in F", Nested),
        (r"1 \notin F", Nested),
        (r"\E k \in G : TRUE", Nested),
        (r"(CHOOSE k \in G : TRUE) = 1", Nested),
        (r"G \subseteq {{1}}", Nested),
        (r"G = {}", Nested),
        // a set written in the expression holds a source
        (r"({1, 2} \cap F) # {3}", Fingerprint),
        (r"({1, 2} \ F) # {3}", Fingerprint),
        (r"1 \in (Nat \cap F)", Fingerprint),
        (r"1 \in (Nat \ F)", Fingerprint),
        (r"{1} \subseteq F", Fingerprint),
        (r"Cardinality({1, 2} \cap F) = 0", Fingerprint),
        (r"(CHOOSE k \in {1, 2} \cap F : TRUE) = 1", Fingerprint),
        (r"\E k \in {1, 2} \cap F : TRUE", Fingerprint),
        (r"\A k \in {1, 2} \cap F : TRUE", Fingerprint),
        (r"({1, 2} \cap F) = {}", Fingerprint),
        (r"{{1}} = G", Fingerprint),
        (r"1 \in ({1, 2} \cap F)", Fingerprint),
        (
            r#"({1, 2} \cap {k \in Nat : Assert(FALSE, "no")}) # {3}"#,
            Fingerprint,
        ),
        // an interval and a set computed at startup hold none
        (r"((1..2) \cap F) # {3}", Nested),
        (r"(S \cap F) # {3}", Nested),
        (r"(1..2) \subseteq F", Nested),
        // an unassigned prime follows the same rule
        (r"ENABLED (x' = 1 /\ 1 \in {k \in Nat : k = y'})", Nested),
        (
            r"ENABLED (x' = 1 /\ ({1, 2} \cap {k \in Nat : k = y'}) # {3})",
            Fingerprint,
        ),
        // so does an assignment that walks the set
        (r"ENABLED (x' \in G)", Nested),
        (r"ENABLED (x' \in ((1..2) \cap F))", Nested),
        (r"ENABLED (x' \in ({1, 2} \cap F))", Fingerprint),
        (r"ENABLED (x' \in [G -> {}])", Fingerprint),
        // a Java method raises its own error in place of the one with a source
        (
            r"SelectSeq(<<1>>, LAMBDA q : ({1, 2} \cap F) # {3}) = <<1>>",
            Nested,
        ),
        (
            r"SortSeq(<<1, 2>>, LAMBDA a, b : ({1, 2} \cap F) # {3}) = <<1>>",
            Nested,
        ),
        (r"Cardinality(G) = 0", Nested),
        (
            r"Cardinality({k \in SUBSET {1} : ({1, 2} \cap F) # {3}}) = 1",
            Nested,
        ),
        (r"Cardinality({1} \cup G) = 1", Nested),
    ];
    for (expr, route) in cases {
        nested_filter_specs(expr, |what, invariant, spec, cfg| {
            for backend in ["interp", AUTO_COLD] {
                let (code, v) =
                    crate::support::check(spec, cfg, backend, &["--threads".into(), "1".into()]);
                assert_nested_filter(&format!("{what} on {backend}"), invariant, route, code, &v);
            }
            let out = tier0(&["tlc", "-workers", "1", "-config", arg(cfg)])
                .cpu_backend_arg("interp")
                .arg(spec)
                .env("WARPSPEC_NO_GPU", "1")
                .output()
                .unwrap();
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(75), "{what}\n{text}");
            assert_eq!(
                text.lines().any(|line| line == "Fingerprint Stack Trace:"),
                route == Fingerprint,
                "{what}\n{text}"
            );
            // a compiled search answers as TLC does or not at all
            let spill = spec.with_file_name("spill");
            let spilled = [
                "--compact",
                "16",
                "--slots",
                "64",
                "--spill-ram",
                "0",
                "--spill",
                arg(&spill),
            ];
            for extra in [&[][..], &["--compact", "16"], &spilled] {
                let mut args = vec!["--threads".to_owned(), "1".to_owned()];
                args.extend(extra.iter().map(|&s| s.to_owned()));
                let (code, v) = crate::support::check(spec, cfg, "jit", &args);
                let at = format!("{what} on jit {extra:?}");
                if code == Some(1) {
                    assert_no_answer(&at, code, &v);
                } else {
                    assert_nested_filter(&at, invariant, route, code, &v);
                }
            }
        });
    }
}

/// Asserts that a check stopped with nothing of an answer
fn assert_no_answer(at: &str, code: Option<i32>, v: &serde_json::Value) {
    assert_eq!(code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert!(
        v["violation"].is_null() && v["trace"].is_null(),
        "{at}: {v}"
    );
    assert!(v["stats"].is_null(), "{at}: {v}");
}

/// Both sources a conditional may give reach one operation, so the interpreter cannot tell how
/// TLC raises the error and does not count the states after it. With no state after it both
/// ways give the same answer
#[test]
fn a_receiver_of_unknown_source_stops_unless_no_state_follows() {
    let expr = r"((IF y = 0 THEN {1, 2} ELSE 1..2) \cap F) # {3}";
    nested_filter_specs(expr, |what, _, spec, cfg| {
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) =
                crate::support::check(spec, cfg, backend, &["--threads".into(), "1".into()]);
            assert_no_answer(&format!("{what} on {backend}"), code, &v);
        }
    });
    let text = format!(
        r"---- MODULE OneState ----
EXTENDS Integers
VARIABLES x, y
F == {{k \in Nat : 1 \div y = k}}
Init == x = 0 /\ y = 0
Next == UNCHANGED <<x, y>>
Check == {expr}
====
"
    );
    let dir = tempdir().unwrap();
    let (spec, cfg) = write_spec(
        dir.path(),
        "OneState",
        &text,
        "INIT Init\nNEXT Next\nINVARIANT Check\n",
    );
    for backend in ["interp", AUTO_COLD] {
        let (code, v) =
            crate::support::check(&spec, &cfg, backend, &["--threads".into(), "1".into()]);
        assert_nested_filter(backend, true, Route::Nested, code, &v);
    }
}

/// In an action the exit is 75 either way, and only the stack's heading tells how the error
/// left. An operator a Java method calls loses an undefined identifier's own class there too,
/// on the compiled backends as well
#[test]
fn nested_filter_errors_in_next_name_the_receiver() {
    for (guard, heading) in [
        (r"({1, 2} \cap {k \in Nat : k = y'}) # {3}", true),
        (r"((1..2) \cap {k \in Nat : k = y'}) # {3}", false),
        (r"({1, 2} \ {k \in Nat : k = y'}) # {3}", true),
        (r"{1} \subseteq {k \in Nat : k = y'}", true),
        (r"1 \in {k \in Nat : k = y'}", false),
        (r"UNCHANGED ({1, 2} \cap F)", true),
        (r"SelectSeq(<<1, 2>>, LAMBDA q : q = y') = <<1>>", false),
    ] {
        let tla = format!(
            r"---- MODULE NextFilter ----
EXTENDS Integers, Sequences
VARIABLES x, y
F == {{k \in Nat : 1 \div y = k}}
Init == x \in 0..2 /\ y = 0
Next == x' = x /\ {guard} /\ y' = 0
====
"
        );
        let dir = tempdir().unwrap();
        let (spec, cfg) = write_spec(dir.path(), "NextFilter", &tla, "INIT Init\nNEXT Next\n");
        for backend in ["interp", AUTO_COLD, "jit"] {
            let out = tier0(&["tlc", "-workers", "1", "-config", arg(&cfg)])
                .cpu_backend_arg(backend)
                .arg(&spec)
                .env("WARPSPEC_NO_GPU", "1")
                .output()
                .unwrap();
            let text = stdout(&out);
            let at = format!("{guard} on {backend}\n{text}");
            assert_eq!(out.status.code(), Some(75), "{at}");
            assert!(
                text.contains(
                    "3 states generated, 3 distinct states found, 2 states left on queue"
                ),
                "{at}"
            );
            let printed = text.lines().any(|line| line == "Fingerprint Stack Trace:");
            assert_eq!(printed, heading, "{at}");
        }
    }
}
