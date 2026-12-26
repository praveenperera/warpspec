//! TLC's exit code for an error depends on who raised it and how TLC searched. A breadth-first
//! check exits 255 for a standard module's operator (`\div` by zero), 75 for TLC's core
//! evaluator (a function applied outside its domain) and 14 for a false `Assert`, wherever in
//! an action, a CONSTRAINT, an ACTION_CONSTRAINT or a `[][A]_v` property it happens.
//! Simulation and `-dfid` exit 255 for any error computing a successor and 13 for any error in
//! a `[][A]_v` property, and simulation 255 for an error computing the initial states. warpspec
//! once exited 75 for all of them. Each case's codes were verified against TLC rev faafd17
//! with one worker, `-simulate num=1 -depth 5 -seed 1` and `-dfid 3`

use tempfile::tempdir;

use crate::harness::{AUTO_COLD, SelectCpu, json, run, stdout, tier0};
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
    // The compiled runners cannot replay a failure partway through Init, preserve the
    // simulator's property events, or finish a DFID action vector after a constraint raises.
    // Automatic selection must still produce the probed TLC result in each of those cases.
    let interpreter_only = match mode {
        Mode::Bfs => matches!(case.site, Site::InitConstraint { .. }),
        Mode::Compact | Mode::Spill => false,
        Mode::Simulate => matches!(
            case.site,
            Site::ActionProperty | Site::InitConstraint { .. }
        ),
        Mode::Dfid => matches!(
            case.site,
            Site::Constraint | Site::ActionConstraint | Site::InitConstraint { .. }
        ),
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
