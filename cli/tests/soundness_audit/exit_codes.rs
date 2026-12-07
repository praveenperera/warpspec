//! TLC's exit code for an error depends on who raised it and how TLC searched. A breadth-first
//! check exits 255 for a standard module's operator (`\div` by zero), 75 for TLC's core
//! evaluator (a function applied outside its domain) and 14 for a false `Assert`, wherever in
//! an action, a CONSTRAINT, an ACTION_CONSTRAINT or a `[][A]_v` property it happens.
//! Simulation and `-dfid` exit 255 for any error computing a successor and 13 for any error in
//! a `[][A]_v` property, and simulation 255 for an error computing the initial states. warpspec
//! once exited 75 for all of them. Each case's codes are TLC 2026.11.28's (rev 40a7882), run
//! with one worker, `-simulate num=1 -depth 5` and `-dfid 3`

use tempfile::tempdir;

use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, write_spec};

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

const CASES: [Case; 13] = [
    Case {
        site: Site::Next,
        raise: Raise::Module,
        tlc: [255, 255, 255],
    },
    Case {
        site: Site::Next,
        raise: Raise::Core,
        tlc: [75, 255, 255],
    },
    Case {
        site: Site::Next,
        raise: Raise::Assert,
        tlc: [14, 255, 255],
    },
    Case {
        site: Site::Constraint,
        raise: Raise::Module,
        tlc: [255, 255, 255],
    },
    Case {
        site: Site::Constraint,
        raise: Raise::Core,
        tlc: [75, 255, 255],
    },
    Case {
        site: Site::Constraint,
        raise: Raise::Assert,
        tlc: [14, 255, 255],
    },
    Case {
        site: Site::ActionConstraint,
        raise: Raise::Module,
        tlc: [255, 255, 255],
    },
    Case {
        site: Site::ActionConstraint,
        raise: Raise::Core,
        tlc: [75, 255, 255],
    },
    Case {
        site: Site::ActionProperty,
        raise: Raise::Module,
        tlc: [255, 13, 13],
    },
    Case {
        site: Site::ActionProperty,
        raise: Raise::Core,
        tlc: [75, 13, 13],
    },
    Case {
        site: Site::ActionProperty,
        raise: Raise::Assert,
        tlc: [14, 13, 13],
    },
    Case {
        site: Site::InitConstraint { at: 0 },
        raise: Raise::Module,
        tlc: [75, 255, 75],
    },
    Case {
        site: Site::InitConstraint { at: 1 },
        raise: Raise::Module,
        tlc: [75, 255, 75],
    },
];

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
    // a `[][A]_v` PROPERTY is checked with the liveness pass's graph, which `--compact` and
    // `--dfid` do not keep, so they refuse it rather than answer
    if matches!(case.site, Site::ActionProperty) && mode != Mode::Bfs && mode != Mode::Simulate {
        assert_eq!(out.status.code(), Some(1), "{what}: {v}");
        assert_eq!(v["result"], "stopped", "{what}: {v}");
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

/// Each case's exit code in every search mode, on both CPU backends
#[test]
fn errors_exit_with_tlc_s_code_for_their_raiser_and_mode() {
    for b in BACKENDS {
        for case in &CASES {
            for mode in [Mode::Bfs, Mode::Simulate, Mode::Dfid] {
                check(case, b, mode);
            }
        }
    }
}

/// A successor's errors exit with the same codes whichever store holds the visited states
#[test]
fn successor_errors_exit_alike_in_every_storage_mode() {
    for b in BACKENDS {
        for case in CASES
            .iter()
            .filter(|c| !matches!(c.site, Site::InitConstraint { .. }))
        {
            for mode in [Mode::Compact, Mode::Spill] {
                check(case, b, mode);
            }
        }
    }
}
