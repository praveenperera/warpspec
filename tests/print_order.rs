//! What a spec prints comes out in one order whoever reports it: `check --json`, `check`,
//! `warpspec tlc` and its `-userFile`. Each expected sequence is what TLC 2026.11.28 printed
//! for the same spec and cfg on one worker

#[path = "support/harness.rs"]
mod harness;

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use harness::{json, run, stdout};

/// Every stage prints a line that starts with `<<"@"` and names the stage
const SPEC: &str = r#"---- MODULE Order ----
EXTENDS Naturals, Sequences, TLC
CONSTANT C
VARIABLE x
P(at) == PrintT(<<"@", at>>)
Named == IF P("constant") THEN 1 ELSE 2
ASSUME P("assume")
Init == P("init") /\ x = 0
InitRaise == P("init") /\ x = <<1>>[4]
Step == x < 2 /\ P(<<"next", x>>) /\ x' = x + 1
Inv == P(<<"inv", x>>)
InvTwo == P(<<"inv", x>>) /\ x < 2
InvOne == P(<<"inv", x>>) /\ x # 1
InvRaise == P(<<"inv", x>>) /\ (x = 1 => <<1>>[x + 4] = 1)
Shown == [x |-> x, seen |-> P(<<"alias", x>>)]
Done == P("post") /\ TLCGet("diameter") > 0
Fails == P("post") /\ TLCGet("diameter") < 0
Live == <>[](x = 0)
LiveRaise == <>(<<1>>[x + 5] = 1)
====
"#;

/// One check, with the flags `check` and `warpspec tlc` name it by
struct Case {
    init: &'static str,
    cfg: &'static str,
    check: &'static [&'static str],
    tlc: &'static [&'static str],
    /// The exits of `check` and of `warpspec tlc`
    exits: (i32, i32),
}

const PLAIN: Case = Case {
    init: "Init",
    cfg: "",
    check: &[],
    tlc: &[],
    exits: (0, 0),
};

const CONTINUED: Case = Case {
    check: &["--continue"],
    tlc: &["-continue"],
    exits: (12, 0),
    ..PLAIN
};

const DEEPENED: Case = Case {
    check: &["--dfid", "5"],
    tlc: &["-dfid", "5"],
    ..PLAIN
};

/// The lines the spec printed, by the stage each names
fn printed(text: &str) -> Vec<String> {
    let stage = |line: &str| {
        let line = line.strip_prefix("<<\"@\", ")?.strip_suffix(">>")?;
        Some(line.replace(['"', '<', '>', ','], ""))
    };
    text.lines().filter_map(stage).collect()
}

/// The lines among a JSON report's prints
fn listed(prints: &serde_json::Value) -> Vec<String> {
    let lines = prints.as_array().expect("a list of prints").iter();
    let text = lines.fold(String::new(), |mut text, line| {
        writeln!(text, "{}", line.as_str().expect("a printed line")).expect("a string");
        text
    });
    printed(&text)
}

struct Files {
    spec: PathBuf,
    cfg: PathBuf,
    user: PathBuf,
}

fn files(dir: &Path, case: &Case) -> Files {
    let at = |name: &str| dir.join(name);
    let files = Files {
        spec: at("Order.tla"),
        cfg: at("Order.cfg"),
        user: at("user.txt"),
    };
    let cfg = format!(
        "CONSTANT C <- Named\nCHECK_DEADLOCK FALSE\nINIT {}\nNEXT Step\n{}\n",
        case.init, case.cfg
    );
    std::fs::write(&files.spec, SPEC).expect("write the spec");
    std::fs::write(&files.cfg, cfg).expect("write the cfg");
    files
}

/// What each renderer printed, all of which must agree, and the JSON report
fn sequence(case: &Case) -> (Vec<String>, serde_json::Value) {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let files = files(dir.path(), case);
    let path = |p: &Path| p.to_str().expect("a UTF-8 path").to_owned();
    let (spec, cfg, user) = (path(&files.spec), path(&files.cfg), path(&files.user));
    let args = [
        &["check", &spec, &cfg, "--cpu", "--threads", "1"],
        case.check,
    ]
    .concat();
    let text = run(&args);
    let out = run(&[&args[..], &["--json"]].concat());
    let report = json(&out);
    let want = listed(&report["prints"]);
    let (check, tool) = case.exits;
    assert_eq!(out.status.code(), Some(check), "{report}");
    assert_eq!(text.status.code(), Some(check), "{}", stdout(&text));
    assert_eq!(printed(&stdout(&text)), want, "check: {}", stdout(&text));
    let args = [
        &["tlc", "-workers", "1", "-config", &cfg],
        case.tlc,
        &["-tool"],
    ]
    .concat();
    let framed = run(&[&args[..], &[&spec]].concat());
    assert_eq!(framed.status.code(), Some(tool), "{}", stdout(&framed));
    assert_eq!(printed(&stdout(&framed)), want, "tlc: {}", stdout(&framed));
    let filed = run(&[&args[..], &["-userFile", &user, &spec]].concat());
    assert_eq!(filed.status.code(), Some(tool), "{}", stdout(&filed));
    assert_eq!(printed(&stdout(&filed)), [""; 0], "{}", stdout(&filed));
    let user = std::fs::read_to_string(&files.user).expect("the user file");
    assert_eq!(printed(&user), want, "-userFile");
    (want, report)
}

fn assert_order(case: &Case, tlc: &[&str]) -> serde_json::Value {
    let (prints, report) = sequence(case);
    assert_eq!(prints, tlc, "{} {:?}", case.cfg, case.check);
    report
}

#[test]
fn a_passing_check_prints_each_stage_as_tlc_does() {
    let case = Case {
        cfg: "INVARIANT Inv\nPOSTCONDITION Done",
        ..PLAIN
    };
    let report = assert_order(
        &case,
        &[
            "constant", "assume", "init", "inv 0", "next 0", "inv 1", "next 1", "inv 2", "post",
        ],
    );
    assert_eq!(listed(&report["postcondition"]["printed"]), ["post"]);
}

#[test]
fn a_false_postcondition_prints_after_the_search() {
    let case = Case {
        cfg: "POSTCONDITION Fails",
        exits: (10, 10),
        ..PLAIN
    };
    let report = assert_order(
        &case,
        &["constant", "assume", "init", "next 0", "next 1", "post"],
    );
    assert_eq!(listed(&report["postcondition"]["printed"]), ["post"]);
}

#[test]
fn a_counterexample_prints_its_recovery_before_the_checks() {
    let case = Case {
        cfg: "INVARIANT InvTwo\nALIAS Shown\nPOSTCONDITION Done",
        exits: (12, 12),
        ..PLAIN
    };
    assert_order(
        &case,
        &[
            "constant", "assume", "init", "inv 0", "next 0", "inv 1", "next 1", "inv 2", //
            "init", "alias 0", "next 0", "alias 1", "next 1", "alias 2", //
            "init", "next 0", "next 1", "alias 0", "alias 1", "alias 2", "post",
        ],
    );
}

#[test]
fn a_lasso_prints_its_recovery_before_the_checks() {
    let case = Case {
        cfg: "PROPERTY Live\nALIAS Shown\nPOSTCONDITION Done",
        exits: (13, 13),
        ..PLAIN
    };
    assert_order(
        &case,
        &[
            "constant", "assume", "init", "next 0", "next 1", //
            "init", "next 0", "next 1", "alias 0", "alias 1", "alias 2", "post",
        ],
    );
}

#[test]
fn an_error_in_init_prints_the_second_pass_once() {
    let case = Case {
        init: "InitRaise",
        exits: (75, 75),
        ..PLAIN
    };
    assert_order(&case, &["constant", "assume", "init", "init"]);
}

/// `check --continue` finalizes nothing the cfg does not name, so it has no display schedule
/// to place Init's error by, and must still answer
#[test]
fn an_error_in_init_under_continue_prints_as_without_it() {
    let case = Case {
        init: "InitRaise",
        exits: (75, 75),
        ..CONTINUED
    };
    assert_order(&case, &["constant", "assume", "init", "init"]);
}

#[test]
fn a_continued_failure_prints_its_recovery_where_it_was_met() {
    let recovery = |alias: &'static str, prints: &[&str]| {
        let case = Case {
            cfg: alias,
            ..CONTINUED
        };
        assert_order(&case, prints);
    };
    recovery(
        "INVARIANT InvOne\nPOSTCONDITION Done",
        &[
            "constant", "assume", "init", "inv 0", "next 0", "inv 1", "next 0", "next 1", "inv 2",
            "post",
        ],
    );
    recovery(
        "INVARIANT InvOne\nALIAS Shown\nPOSTCONDITION Done",
        &[
            "constant", "assume", "init", "inv 0", "next 0", "inv 1", "alias 0", "next 0",
            "alias 1", "next 1", "inv 2", "post",
        ],
    );
}

#[test]
fn iterative_deepening_prints_each_pass() {
    let deepened = |cfg, exit, prints: &[&str]| {
        let case = Case {
            cfg,
            exits: (exit, exit),
            ..DEEPENED
        };
        assert_order(&case, prints);
    };
    let first = [
        "constant", "assume", "init", "inv 0", "next 0", "inv 1", "next 0", "next 1", "inv 2",
    ];
    deepened(
        "INVARIANT InvTwo\nALIAS Shown\nPOSTCONDITION Done",
        12,
        &first,
    );
    deepened(
        "INVARIANT Inv\nPOSTCONDITION Done",
        0,
        &[&first[..], &["next 0", "next 1"]].concat(),
    );
}

/// An error on an initial state shows the state in its message, as TLC's does, since the
/// trace lists no row for it
#[test]
fn a_temporal_error_on_an_initial_state_shows_the_state() {
    let case = Case {
        cfg: "PROPERTY LiveRaise",
        ..PLAIN
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let files = files(dir.path(), &case);
    let [spec, cfg] = [&files.spec, &files.cfg].map(|p| p.to_str().expect("a UTF-8 path"));
    let raised = "Attempted to access index 5 of tuple\n<<1>>\nwhich is out of bounds.\n\
                  While working on the initial state:\nx = 0\n";
    let out = run(&["tlc", "-tool", "-workers", "1", "-config", cfg, spec]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(255), "{text}");
    let frame = format!("@!@!@STARTMSG 2102:1 @!@!@\n{raised}\n@!@!@ENDMSG 2102 @!@!@\n");
    assert!(text.contains(&frame), "{text}");
    let out = run(&["check", spec, cfg, "--cpu", "--threads", "1"]);
    assert_eq!(out.status.code(), Some(255), "{}", stdout(&out));
    assert!(stdout(&out).contains(raised), "{}", stdout(&out));
}
