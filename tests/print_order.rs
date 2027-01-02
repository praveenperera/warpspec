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
StepRaise == P(<<"next", x>>) /\ x' = IF x = 1 THEN 1 \div 0 ELSE x + 1
Inv == P(<<"inv", x>>)
InvTwo == P(<<"inv", x>>) /\ x < 2
InvOne == P(<<"inv", x>>) /\ x # 1
InvRaise == P(<<"inv", x>>) /\ (x = 1 => <<1>>[x + 4] = 1)
Shown == [x |-> x, seen |-> P(<<"alias", x>>)]
Done == P("post") /\ TLCGet("diameter") > 0
Fails == P("post") /\ TLCGet("diameter") < 0
Live == <>[](x = 0)
LiveShown == <>[](P(<<"live", x>>))
LiveRaise == <>(<<1>>[x + 5] = 1)
====
"#;

/// One check, with the flags `check` and `warpspec tlc` name it by
struct Case {
    init: &'static str,
    next: &'static str,
    cfg: &'static str,
    check: &'static [&'static str],
    tlc: &'static [&'static str],
    /// The exits of `check` and of `warpspec tlc`
    exits: (i32, i32),
}

const PLAIN: Case = Case {
    init: "Init",
    next: "Step",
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
        "CONSTANT C <- Named\nCHECK_DEADLOCK FALSE\nINIT {}\nNEXT {}\n{}\n",
        case.init, case.next, case.cfg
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

/// TLC evaluates a step that raised again, to say where, after everything else it prints
#[test]
fn an_error_in_a_step_prints_its_second_evaluation_last() {
    let raising = Case {
        next: "StepRaise",
        cfg: "PROPERTY LiveShown\nALIAS Shown",
        exits: (255, 255),
        ..PLAIN
    };
    assert_order(
        &raising,
        &[
            "constant", "assume", "init", "next 0", "live 0", "next 1", //
            "init", "alias 0", "next 0", "alias 1", "live 1", "next 1",
        ],
    );
    let invariant = Case {
        cfg: "INVARIANT InvRaise\nALIAS Shown",
        exits: (76, 76),
        ..PLAIN
    };
    assert_order(
        &invariant,
        &[
            "constant", "assume", "init", "inv 0", "next 0", "inv 1", //
            "alias 0", "next 0", "alias 1", "next 0",
        ],
    );
}

/// Without `ALIAS`, `check --continue` and `warpspec tlc -continue` print the same sequence
/// even though `check` reports each kind of failure once and TLC's tool reports each occurrence.
/// When `ALIAS` is set, `warpspec tlc -continue` matches TLC by evaluating `ALIAS` on every
/// continued error trace, whereas `check --continue` skips re-evaluating `ALIAS` on the final
/// repeated error summary.
#[test]
fn a_continued_error_prints_its_second_evaluation_before_it_is_repeated() {
    let case = Case {
        next: "StepRaise",
        cfg: "INVARIANT InvOne\nPOSTCONDITION Done",
        exits: (255, 255),
        ..CONTINUED
    };
    assert_order(
        &case,
        &[
            "constant", "assume", "init", "inv 0", "next 0", "inv 1", //
            "next 0", "next 1", "init", "next 0", "next 1", "init", "next 0",
        ],
    );

    let with_alias = Case {
        next: "StepRaise",
        cfg: "INVARIANT InvOne\nALIAS Shown\nPOSTCONDITION Done",
        exits: (255, 255),
        ..CONTINUED
    };
    let dir = tempfile::tempdir().expect("a temporary directory");
    let files = files(dir.path(), &with_alias);
    let path = |p: &Path| p.to_str().expect("a UTF-8 path").to_owned();
    let (spec, cfg, user) = (path(&files.spec), path(&files.cfg), path(&files.user));

    // TLC 2026.11.28 with `-continue -tool`: evaluates `ALIAS` on each continued error trace
    let tlc_want = [
        "constant", "assume", "init", "inv 0", "next 0", "inv 1", //
        "alias 0", "next 0", "alias 1", "next 1", //
        "init", "alias 0", "next 0", "alias 1", "next 1", //
        "init", "alias 0", "next 0", "alias 1",
    ];
    let tlc_args = [
        "tlc",
        "-workers",
        "1",
        "-config",
        &cfg,
        "-continue",
        "-tool",
    ];
    let framed = run(&[&tlc_args[..], &[&spec]].concat());
    assert_eq!(framed.status.code(), Some(255), "{}", stdout(&framed));
    assert_eq!(
        printed(&stdout(&framed)),
        tlc_want,
        "tlc: {}",
        stdout(&framed)
    );
    let filed = run(&[&tlc_args[..], &["-userFile", &user, &spec]].concat());
    assert_eq!(filed.status.code(), Some(255), "{}", stdout(&filed));
    assert_eq!(printed(&stdout(&filed)), [""; 0], "{}", stdout(&filed));
    let user_text = std::fs::read_to_string(&files.user).expect("the user file");
    assert_eq!(printed(&user_text), tlc_want, "-userFile");

    // `check --continue` reports each failure kind once without re-running `ALIAS` on the repeat
    let check_want = [
        "constant", "assume", "init", "inv 0", "next 0", "inv 1", //
        "alias 0", "next 0", "alias 1", "next 1", //
        "init", "alias 0", "next 0", "alias 1", "next 1", //
        "init", "next 0",
    ];
    let check_args = [
        "check",
        &spec,
        &cfg,
        "--cpu",
        "--threads",
        "1",
        "--continue",
    ];
    let text = run(&check_args);
    assert_eq!(text.status.code(), Some(255), "{}", stdout(&text));
    assert_eq!(
        printed(&stdout(&text)),
        check_want,
        "check: {}",
        stdout(&text)
    );
    let out = run(&[&check_args[..], &["--json"]].concat());
    let report = json(&out);
    assert_eq!(out.status.code(), Some(255), "{report}");
    assert_eq!(listed(&report["prints"]), check_want, "check --json");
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

/// A simulation records no state for an Init that leaves a variable unset, so its message
/// stands alone, and it still answers with TLC's exit
#[test]
fn a_simulation_answers_when_init_leaves_a_variable_unset() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let [spec, cfg] = ["Unset.tla", "Unset.cfg"].map(|name| {
        let path = dir.path().join(name);
        path.to_str().expect("a UTF-8 path").to_owned()
    });
    let module = "---- MODULE Unset ----\nEXTENDS Naturals, TLC\nVARIABLES x, y\n\
                  Init == PrintT(<<\"@\", \"init\">>) /\\ x = 0\n\
                  Next == x' = x /\\ y' = y\n====\n";
    std::fs::write(&spec, module).expect("write the spec");
    std::fs::write(&cfg, "INIT Init\nNEXT Next\n").expect("write the cfg");
    let check = ["check", &spec, &cfg, "--cpu", "--threads", "1"];
    let check = [&check[..], &["--simulate", "--num-traces", "1"]].concat();
    let out = run(&[&check[..], &["--json"]].concat());
    let report = json(&out);
    assert_eq!(out.status.code(), Some(255), "{report}");
    assert_eq!(report["result"], "error", "{report}");
    assert_eq!(report["error"]["kind"], "init_evaluation", "{report}");
    assert_eq!(listed(&report["prints"]), ["init"], "{report}");
    let said = "State is not completely specified by the initial predicate.\n";
    let out = run(&check);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(255), "{text}");
    assert_eq!(printed(&text), ["init"], "{text}");
    assert!(text.contains(&format!("Error: {said}")), "{text}");
    let out = run(&["tlc", "-tool", "-simulate", "num=1", "-config", &cfg, &spec]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(255), "{text}");
    assert_eq!(printed(&text), ["init"], "{text}");
    let frame = format!("@!@!@STARTMSG 2106:1 @!@!@\n{said}@!@!@ENDMSG 2106 @!@!@\n");
    assert!(text.contains(&frame), "{text}");
}

/// A step the search takes once and TLC cannot take again as it prints the trace, since the
/// step reads a register it wrote
struct Unrebuilt {
    step: &'static str,
    /// What the JSON report calls it
    rebuild: &'static str,
    /// Whether TLC's worker rebuilds the step where its printer could not, and so goes on to
    /// the POSTCONDITION
    checked: bool,
}

const UNREBUILT: [Unrebuilt; 2] = [
    Unrebuilt {
        step: "TLCGet(1) = 0 /\\ TLCSet(1, 1)",
        rebuild: "null_successor",
        checked: false,
    },
    Unrebuilt {
        step: "TLCSet(1, TLCGet(1) + 1) /\\ TLCGet(1) # 2",
        rebuild: "recovered_null",
        checked: true,
    },
];

impl Unrebuilt {
    /// The spec and a cfg that shows its states by `shown`
    fn files(&self, dir: &Path, shown: &str) -> [String; 2] {
        let module = format!(
            "---- MODULE Unrebuilt ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
             ASSUME TLCSet(1, 0)\nInit == x = 0\nNext == x = 0 /\\ {} /\\ x' = 1\n\
             Inv == x = 0\nShown == [shown |-> x]\nKey == x\n\
             Done == PrintT(<<\"@\", \"post\">>) /\\ TLCGet(\"diameter\") > 0\n====\n",
            self.step
        );
        let cfg = format!(
            "INIT Init\nNEXT Next\nINVARIANT Inv\n{shown}\nPOSTCONDITION Done\n\
             CHECK_DEADLOCK FALSE\n"
        );
        [("Unrebuilt.tla", module), ("Unrebuilt.cfg", cfg)].map(|(name, text)| {
            let path = dir.join(name);
            std::fs::write(&path, text).expect("write the spec");
            path.to_str().expect("a UTF-8 path").to_owned()
        })
    }

    fn prints(&self) -> Vec<&'static str> {
        if self.checked { vec!["post"] } else { vec![] }
    }

    /// Checks that `tlc -tool` shows the first state as `state` and then the lost step
    fn assert_framed(&self, args: &[&str], state: &str) {
        let out = run(&[&["tlc", "-tool", "-workers", "1"], args].concat());
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(12), "{}: {text}", self.rebuild);
        let shown = format!(
            "@!@!@STARTMSG 2217:4 @!@!@\n1: <Initial predicate>\n{state}\n\
             @!@!@ENDMSG 2217 @!@!@\n@!@!@STARTMSG 1000:1 @!@!@\n\
             TLC could not recover the next state.\n@!@!@ENDMSG 1000 @!@!@\n"
        );
        assert!(text.contains(&shown), "{}: {text}", self.rebuild);
        assert_eq!(text.matches("STARTMSG 2217:").count(), 1, "{text}");
        assert_eq!(printed(&text), self.prints(), "{text}");
    }
}

/// TLC prints the states before a step it cannot take again, each as its ALIAS. The JSON
/// trace also keeps the state the search found, which has no ALIAS
#[test]
fn an_alias_shows_only_the_states_tlc_could_rebuild() {
    for case in UNREBUILT {
        let rebuild = case.rebuild;
        let dir = tempfile::tempdir().expect("a temporary directory");
        let [spec, cfg] = &case.files(dir.path(), "ALIAS Shown");
        let args = ["check", spec, cfg, "--cpu", "--threads", "1"];
        let found = serde_json::json!([
            {
                "action":"Initial predicate", "state":1,
                "vars":{"shown":0}, "tla":{"shown":"0"},
                "unaliased":{"vars":{"x":0}, "tla":{"x":"0"}},
            },
            {"action":"Next", "state":2, "vars":{"x":1}, "tla":{"x":"1"}},
        ]);
        for (flags, trace) in [
            (&["--json"][..], found),
            (&["--json", "--no-trace"], serde_json::Value::Null),
        ] {
            let out = run(&[&args[..], flags].concat());
            let report = json(&out);
            assert_eq!(out.status.code(), Some(12), "{rebuild}: {report}");
            assert_eq!(report["result"], "violation", "{report}");
            assert_eq!(report["violation"]["property"], "Inv", "{report}");
            assert_eq!(report["trace_rebuild"], rebuild, "{report}");
            assert_eq!(report["trace"], trace, "{rebuild} {flags:?}: {report}");
            assert_eq!(harness::closing(&report)["distinct"], 2, "{report}");
            assert_eq!(listed(&report["prints"]), case.prints(), "{report}");
        }
        let out = run(&args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(12), "{rebuild}: {text}");
        let shown = "Error: Invariant Inv is violated.\n\
                     Error: The behavior up to this point is:\n\
                     State 1: <Initial predicate>\nshown = 0\n\n\
                     Error: TLC could not recover the next state.\n";
        assert!(text.contains(shown), "{rebuild}: {text}");
        assert!(!text.contains("State 2"), "{rebuild}: {text}");
        assert_eq!(printed(&text), case.prints(), "{text}");
        case.assert_framed(&["-config", cfg, spec], "shown = 0\n");
    }
}

/// `-view` prints the VIEW of the same states
#[test]
fn a_view_shows_only_the_states_tlc_could_rebuild() {
    for case in UNREBUILT {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let [spec, cfg] = &case.files(dir.path(), "VIEW Key");
        case.assert_framed(&["-view", "-config", cfg, spec], "0");
    }
}

/// Under `-continue`, a raising invariant repeats the error trace four times, and each copy
/// evaluates and prints its ALIAS as TLC does on stdout and in `-userFile`
#[test]
fn tlc_continue_repeats_alias_prints_on_raising_invariant() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let spec = dir.path().join("Br.tla");
    let cfg = dir.path().join("Br.cfg");
    let user = dir.path().join("user.txt");
    std::fs::write(
        &spec,
        "---- MODULE Br ----\nEXTENDS Naturals, TLC\nVARIABLE x, y\n\
         P(v) == PrintT(<<\"@\", v>>)\n\
         Init == x = 0 /\\ y = 0\n\
         Next == x < 3 /\\ x' = x + 1 /\\ y' \\in 0..1\n\
         Inv == x < 2 \\/ <<1>>[x] = 1\n\
         Shown == [x |-> x, seen |-> P(x)]\n====\n",
    )
    .expect("write spec");
    std::fs::write(
        &cfg,
        "CHECK_DEADLOCK FALSE\nINIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Shown\n",
    )
    .expect("write cfg");
    let [spec, cfg, user_arg] = [&spec, &cfg, &user].map(|p| p.to_str().expect("UTF-8 path"));
    let expected = ["0", "1", "2", "0", "1", "2", "0", "1", "2", "0", "1", "2"];

    let plain = run(&["tlc", "-continue", "-workers", "1", "-config", cfg, spec]);
    let text = stdout(&plain);
    assert_eq!(plain.status.code(), Some(75), "{text}");
    assert_eq!(printed(&text), expected, "stdout: {text}");

    let logged = run(&[
        "tlc",
        "-continue",
        "-workers",
        "1",
        "-userFile",
        user_arg,
        "-config",
        cfg,
        spec,
    ]);
    let logged_stdout = stdout(&logged);
    assert_eq!(logged.status.code(), Some(75), "{logged_stdout}");
    assert_eq!(
        printed(&logged_stdout),
        Vec::<String>::new(),
        "{logged_stdout}"
    );
    let user_text = std::fs::read_to_string(&user).expect("read -userFile");
    assert_eq!(printed(&user_text), expected, "-userFile: {user_text}");
}
