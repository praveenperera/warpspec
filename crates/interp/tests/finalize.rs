//! TLC's finalizers through the typed run: the ALIAS on the printed trace as recovery walks
//! it, the ALIAS again on the counterexample a POSTCONDITION reads, and the POSTCONDITIONs.
//! Each expectation is TLC's own output for the same spec and cfg (tla2tools.jar, one worker)

use std::path::PathBuf;

use warpspec_abi::RaisedKind;
use warpspec_abi::finalization::{CheckKind, Disposition, OutputEvent, ResolutionFailure};
use warpspec_interp::{
    CheckError, FinalReport, InitTotals, InvariantErrorAt, Limits, Options, PostconditionHeld,
    PostconditionOutcome, Postconditions, Recorded, RunConfig, StartupOutcome, Stop, Verdict,
    startup,
};
use warpspec_value::{ArithmeticFault, TlcError};

/// A directory of its own for the spec, removed when the test ends
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The module `name` with `body` after its one variable `x`, checked under `cfg` through the
/// typed run, recorded, to its final report
fn check(name: &str, body: &str, cfg: &str) -> Result<FinalReport, Stop> {
    check_on(name, body, cfg, 1)
}

/// [`check`] on `workers` of TLC's workers
fn check_on(name: &str, body: &str, cfg: &str, workers: u32) -> Result<FinalReport, Stop> {
    let dir = std::env::temp_dir().join(format!(
        "warpspec_interp_finalize_{}_{name}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("a spec directory");
    let dir = Dir(dir);
    let (spec, conf) = (
        dir.0.join(format!("{name}.tla")),
        dir.0.join(format!("{name}.cfg")),
    );
    let text = format!(
        "---- MODULE {name} ----\nEXTENDS TLC, TLCExt, Integers, Sequences, FiniteSets\n\
         VARIABLE x\n{body}\n====\n"
    );
    std::fs::write(&spec, text).expect("write the spec");
    std::fs::write(&conf, cfg).expect("write the cfg");
    startup(
        &spec,
        &conf,
        RunConfig {
            grant: Recorded::default(),
            limits: Limits::default(),
            options: Options {
                workers,
                ..Options::default()
            },
        },
        |outcome| match outcome {
            StartupOutcome::Ready(run) => {
                let (searched, exit) = run.search()?;
                searched.finish(exit)
            }
            StartupOutcome::Settled(s) => panic!("startup settled the check: {:?}", s.verdict),
        },
    )
}

/// The ALIAS rows' text, one per state
fn rows(r: &FinalReport) -> Vec<&str> {
    r.finalized
        .alias
        .as_ref()
        .expect("an ALIAS on a printed trace")
        .rows
        .iter()
        .map(|row| row.shown.text.as_str())
        .collect()
}

/// Each print as TLC writes it on one line: the search's, then the finalizers'
fn prints(r: &FinalReport) -> Vec<String> {
    let finalized = r
        .finalized
        .transcript
        .events()
        .iter()
        .filter_map(|e| match e {
            OutputEvent::Print(p) => Some(p),
            OutputEvent::Header
            | OutputEvent::Behavior
            | OutputEvent::Row
            | OutputEvent::Interrupted
            | OutputEvent::Checking
            | OutputEvent::Checked => None,
        });
    r.report
        .prints
        .iter()
        .chain(finalized)
        .map(|p| p.join("  "))
        .collect()
}

/// The finalizers' transcript, a print as `P:` and its line, a row as `Row`
fn transcript(r: &FinalReport) -> Vec<String> {
    r.finalized
        .transcript
        .events()
        .iter()
        .map(|e| match e {
            OutputEvent::Print(p) => format!("P:{}", p.join("  ")),
            OutputEvent::Header => "Header".into(),
            OutputEvent::Behavior => "Behavior".into(),
            OutputEvent::Row => "Row".into(),
            OutputEvent::Interrupted => "Interrupted".into(),
            OutputEvent::Checking => "Checking".into(),
            OutputEvent::Checked => "Checked".into(),
        })
        .collect()
}

/// Each POSTCONDITION TLC evaluated, by name, with what it came to
fn ran(r: &FinalReport) -> Vec<(&str, &PostconditionHeld)> {
    match &r.finalized.postconditions {
        Postconditions::Ran { outcomes, .. } => outcomes
            .iter()
            .map(|o| (o.name.as_str(), &o.held))
            .collect(),
        other => panic!("no POSTCONDITION ran: {other:?}"),
    }
}

/// Why the interpreter refused `name`, the last POSTCONDITION it evaluated, which leaves the
/// check with no answer
fn refused<'a>(p: &'a Postconditions, name: &str) -> &'a str {
    match p {
        Postconditions::Ran { outcomes } => match outcomes.last() {
            Some(PostconditionOutcome {
                name: n,
                held: PostconditionHeld::Refused(why),
                ..
            }) if n == name => why,
            other => panic!("expected {name} refused, got {other:?}"),
        },
        other => panic!("no POSTCONDITION ran: {other:?}"),
    }
}

fn held<'a>(names: &[&'a str]) -> Vec<(&'a str, &'static PostconditionHeld)> {
    names
        .iter()
        .map(|n| (*n, &PostconditionHeld::True))
        .collect()
}

const INV_ALIAS_POST: &str =
    "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Show\nPOSTCONDITION Post\n";

#[test]
fn the_display_alias_reads_the_registers_recovery_left_at_each_state() {
    let r = check(
        "Repeated",
        "Init == x = 0\nNext == x' = x + 1 /\\ TLCSet(1, x')\nInv == x < 2\n\
         Show == [n |-> x, r |-> TLCGet(1)]\nPost == PrintT(ToTrace(CounterExample))",
        INV_ALIAS_POST,
    )
    .expect("a report");
    assert_eq!(
        r.report.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!((r.report.stats.generated, r.report.stats.distinct), (3, 3));
    // the search left register 1 at 2; recovery writes 1 then 2 as it walks the trace
    assert_eq!(
        rows(&r),
        [
            "/\\ n = 0\n/\\ r = 2",
            "/\\ n = 1\n/\\ r = 1",
            "/\\ n = 2\n/\\ r = 2"
        ]
    );
    // the counterexample's ALIAS reads the registers the worker's walk left
    assert_eq!(
        prints(&r),
        ["<<[n |-> 0, r |-> 2], [n |-> 1, r |-> 2], [n |-> 2, r |-> 2]>>"]
    );
    assert_eq!(ran(&r), held(&["Post"]));
}

#[test]
fn the_display_alias_reads_each_states_level_and_trace() {
    let r = check(
        "Alias",
        "Init == x = 0\nInc == x' = x + 1\nNext == Inc\nInv == x < 2\n\
         Show == [n |-> x, nxt |-> x', lvl |-> TLCGet(\"level\"), p |-> TLCGet(\"level\")', \
         t |-> Trace]",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Show\n",
    )
    .expect("a report");
    assert_eq!(
        rows(&r),
        [
            "/\\ n = 0\n/\\ nxt = 1\n/\\ lvl = 1\n/\\ p = 2\n/\\ t = <<[x |-> 0]>>",
            "/\\ n = 1\n/\\ nxt = 2\n/\\ lvl = 2\n/\\ p = 3\n/\\ t = <<[x |-> 0], [x |-> 1]>>",
            // the last state is its own successor
            "/\\ n = 2\n/\\ nxt = 2\n/\\ lvl = 3\n/\\ p = 3\n\
             /\\ t = <<[x |-> 0], [x |-> 1], [x |-> 2]>>",
        ]
    );
    assert_eq!(r.finalized.postconditions, Postconditions::None);
}

#[test]
fn a_lassos_last_state_steps_back_to_the_cycles_first() {
    let r = check(
        "Cycle",
        "Init == x = 0\nNext == x' = 1 - x\nLive == <>[] (x = 0) \\/ <>[] (x = 1)\n\
         Show == [n |-> x, m |-> x', l |-> TLCGet(\"level\"), p |-> TLCGet(\"level\")']",
        "INIT Init\nNEXT Next\nPROPERTY Live\nALIAS Show\n",
    )
    .expect("a report");
    assert!(matches!(
        &r.report.verdict,
        Verdict::LivenessViolated { property, lasso } if property == "Live" && lasso.stem == 0 && lasso.cycle == 2
    ));
    assert_eq!(
        rows(&r),
        [
            "/\\ n = 0\n/\\ m = 1\n/\\ l = 1\n/\\ p = 2",
            "/\\ n = 1\n/\\ m = 0\n/\\ l = 2\n/\\ p = 1"
        ]
    );
}

#[test]
fn a_postcondition_reads_the_final_registers_and_totals_at_level_zero() {
    let r = check(
        "State",
        "ASSUME TLCSet(1, 7) /\\ TLCSet(\"s:v\", 8)\nInit == x = 0\n\
         Next == IF x < 2 THEN x' = x + 1 /\\ TLCSet(1, x') /\\ TLCSet(\"s:v\", x) ELSE UNCHANGED x\n\
         Post == PrintT(<<TLCGet(1), TLCGet(\"s:v\"), TLCGet(\"distinct\"), TLCGet(\"generated\"), \
         TLCGet(\"diameter\"), TLCGet(\"queue\"), TLCGet(\"level\"), ToTrace(CounterExample)>>)",
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .expect("a report");
    assert_eq!(r.report.verdict, Verdict::Passed);
    assert_eq!(prints(&r), ["<<2, 1, 3, 4, 3, 0, 0, <<>>>>"]);
    assert_eq!(ran(&r), held(&["Post"]));
    assert_eq!(r.finalized.alias, None);
}

#[test]
fn an_initial_failures_counterexample_is_the_raw_state() {
    let r = check(
        "EarlyInv",
        "Init == x = 0\nNext == UNCHANGED x\nInv == x = 1\nShow == [n |-> x]\n\
         Post == PrintT(ToTrace(CounterExample))",
        INV_ALIAS_POST,
    )
    .expect("a report");
    assert_eq!(rows(&r), ["n = 0"]);
    assert_eq!(prints(&r), ["<<[x |-> 0]>>"]);
}

#[test]
fn the_witness_pass_evaluates_the_alias_again_after_the_display() {
    let r = check(
        "PrintAlias",
        "Init == x = 0\nNext == x' = x + 1\nInv == x < 1\nShow == [n |-> Print(\"A\", x)]\n\
         Post == PrintT(ToTrace(CounterExample))",
        INV_ALIAS_POST,
    )
    .expect("a report");
    assert_eq!(
        prints(&r),
        [
            "\"A\"  0",
            "\"A\"  1",
            "\"A\"  0",
            "\"A\"  1",
            "<<[n |-> 0], [n |-> 1]>>"
        ]
    );
    // TLC prints each state right after its ALIAS printed, then the worker's walk evaluates
    // the ALIAS again before the POSTCONDITION
    assert_eq!(
        transcript(&r),
        [
            "Header",
            "Behavior",
            "P:\"A\"  0",
            "Row",
            "P:\"A\"  1",
            "Row",
            "P:\"A\"  0",
            "P:\"A\"  1",
            "Checking",
            "P:<<[n |-> 0], [n |-> 1]>>",
            "Checked"
        ]
    );
    // and the run's own prints hold only the search's
    assert!(r.report.prints.is_empty());
    assert_eq!(rows(&r), ["n = 0", "n = 1"]);
}

#[test]
fn pick_successor_in_an_alias_holds_without_its_guard() {
    let r = check(
        "Pick",
        "Init == x = 0\nNext == x' = x + 1\nInv == x < 1\n\
         Show == [n |-> x, ok |-> PickSuccessor(PrintT(<<\"guard\", x, x'>>))]",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Show\n",
    )
    .expect("a report");
    assert_eq!(
        rows(&r),
        ["/\\ n = 0\n/\\ ok = TRUE", "/\\ n = 1\n/\\ ok = TRUE"]
    );
    assert!(prints(&r).is_empty(), "{:?}", prints(&r));
}

#[test]
fn a_false_postcondition_stops_the_chain() {
    let r = check(
        "PPost",
        "Init == x = 0\nNext == x' = 1\nInv == x = 0\n\
         Post == PrintT(<<\"post\", TLCGet(\"level\")>>) /\\ FALSE",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n",
    )
    .expect("a report");
    assert_eq!(prints(&r), ["<<\"post\", 0>>"]);
    // TLC names it by where its definition's right-hand side is written
    assert_eq!(
        r.finalized.postconditions,
        Postconditions::Ran {
            outcomes: vec![PostconditionOutcome {
                kind: CheckKind::Postcondition,
                name: "Post".into(),
                at: "line 7, col 9 to line 7, col 52 of module PPost".into(),
                held: PostconditionHeld::False,
            }],
        }
    );
}

#[test]
fn a_postcondition_that_raises_reports_tlcs_error() {
    let r = check(
        "EPost",
        "Init == x = 0\nNext == UNCHANGED x\nPost == PrintT(TLCGet(10))",
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .expect("a report");
    assert_eq!(
        ran(&r),
        [(
            "Post",
            &PostconditionHeld::Failed {
                message: CheckError::Raised(TlcError::Method("TLCGet(10) was undefined.".into())),
            }
        )]
    );
}

#[test]
fn a_constant_postcondition_is_refused_as_tlc_refuses_it() {
    let r = check(
        "BadPost",
        "Init == x = 0\nNext == UNCHANGED x\nPost == TRUE",
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .expect("a report");
    assert_eq!(
        r.finalized.postconditions,
        Postconditions::Unresolved {
            name: "Post".into(),
            failure: ResolutionFailure::Constant,
            disposition: Disposition::Exit255,
        }
    );
}

#[test]
fn registers_carry_from_one_postcondition_to_the_next() {
    let r = check(
        "PostChain",
        "Init == x = 0\nNext == UNCHANGED x\nPost == TLCSet(1, 22)\nSecond == PrintT(TLCGet(1))",
        "INIT Init\nNEXT Next\nPOSTCONDITION Post Second\n",
    )
    .expect("a report");
    assert_eq!(prints(&r), ["22"]);
    assert_eq!(ran(&r), held(&["Post", "Second"]));
}

/// `spec` with `cfg` from the command line's TLC specs, checked recorded on `workers` of
/// TLC's workers
fn tlc_spec(spec: &str, cfg: &str, workers: u32) -> Result<warpspec_interp::Report, Stop> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/specs/tlc");
    warpspec_interp::check_with(
        &dir.join(format!("{spec}.tla")),
        &dir.join(format!("{cfg}.cfg")),
        RunConfig {
            grant: Recorded::default(),
            limits: Limits::default(),
            options: Options {
                workers,
                ..Options::default()
            },
        },
    )
}

/// What PrintT printed, one value a line: the search's, then the finalizers'
fn printed(r: &warpspec_interp::Report) -> Vec<&str> {
    let finalized = r
        .finalized
        .iter()
        .flat_map(|f| f.transcript.events())
        .filter_map(|e| match e {
            OutputEvent::Print(p) => Some(p),
            OutputEvent::Header
            | OutputEvent::Behavior
            | OutputEvent::Row
            | OutputEvent::Interrupted
            | OutputEvent::Checking
            | OutputEvent::Checked => None,
        });
    r.prints
        .iter()
        .chain(finalized)
        .map(|p| p[0].as_str())
        .collect()
}

/// `TLCGet("all:named")` in a POSTCONDITION gives each named register a tuple of its value on
/// each of TLC's workers (TLC's output, tla2tools.jar)
#[test]
fn all_named_reads_each_workers_register_as_tlc_does() {
    // the ASSUMEs' writes, through a helper and an INSTANCE, land on every worker
    for (workers, named) in [
        (1, r#"("s:helper" :> <<17>> @@ "s:instance" :> <<2>>)"#),
        (
            2,
            r#"("s:helper" :> <<17, 17>> @@ "s:instance" :> <<2, 2>>)"#,
        ),
    ] {
        let r = tlc_spec("PostNamedHelper", "PostNamedHelper", workers).expect("a report");
        assert_eq!(r.verdict, Verdict::Passed, "{workers}");
        assert_eq!(printed(&r), [named], "{workers}");
    }
    // a register the search writes is TLC's on its one worker
    let r = tlc_spec("PostNamed", "PostNamedSearch", 1).expect("a report");
    assert_eq!(
        printed(&r),
        [r#"("s:demo" :> <<17>> @@ "s:step" :> <<0>>)"#]
    );
    // and depends on which of several workers took the step
    let r = tlc_spec("PostNamed", "PostNamedSearch", 2).expect("a report");
    assert_eq!(r.verdict, Verdict::Passed);
    let f = r.finalized.as_ref().expect("finalized");
    let m = refused(&f.postconditions, "Show");
    assert!(
        m.starts_with("TLCGet(\"all:named\") in a POSTCONDITION"),
        "{m}"
    );
}

/// A passing check never looks its ALIAS up, so a name that defines nothing or a definition
/// with parameters passes (TLC's `PassMissingAlias` and `PassParamAlias`: exit 0)
#[test]
fn a_passing_check_never_looks_its_alias_up() {
    for (name, cfg) in [
        ("PassMissingAlias", "INIT Init\nNEXT Next\nALIAS Missing\n"),
        ("PassParamAlias", "INIT Init\nNEXT Next\nALIAS A\n"),
    ] {
        let r = check(
            name,
            "Init == x = 0\nNext == UNCHANGED x\nA(p) == [x |-> x]",
            cfg,
        )
        .expect("a report");
        assert_eq!(r.report.verdict, Verdict::Passed, "{name}");
        assert_eq!(r.finalized.alias, None, "{name}");
    }
}

/// A constant-level POSTCONDITION whose fold at startup raised stays a definition, which TLC
/// evaluates and reports failing (`FailingConstPost`: exit 10), even after a worker's failure
/// (`FailingConstPostW`: the error, then exit 12)
#[test]
fn a_postcondition_whose_fold_raised_is_evaluated() {
    let failed = PostconditionHeld::Failed {
        message: CheckError::Raised(TlcError::Arithmetic(
            ArithmeticFault::DivisionByZero,
            "The second argument of \\div is 0.".into(),
        )),
    };
    let r = check(
        "FailingConstPost",
        "Init == x = 0\nNext == UNCHANGED x\nPost == 1 \\div 0 = 0",
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .expect("a report");
    assert_eq!(r.report.verdict, Verdict::Passed);
    assert_eq!(ran(&r), [("Post", &failed)]);
    let r = check(
        "FailingConstPostW",
        "Init == x = 0\nNext == x' = x + 1\nInv == x < 2\nPost == 1 \\div 0 = 0",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n",
    )
    .expect("a report");
    assert_eq!(
        r.report.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(ran(&r), [("Post", &failed)]);
}

/// An ALIAS TLC cannot resolve or evaluate on a state shows the state with the error in an
/// `_ALIASEvalError` field, and the counterexample keeps that record (`ConstAlias`,
/// `FailMissingAlias`, `FailingConstAlias`)
#[test]
fn an_alias_that_fails_shows_its_error_beside_the_state() {
    const BODY: &str = "Init == x = 0\nNext == x = 0 /\\ x' = 1\nInv == x = 0";
    let cfg = |alias: &str| format!("INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS {alias}\n");
    let shown = |error: &str| {
        [0, 1]
            .map(|x| format!("/\\ x = {x}\n/\\ _ALIASEvalError = \"{error}\""))
            .to_vec()
    };
    let r = check(
        "ConstAlias",
        &format!(
            "{BODY}\nA == [z |-> 1, a |-> 2]\n\
             Post == ToTrace(CounterExample)[1] = [z |-> 1, a |-> 2]"
        ),
        &format!("{}POSTCONDITION Post\n", cfg("A")),
    )
    .expect("a report");
    assert_eq!(rows(&r), shown("The alias A cannot be a constant."));
    assert_eq!(ran(&r), [("Post", &PostconditionHeld::False)]);
    let r = check("FailMissingAlias", BODY, &cfg("Missing")).expect("a report");
    assert_eq!(
        rows(&r),
        shown(
            "The alias Missing specified in the configuration file\\nis not defined in the \
             specification."
        )
    );
    let r = check(
        "FailingConstAlias",
        &format!("{BODY}\nA == [z |-> 1 \\div 0]"),
        &cfg("A"),
    )
    .expect("a report");
    assert_eq!(rows(&r), shown("The second argument of \\\\div is 0."));
}

/// A POSTCONDITION TLC cannot resolve ends the check as the thread running it decides: the
/// main thread after a clean finish exits 255 (`PassMissingPost`), after an initial state's
/// failure 151 (`InitConstPost`), a liveness thread exits 1 (`LassoConstPost`), and a
/// failing worker swallows it (`WorkerConstPost`, `DeadConstPost`)
#[test]
fn an_unresolved_postcondition_ends_as_its_thread_decides() {
    let unresolved = |r: &FinalReport| match &r.finalized.postconditions {
        Postconditions::Unresolved {
            failure,
            disposition,
            ..
        } => (*failure, *disposition),
        other => panic!("an unresolved POSTCONDITION, not {other:?}"),
    };
    let r = check(
        "PassMissingPost",
        "Init == x = 0\nNext == UNCHANGED x",
        "INIT Init\nNEXT Next\nPOSTCONDITION Missing\n",
    )
    .expect("a report");
    assert_eq!(
        unresolved(&r),
        (ResolutionFailure::Undefined, Disposition::Exit255)
    );
    let r = check(
        "InitConstPost",
        "Init == x = 0\nNext == x' = x\nInv == x # 0\nPost == TRUE",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n",
    )
    .expect("a report");
    assert_eq!(
        unresolved(&r),
        (ResolutionFailure::Constant, Disposition::Exit151)
    );
    let r = check(
        "LassoConstPost",
        "Init == x = 0\nNext == x' = x\nLive == <>(x = 1)\nPost == TRUE",
        "INIT Init\nNEXT Next\nPROPERTY Live\nPOSTCONDITION Post\n",
    )
    .expect("a report");
    assert_eq!(
        unresolved(&r),
        (ResolutionFailure::Constant, Disposition::Exit1)
    );
    for (name, cfg) in [
        (
            "WorkerConstPost",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n",
        ),
        (
            "DeadConstPost",
            "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
        ),
    ] {
        let r = check(
            name,
            "Init == x = 0\nNext == x < 2 /\\ x' = x + 1\nInv == x < 2\nPost == TRUE",
            cfg,
        )
        .expect("a report");
        assert_eq!(
            unresolved(&r),
            (ResolutionFailure::Constant, Disposition::Swallow),
            "{name}"
        );
    }
}

/// A Next error on a state that generated no successor yet is checked for a deadlock too, and
/// the failing worker runs the POSTCONDITIONs (`NextErrDeadPost` prints from one), so it looks
/// a missing one up and swallows the error, printing nothing (`NextErrMissingPost`: exit 255
/// for the Next error alone)
#[test]
fn a_next_error_swallows_a_missing_postcondition() {
    let r = check(
        "NextErrMissingPost",
        "Init == x = 0\nNext == x' = 1 \\div x\nA == [x |-> x]",
        "INIT Init\nNEXT Next\nALIAS A\nPOSTCONDITION Missing\n",
    )
    .expect("a report");
    assert!(
        matches!(r.report.verdict, Verdict::NextError { .. }),
        "{:?}",
        r.report.verdict
    );
    assert_eq!(
        r.finalized.postconditions,
        Postconditions::Unresolved {
            name: "Missing".into(),
            failure: ResolutionFailure::Undefined,
            disposition: Disposition::Swallow,
        }
    );
}

/// A POSTCONDITION's `TLCSet` writes the copies of the thread that runs it: every worker's
/// from the main thread after an initial failure (TLC's `PostNamedInit2`, two workers:
/// `<<20, 20>>`), only the failing worker's from that worker (TLC's `PostNamedAssume`, two
/// workers: `<<20, 10>>`, which worker failed being the race's to decide)
#[test]
fn a_postconditions_register_write_lands_where_its_thread_writes() {
    let post = "Post == TLCSet(\"s:a\", 20) /\\ PrintT(TLCGet(\"all:named\")) /\\ \
                TLCGet(\"all:named\")[\"s:a\"] = <<20, 20>>";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n";
    let init = format!(
        "Init == x = 0 /\\ TLCSet(\"s:a\", 10)\nNext == x = 0 /\\ x' = 1\nInv == x = 1\n{post}"
    );
    let r = check_on("PostNamedInit2", &init, cfg, 2).expect("a report");
    assert_eq!(
        r.report.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    assert_eq!(prints(&r), [r#"("s:a" :> <<20, 20>>)"#]);
    assert_eq!(ran(&r), held(&["Post"]));
    let assume = format!(
        "ASSUME TLCSet(\"s:a\", 10)\nInit == x = 0\nNext == x = 0 /\\ x' = 1\nInv == x = 0\n{post}"
    );
    // on one worker the failing worker's copy is the only one
    let r = check_on("PostNamedAssume1", &assume, cfg, 1).expect("a report");
    assert_eq!(prints(&r), [r#"("s:a" :> <<20>>)"#]);
    let r = check_on("PostNamedAssume", &assume, cfg, 2).expect("a report");
    let m = refused(&r.finalized.postconditions, "Post");
    assert!(
        m.starts_with("TLCGet(\"all:named\") in a POSTCONDITION: the POSTCONDITION wrote s:a"),
        "{m}"
    );
    assert!(prints(&r).is_empty(), "{:?}", prints(&r));
}

/// The totals a worker's POSTCONDITION reads are TLC's only on one worker: on more, the
/// other workers race on (TLC's `ParStopStats`: `<<"STATS", 5100, 4900>>` on one worker,
/// 6174 and 8033 generated on four)
#[test]
fn a_workers_postcondition_reads_totals_only_on_one_worker() {
    let body = "Init == x \\in 1..5000\n\
                Next == x' = IF x = 100 THEN 9999 ELSE x + 1\n\
                Inv == x # 9999\n\
                Post == PrintT(<<\"STATS\", TLCGet(\"stats\").generated, TLCGet(\"stats\").queue>>)";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n";
    let r = check_on("ParStopStats", body, cfg, 1).expect("a report");
    assert_eq!(prints(&r), [r#"<<"STATS", 5100, 4900>>"#]);
    let r = check_on("ParStopStats4", body, cfg, 4).expect("a report");
    let m = refused(&r.finalized.postconditions, "Post");
    assert!(m.contains("TLCGet(\"stats\").generated"), "{m}");
    assert!(prints(&r).is_empty(), "{:?}", prints(&r));
}

/// Inside ENABLED an ALIAS reads the next state's level as 1, as the search does (TLC's
/// `AliasEnabledLevel`: `en = TRUE`, `en2 = FALSE` on every state)
#[test]
fn enabled_in_an_alias_reads_the_next_level_as_one() {
    let r = check(
        "AliasEnabledLevel",
        "Init == x = 0\nNext == x < 3 /\\ x' = x + 1\nInv == x < 2\n\
         A == [x |-> x, lvl |-> TLCGet(\"level\"), \
         en |-> ENABLED (Next /\\ TLCGet(\"level\")' = 1), \
         en2 |-> ENABLED (Next /\\ TLCGet(\"level\")' = TLCGet(\"level\") + 1)]",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS A\n",
    )
    .expect("a report");
    assert_eq!(
        rows(&r),
        (1..=3)
            .map(|k| format!(
                "/\\ x = {}\n/\\ lvl = {k}\n/\\ en = TRUE\n/\\ en2 = FALSE",
                k - 1
            ))
            .collect::<Vec<_>>()
    );
}

/// TLC's liveness printer evaluates the ALIAS on every state of the lasso, printing what it
/// prints, before its error and the states
#[test]
fn a_lasso_evaluates_every_alias_before_its_error() {
    let r = check(
        "LassoAliasPrint",
        "Init == x = 0\nNext == x' = (x + 1) % 3\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
         Prop == <>(x = 9)\nShow == [x |-> x, p |-> Print(<<\"alias\", x>>, TRUE)]",
        "SPECIFICATION Spec\nALIAS Show\nPROPERTY Prop\n",
    )
    .expect("a report");
    assert_eq!(
        transcript(&r),
        [
            "P:<<\"alias\", 0>>  TRUE",
            "P:<<\"alias\", 1>>  TRUE",
            "P:<<\"alias\", 2>>  TRUE",
            "Header",
            "Row",
            "Row",
            "Row"
        ]
    );
    assert_eq!(
        rows(&r),
        [
            "/\\ x = 0\n/\\ p = TRUE",
            "/\\ x = 1\n/\\ p = TRUE",
            "/\\ x = 2\n/\\ p = TRUE"
        ]
    );
}

/// TLC's `SpecProcessor.processConstantDefns` folds only `OpApplNode` bodies into `defns`,
/// leaving bare numeral and string literals (`K_num == 3`, `K_str == "s"`) as `OpDefNode`s.
/// So POSTCONDITION evaluates them and raises a non-boolean error (exit 10), while `-3`,
/// `1 + 2`, `TRUE`, and `K_ref == K_num` are folded and rejected as constants (2233, exit 255)
#[test]
fn bare_literal_finalizers_follow_tlc_constant_fold_rule() {
    let body = "\
Init == x = 0
Next == UNCHANGED x
DeadNext == x < 1 /\\ x' = x + 1
K_num == 3
K_str == \"s\"
K_neg == -3
K_add == 1 + 2
K_true == TRUE
K_ref_num == K_num";
    for name in ["K_num", "K_str"] {
        let r = check(
            &format!("LitPost_{name}"),
            body,
            &format!("INIT Init\nNEXT Next\nPOSTCONDITION {name}\n"),
        )
        .expect("bare literal postcondition runs to a TLC non-boolean failure");
        assert!(
            matches!(
                ran(&r).as_slice(),
                [(n, PostconditionHeld::Failed { .. })] if *n == name
            ),
            "{name}: {:?}",
            r.finalized.postconditions
        );
    }
    for name in ["K_neg", "K_add", "K_true", "K_ref_num"] {
        let r = check(
            &format!("FoldedPost_{name}"),
            body,
            &format!("INIT Init\nNEXT Next\nPOSTCONDITION {name}\n"),
        )
        .expect("folded constant postcondition reports TLC 2233");
        assert_eq!(
            r.finalized.postconditions,
            Postconditions::Unresolved {
                name: name.into(),
                failure: ResolutionFailure::Constant,
                disposition: Disposition::Exit255,
            },
            "{name}"
        );
    }
    // bare literal ALIAS is not folded as a constant (so it does not produce `_ALIASEvalError =
    // "The alias ... cannot be a constant."`), while a folded constant ALIAS does
    let r = check(
        "LitAlias_K_num",
        body,
        "INIT Init\nNEXT DeadNext\nALIAS K_num\n",
    )
    .expect("a non-record ALIAS shows the state");
    assert_eq!(rows(&r), ["x = 0", "x = 1"]);
    let r = check(
        "FoldedAlias_K_neg",
        body,
        "INIT Init\nNEXT DeadNext\nALIAS K_neg\n",
    )
    .expect("folded constant ALIAS reports _ALIASEvalError");
    assert!(
        rows(&r)[0].contains("_ALIASEvalError = \"The alias K_neg cannot be a constant.\""),
        "{:?}",
        rows(&r)
    );
}

/// Prefix recovery prints land between `Header` ("Deadlock reached.") and `Behavior` ("The
/// behavior up to this point is:"), while State 1's ALIAS prints land after `Behavior` and
/// before `Row` — both with and without configured ALIAS/POSTCONDITION
#[test]
fn transcript_places_prefix_recovery_before_behavior_header_with_or_without_finalizers() {
    let body = "\
Init == x = 0
Next == x < 2 /\\ PrintT(<<\"next\", x>>) /\\ x' = x + 1
P == TRUE
Al == [x |-> x, t |-> PrintT(<<\"alias\", x>>)]";
    // without ALIAS or POSTCONDITION, the unified schedule still drives trace printing
    let plain = check("PlainPrintOrder", body, "INIT Init\nNEXT Next\n").expect("a report");
    assert_eq!(
        transcript(&plain),
        [
            "Header",
            "P:<<\"next\", 0>>",
            "Behavior",
            "Row",
            "Row",
            "P:<<\"next\", 1>>",
            "Row",
            "P:<<\"next\", 0>>",
            "P:<<\"next\", 1>>",
        ]
    );
    // with a printing ALIAS, prefix recovery stays before Behavior and alias(0) stays after it
    let aliased =
        check("AliasPrintOrder", body, "INIT Init\nNEXT Next\nALIAS Al\n").expect("a report");
    assert_eq!(
        transcript(&aliased),
        [
            "Header",
            "P:<<\"next\", 0>>",
            "Behavior",
            "P:<<\"alias\", 0>>",
            "Row",
            "P:<<\"alias\", 1>>",
            "Row",
            "P:<<\"next\", 1>>",
            "P:<<\"alias\", 2>>",
            "Row",
            "P:<<\"next\", 0>>",
            "P:<<\"next\", 1>>",
            "P:<<\"alias\", 0>>",
            "P:<<\"alias\", 1>>",
            "P:<<\"alias\", 2>>",
        ]
    );
}

/// [`check_on`] with custom [`Options`] (such as `generate_spec_te = false`)
fn check_opts(name: &str, body: &str, cfg: &str, options: Options) -> Result<FinalReport, Stop> {
    let dir = std::env::temp_dir().join(format!(
        "warpspec_interp_finalize_{}_{name}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("a spec directory");
    let dir = Dir(dir);
    let (spec, conf) = (
        dir.0.join(format!("{name}.tla")),
        dir.0.join(format!("{name}.cfg")),
    );
    let text = format!(
        "---- MODULE {name} ----\nEXTENDS TLC, TLCExt, Integers, Sequences, FiniteSets\n\
         VARIABLE x\n{body}\n====\n"
    );
    std::fs::write(&spec, text).expect("write the spec");
    std::fs::write(&conf, cfg).expect("write the cfg");
    startup(
        &spec,
        &conf,
        RunConfig {
            grant: Recorded::default(),
            limits: Limits::default(),
            options,
        },
        |outcome| match outcome {
            StartupOutcome::Ready(run) => {
                let (searched, exit) = run.search()?;
                searched.finish(exit)
            }
            StartupOutcome::Settled(s) => panic!("startup settled the check: {:?}", s.verdict),
        },
    )
}

/// A named-register write inside ALIAS follows the same executor slot-ownership rule as
/// POSTCONDITION: Main (initial failure) and Liveness broadcast to all worker slots (`<<1, 1>>`
/// at `workers = 2`), while Worker writes only the failing worker's copy (`<<2>>` at `workers = 1`
/// and refused at `workers > 1`)
#[test]
fn alias_named_register_writes_follow_executor_slot_ownership() {
    let worker_body = "\
Init == x = 0
Next == x' = x + 1
Inv == x < 2
Show == [x |-> x, s |-> TLCSet(\"s:a\", x)]
Post == PrintT(<<\"all\", TLCGet(\"all:named\")>>)";
    let w1 = check_on("AliasNamedW1", worker_body, INV_ALIAS_POST, 1)
        .expect("single-worker ALIAS named write succeeds");
    assert_eq!(prints(&w1), ["<<\"all\", (\"s:a\" :> <<2>>)>>"]);
    assert_eq!(ran(&w1), held(&["Post"]));

    let w2 = check_on("AliasNamedW2", worker_body, INV_ALIAS_POST, 2)
        .expect("multi-worker ALIAS named write produces refused postcondition");
    assert!(
        matches!(
            &w2.finalized.postconditions,
            Postconditions::Ran { outcomes }
                if matches!(
                    outcomes.as_slice(),
                    [PostconditionOutcome {
                        name,
                        held: PostconditionHeld::Refused(_),
                        ..
                    }] if name == "Post"
                )
        ),
        "{:?}",
        w2.finalized.postconditions
    );

    // initial-state failure runs ALIAS on Main (broadcast to all worker slots)
    let init_body = "\
Init == x = 0
Next == x' = x
Inv == x # 0
Show == [x |-> x, s |-> TLCSet(\"s:a\", 1)]
Post == PrintT(<<\"all\", TLCGet(\"all:named\")>>)";
    let init_w2 = check_on("AliasNamedInitW2", init_body, INV_ALIAS_POST, 2)
        .expect("initial-state ALIAS named write broadcasts across workers");
    assert_eq!(prints(&init_w2), ["<<\"all\", (\"s:a\" :> <<1, 1>>)>>"]);
    assert_eq!(ran(&init_w2), held(&["Post"]));

    // liveness runs ALIAS on Liveness (broadcast to all worker slots)
    let live_body = "\
Init == x = 0
Next == x' = x
Prop == <>(x = 1)
Al == [x |-> x, s |-> TLCSet(\"s:a\", 1)]
Post == PrintT(<<\"all\", TLCGet(\"all:named\")>>)";
    let live_w2 = check_on(
        "AliasNamedLiveW2",
        live_body,
        "INIT Init\nNEXT Next\nPROPERTY Prop\nALIAS Al\nPOSTCONDITION Post\n",
        2,
    )
    .expect("liveness ALIAS named write broadcasts across workers");
    assert_eq!(prints(&live_w2), ["<<\"all\", (\"s:a\" :> <<1, 1>>)>>"]);
    assert_eq!(ran(&live_w2), held(&["Post"]));

    // ALIAS reading TLCGet("all:named") itself follows the same rule
    let self_body = "\
Init == x = 0
Next == x' = x + 1
Inv == x < 2
Al == [x |-> x, s |-> TLCSet(\"s:a\", x), all |-> TLCGet(\"all:named\")]";
    let self_w1 = check_on(
        "AliasSelfAllNamedW1",
        self_body,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Al\n",
        1,
    )
    .expect("single-worker ALIAS reading all:named succeeds");
    assert!(rows(&self_w1)[2].contains("all = (\"s:a\" :> <<2>>)"));
    let self_w2 = check_on(
        "AliasSelfAllNamedW2",
        self_body,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Al\n",
        2,
    )
    .expect_err("multi-worker ALIAS reading its own worker write refuses");
    assert!(matches!(self_w2, Stop::Unsupported(_)), "{self_w2:?}");
}

/// Initial-state invariant and property evaluation errors stop without running ALIAS
#[test]
fn initial_state_eval_error_does_not_run_alias() {
    let inv_body = "\
Init == x = 0
Next == x' = x
Inv == (1 \\div x) = 0
Al == [x |-> x, p |-> PrintT(\"ALIAS_RAN\")]";
    let r = check(
        "InitInvErrNoAlias",
        inv_body,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Al\n",
    )
    .expect("initial-state invariant eval error returns EvalError");
    assert!(matches!(r.report.verdict, Verdict::InvariantError { .. }));
    assert!(r.finalized.alias.is_none());
    assert!(prints(&r).is_empty(), "{:?}", prints(&r));

    let prop_body = "\
Init == x = 0
Next == x' = x
Prop == []((1 \\div x) = 0)
Al == [x |-> x, p |-> PrintT(\"ALIAS_RAN\")]";
    let rp = check(
        "InitPropErrNoAlias",
        prop_body,
        "INIT Init\nNEXT Next\nPROPERTY Prop\nALIAS Al\n",
    )
    .expect("initial-state property eval error returns EvalError");
    assert!(matches!(rp.report.verdict, Verdict::InvariantError { .. }));
    assert!(rp.finalized.alias.is_none());
    assert!(prints(&rp).is_empty(), "{:?}", prints(&rp));
}

/// ALIAS reads of `TLCGet("distinct"|"generated"|"queue"|"diameter"|"stats")` route through the
/// schedule's `Totals` owner: exact at 1 worker and on initial-state failures at any worker count,
/// refused with `ParallelStop` on worker/liveness stops at `workers > 1`
#[test]
fn alias_search_totals_follow_schedule_totals_owner() {
    let worker_body = "\
Init == x = 0
Next == x' = x + 1
Inv == x < 2
Al == [x |-> x, d |-> TLCGet(\"distinct\"), g |-> TLCGet(\"generated\"), \
       q |-> TLCGet(\"queue\"), dm |-> TLCGet(\"diameter\"), sd |-> TLCGet(\"stats\").distinct]";
    let w1 = check_on(
        "AliasTotalsW1",
        worker_body,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Al\n",
        1,
    )
    .expect("1-worker ALIAS totals succeed");
    assert_eq!(
        rows(&w1)[0],
        "/\\ x = 0\n/\\ d = 3\n/\\ g = 3\n/\\ q = 0\n/\\ dm = 3\n/\\ sd = 3"
    );

    for (tag, expr) in [
        ("AliasTotalsDistinctW4", "TLCGet(\"distinct\")"),
        ("AliasTotalsStatsW4", "TLCGet(\"stats\").distinct"),
    ] {
        let body = format!(
            "Init == x = 0\nNext == x' = x + 1\nInv == x < 2\nAl == [x |-> x, v |-> {expr}]"
        );
        let err = check_on(
            tag,
            &body,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Al\n",
            4,
        )
        .expect_err("multi-worker worker-stop ALIAS totals must refuse");
        assert!(matches!(err, Stop::Unsupported(_)), "{tag}: {err:?}");
    }

    // initial-state failure has determinate totals at any worker count
    let init_body = "\
Init == x = 0
Next == x' = x
Inv == x # 0
Al == [x |-> x, d |-> TLCGet(\"distinct\"), g |-> TLCGet(\"generated\"), \
       q |-> TLCGet(\"queue\"), dm |-> TLCGet(\"diameter\"), sd |-> TLCGet(\"stats\").distinct]";
    let init_w2 = check_on(
        "AliasTotalsInitW2",
        init_body,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Al\n",
        2,
    )
    .expect("initial-state ALIAS totals succeed at workers = 2");
    assert_eq!(
        rows(&init_w2)[0],
        "/\\ x = 0\n/\\ d = 1\n/\\ g = 1\n/\\ q = 1\n/\\ dm = 1\n/\\ sd = 1"
    );

    // liveness at workers > 1 conservatively refuses ParallelStop
    let live_body = "\
Init == x = 0
Next == x' = x
Prop == <>(x = 1)
Al == [x |-> x, d |-> TLCGet(\"distinct\")]";
    let live_w2 = check_on(
        "AliasTotalsLiveW2",
        live_body,
        "INIT Init\nNEXT Next\nPROPERTY Prop\nALIAS Al\n",
        2,
    )
    .expect_err("multi-worker liveness ALIAS totals refuse ParallelStop");
    assert!(matches!(live_w2, Stop::Unsupported(_)), "{live_w2:?}");
}

/// `TLCGet("stats").initial` counts duplicate initial emissions, whole `TLCGet("stats")` builds
/// TLC's unnormalized record in `AbstractChecker.getStatistics` field order (`ToString` keeps
/// insertion order, `PrintT` sorts by intern rank), and direct `TLCGet("initial")` fails as
/// undefined
#[test]
fn postcondition_stats_record_and_initial_match_tlc() {
    let dup = check(
        "StatsDupInit",
        "Init == x = 1 \\/ x = 1\nNext == x' = x\nPost == TLCGet(\"stats\").initial = 2 /\\ TLCGet(\"stats\").worker = 0 /\\ TLCGet(\"duration\") >= 0",
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .expect("StatsDupInit succeeds");
    assert_eq!(dup.report.verdict, Verdict::Passed);
    assert_eq!(ran(&dup), held(&["Post"]));

    let whole = check(
        "WholeStats",
        "Init == x = 1\nNext == x' = x\nPost == PrintT(ToString(TLCGet(\"stats\"))) /\\ PrintT(TLCGet(\"stats\"))",
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .expect("WholeStats succeeds");
    assert_eq!(ran(&whole), held(&["Post"]));
    let ps = prints(&whole);
    assert_eq!(ps.len(), 2, "{ps:?}");
    let seconds = ps[1]
        .split_once("duration |-> ")
        .unwrap()
        .1
        .split_once(',')
        .unwrap()
        .0
        .parse::<u64>()
        .unwrap();
    assert_eq!(
        ps,
        vec![
            format!(
                r#""[queue |-> 0, distinct |-> 1, initial |-> 1, generated |-> 2, diameter |-> 1, duration |-> {seconds}, worker |-> 0]""#
            ),
            format!(
                "[worker |-> 0, duration |-> {seconds}, generated |-> 2, diameter |-> 1, distinct |-> 1, initial |-> 1, queue |-> 0]"
            ),
        ]
    );

    // direct `TLCGet("initial")` is not a TLC key (only `TLCGet("stats").initial` is),
    // so `finalizer_total` must not expose it and `TLCGet` must refuse rather than pass
    let undef = check(
        "DirectGetInitial",
        "Init == x = 1\nNext == x' = x\nPost == TLCGet(\"initial\") = 1",
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .expect("direct TLCGet(\"initial\") refuses cleanly");
    assert!(
        matches!(
            ran(&undef).as_slice(),
            [("Post", PostconditionHeld::Refused(why))] if why.contains("TLCGet(\"initial\")")
        ),
        "{:?}",
        ran(&undef)
    );
}

/// `CounterExample` top-level field order and inner aliased-record normalization match TLC:
/// under SpecTE (default), reported non-empty counterexamples intern `"state"` before `"action"`
/// and deep-normalize (sorting by intern order and normalizing inner records); under
/// `-noGenerateSpecTE` or empty counterexamples, TLC leaves them unnormalized with `"action"` first
#[test]
fn counterexample_order_and_normalization_match_tlc_specte_rule() {
    let aliased_body = "\
Init == x = 0
Next == x = 0 /\\ x' = 1
Inv == x = 0
Show == [z |-> x, a |-> [b |-> x, a |-> x]]
Post == PrintT(ToString(CounterExample))";
    // default (generate_spec_te = true): state before action, inner [b, a] normalized to [a, b]
    let with_te = check("CeOrderSpecTe", aliased_body, INV_ALIAS_POST).expect("SpecTE report");
    let out = &prints(&with_te)[0];
    assert!(out.starts_with("\"[state |-> "), "{out}");
    assert!(out.contains("[z |-> 0, a |-> [a |-> 0, b |-> 0]]"), "{out}");
    assert!(out.contains("}, action |-> {"), "{out}");

    // -noGenerateSpecTE (generate_spec_te = false): unnormalized [action, state] and [b, a]
    let no_te = check_opts(
        "CeOrderNoSpecTe",
        aliased_body,
        INV_ALIAS_POST,
        Options {
            generate_spec_te: false,
            ..Options::default()
        },
    )
    .expect("noGenerateSpecTE report");
    let out_no = &prints(&no_te)[0];
    assert!(out_no.starts_with("\"[action |-> "), "{out_no}");
    assert!(
        out_no.contains("[z |-> 0, a |-> [b |-> 0, a |-> 0]]"),
        "{out_no}"
    );
    assert!(out_no.contains("}, state |-> {"), "{out_no}");

    // when the spec interns "action" before "state", SpecTE normalization sorts action before state
    let seed_as = "\
Seed == [action |-> 0, state |-> 0]
Init == x = 0
Next == x = 0 /\\ x' = 1
Inv == x = 0
Post == PrintT(ToString(CounterExample))";
    let seeded = check(
        "CeOrderSeedActionState",
        seed_as,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n",
    )
    .expect("seeded report");
    assert!(
        prints(&seeded)[0].starts_with("\"[action |-> "),
        "{:?}",
        prints(&seeded)
    );

    // empty CounterExample (Passed) stays unnormalized [action |-> {}, state |-> {}] even under SpecTE
    let empty_body = "\
Seed == [state |-> 0, action |-> 0]
Init == x = 0
Next == x' = x
Post == PrintT(ToString(CounterExample))";
    let empty = check(
        "CeOrderEmpty",
        empty_body,
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    )
    .expect("empty report");
    assert_eq!(prints(&empty), ["\"[action |-> {}, state |-> {}]\""]);
}

/// Non-boolean POSTCONDITION failure appends TLC's `SemanticNode.toString()`: numeral
/// literal image for bare/parenthesized numerals, and source location for all other
/// expressions (including string literals and operator calls)
#[test]
fn non_boolean_postcondition_error_matches_tlc_expr_string() {
    let body = "\
Init == x = 0
Next == x' = x
K_num == 3
K_paren == (3)
K_str == \"s\"
Post == TLCGet(\"distinct\")";
    for (name, expected_at) in [
        ("K_num", "3"),
        ("K_paren", "3"),
        (
            "K_str",
            "line 8, col 10 to line 8, col 12 of module NonBoolPostExpr",
        ),
        (
            "Post",
            "line 9, col 9 to line 9, col 26 of module NonBoolPostExpr",
        ),
    ] {
        let r = check(
            "NonBoolPostExpr",
            body,
            &format!("INIT Init\nNEXT Next\nPOSTCONDITION {name}\n"),
        )
        .expect("non-boolean postcondition fails");
        match &r.finalized.postconditions {
            Postconditions::Ran { outcomes } => match outcomes.as_slice() {
                [
                    PostconditionOutcome {
                        name: got_name,
                        at,
                        held: PostconditionHeld::Failed { message, .. },
                        ..
                    },
                ] => {
                    assert_eq!(got_name, name);
                    assert_eq!(at, expected_at, "{name}");
                    assert_eq!(
                        message.to_string(),
                        format!(
                            "TLC expected a boolean value, but did not find one. {expected_at}"
                        ),
                        "{name}"
                    );
                }
                other => panic!("{name}: expected single Failed outcome, got {other:?}"),
            },
            other => panic!("{name}: expected Ran, got {other:?}"),
        }
    }
}

/// If a stateful ALIAS returns a record on the display pass and a non-record on the witness pass,
/// `CounterExample` falls back to the raw state record as TLC's `IValue.toState` does
#[test]
fn non_record_witness_alias_falls_back_to_raw_state_in_counterexample() {
    let body = "\
ASSUME TLCSet(1, 0)
Init == x = 0
Next == x = 0 /\\ x' = 1
Inv == x = 0
Show == LET c == TLCGet(1) IN
        IF TLCSet(1, c + 1) /\\ c < 2 THEN [y |-> x + 10] ELSE 42
Post == PrintT(ToTrace(CounterExample))";
    let r = check("WitnessNonRecFallback", body, INV_ALIAS_POST)
        .expect("stateful non-record witness ALIAS falls back to raw state");
    assert_eq!(rows(&r), ["y = 10", "y = 11"]);
    assert_eq!(prints(&r), ["<<[x |-> 0], [x |-> 1]>>"]);
    assert_eq!(ran(&r), held(&["Post"]));
}

mod compiled {
    use super::*;
    use warpspec_abi::wire::claim::{
        Acceptance, Admission, BfsExit, Candidate, Check, ContinueExit, Edge, Emission, ExitClaim,
        Expansion, FinishedCounts, History, InitExit, InitFault, InitTail, InitialCheck, Lasso,
        LassoExit, Node, Occurrence, Predicate, SearchExit, TemporalStatus, Visit,
    };
    use warpspec_interp::{
        CompileRequest, CompileTarget, CompiledRegisters, CompiledSeenStates, CompilerInput,
        EffectGrant,
    };

    fn run(
        name: &str,
        body: &str,
        cfg: &str,
        continued: bool,
        make: impl FnOnce(&CompilerInput<'_>) -> SearchExit + Send,
    ) -> Result<FinalReport, Stop> {
        let dir = Dir(std::env::temp_dir().join(format!("claim-{}-{name}", std::process::id())));
        std::fs::create_dir_all(&dir.0).unwrap();
        let spec = dir.0.join(format!("{name}.tla"));
        let conf = spec.with_extension("cfg");
        std::fs::write(
            &spec,
            format!("---- MODULE {name} ----\nEXTENDS TLC, Naturals\nVARIABLE x\n{body}\n====\n"),
        )
        .unwrap();
        std::fs::write(&conf, cfg).unwrap();
        startup(
            &spec,
            &conf,
            RunConfig::recorded(
                Options {
                    continue_search: continued,
                    ..Options::default()
                },
                Limits {
                    max_distinct: Some(1),
                    ..Limits::default()
                },
            ),
            |out| {
                let StartupOutcome::Ready(ready) = out else {
                    panic!("expected search")
                };
                let snapshot = ready.snapshot().unwrap().clone();
                let input = snapshot
                    .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                        EffectGrant::Runtime,
                    )))
                    .unwrap();
                let bound = ready.bind_input(&input).unwrap();
                let claim = ExitClaim::new(ready.claim_request(&bound)?, make(&input)).unwrap();
                let registers = ready.prove_unused().map_or_else(
                    || CompiledRegisters::Supplied(vec![]),
                    CompiledRegisters::Unused,
                );
                let seen = CompiledSeenStates::Unused(ready.prove_unused().expect("no seen reads"));
                let exit = ready.bind_claim(&bound, claim, registers, seen)?;
                let (searched, verified) = ready.accept_claim(exit)?;
                searched.finish(verified)
            },
        )
    }

    fn root(x: u64) -> Candidate {
        Candidate {
            state: vec![x],
            admission: Admission::New,
        }
    }

    fn self_loop() -> History {
        History {
            roots: vec![root(0)],
            rows: vec![Expansion {
                parent: 0,
                visit: Visit::Dequeue,
                emissions: vec![Emission {
                    occurrence: Occurrence {
                        action: 0,
                        emission: 0,
                        slot: 0,
                        cursor: vec![],
                        copy: 0,
                    },
                    candidate: Candidate {
                        state: vec![0],
                        admission: Admission::Seen { discovery: 0 },
                    },
                }],
            }],
        }
    }

    #[test]
    fn continue_rejects_named_finalizers_and_a_pass_with_violations() {
        use warpspec_abi::{check_order::Fate, wire::claim::Event};
        for cfg in [
            "INIT Init NEXT Next ALIAS Show",
            "INIT Init NEXT Next POSTCONDITION Post",
        ] {
            let result = run(
                "NoFinalizers",
                "Init == x = 0\nNext == x' = x\nShow == [a |-> x]\nPost == x = 0",
                cfg,
                true,
                |_| panic!("load should refuse"),
            );
            assert!(matches!(result, Err(Stop::Unsupported(_))));
        }
        let inv_event = || Event::Initial {
            ordinal: 0,
            failure: InitialCheck::Invariant {
                which: Check {
                    index: 0,
                    name: "Inv".to_owned().try_into().unwrap(),
                },
                fate: Fate::Kept,
                predicate: Predicate::Violated {},
            },
        };
        let result = run(
            "BadContinue",
            "Init == x = 0\nNext == x' = x\nInv == x = 0",
            "INIT Init NEXT Next INVARIANT Inv",
            true,
            |_| {
                SearchExit::Continue(ContinueExit::Finished {
                    violations: vec![inv_event()],
                    counts: FinishedCounts::Recorded(self_loop()),
                })
            },
        );
        assert!(matches!(result, Err(Stop::Fault(_))));
        let missing = run(
            "MissingContinueViolation",
            "Init == x = 0\nNext == x' = x\nInv == x = 1",
            "INIT Init NEXT Next INVARIANT Inv",
            true,
            |_| {
                SearchExit::Continue(ContinueExit::Finished {
                    violations: vec![],
                    counts: FinishedCounts::Recorded(self_loop()),
                })
            },
        );
        assert!(matches!(missing, Err(Stop::Fault(_))));
        let matched = run(
            "MatchedContinueViolation",
            "Init == x = 0\nNext == x' = x\nInv == x = 1",
            "INIT Init NEXT Next INVARIANT Inv",
            true,
            |_| {
                SearchExit::Continue(ContinueExit::Finished {
                    violations: vec![inv_event()],
                    counts: FinishedCounts::Recorded(self_loop()),
                })
            },
        )
        .unwrap();
        assert!(matches!(
            matched.report.verdict,
            Verdict::Continued(ref failures) if failures.len() == 1
        ));
        assert_eq!(
            (
                matched.report.stats.generated,
                matched.report.stats.distinct
            ),
            (2, 1)
        );
    }

    fn expansion(parent: u64, states: Vec<Candidate>) -> Expansion {
        Expansion {
            parent,
            visit: Visit::Dequeue,
            emissions: states
                .into_iter()
                .enumerate()
                .map(|(i, candidate)| Emission {
                    occurrence: Occurrence {
                        action: 0,
                        emission: i as u64,
                        slot: 0,
                        cursor: if i == 0 { vec![] } else { vec![i as u64] },
                        copy: 0,
                    },
                    candidate,
                })
                .collect(),
        }
    }

    #[test]
    fn replay_visits_only_the_discovery_chain_and_keeps_the_pending_queue() {
        use warpspec_abi::{
            check_order::Fate,
            wire::claim::{ExpansionExit, ExpansionFault, SuccessorCheck},
        };
        for wrong_cursor in [true, false] {
            let r = run(
                "Branch",
                r#"Init == x = 0
Next == x' \in (CASE x = 0 -> {1,2} [] x = 1 -> {3} [] OTHER -> {4})
Inv == x < 4
Show == [n |-> x]
Post == PrintT(<<TLCGet("distinct"),TLCGet("queue"),TLCGet("generated"),TLCGet("diameter")>>)"#,
                "INIT Init NEXT Next INVARIANT Inv ALIAS Show POSTCONDITION Post",
                false,
                |_| {
                    let mut history = History {
                        roots: vec![root(0)],
                        rows: vec![
                            expansion(0, vec![root(1), root(2)]),
                            expansion(1, vec![root(3)]),
                            expansion(2, vec![root(4)]),
                        ],
                    };
                    if wrong_cursor {
                        history.rows[0].emissions[1].occurrence.emission = 2;
                    }
                    SearchExit::Bfs(BfsExit::ExpansionFailure(ExpansionExit {
                        history,
                        failure: ExpansionFault::Check(SuccessorCheck::Invariant {
                            which: Check {
                                index: 0,
                                name: "Inv".to_owned().try_into().unwrap(),
                            },
                            fate: Fate::Kept,
                            predicate: Predicate::Violated {},
                        }),
                    }))
                },
            );
            if wrong_cursor {
                assert!(matches!(r, Err(Stop::Fault(_))));
                continue;
            }
            let r = r.unwrap();
            assert_eq!(
                r.report.verdict,
                Verdict::Violated {
                    invariant: "Inv".into()
                }
            );
            assert_eq!(rows(&r), ["n = 0", "n = 2", "n = 4"]);
            assert_eq!(prints(&r), ["<<5, 1, 5, 3>>"]);
            let stats = r.report.stats;
            assert_eq!(
                (
                    stats.generated,
                    stats.distinct,
                    stats.depth,
                    stats.queue,
                    stats.widest_level
                ),
                (5, 5, 3, 1, 2)
            );
        }
    }

    #[test]
    fn a_real_lasso_closes_under_a_one_state_search_limit() {
        use warpspec_abi::wire::claim::FatalEvent;
        for (continued, bad) in [(false, true), (false, false), (true, false)] {
            let r = run(
                "RealCycle",
                "Init == x = 0\nNext == x' = 1-x\nSpec == Init /\\ [][Next]_x /\\ WF_x(Next)\nLive == <> (x = 2)",
                "SPECIFICATION Spec PROPERTY Live",
                continued,
                |input| {
                    let check = &input.temporal.as_ref().unwrap().schedule.checks[0];
                    let q = check
                        .nodes
                        .iter()
                        .enumerate()
                        .position(|(i, n)| n.init && n.succ.contains(&i))
                        .unwrap();
                    let mut history = History {
                        roots: vec![root(0)],
                        rows: vec![
                            expansion(0, vec![root(1)]),
                            expansion(
                                1,
                                vec![Candidate {
                                    state: vec![0],
                                    admission: Admission::Seen { discovery: 0 },
                                }],
                            ),
                        ],
                    };
                    if bad {
                        history.rows[1].emissions[0].occurrence.action = 1;
                    }
                    let nodes = history
                        .rows
                        .iter()
                        .map(|row| Node {
                            state: vec![row.parent],
                            tableau: u32::try_from(q).unwrap(),
                            edge: Edge::Real {
                                occurrence: row.emissions[0].occurrence.clone(),
                            },
                        })
                        .collect();
                    let exit = LassoExit {
                        history,
                        status: TemporalStatus::Complete,
                        lasso: Lasso {
                            property: Check {
                                index: 0,
                                name: "Live".to_owned().try_into().unwrap(),
                            },
                            initial: 0,
                            nodes,
                            close_to: 0,
                            acceptance: if check.accept.is_empty() {
                                Acceptance::Unconditional {}
                            } else {
                                Acceptance::Sets {
                                    witnesses: vec![0; check.accept.len()],
                                }
                            },
                        },
                    };
                    if continued {
                        SearchExit::Continue(ContinueExit::Interrupted {
                            earlier: vec![],
                            terminal: Box::new(FatalEvent::Lasso(exit)),
                        })
                    } else {
                        SearchExit::Bfs(BfsExit::Lasso(exit))
                    }
                },
            );
            if bad {
                assert!(matches!(r, Err(Stop::Fault(_))));
                continue;
            }
            let report = r.unwrap().report;
            assert!(
                matches!(report.verdict,Verdict::LivenessViolated{property,lasso} if property=="Live" && lasso.cycle==2 && lasso.stem==0 && lasso.json["back_to"]["state"]==1)
            );
            assert_eq!((report.stats.generated, report.stats.distinct), (3, 2));
        }
    }

    #[test]
    fn continued_pass_requires_recorded_totals_even_when_the_queue_is_empty() {
        for recorded in [false, true] {
            let result = run(
                "Continued",
                "Init == x = 0\nNext == x' = x",
                "INIT Init NEXT Next",
                true,
                |_| {
                    let counts = if recorded {
                        FinishedCounts::Recorded(self_loop())
                    } else {
                        FinishedCounts::Unavailable(self_loop())
                    };
                    SearchExit::Continue(ContinueExit::Finished {
                        violations: vec![],
                        counts,
                    })
                },
            );
            if recorded {
                let report = result.unwrap().report;
                assert_eq!(report.verdict, Verdict::Passed);
                assert_eq!(
                    (
                        report.stats.generated,
                        report.stats.distinct,
                        report.stats.queue
                    ),
                    (2, 1, 0)
                );
            } else {
                assert!(matches!(result, Err(Stop::Fault(_))));
            }
        }
    }

    #[test]
    fn initial_ordinal_precedes_alias_and_startup_prints_once() {
        for omit_first in [true, false] {
            let r = run(
                "Ordinal",
                r#"ASSUME PrintT(17)
Init == x \in {0,1}
Next == x' = x
Inv == x = 0
Show == [n |-> x]"#,
                "INIT Init NEXT Next INVARIANT Inv ALIAS Show",
                false,
                |_| {
                    let checked = if omit_first {
                        vec![root(1)]
                    } else {
                        vec![root(0), root(1)]
                    };
                    SearchExit::Bfs(BfsExit::InitFailure(InitExit {
                        checked,
                        tail: InitTail::Immediate,
                        failure: InitFault::Check(InitialCheck::Invariant {
                            which: Check {
                                index: 0,
                                name: "Inv".to_owned().try_into().unwrap(),
                            },
                            fate: warpspec_abi::check_order::Fate::Kept,
                            predicate: Predicate::Violated {},
                        }),
                    }))
                },
            );
            if omit_first {
                assert!(
                    matches!(r,Err(Stop::Startup {stop: reason, prints: startup, ..}) if matches!(*reason,Stop::Fault(_)) && startup==[["17"]])
                );
            } else {
                let r = r.unwrap();
                assert_eq!(
                    r.report.verdict,
                    Verdict::Violated {
                        invariant: "Inv".into()
                    }
                );
                assert_eq!(rows(&r), ["n = 1"]);
                assert_eq!(prints(&r), ["17"]);
            }
        }
    }

    #[test]
    fn lasso_needs_a_real_accepting_product_walk() {
        for change in ["tableau", "property", "acceptance", "valid"] {
            let r = run(
                "CycleProof",
                "Init == x = 0\nNext == x' = x\nLive == <> (x = 1)\nShow == [n |-> x]",
                "INIT Init NEXT Next PROPERTY Live ALIAS Show",
                false,
                |input| {
                    let check = &input.temporal.as_ref().unwrap().schedule.checks[0];
                    let index = check
                        .nodes
                        .iter()
                        .enumerate()
                        .position(|(i, n)| n.init && n.succ.contains(&i))
                        .unwrap();
                    let acceptance = if check.accept.is_empty() != (change == "acceptance") {
                        Acceptance::Unconditional {}
                    } else {
                        Acceptance::Sets {
                            witnesses: vec![0; check.accept.len().max(1)],
                        }
                    };
                    SearchExit::Bfs(BfsExit::Lasso(LassoExit {
                        history: self_loop(),
                        status: TemporalStatus::Complete,
                        lasso: Lasso {
                            property: Check {
                                index: u32::from(change == "property"),
                                name: "Live".to_owned().try_into().unwrap(),
                            },
                            initial: 0,
                            nodes: vec![Node {
                                state: vec![0],
                                tableau: if change == "tableau" {
                                    u32::MAX
                                } else {
                                    u32::try_from(index).unwrap()
                                },
                                edge: Edge::Stutter {},
                            }],
                            close_to: 0,
                            acceptance,
                        },
                    }))
                },
            );
            if change == "valid" {
                let r = r.unwrap();
                assert!(
                    matches!(r.report.verdict,Verdict::LivenessViolated{ref property,ref lasso} if property=="Live" && lasso.stem==0 && lasso.cycle==1)
                );
                assert_eq!(rows(&r), ["n = 0"]);
            } else {
                assert!(matches!(r, Err(Stop::Fault(_))), "{change}: {r:?}");
            }
        }
    }

    #[test]
    fn pruned_successor_is_not_a_discovery_and_keeps_its_raw_value() {
        use warpspec_abi::{
            check_order::Fate,
            wire::claim::{ExpansionExit, ExpansionFault, SuccessorCheck},
        };
        for pruned in [false, true] {
            let result = run(
                "PrunedProof",
                "Init == x = 0\nNext == x' = 1\nKeep == x = 0\nInv == x = 0\nShow == [n |-> x]",
                "INIT Init NEXT Next CONSTRAINT Keep INVARIANT Inv ALIAS Show",
                false,
                |_| {
                    let mut history = self_loop();
                    history.rows[0].emissions[0].candidate = Candidate {
                        state: vec![1],
                        admission: if pruned {
                            Admission::Pruned
                        } else {
                            Admission::New
                        },
                    };
                    let failure = ExpansionFault::Check(SuccessorCheck::Invariant {
                        which: Check {
                            index: 0,
                            name: "Inv".to_owned().try_into().unwrap(),
                        },
                        fate: if pruned { Fate::Pruned } else { Fate::Kept },
                        predicate: Predicate::Violated {},
                    });
                    SearchExit::Bfs(BfsExit::ExpansionFailure(ExpansionExit {
                        history,
                        failure,
                    }))
                },
            );
            if pruned {
                let r = result.unwrap();
                assert_eq!(
                    r.report.verdict,
                    Verdict::Violated {
                        invariant: "Inv".into()
                    }
                );
                assert_eq!((r.report.stats.generated, r.report.stats.distinct), (2, 1));
                assert_eq!(rows(&r), ["n = 0", "n = 1"]);
            } else {
                assert!(matches!(result, Err(Stop::Fault(_))));
            }
        }
    }

    #[test]
    fn a_raised_invariant_needs_its_site_and_class() {
        use warpspec_abi::{check_order::Fate, wire::claim::Fault};
        for (site, raised) in [
            (4, RaisedKind::Assert),
            (0, RaisedKind::Module),
            (0, RaisedKind::Assert),
        ] {
            let result = run(
                "RaisedProof",
                "Init == x = 0\nNext == x' = x\nInv == Assert(x = 1, \"bad\")",
                "INIT Init NEXT Next INVARIANT Inv",
                false,
                |_| {
                    SearchExit::Bfs(BfsExit::InitFailure(InitExit {
                        checked: vec![root(0)],
                        tail: InitTail::Immediate,
                        failure: InitFault::Check(InitialCheck::Invariant {
                            which: Check {
                                index: 0,
                                name: "Inv".to_owned().try_into().unwrap(),
                            },
                            fate: Fate::Kept,
                            predicate: Predicate::Raised {
                                fault: Fault { site, raised },
                            },
                        }),
                    }))
                },
            );
            if site == 0 && raised == RaisedKind::Assert {
                let report = result.unwrap().report;
                assert!(
                    matches!(report.verdict,Verdict::InvariantError{ref invariant,..} if invariant=="Inv")
                );
                assert_eq!((report.stats.generated, report.stats.distinct), (1, 1));
                assert!(report.init_diagnostic.is_some());
            } else {
                assert!(matches!(result, Err(Stop::Fault(_))));
            }
        }
    }

    /// A compiled claim of an error checking an initial state ends where the interpreter's
    /// first pass does, and TLC's second pass over Init gives the same stack and totals: TLC
    /// prints a fingerprint stack and goes past the error, counting both initial states
    #[test]
    fn a_raised_initial_invariant_replays_init_as_the_interpreter_does() {
        use warpspec_abi::{check_order::Fate, wire::claim::Fault};
        let body = "Init == x \\in {0, 1}\nNext == x' = x\nInv == <<x>>[2] = 1";
        let cfg = "INIT Init NEXT Next INVARIANT Inv";
        let claim = |checked: Vec<Candidate>| {
            SearchExit::Bfs(BfsExit::InitFailure(InitExit {
                checked,
                tail: InitTail::Immediate,
                failure: InitFault::Check(InitialCheck::Invariant {
                    which: Check {
                        index: 0,
                        name: "Inv".to_owned().try_into().unwrap(),
                    },
                    fate: Fate::Kept,
                    predicate: Predicate::Raised {
                        fault: Fault {
                            site: 0,
                            raised: RaisedKind::Core,
                        },
                    },
                }),
            }))
        };
        let interpreted = check("RaisedReplay", body, cfg).unwrap().report;
        let compiled = run("RaisedReplay", body, cfg, false, |_| claim(vec![root(0)]))
            .unwrap()
            .report;
        // the second pass stops at the error, then counts the initial state past it
        assert!(matches!(
            &compiled.verdict,
            Verdict::InvariantError {
                invariant,
                at: InvariantErrorAt::Initial(InitTotals::Replayed(2)),
                ..
            } if invariant == "Inv"
        ));
        assert_eq!(compiled.verdict, interpreted.verdict);
        assert_eq!((compiled.stats.generated, compiled.stats.distinct), (1, 1));
        assert_eq!(
            (interpreted.stats.generated, interpreted.stats.distinct),
            (1, 1)
        );
        assert!(matches!(
            &compiled.init_diagnostic,
            Some(warpspec_interp::InitDiagnostic::Evaluation { diagnostic, .. })
                if matches!(diagnostic.stack, warpspec_interp::DiagnosticStack::Fingerprint { .. })
        ));
        assert_eq!(compiled.init_diagnostic, interpreted.init_diagnostic);
        // an error evaluating Init itself is placed by the same second pass
        let body = "Init == x = 1 \\/ x = 1 \\div 0\nNext == x' = x";
        let interpreted = check("GenerationReplay", body, "INIT Init NEXT Next")
            .unwrap()
            .report;
        let compiled = run(
            "GenerationReplay",
            body,
            "INIT Init NEXT Next",
            false,
            |_| {
                SearchExit::Bfs(BfsExit::InitFailure(InitExit {
                    checked: vec![root(1)],
                    tail: InitTail::Immediate,
                    failure: InitFault::Generation(Fault {
                        site: 0,
                        raised: RaisedKind::Module,
                    }),
                }))
            },
        )
        .unwrap()
        .report;
        assert!(matches!(compiled.verdict, Verdict::InitError { .. }));
        assert_eq!(compiled.verdict, interpreted.verdict);
        assert_eq!(compiled.stats.generated, 1);
        assert_eq!(compiled.stats.generated, interpreted.stats.generated);
        assert!(matches!(
            &compiled.init_diagnostic,
            Some(warpspec_interp::InitDiagnostic::Evaluation { diagnostic, .. })
                if matches!(&diagnostic.stack, warpspec_interp::DiagnosticStack::Nested(f) if !f.is_empty())
        ));
        assert_eq!(compiled.init_diagnostic, interpreted.init_diagnostic);
        // a claim that counts past the failing state is not the interpreter's first pass
        let body = "Init == x \\in {0, 1}\nNext == x' = x\nInv == <<x>>[2] = 1";
        let r = run("RaisedReplay", body, cfg, false, |_| {
            claim(vec![root(0), root(1)])
        });
        assert!(matches!(r, Err(Stop::Fault(_))));
    }

    #[test]
    fn incomplete_successor_needs_its_build_and_assignment_mask() {
        use warpspec_abi::wire::claim::{ExpansionExit, ExpansionFault, PartialState};
        for valid in [false, true] {
            let result = run(
                "PartialProof",
                "VARIABLE y\nInit == x = 0 /\\ y = 2\nNext == x' = 1",
                "INIT Init NEXT Next",
                false,
                |_| {
                    let mut history = self_loop();
                    history.roots[0].state.push(2);
                    let occurrence = history.rows[0].emissions.remove(0).occurrence;
                    let failure = ExpansionFault::SuccessorUnassigned {
                        occurrence,
                        state: PartialState {
                            words: if valid {
                                vec![Some(1), None]
                            } else {
                                vec![None, Some(1)]
                            },
                        },
                    };
                    SearchExit::Bfs(BfsExit::ExpansionFailure(ExpansionExit {
                        history,
                        failure,
                    }))
                },
            );
            if valid {
                let report = result.unwrap().report;
                assert!(matches!(
                    report.verdict,
                    Verdict::NextError {
                        cause: warpspec_interp::NextCause::Incomplete,
                        ..
                    }
                ));
                assert_eq!((report.stats.generated, report.stats.distinct), (2, 1));
            } else {
                assert!(matches!(result, Err(Stop::Fault(_))));
            }
        }
    }

    #[test]
    fn the_orbit_keeps_its_first_raw_representative() {
        use warpspec_abi::wire::claim::{ExpansionExit, ExpansionFault};
        for swap in [false, true] {
            let result = run(
                "OrbitProof",
                r#"CONSTANTS a,b
Sym == Permutations({a,b})
Init == x = b \/ x = a
Next == x # x /\ x' = x
Show == [n |-> x]"#,
                "CONSTANTS a = a b = b INIT Init NEXT Next SYMMETRY Sym ALIAS Show",
                false,
                |input| {
                    let model = |name: &str| {
                        (3u64 << 32) | u64::from(input.startup.tree.names().name(name).rank())
                    };
                    let (first, second) = if swap { ("a", "b") } else { ("b", "a") };
                    let history = History {
                        roots: vec![
                            root(model(first)),
                            Candidate {
                                state: vec![model(second)],
                                admission: Admission::Seen { discovery: 0 },
                            },
                        ],
                        rows: vec![Expansion {
                            parent: 0,
                            visit: Visit::Dequeue,
                            emissions: vec![],
                        }],
                    };
                    SearchExit::Bfs(BfsExit::ExpansionFailure(ExpansionExit {
                        history,
                        failure: ExpansionFault::Deadlock,
                    }))
                },
            );
            if swap {
                assert!(matches!(result, Err(Stop::Fault(_))));
            } else {
                let r = result.unwrap();
                assert_eq!(r.report.verdict, Verdict::Deadlock);
                assert_eq!((r.report.stats.generated, r.report.stats.distinct), (2, 1));
                assert_eq!(rows(&r), ["x = b"]);
            }
        }
    }
}
