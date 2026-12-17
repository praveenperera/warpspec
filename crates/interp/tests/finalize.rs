//! TLC's finalizers through the typed run: the ALIAS on the printed trace as recovery walks
//! it, the ALIAS again on the counterexample a POSTCONDITION reads, and the POSTCONDITIONs.
//! Each expectation is TLC's own output for the same spec and cfg (tla2tools.jar, one worker)

use std::path::PathBuf;

use warpspec_abi::RaisedKind;
use warpspec_abi::finalization::{CheckKind, Disposition, OutputEvent, ResolutionFailure};
use warpspec_interp::{
    FinalReport, Limits, Options, PostconditionHeld, PostconditionOutcome, Postconditions,
    Recorded, RunConfig, StartupOutcome, Stop, Verdict, startup,
};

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
                message: "TLCGet(10) was undefined.".into(),
                raised: RaisedKind::Core,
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
        message: "The second argument of \\div is 0.".into(),
        raised: RaisedKind::Module,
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
    let err = check(
        "LitAlias_K_num",
        body,
        "INIT Init\nNEXT DeadNext\nALIAS K_num\n",
    )
    .expect_err("non-record literal ALIAS refuses rather than fabricating constant error");
    assert!(
        matches!(err, Stop::Unsupported(ref m) if m.contains("not a record")),
        "{err:?}"
    );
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
