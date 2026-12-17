//! TLC's finalizers through the typed run: the ALIAS on the printed trace as recovery walks
//! it, the ALIAS again on the counterexample a POSTCONDITION reads, and the POSTCONDITIONs.
//! Each expectation is TLC's own output for the same spec and cfg (tla2tools.jar, one worker)

use std::path::PathBuf;

use warpspec_abi::RaisedKind;
use warpspec_abi::finalization::{Disposition, ResolutionFailure};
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
        "---- MODULE {name} ----\nEXTENDS TLC, TLCExt, Naturals, Sequences, FiniteSets\n\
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
            options: Options::default(),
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

/// Each print as TLC writes it on one line
fn prints(r: &FinalReport) -> Vec<String> {
    r.report.prints.iter().map(|p| p.join("  ")).collect()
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
    // TLC prints each state right after its ALIAS printed
    let before: Vec<usize> = r
        .finalized
        .alias
        .as_ref()
        .expect("rows")
        .iter()
        .map(|row| row.prints_before)
        .collect();
    assert_eq!(before, [1, 2]);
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
                name: "Post".into(),
                at: "line 7, col 9 to line 7, col 52 of module PPost".into(),
                held: PostconditionHeld::False,
            }],
            prints: 1,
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

/// What PrintT printed, one value a line
fn printed(r: &warpspec_interp::Report) -> Vec<&str> {
    r.prints.iter().map(|p| p[0].as_str()).collect()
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
    match tlc_spec("PostNamed", "PostNamedSearch", 2) {
        Err(Stop::Unsupported(m)) => {
            assert!(
                m.starts_with("TLCGet(\"all:named\") in a POSTCONDITION"),
                "{m}"
            )
        }
        other => panic!("expected a refusal, got {other:?}"),
    }
}
