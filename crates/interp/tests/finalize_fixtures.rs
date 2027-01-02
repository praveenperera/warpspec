//! TLC's finalization fixtures (`tests/fixtures/finalize`, each with TLC's single-worker output)
//! through the typed run: startup, the search and the finalizers on the run's own machine, with
//! a recorded grant. Each run prints what TLC printed, in TLC's order, shows the ALIAS rows TLC
//! shows and counts what TLC counts, or refuses where the interpreter cannot match TLC

#[path = "support/tlc_out.rs"]
mod tlc_out;

use warpspec_abi::finalization::OutputEvent;
use warpspec_interp::{
    FinalReport, Limits, Options, PrintPhase, RunConfig, StartupOutcome, Stop, startup,
};
use warpspec_tlc_value::formats::print_text;

/// The fixture `name` checked through the typed run
fn run(name: &str) -> Result<FinalReport, Stop> {
    let dir = tlc_out::fixture(name);
    startup(
        &dir.join("R.tla"),
        &dir.join("R.cfg"),
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| match outcome {
            StartupOutcome::Ready(run) => {
                let (searched, exit) = run.search()?;
                searched.finish(exit)
            }
            StartupOutcome::Settled(s) => panic!("{name}: startup settled: {:?}", s.verdict),
        },
    )
}

/// What the typed run printed, read as TLC's output is: the first line of each print as TLC
/// lays it out, the search's and then the finalizers', each ALIAS row's lines, and the order
/// of the prints and the printed states
fn printed(r: &FinalReport) -> (Vec<String>, Vec<Vec<String>>, Vec<String>) {
    let first = |p: &Vec<String>| print_text(p).lines().next().unwrap_or_default().to_string();
    let log = &r.report.prints;
    let finalizers = [PrintPhase::Recovery, PrintPhase::Checks];
    let mut order: Vec<String> = log
        .entries()
        .iter()
        .filter(|p| !finalizers.contains(&p.phase))
        .map(|p| format!("P:{}", first(&p.values)))
        .collect();
    for e in r.finalized.transcript.events() {
        match e {
            OutputEvent::Print(at) => {
                let print = log.get(*at).expect("a print of the log");
                order.push(format!("P:{}", first(&print.values)));
            }
            OutputEvent::Row => order.push("S".into()),
            OutputEvent::Header
            | OutputEvent::Behavior
            | OutputEvent::Interrupted
            | OutputEvent::Threw
            | OutputEvent::Checking
            | OutputEvent::Checked => {}
        }
    }
    let prints = order
        .iter()
        .filter_map(|o| o.strip_prefix("P:").map(str::to_string))
        .collect();
    let rows = r
        .finalized
        .alias
        .iter()
        .flat_map(|a| &a.rows)
        .map(|row| row.shown.text.lines().map(str::to_string).collect())
        .collect();
    (prints, rows, order)
}

/// The fixtures the interpreter finalizes as TLC does
const MATCHED: &[&str] = &[
    "boom",
    "default",
    "dp",
    "emptyCx",
    "empty",
    "err",
    "exit",
    "fail",
    "failprint",
    "first",
    "init",
    "lateconstant",
    "live",
    "long2",
    "never",
    "noninitdead",
    "ok",
    "once",
    "order2",
    "order3",
    "ordering",
    "pair",
    "pick",
    "picked",
    "recover",
    "repeated",
    "storedorder",
    "storedview",
    "totals",
    "twopost",
    "viol",
];

#[test]
fn each_fixture_prints_shows_and_counts_what_tlc_does() {
    for name in MATCHED {
        let (tlc, _) = tlc_out::tlc(name);
        let r = run(name).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let (prints, rows, order) = printed(&r);
        assert_eq!(prints, tlc.prints, "{name}: prints");
        // each print comes where TLC printed it among the states of the trace
        assert_eq!(order, tlc.order, "{name}: order");
        // the ALIAS rows are the first states TLC printed, each in the ALIAS's field order
        assert_eq!(
            rows,
            tlc.states[..rows.len().min(tlc.states.len())],
            "{name}: ALIAS rows"
        );
        if let Some((generated, distinct, queue)) = tlc.counts {
            let s = &r.report.stats;
            assert_eq!(
                (s.generated, s.distinct, s.queue),
                (generated, distinct, queue),
                "{name}: counts"
            );
        }
    }
}

/// The fixtures whose finalizers read what the interpreter does not keep: TLCExt's
/// CounterExample of a lasso ends in a closing step the interpreter does not keep, an ALIAS
/// raised on a state TLC rebuilt reads a Trace TLC cannot look up, and PickSuccessor with a
/// FALSE guard asks interactively. Each leaves the check with no answer instead of answering
/// unlike TLC: the search stops, or the POSTCONDITION that reads it is refused
#[test]
fn what_the_interpreter_cannot_finalize_as_tlc_stops_the_check() {
    for (name, why) in [
        ("cycle", "lasso"),
        ("stem", "lasso"),
        ("stemstut", "lasso"),
        ("live3", "lasso"),
        ("solo", "_ALIASEvalError"),
        ("long", "_ALIASEvalError"),
        ("triple", "_ALIASEvalError"),
        ("prune", "interactive"),
    ] {
        match run(name) {
            Err(Stop::Unsupported(m)) => assert!(m.contains(why), "{name}: {m}"),
            Ok(r) => match r.finalized.postconditions.refusal() {
                Some(m) => assert!(m.contains(why), "{name}: {m}"),
                None => panic!("{name}: expected a refusal naming {why}, got {r:?}"),
            },
            other => panic!("{name}: expected a refusal naming {why}, got {other:?}"),
        }
    }
}
