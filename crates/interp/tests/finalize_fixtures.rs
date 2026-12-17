//! TLC's finalization fixtures (`tests/fixtures/finalize`, each with TLC's single-worker output)
//! through the typed run: startup, the search and the finalizers on the run's own machine, with
//! a recorded grant. Each run prints what TLC printed, in TLC's order, shows the ALIAS rows TLC
//! shows and counts what TLC counts, or refuses where the interpreter cannot match TLC

#[path = "support/tlc_out.rs"]
mod tlc_out;

use warpspec_interp::{FinalReport, Limits, Options, RunConfig, StartupOutcome, Stop, startup};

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

/// What the typed run printed, read as TLC's output is: the first line of each print, and
/// each ALIAS row's lines
fn printed(r: &FinalReport) -> (Vec<String>, Vec<Vec<String>>) {
    let prints = r
        .report
        .prints
        .iter()
        .map(|p| p.join("  ").lines().next().unwrap_or_default().to_string())
        .collect();
    let rows = r
        .finalized
        .alias
        .iter()
        .flatten()
        .map(|row| row.shown.text.lines().map(str::to_string).collect())
        .collect();
    (prints, rows)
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
];

#[test]
fn each_fixture_prints_shows_and_counts_what_tlc_does() {
    for name in MATCHED {
        let (tlc, _) = tlc_out::tlc(name);
        let r = run(name).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let (prints, rows) = printed(&r);
        assert_eq!(prints, tlc.prints, "{name}: prints");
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
/// CounterExample records name each action's location, an ALIAS raised on a state TLC
/// rebuilt reads a Trace TLC cannot look up, and PickSuccessor with a FALSE guard asks
/// interactively. Each stops the check instead of answering unlike TLC
#[test]
fn what_the_interpreter_cannot_finalize_as_tlc_stops_the_check() {
    for (name, why) in [
        ("cycle", "action records"),
        ("stem", "action records"),
        ("stemstut", "action records"),
        ("live3", "action records"),
        ("viol", "action records"),
        ("noninitdead", "action records"),
        ("solo", "_ALIASEvalError"),
        ("long", "_ALIASEvalError"),
        ("triple", "_ALIASEvalError"),
        ("prune", "interactive"),
    ] {
        match run(name) {
            Err(Stop::Unsupported(m)) => assert!(m.contains(why), "{name}: {m}"),
            other => panic!("{name}: expected a refusal naming {why}, got {other:?}"),
        }
    }
}
