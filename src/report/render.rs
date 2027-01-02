//! One renderer for each form a report takes
//!
//! A renderer decides how each item of a transcript is written, never where it comes
use super::diagnostics::Diagnostics;
use super::transcript::{OrderedTranscript, StopTranscript};
use super::{Paused, SearchEvidence, TraceDisplay, answer::Resolved};
use std::process::ExitCode;
use warpspec_abi::finalization::CheckKind;
use warpspec_abi::wire::CheckpointReport;
use warpspec_interp::{NumeralSite, PostconditionOutcome, Stats, print_text};

pub(super) mod json;
pub(super) mod text;
pub(crate) mod tlc;

/// A check whose answer stands and whose files are written
pub(super) struct Finished<'a> {
    pub(super) resolved: &'a Resolved<'a>,
    pub(super) transcript: &'a OrderedTranscript<'a>,
    /// Whether the counterexample is shown, which TLC's message stream always does
    pub(super) display: TraceDisplay,
    pub(super) diagnostics: Diagnostics<'a>,
    /// What the compiled search that answered used
    pub(super) evidence: &'a SearchEvidence,
}

pub(super) trait Render {
    fn answer(&self, finished: &Finished<'_>) -> ExitCode;

    fn stop(&self, stop: &StopTranscript<'_>) -> ExitCode;

<<<<<<< HEAD
    /// A search saved in a checkpoint before it ended, after what startup printed
    fn paused(&self, paused: &Paused, startup: &[Vec<String>]) -> ExitCode;
||||||| 3e86a7b80
=======
    /// A search saved in the checkpoint `saved` before it ended, once the check had printed
    /// `prints`, startup's lines first
    fn paused(&self, saved: &CheckpointReport, prints: &[Vec<String>]) -> ExitCode;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

    /// A part of the spec or cfg past one of TLC's bounds on what it reads
    fn unread(&self, what: Unread<'_>, message: &str, startup: &[Vec<String>]) -> ExitCode;
}

/// What TLC cannot read of the spec or cfg, past a bound of its own
#[derive(Clone, Copy)]
pub(super) enum Unread<'a> {
    /// A numeral its integers cannot hold
    Numeral { site: NumeralSite, numeral: &'a str },
    /// A set in the cfg with more entries than `-maxSetSize` admits
    CfgSet,
}

/// The exit code of a check that stopped at a checkpoint to be resumed
const PAUSED: u8 = 3;

fn paused(p: &Paused) -> String {
    format!(
        "Paused: the search is saved in the checkpoint at {}.",
        p.saved.dir.as_str()
    )
}

/// TLC's exit code for what it cannot read
const UNREAD: u8 = 255;

/// The exit code of a search that paused at a checkpoint
const PAUSED: u8 = 3;

/// Each line the spec printed
pub(super) fn lines<'a>(prints: impl IntoIterator<Item = &'a Vec<String>>) -> Vec<String> {
    prints
        .into_iter()
        .flat_map(|p| print_text(p).lines().map(str::to_owned).collect::<Vec<_>>())
        .collect()
}

fn print(values: &[String]) {
    println!("{}", print_text(values));
}

/// What TLC reports of a check that evaluated to FALSE. The `_POSSIBLE` one names only the
/// first predicate no state witnessed
fn false_check(p: &PostconditionOutcome) -> String {
    let (name, at) = (&p.name, &p.at);
    match p.kind {
        CheckKind::Possible => format!(
            "The _POSSIBLE predicate {name} at {at} was never witnessed.\n\
             Others may be unwitnessed too; only witnessed predicates appear with a\n\
             non-zero count in the record printed above.\n\
             See https://explain.tlapl.us/possible-conditions for additional details."
        ),
        CheckKind::Postcondition | CheckKind::TraceDump => {
            format!("Postcondition {name} at {at} is false.")
        }
    }
}

fn totals(s: &Stats) -> String {
    format!(
        "{} states generated, {} distinct states found, {} states left on queue.",
        s.generated, s.distinct, s.queue
    )
}

fn deepest(s: &Stats) -> String {
    format!(
        "The depth of the complete state graph search is {}.",
        s.depth
    )
}
