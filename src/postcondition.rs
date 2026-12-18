//! The cfg's `POSTCONDITION`s: constant operators TLC evaluates once the check is done
//!
//! TLC evaluates them after a search or simulation that found nothing, and after the
//! counterexample of a violation it printed, but not after a liveness violation its
//! breadth-first search found (`ModelChecker.doPeriodicWork`, `liveCheck.finalCheck`). The
//! generator evaluates them (`tla-gpu-gen --eval-postcondition`, see
//! gen/src/postcondition.rs) over what the run counted and the counterexample it printed, so
//! `TLCGet("distinct")`, `TLCGet("stats")` and TLCExt's `CounterExample` read what TLC's
//! would. The first one that is FALSE or fails to evaluate is TLC's error, which exits 10 when
//! the check found nothing else; after a violation, the violation's exit code stands, as in
//! TLC
//!
//! What warpspec cannot count as TLC does, it leaves unknown, and a POSTCONDITION reading it
//! is refused rather than given a different number: the counts of a breadth-first search
//! stopped by a violation (TLC's depend on its workers' timing), and what a simulation's
//! `TLCGet("stats")` counts of the walks themselves: `generated`, `levelmean`,
//! `levelvariance`, `behavior` and `actions`
//!
//! The cfg's `_POSSIBLE` predicates are checked here too, before the POSTCONDITIONs, as TLC
//! checks them: the runner's labeled search writes what TLC evaluates them on, up to where
//! one-worker TLC stops, to a witness log, and the generator counts each over it
//! (gen/src/possible.rs). One that never held prints the counts and is TLC's error `The
//! _POSSIBLE predicate P ... was never witnessed.`, exit 10 when the check found nothing else.
//! Where the interpreter searched and finalizes itself, it checks them on its own machine in
//! the same schedule as the POSTCONDITIONs, and [`apply_interpreted`] renders its outcomes

use serde_json::{Value, json};
use warpspec_abi::check_order::CheckMode;
use warpspec_abi::finalization::{self, CheckEnd};

use crate::generator::{After, AfterCheck, EvalFailure};
use crate::outcome::{
    AfterContinue, AfterKind, EvalError, OverflowSite, PossibleBefore, Stats, Stop, StopKind,
    StopTotals, Verdict,
};
use crate::report::{Draft, Mode};
use crate::trace_dump::{Rendered, Written};

/// What the report says about the POSTCONDITIONs
#[derive(Clone, Debug, Default, PartialEq)]
pub struct PostconditionReport {
    /// Each one evaluated, in cfg order, up to the first that does not hold
    pub checked: Vec<Checked>,
    /// What they printed, one line each
    pub printed: Vec<String>,
    /// Why they could not be evaluated, when they could not
    pub error: Option<String>,
}

/// One POSTCONDITION or `_POSSIBLE` predicate and what it came to
#[derive(Clone, Debug, PartialEq)]
pub struct Checked {
    pub kind: AfterKind,
    pub name: String,
    /// Where its definition's right-hand side is, as TLC names it:
    /// `line a, col b to line c, col d of module M`
    pub location: String,
    pub holds: Holds,
}

/// What one POSTCONDITION came to, or whether a `_POSSIBLE` predicate was witnessed
#[derive(Clone, Debug, PartialEq)]
pub enum Holds {
    True,
    /// FALSE, or for a `_POSSIBLE` predicate, never witnessed
    False,
    /// TLC's evaluation fails too, with this message
    Failed(String),
    /// A cfg `POSTCONDITION` was replaced by a constant Value at startup, which TLC rejects
    /// in `getPostConditionSpec()` before running any postcondition or `-dumpTrace`
    Constant(String),
    /// For a `_POSSIBLE` predicate, TLC's evaluation fails on an initial state with this
    /// message, which stops TLC computing them
    FailedAtInit(String),
    /// The generator cannot evaluate it, for this reason, where TLC would
    Refused(String),
    /// For a `_POSSIBLE` predicate, whether every evaluation of it TLC made up to where the
    /// check stopped succeeded is not known, for this reason, so neither is whether TLC
    /// stopped there before anything the check found
    Unknown(String),
}

impl Checked {
    /// TLC's error for a POSTCONDITION that does not hold (`EC.TLC_POSTCONDITION_FALSE` and
    /// `EC.TLC_POSTCONDITION_EVALUATION_ERROR`) or a `_POSSIBLE` predicate never witnessed
    /// (`EC.TLC_POSSIBLE_UNWITNESSED`), without its `Error: `
    pub fn tlc_error(&self) -> Option<String> {
        let (name, at) = (&self.name, &self.location);
        match (&self.holds, self.kind) {
            // TLC stops its search there, before checking anything after the run
            (
                Holds::True
                | Holds::Refused(_)
                | Holds::Constant(_)
                | Holds::FailedAtInit(_)
                | Holds::Unknown(_),
                _,
            )
            | (Holds::Failed(_), AfterKind::Possible) => None,
            (Holds::False, AfterKind::Possible) => Some(format!(
                "The _POSSIBLE predicate {name} at {at} was never witnessed.\nOthers may be unwitnessed too; only witnessed predicates appear with a\nnon-zero count in the record printed above.\nSee https://explain.tlapl.us/possible-conditions for additional details."
            )),
            (Holds::False, AfterKind::Postcondition) => {
                Some(format!("Postcondition {name} at {at} is false."))
            }
            (Holds::Failed(m), _) => Some(format!(
                "Evaluating postcondition {name} at {at} failed.\n{m}"
            )),
        }
    }

    /// TLC's message code for its error (`EC`): 2780 for a `_POSSIBLE` predicate never
    /// witnessed, 2404 for a POSTCONDITION that is FALSE, 2405 for one that failed
    pub fn tlc_code(&self) -> u16 {
        match (&self.holds, self.kind) {
            (Holds::False, AfterKind::Possible) => 2780,
            (Holds::False, AfterKind::Postcondition) => 2404,
            _ => 2405,
        }
    }
}

impl PostconditionReport {
    /// The POSTCONDITION that does not hold, if one does not
    pub fn failed(&self) -> Option<&Checked> {
        self.checked.iter().find(|c| match (&c.holds, c.kind) {
            (Holds::Failed(_), AfterKind::Possible) => false,
            (Holds::False | Holds::Failed(_), _) => true,
            _ => false,
        })
    }

    /// A cfg `POSTCONDITION` TLC rejects as a constant before evaluating any finalizer
    pub fn constant_error(&self) -> Option<&Checked> {
        self.checked
            .iter()
            .find(|c| matches!(c.holds, Holds::Constant(_)))
    }

    /// TLC's error evaluating a `_POSSIBLE` predicate on an initial state, which stops TLC
    /// computing them before anything its search would find
    pub fn init_failure(&self) -> Option<EvalError> {
        self.checked.iter().find_map(|c| match &c.holds {
            Holds::FailedAtInit(m) => Some(EvalError::InitPossible {
                predicate: c.name.clone(),
                message: m.clone(),
            }),
            _ => None,
        })
    }

    /// Why TLC would have stopped its search where a `_POSSIBLE` predicate fails to evaluate,
    /// an error warpspec does not reproduce, so the check stops whatever it found
    pub fn stopped_search(&self) -> Option<String> {
        self.checked.iter().find_map(|c| match (&c.holds, c.kind) {
            (Holds::Failed(m), AfterKind::Possible) => Some(format!(
                "_POSSIBLE {}: {m}, which warpspec does not reproduce",
                c.name
            )),
            _ => None,
        })
    }

    /// Whether it says why the check stopped without a verdict: a POSTCONDITION or
    /// `_POSSIBLE` predicate warpspec could not evaluate, or one TLC may have stopped on first
    pub fn explains_stop(&self) -> bool {
        self.refusal().is_some() || self.unknown().is_some() || self.stopped_search().is_some()
    }

    /// Why the POSTCONDITIONs could not all be evaluated, when they could not
    pub fn refusal(&self) -> Option<String> {
        self.error.clone().or_else(|| {
            self.checked.iter().find_map(|c| match (&c.holds, c.kind) {
                (Holds::Refused(m), AfterKind::Postcondition) => {
                    Some(format!("POSTCONDITION {}: {m}", c.name))
                }
                (Holds::Refused(m) | Holds::Unknown(m), AfterKind::Possible) => {
                    Some(format!("_POSSIBLE {}: {m}", c.name))
                }
                _ => None,
            })
        })
    }

    /// Why whether TLC stopped on a `_POSSIBLE` predicate before what the check found is not
    /// known, when it is not: such a check gives no verdict of TLC's
    pub fn unknown(&self) -> Option<String> {
        self.checked.iter().find_map(|c| match &c.holds {
            Holds::Unknown(m) => Some(format!(
                "_POSSIBLE {}: {m}, so whether TLC stopped evaluating it before what the check found is not known",
                c.name
            )),
            _ => None,
        })
    }

    /// The lines it adds to the output, after what the check printed: what the
    /// POSTCONDITIONs printed, then the error of one that does not hold or could not be
    /// evaluated
    pub fn lines(&self) -> Vec<String> {
        let mut out = self.printed.clone();
        if let Some(s) = self.stopped_search() {
            out.push(format!("Error: {s}."));
        } else if let Some(e) = self.failed().and_then(Checked::tlc_error) {
            out.push(format!("Error: {e}"));
        } else if let Some(c) = self.constant_error() {
            if let Holds::Constant(m) = &c.holds {
                out.push(format!("Error: {m}"));
            }
        } else if let Some(r) = self.refusal() {
            out.push(format!("Error: {r}."));
        }
        out
    }

    pub fn to_json(&self) -> Value {
        let checked: Vec<Value> = self
            .checked
            .iter()
            .map(|c| {
                let (outcome, message) = match &c.holds {
                    Holds::True => ("true", None),
                    Holds::False => ("false", None),
                    Holds::Failed(m) | Holds::Constant(m) => ("failed", Some(m)),
                    Holds::FailedAtInit(m) => ("failed_at_init", Some(m)),
                    Holds::Refused(m) => ("refused", Some(m)),
                    Holds::Unknown(m) => ("unknown", Some(m)),
                };
                json!({ "kind": c.kind.name(), "name": c.name, "location": c.location, "outcome": outcome, "message": message })
            })
            .collect();
        json!({ "checked": checked, "printed": self.printed, "error": self.error })
    }
}

/// An operator TLC's command line names as `-postCondition Mod!Op`: the root module extends
/// Mod, and once the check is done Op is evaluated before the cfg's `_POSSIBLE` predicates and
/// POSTCONDITIONs
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Operator {
    pub module: String,
    pub op: String,
}

impl Operator {
    /// Reads `Mod!Op` as TLC's command line does; an error is TLC's message for it
    pub fn parse(s: &str) -> Result<Self, String> {
        if !s.contains('!') {
            return Err(format!(
                "Module!Operator for postCondition required. Encountered: {s}"
            ));
        }
        // Java's String.split, which TLC splits it with, drops trailing empty parts
        let mut parts: Vec<&str> = s.split('!').collect();
        while parts.last() == Some(&"") {
            parts.pop();
        }
        let [module, op] = parts[..] else {
            return Err(format!(
                "Module!Operator for postCondition must be of the form module!operator. Encountered: {s}"
            ));
        };
        if module.is_empty() {
            return Err(format!(
                "Module name for postCondition required. Encountered: {s}"
            ));
        }
        if module.contains('.') {
            return Err(format!(
                "Module name for postCondition must not contain a dot. Encountered: {module}"
            ));
        }
        if op.contains('.') {
            return Err(format!(
                "Operator name for postCondition must not contain a dot. Encountered: {op}"
            ));
        }
        Ok(Self {
            module: module.to_string(),
            op: op.to_string(),
        })
    }
}

impl std::fmt::Display for Operator {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}!{}", self.module, self.op)
    }
}

/// What TLC checks once the check is done, as the cfg at `path` names it: its `_POSSIBLE`
/// predicates and its POSTCONDITIONs, in order; a cfg that does not parse names none here,
/// and the generator reports why
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Configured {
    pub possible: Vec<String>,
    pub postconditions: Vec<String>,
}

impl Configured {
    pub fn read(path: &std::path::Path) -> Self {
        let names =
            |ns: &[warpspec_syntax::cfg::Name]| ns.iter().map(|n| n.as_str().to_string()).collect();
        warpspec_syntax::cfg::parse_file(path)
            .map(|c| Self {
                possible: names(&c.possible),
                postconditions: names(&c.postconditions),
            })
            .unwrap_or_default()
    }

    /// Whether anything is checked once the check is done
    pub fn any(&self) -> bool {
        !self.possible.is_empty() || !self.postconditions.is_empty()
    }
}

/// Where a `_POSSIBLE` predicate replayed after the search stopped TLC before the check's own
/// answer
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PossibleStop {
    /// On an initial state, which TLC evaluates it on before it writes any state to `-dump`
    Init,
    /// In its search, or where warpspec cannot tell, so what TLC had written by then is not
    /// known
    Unknown,
}

/// Which search-time `_POSSIBLE` evaluations TLC made before a check stopped
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessScope {
    /// Computing or checking the initial states, which TLC evaluates them on as it computes
    /// each, in an order warpspec does not know
    InitialStates,
    /// Its search, past every initial state, which the witness log follows
    Search,
}

/// Which post-run phases apply to a check
///
/// Search-time `_POSSIBLE` witness replay checks what TLC evaluated during `Init` and `Next`,
/// before trace reconstruction (`draft.rebuild`), `ALIAS`, `-view`, `-dumpTrace`, or
/// post-search `POSTCONDITION`s. Post-search finalizers (`-postCondition`, `-dumpTrace`,
/// `_Possible!_CheckName`, and cfg `POSTCONDITION`s) run only when the check finished without
/// a search error or trace rebuild error
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Plan {
    /// Neither search-time witness replay nor post-search finalizers apply
    None,
    /// Replay only the search-time `_POSSIBLE` prefix up to where the check stopped, skipping
    /// all post-search finalizers (postconditions, `_Counts` output, and trace dumps)
    WitnessOnly(WitnessScope),
    /// Replay search-time `_POSSIBLE` predicates (when configured) and, if clean, run the
    /// post-search finalizers
    WitnessAndFinalizers,
}

impl Plan {
    /// Decides which phases apply for a check in `mode` that ended with `verdict`
    ///
    /// `has_possible` is whether the cfg names any `_POSSIBLE` predicate; `has_finalizers` is
    /// whether the mode checks postconditions and any `_POSSIBLE`, cfg `POSTCONDITION`,
    /// `-postCondition`, or `-dumpTrace` is configured; `rebuild_failed` is whether TLC fails
    /// rebuilding the counterexample's last step (which aborts post-search finalizers, while
    /// search-time `_POSSIBLE` witness replay still runs)
    pub fn for_run(
        mode: Mode,
        verdict: &Verdict,
        has_possible: bool,
        has_finalizers: bool,
        rebuild_failed: bool,
        then_deadlocked: bool,
    ) -> Self {
        if has_finalizers && !rebuild_failed && finalizers_follow(mode, verdict, then_deadlocked) {
            return Self::WitnessAndFinalizers;
        }
        match witness_scope(mode, verdict, has_possible) {
            Some(scope) => Self::WitnessOnly(scope),
            None => Self::None,
        }
    }
}

/// What a check does once its search ends, decided by its verdict alone. The totals only say
/// how far the search counted: a continued search cut off at a runtime effect ends with TLC's
/// own verdict where the ordered replay placed one first, a deadlock or an evaluation error,
/// and TLC prints that verdict's trace and checks what follows it as it would without the
/// effect
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AfterSearch {
    /// The check stopped with no answer of TLC's, so there is no trace to print through the
    /// ALIAS or `-view`, nothing to dump and no `_POSSIBLE` or POSTCONDITION to check
    Nothing,
    /// Print the trace through the ALIAS or `-view` and render its dumps, and take the
    /// replay and finalizers `Plan` gives. warpspec's own encoding limit is among these: a
    /// search that stops there prints its trace as TLC's states, and a `_POSSIBLE` predicate
    /// TLC evaluated first may stop TLC before it. A continued search keeps no such trace and
    /// takes no `_POSSIBLE` predicate or dump
    Format(Plan),
}

impl AfterSearch {
    /// Decides it for a check in `mode` that ended with `verdict`, the arguments past it as
    /// [`Plan::for_run`] takes them
    pub fn for_run(
        mode: Mode,
        verdict: &Verdict,
        has_possible: bool,
        has_finalizers: bool,
        rebuild_failed: bool,
        then_deadlocked: bool,
    ) -> Self {
        match verdict {
            Verdict::Stopped(_) => Self::Nothing,
            Verdict::Passed(_)
            | Verdict::Simulated
            | Verdict::Violated { .. }
            | Verdict::PropertyViolated { .. }
            | Verdict::LivenessViolated { .. }
            | Verdict::Deadlock
            | Verdict::PostconditionFailed { .. }
            | Verdict::Violations { .. }
            | Verdict::Error(_)
            | Verdict::EncodingLimit(_)
            | Verdict::Built
            | Verdict::Paused { .. } => Self::Format(Plan::for_run(
                mode,
                verdict,
                has_possible,
                has_finalizers,
                rebuild_failed,
                then_deadlocked,
            )),
        }
    }
}

/// Whether TLC runs the post-search finalizers once a check in `mode` ends with `verdict`,
/// after which `then_deadlocked` says TLC checked the state whose expansion raised for a
/// deadlock too. The rule is [`finalization::finalizers_follow`]'s; this only classifies the
/// verdict
pub(crate) fn finalizers_follow(mode: Mode, verdict: &Verdict, then_deadlocked: bool) -> bool {
    let check_mode = match mode {
        Mode::Exhaustive => CheckMode::Bfs,
        Mode::Dfid => CheckMode::Dfid,
        Mode::Simulate => CheckMode::Simulate,
    };
    let end = match verdict {
        Verdict::Passed(_)
        | Verdict::Simulated
        | Verdict::Violated { .. }
        | Verdict::PropertyViolated { .. }
        | Verdict::Deadlock => CheckEnd::Answered,
        // TLC's -continue runs them after searching past its violations, or after the failure
        // it stops at as it would without -continue
        Verdict::Violations { found, .. } => {
            return found
                .tlc_stop()
                .is_none_or(|stop| finalizers_follow(mode, &stop.failure.verdict(), false));
        }
        // `apply_finalizers` refuses this case cleanly rather than diverging on TLC's
        // partial-state / constant-postcondition behavior
        Verdict::Error(EvalError::InitIncomplete(_)) => CheckEnd::InitIncomplete,
        Verdict::Error(e) => CheckEnd::Raised {
            before_deadlock: e.raised_before_deadlock(),
            then_deadlocked,
        },
        Verdict::LivenessViolated { .. } => CheckEnd::LivenessViolated,
        Verdict::PostconditionFailed { .. }
        | Verdict::EncodingLimit(_)
        | Verdict::Stopped(_)
        | Verdict::Built
        | Verdict::Paused { .. } => CheckEnd::Unanswered,
    };
    finalization::finalizers_follow(check_mode, end)
}

/// Which search-time `_POSSIBLE` prefix TLC evaluated before `verdict`, when the cfg names
/// `_POSSIBLE` predicates in a mode that runs them
pub fn witness_scope(mode: Mode, verdict: &Verdict, has_possible: bool) -> Option<WitnessScope> {
    if !has_possible || mode != Mode::Exhaustive {
        return None;
    }
    match verdict {
        Verdict::Passed(_)
        | Verdict::Violated { .. }
        | Verdict::PropertyViolated { .. }
        | Verdict::Deadlock
        | Verdict::LivenessViolated { .. } => Some(WitnessScope::Search),
        // TLC's breadth-first search evaluated the _POSSIBLE predicates on each initial state
        // as it computed it, and on every successor it met, before the error it stopped with
        Verdict::Error(e) => match e.possible_before() {
            PossibleBefore::Nothing => None,
            PossibleBefore::InitialStates => Some(WitnessScope::InitialStates),
            PossibleBefore::Search => Some(WitnessScope::Search),
        },
        // warpspec's limit on an invariant has no TLC error to order the predicates against;
        // one met computing a successor or checking liveness comes after every state the
        // search met before it, whose predicates may stop TLC first
        Verdict::EncodingLimit(OverflowSite::Invariant(_)) => None,
        Verdict::EncodingLimit(OverflowSite::Next { .. } | OverflowSite::LivenessAtom(_)) => {
            Some(WitnessScope::Search)
        }
        _ => None,
    }
}

/// Replays only the search-time `_POSSIBLE` witness prefix up to `scope`, without running any
/// post-search finalizers (postconditions, `_Counts` output, or trace dumps)
///
/// Returns `true` when replay found an earlier failure or could not determine whether TLC
/// stopped before the check's later verdict (having replaced `verdict` and cleared the later
/// trace, rebuild error, totals, and dumps), and `false` when every replayed predicate held
/// cleanly so the check's own verdict and rebuild error stand
pub fn replay_witnesses(
    check: &AfterCheck,
    scope: WitnessScope,
    possible_log: Option<&std::path::Path>,
    draft: &mut Draft,
    verdict: &mut Verdict,
) -> Result<bool, Stop> {
    let mut req = request(possible_log, draft, verdict, check.flags.workers.get() == 1);
    check.startup_request(&mut req);
    // the witness log's states are read as the model read them
    if let Some(s) = &check.stored_sets {
        req["stored_sets"] = serde_json::json!(s);
    }
    if let Some(regs) = &check.regs {
        req["regs"] = json!(regs);
    }
    req["witness_only"] = match scope {
        WitnessScope::InitialStates => "initial_states",
        WitnessScope::Search => "search",
    }
    .into();
    let mut no_dumps = Vec::new();
    match evaluate(check, &req, After::Witness) {
        Ok((report, _)) => {
            if let Some(e) = report.init_failure() {
                fail_at_init(e, &mut no_dumps, draft, verdict);
                draft.postcondition = Some(report);
                Ok(true)
            } else if let Some(why) = report.stopped_search().or_else(|| report.unknown()) {
                stop_before(why, &mut no_dumps, draft, verdict);
                draft.postcondition = Some(report);
                Ok(true)
            } else {
                Ok(false)
            }
        }
        Err(EvalFailure::Generator(stop)) => Err(stop),
        Err(EvalFailure::Failed(e)) => {
            stop_before(
                format!(
                    "the _POSSIBLE predicates could not be replayed ({e}), so whether TLC stopped evaluating them before what the check found is not known"
                ),
                &mut no_dumps,
                draft,
                verdict,
            );
            draft.postcondition = Some(PostconditionReport {
                error: Some(e),
                ..PostconditionReport::default()
            });
            Ok(true)
        }
    }
}

/// The stop for a check whose POSTCONDITIONs or `_POSSIBLE` checks TLC runs over an incomplete
/// initial state: TLC invokes `doPostCondition` there, where constant postconditions exit 151,
/// `_TLCTraceSilent` fails without `-continue`, and `CounterExample` references fail on the
/// partial state (`y = null`), so the check stops rather than diverge from TLC
fn over_incomplete_init() -> Stop {
    Stop::unsupported("an incomplete initial state with POSTCONDITION or _POSSIBLE is not supported, because TLC runs postconditions over the partial initial state")
        .with_hint("fix the incomplete initial state, or remove POSTCONDITION and _POSSIBLE from the cfg")
}

/// Replays search-time `_POSSIBLE` predicates (when configured) and, if clean, evaluates the
/// post-search finalizers (`-postCondition`, `-dumpTrace`, `_Possible!_CheckName`, and cfg
/// `POSTCONDITION`s) over the finished check, putting what they came to into `draft` and,
/// when the check found nothing else, `verdict`. The rendered `dumps` are written among the
/// command line's POSTCONDITIONs, as TLC writes them, and taken from `dumps` once the
/// evaluation has written those it reached. `possible_log` is where the run wrote what the
/// cfg's `_POSSIBLE` predicates are counted over, when it names any; a `_POSSIBLE` predicate
/// that fails on an initial state is TLC's error before whatever the check found after them
pub fn apply_finalizers(
    post: &mut Option<warpspec_abi::effect_gate::PostconditionRun>,
    diagnostics: &crate::runner::Diagnostics,
    check: &AfterCheck,
    possible_log: Option<&std::path::Path>,
    dumps: &mut Vec<Rendered>,
    draft: &mut Draft,
    verdict: &mut Verdict,
) -> Result<(), Stop> {
    if matches!(verdict, Verdict::Error(EvalError::InitIncomplete(_)))
        || matches!(
            verdict,
            Verdict::Violations { found, .. }
                if found.init_stop().is_some_and(|f| {
                    matches!(f.failure, crate::outcome::Failure::InitIncomplete(_))
                })
        )
    {
        return Err(over_incomplete_init());
    }
    // TLC passes the trace to the deadlock its -continue stops at as CounterExample, which
    // an empty one would contradict
    if matches!(draft.stopped_bfs, Some(StopTotals::Interrupted(_)))
        && matches!(verdict, Verdict::Deadlock)
        && draft.trace.is_none()
    {
        return Err(Stop::unsupported("the continued search has no trace it could verify, within --trace-limit, to the deadlock its POSTCONDITION reads as CounterExample, so it stops without a verdict",
        )
        .with_hint("raise --trace-limit, or run without --continue"));
    }
    // TLC also runs the POSTCONDITIONs when Next raises before generating any successor with
    // deadlock checking on, passing the trace to that state as CounterExample (console |-> FALSE),
    // which an empty one would contradict
    if draft.then_deadlocked && matches!(verdict, Verdict::Error(_)) && draft.trace.is_none() {
        return Err(Stop::unsupported("the search has no trace it could verify, within --trace-limit, to the error whose POSTCONDITION reads it as CounterExample, so it stops without a verdict",
        )
        .with_hint("raise --trace-limit"));
    }
    let mut req = request(possible_log, draft, verdict, check.flags.workers.get() == 1);
    check.startup_request(&mut req);
    // the witness log's states are read as the model read them
    if let Some(s) = &check.stored_sets {
        req["stored_sets"] = serde_json::json!(s);
    }
    if let Some(regs) = &check.regs {
        req["regs"] = json!(regs);
    }
    if let (Some(dump), Some(stage)) = (&diagnostics.dump, &diagnostics.dump_stage)
        && stage.is_file()
    {
        req["state_dump"] = json!([dump.path, stage]);
    }
    req["dumps"] = dumps
        .iter()
        .map(|r| {
            let path = &r.dump.path;
            json!({
                "format": r.dump.format,
                "after": r.dump.after_postconditions,
                "path": std::path::absolute(path).unwrap_or_else(|_| path.clone()),
                "shown": path.display().to_string(),
                "text": r.text.as_ref().ok(),
                "error": r.text.as_ref().err(),
            })
        })
        .collect();
    let wrote_trace = draft.finalizer_writes.paths().next().is_some();
    let phase = warpspec_gen::Finalizer::Post(post, &mut draft.finalizer_writes);
    let report = match evaluate(check, &req, After::Finalizer(phase)) {
        Ok((r, written)) => {
            // the evaluation wrote each dump it reached, among the POSTCONDITIONs, and TLC
            // stopped before the others
            draft.trace_dumps = written
                .into_iter()
                .filter_map(|(i, error)| {
                    let d = &dumps.get(i)?.dump;
                    Some(Written {
                        format: d.format,
                        path: d.path.clone(),
                        announced: error.is_none(),
                        error,
                    })
                })
                .collect();
            dumps.clear();
            r
        }
        Err(EvalFailure::Generator(stop)) => return Err(stop),
        Err(EvalFailure::Failed(e)) => {
            // the evaluation writes them among the POSTCONDITIONs, and checks each can be
            // written as TLC's would, so none is written when it could not run
            draft.trace_dumps = (dumps.drain(..))
                .map(|r| Written {
                    format: r.dump.format,
                    path: r.dump.path,
                    error: Some(format!(
                        "the POSTCONDITIONs that write it could not be evaluated: {e}"
                    )),
                    announced: false,
                })
                .collect();
            PostconditionReport {
                error: Some(e),
                ..PostconditionReport::default()
            }
        }
    };
    let finished_clean = matches!(verdict, Verdict::Passed(_) | Verdict::Simulated);
    // TLC may have stopped on a predicate before the violation the search found, which is
    // then not TLC's verdict; a -continue search's violations stand, its refusal reported.
    // Tier 0 already evaluated the predicates during search, so only compiled witness-log
    // replay can preempt a search verdict here
    let needs_witness_replay = possible_log.is_some() && draft.possible_registers.is_none();
    let found_unknown = match verdict {
        Verdict::Passed(_) | Verdict::Simulated | Verdict::Violations { .. } => None,
        _ if !needs_witness_replay => None,
        _ => report.unknown().or_else(|| {
            possible_log.and(report.error.as_ref()).map(|e| {
                format!(
                    "the _POSSIBLE predicates could not be replayed ({e}), so whether TLC stopped evaluating them before what the check found is not known"
                )
            })
        }),
    };
    if let Some(e) = report.init_failure() {
        fail_at_init(e, dumps, draft, verdict);
    } else if let Some(why) = report.stopped_search().or(found_unknown) {
        // TLC would have stopped at that state, before whatever the search went on to find
        stop_before(why, dumps, draft, verdict);
    } else if wrote_trace && let Some(reason) = report.refusal() {
        *verdict = Verdict::Stopped(Stop::unsupported(reason));
    } else if let Some(c) = report.constant_error() {
        let msg = match &c.holds {
            Holds::Constant(m) => m.clone(),
            _ => unreachable!("constant_error returns Holds::Constant"),
        };
        if draft.mode == Mode::Simulate {
            if finished_clean {
                *verdict = Verdict::Stopped(Stop::new(StopKind::Config, msg));
            }
        } else if finished_clean {
            *verdict = Verdict::PostconditionFailed {
                kind: c.kind,
                postcondition: c.name.clone(),
                message: msg,
                constant: true,
                stats: verdict.stats().cloned().map(Box::new),
            };
        } else if let Verdict::Violations { found, after, .. } = verdict
            && found.tlc_stop().is_none()
        {
            *after = AfterContinue::Constant;
        }
    } else if finished_clean {
        if let Some(c) = report.failed() {
            *verdict = Verdict::PostconditionFailed {
                kind: c.kind,
                postcondition: c.name.clone(),
                message: c.tlc_error().unwrap_or_default(),
                constant: false,
                stats: verdict.stats().cloned().map(Box::new),
            };
        } else if let Some(r) = report.refusal() {
            *verdict = Verdict::Stopped(Stop::unsupported(r).with_hint(SEARCH_FOUND_NO_ERROR));
        }
    } else if let Verdict::Violations { found, after, .. } = verdict
        && found.tlc_stop().is_none()
    {
        // TLC's -continue searched past its violations to the end, so the POSTCONDITIONs
        // decide its exit as they do a clean finish's; the violations stay reported
        *after = if report.failed().is_some() {
            AfterContinue::Failed
        } else if report.refusal().is_some() {
            AfterContinue::Refused
        } else {
            AfterContinue::Held
        };
    }
    draft.postcondition = Some(report);
    Ok(())
}

/// Drops counterexample, trace-formatting, rebuild, dump, and stop-total artifacts from a
/// later stop that TLC never reached (or may not have reached) because a `_POSSIBLE`
/// predicate stopped earlier
fn clear_later_result(dumps: &mut Vec<Rendered>, draft: &mut Draft) {
    // retain the tickets until publication can cancel the complete batch
    draft.pending_writes = Default::default();
    draft.clear_verdict_outputs();
    dumps.clear();
}

/// TLC stops computing the initial states with error `e`, before anything the check found
/// after them: no counterexample is printed or dumped; `gen/src/possible.rs` emits `InitFails`
/// only when every initial state fails with the same error and none are pruned, so TLC always
/// stops at the first initial state (`depth 1, 1 generated, 0 distinct, 0 queued`)
fn fail_at_init(e: EvalError, dumps: &mut Vec<Rendered>, draft: &mut Draft, verdict: &mut Verdict) {
    *verdict = Verdict::Error(e);
    draft.possible_stop = Some(PossibleStop::Init);
    clear_later_result(dumps, draft);
    if draft.mode == Mode::Exhaustive {
        draft.stopped_bfs = Some(crate::outcome::StopTotals::Compiled(
            crate::outcome::BfsTotals {
                depth: 1,
                generated: 1,
                distinct: 0,
                queue: 0,
                init: None,
            },
        ));
    }
}

/// TLC may stop on a `_POSSIBLE` predicate before what the check found, for `why`, so the
/// check stops with no verdict and none of the counterexamples it found
fn stop_before(why: String, dumps: &mut Vec<Rendered>, draft: &mut Draft, verdict: &mut Verdict) {
    *verdict = Verdict::Stopped(
        Stop::unsupported(why)
            .with_hint("remove the _POSSIBLE entry from the cfg to check the model without it"),
    );
    draft.possible_stop = Some(PossibleStop::Unknown);
    clear_later_result(dumps, draft);
}

/// What the generator reads: `{"counters", "stats", "stats_unknown", "missing",
/// "counterexample", "possible_log"}`, to which `apply` adds the generation's I/O record as
/// `assumed_io`
fn request(
    possible_log: Option<&std::path::Path>,
    draft: &Draft,
    verdict: &Verdict,
    one_worker: bool,
) -> Value {
    let stopped = draft
        .stopped_bfs
        .as_ref()
        .and_then(crate::outcome::StopTotals::exact)
        .filter(|_| one_worker && draft.backend == Some("cpu"));
    let mut unknown = json!({});
    let (counters, stats, missing) = match (draft.mode, verdict) {
        (Mode::Simulate, _) => match draft.simulation.as_ref().and_then(|s| s.run.as_ref()) {
            Some(r) => {
                let (stats, why) = simulation_stats(r);
                unknown = why;
                // TLC's simulator counts no distinct states and keeps no queue
                let duration = r.seconds as i64;
                (json!({ "diameter": 0, "duration": duration }), stats, None)
            }
            None => (
                json!({}),
                Value::Null,
                Some("the simulation reported no counts"),
            ),
        },
        // a --continue search runs to its end, so its counts are TLC's too, and so does a
        // breadth-first search whose liveness check, run once it ended, failed
        (_, Verdict::Passed(s) | Verdict::Violations { stats: s, .. }) => {
            let (counters, stats) = bfs_counts(s);
            (counters, stats, None)
        }
        (Mode::Exhaustive, Verdict::LivenessViolated { stats: Some(s), .. }) => {
            let (counters, stats) = bfs_counts(s);
            (counters, stats, None)
        }
        // TLC's worker raised before any successor and then ran its deadlock path, which
        // evaluates the POSTCONDITION over the totals where the error stopped it
        (Mode::Exhaustive, Verdict::Error(_))
            if draft.then_deadlocked
                && let Some(StopTotals::Tier0(t) | StopTotals::Compiled(t)) =
                    &draft.stopped_bfs
                && let Some(init) = t.init =>
        {
            let (counters, stats) = stop_counts(t, init.generated, draft.timings.search_s);
            (counters, stats, None)
        }
        // TLC's -continue stopped where the ordered search placed it, with its totals there
        (Mode::Exhaustive, _) if let Some(StopTotals::Interrupted(stop)) = &draft.stopped_bfs => {
            match stop.totals.init {
                Some(init) => {
                    let (counters, stats) =
                        stop_counts(&stop.totals, init.generated, draft.timings.search_s);
                    (counters, stats, None)
                }
                None => (
                    json!({}),
                    Value::Null,
                    Some(
                        "the continued search stopped before it counted Init's states as TLC does",
                    ),
                ),
            }
        }
        (
            Mode::Exhaustive,
            Verdict::Deadlock | Verdict::Violated { .. } | Verdict::PropertyViolated { .. },
        ) if let Some(t) = stopped => {
            let duration = draft.timings.search_s as i64;
            let counters = json!({"distinct":t.distinct, "generated":t.generated, "diameter":t.depth, "queue":t.queue, "duration":duration});
            let stats = t.init.map_or(Value::Null, |init| {
                let mut stats = counters.clone();
                stats["initial"] = json!(init.generated);
                stats["worker"] = json!(0);
                stats
            });
            (counters, stats, None)
        }
        _ => (
            json!({}),
            Value::Null,
            Some(
                "warpspec does not count the states a search explored before a violation stopped it as TLC does",
            ),
        ),
    };
    let possible_registers = match &draft.possible_registers {
        None => Value::Null,
        Some(warpspec_interp::PossibleRegisters::Foreign) => Value::String("foreign".into()),
        Some(warpspec_interp::PossibleRegisters::Counts { explorer, idle }) => json!({
            "explorer": explorer,
            "idle": idle,
        }),
    };
    // `TLCGet("config")` is the generator's own (`GenFlags`), as each generator run is given it
    json!({
        "counters": counters,
        "stats": stats,
        "stats_unknown": unknown,
        "missing": missing,
        "counterexample": counter_example(draft, verdict),
        "possible_log": possible_log.map(|p| p.display().to_string()),
        "possible_registers": possible_registers,
    })
}

/// The hint on a refused POSTCONDITION after a search that found no error
const SEARCH_FOUND_NO_ERROR: &str = "the search itself found no error; remove the POSTCONDITION or _POSSIBLE entry from the cfg to check the model without it";

/// The fields of TLC's simulator's `TLCGet("stats")` that count what its walks did, which
/// warpspec's walks do not reproduce, each with why. TLC picks an action, then a successor of
/// it, with its own generator, and counts only the successors of the actions it tried, while
/// warpspec draws among all of Next's successors with its own: even on one worker with the same
/// seed the behaviors, their lengths and the states generated differ, so these are unknown
/// rather than warpspec's own numbers posing as TLC's
const SIMULATION_UNKNOWN: [(&str, &str); 5] = [
    (
        "generated",
        "TLC's simulator counts the successors of the actions it picks at random, which warpspec's walks do not reproduce",
    ),
    (
        "levelmean",
        "TLC's simulator folds the lengths of the behaviors it picks at random, which warpspec's walks do not reproduce",
    ),
    (
        "levelvariance",
        "TLC's simulator folds the lengths of the behaviors it picks at random, which warpspec's walks do not reproduce",
    ),
    (
        "behavior",
        "TLC's record of the actions its worker took in the behavior it walked last, which warpspec does not keep",
    ),
    (
        "actions",
        "TLC's statistics of the actions its simulation took, which warpspec does not keep",
    ),
];

/// TLC's simulator's `TLCGet("stats")` (`Simulator.getStatistics`) for run `r`: the fields it
/// gives as TLC counts them, and why it cannot give each other field of TLC's record
/// ([`SIMULATION_UNKNOWN`])
fn simulation_stats(r: &crate::outcome::SimRun) -> (Value, Value) {
    let duration = r.seconds as i64;
    let mut stats = json!({
        "duration": duration,
        "worker": 0,
        "distinct": -1,
        "distinctvalues": -1,
        "retries": -1,
    });
    let mut unknown: serde_json::Map<String, Value> = SIMULATION_UNKNOWN
        .iter()
        .map(|&(field, why)| (field.to_string(), Value::from(why)))
        .collect();
    match r.failing_trace {
        // a failure stops TLC after however many behaviors its walks reached, which differ
        // from warpspec's, so only a simulation that walked them all knows the count
        Some(_) => {
            unknown.insert(
                "traces".into(),
                Value::from(
                    "TLC's simulator counts the behaviors it walked before one failed, which warpspec's walks do not reproduce",
                ),
            );
        }
        None => stats["traces"] = Value::from(r.traces_completed),
    }
    (stats, Value::Object(unknown))
}

/// `TLCGet`'s counters and `TLCGet("stats")` for a search that ran to the end
fn bfs_counts(s: &Stats) -> (Value, Value) {
    let duration = s.search.seconds as i64;
    (
        json!({
            "distinct": s.distinct,
            "generated": s.generated,
            "diameter": s.depth,
            "queue": 0,
            "duration": duration,
        }),
        json!({
            "distinct": s.distinct,
            "generated": s.generated,
            "diameter": s.depth,
            "queue": 0,
            "duration": duration,
            "initial": s.search.init.generated,
            "worker": 0,
        }),
    )
}

/// `TLCGet`'s counters and `TLCGet("stats")` where TLC's `-continue` stopped at `t`, after
/// `initial` states Init generated and `seconds` of search
fn stop_counts(t: &crate::outcome::BfsTotals, initial: u64, seconds: f64) -> (Value, Value) {
    let duration = seconds as i64;
    (
        json!({
            "distinct": t.distinct,
            "generated": t.generated,
            "diameter": t.depth,
            "queue": t.queue,
            "duration": duration,
        }),
        json!({
            "distinct": t.distinct,
            "generated": t.generated,
            "diameter": t.depth,
            "queue": t.queue,
            "duration": duration,
            "initial": initial,
            "worker": 0,
        }),
    )
}

/// The counterexample the check printed as `{"states": [{var: TLA+ text}], "actions":
/// [{"from", "to", "name"}]}`, or null for none. TLC builds the breadth-first search's from
/// the trace as printed, through the ALIAS, and the simulator's from the states
fn counter_example(draft: &Draft, verdict: &Verdict) -> Value {
    // a --continue search evaluates them once at the end, with none
    if matches!(
        verdict,
        Verdict::Passed(_) | Verdict::Simulated | Verdict::Violations { .. }
    ) {
        return Value::Null;
    }
    let steps: Vec<&Value> = match (&draft.trace, &draft.lasso_trace) {
        (Some(t), _) => t.as_array().map(|a| a.iter().collect()).unwrap_or_default(),
        (None, Some(l)) => ["stem", "cycle"]
            .iter()
            .flat_map(|k| l.get(*k).and_then(Value::as_array).into_iter().flatten())
            .collect(),
        (None, None) => return Value::Null,
    };
    let simulate = draft.mode == Mode::Simulate;
    let states: Vec<Value> = steps
        .iter()
        .map(|s| match s.get("unaliased").filter(|_| simulate) {
            Some(u) => u["tla"].clone(),
            None => s["tla"].clone(),
        })
        .collect();
    let mut actions: Vec<Value> = steps
        .iter()
        .enumerate()
        .skip(1)
        .map(|(i, s)| json!({ "from": i, "to": i + 1, "name": s["action"] }))
        .collect();
    // TLC counts the step closing a lasso's cycle among its actions
    if draft.trace.is_none()
        && let Some(back) = draft.lasso_trace.as_ref().map(|l| &l["back_to"])
    {
        let last = steps.len();
        actions.push(match (back["action"].as_str(), back["state"].as_u64()) {
            (Some("Stuttering"), _) | (_, None) => {
                json!({ "from": last, "to": last, "stuttering": true })
            }
            (name, Some(to)) => json!({ "from": last, "to": to, "name": name }),
        });
    }
    let mut ce = json!({ "states": states, "actions": actions });
    // TLC's worker builds the counterexample after an error stopped the search (both without
    // -continue and under -continue when Next raised before any successor then deadlocked),
    // so marks it as not printed
    let after_error = (draft.then_deadlocked && matches!(verdict, Verdict::Error(_)))
        || matches!(
            (&draft.stopped_bfs, verdict),
            (Some(StopTotals::Interrupted(stop)), Verdict::Deadlock) if stop.raised.is_some()
        );
    if after_error {
        ce["console"] = Value::Bool(false);
    }
    ce
}

/// The generator's verdict on each POSTCONDITION, and what became of each dump it reached,
/// by its place in the request
fn evaluate(
    check: &AfterCheck,
    req: &Value,
    pass: After<'_>,
) -> Result<(PostconditionReport, Dumped), EvalFailure> {
    let scratch = check
        .cache
        .scratch("postcondition")
        .map_err(|e| format!("POSTCONDITION: {e:#}"))?;
    let input = scratch.path().join("run.json");
    let out = scratch.path().join("checked.json");
    std::fs::write(&input, req.to_string())
        .map_err(|e| format!("POSTCONDITION: write {}: {e}", input.display()))?;
    check.eval(pass, &input, &out)?;
    let text = std::fs::read_to_string(&out)
        .map_err(|e| format!("POSTCONDITION: read {}: {e}", out.display()))?;
    let v: Value = serde_json::from_str(&text)
        .map_err(|e| format!("POSTCONDITION: the generator's output: {e}"))?;
    let dumped = (v["dumps"].as_array().into_iter().flatten())
        .map(|d| {
            let i = d["index"]
                .as_u64()
                .ok_or_else(|| format!("POSTCONDITION: a dump the generator wrote: {d}"))?;
            Ok((i as usize, d["error"].as_str().map(str::to_string)))
        })
        .collect::<Result<_, String>>()?;
    Ok((parse(&v)?, dumped))
}

/// Each dump the generator reached, by its place in the request, and why it was not written
/// when it was not
type Dumped = Vec<(usize, Option<String>)>;

/// The generator's `{"results": [{name, location, outcome, message}], "printed": [line]}`
fn parse(v: &Value) -> Result<PostconditionReport, String> {
    let text = |r: &Value, k: &str| r[k].as_str().unwrap_or_default().to_string();
    let checked = v["results"]
        .as_array()
        .ok_or("POSTCONDITION: the generator's output has no results")?
        .iter()
        .map(|r| {
            let kind = match r["kind"].as_str() {
                Some("possible") => AfterKind::Possible,
                _ => AfterKind::Postcondition,
            };
            let holds = match r["outcome"].as_str() {
                Some("true") => Holds::True,
                Some("false") => Holds::False,
                Some("error") => Holds::Failed(text(r, "message")),
                Some("constant") => Holds::Constant(text(r, "message")),
                Some("init_error") => Holds::FailedAtInit(text(r, "message")),
                Some("refused") => Holds::Refused(text(r, "message")),
                Some("unknown") => Holds::Unknown(text(r, "message")),
                o => return Err(format!("POSTCONDITION: unknown outcome {o:?}")),
            };
            Ok(Checked {
                kind,
                name: text(r, "name"),
                location: text(r, "location"),
                holds,
            })
        })
        .collect::<Result<_, String>>()?;
    // each print as TLC lays it out, which a value wider than TLC's line breaks over lines
    let printed = v["printed"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(|p| p.as_str())
        .flat_map(|p| p.split('\n'))
        .map(str::to_string)
        .collect();
    Ok(PostconditionReport {
        checked,
        printed,
        error: None,
    })
}

/// The verdict once the interpreter could not evaluate a POSTCONDITION or `_POSSIBLE`
/// predicate, for `why`: a stop, except for a `--continue` search whose violations stand and
/// whose refusal is reported, as the compiled check reports it
fn refuse(why: String, verdict: &mut Verdict) {
    match verdict {
        Verdict::Passed(_) | Verdict::Simulated => {
            *verdict = Verdict::Stopped(Stop::unsupported(why).with_hint(SEARCH_FOUND_NO_ERROR));
        }
        Verdict::Violations { found, after, .. } if found.tlc_stop().is_none() => {
            *after = AfterContinue::Refused;
        }
        // TLC prints what each POSTCONDITION came to after the failure, which is not known
        Verdict::Violations { .. }
        | Verdict::Violated { .. }
        | Verdict::PropertyViolated { .. }
        | Verdict::LivenessViolated { .. }
        | Verdict::Deadlock
        | Verdict::PostconditionFailed { .. }
        | Verdict::Error(_)
        | Verdict::EncodingLimit(_)
        | Verdict::Built
        | Verdict::Paused { .. } => *verdict = Verdict::Stopped(Stop::unsupported(why)),
        // an earlier stop stands
        Verdict::Stopped(_) => {}
    }
}

/// The POSTCONDITIONs the interpreter ran itself, in TLC's schedule, into the report: what
/// each came to, the lines they printed, and the verdict TLC gives a clean finish whose
/// POSTCONDITION does not hold
pub(crate) fn apply_interpreted(
    post: &warpspec_interp::Postconditions,
    printed: Vec<String>,
    draft: &mut Draft,
    verdict: &mut Verdict,
) -> Result<(), Stop> {
    use warpspec_abi::finalization::{CheckKind, Disposition, FinalizerField};
    use warpspec_interp::{PostconditionHeld, Postconditions};
    let checked: Vec<Checked> = match post {
        // TLC ran none
        Postconditions::None | Postconditions::NotRun => return Ok(()),
        Postconditions::OverIncompleteInit => return Err(over_incomplete_init()),
        Postconditions::Unresolved {
            name,
            failure,
            disposition,
        } => match disposition {
            // the failing worker's handler catches the error and prints nothing
            Disposition::Swallow => return Ok(()),
            Disposition::Exit255 => {
                let (before, after) = failure.message_parts(FinalizerField::Postcondition);
                vec![Checked {
                    kind: AfterKind::Postcondition,
                    name: name.clone(),
                    location: String::new(),
                    holds: Holds::Constant(format!("{before}{name}{after}")),
                }]
            }
            Disposition::Exit151 | Disposition::Exit1 => {
                return Err(Stop::unsupported(format!(
                    "a POSTCONDITION {name} TLC cannot resolve ({failure:?}), which ends TLC's \
                     check as {disposition:?}"
                )));
            }
        },
        Postconditions::Ran { outcomes, .. } => outcomes
            .iter()
            .map(|o| Checked {
                kind: match o.kind {
                    CheckKind::Possible => AfterKind::Possible,
                    CheckKind::Postcondition => AfterKind::Postcondition,
                },
                name: o.name.clone(),
                location: o.at.clone(),
                holds: match &o.held {
                    PostconditionHeld::True => Holds::True,
                    PostconditionHeld::False => Holds::False,
                    PostconditionHeld::Failed { message, .. } => Holds::Failed(message.clone()),
                    PostconditionHeld::Refused(why) => Holds::Refused(why.clone()),
                },
            })
            .collect(),
    };
    let mut report = PostconditionReport {
        checked,
        printed,
        error: None,
    };
    if let Some(why) = report.refusal() {
        // a check with no answer publishes none of what the POSTCONDITIONs printed
        report.printed.clear();
        refuse(why, verdict);
        draft.postcondition = Some(report);
        return Ok(());
    }
    if matches!(verdict, Verdict::Passed(_)) {
        let stats = verdict.stats().cloned().map(Box::new);
        if let Some(c) = report.constant_error() {
            let Holds::Constant(message) = &c.holds else {
                unreachable!("constant_error finds a constant")
            };
            *verdict = Verdict::PostconditionFailed {
                kind: c.kind,
                postcondition: c.name.clone(),
                message: message.clone(),
                constant: true,
                stats,
            };
        } else if let Some(c) = report.failed() {
            *verdict = Verdict::PostconditionFailed {
                kind: c.kind,
                postcondition: c.name.clone(),
                message: c.tlc_error().unwrap_or_default(),
                constant: false,
                stats,
            };
        }
    }
    draft.postcondition = Some(report);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_first_postcondition_that_fails_is_tlcs_error() {
        let v = json!({
            "results": [
                {"name": "Ok", "location": "line 3, col 7 to line 3, col 10 of module M", "outcome": "true", "message": null},
                {"name": "Bad", "location": "line 4, col 8 to line 4, col 29 of module M", "outcome": "false", "message": null},
            ],
            "printed": ["<<\"stats\", 4>>"],
        });
        let r = parse(&v).unwrap();
        assert_eq!(r.failed().map(|c| c.name.as_str()), Some("Bad"));
        assert_eq!(
            r.lines(),
            [
                "<<\"stats\", 4>>",
                "Error: Postcondition Bad at line 4, col 8 to line 4, col 29 of module M is false."
            ]
        );
        assert_eq!(r.refusal(), None);
    }

    #[test]
    fn a_failed_evaluation_carries_its_message() {
        let v = json!({
            "results": [{"name": "P", "location": "line 6, col 9 to line 6, col 51 of module M", "outcome": "error", "message": "TLCGet(distinct) was undefined."}],
            "printed": [],
        });
        let r = parse(&v).unwrap();
        assert_eq!(
            r.lines(),
            [
                "Error: Evaluating postcondition P at line 6, col 9 to line 6, col 51 of module M failed.\nTLCGet(distinct) was undefined."
            ]
        );
    }

    #[test]
    fn a_refused_postcondition_names_its_reason() {
        let v = json!({
            "results": [{"name": "P", "location": "x", "outcome": "refused", "message": "TLCGet(\"stats\") in a POSTCONDITION: unknown"}],
            "printed": [],
        });
        let r = parse(&v).unwrap();
        assert_eq!(r.failed(), None);
        assert_eq!(
            r.refusal().as_deref(),
            Some("POSTCONDITION P: TLCGet(\"stats\") in a POSTCONDITION: unknown")
        );
    }

    /// Each verdict decides what follows the search, whatever totals the search left: only a
    /// stop with no answer of TLC's skips it, a deadlock runs the finalizers TLC runs after
    /// it, and an error or warpspec's own limit runs no finalizer
    #[test]
    fn the_verdict_alone_decides_what_follows_a_search() {
        use crate::outcome::parse_runner;
        let summary = |status: &str, violations: &str| {
            format!(
                r#"{{"init":1,"init_generated":1,"distinct":8,"generated_all":8,"depth":6,"seconds":0.01,"status":"{status}","violations":{violations}}}"#
            )
        };
        let inv = r#"[{"kind":"invariant","name":"NotTwo","states":1,"depth":3,"trace":[{"state":1},{"state":2},{"state":3}],"text":null}]"#;
        let violations = parse_runner(false, &summary("violations", inv), "").verdict;
        assert!(
            matches!(violations, Verdict::Violations { .. }),
            "{violations:?}"
        );
        let passed = parse_runner(true, &summary("ok", "[]"), "").verdict;
        assert!(matches!(passed, Verdict::Passed(_)), "{passed:?}");
        let next_limit = Verdict::EncodingLimit(OverflowSite::Next {
            action: Some("Next".into()),
            site: Some(3),
        });
        let cases = [
            (
                Verdict::Deadlock,
                AfterSearch::Format(Plan::WitnessAndFinalizers),
                AfterSearch::Format(Plan::None),
            ),
            (
                Verdict::Error(EvalError::InitView),
                AfterSearch::Format(Plan::WitnessOnly(WitnessScope::InitialStates)),
                AfterSearch::Format(Plan::None),
            ),
            (
                Verdict::Error(EvalError::Assumption("A".into())),
                AfterSearch::Format(Plan::None),
                AfterSearch::Format(Plan::None),
            ),
            (
                next_limit,
                AfterSearch::Format(Plan::WitnessOnly(WitnessScope::Search)),
                AfterSearch::Format(Plan::None),
            ),
            (
                Verdict::EncodingLimit(OverflowSite::Invariant("I".into())),
                AfterSearch::Format(Plan::None),
                AfterSearch::Format(Plan::None),
            ),
            (
                Verdict::Stopped(Stop::new(StopKind::Runner, "stopped")),
                AfterSearch::Nothing,
                AfterSearch::Nothing,
            ),
            (
                violations,
                AfterSearch::Format(Plan::WitnessAndFinalizers),
                AfterSearch::Format(Plan::None),
            ),
            (
                passed,
                AfterSearch::Format(Plan::WitnessAndFinalizers),
                AfterSearch::Format(Plan::None),
            ),
        ];
        for (verdict, configured, bare) in cases {
            assert_eq!(
                AfterSearch::for_run(Mode::Exhaustive, &verdict, true, true, false, false),
                configured,
                "{verdict:?}"
            );
            assert_eq!(
                AfterSearch::for_run(Mode::Exhaustive, &verdict, false, false, false, false),
                bare,
                "{verdict:?}"
            );
        }
    }

    #[test]
    fn rebuild_error_skips_finalizers_but_keeps_search_witness_replay() {
        let violated = Verdict::Violated {
            property: "I".into(),
        };
        assert_eq!(
            Plan::for_run(Mode::Exhaustive, &violated, true, true, true, false),
            Plan::WitnessOnly(WitnessScope::Search)
        );
        assert_eq!(
            Plan::for_run(Mode::Exhaustive, &violated, false, true, true, false),
            Plan::None
        );
        assert_eq!(
            Plan::for_run(Mode::Exhaustive, &violated, true, true, false, false),
            Plan::WitnessAndFinalizers
        );
        let init_err = Verdict::Error(EvalError::InitView);
        assert_eq!(
            Plan::for_run(Mode::Exhaustive, &init_err, true, true, false, false),
            Plan::WitnessOnly(WitnessScope::InitialStates)
        );
        let assume_err = Verdict::Error(EvalError::Assumption("A".into()));
        assert_eq!(
            Plan::for_run(Mode::Exhaustive, &assume_err, true, true, false, false),
            Plan::None
        );
        assert_eq!(
            Plan::for_run(Mode::Dfid, &violated, false, false, false, false),
            Plan::None
        );
    }
}
