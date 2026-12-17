//! The interpreter's side of TLC's schedule once its search ends
//! ([`warpspec_abi::finalization`]): the schedule decides which state is recovered, shown,
//! looked up or evaluated, and in what order, and this module evaluates each request on the
//! run's own machine, in the [`Context`] the request describes, so the run-state operators
//! read that request's frame and refuse where it gives them nothing
//!
//! Trace recovery itself stays the search's ([`crate::check`]): it reports each state it
//! recovers to the printer's cursor, which then asks for the rows due at that point

use std::cell::Cell;

use warpspec_abi::RaisedKind;
use warpspec_abi::finalization::{
    self as fin, AliasNext, CheckEnd, ConstantPostcondition, CounterexampleKind, Display,
    DisplayEnd, DisplayNext, ExactTotals, Held, InitialFailure, Lasso, LassoClose, LassoNext,
    Lookup, NoValues, PendingRecovery, PostNext, Resolved, RowSink, ShowRequest, Totals,
    TraceSource, WitnessAliases, WitnessEnd, reporting_diameter,
};
use warpspec_abi::trace_recovery::RecoveryFailureKind;
use warpspec_sema::hir::OpId;

use warpspec_abi::check_order::CheckMode;

use crate::check::{Ending, Raised, Stats, Stop, Verdict, stop};
use crate::error::{Fault, R};
use crate::eval::{Ctx, Machine, St};
use crate::execution::{Context, Counterexample, Final, Frame, TraceBinding};
use crate::list::List;
use crate::render::{ShownState, show_record, show_state};
use crate::value::Value;

/// One state of a printed trace as TLC shows it
#[derive(Clone, Debug, PartialEq)]
pub struct DisplayRow {
    /// The ALIAS's record printed in place of the state, or the state itself where TLC
    /// prints it raw
    pub shown: ShownState,
    /// How many of the run's prints precede this state's: TLC prints a state as soon as its
    /// ALIAS is evaluated, after whatever the walk and the ALIAS printed
    pub prints_before: usize,
}

/// The rows of a printed trace, which only the printer's schedule pushes
#[derive(Default)]
pub(crate) struct Rows(pub(crate) Vec<DisplayRow>);

impl RowSink for Rows {
    type Row = DisplayRow;
    fn push(&mut self, row: DisplayRow) {
        self.0.push(row);
    }
}

/// The witness ALIAS's value on one state of the counterexample
pub(crate) enum WitnessValue {
    Value(Value),
    /// It raised an error TLC's `Tool.evalAlias` catches, keeping an `_ALIASEvalError` record
    Raised,
}

/// The witness ALIAS's values, which only the witness schedule pushes
#[derive(Default)]
pub(crate) struct Values(Vec<WitnessValue>);

impl RowSink for Values {
    type Row = WitnessValue;
    fn push(&mut self, value: WitnessValue) {
        self.0.push(value);
    }
}

/// How one POSTCONDITION ended
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PostconditionOutcome {
    /// The name the cfg gives
    pub name: String,
    /// Where its definition is written, as TLC names it: `line a, col b to line c, col d of
    /// module M`
    pub at: String,
    pub held: PostconditionHeld,
}

/// What one POSTCONDITION came to
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PostconditionHeld {
    True,
    /// TLC's `Postcondition P at ... is false.`
    False,
    /// Evaluating it raised an error TLC raises too: TLC's `Evaluating postcondition P at ...
    /// failed.`, then the message
    Failed {
        message: String,
        raised: RaisedKind,
    },
    /// Startup kept its definition as a value, which TLC refuses before evaluating any:
    /// `The post condition P cannot be a constant.`
    Constant,
}

/// Whether and how TLC ran the POSTCONDITIONs
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Postconditions {
    /// The cfg names none
    None,
    /// TLC does not run them after a check that ended so
    NotRun,
    /// Those TLC evaluated, in the cfg's order, up to the first that did not hold, and how many
    /// of the run's prints, its last, they made
    Ran {
        outcomes: Vec<PostconditionOutcome>,
        prints: usize,
    },
    /// One of them is constant, which TLC's worker resolving them after a failure catches and
    /// reports nothing of, so none is evaluated and the check keeps its verdict
    Swallowed { constant: String },
}

/// How TLC's worker walk of the counterexample ended
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessOutcome {
    /// The check printed no failure whose worker walks a counterexample, or nothing reads it
    NotScheduled,
    /// The walk recovered the counterexample
    Ready,
    /// The walk failed as TLC's does, so no POSTCONDITION ran
    Failed(warpspec_abi::RecoveryFailureKind),
}

/// What TLC's finalizers did once the search was done
#[derive(Clone, Debug, PartialEq)]
pub struct Finalized {
    /// The ALIAS on each state of the printed trace TLC printed; none without an ALIAS or a
    /// trace
    pub alias: Option<Vec<DisplayRow>>,
    pub witness: WitnessOutcome,
    pub postconditions: Postconditions,
}

impl Finalized {
    /// Nothing finalized: no trace shown and no POSTCONDITION run
    pub(crate) fn nothing(postconditions: Postconditions) -> Self {
        Finalized {
            alias: None,
            witness: WitnessOutcome::NotScheduled,
            postconditions,
        }
    }
}

/// The cfg's ALIAS and POSTCONDITIONs, resolved for the run
pub(crate) struct Finalizers {
    pub(crate) alias: Option<OpId>,
    /// Each POSTCONDITION's name, definition and where it is written
    postconditions: Vec<(String, OpId, String)>,
}

impl Finalizers {
    /// The cfg's finalizers, none where it names neither an ALIAS nor a POSTCONDITION
    pub(crate) fn of(m: &Machine<'_>) -> Result<Option<Self>, Stop> {
        let plan = &m.prog.plan;
        if plan.alias.is_none() && plan.postconditions.is_empty() {
            return Ok(None);
        }
        let alias = match &plan.alias {
            None => None,
            Some(cfg) => Some(cfg.op.ok_or_else(|| {
                Stop::Unsupported(format!(
                    "an ALIAS {} that names no parameterless definition",
                    cfg.name
                ))
            })?),
        };
        let mut postconditions = Vec::with_capacity(plan.postconditions.len());
        for (k, cfg) in plan.postconditions.iter().enumerate() {
            let op = cfg.op.ok_or_else(|| {
                Stop::Unsupported(format!(
                    "a POSTCONDITION {} that names no parameterless definition",
                    cfg.name
                ))
            })?;
            let at = m.prog.postcondition_locations[k].clone().ok_or_else(|| {
                Stop::Unsupported(format!(
                    "a POSTCONDITION {} whose definition has no source location",
                    cfg.name
                ))
            })?;
            postconditions.push((cfg.name.clone(), op, at));
        }
        Ok(Some(Finalizers {
            alias,
            postconditions,
        }))
    }

    /// Whether the cfg names any POSTCONDITION
    pub(crate) fn has_postconditions(&self) -> bool {
        !self.postconditions.is_empty()
    }

    /// The row TLC's printer shows for `request` over `states`: the ALIAS's record
    pub(crate) fn show(
        &self,
        m: &Machine<'_>,
        request: ShowRequest<'_>,
        states: &[List<Value>],
    ) -> R<DisplayRow> {
        let op = self
            .alias
            .ok_or_else(|| Fault::unsupported("an ALIAS row with no ALIAS"))?;
        let value = match alias_on(m, op, request, states)? {
            AliasValue::Value(v) => v,
            AliasValue::Raised(f) => {
                return Err(Fault::unsupported(format!(
                    "an ALIAS that fails on a trace state, which TLC shows in its \
                     _ALIASEvalError field: {}",
                    f.message()
                )));
            }
        };
        let shown = match value {
            Value::Rec(fields, _) => {
                show_record(m.prog, &fields.snapshot_iter().cloned().collect::<Vec<_>>())?
            }
            // TLC shows any other value as the state itself (`IValue.toState` gives none),
            // which is refused rather than guessed
            _ => return Err(Fault::unsupported("an ALIAS whose value is not a record")),
        };
        Ok(DisplayRow {
            shown,
            prints_before: m.prints.borrow().len(),
        })
    }

    /// The witness ALIAS's value for `request` over `states`
    pub(crate) fn witness(
        &self,
        m: &Machine<'_>,
        request: ShowRequest<'_>,
        states: &[List<Value>],
    ) -> R<WitnessValue> {
        let op = self
            .alias
            .ok_or_else(|| Fault::unsupported("a witness ALIAS with no ALIAS"))?;
        Ok(match alias_on(m, op, request, states)? {
            AliasValue::Value(v) => WitnessValue::Value(v),
            AliasValue::Raised(_) => WitnessValue::Raised,
        })
    }

    /// TLC's `Tool.checkPostCondition` over `post`: every POSTCONDITION resolved, then each
    /// in the cfg's order, on no state, up to the first that does not hold
    pub(crate) fn postconditions<C>(
        &self,
        m: &Machine<'_>,
        post: fin::Postconditions<'_, C>,
        counterexample: Counterexample,
    ) -> R<Postconditions> {
        let count = self.postconditions.len();
        // TLC refuses a definition startup replaced by its value as it collects them (one
        // that failed to fold stays a definition)
        let resolved = match self
            .postconditions
            .iter()
            .position(|(_, op, _)| m.kept(*op))
        {
            Some(k) => Resolved::Constant(k),
            None => Resolved::Definitions,
        };
        let totals = post.totals();
        let before = m.prints.borrow().len();
        let mut evaluating = match post.resolve(count, resolved) {
            Ok(e) => e,
            Err(ConstantPostcondition::Raised(k)) => {
                let (name, _, at) = &self.postconditions[k];
                return Ok(Postconditions::Ran {
                    outcomes: vec![PostconditionOutcome {
                        name: name.clone(),
                        at: at.clone(),
                        held: PostconditionHeld::Constant,
                    }],
                    prints: 0,
                });
            }
            Err(ConstantPostcondition::Swallowed(k)) => {
                return Ok(Postconditions::Swallowed {
                    constant: self.postconditions[k].0.clone(),
                });
            }
        };
        let last = Final {
            counterexample,
            totals,
        };
        let mut out = Vec::with_capacity(count);
        while let Some(k) = evaluating.current() {
            let (name, op, at) = &self.postconditions[k];
            let outcome = |held| PostconditionOutcome {
                name: name.clone(),
                at: at.clone(),
                held,
            };
            let context = Context::Postcondition(last.clone());
            let r = m.in_context(context, || m.call_global(*op, &[], &None, &Ctx::CONSTANT));
            let held = match r {
                Ok(Value::Bool(true)) => {
                    out.push(outcome(PostconditionHeld::True));
                    Held::True
                }
                Ok(Value::Bool(false)) => {
                    out.push(outcome(PostconditionHeld::False));
                    Held::False
                }
                Ok(_) => {
                    return Err(Fault::unsupported(format!(
                        "a POSTCONDITION {name} whose value is not a Boolean"
                    )));
                }
                Err(f) if f.is_refusal() => return Err(f),
                Err(f) => {
                    let Some(raised) = Raised::of(&f).and_then(Raised::kind) else {
                        return Err(f);
                    };
                    out.push(outcome(PostconditionHeld::Failed {
                        message: f.message().to_string(),
                        raised,
                    }));
                    Held::Raised
                }
            };
            match evaluating.evaluated(held) {
                PostNext::Evaluate(e) => evaluating = e,
                PostNext::Done(_) => break,
            }
        }
        Ok(Postconditions::Ran {
            outcomes: out,
            prints: m.prints.borrow().len() - before,
        })
    }
}

/// The row of a state TLC prints raw
pub(crate) fn raw_row(m: &Machine<'_>, state: &List<Value>) -> R<DisplayRow> {
    let (text, vars, tla) = show_state(m.prog, state.iter().map(Some))?;
    Ok(DisplayRow {
        shown: ShownState { text, vars, tla },
        prints_before: m.prints.borrow().len(),
    })
}

/// What an ALIAS evaluated to
enum AliasValue {
    Value(Value),
    /// It raised an error TLC's `Tool.evalAlias` catches into an `_ALIASEvalError` field
    Raised(Fault),
}

/// The ALIAS `op` for `request` over `states`, in the frame the request describes
fn alias_on(
    m: &Machine<'_>,
    op: OpId,
    request: ShowRequest<'_>,
    states: &[List<Value>],
) -> R<AliasValue> {
    let k = request.state();
    let paired = request.paired();
    let (Some(state), Some(next)) = (states.get(k), states.get(paired)) else {
        return Err(Fault::unsupported(
            "an ALIAS request past the trace it shows",
        ));
    };
    let records = |len: usize| -> R<Vec<Value>> {
        states[..len.min(states.len())]
            .iter()
            .map(|s| m.state_record(s))
            .collect()
    };
    let trace = match request.trace() {
        TraceSource::Supplied(prefix) => TraceBinding::Supplied(records(prefix.len())?),
        TraceSource::WorkerLookup(at) => TraceBinding::Lookup(match at.lookup() {
            Lookup::Initial => Ok(vec![m.state_record(state)?]),
            Lookup::Stored => Ok(records(at.state() + 1)?),
            Lookup::Rebuilt => Err("a state the worker rebuilt by equality"),
        }),
    };
    let frame = Frame {
        trace,
        level: k as u64 + 1,
        successor_level: paired as u64 + 1,
        lookup_raised: Cell::new(false),
    };
    let cx = Ctx {
        cur: St::Full(state),
        next: St::Full(next),
        primed: false,
        enabled: false,
    };
    let (r, lookup_raised) = m.in_context(Context::Alias(frame), || {
        let r = m.call_global(op, &[], &None, &cx);
        let raised = matches!(&*m.context(), Context::Alias(f) if f.lookup_raised.get());
        (r, raised)
    });
    match r {
        Ok(v) => Ok(AliasValue::Value(v)),
        // TLC's own lookup raises where the interpreter has no state to give
        Err(f) if lookup_raised => Ok(AliasValue::Raised(f)),
        Err(f) if f.is_refusal() => Err(f),
        Err(f) => Ok(AliasValue::Raised(f)),
    }
}

/// The states of a temporal property's lasso, as TLC's liveness printer shows them
pub(crate) struct LassoStates {
    pub(crate) states: Vec<List<Value>>,
    /// How many come before the cycle
    pub(crate) stem: usize,
    pub(crate) close: LassoClose,
}

impl Finalizers {
    /// The row TLC prints for `request`: under the ALIAS, or the state itself without one
    fn row(
        &self,
        m: &Machine<'_>,
        request: ShowRequest<'_>,
        states: &[List<Value>],
    ) -> R<DisplayRow> {
        match self.alias {
            Some(_) => self.show(m, request, states),
            None => raw_row(m, &states[request.state()]),
        }
    }

    /// What the POSTCONDITIONs did where TLC runs none: nothing, or nothing for a cfg naming any
    pub(crate) fn not_run(&self) -> Postconditions {
        if self.has_postconditions() {
            Postconditions::NotRun
        } else {
            Postconditions::None
        }
    }

    /// Whether the cfg names an ALIAS
    pub(crate) fn has_alias(&self) -> bool {
        self.alias.is_some()
    }

    /// What TLC's finalizers did on a failure: the printed rows where an ALIAS shows them, the
    /// worker's walk as `witness` ended, and the POSTCONDITIONs on its counterexample over
    /// `states` with `totals`
    pub(crate) fn after_witness<'p, C: CounterexampleValues>(
        &self,
        m: &Machine<'_>,
        rows: Option<Rows>,
        witness: WitnessEnd<'p, C>,
        states: &[List<Value>],
        totals: Totals,
    ) -> R<Finalized> {
        let alias = rows.filter(|_| self.has_alias()).map(|r| r.0);
        let none = || self.not_run();
        let (witness, postconditions) = match witness {
            WitnessEnd::Ready(ce) => {
                let counterexample = match ce.kind() {
                    CounterexampleKind::RawStates(n) => {
                        Counterexample::States(records(m, &states[..n.min(states.len())])?)
                    }
                    CounterexampleKind::Aliased(_) => match ce.values().values() {
                        Some(values) => Counterexample::States(values),
                        None => Counterexample::Unreadable,
                    },
                    CounterexampleKind::Lasso { .. } => Counterexample::Lasso,
                    CounterexampleKind::Empty => Counterexample::Empty,
                };
                let post = match ce.postconditions(totals) {
                    Some(post) if self.has_postconditions() => {
                        self.postconditions(m, post, counterexample)?
                    }
                    _ => none(),
                };
                (WitnessOutcome::Ready, post)
            }
            WitnessEnd::Failed(f) => (WitnessOutcome::Failed(f.kind()), none()),
            WitnessEnd::NotScheduled => (WitnessOutcome::NotScheduled, none()),
        };
        Ok(Finalized {
            alias,
            witness,
            postconditions,
        })
    }

    /// TLC's finalizers on a failure on an initial state: its row, then the POSTCONDITIONs on
    /// its raw state where `failure` says they follow
    pub(crate) fn initial<'p>(
        &self,
        m: &Machine<'_>,
        failure: InitialFailure<'p>,
        state: &List<Value>,
        totals: Totals,
    ) -> R<Finalized> {
        let show = failure.show();
        let states = std::slice::from_ref(state);
        let row = match show.request() {
            Some(request) => self.show(m, request, states)?,
            None => raw_row(m, state)?,
        };
        let (row, witness) = show.shown(row);
        self.after_witness(m, Some(Rows(vec![row])), witness, states, totals)
    }

    /// TLC's liveness printer over `lasso`, then the POSTCONDITIONs on its raw states
    pub(crate) fn lasso<'p>(
        &self,
        m: &Machine<'_>,
        lasso: Lasso<'p>,
        states: &[List<Value>],
        totals: Totals,
    ) -> R<Finalized> {
        let mut display = lasso.display(Rows::default());
        loop {
            match display.next() {
                LassoNext::Show(pending) => {
                    let row = self.row(m, pending.request(), states)?;
                    display = pending.shown(row);
                }
                LassoNext::Done(rows, witness) => {
                    return self.after_witness(m, Some(rows), witness, states, totals);
                }
            }
        }
    }

    /// The witness ALIAS on each state of the worker's counterexample over `states`
    pub(crate) fn witness_aliases<'p>(
        &self,
        m: &Machine<'_>,
        mut aliases: WitnessAliases<'p, Values>,
        states: &[List<Value>],
    ) -> R<WitnessEnd<'p, Values>> {
        loop {
            match aliases.next() {
                AliasNext::Evaluate(pending) => {
                    let value = self.witness(m, pending.request(), states)?;
                    aliases = pending.evaluated(value);
                }
                AliasNext::Done(end) => return Ok(end),
            }
        }
    }
}

/// The values a counterexample holds of its own, which only the witness ALIAS gives
pub(crate) trait CounterexampleValues {
    /// The values, none where the ALIAS raised on any state
    fn values(&self) -> Option<Vec<Value>>;
}

impl CounterexampleValues for Values {
    fn values(&self) -> Option<Vec<Value>> {
        self.0
            .iter()
            .map(|v| match v {
                WitnessValue::Value(v) => Some(v.clone()),
                WitnessValue::Raised => None,
            })
            .collect()
    }
}

impl CounterexampleValues for NoValues {
    fn values(&self) -> Option<Vec<Value>> {
        Some(Vec::new())
    }
}

/// The records of `states`, as `Trace` and `CounterExample` hold them
fn records(m: &Machine<'_>, states: &[List<Value>]) -> R<Vec<Value>> {
    states.iter().map(|s| m.state_record(s)).collect()
}

/// TLC's printer over a finite trace, driven by the search's own recovery walk: the walk
/// reports each state it recovers, and the printer shows the rows due once it has
pub(crate) struct Printer<'f, 'p> {
    finalizers: &'f Finalizers,
    states: &'f [List<Value>],
    at: Option<PrinterAt<'p>>,
    /// The prints and register writes its rows made, which are not the walk's effects
    made: Cell<(usize, u64)>,
}

enum PrinterAt<'p> {
    /// Waiting on a recovery the walk has not reported yet
    Waiting(PendingRecovery<'p, Rows>),
    Ended(DisplayEnd<'p, Rows>),
}

impl<'f, 'p> Printer<'f, 'p> {
    /// The printer over `states` from its start, having shown what it shows before any
    /// recovery
    pub(crate) fn start(
        m: &Machine<'_>,
        finalizers: &'f Finalizers,
        states: &'f [List<Value>],
        display: Display<'p, Rows>,
    ) -> R<Self> {
        let mut printer = Printer {
            finalizers,
            states,
            at: None,
            made: Cell::new((0, 0)),
        };
        printer.at = Some(printer.advance(m, display)?);
        Ok(printer)
    }

    /// Shows every row due until the next recovery, or the end
    fn advance(&self, m: &Machine<'_>, mut display: Display<'p, Rows>) -> R<PrinterAt<'p>> {
        loop {
            match display.next() {
                DisplayNext::Recover(pending) => return Ok(PrinterAt::Waiting(pending)),
                DisplayNext::Show(pending) => {
                    let before = (m.prints.borrow().len(), m.reg_writes.get());
                    let row = self.finalizers.row(m, pending.request(), self.states)?;
                    let (prints, writes) = self.made.get();
                    self.made.set((
                        prints + m.prints.borrow().len() - before.0,
                        writes + (m.reg_writes.get() - before.1),
                    ));
                    display = pending.shown(row);
                }
                DisplayNext::Raw(pending) => {
                    let row = raw_row(m, &self.states[0])?;
                    display = pending.shown(row);
                }
                DisplayNext::Done(end) => return Ok(PrinterAt::Ended(end)),
            }
        }
    }

    /// The prints and register writes the rows shown so far made
    pub(crate) fn made(&self) -> (usize, u64) {
        self.made.get()
    }

    /// The walk recovered the state at `k`, and every state before it
    pub(crate) fn reached(&mut self, m: &Machine<'_>, k: usize) -> R<()> {
        let at = self.at.take().expect("the printer is between operations");
        self.at = Some(match at {
            PrinterAt::Waiting(pending) if pending.op().last() == k => {
                self.advance(m, pending.recovered())?
            }
            PrinterAt::Waiting(pending) if pending.op().last() < k => {
                return Err(Fault::unsupported(
                    "a recovery walk past a state TLC's printer recovers apart",
                ));
            }
            // a state the walk recovers that the printer has no recovery for
            at => at,
        });
        Ok(())
    }

    /// The walk failed as TLC's does, with `kind`
    pub(crate) fn failed(&mut self, kind: RecoveryFailureKind) -> R<()> {
        let at = self.at.take().expect("the printer is between operations");
        self.at = Some(match at {
            PrinterAt::Waiting(pending) => PrinterAt::Ended(pending.failed(kind).map_err(
                |_| Fault::unsupported(format!(
                    "a recovery failure ({kind:?}) after which TLC prints another state than the \
                     search's"
                )),
            )?),
            PrinterAt::Ended(_) => {
                return Err(Fault::unsupported(
                    "a recovery failure after TLC's printer was done",
                ));
            }
        });
        Ok(())
    }

    /// The printer once the walk ended. `walked` says whether the walk ran Next again; where
    /// TLC's own recovery evaluates nothing, its recoveries each give the search's state
    pub(crate) fn end(mut self, m: &Machine<'_>, walked: bool) -> R<DisplayEnd<'p, Rows>> {
        loop {
            match self.at.take().expect("the printer is between operations") {
                PrinterAt::Ended(end) => return Ok(end),
                PrinterAt::Waiting(pending) if !walked => {
                    self.at = Some(self.advance(m, pending.recovered())?);
                }
                PrinterAt::Waiting(_) => {
                    return Err(Fault::unsupported(
                        "a recovery TLC's printer makes that the search's walk did not",
                    ));
                }
            }
        }
    }
}

/// TLC's finalizers that follow the search's end: the ALIAS on a temporal property's lasso
/// and the POSTCONDITIONs after it, or after a search that found no failure, reading the
/// search's totals. A failure's finalizers already ran where its trace was printed
pub(crate) fn finish_search(
    m: &Machine<'_>,
    verdict: &Verdict,
    stats: &Stats,
    ending: Ending,
) -> Result<Finalized, Stop> {
    let finalizers = Finalizers::of(m)?.ok_or_else(|| {
        Stop::Unsupported("a search that finalized with no ALIAS or POSTCONDITION".into())
    })?;
    let totals = Totals::Exact(ExactTotals::verified(
        stats.generated,
        stats.distinct,
        stats.queue,
        reporting_diameter(m.diameter.get().unwrap_or(1)),
    ));
    let follow =
        |end| finalizers.has_postconditions() && fin::finalizers_follow(CheckMode::Bfs, end);
    match ending {
        Ending::Failure(finalized) => Ok(finalized),
        Ending::Lasso(LassoStates {
            states,
            stem,
            close,
        }) => {
            let lasso = Lasso::new(
                stem,
                states.len(),
                close,
                follow(CheckEnd::LivenessViolated),
            )
            .ok_or_else(|| {
                Stop::Unsupported("a lasso TLC's liveness printer cannot show".into())
            })?;
            finalizers.lasso(m, lasso, &states, totals).map_err(stop)
        }
        Ending::NoTrace => match verdict {
            Verdict::Passed if follow(CheckEnd::Answered) => {
                let post = fin::Postconditions::after_success(totals);
                let postconditions = finalizers
                    .postconditions(m, post, Counterexample::Empty)
                    .map_err(stop)?;
                Ok(Finalized::nothing(postconditions))
            }
            v if follow(verdict_end(v)) && !matches!(v, Verdict::Passed) => Err(Stop::Unsupported(
                "POSTCONDITIONs after a failure that printed no trace".into(),
            )),
            _ => Ok(Finalized::nothing(finalizers.not_run())),
        },
    }
}

/// How the interpreter's search ended, as TLC's finalizer rule reads it
fn verdict_end(verdict: &Verdict) -> CheckEnd {
    match verdict {
        Verdict::Passed
        | Verdict::Violated { .. }
        | Verdict::Deadlock
        | Verdict::PropertyViolated { .. } => CheckEnd::Answered,
        Verdict::LivenessViolated { .. } => CheckEnd::LivenessViolated,
        Verdict::InitError {
            at: crate::check::InitStep::Incomplete,
            ..
        } => CheckEnd::InitIncomplete,
        Verdict::NextError {
            cause,
            then_deadlocked,
            ..
        } => CheckEnd::Raised {
            before_deadlock: cause.raised_before_deadlock(),
            then_deadlocked: *then_deadlocked,
        },
        Verdict::InvariantError { .. }
        | Verdict::LivenessError { .. }
        | Verdict::InitError { .. }
        | Verdict::Assumption { .. }
        | Verdict::InitPropertyError { .. }
        | Verdict::InitTemporalError { .. }
        | Verdict::ActionPropertyError { .. }
        | Verdict::TemporalError { .. }
        | Verdict::SpecError { .. } => CheckEnd::Raised {
            before_deadlock: false,
            then_deadlocked: false,
        },
        // a continued search is refused before it finalizes
        Verdict::Continued(_) => CheckEnd::Unanswered,
    }
}
