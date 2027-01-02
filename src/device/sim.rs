//! The single owner that settles a GPU's random walks
//!
//! The device walks every behavior and names the lowest one that failed, with the counts up to
//! it. A failure becomes a claim only once this module has taken the failing behavior's steps
//! again: the replayed path is expanded by the ordered trace walk, each step is drawn with
//! `warpspec_abi::walk`'s generator and visiting order, which the CPU's walks use, and every
//! state, count and error the device reported must be the one rebuilt. A difference is damaged
//! evidence and stops the run. An end the kernels cannot judge is a typed [`WalkDecline`]

use std::fmt;
use std::ops::DerefMut;
use std::time::{Duration, Instant};

use warpspec_abi::DecodedPrunedCode;
use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::WalkStats;
use warpspec_abi::walk::{EmissionCounter, MAX_DEVICE_RETRIES, Rng, StepRule, visiting_order};
use warpspec_abi::wire::claim::{
    self, ExitClaim, ExpansionFault, Initial, InitialCheck, Occurrence, Path, Request, Search,
    SearchExit, SimulationExit, Step, SuccessorCheck, WalkEnd, WalkInit,
};
use warpspec_gpu::abi::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, WALK_FAILED};
use warpspec_gpu::sim::{CHUNK, Failed, SimOptions, SimOutcome, Walker};
use warpspec_lir::RunnableGpu;
use warpspec_lir::gpu::step_rule_blocker;
use warpspec_lir::meta::InitRow;
use warpspec_trace::{Build, Candidate, Expand};

use super::result::{Failure, Sighting, TraceExpandError, expand_stop, fault, invariant};
use super::{DeviceExit, DeviceRequest, DeviceStop, Disagreement, Evidence, Metadata, Mismatch};

/// Why a GPU's walks give no answer where the CPU may still give one
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WalkDecline {
    /// The walks need every state Init generated, one of them kept or failing a check, without
    /// VIEW
    Initial,
    /// A value passed the compiled encoding
    Encoding,
    /// A compiled trap stopped the walk without an answer
    Trap(warpspec_abi::TrapReason),
    /// A build raised among several choices, whose random order may never reach it
    ChoiceFault,
    /// `--generate` draws one of a build's several copies, which its emissions cannot name
    Copies,
    /// More pruned successors than the kernels keep, one of them failing a check
    Retries,
    /// The failing step's record names a fault the GPU's evidence cannot carry
    Fault,
}

impl fmt::Display for WalkDecline {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Initial => {
                "GPU walks require a complete initial vector without VIEW, with a state the constraints keep"
            }
            Self::Encoding => "the GPU walk exceeds the compiled encoding",
            Self::Trap(reason) => return write!(f, "the GPU walk stopped: {reason}"),
            Self::ChoiceFault => {
                "an evaluation error among several choices requires per-action evaluation"
            }
            Self::Copies => "GPU --generate cannot draw from a build with several copies",
            Self::Retries => "the GPU walk has too many pruned successors to draw retries from",
            Self::Fault => "the GPU walk's evaluation error lacks the evidence to report it",
        })
    }
}

/// How a device's walk differs from the steps rebuilt from its own records
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WalkMismatch {
    /// Its totals are not ones the requested behaviors can give
    Totals,
    /// The failing behavior walked alone ends differently than it did in its chunk
    Replay,
    /// The state after this many steps is not the one the behavior's draws reach
    State(u64),
    /// The step from this state has no valid ordered builds
    Builds(u64),
    /// The walk ends where its draws go on, or goes on where they end
    End(u64),
    /// The successors it counted are not the ones its steps tried
    Counts { device: u64, rebuilt: u64 },
    /// The error or failing check is not the rebuilt step's
    Error {
        device: (u64, u32),
        rebuilt: (u64, u32),
    },
}

impl fmt::Display for WalkMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Totals => f.write_str("totals fit no run of the requested behaviors"),
            Self::Replay => f.write_str("ends differently when replayed"),
            Self::State(k) => write!(f, "reaches another state than its draws after {k} steps"),
            Self::Builds(k) => write!(f, "has invalid builds after {k} steps"),
            Self::End(k) => write!(f, "and its draws disagree on where it ends, at step {k}"),
            Self::Counts { device, rebuilt } => {
                write!(f, "counted {device} successors and its steps {rebuilt}")
            }
            Self::Error { device, rebuilt } => write!(
                f,
                "failed with error bits {:#x} and code {:#x} where its steps give {:#x} and {:#x}",
                device.0, device.1, rebuilt.0, rebuilt.1
            ),
        }
    }
}

impl From<WalkMismatch> for DeviceStop {
    fn from(w: WalkMismatch) -> Self {
        Disagreement::Walk(w).into()
    }
}

/// A random-walk run admitted for one verified artifact, which only a walk runner takes
#[derive(Debug)]
pub struct WalkRequest<'m> {
    run: DeviceRequest<'m>,
    walk: claim::WalkRequest,
    rule: StepRule,
}

impl<'m> WalkRequest<'m> {
    /// Admits the walks `claim` asks for on the lowered artifact `gpu`, as
    /// [`DeviceRequest::for_runnable`] admits a search
    pub fn for_runnable(claim: Request, gpu: &'m RunnableGpu) -> Result<Self, DeviceStop> {
        Self::admit(DeviceRequest::for_walks(claim, gpu)?)
    }

    /// Admits the walks of `run`'s claim, which must be one, where the kernels can take their
    /// steps from the model's initial states
    pub(super) fn admit(run: DeviceRequest<'m>) -> Result<Self, DeviceStop> {
        let (walk, rule) = match &run.claim().search {
            Search::Simulate(w) => (w.clone(), StepRule::Action { actions: w.actions }),
            Search::Generate(w) => (w.clone(), StepRule::Successor),
            other @ (Search::Bfs | Search::Dfid { .. } | Search::Continue) => {
                return Err(DeviceStop::Request(Mismatch::Search(other.clone())));
            }
        };
        let module = run.module().ok_or(DeviceStop::Request(Mismatch::Unbound))?;
        if !module.meta.walkable_init() {
            return Err(DeviceStop::Walk(WalkDecline::Initial));
        }
        rule.device_check(&run.meta().tlc_action_ids)
            .map_err(|why| DeviceStop::Lowering(Box::new(step_rule_blocker(why))))?;
        Ok(Self { run, walk, rule })
    }

    /// The request the walks' claim binds to
    pub fn claim(&self) -> &Request {
        self.run.claim()
    }

    /// The admitted artifact
    pub fn device(&self) -> &DeviceRequest<'m> {
        &self.run
    }

    /// How the walks choose each step, which their kernels are compiled for
    pub fn rule(&self) -> StepRule {
        self.rule
    }

    /// What the device walks
    pub fn options(&self) -> SimOptions {
        let (first, traces) = match self.walk.selected_walk {
            Some(id) => (id, 1),
            None => (0, self.walk.requested.get()),
        };
        SimOptions {
            first,
            traces,
            depth: self.walk.depth.get(),
            seed: self.walk.seed,
            deadlock: self.claim().deadlock,
            chunk: CHUNK,
        }
    }
}

/// Settles the walks of `device`, opening the ordered tracer only for a failing behavior
pub fn settle_walks<T, O>(
    request: &WalkRequest<'_>,
    device: &mut impl Walker,
    open: O,
) -> Result<DeviceExit, DeviceStop>
where
    T: DerefMut,
    T::Target: Expand + Sized,
    <T::Target as Expand>::Error: TraceExpandError,
    O: FnOnce() -> Result<T, DeviceStop>,
{
    let meta = request.run.meta();
    let mut stats = WalkStats {
        initial: meta.init_generated,
        generated: meta.init_generated,
        completed_walks: 0,
        max_depth_reached: 0,
        total_depth: 0,
    };
    let codes = device.init_codes().map_err(DeviceStop::of_search)?;
    if codes.len() != meta.init_states() {
        return Err(Disagreement::InitLength {
            generated: meta.init_states() as u64,
            ordered: codes.len() as u64,
        }
        .into());
    }
    let options = request.options();
    let rows = (meta.init_rows())
        .map_err(|e| DeviceStop::Metadata(Metadata::Init(e)))?
        .ok_or(DeviceStop::Walk(WalkDecline::Initial))?;
    // the simulator checks each state before the constraints decide whether a walk starts there
    let failed = rows.iter().enumerate().find_map(|(ordinal, row)| {
        let (state, code, fate) = match *row {
            InitRow::Kept(i) => (
                &meta.init[i * meta.words..][..meta.words],
                codes[i],
                Fate::Kept,
            ),
            InitRow::Pruned { state, code } => (state, code, Fate::Pruned),
        };
        (code != 0).then_some((ordinal as u64, state, code, fate))
    });
    if let Some((ordinal, state, code, fate)) = failed {
        let checked = invariant(&request.run, code, fate)
            .map_err(|stop| stop.after_failure(Sighting::Certain))?;
        let failure = match checked {
            Failure::Check {
                check: (which, _, predicate),
                ..
            } => InitialCheck::Invariant {
                which,
                fate: Fate::Kept,
                predicate,
            },
            Failure::Encoding {
                reason: Some(reason),
                ..
            } => return Err(DeviceStop::Walk(WalkDecline::Trap(reason))),
            Failure::Encoding { reason: None, .. } => {
                return Err(DeviceStop::Walk(WalkDecline::Encoding));
            }
        };
        let initial = Initial {
            ordinal,
            state: state.to_vec(),
        };
        let end = WalkEnd::Init(WalkInit::Check { initial, failure });
        return exit(request, stats, end, device.device_name(), Duration::ZERO);
    }
    if meta.init_states() == 0 {
        return Err(DeviceStop::Walk(WalkDecline::Initial));
    }
    let walking = Instant::now();
    let out = device.walk(&options).map_err(DeviceStop::of_search)?;
    let walked = walking.elapsed();
    check_totals(&options, &out)?;
    let (end, untried) = match out.failed {
        None => (WalkEnd::Completed, 0),
        Some(failed) => failure(request, &options, device, &failed, open)
            .map_err(|stop| stop.after_failure(Sighting::Possible))?,
    };
    stats.generated = [out.totals.generated, untried]
        .into_iter()
        .try_fold(stats.generated, u64::checked_add)
        .ok_or(WalkMismatch::Totals)?;
    stats.completed_walks = out.totals.completed;
    stats.max_depth_reached = out.totals.max_depth;
    stats.total_depth = out.totals.steps;
    exit(request, stats, end, out.device, walked)
}

fn exit(
    request: &WalkRequest<'_>,
    stats: WalkStats,
    end: WalkEnd,
    device: String,
    walked: Duration,
) -> Result<DeviceExit, DeviceStop> {
    let claim = ExitClaim::new(
        request.claim().clone(),
        SearchExit::Simulate(SimulationExit { stats, end }),
    )
    .map_err(DeviceStop::Claim)?
    .with_elapsed(walked);
    Ok(DeviceExit::of_walks(device, claim))
}

/// The kept state a behavior draws by `draw`, at its place among everything Init generated
fn drawn(request: &WalkRequest<'_>, draw: u64) -> Result<Initial, DeviceStop> {
    let meta = request.run.meta();
    let at = usize::try_from(draw).map_err(|_| WalkMismatch::State(0))?;
    let state = meta
        .init
        .chunks(meta.words)
        .nth(at)
        .ok_or(WalkMismatch::State(0))?;
    Ok(Initial {
        ordinal: meta.init_at.get(at).copied().map_or(draw, u64::from),
        state: state.to_vec(),
    })
}

/// Whether the totals can be those of the behaviors before the first that failed
fn check_totals(o: &SimOptions, out: &SimOutcome) -> Result<(), DeviceStop> {
    let t = &out.totals;
    let walked = match &out.failed {
        Some(f) => {
            f.id.checked_sub(o.first) == Some(t.completed)
                && t.completed < o.traces
                && f.steps < o.depth
                && f.generated <= t.generated
                && f.generated >= f.steps
        }
        None => t.completed == o.traces,
    };
    let full = t.completed.checked_mul(o.depth) == Some(t.steps);
    let bounded = t.max_depth <= o.depth
        && u128::from(t.steps) <= u128::from(t.completed) * u128::from(t.max_depth)
        && t.max_depth <= t.steps
        && t.steps <= t.generated
        // with the deadlock check on, only a behavior of full depth completes
        && (!o.deadlock || full);
    if walked && bounded {
        Ok(())
    } else {
        Err(WalkMismatch::Totals.into())
    }
}

/// The failing behavior's claim, its steps taken again from the ordered builds of its states,
/// and the successors of its last step the device could not count
fn failure<T, O>(
    request: &WalkRequest<'_>,
    o: &SimOptions,
    device: &mut impl Walker,
    failed: &Failed,
    open: O,
) -> Result<(WalkEnd, u64), DeviceStop>
where
    T: DerefMut,
    T::Target: Expand + Sized,
    <T::Target as Expand>::Error: TraceExpandError,
    O: FnOnce() -> Result<T, DeviceStop>,
{
    let (states, walk) = device
        .replay(o, failed.id, failed.steps + 1)
        .map_err(DeviceStop::of_search)?;
    let words = request.run.meta().words;
    if walk.status != WALK_FAILED
        || (walk.steps, u64::from(walk.err), walk.code, walk.generated)
            != (failed.steps, failed.err, failed.code, failed.generated)
        || states.len() as u64 != failed.steps + 1
        || states.iter().any(|s| s.len() != words)
    {
        return Err(WalkMismatch::Replay.into());
    }
    let mut rng = Rng::for_trace(o.seed, failed.id);
    let mut retries = Rng::retries(o.seed, failed.id);
    let initial = drawn(request, rng.below(request.run.meta().init_states() as u64))?;
    if states[0] != initial.state {
        return Err(WalkMismatch::State(0).into());
    }
    let mut path = Path {
        initial,
        steps: Vec::new(),
    };
    let mut tracer = open()?;
    if tracer.action_ids() != request.run.meta().tlc_action_ids {
        return Err(Evidence::DisplayOnly.into());
    }
    let run = tracer.max_run().max(1);
    let mut generated = 0u64;
    let mut at = 0;
    while at < states.len() {
        let batch = &states[at..states.len().min(at + run)];
        let rows = tracer
            .ordered_expand(&batch.concat())
            .map_err(|e| expand_stop(&e))?
            .ok_or(Evidence::DisplayOnly)?;
        if rows.is_empty() || rows.len() > batch.len() {
            return Err(WalkMismatch::Builds(at as u64).into());
        }
        for row in rows {
            let k = at as u64;
            let taken = take_step(request, row, k, &mut rng, &mut retries)?;
            let last = at + 1 == states.len();
            at += 1;
            let (tried, end) = match taken {
                Taken::To { step, tried } => {
                    if last {
                        return Err(WalkMismatch::End(k).into());
                    }
                    if step.state != states[at] {
                        return Err(WalkMismatch::State(k + 1).into());
                    }
                    path.steps.push(step);
                    (tried, None)
                }
                Taken::Ends { attempts, end } => (attempts.len() as u64, Some((attempts, end))),
            };
            let Some((attempts, end)) = end else {
                generated = generated.checked_add(tried).ok_or(WalkMismatch::Totals)?;
                continue;
            };
            if !last {
                return Err(WalkMismatch::End(k).into());
            }
            let device = (failed.err, failed.code);
            if device != end.reported() {
                return Err(WalkMismatch::Error {
                    device,
                    rebuilt: end.reported(),
                }
                .into());
            }
            // the kernels count nothing of a step they could not judge
            let judged = !matches!(end, End::Lost(_) | End::Raised(_));
            let rebuilt = generated
                .checked_add(if judged { tried } else { 0 })
                .ok_or(WalkMismatch::Totals)?;
            if failed.generated != rebuilt {
                return Err(WalkMismatch::Counts {
                    device: failed.generated,
                    rebuilt,
                }
                .into());
            }
            let failure = end.claim(request)?;
            let end = WalkEnd::failure(path, attempts, failure);
            return Ok((end, if judged { 0 } else { tried }));
        }
    }
    Err(WalkMismatch::End(at as u64).into())
}

/// One rebuilt step
enum Taken {
    To {
        step: Step,
        /// Successors the step tried
        tried: u64,
    },
    Ends {
        /// The successors it tried, the failing one last where it was generated
        attempts: Vec<Step>,
        end: End,
    },
}

/// What a rebuilt step ended the walk on
enum End {
    /// A tried successor's failed check, by its code and the error bits the kernels give it
    Check { code: u32, fate: Fate, bits: u64 },
    /// No successor was kept
    Deadlock,
    /// A lone action's build that raised
    Raised(ExpansionFault),
    /// A build the kernels cannot judge
    Lost(WalkDecline),
}

impl End {
    /// The error bits and code the kernels give this end
    fn reported(&self) -> (u64, u32) {
        match self {
            Self::Check { code, bits, .. } => (*bits, *code),
            Self::Deadlock => (ERR_DEADLOCK, 0),
            Self::Raised(_) | Self::Lost(_) => (ERR_ENCODING, 0),
        }
    }

    /// The failure a claim names, or why the GPU's evidence gives none
    fn claim(self, request: &WalkRequest<'_>) -> Result<ExpansionFault, DeviceStop> {
        match self {
            Self::Check { code, fate, .. } => match invariant(&request.run, code, fate)? {
                Failure::Check {
                    check: (which, _, predicate),
                    ..
                } => Ok(ExpansionFault::Check(SuccessorCheck::Invariant {
                    which,
                    // the simulator checks an invariant before it runs the constraint
                    fate: Fate::Kept,
                    predicate,
                })),
                Failure::Encoding {
                    reason: Some(reason),
                    ..
                } => Err(DeviceStop::Walk(WalkDecline::Trap(reason))),
                Failure::Encoding { reason: None, .. } => {
                    Err(DeviceStop::Walk(WalkDecline::Encoding))
                }
            },
            Self::Deadlock => Ok(ExpansionFault::Deadlock),
            Self::Raised(fault) => Ok(fault),
            Self::Lost(why) => Err(DeviceStop::Walk(why)),
        }
    }
}

/// One build of a step's row, numbered among its action's emissions
struct Tried {
    occurrence: Occurrence,
    result: Candidate,
}

impl Tried {
    fn kept(&self) -> bool {
        matches!(self.result, Candidate::Kept { .. })
    }

    /// Whether the build gave no successor, so the row ends at it
    fn failed(&self) -> bool {
        match self.result {
            Candidate::Intermediate | Candidate::Kept { .. } | Candidate::Pruned { .. } => false,
            Candidate::BeforeInsertion { .. }
            | Candidate::Fault { .. }
            | Candidate::Overflow { .. }
            | Candidate::Incomplete(_)
            | Candidate::Trapped(_) => true,
        }
    }
}

/// Takes the step from the walk's state `at`, whose ordered builds are `row`, as the CPU does
fn take_step(
    request: &WalkRequest<'_>,
    row: Vec<Build>,
    at: u64,
    rng: &mut Rng,
    retries: &mut Rng,
) -> Result<Taken, DeviceStop> {
    let meta = request.run.meta();
    let mut emissions = EmissionCounter::default();
    let builds = row
        .into_iter()
        .filter(|b| !matches!(b.result, Candidate::Intermediate))
        .map(|b| {
            let action = *meta.tlc_action_ids.get(b.slot as usize)?;
            let occurrence = emissions.next(action, b.slot, &b.cursor, b.copy)?;
            Some(Tried {
                occurrence,
                result: b.result,
            })
        })
        .collect::<Option<Vec<_>>>()
        .ok_or(WalkMismatch::Builds(at))?;
    if let Some(why) = unjudged(request.rule, &builds) {
        return Ok(Taken::Ends {
            attempts: Vec::new(),
            end: End::Lost(why),
        });
    }
    let groups = visiting_order(
        request.rule,
        builds,
        |b| b.occurrence.action,
        Tried::kept,
        rng,
        retries,
    )
    .ok_or(WalkMismatch::Builds(at))?;
    let mut attempts = Vec::new();
    for group in groups {
        let mut kept = Vec::new();
        for Tried { occurrence, result } in group {
            let (state, code, fate) = match result {
                Candidate::Intermediate => unreachable!("no simulation successor"),
                Candidate::Kept { state, code, .. } => (state, code, Fate::Kept),
                Candidate::Pruned { state, code } => (state, code, Fate::Pruned),
                Candidate::Fault { site, raised, .. } => {
                    let end = End::Raised(ExpansionFault::Next {
                        occurrence,
                        fault: fault(site, raised)?,
                    });
                    return Ok(Taken::Ends { attempts, end });
                }
                Candidate::Overflow { reason, .. } => {
                    let end = End::Lost(match reason {
                        Some(reason) => WalkDecline::Trap(reason),
                        None => WalkDecline::Encoding,
                    });
                    return Ok(Taken::Ends { attempts, end });
                }
                Candidate::Trapped(_) => return Err(Evidence::Trapped.into()),
                Candidate::BeforeInsertion { .. } | Candidate::Incomplete(_) => {
                    let end = End::Lost(WalkDecline::Fault);
                    return Ok(Taken::Ends { attempts, end });
                }
            };
            if fate == Fate::Kept {
                kept.push(attempts.len());
            }
            attempts.push(Step { occurrence, state });
            if code != 0 {
                let answered = fate == Fate::Kept
                    || matches!(
                        meta.check_flags().decode_pruned(code),
                        Some(DecodedPrunedCode::Invariant(_))
                    );
                let bits = if answered {
                    ERR_INVARIANT
                } else {
                    ERR_ENCODING
                };
                let end = End::Check { code, fate, bits };
                return Ok(Taken::Ends { attempts, end });
            }
        }
        if !kept.is_empty() {
            let tried = attempts.len() as u64;
            let step = attempts.swap_remove(kept[rng.pick(kept.len())]);
            return Ok(Taken::To { step, tried });
        }
    }
    Ok(Taken::Ends {
        attempts,
        end: End::Deadlock,
    })
}

/// Why the kernels gave up on a step of these builds before taking it
fn unjudged(rule: StepRule, builds: &[Tried]) -> Option<WalkDecline> {
    let failed = builds.iter().any(Tried::failed);
    match rule {
        StepRule::Action { actions } => (failed && actions > 1).then_some(WalkDecline::ChoiceFault),
        StepRule::Successor => {
            if failed {
                return Some(WalkDecline::ChoiceFault);
            }
            if builds.iter().any(|b| b.occurrence.copy != 0) {
                return Some(WalkDecline::Copies);
            }
            let codes = builds.iter().filter_map(|b| match b.result {
                Candidate::Pruned { code, .. } => Some(code),
                _ => None,
            });
            (codes.clone().count() > MAX_DEVICE_RETRIES as usize && codes.clone().any(|c| c != 0))
                .then_some(WalkDecline::Retries)
        }
    }
}
