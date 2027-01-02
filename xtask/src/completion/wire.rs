//! Schema 1 adapters. Legacy layout and refusal fields have no structured
//! equivalents in the saved binaries. Accept only their complete wire forms.

use std::sync::LazyLock;
use std::time::Duration;

use regex::Regex;
use serde::{Deserialize, Deserializer};

use super::super::{Answer, CheckReport, CpuEngine, Exited, RawEngine, RawReport, RawResult, Stop};
use super::{
    Admission, BuildReceipt, Capture, Cause, Completion, DeclineKind, Gap, Partial, Receipts,
    Release, Route, RunReceipt, SearchReceipt, Words,
};
use color_eyre::eyre::{Result, WrapErr, bail, ensure, eyre};
use warpspec_abi::{
    StopKind, TrapClass, TrapReason,
    wire::{StopDisposition, StopTag},
};

pub(super) fn trap<'de, D: Deserializer<'de>>(d: D) -> Result<TrapReason, D::Error> {
    TrapReason::from_wire(&String::deserialize(d)?)
        .ok_or_else(|| serde::de::Error::custom("unknown trap reason"))
}

pub(super) fn class<'de, D: Deserializer<'de>>(d: D) -> Result<TrapClass, D::Error> {
    match String::deserialize(d)?.as_str() {
        "encoding" => Ok(TrapClass::Encoding),
        "unsupported" => Ok(TrapClass::Unsupported),
        "unsettled" => Ok(TrapClass::Unsettled),
        _ => Err(serde::de::Error::custom("unknown stop class")),
    }
}

#[derive(Clone, Copy, Deserialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
enum Outcome {
    Compiled,
    Declined {
        reason: DeclineKind,
    },
    Trapped {
        #[serde(deserialize_with = "trap")]
        reason: TrapReason,
    },
    Limit,
    NotAttempted,
    Routed,
    Encoding,
    Unsupported,
    Unsettled,
}

#[derive(Deserialize)]
struct State {
    words: Words,
    actions: Option<u32>,
}

#[derive(Deserialize)]
pub(in crate::bench::cli) struct Compile {
    state: Option<State>,
    #[serde(flatten)]
    outcome: Outcome,
}

impl RawReport {
    pub(in crate::bench::cli) fn layout(&self) -> Result<Option<(Words, Option<u32>)>> {
        if let Some(compile) = &self.compile {
            return Ok(compile.state.as_ref().map(|s| (s.words, s.actions)));
        }
        let Some(model) = &self.model else {
            return Ok(None);
        };
        if !matches!(self.version.as_str(), "0.4.0" | "0.5.0") {
            return Ok(None);
        }
        static MODEL: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(concat!(
                r"\A([0-9]+) words, [0-9]+ slots, [0-9]+ initial states, ",
                r"deadlock check (?:true|false|false \(--no-deadlock\)), ",
                r"[0-9]+ liveness checks\z"
            ))
            .unwrap()
        });
        let fields = MODEL
            .captures(model)
            .ok_or_else(|| eyre!("unknown legacy model schema"))?;
        Ok(Some((fields[1].parse()?, None)))
    }
}

fn legacy_decline(version: Release, stop: &Stop, build: bool) -> Result<DeclineKind> {
    let kind = match (version.0, stop.tag) {
        ([0, 4, 0], StopTag::Kind(StopKind::Generation))
            if stop.message == "invariant Safe: SUBSET of a runtime set of up to 65 elements" =>
        {
            DeclineKind::RuntimeSubset
        }
        ([0, 5, 0], StopTag::Declined) => {
            let message = if build {
                stop.message
                    .strip_prefix("--build-only built nothing: ")
                    .ok_or_else(|| eyre!("unknown build refusal"))?
            } else {
                &stop.message
            };
            match message {
                "unsupported feature: a tuple key that may exceed the arity of a lazy function" => {
                    DeclineKind::TupleKey
                }
                "startup kept a lazy function or filter, which lives in one machine" => {
                    DeclineKind::LazyStartup
                }
                "set size: building 1572864 entries may pass TLC's limit of 1000000" => {
                    DeclineKind::SetSize
                }
                "identity-sensitive: membership in a set whose lazy TLC form the syntax does not tell" => {
                    DeclineKind::OpaqueSet
                }
                _ => bail!("unknown legacy decline"),
            }
        }
        _ => bail!("unexpected forced stop: {stop}"),
    };
    Ok(kind)
}

fn refusal(typed: Option<Outcome>, version: Release, stop: &Stop, build: bool) -> Result<Cause> {
    match (typed, stop.tag) {
        (Some(Outcome::Declined { reason }), StopTag::Declined) => Ok(Cause::Declined(reason)),
        (Some(Outcome::Limit), StopTag::Kind(StopKind::Capacity)) => Ok(Cause::Limit),
        // a build alone stops as a refusal, whatever kept it from building
        (Some(Outcome::Limit), StopTag::Declined) if build => Ok(Cause::Limit),
        (None, _) => legacy_decline(version, stop, build).map(Cause::Declined),
        _ => bail!("compile outcome disagrees with forced stop"),
    }
}

/// Whether the checker turned the model away with a typed reason before any engine ran
fn refuses(typed: Option<Outcome>, stop: &Stop) -> bool {
    matches!(typed, Some(Outcome::NotAttempted))
        && matches!(
            stop.tag,
            StopTag::Declined | StopTag::Reason(StopDisposition::Unsupported)
        )
}

fn build_receipt(raw: RawReport, process: &Exited, version: Release) -> Result<BuildReceipt> {
    let typed = raw.compile.as_ref().map(|c| c.outcome);
    if raw.result == RawResult::Built {
        ensure!(
            process.code == 0
                && matches!(typed, None | Some(Outcome::Compiled))
                && raw.error.is_none()
                && raw.stats.is_none()
                && raw.cpu_backend == Some(RawEngine::Jit)
                && raw.threads == Some(std::num::NonZeroU32::MIN),
            "invalid forced build"
        );
        return Ok(BuildReceipt::Built);
    }
    let stop = match CheckReport::from_raw(raw, process)? {
        CheckReport::Stopped(stop) => stop,
        CheckReport::Settled(_) => return Ok(BuildReceipt::Settled),
        CheckReport::Ran(_) => bail!("a build-only process searched"),
    };
    if refuses(typed, &stop) {
        return Ok(BuildReceipt::Refused);
    }
    match refusal(typed, version, &stop, true)? {
        Cause::Declined(kind) => Ok(BuildReceipt::Declined(kind)),
        Cause::Limit => Ok(BuildReceipt::Limit),
        Cause::Trapped(_) | Cause::Stopped(_) => bail!("a build cannot trap during execution"),
    }
}

fn run_receipt(raw: RawReport, process: &Exited, version: Release) -> Result<RunReceipt> {
    let legacy = raw.compile.is_none() && version.0 == [0, 5, 0];
    let typed = raw.compile.as_ref().map(|c| c.outcome);
    let (completion, answer) = match CheckReport::from_raw(raw, process)? {
        CheckReport::Ran(run) => {
            ensure!(
                run.threads.get() == 1 && matches!(typed, None | Some(Outcome::Compiled)),
                "invalid forced search"
            );
            let completion = match run.engine {
                CpuEngine::Jit => {
                    let (words, actions) =
                        run.layout.ok_or_else(|| eyre!("missing compiled layout"))?;
                    Completion::Compiled { words, actions }
                }
                CpuEngine::Interp(_) => Completion::Interpreted,
                CpuEngine::Rustc => bail!("forced JIT answered on rustc"),
            };
            (completion, Some(run.answer))
        }
        CheckReport::Settled(answer) => (Completion::Settled, Some(answer)),
        CheckReport::Stopped(stop) if refuses(typed, &stop) => (Completion::Refused, None),
        CheckReport::Stopped(stop) => {
            let cause = match stop.tag {
                StopTag::Reason(StopDisposition::Unsupported | StopDisposition::Unsettled)
                | StopTag::Kind(StopKind::EncodingOverflow) => {
                    let (cause, class) = match typed {
                        Some(Outcome::Trapped { reason }) => {
                            (Cause::Trapped(reason), reason.class())
                        }
                        Some(Outcome::Encoding) => {
                            (Cause::Stopped(TrapClass::Encoding), TrapClass::Encoding)
                        }
                        Some(Outcome::Unsupported) => (
                            Cause::Stopped(TrapClass::Unsupported),
                            TrapClass::Unsupported,
                        ),
                        Some(Outcome::Unsettled) => {
                            (Cause::Stopped(TrapClass::Unsettled), TrapClass::Unsettled)
                        }
                        None if legacy => {
                            let reason = TrapReason::ALL
                                .into_iter()
                                .find(|reason| {
                                    stop.message == format!("the JIT runner stopped: {reason}")
                                })
                                .ok_or_else(|| eyre!("unknown runner trap"))?;
                            (Cause::Trapped(reason), reason.class())
                        }
                        None
                        | Some(
                            Outcome::Compiled
                            | Outcome::Declined { .. }
                            | Outcome::Limit
                            | Outcome::NotAttempted
                            | Outcome::Routed,
                        ) => bail!("the runner stopped with no typed outcome"),
                    };
                    let tag = match class {
                        TrapClass::Unsupported => StopTag::Reason(StopDisposition::Unsupported),
                        TrapClass::Unsettled => StopTag::Reason(StopDisposition::Unsettled),
                        TrapClass::Encoding => StopTag::Kind(StopKind::EncodingOverflow),
                    };
                    ensure!(stop.tag == tag, "trap class disagrees with stop");
                    cause
                }
                _ => refusal(typed, version, &stop, false)?,
            };
            (Completion::Fallback(cause), None)
        }
    };
    Ok(RunReceipt { completion, answer })
}

impl SearchReceipt {
    /// Decodes a search that must have answered
    pub fn parse(capture: &Capture) -> Result<Self> {
        let process = capture.exited()?;
        Self::from_report(CheckReport::parse(process)?, process)
    }

    fn from_report(report: CheckReport, process: &Exited) -> Result<Self> {
        let (route, answer, search) = match report {
            CheckReport::Ran(run) => {
                ensure!(run.threads.get() == 1, "unexpected worker count");
                (Route::Engine(run.engine), run.answer, run.search)
            }
            CheckReport::Settled(answer) => (Route::Startup, answer, Duration::ZERO),
            CheckReport::Stopped(stop) => bail!("no answer: {stop}"),
        };
        Ok(Self {
            route,
            answer,
            search,
            wall: process.wall,
            peak_rss: process.peak_rss,
        })
    }
}

/// The automatic search's answer, or `None` where it refuses a model the build refused too
fn automatic(
    raw: RawReport,
    process: &Exited,
    build: &BuildReceipt,
) -> Result<Option<SearchReceipt>> {
    let typed = raw.compile.as_ref().map(|c| c.outcome);
    match CheckReport::from_raw(raw, process)? {
        CheckReport::Stopped(stop)
            if matches!(build, BuildReceipt::Refused) && refuses(typed, &stop) =>
        {
            Ok(None)
        }
        report => SearchReceipt::from_report(report, process).map(Some),
    }
}

impl BuildReceipt {
    /// Decodes a forced build alone, for its cost and its state's width
    pub fn parse(capture: &Capture) -> Result<(Self, Option<Words>)> {
        let process = capture.exited()?;
        let raw = RawReport::parse(process)?;
        let version = Release::try_from(raw.version.clone()).map_err(|e| eyre!(e))?;
        let words = raw.layout()?.map(|(words, _)| words);
        Ok((build_receipt(raw, process, version)?, words))
    }
}

impl Gap {
    /// Why `capture` holds no answer, if it ran out of time or refused the model. A crash, an
    /// unreadable report and a stop that is a fault are no such gap
    pub fn of(capture: &Capture) -> Option<Self> {
        let process = match capture {
            Capture::TimedOut => return Some(Self::Timeout),
            Capture::Faulted { .. } => return None,
            Capture::Exited(process) => process,
        };
        match CheckReport::parse(process).ok()? {
            CheckReport::Stopped(stop) => match stop.tag {
                StopTag::Declined
                | StopTag::Reason(StopDisposition::Unsupported)
                | StopTag::Kind(StopKind::Usage) => Some(Self::Refusal),
                StopTag::Reason(_) | StopTag::Kind(_) => None,
            },
            CheckReport::Ran(_) | CheckReport::Settled(_) => None,
        }
    }
}

impl Partial {
    pub fn parse(build: &Capture, run: &Capture, auto: &Capture) -> Self {
        let build = BuildReceipt::parse(build)
            .ok()
            .map(|(receipt, words)| match receipt {
                BuildReceipt::Built => Admission::Compiled(words),
                BuildReceipt::Declined(_)
                | BuildReceipt::Refused
                | BuildReceipt::Limit
                | BuildReceipt::Settled => Admission::Off,
            });
        let forced = || -> Result<(Admission, Option<Answer>)> {
            let process = run.exited()?;
            let raw = RawReport::parse(process)?;
            let version = Release::try_from(raw.version.clone()).map_err(|e| eyre!(e))?;
            let run = run_receipt(raw, process, version)?;
            let admission = match run.completion {
                Completion::Compiled { words, .. } => Admission::Compiled(Some(words)),
                Completion::Fallback(_)
                | Completion::Interpreted
                | Completion::Settled
                | Completion::Refused => Admission::Off,
                Completion::TimedOut => bail!("timed out"),
            };
            Ok((admission, run.answer))
        };
        Self {
            build,
            run: forced().ok(),
            auto: SearchReceipt::parse(auto).ok(),
        }
    }
}

impl Receipts {
    /// Decodes the forced build, forced search and automatic search once. A failed parse is
    /// missing evidence and must be graded as `None`. A forced search that ran out of time
    /// is evidence of that, and never of a loss or a match. Only a model all three processes
    /// refuse may go without an automatic answer
    pub fn parse(build: &Capture, run: &Capture, auto: &Capture) -> Result<Self> {
        let build = build.exited().wrap_err("forced build")?;
        let auto = auto.exited().wrap_err("automatic search")?;
        let b = RawReport::parse(build).wrap_err("forced build")?;
        let a = RawReport::parse(auto).wrap_err("automatic search")?;
        ensure!(b.version == a.version, "mixed report versions");
        let version = Release::try_from(b.version.clone()).map_err(|e| eyre!(e))?;
        let build = build_receipt(b, build, version).wrap_err("forced build")?;
        let auto = automatic(a, auto, &build).wrap_err("automatic search")?;
        let run = match run {
            Capture::TimedOut => RunReceipt {
                completion: Completion::TimedOut,
                answer: None,
            },
            Capture::Exited(_) | Capture::Faulted { .. } => {
                let process = run.exited().wrap_err("forced search")?;
                let r = RawReport::parse(process).wrap_err("forced search")?;
                ensure!(
                    Release::try_from(r.version.clone()) == Ok(version),
                    "mixed report versions"
                );
                if matches!(build, BuildReceipt::Refused) && auto.is_some() {
                    ensure!(
                        matches!(
                            r.compile.as_ref().map(|c| c.outcome),
                            Some(Outcome::Declined { .. })
                        ),
                        "missing typed search decline"
                    );
                }
                run_receipt(r, process, version).wrap_err("forced search")?
            }
        };
        ensure!(
            auto.is_some() || matches!(run.completion, Completion::Refused),
            "only the automatic search refused the model"
        );
        Ok(Self {
            build,
            run,
            auto,
            version,
        })
    }
}
