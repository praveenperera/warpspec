//! Schema 1 adapters. Legacy layout and refusal fields have no structured
//! equivalents in the saved binaries. Accept only their complete wire forms.

use std::sync::LazyLock;

use regex::Regex;
use serde::{Deserialize, Deserializer};

use super::super::{CheckReport, CpuEngine, Exited, RawEngine, RawReport, RawResult, Stop};
use super::{
    AutoReceipt, BuildReceipt, Cause, Completion, DeclineKind, Receipts, Release, RunReceipt, Words,
};
use color_eyre::eyre::{Result, bail, ensure, eyre};
use warpspec_abi::{
    StopKind, TrapClass, TrapReason,
    wire::{StopDisposition, StopTag},
};

pub(super) fn trap<'de, D: Deserializer<'de>>(d: D) -> Result<TrapReason, D::Error> {
    TrapReason::from_wire(&String::deserialize(d)?)
        .ok_or_else(|| serde::de::Error::custom("unknown trap reason"))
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
        (None, _) => legacy_decline(version, stop, build).map(Cause::Declined),
        _ => bail!("compile outcome disagrees with forced stop"),
    }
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
    let CheckReport::Stopped(stop) = CheckReport::from_raw(raw, process)? else {
        bail!("expected a build-only report");
    };
    if matches!(typed, Some(Outcome::NotAttempted)) && stop.tag == StopTag::Declined {
        return Ok(BuildReceipt::Refused);
    }
    match refusal(typed, version, &stop, true)? {
        Cause::Declined(kind) => Ok(BuildReceipt::Declined(kind)),
        Cause::Limit => Ok(BuildReceipt::Limit),
        Cause::Trapped(_) => bail!("a build cannot trap during execution"),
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
        CheckReport::Settled(_) => bail!("startup answered without a search"),
        CheckReport::Stopped(stop) => {
            let cause = match stop.tag {
                StopTag::Reason(StopDisposition::Unsupported | StopDisposition::Unsettled)
                | StopTag::Kind(StopKind::EncodingOverflow) => {
                    let reason = if legacy {
                        TrapReason::ALL.into_iter().find(|reason| {
                            stop.message == format!("the JIT runner stopped: {reason}")
                        })
                    } else if let Some(Outcome::Trapped { reason }) = typed {
                        Some(reason)
                    } else {
                        None
                    }
                    .ok_or_else(|| eyre!("unknown runner trap"))?;
                    let tag = match reason.class() {
                        TrapClass::Unsupported => StopTag::Reason(StopDisposition::Unsupported),
                        TrapClass::Unsettled => StopTag::Reason(StopDisposition::Unsettled),
                        TrapClass::Encoding => StopTag::Kind(StopKind::EncodingOverflow),
                    };
                    ensure!(stop.tag == tag, "trap class disagrees with stop");
                    Cause::Trapped(reason)
                }
                _ => refusal(typed, version, &stop, false)?,
            };
            (Completion::Fallback(cause), None)
        }
    };
    Ok(RunReceipt { completion, answer })
}

impl Receipts {
    /// Decode the forced build, forced execution and automatic execution once.
    /// A failed parse is missing evidence and must be reported as undecided.
    pub fn parse(build: &Exited, run: &Exited, auto: &Exited) -> Result<Self> {
        let b = RawReport::parse(build)?;
        let r = RawReport::parse(run)?;
        let a = RawReport::parse(auto)?;
        ensure!(
            b.version == r.version && r.version == a.version,
            "mixed report versions"
        );
        let version = Release::try_from(r.version.clone()).map_err(|e| eyre!(e))?;
        let build = build_receipt(b, build, version)?;
        if matches!(build, BuildReceipt::Refused) {
            ensure!(
                matches!(
                    r.compile.as_ref().map(|c| c.outcome),
                    Some(Outcome::Declined { .. })
                ),
                "missing typed search decline"
            );
        }
        let run = run_receipt(r, run, version)?;
        let CheckReport::Ran(auto) = CheckReport::from_raw(a, auto)? else {
            bail!("missing automatic answer")
        };
        ensure!(auto.threads.get() == 1, "unexpected automatic worker count");
        Ok(Self {
            build,
            run,
            auto: AutoReceipt {
                engine: auto.engine,
                answer: auto.answer,
                wall: auto.wall,
                peak_rss: auto.peak_rss,
            },
            version,
        })
    }
}
