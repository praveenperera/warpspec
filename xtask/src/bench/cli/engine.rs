//! Which engine answered a check and how it came to answer, read from typed report fields

use std::collections::BTreeMap;
use std::fmt;

use color_eyre::eyre::{Result, bail};
use serde::{Deserialize, Serialize, Serializer};

use super::EngineOutcome;

/// The CPU engine whose answer a report holds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CpuEngine {
    Jit,
    Rustc,
    Interp(InterpRole),
}

/// How the interpreter came to answer
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InterpRole {
    /// The options or the model select it. v0.4.0 reports its early answers this way too
    Chosen,
    /// Its probe answered before the compiled engine was ready
    RaceWinner,
    /// It took over from the compiled pipeline, with no class in a report from before
    /// `tier0.fallback_kind`
    Fallback(Option<FallbackKind>),
}

/// Why the interpreter took over, `tier0.fallback_kind` in the check's schema
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum FallbackKind {
    Declined,
    Unsupported,
    Unsettled,
    Encoding,
    Limit,
}

impl FallbackKind {
    fn as_wire(self) -> &'static str {
        match self {
            Self::Declined => "declined",
            Self::Unsupported => "unsupported",
            Self::Unsettled => "unsettled",
            Self::Encoding => "encoding",
            Self::Limit => "limit",
        }
    }
}

/// `cpu_backend` in the check's schema
#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
pub(super) enum RawEngine {
    Jit,
    Rustc,
    Interp,
}

/// `tier0` in the check's schema
#[derive(Clone, Copy, Deserialize)]
pub(super) struct RawTier0 {
    outcome: RawTier0Outcome,
    fallback_kind: Option<FallbackKind>,
}

#[derive(Clone, Copy, PartialEq, Eq, Deserialize)]
#[serde(rename_all = "lowercase")]
enum RawTier0Outcome {
    Checked,
    Promoted,
    Declined,
    Fallback,
    Refused,
}

impl CpuEngine {
    pub fn is_interp(self) -> bool {
        match self {
            Self::Interp(_) => true,
            Self::Jit | Self::Rustc => false,
        }
    }

    /// The engine behind a report's answer, none where startup settled the check
    pub(super) fn of_report(
        engine: Option<RawEngine>,
        speculative: bool,
        tier0: Option<RawTier0>,
    ) -> Result<Option<Self>> {
        // an adopted probe can also answer a check the compiled pipeline declined, which counts
        // as the takeover it is
        let took_over = tier0.filter(|t| t.outcome == RawTier0Outcome::Fallback);
        Ok(Some(match (engine, took_over) {
            (Some(RawEngine::Interp), Some(t)) => {
                Self::Interp(InterpRole::Fallback(t.fallback_kind))
            }
            (Some(RawEngine::Jit | RawEngine::Rustc) | None, Some(_)) => {
                bail!("the interpreter took the check over, but cpu_backend is {engine:?}")
            }
            (_, None) if speculative => Self::Interp(InterpRole::RaceWinner),
            (Some(RawEngine::Interp), None) => Self::Interp(InterpRole::Chosen),
            (Some(RawEngine::Jit), None) => Self::Jit,
            (Some(RawEngine::Rustc), None) => Self::Rustc,
            (None, None) => return Ok(None),
        }))
    }
}

impl fmt::Display for CpuEngine {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Jit => f.write_str("jit"),
            Self::Rustc => f.write_str("rustc"),
            Self::Interp(InterpRole::Chosen) => f.write_str("interp"),
            Self::Interp(InterpRole::RaceWinner) => f.write_str("interp:race_winner"),
            Self::Interp(InterpRole::Fallback(kind)) => {
                write!(f, "interp:{}", EngineClass::Fallback(*kind))
            }
        }
    }
}

impl Serialize for CpuEngine {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        s.collect_str(self)
    }
}

/// The one class each model of a sweep falls in, named as Arena's telemetry names them
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum EngineClass {
    Compiled,
    Chosen,
    RaceWinner,
    Fallback(Option<FallbackKind>),
    Settled,
    Refused,
    Stopped,
    TimedOut,
    Faulted,
}

impl From<&EngineOutcome> for EngineClass {
    fn from(outcome: &EngineOutcome) -> Self {
        match outcome {
            EngineOutcome::Ran(CpuEngine::Jit | CpuEngine::Rustc) => Self::Compiled,
            EngineOutcome::Ran(CpuEngine::Interp(InterpRole::Chosen)) => Self::Chosen,
            EngineOutcome::Ran(CpuEngine::Interp(InterpRole::RaceWinner)) => Self::RaceWinner,
            EngineOutcome::Ran(CpuEngine::Interp(InterpRole::Fallback(kind))) => {
                Self::Fallback(*kind)
            }
            EngineOutcome::Settled => Self::Settled,
            EngineOutcome::Stopped(stop) if stop.is_refusal() => Self::Refused,
            EngineOutcome::Stopped(_) => Self::Stopped,
            EngineOutcome::TimedOut => Self::TimedOut,
            EngineOutcome::Faulted(_) => Self::Faulted,
        }
    }
}

impl fmt::Display for EngineClass {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Compiled => "compiled",
            Self::Chosen => "interp",
            Self::RaceWinner => "race_winner",
            Self::Fallback(kind) => {
                let kind = kind.map_or("unreported", FallbackKind::as_wire);
                return write!(f, "fallback:{kind}");
            }
            Self::Settled => "settled",
            Self::Refused => "refused",
            Self::Stopped => "stopped",
            Self::TimedOut => "timed_out",
            Self::Faulted => "faulted",
        })
    }
}

/// How many models fell in each class, which add up to the models counted
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EngineTotals(BTreeMap<EngineClass, usize>);

impl EngineTotals {
    pub fn models(&self) -> usize {
        self.0.values().sum()
    }

    pub fn of(&self, class: EngineClass) -> usize {
        self.0.get(&class).copied().unwrap_or(0)
    }
}

impl FromIterator<EngineOutcome> for EngineTotals {
    fn from_iter<I: IntoIterator<Item = EngineOutcome>>(outcomes: I) -> Self {
        let mut totals = Self::default();
        for outcome in outcomes {
            *totals.0.entry(EngineClass::from(&outcome)).or_default() += 1;
        }
        totals
    }
}

impl fmt::Display for EngineTotals {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} models", self.models())?;
        for (i, (class, n)) in self.0.iter().enumerate() {
            write!(f, "{} {n} {class}", if i == 0 { ":" } else { "," })?;
        }
        Ok(())
    }
}
