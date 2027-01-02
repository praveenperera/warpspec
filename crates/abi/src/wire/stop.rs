//! Runner stop records, stop tags, and the JSON spelling of every closed ABI tag

use super::{Cause, Fault, Invariant, NonEmpty, RunnerStatus, ViolationDetail, ViolationKind};
use crate::check_order::{ReplayCheck, ViolatedCheck};
use crate::{
    ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_SET_FULL, ERR_TABLE_FULL,
    FaultStage, RaisedKind, RaisedOn, StopReason,
};
use serde::{Deserialize, Deserializer, Serialize, Serializer, de::Error};
use std::string::String;

// keep one spelling for the no_std tags and the JSON protocol
macro_rules! tags {
    ($($ty:ty),*) => {$(
        impl Serialize for $ty {
            fn serialize<S: Serializer>(&self, s: S)-> Result<S::Ok,S::Error> { s.serialize_str(self.as_wire()) }
        }
        impl<'de> Deserialize<'de> for $ty {
            fn deserialize<D: Deserializer<'de>>(d:D)->Result<Self,D::Error>{
                Self::from_wire(&String::deserialize(d)?).ok_or_else(|| D::Error::custom(stringify!($ty)))
            }
        }
    )*}
}
tags!(
    ViolationKind,
    RaisedKind,
    RaisedOn,
    FaultStage,
    StopReason,
    crate::CapacityKind,
    crate::TemporalFailureKind,
    crate::TrapReason,
    ReplayCheck,
    ViolatedCheck
);

/// Private checker evidence, independent of the process exit code
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RunnerStop {
    /// Runner stop tag
    pub kind: StopReason,
    /// Winning failure
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cause: Option<Cause>,
    /// Other errors on this level
    #[serde(skip_serializing_if = "Option::is_none")]
    pub other_errors: Option<u64>,
    /// Whether this level also overflowed
    #[serde(skip_serializing_if = "Option::is_none")]
    pub level_overflow: Option<bool>,
    /// Raw failure bits
    #[serde(skip_serializing_if = "Option::is_none")]
    pub errors: Option<u64>,
    /// Failed invariant for a bitmask stop
    #[serde(skip_serializing_if = "Option::is_none")]
    pub invariant: Option<String>,
    /// Failed liveness atom
    #[serde(skip_serializing_if = "Option::is_none")]
    pub atom: Option<NonEmpty>,
    /// Whether the atom failed during Init
    #[serde(skip_serializing_if = "Option::is_none")]
    pub initial: Option<bool>,
    /// Diagnostic
    #[serde(skip_serializing_if = "Option::is_none")]
    pub message: Option<String>,
    /// Suggested remedy
    #[serde(skip_serializing_if = "Option::is_none")]
    pub hint: Option<String>,
    /// Whether replay order was ambiguous
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ambiguous: Option<bool>,
}

impl RunnerStop {
    /// A stop without search evidence
    pub fn new(kind: StopReason) -> Self {
        Self {
            kind,
            cause: None,
            other_errors: None,
            level_overflow: None,
            errors: None,
            invariant: None,
            atom: None,
            initial: None,
            message: None,
            hint: None,
            ambiguous: None,
        }
    }
    /// A failure selected after ranking a complete level
    pub fn checker(cause: Cause, other: u64) -> Self {
        Self {
            cause: Some(cause),
            other_errors: Some(other),
            level_overflow: Some(other & ERR_ENCODING != 0),
            ..Self::new(StopReason::CheckerStop)
        }
    }
    /// A level with only error bits available
    pub fn bits(errors: u64) -> Self {
        Self {
            errors: Some(errors),
            level_overflow: Some(errors & ERR_ENCODING != 0),
            ..Self::new(StopReason::CheckerBits)
        }
    }
    pub(super) fn resolve(
        &self,
        detail: Option<&ViolationDetail>,
    ) -> Result<RunnerStatus, &'static str> {
        use RunnerStatus as S;
        let bad = "inconsistent runner stop";
        let cap = ERR_TABLE_FULL | ERR_FRONTIER_FULL | ERR_SET_FULL;
        let bits = match self.kind {
            StopReason::CheckerBits => self.errors.ok_or(bad)?,
            StopReason::CheckerStop => self.other_errors.ok_or(bad)?,
            StopReason::InitViewError
            | StopReason::InitEvalError
            | StopReason::LivenessAtomError
            | StopReason::LivenessAtomOverflow
            | StopReason::Capacity(_)
            | StopReason::Usage
            | StopReason::RecountLimit
            | StopReason::NeedSkipLiveness
            | StopReason::Unsettled
            | StopReason::TraceRecovery
            | StopReason::Unsupported
            | StopReason::RunnerError => 0,
        };
        if bits & !(cap | ERR_ENCODING | ERR_INVARIANT | ERR_DEADLOCK) != 0
            || self
                .level_overflow
                .is_some_and(|b| b != (bits & ERR_ENCODING != 0))
            || (self.kind == StopReason::CheckerStop)
                != (self.cause.is_some() && self.other_errors.is_some())
            || (self.kind != StopReason::CheckerStop
                && (self.cause.is_some() || self.other_errors.is_some()))
            || (self.kind == StopReason::CheckerBits) != self.errors.is_some()
            || self.invariant.is_some() && self.kind != StopReason::CheckerBits
            || self.initial.is_some() && self.kind != StopReason::LivenessAtomError
            || self.atom.is_some()
                && !matches!(
                    self.kind,
                    StopReason::LivenessAtomError | StopReason::LivenessAtomOverflow
                )
            || self.ambiguous.is_some() && self.kind != StopReason::RecountLimit
            || self.level_overflow.is_some()
                && !matches!(self.kind, StopReason::CheckerBits | StopReason::CheckerStop)
        {
            return Err(bad);
        }
        let next = || -> Result<S, &'static str> {
            let fault = detail
                .map(ViolationDetail::fault)
                .transpose()?
                .unwrap_or(Fault::Encoding(None));
            Ok(match fault {
                Fault::Encoding(site) => S::EncodingOverflow(site),
                Fault::Composed | Fault::Incomplete | Fault::Raised(..) => S::EvalError(fault),
            })
        };
        Ok(match self.kind {
            StopReason::CheckerStop => {
                let cause = self.cause.as_ref().ok_or(bad)?;
                let allowed = if matches!(cause, Cause::Invariant(_)) {
                    cap | ERR_ENCODING
                } else {
                    cap
                };
                if bits & !allowed != 0 {
                    return Err(bad);
                }
                match cause {
                    Cause::Invariant(i) => S::InvariantViolation(i.clone()),
                    Cause::Deadlock => S::Deadlock,
                    Cause::EncodingOverflow => next()?,
                }
            }
            StopReason::CheckerBits
                if bits & cap != 0 && bits & (ERR_DEADLOCK | ERR_ENCODING) != 0 =>
            {
                S::TableFull(bits)
            }
            StopReason::CheckerBits if bits & ERR_DEADLOCK != 0 => S::Deadlock,
            StopReason::CheckerBits if bits & ERR_INVARIANT != 0 => {
                S::InvariantViolation(Invariant::Violated {
                    name: NonEmpty::try_from(self.invariant.clone().ok_or(bad)?)?,
                })
            }
            StopReason::CheckerBits if bits & ERR_ENCODING != 0 => next()?,
            StopReason::CheckerBits if bits & cap != 0 => S::TableFull(bits),
            StopReason::CheckerBits => return Err(bad),
            StopReason::InitEvalError => {
                S::InitError(NonEmpty::try_from(self.message.clone().ok_or(bad)?)?)
            }
            StopReason::InitViewError => S::InitViewError,
            StopReason::LivenessAtomError => {
                S::AtomError(self.atom.clone().ok_or(bad)?, self.initial.ok_or(bad)?)
            }
            StopReason::LivenessAtomOverflow => S::AtomOverflow(self.atom.clone().ok_or(bad)?),
            StopReason::Capacity(k) => S::Capacity(k),
            StopReason::Usage => S::Usage,
            StopReason::RecountLimit => S::RecountLimit,
            StopReason::NeedSkipLiveness => S::NeedSkipLiveness,
            StopReason::Unsettled => S::Unsettled,
            StopReason::TraceRecovery => S::TraceRecovery,
            StopReason::Unsupported => S::Unsupported,
            StopReason::RunnerError => S::RunnerError,
        })
    }
}

/// Why a check gave no answer, independent of diagnostic wording
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StopDisposition {
    /// This backend cannot execute the model
    Unsupported,
    /// The search cannot establish TLC's result
    Unsettled,
    /// Initial state packing failed
    InitEncoding,
    /// An unexpected tool or protocol failure
    Fault,
}

tags!(StopDisposition);

impl StopDisposition {
    wire_tags! {
        Unsupported => "unsupported",
        Unsettled => "unsettled",
        InitEncoding => "init_encoding",
        Fault => "fault",
    }
}

/// A stop has either a bare kind or a reason that determines its kind
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StopTag {
    /// A stop without a more specific reason
    Kind(crate::StopKind),
    /// A reason emitted instead of the kind on stderr
    Reason(StopDisposition),
    /// Startup or the compiler refused the spec before any search ran. It is unsupported as
    /// [`StopDisposition::Unsupported`] is, but of the generation kind, since a runner's
    /// refusal comes from a search
    Declined,
}

impl StopTag {
    /// Reads the first diagnostic after any fallback notes
    pub fn diagnostic(stderr: &str) -> Option<Self> {
        let line = stderr
            .lines()
            .find(|l| !l.trim().is_empty() && !l.starts_with("note: "))?;
        let (tag, _) = line.split_once(": ")?;
        Self::from_text(tag)
    }

    /// Parses a diagnostic prefix without inspecting the message
    pub fn from_text(tag: &str) -> Option<Self> {
        if let Some((kind, reason)) = tag.split_once(':') {
            return Self::from_error(kind, Some(reason));
        }
        crate::StopKind::from_wire(tag)
            .map(Self::Kind)
            .or_else(|| StopDisposition::from_wire(tag).map(Self::Reason))
    }

    /// Reads a JSON stop, rejecting a reason paired with the wrong kind
    pub fn from_error(kind: &str, reason: Option<&str>) -> Option<Self> {
        let kind = crate::StopKind::from_wire(kind)?;
        match reason {
            None => Some(Self::Kind(kind)),
            Some(reason) => {
                let reason = StopDisposition::from_wire(reason)?;
                [Self::Reason(reason), Self::Declined]
                    .into_iter()
                    .find(|tag| tag.kind() == kind && tag.reason() == Some(reason))
            }
        }
    }

    /// The JSON error kind that determines the exit status
    pub const fn kind(self) -> crate::StopKind {
        match self {
            Self::Kind(kind) => kind,
            Self::Reason(StopDisposition::InitEncoding) | Self::Declined => {
                crate::StopKind::Generation
            }
            Self::Reason(
                StopDisposition::Fault | StopDisposition::Unsupported | StopDisposition::Unsettled,
            ) => crate::StopKind::Runner,
        }
    }

    /// The optional JSON error reason
    pub const fn reason(self) -> Option<StopDisposition> {
        match self {
            Self::Kind(_) => None,
            Self::Reason(reason) => Some(reason),
            Self::Declined => Some(StopDisposition::Unsupported),
        }
    }

    /// The prefix for a diagnostic on stderr
    pub const fn as_wire(self) -> &'static str {
        match self {
            Self::Kind(kind) => kind.as_wire(),
            Self::Reason(reason) => reason.as_wire(),
            Self::Declined => StopDisposition::Unsupported.as_wire(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{CapacityKind, StopKind, TrapReason};
    use std::format;

    fn check_tag<T>(value: T, tag: &str)
    where
        T: Serialize + serde::de::DeserializeOwned + core::fmt::Debug + Eq,
    {
        let encoded = serde_json::to_vec(&value).unwrap();
        assert_eq!(encoded, format!("{tag:?}").as_bytes());
        assert_eq!(serde_json::from_slice::<T>(&encoded).unwrap(), value);
        assert!(
            serde_json::from_slice::<T>(&encoded[..encoded.len() - 1])
                .unwrap_err()
                .is_eof()
        );
        assert!(serde_json::from_str::<T>(&format!("\"{tag}!\"")).is_err());
        assert!(serde_json::from_str::<T>("1").is_err());
    }

    #[test]
    fn trap_codes_and_json_labels_are_stable() {
        for (code, tag) in [
            (1, "unsupported"),
            (2, "set_order"),
            (3, "set_charge"),
            (4, "mixed_kinds"),
            (5, "outside_universe"),
            (6, "capacity"),
            (7, "interval_room"),
            (8, "recursion_depth"),
            (9, "unsupported_builtin"),
            (10, "coupled_symmetry"),
        ] {
            let trap = TrapReason::from_code(code).unwrap();
            assert_eq!(trap.to_code(), code);
            check_tag(trap, tag);
        }
        for code in [0, 11, 12, 13, 14, 15, u32::MAX] {
            assert_eq!(TrapReason::from_code(code), None);
        }
    }

    #[test]
    fn runner_stop_tags_reject_wrong_types_unknown_labels_and_truncation() {
        use StopReason::*;
        for (reason, tag) in [
            (CheckerStop, "checker_stop"),
            (CheckerBits, "checker_bits"),
            (InitViewError, "init_view_error"),
            (InitEvalError, "init_eval_error"),
            (LivenessAtomError, "liveness_atom_error"),
            (LivenessAtomOverflow, "liveness_atom_overflow"),
            (RecountLimit, "recount_limit"),
            (Usage, "usage"),
            (NeedSkipLiveness, "need_skip_liveness"),
            (Unsettled, "unsettled"),
            (TraceRecovery, "trace_recovery"),
            (Unsupported, "unsupported"),
            (RunnerError, "runner_error"),
        ] {
            check_tag(reason, tag);
        }
        for (limit, tag) in [
            (CapacityKind::TableFull, "table_full"),
            (CapacityKind::FrontierFull, "frontier_full"),
            (CapacityKind::CompactSetFull, "compact_set_full"),
            (CapacityKind::FrontierOverflow, "frontier_overflow"),
            (CapacityKind::CandidateOverflow, "candidate_overflow"),
        ] {
            check_tag(limit, tag);
            check_tag(Capacity(limit), &format!("capacity_{tag}"));
        }
    }

    #[test]
    fn stop_prefixes_bind_each_disposition_to_its_kind() {
        use StopKind::*;
        for (kind, tag) in [
            (Usage, "usage"),
            (Spec, "spec"),
            (Config, "config"),
            (InvariantLevel, "invariant_level"),
            (Tautology, "tautology"),
            (Generation, "generation"),
            (Build, "build"),
            (GpuUnavailable, "gpu_unavailable"),
            (Capacity, "capacity"),
            (RecountLimit, "recount_limit"),
            (EncodingOverflow, "encoding_overflow"),
            (Runner, "runner"),
        ] {
            assert_eq!(StopTag::Kind(kind).as_wire(), tag);
            assert_eq!(StopTag::from_text(tag), Some(StopTag::Kind(kind)));
            assert_eq!(StopTag::from_text(&tag[..tag.len() - 1]), None);
            assert_eq!(StopTag::diagnostic(&format!("{tag}!: error")), None);
        }
        for (reason, tag, kind) in [
            (StopDisposition::Unsupported, "unsupported", Runner),
            (StopDisposition::Unsettled, "unsettled", Runner),
            (StopDisposition::InitEncoding, "init_encoding", Generation),
            (StopDisposition::Fault, "fault", Runner),
        ] {
            check_tag(reason, tag);
            assert_eq!(
                StopTag::from_error(kind.as_wire(), Some(tag)),
                Some(StopTag::Reason(reason))
            );
            assert_eq!(
                StopTag::diagnostic(&format!("note: skipped\n{tag}: stopped")),
                Some(StopTag::Reason(reason))
            );
            assert_eq!(StopTag::from_error("spec", Some(tag)), None);
        }
        assert_eq!(
            StopTag::from_text("generation:unsupported"),
            Some(StopTag::Declined)
        );
        assert_eq!(StopTag::from_text("generation:unsupporte"), None);
        assert_eq!(StopTag::from_text("generation:unsettled"), None);
    }
}
