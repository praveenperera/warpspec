//! What the user can change so that a check which stopped would answer
use crate::runner::{rustc::NoCargo, storage::Storage};
use std::fmt;
use warpspec_abi::CapacityKind;
use warpspec_gen::pipeline::{
    DeclineReason,
    types::{Budget, EncodingLimit},
};
use warpspec_interp::Uncounted;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Hint {
    /// Give this variable values of one shape
    Shape(String),
    /// The `--max-code-mb` the model needs
    CodeMegabytes(u64),
    /// The `--max-temps` the model needs
    Temporaries(u64),
    /// The `--int-bits` the model needs
    IntBits(u32),
    SequenceWords,
    /// The `--set-cap` the model needs
    SetCap(u32),
    NarrowState,
    CompactSet,
    Slots,
    Frontier,
    SafetyOnly,
    /// Move a temporal INVARIANT to PROPERTY
    TemporalProperty,
    InstallCargo,
    /// Leave out the POSTCONDITION or `_POSSIBLE` that has no answer after a passing search
    DropCheck,
    /// Leave out the cfg's `_POSSIBLE` predicates or what does not count them
    UncountedPossible(Uncounted),
}

impl Hint {
    /// What lets the model of a declined spec compile, none where only another engine checks it
    pub(crate) fn of_decline(reason: &DeclineReason) -> Option<Self> {
        match reason {
            DeclineReason::InternedHandle {
                variable: Some((_, name)),
            } => Some(Self::Shape(name.clone())),
            DeclineReason::Budget { what, size, .. } => Some(match what {
                Budget::CodeBytes => Self::CodeMegabytes(size.div_ceil(1 << 20)),
                Budget::Temporaries => Self::Temporaries(*size),
            }),
            DeclineReason::Encoding { limit, .. } => Self::of_encoding(limit),
            DeclineReason::StateWidth { .. } => Some(Self::NarrowState),
            DeclineReason::InternedHandle { variable: None }
            | DeclineReason::Expansion(_)
            | DeclineReason::InitialEvaluation
            | DeclineReason::IntegerWidth
            | DeclineReason::StateArithmetic
            | DeclineReason::IdentitySensitive { .. }
            | DeclineReason::StartupAdmission { .. }
            | DeclineReason::UnsupportedEffect { .. }
            | DeclineReason::UnboundedRecursion { .. }
            | DeclineReason::LayoutLimit { .. }
            | DeclineReason::ResourceLimit { .. }
            | DeclineReason::UnboundedSet { .. }
            | DeclineReason::UnsupportedFeature { .. }
            | DeclineReason::DeviceLiveness(_)
            | DeclineReason::UncompiledTemporal { .. } => None,
        }
    }

    /// The flag that gives `limit` the room it lacks, none past the widest room the flag gives
    pub(crate) fn of_encoding(limit: &EncodingLimit) -> Option<Self> {
        match *limit {
            EncodingLimit::Integer { bits, .. } => (bits <= 32).then_some(Self::IntBits(bits)),
            EncodingLimit::Sequence { .. } => Some(Self::SequenceWords),
            EncodingLimit::Set { len, .. } => (len <= 64).then_some(Self::SetCap(len)),
        }
    }

    /// The option of `storage` that set the capacity a CPU search filled, none where no option did
    pub(crate) fn of_capacity(limit: CapacityKind, storage: &Storage) -> Option<Self> {
        match limit {
            CapacityKind::TableFull => storage.slots.map(|_| Self::Slots),
            CapacityKind::CompactSetFull => Some(Self::CompactSet),
            CapacityKind::FrontierFull | CapacityKind::FrontierOverflow => {
                storage.frontier.map(|_| Self::Frontier)
            }
            CapacityKind::CandidateOverflow => None,
        }
    }
}

impl fmt::Display for Hint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Shape(name) => write!(
                f,
                "bound `{name}`'s shape: give it values of one kind in every state, with the same \
                 fields in each record and the same domain in each function, so it packs into the \
                 state"
            ),
            Self::CodeMegabytes(size) => write!(f, "raise --max-code-mb to {size}"),
            Self::Temporaries(count) => write!(f, "raise --max-temps to {count}"),
            Self::IntBits(bits) => write!(f, "raise --int-bits to {bits}"),
            Self::SequenceWords => f.write_str("raise --seq-words"),
            Self::SetCap(len) => write!(f, "raise --set-cap to {len}"),
            Self::NarrowState => {
                f.write_str("narrow the state with bounds in TypeOK or a smaller --int-bits")
            }
            Self::CompactSet => f.write_str("raise --compact"),
            Self::Slots => f.write_str("Increase --slots or use a growing table"),
            Self::Frontier => f.write_str("raise --frontier or leave it out"),
            Self::SafetyOnly => f.write_str("Use --skip-liveness to check only safety properties"),
            Self::TemporalProperty => f.write_str("Check temporal formulas with PROPERTY."),
            Self::InstallCargo => f.write_str(NoCargo::HINT),
            Self::DropCheck => f.write_str(
                "the search itself found no error; remove the POSTCONDITION or _POSSIBLE entry \
                 from the cfg to check the model without it",
            ),
            Self::UncountedPossible(by) => match by.option() {
                Some(option) => write!(f, "drop {option}, or the cfg's _POSSIBLE section"),
                None => f.write_str("drop the cfg's _POSSIBLE section"),
            },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::num::NonZeroU64;
    use warpspec_gen::pipeline::types::{GenerationLimit, LimitSource};

    fn shown(reason: &DeclineReason) -> Option<String> {
        Hint::of_decline(reason).map(|hint| hint.to_string())
    }

    /// `--max-code-mb` takes whole MiB, so the hint rounds the size the model needs up to one
    /// that admits it
    #[test]
    fn a_code_limit_hint_admits_the_measured_size() {
        let needs = |size| {
            shown(&DeclineReason::Budget {
                what: Budget::CodeBytes,
                size,
                limit: GenerationLimit::Requested(NonZeroU64::MIN),
            })
        };
        assert_eq!(needs(3 << 20).unwrap(), "raise --max-code-mb to 3");
        assert_eq!(needs((3 << 20) + 1).unwrap(), "raise --max-code-mb to 4");
    }

    /// A flag's room ends at its widest value, past which no hint can name one that works
    #[test]
    fn an_encoding_hint_stays_within_its_flag() {
        let needs = |limit| {
            shown(&DeclineReason::Encoding {
                name: "x".into(),
                limit,
            })
        };
        let source = LimitSource::Requested;
        let int = |bits| EncodingLimit::Integer {
            source,
            bits,
            available: 8,
        };
        assert_eq!(needs(int(32)).unwrap(), "raise --int-bits to 32");
        assert_eq!(needs(int(33)), None);
        let set = |len| EncodingLimit::Set {
            source,
            len,
            available: 4,
        };
        assert_eq!(needs(set(64)).unwrap(), "raise --set-cap to 64");
        assert_eq!(needs(set(65)), None);
    }

    /// Only an option that set the full capacity is worth raising
    #[test]
    fn a_capacity_hint_names_the_option_that_set_it() {
        let grown = Storage::default();
        let fixed = Storage {
            slots: NonZeroU64::new(64),
            frontier: NonZeroU64::new(1),
            ..Default::default()
        };
        for (limit, want) in [
            (CapacityKind::TableFull, Some(Hint::Slots)),
            (CapacityKind::FrontierFull, Some(Hint::Frontier)),
            (CapacityKind::FrontierOverflow, Some(Hint::Frontier)),
            (CapacityKind::CandidateOverflow, None),
        ] {
            assert_eq!(Hint::of_capacity(limit, &fixed), want, "{limit:?}");
            assert_eq!(Hint::of_capacity(limit, &grown), None, "{limit:?}");
        }
        for storage in [&grown, &fixed] {
            assert_eq!(
                Hint::of_capacity(CapacityKind::CompactSetFull, storage),
                Some(Hint::CompactSet)
            );
        }
    }
}
