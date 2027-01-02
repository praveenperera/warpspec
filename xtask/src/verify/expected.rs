//! The one expected-result model every verification consumer judges against: the CPU sweep,
//! TLC's test-model suite gate and its baseline refresh, and release evidence (the TLC suite
//! summary and the Examples corpus comparison)
//!
//! A run is never judged by comparing its mismatch class with an earlier one. Each model has
//! one [`Expected`] result, parsed once from its source (a manifest `result` and `soundResult`,
//! a `results/tlc-suite/baseline.tsv` row, or a corpus oracle row), and each observed run gets
//! one [`Judgment`]. Only [`Judgment::Verified`] counts as evidence that an answer is right:
//! an expected refusal, a recorded deviation, a run with no answer and a model with no oracle
//! never do.
//!
//! A documented TLC soundness bug (`docs/tlc-compatibility.md`) is an
//! [`Expected::SoundCorrection`]: the sound answer passes, TLC's known-wrong answer always
//! fails, and any other answer fails. [`DOCUMENTED_TLC_BUGS`] lists every such model, and the
//! tests hold each source of expectations to it

use std::fmt;

use serde::{Deserialize, Serialize};

/// A documented TLC soundness bug or artificial implementation limit
#[derive(strum_macros::IntoStaticStr)]
#[strum(serialize_all = "snake_case")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum TlcBug {
    /// TLC's orbit-reduced liveness graph under `SYMMETRY` misses real liveness violations
    /// and reports spurious ones
    SymmetryLiveness,
    /// tlaplus#1515: TLC drops a pending `EXCEPT` update on a lazy function
    LazyExcept,
    /// TLC fingerprints distinct Unicode strings alike
    UnicodeFingerprint,
    /// TLC's integer overflow sizing a temporal formula's disjunctive normal form
    TemporalDnfLimit,
    /// VIEW merges states that disagree on temporal predicates or cycle closure
    ViewLiveness,
    /// TLC's simulator never checks an initial-state `PROPERTY`
    SimulationInitialProperty,
    /// A `SYMMETRY` set member that is not a permutation merges states and hides violations
    NonPermutationSymmetry,
    /// TLC follows an instance's substitution out of an `ENABLED` over an action composition and
    /// assigns two variables as one
    InstanceComposition,
    /// TLC identifies the variables of an `ENABLED`'s witness by their names alone
    EnabledVariableNames,
}

impl TlcBug {
    /// Every documented class
    pub const ALL: [Self; 9] = [
        Self::SymmetryLiveness,
        Self::LazyExcept,
        Self::UnicodeFingerprint,
        Self::TemporalDnfLimit,
        Self::ViewLiveness,
        Self::SimulationInitialProperty,
        Self::NonPermutationSymmetry,
        Self::InstanceComposition,
        Self::EnabledVariableNames,
    ];

    /// The class's name in a baseline row
    pub fn label(self) -> &'static str {
        self.into()
    }

    /// The class a baseline row names
    pub fn parse(label: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|b| b.label() == label)
    }
}

impl fmt::Display for TlcBug {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.label())
    }
}

/// Where a documented TLC bug's expectation is recorded
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BugSource {
    /// A `specs/regress/manifest.json` model's `soundResult`, by cfg path
    RegressManifest,
    /// A `results/tlc-suite/baseline.tsv` row, by test-model name
    TlcSuiteBaseline,
    /// An inline model whose integration test asserts the sound result
    IntegrationTest,
}

/// Every model `docs/tlc-compatibility.md` lists as a confirmed TLC soundness bug, with where
/// its expectation is recorded
pub const DOCUMENTED_TLC_BUGS: &[(&str, BugSource, TlcBug)] = {
    use BugSource::{IntegrationTest, RegressManifest, TlcSuiteBaseline};
    use TlcBug::{
        EnabledVariableNames, InstanceComposition, LazyExcept, NonPermutationSymmetry,
        SimulationInitialProperty, SymmetryLiveness, TemporalDnfLimit, UnicodeFingerprint,
        ViewLiveness,
    };
    &[
        ("ViewAtomsBranch", IntegrationTest, ViewLiveness),
        ("ViewPass", IntegrationTest, ViewLiveness),
        (
            "view_replay_checks_concrete_closure_even_without_trace_output",
            IntegrationTest,
            ViewLiveness,
        ),
        ("CappedLogs", IntegrationTest, ViewLiveness),
        ("CappedCount", IntegrationTest, ViewLiveness),
        ("CrossedPath", IntegrationTest, ViewLiveness),
        (
            "specs/regress/SymEdges.cfg",
            RegressManifest,
            SymmetryLiveness,
        ),
        (
            "specs/regress/SymFairExit.cfg",
            RegressManifest,
            SymmetryLiveness,
        ),
        (
            "specs/regress/SymMutexSFStarve.cfg",
            RegressManifest,
            SymmetryLiveness,
        ),
        ("symmetry/NQ/MC", TlcSuiteBaseline, SymmetryLiveness),
        ("BackNever", IntegrationTest, SymmetryLiveness),
        ("BackUnmet", IntegrationTest, SymmetryLiveness),
        ("MissedPath", IntegrationTest, SymmetryLiveness),
        ("SpuriousPath", IntegrationTest, SymmetryLiveness),
        ("NotPerm", IntegrationTest, NonPermutationSymmetry),
        ("Github1515Enabled", TlcSuiteBaseline, LazyExcept),
        ("Github1515Initial", TlcSuiteBaseline, LazyExcept),
        ("Github1515Liveness", TlcSuiteBaseline, LazyExcept),
        ("Github1515Nested", TlcSuiteBaseline, LazyExcept),
        ("Github1515Successor", TlcSuiteBaseline, LazyExcept),
        (
            "UnicodeFunctionFingerprint",
            TlcSuiteBaseline,
            UnicodeFingerprint,
        ),
        (
            "UnicodeRecordFingerprint",
            TlcSuiteBaseline,
            UnicodeFingerprint,
        ),
        (
            "UnicodeStringFingerprint",
            TlcSuiteBaseline,
            UnicodeFingerprint,
        ),
        ("SfIfLabelDnfLimit", IntegrationTest, TemporalDnfLimit),
        ("SfLimit", IntegrationTest, TemporalDnfLimit),
        ("Github742", TlcSuiteBaseline, TemporalDnfLimit),
        (
            "SimInitialProperty",
            IntegrationTest,
            SimulationInitialProperty,
        ),
        (
            "CounterInitProperty",
            IntegrationTest,
            SimulationInitialProperty,
        ),
        (
            "LiveReviewInitMany",
            IntegrationTest,
            SimulationInitialProperty,
        ),
        ("InitPropError", IntegrationTest, SimulationInitialProperty),
        (
            "CfgOverrideDefinedProp",
            IntegrationTest,
            SimulationInitialProperty,
        ),
        (
            "ConformInitError",
            IntegrationTest,
            SimulationInitialProperty,
        ),
        ("InitBadProp", IntegrationTest, SimulationInitialProperty),
        ("LiveDiv", IntegrationTest, SimulationInitialProperty),
        (
            "LiveInitOrderError",
            IntegrationTest,
            SimulationInitialProperty,
        ),
        (
            "LiveInitOrderFalse",
            IntegrationTest,
            SimulationInitialProperty,
        ),
        (
            "LiveInitPropOrder",
            IntegrationTest,
            SimulationInitialProperty,
        ),
        (
            "PropertiesInitial",
            IntegrationTest,
            SimulationInitialProperty,
        ),
        (
            "a_composition_an_instance_states_keeps_its_variables_apart",
            IntegrationTest,
            InstanceComposition,
        ),
        (
            "a_variable_passed_in_is_not_the_instance_variable_of_its_name",
            IntegrationTest,
            EnabledVariableNames,
        ),
    ]
};

/// The documented bug class of `model` from `source`, if it is one
pub fn documented_bug(source: BugSource, model: &str) -> Option<TlcBug> {
    DOCUMENTED_TLC_BUGS
        .iter()
        .find(|(m, s, _)| *s == source && *m == model)
        .map(|(_, _, bug)| *bug)
}

/// How an expected answer is compared with an observed one
pub trait Agrees<G: ?Sized> {
    /// Whether `got` gives this answer
    fn agrees(&self, got: &G) -> bool;

    /// Reject an incomplete reference before it can certify a corrected answer
    fn validate_correction(&self) -> Result<(), String> {
        Ok(())
    }
}

/// A documented TLC soundness bug's two answers, which no answer can give both of
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SoundCorrection<A> {
    bug: TlcBug,
    expected_sound: A,
    known_wrong_tlc: A,
}

impl<A> SoundCorrection<A> {
    /// The correction for `bug`; fails when one answer would also give the other, since then
    /// copying TLC's wrong answer could pass
    pub fn new(bug: TlcBug, expected_sound: A, known_wrong_tlc: A) -> Result<Self, String>
    where
        A: Agrees<A> + fmt::Debug,
    {
        expected_sound.validate_correction()?;
        if expected_sound.agrees(&known_wrong_tlc) || known_wrong_tlc.agrees(&expected_sound) {
            return Err(format!(
                "{bug}: the sound answer {expected_sound:?} does not tell TLC's known-wrong answer {known_wrong_tlc:?} apart"
            ));
        }
        Ok(Self {
            bug,
            expected_sound,
            known_wrong_tlc,
        })
    }

    /// The documented bug class
    pub fn bug(&self) -> TlcBug {
        self.bug
    }

    /// The answer warpspec must give
    pub fn expected_sound(&self) -> &A {
        &self.expected_sound
    }

    /// TLC's answer, which must always fail
    pub fn known_wrong_tlc(&self) -> &A {
        &self.known_wrong_tlc
    }

    /// The same correction over another answer type
    pub fn map<B>(self, mut f: impl FnMut(A) -> B) -> SoundCorrection<B> {
        SoundCorrection {
            bug: self.bug,
            expected_sound: f(self.expected_sound),
            known_wrong_tlc: f(self.known_wrong_tlc),
        }
    }

    /// Whether TLC's live answer is still the recorded known-wrong one; a TLC that now gives
    /// another answer leaves the recorded bug unconfirmed
    pub fn confirms_tlc<G: ?Sized>(&self, tlc: &G) -> bool
    where
        A: Agrees<G>,
    {
        self.known_wrong_tlc.agrees(tlc)
    }
}

/// What a check of one model must produce
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expected<A> {
    /// Ordinary TLC parity: the answer must agree with TLC's, and losing it fails
    MatchTlc(A),
    /// A documented TLC soundness bug: the sound answer passes, TLC's known-wrong answer and
    /// every other answer fail
    SoundCorrection(SoundCorrection<A>),
    /// An expected narrow refusal (or no recorded answer): stopping is expected and never
    /// verified, and an answer must agree with the reference, TLC's when it gave one, or fail
    NarrowRefusal(Option<A>),
    /// A recorded departure from TLC that is no TLC bug: tolerated only while the answer is
    /// exactly the recorded one, never verified, and an answer agreeing with TLC fixes it
    RecordedDeviation {
        /// The departing answer on record
        recorded: A,
        /// TLC's answer
        tlc: A,
    },
    /// No oracle: nothing an answer can be verified against
    Unjudged,
}

/// What a check observed
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Observed<G> {
    /// It answered
    Answer(G),
    /// It stopped without an answer (a refusal)
    Refused,
    /// It ran out of time
    Timeout,
}

/// Why an answer was right
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Basis {
    /// It agrees with TLC
    TlcParity,
    /// It is the sound answer where TLC's is known to be wrong
    SoundCorrection(TlcBug),
}

/// Why a check fails
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    /// The answer disagrees with TLC's
    DisagreesWithTlc,
    /// The answer is TLC's known-wrong answer for a documented bug
    KnownWrongTlc(TlcBug),
    /// The answer is neither the sound answer nor TLC's
    WrongAnswer(TlcBug),
    /// The answer is a recorded deviation's, changed to another answer that disagrees with TLC
    ChangedDeviation,
    /// An answer that agreed with TLC is gone
    LostAnswer,
    /// A run with a known wrong or corrected answer now times out, so nothing is resolved
    Unresolved,
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DisagreesWithTlc => f.write_str("the answer disagrees with TLC"),
            Self::KnownWrongTlc(bug) => {
                write!(f, "the answer is TLC's known-wrong answer ({bug})")
            }
            Self::WrongAnswer(bug) => write!(
                f,
                "the answer is neither the sound answer nor TLC's known-wrong one ({bug})"
            ),
            Self::ChangedDeviation => {
                f.write_str("a recorded deviation from TLC now gives another wrong answer")
            }
            Self::LostAnswer => f.write_str("an answer that agreed with TLC is gone"),
            Self::Unresolved => {
                f.write_str("a recorded wrong or corrected answer now times out, unresolved")
            }
        }
    }
}

/// How one observed run stands against its expected result
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Judgment {
    /// The answer is right: the only judgment that counts as verified evidence
    Verified(Basis),
    /// A recorded deviation gave its recorded answer again
    Deviation,
    /// Refusing a [`SoundCorrection`] gives no answer and differs from [`Failure::WrongAnswer`].
    /// The TLC suite and `check_sweep` still treat loss of a solved answer as a regression
    Refused,
    /// It timed out where no answer was expected
    Unanswered,
    /// There is no oracle to judge it by
    Unjudged,
    /// It fails
    Failed(Failure),
}

impl Judgment {
    /// Whether this is verified evidence that the answer is right
    pub fn is_verified(self) -> bool {
        matches!(self, Self::Verified(_))
    }

    /// The failure, if it fails
    pub fn failure(self) -> Option<Failure> {
        match self {
            Self::Failed(f) => Some(f),
            Self::Verified(_)
            | Self::Deviation
            | Self::Refused
            | Self::Unanswered
            | Self::Unjudged => None,
        }
    }
}

impl<A> Expected<A> {
    /// Judges `got`. Every pair is named, so a new variant cannot pass by falling through
    pub fn judge<G>(&self, got: &Observed<G>) -> Judgment
    where
        A: Agrees<G>,
    {
        use Judgment::{Deviation, Failed, Refused, Unanswered, Unjudged, Verified};
        match (self, got) {
            (Self::Unjudged, _) => Unjudged,
            (Self::MatchTlc(tlc), Observed::Answer(g)) => {
                if tlc.agrees(g) {
                    Verified(Basis::TlcParity)
                } else {
                    Failed(Failure::DisagreesWithTlc)
                }
            }
            (Self::MatchTlc(_), Observed::Refused | Observed::Timeout) => {
                Failed(Failure::LostAnswer)
            }
            // TLC's answer is checked first, so an answer that somehow gave both never passes
            (Self::SoundCorrection(c), Observed::Answer(g)) => {
                if c.known_wrong_tlc.agrees(g) {
                    Failed(Failure::KnownWrongTlc(c.bug))
                } else if c.expected_sound.agrees(g) {
                    Verified(Basis::SoundCorrection(c.bug))
                } else {
                    Failed(Failure::WrongAnswer(c.bug))
                }
            }
            // refusing is sound where TLC is wrong, but it is no evidence
            (Self::SoundCorrection(_), Observed::Refused) => Refused,
            (Self::SoundCorrection(_), Observed::Timeout) => Failed(Failure::Unresolved),
            (Self::NarrowRefusal(Some(reference)), Observed::Answer(g)) => {
                if reference.agrees(g) {
                    Verified(Basis::TlcParity)
                } else {
                    Failed(Failure::DisagreesWithTlc)
                }
            }
            (Self::NarrowRefusal(None), Observed::Answer(_)) => Unjudged,
            (Self::NarrowRefusal(_), Observed::Refused) => Refused,
            (Self::NarrowRefusal(_), Observed::Timeout) => Unanswered,
            (Self::RecordedDeviation { recorded, tlc }, Observed::Answer(g)) => {
                if tlc.agrees(g) {
                    Verified(Basis::TlcParity)
                } else if recorded.agrees(g) {
                    Deviation
                } else {
                    Failed(Failure::ChangedDeviation)
                }
            }
            (Self::RecordedDeviation { .. }, Observed::Refused) => Refused,
            (Self::RecordedDeviation { .. }, Observed::Timeout) => Failed(Failure::Unresolved),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// An answer as an exit code and an optional distinct count, agreeing on what it records
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    struct A(i32, Option<u64>);

    impl Agrees<A> for A {
        fn agrees(&self, got: &A) -> bool {
            self.0 == got.0 && self.1.is_none_or(|d| got.1 == Some(d))
        }
    }

    fn unicode() -> Expected<A> {
        Expected::SoundCorrection(
            SoundCorrection::new(TlcBug::UnicodeFingerprint, A(0, Some(2)), A(0, Some(1))).unwrap(),
        )
    }

    #[test]
    fn a_sound_correction_fails_tlcs_answer_and_any_other_wrong_one() {
        let e = unicode();
        assert_eq!(
            e.judge(&Observed::Answer(A(0, Some(1)))),
            Judgment::Failed(Failure::KnownWrongTlc(TlcBug::UnicodeFingerprint))
        );
        assert_eq!(
            e.judge(&Observed::Answer(A(0, Some(2)))),
            Judgment::Verified(Basis::SoundCorrection(TlcBug::UnicodeFingerprint))
        );
        assert_eq!(
            e.judge(&Observed::Answer(A(0, Some(3)))),
            Judgment::Failed(Failure::WrongAnswer(TlcBug::UnicodeFingerprint))
        );
        assert_eq!(e.judge::<A>(&Observed::Refused), Judgment::Refused);
        assert!(!e.judge::<A>(&Observed::Refused).is_verified());
        assert_eq!(
            e.judge::<A>(&Observed::Timeout),
            Judgment::Failed(Failure::Unresolved)
        );
    }

    #[test]
    fn a_correction_that_cannot_tell_tlc_apart_does_not_build() {
        // an exit code alone would accept TLC's 1 distinct state as the sound answer
        assert!(
            SoundCorrection::new(TlcBug::UnicodeFingerprint, A(0, None), A(0, Some(1))).is_err()
        );
        assert!(SoundCorrection::new(TlcBug::LazyExcept, A(12, None), A(12, None)).is_err());
        assert!(SoundCorrection::new(TlcBug::LazyExcept, A(12, None), A(0, None)).is_ok());
    }

    #[test]
    fn only_verified_judgments_are_evidence() {
        let deviation = Expected::RecordedDeviation {
            recorded: A(13, None),
            tlc: A(12, None),
        };
        assert_eq!(
            deviation.judge(&Observed::Answer(A(13, None))),
            Judgment::Deviation
        );
        assert_eq!(
            deviation.judge(&Observed::Answer(A(14, None))),
            Judgment::Failed(Failure::ChangedDeviation)
        );
        assert!(
            deviation
                .judge(&Observed::Answer(A(12, None)))
                .is_verified()
        );
        assert_eq!(
            Expected::<A>::Unjudged.judge(&Observed::Answer(A(0, None))),
            Judgment::Unjudged
        );
        let refusal = Expected::NarrowRefusal(Some(A(0, Some(3))));
        assert_eq!(refusal.judge::<A>(&Observed::Refused), Judgment::Refused);
        assert_eq!(refusal.judge::<A>(&Observed::Timeout), Judgment::Unanswered);
        assert_eq!(
            refusal.judge(&Observed::Answer(A(0, Some(4)))),
            Judgment::Failed(Failure::DisagreesWithTlc)
        );
        assert!(
            refusal
                .judge(&Observed::Answer(A(0, Some(3))))
                .is_verified()
        );
        let parity = Expected::MatchTlc(A(0, Some(3)));
        assert_eq!(
            parity.judge::<A>(&Observed::Refused),
            Judgment::Failed(Failure::LostAnswer)
        );
        for j in [
            Judgment::Deviation,
            Judgment::Refused,
            Judgment::Unanswered,
            Judgment::Unjudged,
            Judgment::Failed(Failure::LostAnswer),
        ] {
            assert!(!j.is_verified(), "{j:?}");
        }
    }

    #[test]
    fn every_documented_model_is_in_the_compatibility_doc() {
        let doc = include_str!("../../../docs/tlc-compatibility.md");
        use std::collections::BTreeSet;
        let table = doc
            .split_once("## Confirmed TLC soundness bugs")
            .unwrap()
            .1
            .split("\n## ")
            .next()
            .unwrap();
        let models: BTreeSet<_> = table
            .lines()
            .filter(|line| line.starts_with('|'))
            .skip(2)
            .flat_map(|row| {
                let names = row.split('|').nth(1).unwrap().trim();
                names.split(", ").map(move |name| {
                    name.strip_prefix('`')
                        .and_then(|s| s.strip_suffix('`'))
                        .unwrap_or_else(|| panic!("invalid model name in {row}"))
                })
            })
            .collect();
        let registered: BTreeSet<_> = DOCUMENTED_TLC_BUGS
            .iter()
            .map(|&(model, source, _)| match source {
                BugSource::RegressManifest => model
                    .rsplit('/')
                    .next()
                    .unwrap()
                    .strip_suffix(".cfg")
                    .unwrap(),
                BugSource::TlcSuiteBaseline | BugSource::IntegrationTest => model,
            })
            .collect();
        assert_eq!(registered.len(), DOCUMENTED_TLC_BUGS.len());
        assert_eq!(models, registered);
        for bug in TlcBug::ALL {
            assert_eq!(TlcBug::parse(bug.label()), Some(bug));
            assert!(
                DOCUMENTED_TLC_BUGS.iter().any(|(_, _, b)| *b == bug),
                "{bug}"
            );
        }
    }
}
