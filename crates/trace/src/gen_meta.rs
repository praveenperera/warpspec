//! What a `warpspec-gen` run tells warpspec, as typed JSON in the file `--meta-out` names
//!
//! The generator's stderr carries spec text (strings, record keys, printed values), so warpspec
//! never reads a control fact from it: a string spelling one of its lines could otherwise
//! forge a note, an effect or the symmetry mode. Every fact warpspec acts on travels here
//! instead, and stderr stays human output

use std::fmt;

use serde::{Deserialize, Serialize};

/// One of TLC's errors in its 32-bit integer arithmetic, each with TLC's message
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum IntError {
    /// A result outside TLC's integers, `Overflow when computing <computing>`
    /// (`EC.TLC_MODULE_OVERFLOW`)
    Overflow {
        /// The operation that exceeded the integer range
        computing: String,
    },
    /// `0^0 is undefined.` (`EC.TLC_MODULE_NULL_POWER_NULL`)
    ZeroPowZero,
    /// A negative exponent (`EC.TLC_MODULE_ARGUMENT_ERROR`)
    NegativeExponent(String),
}

impl IntError {
    const OVERFLOW: &str = "Overflow when computing ";
    const ZERO_POW: &str = "0^0 is undefined.";
    const NEG_EXPONENT: &str =
        "The second argument of ^ should be a natural number, but instead it is:";

    /// The operation TLC's message `m` says overflowed, if it reports an overflow
    pub fn computing(m: &str) -> Option<&str> {
        let computing = m.strip_prefix(Self::OVERFLOW)?;
        Some(computing.lines().next().unwrap_or_default().trim())
    }

    /// The error TLC's message `m` reports, as the generator words it (gen/src/stage.rs's
    /// `is_int_error`), if it is one
    pub fn parse(m: &str) -> Option<Self> {
        if let Some(computing) = Self::computing(m) {
            return Some(Self::Overflow {
                computing: computing.to_string(),
            });
        }
        if m.trim() == Self::ZERO_POW {
            return Some(Self::ZeroPowZero);
        }
        m.strip_prefix(Self::NEG_EXPONENT)
            .map(|e| Self::NegativeExponent(e.trim().to_string()))
    }

    /// TLC's message
    pub fn message(&self) -> String {
        match self {
            Self::Overflow { computing } => format!("{}{computing}", Self::OVERFLOW),
            Self::ZeroPowZero => Self::ZERO_POW.to_string(),
            Self::NegativeExponent(e) => format!("{}\n{e}", Self::NEG_EXPONENT),
        }
    }

    /// TLC's code for it under `-tool`
    pub fn code(&self) -> u16 {
        match self {
            Self::Overflow { .. } => 2178,
            Self::ZeroPowZero => 2180,
            Self::NegativeExponent(_) => 2169,
        }
    }
}

/// Everything a generator run says for warpspec. The generator writes it once its arguments
/// parse, with only `contract`, so a run that crashes leaves a record without `finished`, and
/// again when the run ends
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct GenMeta {
    /// Runner entry points of a successfully generated model
    #[serde(default)]
    pub runner: Option<RunnerFeatures>,
    /// `GENERATOR_CONTRACT` of the generator that wrote it
    pub contract: u32,
    /// Compile-time `warpspec-abi` schema fingerprint (`warpspec_abi::ABI_SCHEMA_HASH`),
    /// detecting any ABI wire drift automatically
    #[serde(default)]
    pub abi_hash: u64,
    /// The identity of the running generator executable (its file's device, inode, size,
    /// times and path), which warpspec compares across a check's generator runs so one
    /// replaced partway through is refused; None where the platform gives none
    #[serde(default)]
    pub generator_id: Option<String>,
    /// Whether the run reached its end, failed or not; a crashed run's record says false
    #[serde(default)]
    pub finished: bool,
    /// Notes for the user, such as liveness skipped or an INSTANCE not expanded; display text
    /// that may quote the spec, so nothing reads a decision from it
    #[serde(default)]
    pub notes: Vec<String>,
    /// What the ASSUMEs and constant definitions printed through Print and PrintT, one line
    /// each, as TLC prints them before its search; empty under `--no-effects`
    #[serde(default)]
    pub prints: Vec<String>,
    /// What evaluating the constants read, printed or wrote, once the run named them all;
    /// None when it stopped before it did
    #[serde(default)]
    pub effects: Option<Vec<Effect>>,
    /// The model's size, once the model is written
    #[serde(default)]
    pub summary: Option<Summary>,
    /// The overflow sites the model's failed checks name, in id order
    #[serde(default)]
    pub sites: Vec<Site>,
    /// Next's actions in the order TLC's coverage lists them
    #[serde(default)]
    pub actions: Vec<String>,
    /// The temporal checks of a cfg with a SYMMETRY, None for a model without both
    #[serde(default)]
    pub symmetry_liveness: Option<UnderSymmetry>,
    /// What a run that computes all of Init before it checks a state meets past an error on
    /// Init's first state, or a CONSTRAINT error on an initial state hides from `--simulate`
    #[serde(default)]
    pub init_cut: InitCut,
    /// Why the run failed, None for a run that succeeded or crashed
    #[serde(default)]
    pub failure: Option<GenFailure>,
    /// Typed actionable hint attached to [`Self::failure`], so `warpspec` never scans error
    /// text to pick a hint
    #[serde(default)]
    pub hint: Option<GenHint>,
    /// Whether `--no-effects` refused a process, or a write before one, whose result the
    /// evaluation needed: only then may a run that performs the effects get further
    #[serde(default)]
    pub withheld: bool,
    /// The SPECIFICATION has no `[][Next]_v`, so an error computing a successor is TLC's
    /// error with no action
    #[serde(default)]
    pub no_next_action: bool,
    /// How TLC holds the sets each state variable stores, for every variable that does not
    /// hold only listed sets, which an evaluation over a printed state reads the variable
    /// through; None for a run that wrote no model
    #[serde(default)]
    pub stored_sets: Option<StoredSets>,
}

/// Entry points shared by the generated Rust and lowered models
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct RunnerFeatures {
    /// Whether runtime hooks are needed and whether they require one worker
    #[serde(deserialize_with = "Option::deserialize")]
    pub one_worker: Option<bool>,
    /// Whether each invariant can be checked separately
    pub invariant_failed: bool,
}

impl GenMeta {
    /// The record a run starts with, before it has said anything
    pub fn started() -> Self {
        Self {
            contract: crate::GENERATOR_CONTRACT,
            abi_hash: warpspec_abi::ABI_SCHEMA_HASH,
            ..Self::default()
        }
    }
}

/// What a model whose Init stops at TLC's error leaves out, which a run that computes all of
/// Init before it checks a state, or checks a state's invariants before its CONSTRAINT,
/// cannot do without
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct InitCut {
    /// Init failed before emitting any state, so the search has known zero totals
    #[serde(default)]
    pub before_first: bool,
    /// Prints, writes or checks the generator cannot settle in Init's later branches, which
    /// TLC's `-dfid` and `-simulate` meet as they compute all of Init before checking a
    /// state, and its `-continue` as it goes on to them
    pub later_init: bool,
    /// A CONSTRAINT error on an initial state whose invariants could fail or run effects,
    /// which TLC's simulation checks before the CONSTRAINT
    #[serde(default)]
    pub constraint_error: bool,
    /// An error on an initial state after the first, where TLC's search and its `-continue`
    /// stop computing Init, which leaves out prints, writes, checks or errors TLC's `-dfid`
    /// and `-simulate` meet as they compute all of Init before checking a state
    #[serde(default)]
    pub whole_init: bool,
}

/// One thing evaluating the constants did outside the spec and cfg
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Effect {
    /// Printed through TLC's Print or PrintT
    Prints,
    /// Wrote this file
    Writes(String),
    /// Started this IOUtils command, which `--no-effects` refuses unless its `--io-replay`
    /// record holds what it gave
    Runs(String),
    /// Read the environment, the time, a file or the generator seed
    Reads(String),
}

impl fmt::Display for Effect {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Effect::Prints => f.write_str("prints"),
            Effect::Writes(p) => write!(f, "writes {p}"),
            Effect::Runs(c) => write!(f, "runs {c}"),
            Effect::Reads(w) => write!(f, "reads {w}"),
        }
    }
}

/// The written model's size
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Summary {
    pub words: u64,
    pub slots: u64,
    pub initial_states: u64,
    pub deadlock: bool,
    pub liveness_checks: u64,
}

impl fmt::Display for Summary {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{} words, {} slots, {} initial states, deadlock check {}, {} liveness checks",
            self.words, self.slots, self.initial_states, self.deadlock, self.liveness_checks
        )
    }
}

/// What a site's check stops on
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SiteKind {
    /// An integer past the range its encoding holds
    Int,
    /// A sequence longer than its encoding holds
    SeqLen,
    /// A sparse set with more members than its encoding's capacity holds
    SetCap,
    /// A value no wider layout holds, such as one outside a finite universe
    Value,
    /// The successor check stopped at an unsupported effect
    RuntimeEffect,
    /// An overflow of the check keyed by `at` reached an effect in the invariant named by `detail`
    InvariantEffect,
    /// A sequence past the widest one the generator packs, whatever the flags
    Limit,
    /// A sequence cut short in a successor the CONSTRAINT prunes, at the capacity the
    /// CONSTRAINT's cap gives it, which `--seq-cap-room` widens by the one element TLC reads
    Cut,
    /// A state TLC cannot fingerprint, such as one holding `{1, TRUE}`: TLC's own error,
    /// which it raises fingerprinting a successor its constraints keep, so the check is
    /// placed as the encoding's are but reported as TLC reports it
    Fingerprint,
}

/// One overflow site of a generated model
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Site {
    /// The value `build` leaves in the successor's first word, from 1
    pub id: u64,
    pub kind: SiteKind,
    /// The variable being stored, or the operator whose result leaves the encoding
    pub at: String,
    /// What the encoding holds there, such as `at most 31`
    pub detail: String,
}

/// How TLC holds the sets the state variables store, as the generator settled it over every
/// value its staged Init and Next store, keyed by variable. A variable absent holds only listed
/// sets. A printed state lists every set, so an evaluation over one after the check (an
/// error's class, an ALIAS) reads each variable through this as the model reads it
pub type StoredSets = std::collections::BTreeMap<String, VarSets>;

/// How TLC holds the sets one state variable stores: its own set and the sets at the places
/// inside its value
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct VarSets {
    pub set: SetForm,
    pub places: Places,
}

/// How TLC holds the sets stored at one place
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SetForm {
    /// Always a listed `SetEnumValue`
    Listed,
    /// Always an `IntervalValue`
    Interval,
    /// A listed `SetEnumValue` in some states and an `IntervalValue` in others
    EnumOrInterval,
    /// Always a `SubsetValue`
    Subset,
    /// `{}` in some states and a `SubsetValue` in others
    EmptyOrSubset,
    /// A listed set in some states and one derived from `SubsetValue`s over scalars of this
    /// kind in others
    EnumOrSubset(ScalarBase),
    /// Mixed or unknown, or a form this record does not carry, such as one constant lazy
    /// set: a read of it stops where TLC's form decides the answer
    Unknown,
}

/// The kind of the scalars a `SubsetValue` ranges over
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ScalarBase {
    Int,
    Bool,
    Str,
    /// Model values typed by this letter (`A_x`)
    TypedModel(char),
}

/// How TLC holds the sets at the places inside a value: its record fields, tuple components
/// or function images
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Places {
    /// Every set stored here or inside it is listed
    Listed,
    /// Sets are stored here, held in this form
    Set(SetForm),
    /// The places at each key, sorted by key; a key not listed holds listed sets
    Keys(Vec<(PlaceKey, Places)>),
    /// Places the generator does not follow, which a read stops on
    Unknown,
}

/// The key of a place inside a record, tuple or function
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PlaceKey {
    Int(i64),
    Str(String),
    Bool(bool),
    Model(String),
    /// Any other key, such as a set, as its TLA+ text
    Value(String),
}

/// The temporal checks of a model whose cfg has a SYMMETRY
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnderSymmetry {
    /// The PROPERTIES with a check that needs a tableau, in the cfg's order. TLC checks one
    /// over the concrete states of each orbit in its search order, so a check over the orbits
    /// would not reproduce its verdict, and the host checks such a model over every state
    pub tableau: Vec<String>,
}

/// Typed actionable hint emitted alongside a generator failure
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GenHint {
    /// Suggest `--lib` for a missing module
    MissingModule,
    /// Suggest `--skip-liveness` for an unsupported liveness/fairness/PROPERTY construct
    SkipLiveness,
}

impl GenHint {
    pub const fn abi_kind(self) -> warpspec_abi::GenHintKind {
        match self {
            Self::MissingModule => warpspec_abi::GenHintKind::MissingModule,
            Self::SkipLiveness => warpspec_abi::GenHintKind::SkipLiveness,
        }
    }

    pub const fn from_abi_kind(kind: warpspec_abi::GenHintKind) -> Self {
        match kind {
            warpspec_abi::GenHintKind::MissingModule => Self::MissingModule,
            warpspec_abi::GenHintKind::SkipLiveness => Self::SkipLiveness,
        }
    }
}

impl Serialize for GenHint {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.abi_kind().as_wire())
    }
}

impl<'de> Deserialize<'de> for GenHint {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let s = String::deserialize(deserializer)?;
        warpspec_abi::GenHintKind::from_wire(&s)
            .map(Self::from_abi_kind)
            .ok_or_else(|| serde::de::Error::custom(format!("unknown GenHint: {s}")))
    }
}

/// Typed reason TLC failed to build a temporal formula's tableau
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TemporalFailure {
    /// A constant part is no Boolean, `EC.TLC_EXPECTED_VALUE`, naming the expression
    NotBoolean(String),
    /// `<><<A>>_v` under no `[]`, `EC.TLC_LIVE_WRONG_FORMULA_FORMAT`
    ActionForm,
    /// `x \div 0` in a constant part, `EC.TLC_MODULE_DIVISION_BY_ZERO`
    DivisionByZero,
    /// Non-terminating recursive temporal operator during tableau construction,
    /// `EC.SYSTEM_STACK_OVERFLOW` (exit 255)
    StackOverflow,
    /// Temporal formula TLC rejects during spec/liveness processing (e.g., `[]P` of a state
    /// predicate in SPECIFICATION), `EC.TLC_LIVE_CANNOT_HANDLE_FORMULA` (exit 255)
    CannotHandleFormula(String),
    /// Any other error, which TLC reports as an EvalException
    Eval(String),
}

impl Serialize for TemporalFailure {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let detail = match self {
            Self::NotBoolean(e) | Self::CannotHandleFormula(e) | Self::Eval(e) => Some(e.as_str()),
            Self::ActionForm | Self::DivisionByZero | Self::StackOverflow => None,
        };
        let mut map = serializer.serialize_map(Some(if detail.is_some() { 2 } else { 1 }))?;
        map.serialize_entry("kind", self.abi_kind().as_wire())?;
        if let Some(d) = detail {
            map.serialize_entry("detail", d)?;
        }
        map.end()
    }
}

impl<'de> Deserialize<'de> for TemporalFailure {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        #[derive(Deserialize)]
        struct Wire {
            kind: String,
            #[serde(default)]
            detail: Option<String>,
        }
        let w = Wire::deserialize(deserializer)?;
        let kind = warpspec_abi::TemporalFailureKind::from_wire(&w.kind).ok_or_else(|| {
            serde::de::Error::custom(format!("unknown TemporalFailure: {}", w.kind))
        })?;
        match kind {
            warpspec_abi::TemporalFailureKind::NotBoolean => w
                .detail
                .map(Self::NotBoolean)
                .ok_or_else(|| serde::de::Error::missing_field("detail")),
            warpspec_abi::TemporalFailureKind::ActionForm => Ok(Self::ActionForm),
            warpspec_abi::TemporalFailureKind::DivisionByZero => Ok(Self::DivisionByZero),
            warpspec_abi::TemporalFailureKind::StackOverflow => Ok(Self::StackOverflow),
            warpspec_abi::TemporalFailureKind::CannotHandleFormula => w
                .detail
                .map(Self::CannotHandleFormula)
                .ok_or_else(|| serde::de::Error::missing_field("detail")),
            warpspec_abi::TemporalFailureKind::Eval => w
                .detail
                .map(Self::Eval)
                .ok_or_else(|| serde::de::Error::missing_field("detail")),
        }
    }
}

impl TemporalFailure {
    const NOT_BOOLEAN: &str = "TLC expected a boolean value, but did not find one. ";
    const ACTION_FORM: &str =
        "Temporal formulas containing actions must be of forms <>[]A or []<>A.";
    const DIVISION_BY_ZERO: &str = "The second argument of \\div is 0.";
    const STACK_OVERFLOW: &str = "This was a Java StackOverflowError. It was probably the result\n\
        of an incorrect recursive function definition that caused TLC to enter\n\
        an infinite loop when trying to compute the function or its application\n\
        to an element in its putative domain.";
    const CANNOT_HANDLE_FORMULA: &str = "TLC cannot handle the temporal formula ";

    pub const fn abi_kind(&self) -> warpspec_abi::TemporalFailureKind {
        match self {
            Self::NotBoolean(_) => warpspec_abi::TemporalFailureKind::NotBoolean,
            Self::ActionForm => warpspec_abi::TemporalFailureKind::ActionForm,
            Self::DivisionByZero => warpspec_abi::TemporalFailureKind::DivisionByZero,
            Self::StackOverflow => warpspec_abi::TemporalFailureKind::StackOverflow,
            Self::CannotHandleFormula(_) => warpspec_abi::TemporalFailureKind::CannotHandleFormula,
            Self::Eval(_) => warpspec_abi::TemporalFailureKind::Eval,
        }
    }

    /// TLC's message, or the generator's for `Eval`
    pub fn message(&self) -> String {
        match self {
            Self::NotBoolean(e) => format!("{}{e}", Self::NOT_BOOLEAN),
            Self::ActionForm => Self::ACTION_FORM.to_string(),
            Self::DivisionByZero => Self::DIVISION_BY_ZERO.to_string(),
            Self::StackOverflow => Self::STACK_OVERFLOW.to_string(),
            Self::CannotHandleFormula(loc) => format!("{}{loc}", Self::CANNOT_HANDLE_FORMULA),
            Self::Eval(m) => m.clone(),
        }
    }
}

/// Why a generator run failed, with TLC's verdict where TLC fails the same way
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum GenFailure {
    /// TLC fails while constructing the action list before checking assumptions, exit 255
    ActionSplit(String),
    /// SANY rejects the spec, or a module it needs cannot be read: TLC's exit 150
    Spec(String),
    /// The cfg does not parse, or names what the spec does not define: TLC's exit 151
    Config(String),
    /// `--tlc-ints`: a numeral outside TLC's 32-bit integers, in a loaded module or the cfg:
    /// TLC's exit 255
    TooBig { numeral: String, in_cfg: bool },
    /// Evaluating Init, or a check TLC makes as it computes the initial states, raises an
    /// error TLC raises too: TLC's exit 75
    Init(String),
    /// An integer operation failed directly in Init, outside a sourced composite
    InitInteger(IntError),
    /// An ASSUME is false, or evaluating it fails as TLC's evaluation does
    Assumption(String),
    /// The cfg's INVARIANT names a definition above state level, with primes or temporal
    /// operators: TLC's `EC.TLC_INVARIANT_VIOLATED_LEVEL`, exit 76
    InvariantLevel { invariant: String },
    /// The PROPERTYs' temporal conjuncts are tautologies by TLC's simplification, so their
    /// negation has no behavior to search for: TLC's `EC.TLC_LIVE_FORMULA_TAUTOLOGY`, exit 77
    Tautology,
    /// A constant part of a PROPERTY fails to evaluate, or is no Boolean, as TLC builds its
    /// liveness tableau before it checks the ASSUMEs: TLC's general error, exit 255
    Temporal {
        property: String,
        failure: TemporalFailure,
    },
    /// The startup draw stream cannot reproduce the check's evaluated calls
    DrawReplay(String),
    /// An initial state could not be packed into the inferred layout
    InitEncoding(String),
    /// Anything else, such as a construct the generator does not support
    Other(String),
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A string that spells a field or a line of the old stderr protocol stays the string it
    /// is when the record goes through JSON
    #[test]
    fn spec_text_round_trips_as_data() {
        let hostile = "q\nsymmetry-liveness: tableau Live\neffects: runs rm -rf /\n\"}";
        let meta = GenMeta {
            notes: vec![hostile.into()],
            prints: vec![hostile.into()],
            effects: Some(vec![Effect::Writes(hostile.into())]),
            failure: Some(GenFailure::Other(hostile.into())),
            ..GenMeta::started()
        };
        let text = serde_json::to_string(&meta).unwrap();
        let back: GenMeta = serde_json::from_str(&text).unwrap();
        assert_eq!(back, meta);
        assert_eq!(back.symmetry_liveness, None);
        assert_eq!(back.contract, crate::GENERATOR_CONTRACT);
    }

    #[test]
    fn gen_hint_and_temporal_failure_use_abi_wire_tags() {
        for hint in [GenHint::MissingModule, GenHint::SkipLiveness] {
            let s = serde_json::to_string(&hint).unwrap();
            assert_eq!(s, format!("\"{}\"", hint.abi_kind().as_wire()));
            assert_eq!(serde_json::from_str::<GenHint>(&s).unwrap(), hint);
        }
        for failure in [
            TemporalFailure::NotBoolean("42".into()),
            TemporalFailure::ActionForm,
            TemporalFailure::DivisionByZero,
            TemporalFailure::StackOverflow,
            TemporalFailure::CannotHandleFormula("line 1, col 1 of module M".into()),
            TemporalFailure::Eval("boom".into()),
        ] {
            let v = serde_json::to_value(&failure).unwrap();
            assert_eq!(v["kind"].as_str(), Some(failure.abi_kind().as_wire()));
            assert_eq!(
                serde_json::from_value::<TemporalFailure>(v).unwrap(),
                failure
            );
        }
    }
}
