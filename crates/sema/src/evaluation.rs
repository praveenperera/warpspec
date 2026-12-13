//! TLC constant processing and reuse of evaluated values

use crate::Level;
use crate::overrides::{JavaOverride, OverrideEffect};

/// What SpecProcessor retains after a successful evaluation
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Startup {
    /// Evaluate in the caller's context
    #[default]
    PerUse,
    /// Keep the result of the definition
    Value,
    /// Keep a recursive function's domain and defer its entries until application
    Domain,
}

impl Startup {
    /// Selects the cached object for a definition eligible for constant processing
    pub fn of(level: Level, eligible: bool, recursive_function: bool) -> Self {
        match (level, eligible, recursive_function) {
            (Level::Constant, true, true) => Self::Domain,
            (Level::Constant, true, false) => Self::Value,
            _ => Self::PerUse,
        }
    }

    /// Whether a reference can read the computed value directly
    pub fn keeps_value(self) -> bool {
        self == Self::Value
    }

    /// Whether application shares the original domain
    pub fn keeps_domain(self) -> bool {
        self == Self::Domain
    }
}

impl JavaOverride {
    /// Operators whose values depend on the active checker even with constant arguments
    pub fn per_use(self) -> bool {
        matches!(
            self,
            Self::TlcGet
                | Self::Trace
                | Self::CounterExample
                | Self::TlcCache
                | Self::PickSuccessor
        )
    }

    /// Whether the operator can change what a later file read observes
    pub fn changes_files(self) -> bool {
        self.operator().effect.requires_permission() && !matches!(self, Self::Print | Self::PrintT)
    }

    /// Whether the operator reads a file whose contents may change during evaluation
    pub fn reads_file(self) -> bool {
        self.operator().effect == OverrideEffect::Read
            && !matches!(self, Self::JavaTime | Self::IoEnv)
    }

    /// Whether evaluating a constant needs its position in TLC's startup order
    pub fn ordered(self) -> bool {
        matches!(
            self.operator().effect,
            OverrideEffect::Read
                | OverrideEffect::Write
                | OverrideEffect::Process
                | OverrideEffect::Random
        )
    }

    /// Whether the result can be reused solely on the basis of arguments and state
    pub fn pure(self) -> bool {
        self.operator().effect == OverrideEffect::Pure
    }

    /// File writers supported during sequential state enumeration
    pub fn runtime_writer(self) -> bool {
        matches!(
            self,
            Self::JsonSerialize | Self::CsvWrite | Self::CsvWriteRecord | Self::CborSerialize
        )
    }
}
