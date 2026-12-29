//! Evaluation dependencies of a resolved builtin, shared by the interpreter and compiler
//!
//! Hidden state, the lexical level of an argument and permission to replay are different
//! questions. For example Print observes both operands, but only its result carries level

use crate::hir::{BuiltinId, JavaNative};
use crate::level::{JavaOp, LevelSemantics, sany_ignores};
use crate::overrides::{JavaOverride, OverrideEffect};

/// What evaluating something may do beyond computing a value, as a set of kinds of effect and
/// dependency
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Uses(u16);

impl Uses {
    /// No dependency outside the operands
    pub const NONE: Self = Self(0);
    /// Prints a line
    pub const PRINTS: Self = Self(1);
    /// Reads a TLC register
    pub const READS_REGISTERS: Self = Self(1 << 1);
    /// Writes a TLC register (`TLCSet`)
    pub const WRITES_REGISTERS: Self = Self(1 << 2);
    /// Consumes random draws
    pub const DRAWS: Self = Self(1 << 3);
    /// Reads a file, the environment or the clock
    pub const READS_HOST: Self = Self(1 << 4);
    /// Writes a file or runs a process
    pub const WRITES_HOST: Self = Self(1 << 5);
    /// Creates model values that later decoders see
    pub const NAMES: Self = Self(1 << 6);
    /// Depends on the run, the worker or the evaluation's context
    pub const CONTEXT: Self = Self(1 << 7);
    /// Reads the behavior leading to the state (`Trace`)
    pub const TRACE: Self = Self(1 << 8);
    /// Reads the level of the state being expanded
    pub const LEVEL: Self = Self(1 << 9);
    /// Reads the action used to reach the state
    pub const ACTION: Self = Self(1 << 10);
    /// Reads a search statistic
    pub const COUNTERS: Self = Self(1 << 11);
    /// Every kind, for what the analysis cannot see into
    pub const ALL: Self = Self((1 << 12) - 1);

    /// Both sets' kinds
    pub const fn with(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// The kinds that are not in `other`
    pub const fn without(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    /// Whether any kind of `other` is here
    pub const fn any_of(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }

    /// Whether evaluating does nothing but compute a value from its inputs and the state
    pub const fn is_pure(self) -> bool {
        self.0 == 0
    }

    /// Whether evaluating changes what TLC prints or writes, or what a later evaluation sees
    pub const fn observable(self) -> bool {
        self.any_of(Self(
            Self::PRINTS.0
                | Self::WRITES_REGISTERS.0
                | Self::DRAWS.0
                | Self::WRITES_HOST.0
                | Self::NAMES.0,
        ))
    }

    /// Whether a later evaluation can see another value whatever the registers hold: it draws,
    /// or reads the host, the run's context or the behavior
    pub const fn varies(self) -> bool {
        self.any_of(Self(
            Self::DRAWS.0
                | Self::READS_HOST.0
                | Self::CONTEXT.0
                | Self::TRACE.0
                | Self::LEVEL.0
                | Self::ACTION.0
                | Self::COUNTERS.0,
        ))
    }
}

/// A key whose dependencies are known before evaluating TLCGet
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GetKey {
    /// An integer or a local known to hold an integer
    Numbered,
    /// The depth of the current state
    Level,
    /// The incoming action
    Action,
    /// One or more search statistics
    Counters,
    /// Run configuration or the current context
    Context,
    /// A register name, all registers, or a key not yet computed
    Other,
}

impl GetKey {
    /// Interpret a string key once for both dependency analysis and the evaluator
    pub fn literal(key: &str) -> Option<Self> {
        Some(match key {
            "level" => Self::Level,
            "action" => Self::Action,
            "diameter" | "distinct" | "generated" | "queue" | "stats" => Self::Counters,
            "config" | "duration" | "revision" | "spec" => Self::Context,
            "all" | "all:named" => Self::Other,
            _ => return None,
        })
    }

    /// The run state read by this key, conservative for an unknown key
    pub fn reads(self) -> Uses {
        match self {
            Self::Numbered => Uses::READS_REGISTERS,
            Self::Level => Uses::LEVEL,
            Self::Action => Uses::ACTION,
            Self::Counters => Uses::COUNTERS,
            Self::Context => Uses::CONTEXT,
            Self::Other => Uses::READS_REGISTERS
                .with(Uses::CONTEXT)
                .with(Uses::LEVEL)
                .with(Uses::ACTION)
                .with(Uses::COUNTERS),
        }
    }
}

/// Which arguments propagate variable reads through the written definition
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ArgumentScope {
    All,
    Written(BuiltinId),
    NoneVisible,
}

/// How a deferred evaluation can enter an operator
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Replay {
    /// No builtin effect to defer
    Direct,
    /// A verifier can read a fixed numbered register
    ReadRegister,
    /// Arguments can fail before the write
    WriteRegister,
    /// Requires an execution that permits the effect
    Effect,
    /// The native override owns its permission check
    Native,
}

/// Effects the compiled search can express directly
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompilerEffect {
    /// No runtime effect
    Pure,
    /// A read of the register array or a checker statistic
    ReadRegister,
    /// A write to the register array
    WriteRegister,
    /// Output on TLC's print stream
    Print,
    /// Consumes a random draw
    Draw,
    /// No compiled effect plan
    Unknown,
}

/// Evaluation facts for one builtin, before resolving any key or operator arguments
#[derive(Clone, Copy, Debug)]
pub struct BuiltinFacts {
    uses: Uses,
    replay: Replay,
    compiler: CompilerEffect,
    scope: ArgumentScope,
    early: bool,
}

impl BuiltinId {
    /// Project the catalog entry into the decisions that evaluation can make
    pub fn facts(self) -> BuiltinFacts {
        use CompilerEffect as C;
        use JavaOverride as J;
        let (uses, replay, compiler) = match self.effect_source() {
            Some(J::TlcGet) => (GetKey::Other.reads(), Replay::ReadRegister, C::ReadRegister),
            Some(J::TlcSet) => (
                Uses::WRITES_REGISTERS,
                Replay::WriteRegister,
                C::WriteRegister,
            ),
            Some(J::Print | J::PrintT) => (Uses::PRINTS, Replay::Effect, C::Print),
            Some(J::RandomElement) => (Uses::DRAWS, Replay::Effect, C::Draw),
            Some(J::JavaTime) => (Uses::READS_HOST, Replay::Effect, C::Unknown),
            Some(id) => {
                let uses = match id.operator().effect {
                    OverrideEffect::Pure => Uses::NONE,
                    OverrideEffect::Read => Uses::READS_HOST,
                    OverrideEffect::Write => Uses::WRITES_HOST.with(Uses::PRINTS),
                    OverrideEffect::Process => Uses::WRITES_HOST.with(Uses::READS_HOST),
                    OverrideEffect::Names => Uses::NAMES,
                    OverrideEffect::Registers if id.may_write_registers() => {
                        Uses::READS_REGISTERS.with(Uses::WRITES_REGISTERS)
                    }
                    OverrideEffect::Registers => Uses::READS_REGISTERS,
                    OverrideEffect::State if id == J::Trace => Uses::TRACE,
                    OverrideEffect::State => Uses::CONTEXT,
                    OverrideEffect::Random => Uses::DRAWS,
                };
                (
                    uses,
                    Replay::Native,
                    if uses.is_pure() { C::Pure } else { C::Unknown },
                )
            }
            None if self == Self::DotDiGraph => (Uses::CONTEXT, Replay::Direct, C::Pure),
            None => (Uses::NONE, Replay::Direct, C::Pure),
        };
        BuiltinFacts {
            uses,
            replay,
            compiler,
            scope: argument_scope(self),
            early: uses.is_pure() && self != Self::Any && !self.may_make_string(|_| false),
        }
    }
}

impl BuiltinFacts {
    /// Conservative dependencies before resolving the key of a register read
    pub fn uses(self) -> Uses {
        self.uses
    }

    /// Whether a constraint can run before all successor variables are bound
    pub fn early(self) -> bool {
        self.early
    }

    /// Whether TLCEval can observe a different result or effect on another evaluation
    pub fn observes_run(self) -> bool {
        !self.uses.is_pure()
    }

    /// How a deferred interpreter call treats the operator
    pub fn replay(self) -> Replay {
        self.replay
    }

    /// What the compiler must represent or decline
    pub fn compiler(self) -> CompilerEffect {
        self.compiler
    }

    /// Whether SANY sees a state read in this argument
    pub fn carries_level(self, index: usize) -> bool {
        match self.scope {
            ArgumentScope::All => true,
            ArgumentScope::Written(b) => !sany_ignores(b, index),
            ArgumentScope::NoneVisible => false,
        }
    }
}

/// Whether the written definition uses this argument at its own level.
/// Naturals defines multiplication as TRUE. TLC's Assert uses only its
/// condition and Print only its return value. For external overrides require
/// evidence that the argument contributes to the level before relying on it
fn argument_scope(b: BuiltinId) -> ArgumentScope {
    use ArgumentScope::{All, NoneVisible, Written};
    use BuiltinId as B;
    if let Some(op) = JavaOp::of_builtin(b) {
        return if op.read(LevelSemantics::SanyLexical).1 {
            All
        } else {
            NoneVisible
        };
    }
    match b {
        B::Assert | B::Print | B::Times | B::PrintT | B::TlcGet | B::TlcSet => Written(b),
        B::Java(
            JavaNative::IsABag
            | JavaNative::BagIn
            | JavaNative::CopiesIn
            | JavaNative::BagCardinality
            | JavaNative::BagCup
            | JavaNative::TlcModelValue,
        ) => All,
        B::Java(_)
        | B::FoldSet
        | B::FoldFunction
        | B::FoldSeq
        | B::FoldFunctionOnSet
        | B::FoldLeft
        | B::FoldRight
        | B::FoldLeftDomain
        | B::FoldRightDomain
        | B::Quantify
        | B::SelectInSeq
        | B::SelectInSubSeq
        | B::SelectLastInSeq
        | B::SelectLastInSubSeq
        | B::RemoveFirstMatch
        | B::FoldBag
        | B::DotDiGraph => NoneVisible,
        B::BagMethod(_)
        | B::Plus
        | B::Minus
        | B::Div
        | B::Mod
        | B::Pow
        | B::Lt
        | B::Gt
        | B::Le
        | B::Ge
        | B::Range
        | B::Neg
        | B::Nat
        | B::IntSet
        | B::Real
        | B::Union
        | B::Intersect
        | B::SetMinus
        | B::Subseteq
        | B::Subset
        | B::BigUnion
        | B::Domain
        | B::Boolean
        | B::Strings
        | B::Seq
        | B::Len
        | B::Concat
        | B::Append
        | B::Head
        | B::Tail
        | B::SubSeq
        | B::SelectSeq
        | B::IsFiniteSet
        | B::Cardinality
        | B::JavaTime
        | B::ColonGt
        | B::AtAt
        | B::Permutations
        | B::SortSeq
        | B::RandomElement
        | B::Any
        | B::ToString
        | B::TlcEval => All,
    }
}

#[cfg(test)]
mod tests {
    use super::{CompilerEffect as C, GetKey, Replay, Uses};
    use crate::hir::{BuiltinId as B, JavaNative as J};

    #[test]
    fn effect_plans_distinguish_reads_writes_and_native_permissions() {
        for (op, uses, replay, compiler) in [
            (
                B::TlcGet,
                GetKey::Other.reads(),
                Replay::ReadRegister,
                C::ReadRegister,
            ),
            (
                B::TlcSet,
                Uses::WRITES_REGISTERS,
                Replay::WriteRegister,
                C::WriteRegister,
            ),
            (B::Print, Uses::PRINTS, Replay::Effect, C::Print),
            (B::PrintT, Uses::PRINTS, Replay::Effect, C::Print),
            (B::RandomElement, Uses::DRAWS, Replay::Effect, C::Draw),
            (B::JavaTime, Uses::READS_HOST, Replay::Effect, C::Unknown),
            (B::Java(J::Trace), Uses::TRACE, Replay::Native, C::Unknown),
            (
                B::Java(J::CsvRead),
                Uses::READS_HOST,
                Replay::Native,
                C::Unknown,
            ),
            (
                B::Java(J::CsvWrite),
                Uses::WRITES_HOST.with(Uses::PRINTS),
                Replay::Native,
                C::Unknown,
            ),
            (
                B::Java(J::TlcGetOrDefault),
                Uses::READS_REGISTERS,
                Replay::Native,
                C::Unknown,
            ),
            (
                B::Java(J::TlcModelValue),
                Uses::NAMES,
                Replay::Native,
                C::Unknown,
            ),
            (B::Len, Uses::NONE, Replay::Direct, C::Pure),
        ] {
            let f = op.facts();
            assert_eq!(
                (f.uses(), f.replay(), f.compiler()),
                (uses, replay, compiler),
                "{op:?}"
            );
            assert_eq!(f.observes_run(), op != B::Len);
            assert_eq!(f.early(), op == B::Len);
        }
    }

    #[test]
    fn key_dependencies_distinguish_replay_at_the_same_level() {
        for (key, expected) in [
            ("level", Uses::LEVEL),
            ("action", Uses::ACTION),
            ("generated", Uses::COUNTERS),
            ("queue", Uses::COUNTERS),
            ("config", Uses::CONTEXT),
        ] {
            let reads = GetKey::literal(key).unwrap().reads();
            assert_eq!(reads, expected);
            assert!(reads.varies());
            assert!(B::TlcGet.facts().uses().any_of(reads));
        }
        assert!(!GetKey::Numbered.reads().varies());
        assert_eq!(GetKey::literal("all:named"), Some(GetKey::Other));
        assert_eq!(GetKey::literal("unknown"), None);
    }

    #[test]
    fn lexical_reads_are_independent_of_runtime_effects_and_interning() {
        for (op, visible) in [
            (B::Print, [false, true]),
            (B::Assert, [true, false]),
            (B::Times, [false; 2]),
            (B::TlcSet, [false; 2]),
            (B::Plus, [true; 2]),
            (B::Java(J::BagIn), [true; 2]),
        ] {
            assert_eq!([0, 1].map(|i| op.facts().carries_level(i)), visible);
        }
        assert!(!B::ToString.facts().early());
        assert!(!B::ToString.facts().observes_run());
        assert!(B::DotDiGraph.facts().observes_run());
        assert!(B::Times.facts().early());
    }
}
