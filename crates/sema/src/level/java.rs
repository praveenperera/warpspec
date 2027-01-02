//! What TLC's Java declares about an operator's level: its `minLevel`, and the arguments SANY's
//! TLA+ definition never reads

use super::{Level, LevelSemantics};
use crate::overrides::JavaOverride;

/// The least level TLC gives the operator `name` of module `module` it implements in Java, its
/// `@TLAPlusOperator(minLevel = ...)`, where that is above constant: such an operator reads
/// the checker's state or the world, so TLC evaluates a definition calling it at each use
/// rather than once at startup
pub fn java_min_level_in(module: &str, name: &str) -> Option<Level> {
    JavaOverride::lookup(module, name)?.min_level()
}

/// Whether SANY's level of a call of the built-in `bi` leaves out argument `arg`, counted from
/// 0 ([`sany_ignores_in`])
pub fn sany_ignores(bi: crate::hir::BuiltinId, arg: usize) -> bool {
    use crate::hir::BuiltinId as B;
    let (module, name) = match bi {
        B::Times => ("Naturals", "*"),
        B::Print => ("TLC", "Print"),
        B::PrintT => ("TLC", "PrintT"),
        B::Assert => ("TLC", "Assert"),
        B::TlcGet => ("TLC", "TLCGet"),
        B::TlcSet => ("TLC", "TLCSet"),
        B::DotDiGraph => ("GraphViz", "DotDiGraph"),
        B::Java(j) => match j.source() {
            Some(op) => op,
            None => return false,
        },
        _ => return false,
    };
    sany_ignores_in(module, name, arg)
}

/// Whether the TLA+ definition of `name` in the standard or community module `module` reads its
/// parameter `arg` nowhere, so SANY's level of a call leaves that argument out: `Naturals`
/// defines `a*b` as `TRUE`, by which `2*x` is a constant expression to SANY whatever `x` is.
/// TLC computes each of these in Java, which does read the argument
pub fn sany_ignores_in(module: &str, name: &str, arg: usize) -> bool {
    match (module, name) {
        ("Naturals", "*")
        | ("TLC", "TLCGet" | "TLCSet" | "PrintT")
        | (
            "TLCExt",
            "TLCGetOrDefault" | "TLCGetAndSet" | "ToTrace" | "TLCDefer" | "TLCFP"
            | "TLCEvalDefinition",
        )
        | (
            "Json",
            "JsonSerialize" | "JsonDeserialize" | "ndJsonSerialize" | "ndJsonDeserialize"
            | "IsSequence",
        )
        | ("_TLCTrace", "_TLCTraceSerialize" | "_TLCTraceDeserialize")
        | ("CBOR", "ToCBOR" | "FromCBOR" | "CBORSerialize" | "CBORDeserialize")
        | ("CSV", "CSVWrite" | "CSVWriteRecord" | "CSVRead" | "CSVRecords")
        | ("GraphViz", "DotDiGraph")
        | (
            "IOUtils",
            "IOSerialize" | "IODeserialize" | "Serialize" | "Deserialize" | "IOExec" | "IOEnvExec"
            | "IOExecTemplate" | "IOEnvExecTemplate",
        )
        | ("SVG", "SVGElemToString" | "NodeOfRingNetwork")
        | ("Statistics", "ChiSquare") => true,
        ("TLC", "Print" | "Assert") => arg == usize::from(name == "Assert"),
        ("TLCExt", "TLCCache") => arg == 1,
        ("Randomization", "RandomSetOfSubsets" | "TestRandomSetOfSubsets") => arg == 1,
        ("SVG", "NodesOfDirectedMultiGraph") => arg > 0,
        ("VectorClocks", "CausalOrder") => arg == 2 || arg == 3,
        _ => false,
    }
}

/// An operator TLC implements in Java with a `minLevel` above constant
/// ([`JavaOverride::min_level`]), which the two level questions read differently
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JavaOp {
    min_level: Level,
    sany_reads_args: bool,
}

impl JavaOp {
    /// The operator the Java method `id` computes
    pub fn of(id: JavaOverride) -> Option<Self> {
        let op = id.operator();
        Some(Self {
            min_level: id.min_level()?,
            // SANY reads the TLA+ definition, not the Java
            sany_reads_args: (0..op.arity).any(|arg| !sany_ignores_in(op.module, op.name, arg)),
        })
    }

    /// The operator `name` of the module `module` ([`java_min_level_in`])
    pub fn in_module(module: &str, name: &str) -> Option<Self> {
        Self::of(JavaOverride::lookup(module, name)?)
    }

    /// The operator the built-in `bi` computes, by its own module and name rather than the
    /// name of a use a cfg binding gave it
    pub fn of_builtin(bi: crate::hir::BuiltinId) -> Option<Self> {
        Self::of(bi.effect_source()?)
    }

    /// The level TLC gives a call whatever its arguments, its `minLevel`
    pub fn min_level(self) -> Level {
        self.min_level
    }

    /// The level a call counts at least under `sem`, and whether its arguments count too
    pub fn read(self, sem: LevelSemantics) -> (Level, bool) {
        match sem {
            LevelSemantics::TlcBound => (self.min_level, true),
            LevelSemantics::SanyLexical => (Level::Constant, self.sany_reads_args),
        }
    }
}
