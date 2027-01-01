//! What TLC's Java declares about an operator's level: its `minLevel`, and the arguments SANY's
//! TLA+ definition never reads

use super::{Level, LevelSemantics};

/// The least level TLC gives the operator it implements in Java under `name`, its
/// `@TLAPlusOperator(minLevel = ...)`, where that is above constant: such an operator reads
/// the checker's state or the world, so TLC evaluates a definition calling it at each use
/// rather than once at startup. The caller makes sure `name` names that operator, not a
/// definition of the spec's own
pub fn java_min_level(name: &str) -> Option<Level> {
    java_level(name).map(|(_, level)| level)
}

/// The module and minimum level of each nonconstant Java operator.
fn java_level(name: &str) -> Option<(&'static str, Level)> {
    Some(match name {
        "TLCGet" => ("TLC", Level::State),
        "Trace" | "CounterExample" => ("TLCExt", Level::State),
        "PickSuccessor" => ("TLCExt", Level::Action),
        "_Counts" => ("_Possible", Level::State),
        "IOExec" | "IOEnvExec" | "IOExecTemplate" | "IOEnvExecTemplate" => {
            ("IOUtils", Level::State)
        }
        _ => return None,
    })
}

/// [`java_min_level`] restricted to the operator's defining module.
pub fn java_min_level_in(module: &str, name: &str) -> Option<Level> {
    let (owner, level) = java_level(name)?;
    (owner == module).then_some(level)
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
/// ([`java_min_level`]), which the two level questions read differently
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JavaOp {
    min_level: Level,
    sany_reads_args: bool,
}

impl JavaOp {
    /// The operator `name`, where the caller makes sure the name is the built-in's
    pub fn named(name: &str) -> Option<Self> {
        Some(Self {
            min_level: java_min_level(name)?,
            // SANY reads the TLA+ definition, not the Java ([`sany_ignores_in`]):
            // `PickSuccessor(exp)` is `IF exp THEN TRUE ELSE ...`, and every other one a
            // `CHOOSE` or `TRUE` that reads none of its parameters
            sany_reads_args: name == "PickSuccessor",
        })
    }

    /// The operator `name` of the module `module` ([`java_min_level_in`])
    pub fn in_module(module: &str, name: &str) -> Option<Self> {
        java_min_level_in(module, name)?;
        Self::named(name)
    }

    /// The operator the built-in `bi` computes, by its own module and name rather than the
    /// name of a use a cfg binding gave it
    pub fn of_builtin(bi: crate::hir::BuiltinId) -> Option<Self> {
        let op = bi.effect_source()?.operator();
        Self::in_module(op.module, op.name)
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
