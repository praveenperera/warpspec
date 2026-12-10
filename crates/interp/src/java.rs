//! The CommunityModules and TLCExt operators TLC computes in Java, which tier 0 computes as
//! the Java does, value for value, as the generator computes them (`gen/src/const_eval.rs`)
//!
//! Each operator is bound by its module of origin and name, as TLC binds an override, so a
//! cfg replacement or another module's definition of the same name is evaluated as written.
//! What an operator does outside the spec decides where it may run:
//!
//! - a pure one (Json's and CBOR's codecs, SVG, ChiSquare, SetToSeq, atoi, TLCModelValue)
//!   runs wherever TLC evaluates it
//! - a read (a file, or the environment) runs anywhere too: nothing tier 0 runs changes a
//!   file during the search, so a read there sees what TLC's would
//! - a file write or a process runs only in the definitions and ASSUMEs TLC evaluates once
//!   at startup, and only when the check's [`EffectPolicy`] performs effects: TLC performs
//!   one each time it evaluates the call, which for a state tier 0 does not promise to
//!   match, and a speculative check must leave the world as it found it
//!
//! Where TLC's answer rests on what tier 0 cannot reproduce (a Java exception's text, a
//! Java hash map's order, a value the Java holds as a function where an equal tuple or
//! record would pass) the operator is refused with the reason

use std::collections::HashMap;
use std::path::{Component, Path, PathBuf};

use crate::error::{Fault, R};
use crate::eval::{
    Binding, Closure, Ctx, Effects, Env, LetFrom, Machine, Stage, let_frame, lookup, push,
};
use crate::ir::{Bi, Expr, PathEl};
use crate::load::RecordOrder;
use crate::value::{Atom, Budget, Lazy, Value};
use crate::{cbor, formats};

/// Whether a check may change what lies outside the spec: write files and start processes,
/// as the IOUtils, CSV, Json and CBOR operators do when TLC evaluates the constants
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum EffectPolicy {
    /// Writes and starts nothing, and refuses the spec at the first operator that would, so a
    /// caller can hand it to another engine that performs them once (a speculative check,
    /// whose verdict may be set aside)
    #[default]
    Decline,
    /// Writes and starts nothing, and refuses the spec at the first operator that would, as
    /// the compiled pipeline that ran before this check did them already and TLC does each
    /// once
    Performed,
    /// Writes the files and starts the processes the startup definitions and ASSUMEs call
    /// for, once each, in TLC's order, as TLC does
    Perform,
    /// Writes and starts nothing, and refuses the spec at the first operator that would, as
    /// the check would perform them alone, and an evaluation after it (an ALIAS, a VIEW, a
    /// POSTCONDITION) reads the files anew, past what its writes changed, with no record of
    /// what its startup read
    Withheld,
}

/// An operator TLC computes in Java that tier 0 computes as well
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Java {
    IoEnv,
    /// `IOEnv.name`, which reads one variable without listing the environment
    IoEnvField,
    /// `name \in DOMAIN IOEnv`, which asks whether one variable is set without listing the
    /// environment
    IoEnvHas,
    IoExec,
    IoEnvExec,
    IoExecTemplate,
    IoEnvExecTemplate,
    Serialize,
    Deserialize,
    Atoi,
    CsvWrite,
    CsvWriteRecord,
    CsvRead,
    CsvRecords,
    ToJson,
    ToJsonArray,
    ToJsonObject,
    JsonSerialize,
    JsonDeserialize,
    NdJsonSerialize,
    NdJsonDeserialize,
    ToCbor,
    FromCbor,
    CborSerialize,
    CborDeserialize,
    SvgElemToString,
    NodeOfRingNetwork,
    PointOnLine,
    ChiSquare,
    TlcModelValue,
    TlcGetOrDefault,
    SetToSeq,
    SetToSeqs,
    /// DyadicRationals' LOCAL Reduce, whose Java divides by `gcd(num, den)` from Apache
    /// Commons Math, where its definition fails on a numerator of 0
    DyadicReduce,
    /// UndirectedGraphs' ConnectedComponents, which TLC's Java computes by union-find where
    /// its definition quantifies over `Seq(S)`
    ConnectedComponents,
    /// VectorClocks' CausalOrder, which TLC's Java sorts by the log's vector clocks where its
    /// definition CHOOSEs among every order of the log
    CausalOrder,
    /// SequencesExt's LongestCommonPrefix, which TLC's Java computes over the set as it
    /// normalizes it, where its definition CHOOSEs among every common prefix
    LongestCommonPrefix,
    IsABag,
    /// Functions' IsInjective, which TLC's Java also computes for a set of records `[a : S]`
    /// over the sets it lists, where the definition fails on `DOMAIN`
    IsInjective,
    AssertError,
    TlcDefer,
    TlcCache,
    TlcFp,
    PickSuccessor,
    TlcTrace,
    CounterExample,
    ToTrace,
    IoSerialize,
    IoDeserialize,
    RandomSubset,
    RandomSetOfSubsets,
    TestRandomSetOfSubsets,
    RandomSubsetSet,
    RandomSetOfSubsetsSet,
    BitAnd,
    BitOr,
    BitXor,
    BitNot,
    BitShiftR,
    AreConnectedIn,
}

/// What evaluating an operator does beyond computing its value
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reach {
    /// Nothing: its value follows from its arguments
    Pure,
    /// Makes a model value, which CBOR's decoder reads back afterwards
    Names,
    /// Reads TLC's registers, which TLC reads at each evaluation
    Registers,
    /// Reads a file or the environment
    Reads,
    /// Writes a file
    Writes,
    /// Starts a process, which may change any file
    Runs,
}

/// Each operator by its module and name, with its number of arguments
const TABLE: &[(&str, &str, Java, usize)] = &[
    ("IOUtils", "IOEnv", Java::IoEnv, 0),
    ("IOUtils", "IOExec", Java::IoExec, 1),
    ("IOUtils", "IOEnvExec", Java::IoEnvExec, 2),
    ("IOUtils", "IOExecTemplate", Java::IoExecTemplate, 2),
    ("IOUtils", "IOEnvExecTemplate", Java::IoEnvExecTemplate, 3),
    ("IOUtils", "Serialize", Java::Serialize, 3),
    ("IOUtils", "Deserialize", Java::Deserialize, 2),
    ("IOUtils", "atoi", Java::Atoi, 1),
    ("CSV", "CSVWrite", Java::CsvWrite, 3),
    ("CSV", "CSVWriteRecord", Java::CsvWriteRecord, 4),
    ("CSV", "CSVRead", Java::CsvRead, 3),
    ("CSV", "CSVRecords", Java::CsvRecords, 1),
    ("Json", "ToJson", Java::ToJson, 1),
    ("Json", "ToJsonArray", Java::ToJsonArray, 1),
    ("Json", "ToJsonObject", Java::ToJsonObject, 1),
    ("Json", "JsonSerialize", Java::JsonSerialize, 2),
    ("Json", "JsonDeserialize", Java::JsonDeserialize, 1),
    ("Json", "ndJsonSerialize", Java::NdJsonSerialize, 2),
    ("Json", "ndJsonDeserialize", Java::NdJsonDeserialize, 1),
    ("CBOR", "ToCBOR", Java::ToCbor, 1),
    ("CBOR", "FromCBOR", Java::FromCbor, 1),
    ("CBOR", "CBORSerialize", Java::CborSerialize, 2),
    ("CBOR", "CBORDeserialize", Java::CborDeserialize, 1),
    ("SVG", "SVGElemToString", Java::SvgElemToString, 1),
    ("SVG", "NodeOfRingNetwork", Java::NodeOfRingNetwork, 5),
    ("SVG", "PointOnLine", Java::PointOnLine, 3),
    ("Statistics", "ChiSquare", Java::ChiSquare, 3),
    ("TLCExt", "TLCModelValue", Java::TlcModelValue, 1),
    ("TLCExt", "TLCGetOrDefault", Java::TlcGetOrDefault, 2),
    ("SequencesExt", "SetToSeq", Java::SetToSeq, 1),
    ("SequencesExt", "SetToSeqs", Java::SetToSeqs, 1),
    ("DyadicRationals", "Reduce", Java::DyadicReduce, 1),
    (
        "SequencesExt",
        "LongestCommonPrefix",
        Java::LongestCommonPrefix,
        1,
    ),
    (
        "UndirectedGraphs",
        "ConnectedComponents",
        Java::ConnectedComponents,
        1,
    ),
    ("VectorClocks", "CausalOrder", Java::CausalOrder, 4),
    ("Bags", "IsABag", Java::IsABag, 1),
    ("Functions", "IsInjective", Java::IsInjective, 1),
    ("TLCExt", "AssertError", Java::AssertError, 2),
    ("TLCExt", "TLCDefer", Java::TlcDefer, 1),
    ("TLCExt", "TLCCache", Java::TlcCache, 2),
    ("TLCExt", "TLCFP", Java::TlcFp, 1),
    ("TLCExt", "PickSuccessor", Java::PickSuccessor, 1),
    ("TLCExt", "Trace", Java::TlcTrace, 0),
    ("TLCExt", "CounterExample", Java::CounterExample, 0),
    ("TLCExt", "ToTrace", Java::ToTrace, 1),
    ("IOUtils", "IOSerialize", Java::IoSerialize, 3),
    ("IOUtils", "IODeserialize", Java::IoDeserialize, 2),
    ("Randomization", "RandomSubset", Java::RandomSubset, 2),
    (
        "Randomization",
        "RandomSetOfSubsets",
        Java::RandomSetOfSubsets,
        3,
    ),
    (
        "Randomization",
        "TestRandomSetOfSubsets",
        Java::TestRandomSetOfSubsets,
        3,
    ),
    ("Randomization", "RandomSubsetSet", Java::RandomSubsetSet, 3),
    (
        "Randomization",
        "RandomSetOfSubsetsSet",
        Java::RandomSetOfSubsetsSet,
        4,
    ),
    ("Bitwise", "&", Java::BitAnd, 2),
    ("Bitwise", "|", Java::BitOr, 2),
    ("Bitwise", "^^", Java::BitXor, 2),
    ("Bitwise", "Not", Java::BitNot, 1),
    ("Bitwise", "shiftR", Java::BitShiftR, 2),
    ("Graphs", "AreConnectedIn", Java::AreConnectedIn, 3),
];

impl Java {
    /// The operator TLC's Java computes for operator `op` of module `module`, with its number
    /// of arguments
    pub fn of(module: &str, op: &str) -> Option<(Java, usize)> {
        TABLE
            .iter()
            .find(|(m, o, ..)| *m == module && *o == op)
            .map(|&(_, _, j, n)| (j, n))
    }

    /// `Module!Op`, as messages name it
    pub fn name(self) -> String {
        if matches!(self, Java::IoEnvField | Java::IoEnvHas) {
            return "IOUtils!IOEnv".into();
        }
        TABLE
            .iter()
            .find(|(.., j, _)| *j == self)
            .map(|(m, o, ..)| format!("{m}!{o}"))
            .unwrap_or_else(|| format!("{self:?}"))
    }

    /// Whether it gives the record of `exitValue`, `stdout` and `stderr` the Java builds
    pub(crate) fn gives_result_record(self) -> bool {
        use Java::*;
        matches!(
            self,
            IoExec | IoEnvExec | IoExecTemplate | IoEnvExecTemplate | Serialize | Deserialize
        )
    }

    /// Whether its value is the same wherever it is evaluated and it interns no new
    /// string: no effect, no read, no register, and a value of numbers, Booleans or the
    /// strings it was given
    pub(crate) fn same_everywhere(self) -> bool {
        use Java::*;
        match self {
            Atoi | ToCbor | ChiSquare | SetToSeq | SetToSeqs | NodeOfRingNetwork | PointOnLine
            | DyadicReduce | ConnectedComponents | LongestCommonPrefix | IsABag | IsInjective
            | TlcDefer | BitAnd | BitOr | BitXor | BitNot | BitShiftR | AreConnectedIn => true,
            // these build strings the check may not have interned yet, or apply operators
            // that may, or depend on `-fp` / search state
            ToJson | ToJsonArray | ToJsonObject | FromCbor | SvgElemToString | TlcModelValue
            | CausalOrder | AssertError | TlcFp | CounterExample | ToTrace => false,
            IoEnv
            | IoEnvField
            | IoEnvHas
            | IoExec
            | IoEnvExec
            | IoExecTemplate
            | IoEnvExecTemplate
            | Serialize
            | Deserialize
            | CsvWrite
            | CsvWriteRecord
            | CsvRead
            | CsvRecords
            | JsonSerialize
            | JsonDeserialize
            | NdJsonSerialize
            | NdJsonDeserialize
            | CborSerialize
            | CborDeserialize
            | TlcGetOrDefault
            | TlcCache
            | PickSuccessor
            | TlcTrace
            | IoSerialize
            | IoDeserialize
            | RandomSubset
            | RandomSetOfSubsets
            | TestRandomSetOfSubsets
            | RandomSubsetSet
            | RandomSetOfSubsetsSet => false,
        }
    }

    /// What evaluating it does beyond computing its value
    pub fn reach(self) -> Reach {
        use Java::*;
        match self {
            IoEnv | IoEnvField | IoEnvHas | Deserialize | CsvRead | CsvRecords
            | JsonDeserialize | NdJsonDeserialize | CborDeserialize | IoDeserialize => Reach::Reads,
            Serialize | CsvWrite | CsvWriteRecord | JsonSerialize | NdJsonSerialize
            | CborSerialize | IoSerialize => Reach::Writes,
            IoExec | IoEnvExec | IoExecTemplate | IoEnvExecTemplate => Reach::Runs,
            TlcModelValue => Reach::Names,
            TlcGetOrDefault
            | TlcCache
            | PickSuccessor
            | TlcTrace
            | RandomSubset
            | RandomSetOfSubsets
            | TestRandomSetOfSubsets
            | RandomSubsetSet
            | RandomSetOfSubsetsSet => Reach::Registers,
            Atoi | ToJson | ToJsonArray | ToJsonObject | ToCbor | FromCbor | SvgElemToString
            | NodeOfRingNetwork | PointOnLine | ChiSquare | SetToSeq | SetToSeqs | DyadicReduce
            | ConnectedComponents | CausalOrder | LongestCommonPrefix | IsABag | IsInjective
            | AssertError | TlcDefer | TlcFp | CounterExample | ToTrace | BitAnd | BitOr
            | BitXor | BitNot | BitShiftR | AreConnectedIn => Reach::Pure,
        }
    }
}

/// The text of the bytes read from `p`, or `op`'s error for bytes that are not UTF-8
fn utf8(bytes: Vec<u8>, p: &Path, op: &str) -> R<String> {
    String::from_utf8(bytes).map_err(|_| {
        Fault::eval(format!(
            "{op}: {}: stream did not contain valid UTF-8",
            p.display()
        ))
    })
}

/// The program Java's launcher runs for `name`: a name with a slash as it is, any other
/// the first executable file of that name on this process's `PATH`, not the one the
/// command's environment sets; None where there is none
fn java_program(name: &str) -> Option<PathBuf> {
    if name.contains('/') {
        return Some(PathBuf::from(name));
    }
    let path = std::env::var_os("PATH").unwrap_or_default();
    for dir in std::env::split_paths(&path) {
        // an empty entry is the working directory
        let f = if dir.as_os_str().is_empty() {
            PathBuf::from(name)
        } else {
            dir.join(name)
        };
        if std::fs::metadata(&f).is_ok_and(|m| executable(&m)) {
            return Some(f);
        }
    }
    None
}

/// Whether a file Java's launcher finds on `PATH` is one it runs: a file with an execute bit
#[cfg(unix)]
fn executable(m: &std::fs::Metadata) -> bool {
    m.is_file() && std::os::unix::fs::PermissionsExt::mode(&m.permissions()) & 0o111 != 0
}

/// Whether a file Java's launcher finds on `PATH` is one it runs, which elsewhere than Unix
/// the process operators refuse before they look
#[cfg(not(unix))]
fn executable(m: &std::fs::Metadata) -> bool {
    m.is_file()
}

/// How much of a Java operator's value its caller takes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Taken {
    Whole,
    /// One field of a result record, whose order of fields the caller cannot see
    OneField,
}

/// Whether TLC holds a value as a function (`FcnRcdValue`) rather than as the tuple or
/// record it may equal, which some Java takes only as a tuple or record
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Held {
    Function,
    Plain,
    /// Tier 0 cannot tell
    Unknown,
}

impl Held {
    fn join(self, other: Held) -> Held {
        if self == other { self } else { Held::Unknown }
    }
}

/// How far [`Machine::held`] follows definitions and arguments
const HELD_DEPTH: u32 = 64;

/// What a path held when an operator looked at it
#[derive(Clone, Debug, PartialEq, Eq)]
enum FileWas {
    Missing,
    Dir,
    Bytes(Vec<u8>),
    /// A file reading gave this error for
    Unreadable(String),
}

/// What file `p` holds on disk now
fn file_was(p: &Path) -> FileWas {
    if p.is_dir() {
        return FileWas::Dir;
    }
    match std::fs::read(p) {
        Ok(b) => FileWas::Bytes(b),
        // a name under a file is missing too, as Java's `File.exists` finds it
        Err(e)
            if matches!(
                e.kind(),
                std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
            ) =>
        {
            FileWas::Missing
        }
        Err(e) => FileWas::Unreadable(e.to_string()),
    }
}

/// Whether `p` leads to something other than a file or a directory: a pipe, socket or
/// device, whose read takes what it gives from every later reader
fn is_special(p: &Path) -> bool {
    std::fs::metadata(p).is_ok_and(|m| !m.is_file() && !m.is_dir())
}

/// Whether `p` is itself a link, which Java's `CREATE_NEW` finds there even when it leads
/// nowhere
fn is_link(p: &Path) -> bool {
    p.symlink_metadata()
        .is_ok_and(|m| m.file_type().is_symlink())
}

/// Whether this user may not open file `p` to write, which Java fails on
fn write_denied(p: &Path) -> bool {
    std::fs::OpenOptions::new()
        .write(true)
        .open(p)
        .is_err_and(|e| e.kind() == std::io::ErrorKind::PermissionDenied)
}

/// `p` with the part of it that exists spelled canonically, links followed
fn on_disk(p: &Path) -> PathBuf {
    let mut base = p.to_path_buf();
    let mut rest = Vec::new();
    loop {
        if let Ok(mut c) = base.canonicalize() {
            for r in rest.iter().rev() {
                c.push(r);
            }
            return c;
        }
        match (base.file_name().map(|f| f.to_os_string()), base.parent()) {
            (Some(f), Some(up)) => {
                rest.push(f);
                base = up.to_path_buf();
            }
            _ => return p.to_path_buf(),
        }
    }
}

/// The exit value Java's `Process.waitFor` gives
fn exit_value(s: &std::process::ExitStatus) -> i64 {
    if let Some(c) = s.code() {
        return c as i64;
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt as _;
        if let Some(sig) = s.signal() {
            return 128 + sig as i64;
        }
    }
    -1
}

/// The line break Java's `System.lineSeparator` gives, which the CSV operators end lines with
const NL: &str = if cfg!(windows) { "\r\n" } else { "\n" };

/// The refusal of what an argument's error becomes in an operator that turns any exception
/// into its own result record, whose Java text tier 0 does not reproduce
fn caught(op: Java, f: Fault) -> Fault {
    match f {
        Fault::Eval(m) | Fault::Assert(m) => Fault::unsupported(format!(
            "{}'s argument failing ({m}), which TLC's Java reports in its result as the Java exception's text",
            op.name()
        )),
        u => u,
    }
}

impl<'p> Machine<'p> {
    /// The value of Java operator `op` applied to `args`, of which the caller takes what
    /// `taken` says
    pub(crate) fn java(
        &self,
        op: Java,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
        taken: Taken,
    ) -> R<Value> {
        // the names' order is fixed at load, so this refuses before any effect
        if taken == Taken::Whole && op.gives_result_record() {
            self.result_order(op)?;
        }
        // the Java of these turns its arguments' errors into its result record, reads
        // its options first, or controls argument evaluation directly
        match op {
            Java::Serialize => return self.serialize(args, env, cx),
            Java::Deserialize => return self.deserialize(args, env, cx),
            // its last three arguments are operators, which it applies
            Java::CausalOrder => return self.causal_order(args, env, cx),
            Java::AssertError => return self.assert_error(args, env, cx),
            Java::TlcDefer => return Ok(Value::TRUE),
            Java::TlcCache => return self.tlc_cache(args, env, cx),
            Java::PickSuccessor => return self.pick_successor(args, env, cx),
            Java::ToTrace => return self.to_trace_arg(args, env, cx),
            _ => {}
        }
        let vals = args
            .iter()
            .map(|a| self.eval(a, env, cx))
            .collect::<R<Vec<Value>>>()?;
        match (op, vals.as_slice()) {
            (
                Java::ToJson
                | Java::ToJsonArray
                | Java::ToJsonObject
                | Java::JsonSerialize
                | Java::NdJsonSerialize
                | Java::CsvWrite,
                vs,
            ) => vs
                .iter()
                .try_for_each(|v| self.record_order_holds(&op.name(), v))?,
            (Java::SvgElemToString, [e]) => self.svg_attrs_order_holds(e)?,
            (Java::IoEnvExec | Java::IoEnvExecTemplate, [Value::Rec(vars), ..]) => vars
                .iter()
                .try_for_each(|(_, v)| self.record_order_holds(&op.name(), v))?,
            _ => {}
        }
        let i = &self.prog.interner;
        let budget = self.budget();
        let str_of = |s: &str| Value::Str(i.atom(s));
        let typed = || {
            Fault::eval(format!(
                "{} of {}, an argument of a type TLC's Java rejects",
                op.name(),
                vals.iter()
                    .map(Value::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ))
        };
        match (op, vals.as_slice()) {
            (Java::IoEnv, []) => Err(Fault::unsupported(
                "IOUtils!IOEnv as a whole record, whose names and values TLC interns in a Java hash map's order (IOEnv.name reads one variable)",
            )),
            (Java::IoEnvField, [Value::Str(name)]) => self.env_var(name),
            (Java::IoEnvHas, [Value::Str(name)]) => self.env_has(name).map(Value::Bool),
            // TLC tests another value against the record's string names, which tier 0 does
            // not compare
            (Java::IoEnvHas, [v]) => Err(Fault::unsupported(format!(
                "{v} \\in DOMAIN IOEnv, a value other than a string tested against the environment's names"
            ))),
            (Java::IoExec, [cmd]) => self.exec(op, None, cmd, &args[0], None, env),
            (Java::IoEnvExec, [vars, cmd]) => self.exec(op, Some(vars), cmd, &args[1], None, env),
            (Java::IoExecTemplate, [cmd, ps]) => {
                self.exec(op, None, cmd, &args[0], Some((ps, &args[1])), env)
            }
            (Java::IoEnvExecTemplate, [vars, cmd, ps]) => {
                self.exec(op, Some(vars), cmd, &args[1], Some((ps, &args[2])), env)
            }
            // Java parses every Unicode decimal digit, which this does not
            (Java::Atoi, [Value::Str(s)]) if !s.as_str().is_ascii() => {
                Err(Fault::unsupported(format!(
                    "atoi of \"{}\", which holds characters past ASCII",
                    s.as_str()
                )))
            }
            (Java::Atoi, [Value::Str(s)]) => s
                .as_str()
                .parse::<i32>()
                .map(|n| Value::Int(n.into()))
                .map_err(|_| Fault::eval(format!("atoi of \"{}\"", s.as_str()))),
            (Java::Atoi, [v]) => Err(Fault::eval(format!("atoi of a non-string {v}"))),
            (Java::DyadicReduce, [p]) => self.dyadic_reduce(p),
            (Java::ConnectedComponents, [g]) => self.connected_components(g),
            (Java::CsvWrite, [Value::Str(t), v, Value::Str(p)]) => {
                self.csv_write(t.as_str(), v, p.as_str())
            }
            (Java::CsvWriteRecord, [r, Value::Str(d), Value::Bool(h), Value::Str(p)]) => {
                self.csv_write_record(r, d.as_str(), *h, p.as_str())
            }
            (Java::CsvRead, [cols, Value::Str(d), Value::Str(p)]) => {
                self.csv_read(cols, d.as_str(), p.as_str())
            }
            (Java::CsvRecords, [Value::Str(p)]) => Ok(Value::Int(
                match self.read_if_exists(p.as_str(), "CSVRecords")? {
                    Some(text) => formats::java_lines(&text).len() as i64,
                    None => 0,
                },
            )),
            (Java::ToJson, [v]) => Ok(str_of(&formats::to_json(v, budget)?)),
            // the Java picks the JSON form by how TLC holds the value: a function on 1..n is
            // an array, a tuple an object keyed from 0, a function on strings an object and a
            // record no array
            (Java::ToJsonArray, [v @ Value::Rec(_)]) => {
                match self.held_if_ambiguous(v, &args[0], env) {
                    Held::Function => Ok(str_of(&formats::to_json_object(v, budget)?)),
                    Held::Plain => Ok(str_of(&formats::to_json_array(v, budget)?)),
                    Held::Unknown => Err(unheld(op, v)),
                }
            }
            (Java::ToJsonArray, [v]) => Ok(str_of(&formats::to_json_array(v, budget)?)),
            (Java::ToJsonObject, [v @ Value::Seq(..)]) => {
                match self.held_if_ambiguous(v, &args[0], env) {
                    Held::Function => Ok(str_of(&formats::to_json(v, budget)?)),
                    Held::Plain => Ok(str_of(&formats::to_json_object(v, budget)?)),
                    Held::Unknown => Err(unheld(op, v)),
                }
            }
            (Java::ToJsonObject, [v]) => Ok(str_of(&formats::to_json_object(v, budget)?)),
            (Java::JsonSerialize, [Value::Str(p), v]) => {
                if !matches!(v, Value::Seq(..) | Value::Rec(_)) {
                    return Err(Fault::eval(format!(
                        "JsonSerialize of {v}, which is not a sequence or record"
                    )));
                }
                let text = formats::json_file_text(v, budget)?;
                self.write_file(op, p.as_str(), text.as_bytes(), false, true)?;
                Ok(Value::TRUE)
            }
            (Java::NdJsonSerialize, [Value::Str(p), v]) => {
                if !matches!(v, Value::Seq(..)) {
                    return Err(Fault::eval(format!(
                        "ndJsonSerialize of {v}, which is not a sequence"
                    )));
                }
                let text = formats::nd_json_file_text(v, budget)?;
                self.write_file(op, p.as_str(), text.as_bytes(), false, true)?;
                Ok(Value::TRUE)
            }
            (Java::JsonDeserialize, [Value::Str(p)]) => {
                let text = self.read_file(p.as_str(), "JsonDeserialize")?;
                formats::json_file_value(&text, p.as_str(), i, budget)
            }
            (Java::NdJsonDeserialize, [Value::Str(p)]) => {
                let text = self.read_file(p.as_str(), "ndJsonDeserialize")?;
                formats::nd_json_file_value(&text, p.as_str(), i, budget)
            }
            (Java::ToCbor, [v]) => bytes_tuple(cbor::encode(v, "ToCBOR", budget)?, budget),
            (Java::FromCbor, [v]) => self.decode_cbor(v),
            (Java::CborSerialize, [Value::Str(p), v]) => {
                // encoded whole first, so a value the Java refuses leaves the file as it was
                let bytes = cbor::encode(v, "CBORSerialize", budget)?;
                self.write_file(op, p.as_str(), &bytes, false, true)?;
                Ok(Value::TRUE)
            }
            (Java::CborDeserialize, [Value::Str(p)]) => self.cbor_deserialize(p.as_str()),
            (Java::SvgElemToString, [e]) => {
                match self.svg_held(e, &args[0], env, 0) {
                    Held::Function => {
                        return Err(Fault::eval(format!(
                            "SVGElemToString of {e}, an element of which is a function rather than a record"
                        )));
                    }
                    Held::Unknown => return Err(unheld(op, e)),
                    Held::Plain => {}
                }
                Ok(str_of(&formats::svg_elem(e)?))
            }
            (Java::NodeOfRingNetwork, [a, b, c, d, e]) => {
                formats::ring_node([a, b, c, d, e], i, budget)
            }
            // the Java casts both points to records
            (Java::PointOnLine, [from, to, k]) => {
                for (v, e) in [(from, &args[0]), (to, &args[1])] {
                    if self.held_if_ambiguous(v, e, env) != Held::Plain {
                        return Err(unheld(op, v));
                    }
                }
                formats::point_on_line(from, to, k, i, budget)
            }
            (Java::ChiSquare, [e, a, Value::Str(alpha)]) => {
                formats::chi_square(e, a, alpha.as_str(), budget)
            }
            (Java::TlcModelValue, [Value::Str(m)]) => {
                if self.made_models.borrow_mut().insert(m.as_str().to_string()) {
                    self.made_models_order
                        .borrow_mut()
                        .push(m.as_str().to_string());
                }
                Ok(Value::Model(m.clone()))
            }
            (Java::TlcModelValue, [v]) => {
                Err(Fault::eval(format!("TLCModelValue of a non-string {v}")))
            }
            (Java::TlcGetOrDefault, [k, d]) => match k {
                Value::Int(n) if *n >= 0 => Ok(self
                    .regs
                    .borrow()
                    .get(n)
                    .cloned()
                    .unwrap_or_else(|| d.clone())),
                Value::Str(s) if s.as_str().starts_with("s:") => Err(Fault::unsupported(format!(
                    "TLCGetOrDefault({k}, ...), a named register"
                ))),
                // a key that names no register, a negative index included, gives the default
                _ => Ok(d.clone()),
            },
            (Java::SetToSeq, [s]) => {
                if !s.is_set() {
                    return Err(Fault::eval(format!("SetToSeq of {s}, which is not a set")));
                }
                // the Java lists the set as TLC normalizes it, which is its order here
                Ok(Value::tuple(s.members(budget)?))
            }
            (Java::SetToSeqs, [s]) => self.set_to_seqs(s),
            (Java::LongestCommonPrefix, [s]) => self.longest_common_prefix(s),
            (Java::IsABag, [v]) => Ok(Value::Bool(is_a_bag(v))),
            (Java::IsInjective, [v]) => is_injective(v, budget).map(Value::Bool),
            (Java::TlcFp, [v]) => {
                if self.prog.fp.is_none() {
                    self.drew.set(true);
                }
                let fp64 = crate::fp64::ValueFp64::new(usize::from(self.prog.fp.unwrap_or(0)));
                let fp = fp64.fingerprint(v, budget)?;
                Ok(Value::Int(i64::from(fp as i32)))
            }
            (Java::TlcTrace, []) => {
                if let Some(prefix) = self.trace_prefix.borrow().clone() {
                    return Ok(Value::tuple(budget.items(prefix)?));
                }
                // Inside Init once all state variables are assigned, TLC exposes the 1-state
                // prefix `<<[v1 |-> ..., ...]>>`.
                let current_vals: Option<Vec<Value>> = match cx.cur {
                    crate::eval::St::Full(s) => Some(s.to_vec()),
                    crate::eval::St::Partial(p)
                        if p.len() >= self.prog.vars.len()
                            && p[..self.prog.vars.len()].iter().all(Option::is_some) =>
                    {
                        Some(
                            p[..self.prog.vars.len()]
                                .iter()
                                .map(|o| o.clone().expect("checked all Some"))
                                .collect(),
                        )
                    }
                    _ => None,
                };
                if let Some(vals) = current_vals {
                    let rec = self.state_record(&vals)?;
                    return Ok(Value::tuple(budget.items(vec![rec])?));
                }
                Err(Fault::eval(
                    "Trace cannot be evaluated without a current state",
                ))
            }
            (Java::CounterExample, []) => Value::rec(
                vec![
                    (i.atom("state"), Value::empty_set()),
                    (i.atom("action"), Value::empty_set()),
                ],
                budget,
            ),
            (Java::ToTrace, _) => unreachable!("handled above"),
            (Java::IoSerialize, [val, Value::Str(path), Value::Bool(compress)]) => {
                let mv_idx = |name: &str| self.model_index(name);
                let bytes = crate::tlc_bin::encode(val, &mv_idx, *compress, budget)?;
                self.write_file(Java::IoSerialize, path.as_str(), &bytes, false, true)?;
                Ok(Value::TRUE)
            }
            (Java::IoDeserialize, [Value::Str(path), Value::Bool(compressed)]) => {
                let p = self.path(path.as_str(), "IODeserialize")?;
                let bytes =
                    self.bytes_of(&p, self.read_was(&p, "IODeserialize")?, "IODeserialize")?;
                let models = self.all_models();
                crate::tlc_bin::decode(&bytes, *compressed, i, &models, budget)
            }
            (Java::RandomSubset, [k, s]) => self.random_subset(k, s),
            (Java::RandomSetOfSubsets, [k, n, s]) => {
                self.random_set_of_subsets("RandomSetOfSubsets", k, n, s)
            }
            (Java::TestRandomSetOfSubsets, [k, n, s]) => {
                let mut counts = Vec::with_capacity(5);
                for _ in 0..5 {
                    let drawn = self.random_set_of_subsets("TestRandomSetOfSubsets", k, n, s)?;
                    let c = drawn.members(budget)?.len() as i64;
                    counts.push(Value::Int(c));
                }
                Ok(Value::tuple(budget.items(counts)?))
            }
            (Java::RandomSubsetSet, [k, p, s]) => self.random_subset_set(k, p, s),
            (Java::RandomSetOfSubsetsSet, [k, n, s, _t]) => {
                self.random_set_of_subsets("RandomSetOfSubsetsSet", k, n, s)
            }
            (Java::BitAnd, [Value::Int(a), Value::Int(b)]) => {
                Ok(Value::Int(i64::from((*a as i32) & (*b as i32))))
            }
            (Java::BitOr, [Value::Int(a), Value::Int(b)]) => {
                Ok(Value::Int(i64::from((*a as i32) | (*b as i32))))
            }
            (Java::BitXor, [Value::Int(a), Value::Int(b)]) => {
                Ok(Value::Int(i64::from((*a as i32) ^ (*b as i32))))
            }
            (Java::BitNot, [Value::Int(a)]) => {
                let x = *a as i32;
                let shift = (x.leading_zeros() as i32).wrapping_sub(1) & 31;
                let mask = i32::MAX >> shift;
                Ok(Value::Int(i64::from((!x) & mask)))
            }
            (Java::BitShiftR, [Value::Int(n), Value::Int(pos)]) => {
                let res = ((*n as i32 as u32) >> ((*pos as i32) & 31)) as i32;
                Ok(Value::Int(i64::from(res)))
            }
            (Java::AreConnectedIn, [m, n, g]) => self.are_connected_in(m, n, g),
            (
                Java::JsonSerialize
                | Java::NdJsonSerialize
                | Java::JsonDeserialize
                | Java::NdJsonDeserialize
                | Java::CsvWrite
                | Java::CsvWriteRecord
                | Java::CsvRead
                | Java::CsvRecords
                | Java::CborSerialize
                | Java::CborDeserialize
                | Java::ChiSquare
                | Java::IoSerialize
                | Java::IoDeserialize
                | Java::BitAnd
                | Java::BitOr
                | Java::BitXor
                | Java::BitNot
                | Java::BitShiftR,
                _,
            ) => Err(typed()),
            _ => Err(Fault::unsupported(format!(
                "{} applied to {} arguments",
                op.name(),
                vals.len()
            ))),
        }
    }

    /// Refuses an operator that changes what lies outside the spec where tier 0 does not
    /// perform it: during Init or Search, or under any [`EffectPolicy`] but `Perform`
    fn changes_world(&self, op: Java, what: &str) -> R<()> {
        if self.stage.get() != Stage::Startup {
            return Err(Fault::unsupported(format!(
                "{} {what}, which TLC does each time it evaluates the call, for each state; the interpreter does it only in the definitions and ASSUMEs TLC evaluates once at startup",
                op.name()
            )));
        }
        match self.prog.effects {
            EffectPolicy::Perform => {
                self.changed_world.set(true);
                Ok(())
            }
            EffectPolicy::Withheld => Err(Fault::unsupported(format!(
                "{} {what}, which an ALIAS, VIEW or POSTCONDITION evaluated after this check would read past, where TLC evaluates them over what its startup read",
                op.name()
            ))),
            EffectPolicy::Decline => Err(Fault::unsupported(format!(
                "{} {what}, an effect this speculative interpreter check does not perform",
                op.name()
            ))),
            EffectPolicy::Performed => Err(Fault::unsupported(format!(
                "{} {what}, which the compiled pipeline did already, and TLC does once",
                op.name()
            ))),
        }
    }

    /// One environment variable, `IOEnv.name`. TLC interns every variable's value when it
    /// loads IOUtils, before it evaluates anything, so a value is new to tier 0 only while
    /// no evaluation has interned a string, else it would rank after strings TLC ranks it
    /// before
    fn env_var(&self, name: &Atom) -> R<Value> {
        let Some(v) = std::env::var_os(name.as_str()) else {
            return Err(Fault::eval(format!(
                "Attempted to access nonexistent field {} of the record IOEnv",
                name.as_str()
            )));
        };
        let v = v.to_string_lossy();
        let i = &self.prog.interner;
        // TLC interned it as it loaded IOUtils, after the spec's own strings and before any
        // it evaluates, which tier 0 matches only for a string interned by then or the first
        // one after
        let fresh = match i.get(&v) {
            Some(a) => a.rank() > self.prog.interned_at_load,
            None => i.ranked() > self.prog.interned_at_load,
        };
        if fresh {
            return Err(Fault::unsupported(format!(
                "IOEnv.{}, a string TLC interned when it loaded IOUtils, before the strings this check has made since",
                name.as_str()
            )));
        }
        Ok(Value::Str(i.atom(&v)))
    }

    /// DyadicRationals!Reduce as its Java computes it: `p` itself when `gcd(p.num, p.den)` is
    /// 1, else `[den |-> p.den / gcd, num |-> p.num / gcd]`. What the Java throws on (no
    /// record, a field missing or no integer, a gcd of 0 or past 2^31 - 1) TLC reports in
    /// words tier 0 does not give, so it declines those
    fn dyadic_reduce(&self, p: &Value) -> R<Value> {
        let decline = |why: &str| {
            Err(Fault::unsupported(format!(
                "DyadicRationals!Reduce of {p}, {why}, which TLC's Java reports in its own words"
            )))
        };
        let Value::Rec(fs) = p else {
            return decline("no record");
        };
        let i = &self.prog.interner;
        let (Some(den), Some(num)) = (i.get("den"), i.get("num")) else {
            return decline("a record without den and num");
        };
        let field = |a: &Atom| fs.iter().find(|(k, _)| k == a).map(|(_, v)| v);
        let (Some(&Value::Int(d)), Some(&Value::Int(n))) = (field(&den), field(&num)) else {
            return decline("whose den or num is missing or no integer");
        };
        let (Ok(d32), Ok(n32)) = (i32::try_from(d), i32::try_from(n)) else {
            return decline("whose den or num is past TLC's 32-bit integers");
        };
        // ArithmeticUtils.gcd: |gcd| of the two, 0 for two zeros, and an exception for 2^31
        let gcd = gcd(u64::from(d32.unsigned_abs()), u64::from(n32.unsigned_abs()));
        if gcd == 1 {
            return Ok(p.clone());
        }
        if gcd == 0 || gcd > i32::MAX as u64 {
            return decline("whose gcd Java cannot divide by or hold");
        }
        let g = gcd as i64;
        Value::rec(
            vec![(den, Value::Int(d / g)), (num, Value::Int(n / g))],
            self.budget(),
        )
    }

    /// UndirectedGraphs!ConnectedComponents as its Java computes it: the nodes of `g.node`,
    /// each merged with the other end of every edge of `g.edge`, a set of one or two nodes,
    /// whose ends are both nodes; any other edge joins nothing. TLC reports a graph that is
    /// no record of node and edge sets in words tier 0 does not give, and compares values
    /// of different kinds by rules tier 0 does not follow, so it declines both
    /// VectorClocks' CausalOrder of the log `args[0]` by the operators `args[1..]` giving a
    /// line's vector clock, its host and a clock's hosts, applied in the Java's order, line by
    /// line, and ordered by [`warpspec_modules::causal_order`] under the check's `-fp`. Where
    /// the Java fails, or TLC's order is not known, it is refused, as tier 0 does not
    /// reproduce the Java's exception text
    fn causal_order(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        use warpspec_modules::causal_order::{Line, causal_order};
        use warpspec_modules::fp64::Key;
        let decline = |why: String| Fault::unsupported(format!("VectorClocks!CausalOrder {why}"));
        let log = self.eval(&args[0], env, cx)?;
        let [clock, node, domain] = [&args[1], &args[2], &args[3]];
        let (clock, node, domain) = (
            self.closure_of(clock, env)?,
            self.closure_of(node, env)?,
            self.closure_of(domain, env)?,
        );
        // the Java takes the log only as a tuple
        match self.held_if_ambiguous(&log, &args[0], env) {
            Held::Plain => {}
            Held::Function | Held::Unknown => return Err(unheld(Java::CausalOrder, &log)),
        }
        let Value::Seq(xs, _) = &log else {
            return Err(decline(format!("of {log}, which is no tuple")));
        };
        // an operator argument's error is the Java's exception, whose text TLC wraps
        let apply = |c, v: Value| {
            self.apply_closure(c, vec![v], cx).map_err(|f| match f {
                u @ (Fault::Unsupported(_) | Fault::MaybeEval(_)) => u,
                f => decline(format!(
                    "with an operator argument failing ({}), which TLC reports as the Java's exception",
                    f.message()
                )),
            })
        };
        let budget = self.budget();
        // the hosts, as the Java's hash map keys them: strings and integers, which Java
        // tells apart and compares as tier 0 does
        let mut hosts: Vec<Value> = Vec::new();
        let host_of = |hosts: &[Value], v: &Value| hosts.iter().position(|h| h == v);
        let time_of = |vc: &Value, h: &Value| -> R<i64> {
            match vc.apply(h, budget) {
                Ok(Some(Value::Int(t))) => Ok(t),
                _ => Err(decline(format!(
                    "of a clock {vc} that gives host {h} no integer time, where the Java fails"
                ))),
            }
        };
        let mut lines = Vec::with_capacity(xs.len());
        let mut clocks = Vec::with_capacity(xs.len());
        for x in xs.iter() {
            budget.tick()?;
            let id = apply(&node, x.clone())?;
            // TLC's ints are 32-bit, so a wider one is no value TLC holds
            if !matches!(id, Value::Str(_))
                && !matches!(id, Value::Int(n) if i32::try_from(n).is_ok())
            {
                return Err(decline(format!(
                    "with a host {id} that is neither a string nor an integer"
                )));
            }
            let vc = apply(&clock, x.clone())?;
            let time = time_of(&vc, &id)?;
            let dom = apply(&domain, vc.clone())?;
            if !dom.is_set() {
                return Err(decline(format!("with a clock domain {dom} that is no set")));
            }
            let host = match host_of(&hosts, &id) {
                Some(h) => h,
                None => {
                    hosts.push(id.clone());
                    hosts.len() - 1
                }
            };
            let mut known = Vec::new();
            for d in dom.members(budget)?.iter() {
                known.push((d.clone(), time_of(&vc, d)?));
            }
            lines.push(Line {
                host,
                time,
                clock: Vec::new(),
            });
            clocks.push(known);
        }
        // every host is known once the log is read, as the Java's map is
        for (line, known) in lines.iter_mut().zip(clocks) {
            for (d, t) in known {
                let Some(h) = host_of(&hosts, &d) else {
                    return Err(decline(format!(
                        "with a clock naming {d}, which logged no line, where the Java fails"
                    )));
                };
                line.clock.push((h, t));
            }
        }
        let keys: Vec<Key<'_>> = hosts
            .iter()
            .map(|h| match h {
                Value::Str(s) => Ok(Key::Str(s.as_str())),
                Value::Int(n) => Ok(Key::Int(*n as i32)),
                h => Err(decline(format!(
                    "with a host {h} that is neither a string nor an integer"
                ))),
            })
            .collect::<R<_>>()?;
        let order = causal_order(&lines, &keys, self.prog.fp.map(usize::from)).map_err(decline)?;
        Ok(Value::tuple(budget.items_from(
            order.len(),
            order.into_iter().map(|i| xs[i].clone()),
        )?))
    }

    /// `Graphs!AreConnectedIn(m, n, G)` as CommunityModules' `Graphs.java` computes it:
    /// checks membership of `m` and `n` in `G.node`, returns `TRUE` when `m = n`, else BFS
    /// reachability along directed 2-tuple edges in `G.edge`.
    fn are_connected_in(&self, m: &Value, n: &Value, g: &Value) -> R<Value> {
        let budget = self.budget();
        let node_k = self.prog.interner.atom("node");
        let edge_k = self.prog.interner.atom("edge");
        let Value::Rec(fs) = g else {
            return Err(Fault::eval(format!(
                "AreConnectedIn: third argument {g} is not a graph record"
            )));
        };
        let nodes_val = fs
            .iter()
            .find(|(k, _)| *k == node_k)
            .map(|(_, v)| v)
            .ok_or_else(|| Fault::eval("AreConnectedIn: graph record missing 'node' field"))?;
        let edges_val = fs
            .iter()
            .find(|(k, _)| *k == edge_k)
            .map(|(_, v)| v)
            .ok_or_else(|| Fault::eval("AreConnectedIn: graph record missing 'edge' field"))?;
        let nodes = nodes_val.members(budget)?;
        let mut m_idx = None;
        let mut n_idx = None;
        for (idx, v) in nodes.iter().enumerate() {
            budget.tick()?;
            if m_idx.is_none() && crate::value::eq(v, m, budget)? {
                m_idx = Some(idx);
            }
            if n_idx.is_none() && crate::value::eq(v, n, budget)? {
                n_idx = Some(idx);
            }
        }
        let (Some(start), Some(goal)) = (m_idx, n_idx) else {
            return Ok(Value::FALSE);
        };
        if start == goal {
            return Ok(Value::TRUE);
        }
        let edges = edges_val.members(budget)?;
        let mut adj: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
        for e in edges.iter() {
            budget.tick()?;
            let Value::Seq(xs, _) = e else {
                continue;
            };
            if xs.len() != 2 {
                continue;
            }
            let u = nodes
                .iter()
                .position(|v| crate::value::eq(v, &xs[0], budget).unwrap_or(false));
            let v = nodes
                .iter()
                .position(|v| crate::value::eq(v, &xs[1], budget).unwrap_or(false));
            if let (Some(u), Some(v)) = (u, v) {
                adj[u].push(v);
            }
        }
        let mut visited = vec![false; nodes.len()];
        let mut queue = std::collections::VecDeque::new();
        visited[start] = true;
        queue.push_back(start);
        while let Some(u) = queue.pop_front() {
            budget.tick()?;
            for &v in &adj[u] {
                if v == goal {
                    return Ok(Value::TRUE);
                }
                if !visited[v] {
                    visited[v] = true;
                    queue.push_back(v);
                }
            }
        }
        Ok(Value::FALSE)
    }

    fn connected_components(&self, g: &Value) -> R<Value> {
        let decline = |why: &str| {
            Err(Fault::unsupported(format!(
                "UndirectedGraphs!ConnectedComponents of {g}, {why}"
            )))
        };
        let budget = self.budget();
        let i = &self.prog.interner;
        let Value::Rec(fs) = g else {
            return decline("which is no record");
        };
        let field = |n: &str| {
            let a = i.get(n)?;
            fs.iter().find(|(k, _)| *k == a).map(|(_, v)| v)
        };
        let (Some(nodes), Some(edges)) = (field("node"), field("edge")) else {
            return decline("a record without node and edge fields");
        };
        let listed = |v: &Value| match v {
            Value::Set(_) | Value::Lazy(_) => v.members(budget).ok(),
            _ => None,
        };
        let (Some(nodes), Some(edges)) = (listed(nodes), listed(edges)) else {
            return decline("whose node or edge field is no set the interpreter lists");
        };
        // one kind of node, integers or strings, which compare as TLC compares them
        let kind = |v: &Value| match v {
            Value::Int(_) => Some(0),
            Value::Str(_) => Some(1),
            _ => None,
        };
        let first = nodes.iter().next().and_then(kind);
        if nodes.iter().any(|n| kind(n).is_none() || kind(n) != first) {
            return decline("whose nodes are not all integers or all strings");
        }
        let at = |v: &Value| nodes.iter().position(|n| n == v);
        let mut parent: Vec<usize> = (0..nodes.len()).collect();
        fn root(parent: &mut [usize], mut x: usize) -> usize {
            while parent[x] != x {
                parent[x] = parent[parent[x]];
                x = parent[x];
            }
            x
        }
        // the Java sorts the edges and each edge's elements, so a value of another kind than
        // the nodes anywhere among them is a comparison TLC may or may not stop on, by its
        // direction and TLC's intern order: edges are all sets, or all scalars of the nodes'
        // kind, which are no edge
        let sets = edges
            .iter()
            .filter(|e| matches!(e, Value::Set(_) | Value::Lazy(_)))
            .count();
        if sets == 0 && edges.iter().any(|e| kind(e) != first) {
            return decline("whose edges are scalars of another kind than its nodes");
        }
        if sets != 0 && sets != edges.len() {
            return decline("whose edges are sets beside values that are no set");
        }
        for e in edges.iter() {
            budget.tick()?;
            if sets == 0 {
                break;
            }
            let Ok(ends) = e.members(budget) else {
                return decline("whose edge field holds a set the interpreter does not list");
            };
            if ends.iter().any(|x| kind(x) != first) {
                return decline("whose edges hold values of another kind than its nodes");
            }
            // the Java's PAIR: a set of one or two values, the ends of the edge
            let ends: Vec<&Value> = ends.iter().collect();
            let (a, b) = match ends.as_slice() {
                [a] => (*a, *a),
                [a, b] => (*a, *b),
                _ => continue,
            };
            if let (Some(x), Some(y)) = (at(a), at(b)) {
                let (rx, ry) = (root(&mut parent, x), root(&mut parent, y));
                parent[ry] = rx;
            }
        }
        let mut comps: Vec<Vec<Value>> = Vec::new();
        let mut of_root: HashMap<usize, usize> = HashMap::new();
        for (k, n) in nodes.iter().enumerate() {
            let r = root(&mut parent, k);
            let c = *of_root.entry(r).or_insert_with(|| {
                comps.push(Vec::new());
                comps.len() - 1
            });
            comps[c].push(n.clone());
        }
        let comps = comps
            .into_iter()
            .map(|c| Value::set(c, budget, true))
            .collect::<R<Vec<_>>>()?;
        Value::set(comps, budget, true)
    }

    /// Whether the environment sets `name`, which interns nothing: TLC's record holds every
    /// variable, and the name is a string the check has interned already
    fn env_has(&self, name: &Atom) -> R<bool> {
        let n = name.as_str();
        // the environment holds no such name, which TLC's Java parses differently
        if n.is_empty() || n.contains(['=', '\0']) {
            return Err(Fault::unsupported(format!(
                "\"{n}\" \\in DOMAIN IOEnv, a name no environment variable can have"
            )));
        }
        Ok(std::env::var_os(n).is_some())
    }

    /// `p` resolved against the working directory as the system resolves it: a `..` steps
    /// out of what the name before it links to, and fails after a directory that is not on
    /// disk. Whatever part exists is spelled canonically
    fn path(&self, p: &str, op: &str) -> R<PathBuf> {
        // Java keeps a `.` past the first name, an empty name and a trailing slash, and
        // fails or succeeds on them as this resolution, which drops them, does not
        let odd = p
            .split('/')
            .enumerate()
            .any(|(i, name)| i > 0 && (name == "." || name.is_empty()))
            // Java reads the empty path as the working directory, and `File` as no file
            || p.is_empty();
        if odd {
            return Err(Fault::unsupported(format!(
                "{op} of the path {p:?}, spelled empty, with a `.`, an empty name or a trailing slash, which Java resolves otherwise than the interpreter does"
            )));
        }
        let raw = Path::new(p);
        let full = if raw.is_absolute() {
            raw.to_path_buf()
        } else {
            std::path::absolute(raw).unwrap_or_else(|_| raw.to_path_buf())
        };
        let missing = || Fault::eval(format!("{op}: {p}: No such file or directory"));
        let mut cur = PathBuf::new();
        for c in full.components() {
            match c {
                Component::CurDir => {}
                Component::ParentDir => {
                    if !cur.is_dir() {
                        return Err(missing());
                    }
                    cur = cur.canonicalize().map_err(|_| missing())?;
                    cur.pop();
                }
                c => cur.push(c),
            }
        }
        Ok(on_disk(&cur))
    }

    /// Writes `data` to `path`, appending or replacing, making its directories when
    /// `mkdir`, as the Json and CBOR writers do and CSVWrite does not
    fn write_file(&self, op: Java, path: &str, data: &[u8], append: bool, mkdir: bool) -> R<()> {
        self.changes_world(op, &format!("writes {path}"))?;
        let name = op.name();
        let short = name.rsplit('!').next().unwrap_or(&name);
        let p = self.path(path, short)?;
        if let Some(dir) = p.parent()
            && !dir.as_os_str().is_empty()
            && !dir.is_dir()
        {
            if !mkdir {
                return Err(Fault::eval(format!(
                    "{short}: {}: no such directory",
                    p.display()
                )));
            }
            std::fs::create_dir_all(dir)
                .map_err(|e| Fault::unsupported(format!("{short}: {}: {e}", dir.display())))?;
        }
        if p.is_dir() {
            return Err(Fault::eval(format!(
                "{short}: {}: is a directory",
                p.display()
            )));
        }
        let r = if append {
            use std::io::Write as _;
            std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(&p)
                .and_then(|mut f| f.write_all(data))
        } else {
            std::fs::write(&p, data)
        };
        r.map_err(|e| Fault::unsupported(format!("{short}: {}: {e}", p.display())))
    }

    /// The bytes [`file_was`] found at `p`, or the error reading them gives
    fn bytes_of(&self, p: &Path, was: FileWas, op: &str) -> R<Vec<u8>> {
        match was {
            FileWas::Bytes(b) => Ok(b),
            FileWas::Missing => Err(Fault::eval(format!(
                "{op}: {}: No such file or directory (os error 2)",
                p.display()
            ))),
            FileWas::Dir => Err(Fault::eval(format!(
                "{op}: {}: Is a directory (os error 21)",
                p.display()
            ))),
            FileWas::Unreadable(e) => Err(Fault::eval(format!("{op}: {}: {e}", p.display()))),
        }
    }

    /// What file `p` holds, looked at without opening anything a read would consume: a
    /// pipe, socket or device gives what it reads to one reader, and a speculative check, or
    /// one that may read it more or fewer times than TLC, would take input TLC or the
    /// pipeline after it reads, so tier 0 refuses one before it opens it
    fn read_was(&self, p: &Path, op: &str) -> R<FileWas> {
        if is_special(p) {
            return Err(Fault::unsupported(format!(
                "{op} reading {}, which is no regular file, so reading it takes what it holds from every later reader",
                p.display()
            )));
        }
        Ok(file_was(p))
    }

    /// The text of a file
    fn read_file(&self, path: &str, op: &str) -> R<String> {
        let p = self.path(path, op)?;
        let bytes = self.bytes_of(&p, self.read_was(&p, op)?, op)?;
        utf8(bytes, &p, op)
    }

    /// The text of file `path`, or `None` when nothing is there, read once, as a pipe gives
    /// its text only to the first reader
    fn read_if_exists(&self, path: &str, op: &str) -> R<Option<String>> {
        let p = self.path(path, op)?;
        match self.read_was(&p, op)? {
            FileWas::Missing => Ok(None),
            was => utf8(self.bytes_of(&p, was, op)?, &p, op).map(Some),
        }
    }

    /// CSVWrite: the sequence's members, each as TLC prints it, formatted into the template
    /// and appended as a line
    fn csv_write(&self, template: &str, v: &Value, path: &str) -> R<Value> {
        let Value::Seq(xs, _) = v else {
            return Err(Fault::eval(format!(
                "CSVWrite of {v}, which is not a sequence"
            )));
        };
        let params: Vec<String> = xs.iter().map(Value::to_string).collect();
        let mut line = formats::java_format(template, &params)?;
        line.push_str(NL);
        self.write_file(Java::CsvWrite, path, line.as_bytes(), true, false)?;
        Ok(Value::TRUE)
    }

    /// CSVWriteRecord: the record's field names (when `headers` holds) and then its values,
    /// each as TLC prints it, joined by `delim`, appended as lines in TLC's order of the names
    fn csv_write_record(&self, r: &Value, delim: &str, headers: bool, path: &str) -> R<Value> {
        let fields: Vec<(Atom, Value)> = match r {
            Value::Rec(fs) => fs.to_vec(),
            Value::Seq(xs, _) if xs.is_empty() => Vec::new(),
            _ => {
                return Err(Fault::eval(format!(
                    "CSVWriteRecord of {r}, which is not a record"
                )));
            }
        };
        let mut text = String::new();
        if headers {
            let names: Vec<&str> = fields.iter().map(|(n, _)| n.as_str()).collect();
            text.push_str(&names.join(delim));
            text.push_str(NL);
        }
        let vals: Vec<String> = fields.iter().map(|(_, v)| v.to_string()).collect();
        text.push_str(&vals.join(delim));
        text.push_str(NL);
        self.write_file(Java::CsvWriteRecord, path, text.as_bytes(), true, false)?;
        Ok(Value::TRUE)
    }

    /// CSVRead: each line of the file, split where Java's `String.split` splits it on
    /// `delim`, as a record of `columns`; `<<>>` for a file that does not exist
    fn csv_read(&self, columns: &Value, delim: &str, path: &str) -> R<Value> {
        let Value::Seq(cols, _) = columns else {
            return Err(Fault::eval(format!(
                "CSVRead of the columns {columns}, which are not a sequence"
            )));
        };
        // the Java reads the columns' names only once it has a file to read
        let Some(text) = self.read_if_exists(path, "CSVRead")? else {
            return Ok(Value::empty_seq());
        };
        let names = cols
            .iter()
            .map(|c| match c {
                Value::Str(n) => Ok(n.clone()),
                _ => Err(Fault::eval(format!(
                    "CSVRead of the column {c}, which is no string"
                ))),
            })
            .collect::<R<Vec<Atom>>>()?;
        let mut out = Vec::new();
        for line in formats::java_lines(&text) {
            let vals = formats::java_split(line, delim)?;
            // TLC's Java pairs the names and the values as given, which leaves a record it
            // cannot use when their counts differ
            if vals.len() != names.len() {
                return Err(Fault::unsupported(format!(
                    "CSVRead of a line with {} fields for {} columns, which TLC's Java leaves malformed",
                    vals.len(),
                    names.len()
                )));
            }
            let i = &self.prog.interner;
            out.push(Value::rec(
                names
                    .iter()
                    .cloned()
                    .zip(vals.iter().map(|v| Value::Str(i.atom(v))))
                    .collect(),
                self.budget(),
            )?);
        }
        Value::seq(out, self.budget())
    }

    /// FromCBOR: the value a sequence of bytes encodes
    fn decode_cbor(&self, v: &Value) -> R<Value> {
        let not_bytes = || {
            Fault::eval(format!(
                "The argument of FromCBOR should be a sequence of integers in 0..255, but instead it is: {v}"
            ))
        };
        let Value::Seq(xs, _) = v else {
            return Err(not_bytes());
        };
        let bytes = xs
            .iter()
            .map(|x| match x {
                Value::Int(b) => u8::try_from(*b).map_err(|_| not_bytes()),
                _ => Err(not_bytes()),
            })
            .collect::<R<Vec<u8>>>()?;
        cbor::decode(
            &bytes,
            "FromCBOR",
            &self.prog.interner,
            &|m| self.has_model(m),
            self.budget(),
        )
    }

    /// Whether model value `m` exists for CBOR's decoder: the cfg defines it or a
    /// `TLCModelValue` call made it
    fn has_model(&self, m: &str) -> bool {
        self.prog.model_values.contains(m) || self.made_models.borrow().contains(m)
    }

    /// CBORDeserialize: the value a file's bytes encode
    fn cbor_deserialize(&self, path: &str) -> R<Value> {
        let op = format!("CBORDeserialize could not read {path}");
        let p = self.path(path, "CBORDeserialize")?;
        let bytes = match self.read_was(&p, "CBORDeserialize")? {
            FileWas::Missing => {
                return Err(Fault::eval(format!("{op}: the file does not exist.")));
            }
            FileWas::Dir => {
                return Err(Fault::eval(format!(
                    "{op}: java.io.IOException: Is a directory"
                )));
            }
            was => self.bytes_of(&p, was, "CBORDeserialize")?,
        };
        cbor::decode(
            &bytes,
            &op,
            &self.prog.interner,
            &|m| self.has_model(m),
            self.budget(),
        )
    }

    /// SetToSeqs: every sequence holding each member of the finite set once, as a set
    /// SequencesExt's LongestCommonPrefix as TLC's Java computes it: over the set's members in
    /// the order TLC normalizes it, whose first is a shortest sequence, the prefix of the
    /// first that every other shares. What the Java fails on, or computes otherwise than its
    /// definition (strings, which TLC orders by when they were interned rather than by
    /// length), is refused rather than worded as TLC words it
    fn longest_common_prefix(&self, s: &Value) -> R<Value> {
        let refuse = |why: &str| {
            Err(Fault::unsupported(format!(
                "LongestCommonPrefix of {s}, {why}, whose Java error the interpreter does not word as TLC does"
            )))
        };
        if !s.is_set() {
            return refuse("which is not a set");
        }
        let budget = self.budget();
        if !matches!(crate::value::finite_val(s, budget), Ok(true)) {
            return refuse("a set TLC cannot list");
        }
        let members = s.members(budget)?;
        let mut seqs = Vec::with_capacity(members.len());
        for m in members.iter() {
            match m {
                Value::Seq(xs, _) => seqs.push(xs.clone()),
                _ => return refuse("a set of other values than sequences"),
            }
        }
        let Some((first, rest)) = seqs.split_first() else {
            return refuse("the empty set");
        };
        if rest.iter().any(|o| o.len() < first.len()) {
            return refuse("whose first member as TLC orders it is not a shortest");
        }
        let mut upper = first.len();
        for other in rest {
            let mut idx = 0;
            while idx < upper {
                if !crate::value::eq(&first[idx], &other[idx], budget)? {
                    upper = idx;
                }
                idx += 1;
            }
        }
        Ok(Value::tuple(
            budget.items_from(upper, first.iter().take(upper).cloned())?,
        ))
    }

    fn set_to_seqs(&self, s: &Value) -> R<Value> {
        if !s.is_set() {
            return Err(Fault::unsupported(format!(
                "SetToSeqs of {s}, which is not a set, whose Java error the interpreter does not word as TLC does"
            )));
        }
        // TLC fails on a set it cannot list, in words tier 0 does not give
        if !matches!(crate::value::finite_val(s, self.budget()), Ok(true)) {
            return Err(Fault::unsupported(format!(
                "SetToSeqs of the infinite set {s}"
            )));
        }
        let budget = self.budget();
        let xs = s.members(budget)?;
        let n = xs.len();
        if n > 9 {
            return Err(Fault::unsupported(format!(
                "SetToSeqs of a set of {n} members"
            )));
        }
        let mut out = Vec::new();
        let mut idx: Vec<usize> = (0..n).collect();
        crate::builtins::permute(&mut idx, 0, &mut |p| {
            out.push(Value::tuple(
                budget.items_from(p.len(), p.iter().map(|&j| xs[j].clone()))?,
            ));
            Ok(())
        })?;
        Value::set(out, budget, true)
    }

    /// The record IOUtils' process and serialization operators give, its fields in TLC's
    /// order of their names; [`Machine::java`] refuses it whole where that order is not the
    /// Java's
    fn exec_record(&self, exit: i64, stdout: &str, stderr: &str) -> R<Value> {
        let i = &self.prog.interner;
        Value::rec(
            vec![
                (i.atom("exitValue"), Value::Int(exit)),
                (i.atom("stdout"), Value::Str(i.atom(stdout))),
                (i.atom("stderr"), Value::Str(i.atom(stderr))),
            ],
            self.budget(),
        )
    }

    /// Refuses `op`'s result record taken whole where TLC's order of the names `exitValue`,
    /// `stdout`, `stderr` is not the Java's. The Java builds the record unnormalized, so
    /// ToString and the JSON and CSV writers show the Java's order, while Print, equality and
    /// a state normalize it; tier 0 holds only the normalized one
    fn result_order(&self, op: Java) -> R<()> {
        let i = &self.prog.interner;
        let names = [i.atom("exitValue"), i.atom("stdout"), i.atom("stderr")];
        if names[0] < names[1] && names[1] < names[2] {
            return Ok(());
        }
        Err(Fault::unsupported(format!(
            "{}'s result record taken whole, which TLC holds with its fields in the Java's order exitValue, stdout, stderr, unlike its order of those names here (reading one field is computed)",
            op.name()
        )))
    }

    /// Refuses `what` of `v` where `v` holds a record TLC may print in the order it was
    /// built, unlike tier 0
    pub(crate) fn record_order_holds(&self, what: &str, v: &Value) -> R<()> {
        match &self.prog.record_order {
            RecordOrder::MayDiffer(why) if crate::value::holds_multi_field_record(v) => {
                Err(Fault::unsupported(format!(
                    "{what} of a record, which TLC writes with its fields in the order it was built where nothing normalized it, while the interpreter holds only TLC's order of their names; this spec has {why}"
                )))
            }
            _ => Ok(()),
        }
    }

    /// [`Machine::record_order_holds`] for SVGElemToString, which writes each element's
    /// attributes in their order and reads the rest of an element by name
    fn svg_attrs_order_holds(&self, e: &Value) -> R<()> {
        let Value::Rec(fs) = e else {
            return Ok(());
        };
        for (k, v) in fs.iter() {
            match k.as_str() {
                "attrs" => self.record_order_holds("SVG!SVGElemToString", v)?,
                "children" => match v {
                    Value::Seq(xs, _) | Value::Set(xs) => {
                        xs.iter().try_for_each(|c| self.svg_attrs_order_holds(c))?
                    }
                    Value::Rec(cs) => {
                        // the Java writes children held in a record in that record's order
                        if cs.len() > 1 {
                            self.record_order_holds("SVG!SVGElemToString", v)?;
                        }
                        cs.iter()
                            .try_for_each(|(_, c)| self.svg_attrs_order_holds(c))?
                    }
                    Value::Fun(cs, _) => cs
                        .iter()
                        .try_for_each(|(_, c)| self.svg_attrs_order_holds(c))?,
                    _ => {}
                },
                _ => {}
            }
        }
        Ok(())
    }

    /// IOUtils' process operators: runs `cmd`, a sequence of strings, each first formatted
    /// with `params` as Java's `String.format` does for the template operators, in the
    /// working directory with the environment plus `vars`, and gives its exit value and output
    fn exec(
        &self,
        op: Java,
        vars: Option<&Value>,
        cmd: &Value,
        cmd_expr: &'p Expr,
        params: Option<(&Value, &'p Expr)>,
        env: &Env<'p>,
    ) -> R<Value> {
        let name = op.name();
        let short = name.rsplit('!').next().unwrap_or(&name).to_string();
        // the Java takes the command and its parameters only as tuples
        for (v, e) in std::iter::once((cmd, cmd_expr)).chain(params) {
            match self.held_if_ambiguous(v, e, env) {
                Held::Function => {
                    return Err(Fault::eval(format!(
                        "The argument of {short} should be a sequence, but instead it is:\n{v}"
                    )));
                }
                Held::Unknown => return Err(unheld(op, v)),
                Held::Plain => {}
            }
        }
        let strings = |v: &Value| -> R<Vec<String>> {
            let Value::Seq(xs, _) = v else {
                return Err(Fault::eval(format!(
                    "{short} of {v}, which is not a sequence of strings"
                )));
            };
            xs.iter()
                .map(|x| match x {
                    Value::Str(s) => Ok(s.as_str().to_string()),
                    _ => Err(Fault::eval(format!(
                        "{short} of {v}, which holds {x}, not a string"
                    ))),
                })
                .collect()
        };
        let mut argv = strings(cmd)?;
        if let Some((ps, _)) = params {
            let ps = strings(ps)?;
            for a in &mut argv {
                *a = formats::java_format(a, &ps).map_err(|f| match f {
                    Fault::Eval(m) => Fault::eval(m.replacen("CSVWrite", &short, 1)),
                    f => f,
                })?;
            }
        }
        let vars: Vec<(String, String)> = match vars {
            None => Vec::new(),
            Some(Value::Rec(fs)) => fs
                .iter()
                // TLC passes a string as it is and any other value as it prints it
                .map(|(k, v)| {
                    let v = match v {
                        Value::Str(s) => s.as_str().to_string(),
                        v => v.to_string(),
                    };
                    (k.as_str().to_string(), v)
                })
                .collect(),
            Some(Value::Seq(xs, _)) if xs.is_empty() => Vec::new(),
            Some(e) => {
                return Err(Fault::eval(format!(
                    "{short} of the environment {e}, which is not a record"
                )));
            }
        };
        if argv.is_empty() {
            return Err(Fault::eval(format!("{short} of an empty command")));
        }
        if cfg!(not(unix)) {
            // Java's launcher finds and starts a program its own way there (`PATHEXT`, `cmd`
            // for a script, names whose case it ignores), which this does not reproduce
            return Err(Fault::unsupported(format!(
                "{short} running {} on this system, where Java's launcher finds and starts programs otherwise than on Unix",
                argv[0]
            )));
        }
        self.changes_world(op, &format!("runs {}", argv.join(" ")))?;
        let Some(program) = java_program(&argv[0]) else {
            return Err(Fault::eval(format!(
                "{short}: Cannot run program \"{}\": error=2, No such file or directory",
                argv[0]
            )));
        };
        let run = |shell: bool| {
            let mut cmd = if shell {
                let mut c = std::process::Command::new("/bin/sh");
                c.arg(&program);
                c
            } else {
                std::process::Command::new(&program)
            };
            cmd.args(&argv[1..])
                .envs(vars.iter().map(|(k, v)| (k, v)))
                .stdin(std::process::Stdio::null())
                .output()
        };
        // as Java's launcher, a file the kernel will not run is read by the shell
        const ENOEXEC: i32 = 8;
        let out = match run(false) {
            Err(e) if e.raw_os_error() == Some(ENOEXEC) => run(true),
            r => r,
        }
        .map_err(|e| Fault::eval(format!("{short}: Cannot run program \"{}\": {e}", argv[0])))?;
        self.exec_record(
            exit_value(&out.status),
            &String::from_utf8_lossy(&out.stdout),
            &String::from_utf8_lossy(&out.stderr),
        )
    }

    /// Evaluates argument `a` of `op`, an operator whose Java turns an argument's error into
    /// its result record
    fn caught_arg(&self, op: Java, a: &'p Expr, env: &Env<'p>, cx: &Ctx) -> R<Value> {
        self.eval(a, env, cx).map_err(|f| caught(op, f))
    }

    /// The TXT options of Serialize or Deserialize, or the record the Java gives for them:
    /// `Err` holds what the operator gives instead
    fn txt_options(
        &self,
        op: Java,
        opts: &Value,
        e: &'p Expr,
        env: &Env<'p>,
    ) -> R<Result<formats::TxtOptions, Value>> {
        let name = op.name();
        let short = name.rsplit('!').next().unwrap_or(&name).to_string();
        match self.held_if_ambiguous(opts, e, env) {
            Held::Function => {
                return Ok(Err(self.exec_record(1,
                    "",
                    &format!(
                        "{short} error invalid parameters: java.lang.ClassCastException: class tlc2.value.impl.FcnRcdValue cannot be cast to class tlc2.value.impl.RecordValue (tlc2.value.impl.FcnRcdValue and tlc2.value.impl.RecordValue are in unnamed module of loader 'app')"
                    ),
                )?));
            }
            Held::Unknown => return Err(unheld(op, opts)),
            Held::Plain => {}
        }
        match formats::txt_options(opts, &short)? {
            Some(o) => Ok(Ok(o)),
            None => Err(Fault::unsupported(format!(
                "{name} of the options {opts}, which TLC's Java does not read as the TXT format"
            ))),
        }
    }

    /// IOUtils' Serialize in the TXT format, which writes string `v` to `dest` with the
    /// options' charset and open options and reports how that went
    fn serialize(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let op = Java::Serialize;
        // the Java reads the options first
        let opts = self.caught_arg(op, &args[2], env, cx)?;
        let txt = match self.txt_options(op, &opts, &args[2], env)? {
            Ok(t) => t,
            Err(record) => return Ok(record),
        };
        // the Java casts the open options to a tuple
        if let Some(a) = self.prog.interner.get("openOptions") {
            match self.held_field(&args[2], env, &a, 0) {
                Held::Plain => {}
                _ => {
                    return Err(Fault::unsupported(
                        "Serialize's open options, which the interpreter cannot tell TLC holds as a tuple rather than a function",
                    ));
                }
            }
        }
        let payload = self.caught_arg(op, &args[0], env, cx)?;
        let dest = self.caught_arg(op, &args[1], env, cx)?;
        let (Value::Str(payload), Value::Str(path)) = (&payload, &dest) else {
            return Err(Fault::unsupported(format!(
                "Serialize of {payload} to {dest}, which TLC's Java fails to cast with an exception text the interpreter does not reproduce"
            )));
        };
        let (payload, path) = (payload.as_str(), path.as_str());
        let Some(open) = &txt.open else {
            return Err(Fault::unsupported(
                "Serialize's open options, which TLC's Java fails on with an exception text the interpreter does not reproduce",
            ));
        };
        if !txt.charset_holds(payload) {
            return Err(Fault::unsupported(
                "Serialize of characters outside its charset, which Java replaces in a way the interpreter does not reproduce",
            ));
        }
        let failed = |m: String| {
            self.exec_record(1, "", &format!("Serialize error writing to the file: {m}"))
        };
        let mut set: Vec<&str> = Vec::new();
        for o in open {
            match formats::OPEN_OPTIONS.iter().find(|x| **x == o.as_str()) {
                Some(x) => {
                    if !set.contains(x) {
                        set.push(x);
                    }
                }
                None => {
                    return failed(format!(
                        "java.lang.IllegalArgumentException: No enum constant java.nio.file.StandardOpenOption.{o}"
                    ));
                }
            }
        }
        // Files.writeString opens with CREATE, TRUNCATE_EXISTING and WRITE when given none
        if set.is_empty() {
            set.extend(["CREATE", "TRUNCATE_EXISTING", "WRITE"]);
        }
        let has = |o: &str| set.contains(&o);
        if has("READ") {
            return failed("java.lang.IllegalArgumentException: READ not allowed".into());
        }
        if has("APPEND") && has("TRUNCATE_EXISTING") {
            return failed(
                "java.lang.IllegalArgumentException: APPEND + TRUNCATE_EXISTING not allowed".into(),
            );
        }
        // options that change how the file is kept on disk, not what it holds
        if has("DELETE_ON_CLOSE") || has("SPARSE") || has("SYNC") || has("DSYNC") {
            return Err(Fault::unsupported(format!(
                "Serialize with the open options {open:?}, which change how the file is kept on disk"
            )));
        }
        self.changes_world(op, &format!("writes {path}"))?;
        let p = match self.path(path, "Serialize") {
            Ok(p) => p,
            Err(f @ Fault::Unsupported(_)) => return Err(f),
            Err(_) => return failed(format!("java.nio.file.NoSuchFileException: {path}")),
        };
        // Java writes without reading what was there, where reading a pipe would take it
        let was = self.read_was(&p, "Serialize")?;
        let is_dir = was == FileWas::Dir;
        // Java writes bytes without decoding what was there, so any bytes may be replaced;
        // it reads none, so a file it may write but not read takes a write that replaces or
        // extends it whole
        let whole = has("TRUNCATE_EXISTING") || has("APPEND");
        let prior = match was {
            // CREATE_NEW finds the link itself and makes nothing where it leads
            FileWas::Missing if has("CREATE_NEW") && is_link(&p) => {
                return failed(format!("java.nio.file.FileAlreadyExistsException: {path}"));
            }
            FileWas::Missing => None,
            FileWas::Dir => Some(Vec::new()),
            FileWas::Bytes(b) => Some(b),
            FileWas::Unreadable(_) if whole || has("CREATE_NEW") || write_denied(&p) => {
                Some(Vec::new())
            }
            FileWas::Unreadable(e) => {
                return Err(Fault::unsupported(format!(
                    "Serialize over part of {}, which the interpreter cannot read to keep the rest: {e}",
                    p.display()
                )));
            }
        };
        let missing_dir = p
            .parent()
            .is_some_and(|d| !d.as_os_str().is_empty() && !d.is_dir());
        match &prior {
            None if missing_dir || !(has("CREATE") || has("CREATE_NEW")) => {
                return failed(format!("java.nio.file.NoSuchFileException: {path}"));
            }
            Some(_) if has("CREATE_NEW") => {
                return failed(format!("java.nio.file.FileAlreadyExistsException: {path}"));
            }
            Some(_) if is_dir => {
                return failed(format!(
                    "java.nio.file.FileSystemException: {path}: Is a directory"
                ));
            }
            // a file this user may not write, which Java opens and fails on
            Some(_) if write_denied(&p) => {
                return failed(format!("java.nio.file.AccessDeniedException: {path}"));
            }
            _ => {}
        }
        // without APPEND or TRUNCATE_EXISTING the payload overwrites the file from its start
        // and leaves what lies past it
        let bytes = payload.as_bytes();
        let (data, append) = match prior {
            Some(_) if has("APPEND") => (bytes.to_vec(), true),
            Some(old) if !has("TRUNCATE_EXISTING") && old.len() > bytes.len() => {
                ([bytes, &old[bytes.len()..]].concat(), false)
            }
            _ => (bytes.to_vec(), false),
        };
        let r = if append {
            use std::io::Write as _;
            std::fs::OpenOptions::new()
                .append(true)
                .open(&p)
                .and_then(|mut f| f.write_all(&data))
        } else {
            std::fs::write(&p, &data)
        };
        r.map_err(|e| Fault::unsupported(format!("Serialize: {}: {e}", p.display())))?;
        self.exec_record(0, "Finish writing to the file with success!", "")
    }

    /// IOUtils' Deserialize in the TXT format: the file's text as `stdout`, or the error
    /// reading it gave
    fn deserialize(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let op = Java::Deserialize;
        let opts = self.caught_arg(op, &args[1], env, cx)?;
        let txt = match self.txt_options(op, &opts, &args[1], env)? {
            Ok(t) => t,
            Err(record) => return Ok(record),
        };
        let src = self.caught_arg(op, &args[0], env, cx)?;
        let Value::Str(path) = &src else {
            return Err(Fault::unsupported(format!(
                "Deserialize of {src}, which TLC's Java fails to cast with an exception text the interpreter does not reproduce"
            )));
        };
        let path = path.as_str();
        let failed = |m: String| {
            self.exec_record(
                1,
                "",
                &format!("Deserialize error reading from the file: {m}"),
            )
        };
        let missing = || failed(format!("java.nio.file.NoSuchFileException: {path}"));
        let p = match self.path(path, "Deserialize") {
            Ok(p) => p,
            Err(Fault::Eval(_)) => return missing(),
            Err(f) => return Err(f),
        };
        match self.read_was(&p, "Deserialize")? {
            FileWas::Missing => missing(),
            FileWas::Dir => failed("java.io.IOException: Is a directory".into()),
            FileWas::Bytes(bytes) => match String::from_utf8(bytes) {
                Ok(text) if txt.charset_holds(&text) => self.exec_record(0, &text, ""),
                Err(e) if !txt.ascii => failed(format!(
                    "java.nio.charset.MalformedInputException: Input length = {}",
                    formats::java_malformed_len(e.as_bytes())
                )),
                _ => Err(Fault::unsupported(
                    "Deserialize of characters outside its charset, whose Java error the interpreter does not reproduce",
                )),
            },
            FileWas::Unreadable(e) => Err(Fault::unsupported(format!(
                "Deserialize of {}, which reading fails on with an error whose Java text the interpreter does not reproduce: {e}",
                p.display()
            ))),
        }
    }

    /// [`Self::held`] of `e`, whose value is `v`, where TLC could hold `v` as either a
    /// function or the tuple or record it equals; any other value is the one it is
    fn held_if_ambiguous(&self, v: &Value, e: &'p Expr, env: &Env<'p>) -> Held {
        match v {
            Value::Seq(..) | Value::Rec(_) => self.held(e, env, 0),
            Value::Fun(..) => Held::Function,
            _ => Held::Plain,
        }
    }

    /// The expression and environment `e` stands for one step on: the body of the
    /// definition or LET it names, the argument a parameter was passed, or a LET's body
    fn follow(&self, e: &'p Expr, env: &Env<'p>) -> Option<(&'p Expr, Env<'p>)> {
        match e {
            Expr::Local(s) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Arg(x, xenv, _) | Binding::Thunk(x, xenv) => Some((x, xenv.clone())),
                    Binding::Let(d, ..) if d.params.is_empty() => {
                        Some((&d.body, Some(frame.clone())))
                    }
                    _ => None,
                }
            }
            Expr::Call(id, args) => {
                let op = &self.prog.ops[*id as usize];
                if op.params.is_empty() {
                    return Some((&op.body, None));
                }
                let slots = self.unevaluated(args, &op.params, env)?;
                Some((&op.body, push(&None, slots)))
            }
            Expr::CallLocal(s, args) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Let(d, ..) if !d.params.is_empty() => {
                        let slots = self.unevaluated(args, &d.params, env)?;
                        Some((&d.body, push(&Some(frame.clone()), slots)))
                    }
                    Binding::Op(Closure::Lambda(l, lenv)) => {
                        let slots = self.unevaluated(args, &vec![0; args.len()], env)?;
                        Some((&l.body, push(lenv, slots)))
                    }
                    Binding::Op(Closure::Global(id)) => {
                        let op = &self.prog.ops[*id as usize];
                        let slots = self.unevaluated(args, &op.params, env)?;
                        Some((&op.body, push(&None, slots)))
                    }
                    _ => None,
                }
            }
            Expr::Let(g, body) => Some((body, let_frame(g, env, LetFrom::Expression))),
            _ => None,
        }
    }

    /// A frame binding `args` to parameters of arities `params` without evaluating them
    fn unevaluated(
        &self,
        args: &'p [Expr],
        params: &[u32],
        env: &Env<'p>,
    ) -> Option<Vec<Binding<'p>>> {
        if args.len() != params.len() {
            return None;
        }
        args.iter()
            .zip(params)
            .map(|(a, &k)| match k {
                0 => Some(Binding::Arg(a, env.clone(), crate::eval::Memo::default())),
                _ => self.closure_of(a, env).ok().map(Binding::Op),
            })
            .collect()
    }

    /// Whether TLC holds the value of `e` as a function: a function constructor, `:>` or
    /// `@@`, or an EXCEPT of one, through definitions, LETs and arguments; a tuple, record,
    /// the Sequences operators' results and the Java's own are not, and anything else tier
    /// 0 cannot tell
    fn held(&self, e: &'p Expr, env: &Env<'p>, depth: u32) -> Held {
        if depth > HELD_DEPTH {
            return Held::Unknown;
        }
        match e {
            Expr::FuncCons(..) | Expr::Builtin(Bi::ColonGt | Bi::AtAt, _) => Held::Function,
            Expr::Tuple(_) | Expr::Record(_) | Expr::Lit(_) => Held::Plain,
            // TLC's Sequences operators build tuples, and the Java builds tuples and records
            Expr::Builtin(
                Bi::Append
                | Bi::Tail
                | Bi::SubSeq
                | Bi::Concat
                | Bi::SelectSeq
                | Bi::SortSeq
                | Bi::Java(_),
                _,
            ) => Held::Plain,
            Expr::Except(base, _) => self.held(base, env, depth + 1),
            Expr::If(_, a, b) => self
                .held(a, env, depth + 1)
                .join(self.held(b, env, depth + 1)),
            Expr::Case(arms, other) => {
                let mut h: Option<Held> = None;
                for x in arms.iter().map(|(_, x)| x).chain(other.as_deref()) {
                    let hx = self.held(x, env, depth + 1);
                    h = Some(h.map_or(hx, |h| h.join(hx)));
                }
                h.unwrap_or(Held::Unknown)
            }
            _ => match self.follow(e, env) {
                Some((x, xenv)) => self.held(x, &xenv, depth + 1),
                None => Held::Unknown,
            },
        }
    }

    /// How TLC holds the SVG element `v`, which `e` builds, and each of its children: a
    /// child the Java finds held as a function fails its cast to a record
    fn svg_held(&self, v: &Value, e: &'p Expr, env: &Env<'p>, depth: u32) -> Held {
        let h = self.held_if_ambiguous(v, e, env);
        if h != Held::Plain || depth > HELD_DEPTH {
            return if h == Held::Plain { Held::Unknown } else { h };
        }
        let Value::Rec(fs) = v else {
            return Held::Plain;
        };
        let Some(kids) = fs
            .iter()
            .find(|(n, _)| n.as_str() == "children")
            .map(|(_, c)| c)
        else {
            return Held::Plain;
        };
        let kids: Vec<&Value> = match kids {
            Value::Seq(xs, _) => xs.iter().collect(),
            Value::Rec(cs) => cs.iter().map(|(_, c)| c).collect(),
            _ => return Held::Plain,
        };
        if kids.is_empty() {
            return Held::Plain;
        }
        let field = fs
            .iter()
            .find(|(n, _)| n.as_str() == "children")
            .map(|(n, _)| n);
        let Some((ce, cenv)) = field.and_then(|f| self.field_expr(e, env, f, depth)) else {
            return Held::Unknown;
        };
        let Some((ce, cenv)) = self.resolve(ce, cenv, depth) else {
            return Held::Unknown;
        };
        let exprs: Vec<(&'p Expr, Env<'p>)> = match ce {
            // a constant TLC built, as `held` takes it
            Expr::Lit(_) => return Held::Plain,
            Expr::Tuple(xs) => xs.iter().map(|x| (x, cenv.clone())).collect(),
            Expr::Record(cs) => cs.iter().map(|(_, x)| (x, cenv.clone())).collect(),
            // children a function gives, which the Java takes as it takes a tuple: each is
            // the body, its bound names standing for keys whose form is not followed
            Expr::FuncCons(binds, body) => {
                let env = binds.iter().fold(cenv, |env, b| {
                    push(&env, (0..b.n).map(|_| Binding::Val(Value::TRUE)).collect())
                });
                vec![(&**body, env); kids.len()]
            }
            _ => return Held::Unknown,
        };
        if exprs.len() != kids.len() {
            return Held::Unknown;
        }
        // one child held as a function fails the whole element, unless another is unknown
        let held: Vec<Held> = kids
            .iter()
            .zip(&exprs)
            .map(|(k, (x, xenv))| self.svg_held(k, x, xenv, depth + 1))
            .collect();
        if held.contains(&Held::Unknown) {
            Held::Unknown
        } else if held.contains(&Held::Function) {
            Held::Function
        } else {
            Held::Plain
        }
    }

    /// The expression and environment of field `field` of the record `e` builds, where tier
    /// 0 can follow it to a record literal
    fn field_expr(
        &self,
        e: &'p Expr,
        env: &Env<'p>,
        field: &Atom,
        depth: u32,
    ) -> Option<(&'p Expr, Env<'p>)> {
        if depth > HELD_DEPTH {
            return None;
        }
        match e {
            Expr::Record(fs) => fs
                .iter()
                .find(|(n, _)| n == field)
                .map(|(_, x)| (x, env.clone())),
            Expr::Except(base, ups) => {
                let touched = ups.iter().any(|(path, _)| match path.first() {
                    Some(PathEl::Field(f)) => f == field,
                    _ => true,
                });
                if touched {
                    return None;
                }
                self.field_expr(base, env, field, depth + 1)
            }
            _ => {
                let (x, xenv) = self.follow(e, env)?;
                self.field_expr(x, &xenv, field, depth + 1)
            }
        }
    }

    /// `e` followed through definitions, LETs and arguments as far as they go
    fn resolve(&self, e: &'p Expr, env: Env<'p>, depth: u32) -> Option<(&'p Expr, Env<'p>)> {
        let (mut e, mut env) = (e, env);
        for _ in depth..=HELD_DEPTH {
            match self.follow(e, &env) {
                Some((x, xenv)) => (e, env) = (x, xenv),
                None => return Some((e, env)),
            }
        }
        None
    }

    /// [`Self::held`] of field `field` of the record `e` builds
    fn held_field(&self, e: &'p Expr, env: &Env<'p>, field: &Atom, depth: u32) -> Held {
        if depth > HELD_DEPTH {
            return Held::Unknown;
        }
        match e {
            Expr::Record(fs) => fs
                .iter()
                .find(|(n, _)| n == field)
                .map_or(Held::Unknown, |(_, x)| self.held(x, env, depth + 1)),
            Expr::Except(base, ups) => {
                for (path, x) in ups.iter().rev() {
                    match path.as_slice() {
                        [PathEl::Field(f)] if f == field => {
                            // the new value is in a frame of its own, `@`, which is the old
                            // value, whose form is not followed
                            let at = push(env, vec![Binding::Val(Value::TRUE)]);
                            return self.held(x, &at, depth + 1);
                        }
                        [PathEl::Field(f), ..] if f == field => return Held::Unknown,
                        [PathEl::Field(_), ..] => {}
                        _ => return Held::Unknown,
                    }
                }
                self.held_field(base, env, field, depth + 1)
            }
            _ => match self.follow(e, env) {
                Some((x, xenv)) => self.held_field(x, &xenv, field, depth + 1),
                None => Held::Unknown,
            },
        }
    }
}

/// The refusal of `v` passed to `op`, whose Java takes only a tuple or record, where tier 0
/// cannot tell whether TLC holds it as a function
fn unheld(op: Java, v: &Value) -> Fault {
    Fault::unsupported(format!(
        "{} of {v}, which TLC's Java takes only as a tuple or record, where the interpreter cannot tell whether TLC holds it as a function",
        op.name()
    ))
}

/// A sequence of bytes, as ToCBOR gives one
fn bytes_tuple(bytes: Vec<u8>, budget: Budget<'_>) -> R<Value> {
    Ok(Value::tuple(budget.items_from(
        bytes.len(),
        bytes.into_iter().map(|b| Value::Int(b.into())),
    )?))
}

impl<'p> Machine<'p> {
    /// [`Self::java`], where an operator that reads or acts outside the spec may run: not in
    /// a trace label's arguments, which TLC never evaluates, nor among the entries of a
    /// function built in full, which TLC evaluates only at the entries it applies
    /// `TLCExt!AssertError(err, exp)`: TLC requires `err` to be a string literal at the call
    /// site (rejecting computed strings before evaluating `exp`), and returns `TRUE` iff
    /// evaluating `exp` raises a TLC evaluation/module/assert error whose message equals `err`.
    fn assert_error(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let want = match &args[0] {
            Expr::Lit(Value::Str(s)) => s,
            _ => {
                return Err(Fault::eval(
                    "In computing AssertError, a non-string literal expression was used as the err of an AssertError(err, exp).",
                ));
            }
        };
        match self.eval(&args[1], env, cx) {
            Ok(_) => Ok(Value::FALSE),
            Err(
                Fault::Eval(m)
                | Fault::Sourced(m)
                | Fault::Module(m)
                | Fault::Overflow(m)
                | Fault::Assert(m),
            ) => {
                if m == want.as_str() {
                    return Ok(Value::TRUE);
                }
                // not every error the interpreter raises is worded as TLC's, so one that
                // differs from `want` may still be TLC's `want`, which makes it TRUE
                Err(Fault::unsupported(format!(
                    "TLCExt!AssertError over an error the interpreter words as \"{m}\", \
                     which TLC may word as the expected \"{}\"",
                    want.as_str()
                )))
            }
            Err(u) => Err(u),
        }
    }

    /// `TLCExt!TLCCache(expr, delay)`: dispatches on the SANY lexical level of `expr` as TLC does:
    /// - action/temporal level: evaluates `expr` directly without evaluating `delay` or caching;
    /// - constant level: evaluates `delay` in the caller's full context `cx` and caches across
    ///   states, admitting and charging map growth against the memory gate;
    /// - state level: evaluates `delay` against the current state only (rejecting `x'`), then
    ///   evaluates `expr` twice without caching, matching default BFS TLC (`TLCStateMut.setCached`
    ///   returns `null`, causing `Tool.java` to fall back to `TLCCache(e, d) == e`).
    fn tlc_cache(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        if expr_reaches_cfg_replace(&args[0], env, &self.prog.ops) {
            return Err(Fault::unsupported(
                "TLCExt!TLCCache over an expression referencing a cfg-replaced operator, whose pre-replacement SANY level differs",
            ));
        }
        let expr_lvl = {
            let mut cached = self.tlc_cache_levels.borrow_mut();
            let (levels, weights) =
                cached.get_or_insert_with(|| sany_op_levels_and_weights(&self.prog.ops));
            let mut seen_lets = std::collections::HashSet::new();
            let mut let_memo = HashMap::new();
            let mut hit_cycle = false;
            expr_semantic_level(
                &args[0],
                env,
                &[],
                levels,
                weights,
                &mut [],
                &mut seen_lets,
                &mut let_memo,
                &mut hit_cycle,
            )
        };
        if expr_lvl >= 2 {
            return self.eval(&args[0], env, cx);
        }
        let key_expr = std::ptr::from_ref(&args[0]) as usize;
        if expr_lvl == 0 {
            let closure = self.eval(&args[1], env, cx)?.normalized(self.budget())?;
            let cache_key = (key_expr, closure);
            if let Some(hit) = self.cache.borrow().get(&cache_key) {
                return Ok(hit.clone());
            }
            let val = self.eval(&args[0], env, cx)?;
            let mut cache = self.cache.borrow_mut();
            let next_len = cache.len() + 1;
            admit_hashmap_insert(&mut cache, cache_key, val.clone(), &self.memory, || {
                format!("TLCCache holding {next_len} constant entries")
            })?;
            return Ok(val);
        }
        // State-level: TLC evaluates the closure against the current state only (no next state),
        // then calls `s0.setCached(key, tool.eval(expr, ...))` which returns `null` on default
        // BFS `TLCStateMut`, causing `Tool.java` to fall back and evaluate `expr` a second time.
        let state_cx = Ctx {
            cur: cx.cur,
            next: crate::eval::St::None,
            primed: false,
            enabled: cx.enabled,
        };
        let _closure = self
            .eval(&args[1], env, &state_cx)?
            .normalized(self.budget())?;
        let _first = self.eval(&args[0], env, cx)?;
        self.eval(&args[0], env, cx)
    }

    /// `TLCExt!PickSuccessor(exp)`: mirrors `TLCExt.pickSuccessor`:
    /// - inside `ENABLED`, TLC's `TLCStateFun.fingerPrint()` fails before evaluating `exp`;
    /// - with any unassigned variable in `s1` (when `vars` is non-empty), `TLCStateMut.fingerPrint()`
    ///   fails before evaluating `exp`;
    /// - for a complete successor `s1`, fingerprints `s1` (marking lazy filters listed) and
    ///   returns `TRUE` immediately if already seen; otherwise evaluates `exp` and returns
    ///   `TRUE` if `exp` holds or refuses interactive prompting if `FALSE`.
    fn pick_successor(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        if matches!(cx.cur, crate::eval::St::None) {
            return Err(Fault::eval(
                "PickSuccessor cannot be evaluated outside a state",
            ));
        }
        if cx.enabled {
            return Err(Fault::eval(
                "TLCStateFun.fingerPrint: PickSuccessor cannot fingerprint an ENABLED witness state",
            ));
        }
        let next_vals: Vec<Value> = if self.prog.vars.is_empty() {
            Vec::new()
        } else {
            match cx.next {
                crate::eval::St::Full(s) => s.to_vec(),
                crate::eval::St::Partial(p)
                    if p.len() >= self.prog.vars.len()
                        && p[..self.prog.vars.len()].iter().all(Option::is_some) =>
                {
                    p[..self.prog.vars.len()]
                        .iter()
                        .map(|o| o.clone().expect("checked all Some"))
                        .collect()
                }
                crate::eval::St::None | crate::eval::St::Partial(_) => {
                    return Err(Fault::eval(
                        "PickSuccessor: successor state is not completely specified",
                    ));
                }
            }
        };
        if self.prog.view.is_some() || self.prog.symmetry.is_some() {
            return Err(Fault::unsupported(
                "TLCExt!PickSuccessor with VIEW or SYMMETRY",
            ));
        }
        // TLC calls `s1.fingerPrint()` before checking `theFPSet.contains(...)`, which
        // caches lazy filter enumerations inside `s1` only when PickSuccessor actually runs.
        for v in &next_vals {
            crate::value::fingerprinted(v);
        }
        if self.seen_states.borrow().contains(&next_vals) {
            return Ok(Value::TRUE);
        }
        let guard = self.bool(&args[0], env, cx)?;
        if guard {
            return Ok(Value::TRUE);
        }
        Err(Fault::unsupported(
            "PickSuccessor with a FALSE guard requires interactive successor selection",
        ))
    }

    /// `TLCExt!ToTrace(CE)`: TLC accepts only a native `CounterExample` value (returning `<<>>`
    /// during startup/search when no counterexample exists) and rejects ordinary records. When
    /// the argument evaluates to the empty counterexample shape `[state |-> {}, action |-> {}]`
    /// via an expression whose origin cannot be proven (e.g. `Head(<<CounterExample>>)`), refuse
    /// cleanly instead of falsely accepting or rejecting.
    fn to_trace_arg(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let is_ce = self.resolve(&args[0], env.clone(), 0).is_some_and(
            |(e, _)| matches!(e, Expr::Builtin(Bi::Java(Java::CounterExample), a) if a.is_empty()),
        );
        let ce = self.eval(&args[0], env, cx)?;
        if is_ce {
            return Ok(Value::empty_seq());
        }
        let i = &self.prog.interner;
        let is_empty_ce_shape = if let Value::Rec(fs) = &ce {
            fs.len() == 2
                && i.get("state").is_some_and(|sa| {
                    fs.iter()
                        .any(|(k, v)| *k == sa && matches!(v, Value::Set(xs) if xs.is_empty()))
                })
                && i.get("action").is_some_and(|aa| {
                    fs.iter()
                        .any(|(k, v)| *k == aa && matches!(v, Value::Set(xs) if xs.is_empty()))
                })
        } else {
            false
        };
        if is_empty_ce_shape {
            return Err(Fault::unsupported(
                "ToTrace of a record whose runtime origin (native CounterExample vs ordinary record) is not tracked",
            ));
        }
        Err(Fault::eval(format!(
            "ToTrace: {ce} is not a TLC CounterExample"
        )))
    }

    /// Ensures Randomization draws only run at startup or Init without `-seed`, matching
    /// `Bi::RandomElement`'s soundness contract (seeded or per-state BFS draws depend on TLC's
    /// Java RandomGenerator and predecessor-fingerprint reseeding).
    fn check_randomization_allowed(&self, op: &str) -> R<()> {
        if !matches!(self.stage.get(), Stage::Startup | Stage::Init) || self.prog.seed.is_some() {
            return Err(Fault::unsupported(format!(
                "{op}, which TLC computes from its Java RandomGenerator (seeded or per-state)"
            )));
        }
        Ok(())
    }

    /// `Randomization!RandomSubset(k, S)`: draws `k` elements of finite set `S` without
    /// replacement (or all of `S` if `k >= Cardinality(S)`), sampling lazily over intervals,
    /// Cartesian products, function sets, record sets, and power sets without enumerating them.
    fn random_subset(&self, k: &Value, s: &Value) -> R<Value> {
        self.check_randomization_allowed("Randomization!RandomSubset")?;
        let Value::Int(k) = k else {
            return Err(Fault::eval(format!(
                "RandomSubset of {k}, which is no integer"
            )));
        };
        if *k < 0 {
            return Err(Fault::eval(format!(
                "Attempted to apply the operator overridden by the Java method\n\
                 public static tlc2.value.impl.Value tlc2.module.Randomization.RandomSubset(tlc2.value.impl.Value,tlc2.value.impl.Value),\n\
                 but it produced the following error:\n\
                 {k}"
            )));
        }
        let budget = self.budget();
        let k_usize = *k as usize;
        if let Some(sampled) = self.lazy_random_subset(k_usize, s, budget)? {
            return Ok(sampled);
        }
        let mut xs: Vec<Value> = s.members(budget)?.iter().cloned().collect();
        let take = k_usize.min(xs.len());
        for i in 0..take {
            budget.tick()?;
            let j = i + self.draw_below((xs.len() - i) as u64) as usize;
            xs.swap(i, j);
        }
        xs.truncate(take);
        Value::set(xs, budget, false)
    }

    /// Lazy exact uniform sampling without replacement of `k` elements from `s`, returning
    /// `Ok(None)` when `s` should fall back to concrete enumeration.
    fn lazy_random_subset(&self, k: usize, s: &Value, budget: Budget<'_>) -> R<Option<Value>> {
        let Value::Lazy(l) = s else {
            return Ok(None);
        };
        if !matches!(
            **l,
            crate::value::Lazy::Interval(..)
                | crate::value::Lazy::Product(_)
                | crate::value::Lazy::FunSet(..)
                | crate::value::Lazy::RecSet(_)
                | crate::value::Lazy::Subset(_)
        ) {
            return Ok(None);
        }
        let Some(card) = lazy_card_u128(s, budget)? else {
            return Ok(None);
        };
        if k == 0 {
            return Value::set(Vec::new(), budget, false).map(Some);
        }
        match card {
            LazyCard::Exact(0) => Value::set(Vec::new(), budget, false).map(Some),
            LazyCard::Exact(n) => {
                let take = (k as u128).min(n);
                if take > u128::from(self.prog.max_set_size) {
                    return Err(Fault::eval(format!(
                        "Attempted to construct a set with too many elements (>{}).",
                        self.prog.max_set_size
                    )));
                }
                let take = take as usize;
                // Floyd's algorithm: exact uniform sample of `take` distinct indices in `0..n`.
                let mut chosen = std::collections::HashSet::with_capacity(take);
                for j in (n - take as u128)..n {
                    budget.tick()?;
                    let t = self.draw_below_u128(j + 1);
                    if !chosen.insert(t) {
                        chosen.insert(j);
                    }
                }
                let mut out = Vec::with_capacity(take);
                for idx in chosen {
                    budget.tick()?;
                    budget.push(&mut out, unrank_value(s, idx, budget)?)?;
                }
                Value::set(out, budget, false).map(Some)
            }
            LazyCard::Huge => {
                if (k as u64) > self.prog.max_set_size {
                    return Err(Fault::eval(format!(
                        "Attempted to construct a set with too many elements (>{}).",
                        self.prog.max_set_size
                    )));
                }
                // |S| > 2^128, so independent uniform draws collide with negligible probability.
                let mut out: Vec<Value> = Vec::with_capacity(k);
                while out.len() < k {
                    budget.tick()?;
                    let v = self.draw_lazy_one(s, budget)?;
                    let mut dup = false;
                    for existing in &out {
                        if crate::value::eq(existing, &v, budget)? {
                            dup = true;
                            break;
                        }
                    }
                    if !dup {
                        budget.push(&mut out, v)?;
                    }
                }
                Value::set(out, budget, false).map(Some)
            }
        }
    }

    /// Draws one element uniformly at random from finite lazy set `s`.
    fn draw_lazy_one(&self, s: &Value, budget: Budget<'_>) -> R<Value> {
        match s {
            Value::Set(xs) => {
                if xs.is_empty() {
                    return Err(Fault::eval("RandomSubset of an empty set"));
                }
                Ok(xs[self.draw_below(xs.len() as u64) as usize].clone())
            }
            Value::Lazy(l) => match &**l {
                crate::value::Lazy::Interval(lo, hi) if hi >= lo => {
                    let span = (*hi as i128 - *lo as i128 + 1) as u128;
                    let off = self.draw_below_u128(span);
                    Ok(Value::Int((*lo as i128 + off as i128) as i64))
                }
                crate::value::Lazy::Product(ss) => {
                    let mut elems = Vec::with_capacity(ss.len());
                    for comp in ss {
                        budget.tick()?;
                        elems.push(self.draw_lazy_one(comp, budget)?);
                    }
                    Ok(Value::tuple(budget.items(elems)?))
                }
                crate::value::Lazy::FunSet(dom, rng) => {
                    let keys = dom.members(budget)?;
                    if keys.is_empty() {
                        return Ok(Value::empty_seq());
                    }
                    let mut pairs = Vec::with_capacity(keys.len());
                    for k in keys.iter() {
                        budget.tick()?;
                        pairs.push((k.clone(), self.draw_lazy_one(rng, budget)?));
                    }
                    let dom_form = if matches!(
                        dom,
                        Value::Lazy(dl) if matches!(**dl, crate::value::Lazy::Interval(..))
                    ) {
                        crate::value::Dom::Interval
                    } else {
                        crate::value::Dom::Listed
                    };
                    Value::fun(pairs, dom_form, budget)
                }
                crate::value::Lazy::RecSet(fs) => {
                    let mut pairs = Vec::with_capacity(fs.len());
                    for (name, set) in fs {
                        budget.tick()?;
                        pairs.push((name.clone(), self.draw_lazy_one(set, budget)?));
                    }
                    Value::rec(pairs, budget)
                }
                crate::value::Lazy::Subset(inner) => {
                    let elems = inner.members(budget)?;
                    let mut out = Vec::new();
                    for x in elems.iter() {
                        budget.tick()?;
                        if self.draw_u64() >> 63 == 1 {
                            out.push(x.clone());
                        }
                    }
                    Value::set(out, budget, false)
                }
                _ => {
                    let xs = s.members(budget)?;
                    if xs.is_empty() {
                        return Err(Fault::eval("RandomSubset of an empty set"));
                    }
                    Ok(xs[self.draw_below(xs.len() as u64) as usize].clone())
                }
            },
            _ => Err(Fault::eval(format!(
                "RandomSubset of {s}, which is not a set"
            ))),
        }
    }

    /// `Randomization!RandomSetOfSubsets(k, n, S)`: draws `k` subsets of `S`, each including
    /// every element independently with probability `n / Cardinality(S)`.
    fn random_set_of_subsets(&self, op: &str, k: &Value, n: &Value, s: &Value) -> R<Value> {
        self.check_randomization_allowed(&format!("Randomization!{op}"))?;
        let (Value::Int(k), Value::Int(n)) = (k, n) else {
            return Err(Fault::eval(format!(
                "{op} of {k} and {n}, which are not integers"
            )));
        };
        if *k < 0 || *n < 0 {
            return Err(Fault::eval(format!(
                "{op} of {k} and {n}, which are not natural"
            )));
        }
        let budget = self.budget();
        let xs = s.members(budget)?;
        if xs.len() < 63 && (*k as u128) > (1u128 << xs.len()) {
            return Err(Fault::eval(format!(
                "{op} of {k} picks from the {} subsets of {s}",
                1u128 << xs.len()
            )));
        }
        if (*n as usize) > xs.len() {
            return Err(Fault::eval(format!(
                "{op} of {n} out of {} elements",
                xs.len()
            )));
        }
        let mut out = Vec::with_capacity((*k as usize).min(1024));
        let len = xs.len() as u64;
        for _ in 0..*k {
            budget.tick()?;
            let mut sub = Vec::new();
            for x in xs.iter() {
                if len > 0 && self.draw_below(len) < (*n as u64) {
                    sub.push(x.clone());
                }
            }
            budget.push(&mut out, Value::set(sub, budget, false)?)?;
        }
        Value::set(out, budget, false)
    }

    /// `Randomization!RandomSubsetSet(k, p, S)`: draws `k` subsets of `S`, each including
    /// every element independently with probability `p` (a string double in `[0, 1]`).
    fn random_subset_set(&self, k: &Value, p: &Value, s: &Value) -> R<Value> {
        self.check_randomization_allowed("Randomization!RandomSubsetSet")?;
        let Value::Int(k) = k else {
            return Err(Fault::eval(format!(
                "RandomSubsetSet of {k}, which is no integer"
            )));
        };
        if *k < 0 {
            return Err(Fault::eval(format!("RandomSubsetSet of {k} subsets")));
        }
        let Value::Str(ps) = p else {
            return Err(Fault::eval(format!(
                "RandomSubsetSet probability {p} is not a string"
            )));
        };
        let prob: f64 = ps.as_str().trim().parse().map_err(|_| {
            Fault::eval(format!(
                "RandomSubsetSet probability \"{}\" is not a number",
                ps.as_str()
            ))
        })?;
        if !(0.0..=1.0).contains(&prob) {
            return Err(Fault::eval(format!(
                "RandomSubsetSet probability {prob} is outside [0, 1]"
            )));
        }
        let budget = self.budget();
        let xs = s.members(budget)?;
        let mut out = Vec::with_capacity((*k as usize).min(1024));
        for _ in 0..*k {
            budget.tick()?;
            let mut sub = Vec::new();
            for x in xs.iter() {
                if self.draw_f64() < prob {
                    sub.push(x.clone());
                }
            }
            budget.push(&mut out, Value::set(sub, budget, false)?)?;
        }
        Value::set(out, budget, false)
    }

    /// The greatest common divisor helper is below; keep `Machine::java_gated` clean.
    pub(crate) fn java_gated(
        &self,
        op: Java,
        args: &'p [Expr],
        env: &Env<'p>,
        cx: &Ctx,
        taken: Taken,
    ) -> R<Value> {
        if op.reach() != Reach::Pure {
            match self.effects.get() {
                Effects::Run => {}
                Effects::Label => {
                    return Err(Fault::eval("a trace label's argument with an effect"));
                }
                Effects::Deferred(at) => {
                    return Err(Fault::unsupported(format!(
                        "{} in {}",
                        op.name(),
                        at.site()
                    )));
                }
            }
        }
        self.java(op, args, env, cx, taken)
    }
}

/// Inserts `(key, val)` into `map`, admitting worst-case hashbrown bucket-table resize growth
/// through `memory` before calling fallible `try_reserve(1)`, and recording actual growth.
fn admit_hashmap_insert<K, V>(
    map: &mut HashMap<K, V>,
    key: K,
    val: V,
    memory: &crate::memory::Gate,
    what: impl FnOnce() -> String,
) -> R<()>
where
    K: Eq + std::hash::Hash,
{
    let old_cap = map.capacity();
    let entry_bytes = std::mem::size_of::<(K, V)>() + 8;
    if map.len() >= old_cap {
        // hashbrown capacities follow `2^k - 1` (0, 3, 7, 15, ...), so growing past `old_cap`
        // adds `old_cap + 1` slots (at least 4 from empty).
        let worst_delta = old_cap.saturating_add(1).max(4);
        let delta = worst_delta.saturating_mul(entry_bytes) as u64;
        memory.admit(delta, what)?;
    }
    map.try_reserve(1)
        .map_err(|_| Fault::unsupported("TLCCache allocation failed"))?;
    let new_cap = map.capacity();
    if new_cap > old_cap {
        let actual_delta = (new_cap - old_cap).saturating_mul(entry_bytes) as u64;
        memory.record_growth(actual_delta);
    }
    map.insert(key, val);
    Ok(())
}

/// Whether `e` transitively references any global or local LET operator whose body resolved
/// a cfg replacement/override (so TLC's pre-replacement SANY level can differ).
fn expr_reaches_cfg_replace<'p>(e: &'p Expr, env: &Env<'p>, ops: &[crate::ir::OpDef]) -> bool {
    let any_op = ops.iter().any(|op| op.uses_cfg_replace);
    if !any_op && env.is_none() {
        return false;
    }
    let mut op_hit: Vec<bool> = ops.iter().map(|op| op.uses_cfg_replace).collect();
    if any_op {
        loop {
            let mut changed = false;
            for (i, op) in ops.iter().enumerate() {
                if !op_hit[i] && expr_mentions_op(&op.body, &op_hit) {
                    op_hit[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }
    let mut seen_lets = std::collections::HashSet::new();
    let mut memo = HashMap::new();
    let mut hit_cycle = false;
    expr_mentions_op_with_env(
        e,
        env,
        0,
        &op_hit,
        &mut seen_lets,
        &mut memo,
        &mut hit_cycle,
    )
}

fn expr_mentions_op(e: &Expr, op_hit: &[bool]) -> bool {
    match e {
        Expr::Call(id, args) => {
            op_hit[*id as usize] || args.iter().any(|a| expr_mentions_op(a, op_hit))
        }
        Expr::OpRef(id) => op_hit[*id as usize],
        _ => {
            let mut hit = false;
            e.each_child(&mut |c| {
                if !hit && expr_mentions_op(c, op_hit) {
                    hit = true;
                }
            });
            hit
        }
    }
}

fn expr_mentions_op_with_env<'p>(
    e: &'p Expr,
    env: &Env<'p>,
    inner: u32,
    op_hit: &[bool],
    seen_lets: &mut std::collections::HashSet<*const crate::ir::LetDef>,
    memo: &mut HashMap<(*const crate::ir::LetDef, usize), bool>,
    hit_cycle: &mut bool,
) -> bool {
    match e {
        Expr::Call(id, args) => {
            op_hit[*id as usize]
                || args.iter().any(|a| {
                    expr_mentions_op_with_env(a, env, inner, op_hit, seen_lets, memo, hit_cycle)
                })
        }
        Expr::OpRef(id) => op_hit[*id as usize],
        Expr::Local(s) | Expr::CallLocal(s, _) => {
            let mut hit = false;
            if s.depth >= inner {
                let outer = crate::ir::Slot {
                    depth: s.depth - inner,
                    idx: s.idx,
                };
                let (b, frame) = lookup(env, outer);
                if let Binding::Let(d, ..) = b {
                    if d.uses_cfg_replace {
                        hit = true;
                    } else {
                        let ptr = std::ptr::from_ref(*d);
                        let key = (ptr, std::rc::Rc::as_ptr(frame) as usize);
                        if let Some(&cached) = memo.get(&key) {
                            hit = cached;
                        } else if seen_lets.insert(ptr) {
                            let ps = u32::from(!d.params.is_empty());
                            let mut local_cycle = false;
                            hit = expr_mentions_op_with_env(
                                &d.body,
                                &Some(frame.clone()),
                                ps,
                                op_hit,
                                seen_lets,
                                memo,
                                &mut local_cycle,
                            );
                            seen_lets.remove(&ptr);
                            if local_cycle {
                                *hit_cycle = true;
                            } else {
                                memo.insert(key, hit);
                            }
                        } else {
                            *hit_cycle = true;
                        }
                    }
                }
            }
            if !hit && let Expr::CallLocal(_, args) = e {
                hit = args.iter().any(|a| {
                    expr_mentions_op_with_env(a, env, inner, op_hit, seen_lets, memo, hit_cycle)
                });
            }
            hit
        }
        Expr::Let(g, body) => {
            g.defs.iter().any(|d| {
                d.uses_cfg_replace
                    || expr_mentions_op_with_env(
                        &d.body,
                        env,
                        inner + 1 + u32::from(!d.params.is_empty()),
                        op_hit,
                        seen_lets,
                        memo,
                        hit_cycle,
                    )
            }) || expr_mentions_op_with_env(
                body,
                env,
                inner + 1,
                op_hit,
                seen_lets,
                memo,
                hit_cycle,
            )
        }
        Expr::Lambda(lam) => expr_mentions_op_with_env(
            &lam.body,
            env,
            inner + 1,
            op_hit,
            seen_lets,
            memo,
            hit_cycle,
        ),
        Expr::Quant(_, bs, body) | Expr::FuncCons(bs, body) | Expr::SetMap(body, bs) => {
            bs.iter().any(|b| {
                expr_mentions_op_with_env(&b.set, env, inner, op_hit, seen_lets, memo, hit_cycle)
            }) || expr_mentions_op_with_env(
                body,
                env,
                inner + bs.len() as u32,
                op_hit,
                seen_lets,
                memo,
                hit_cycle,
            )
        }
        Expr::Choose(b, body) | Expr::SetFilter(b, body) => {
            expr_mentions_op_with_env(&b.set, env, inner, op_hit, seen_lets, memo, hit_cycle)
                || expr_mentions_op_with_env(
                    body,
                    env,
                    inner + 1,
                    op_hit,
                    seen_lets,
                    memo,
                    hit_cycle,
                )
        }
        Expr::Except(g, ups) => {
            expr_mentions_op_with_env(g, env, inner, op_hit, seen_lets, memo, hit_cycle)
                || ups.iter().any(|(path, x)| {
                    path.iter().any(|el| match el {
                        PathEl::Idx(ix) => ix.iter().any(|i| {
                            expr_mentions_op_with_env(
                                i, env, inner, op_hit, seen_lets, memo, hit_cycle,
                            )
                        }),
                        PathEl::Field(_) => false,
                    }) || expr_mentions_op_with_env(
                        x,
                        env,
                        inner + 1,
                        op_hit,
                        seen_lets,
                        memo,
                        hit_cycle,
                    )
                })
        }
        _ => {
            let mut hit = false;
            e.each_child(&mut |c| {
                if !hit
                    && expr_mentions_op_with_env(c, env, inner, op_hit, seen_lets, memo, hit_cycle)
                {
                    hit = true;
                }
            });
            hit
        }
    }
}

/// Memoized result of analyzing one `LetDef` in a fixed lexical environment:
/// `(body_level, param_weights, referenced_outer_track_bits)` so exponential DAG chains of
/// `LET` definitions are analyzed in linear O(AST) time.
type LetMemoEntry = (u8, Option<Vec<bool>>, Vec<(usize, Vec<bool>)>);
type LetMemo = HashMap<(*const crate::ir::LetDef, usize), LetMemoEntry>;

/// Computes SANY lexical operator levels and per-parameter level weights (ignoring unused `LET`
/// definitions and zero-weight formal parameters such as `Ignore(a) == 0`), matching TLC's
/// `expr.getLevel()`.
fn sany_op_levels_and_weights(ops: &[crate::ir::OpDef]) -> (Vec<u8>, Vec<Vec<bool>>) {
    let mut levels: Vec<u8> = ops.iter().map(|op| op.least_level).collect();
    let mut weights: Vec<Vec<bool>> = ops.iter().map(|op| vec![false; op.params.len()]).collect();
    let mut seen_lets = std::collections::HashSet::new();
    let mut let_memo: LetMemo = HashMap::new();
    loop {
        let mut changed = false;
        for (i, op) in ops.iter().enumerate() {
            let locals: &[Option<&[crate::ir::LetDef]>] =
                if op.params.is_empty() { &[] } else { &[None] };
            let mut used = vec![false; op.params.len()];
            seen_lets.clear();
            let_memo.clear();
            let mut hit_cycle = false;
            let l = if op.params.is_empty() {
                expr_semantic_level(
                    &op.body,
                    &None,
                    locals,
                    &levels,
                    &weights,
                    &mut [],
                    &mut seen_lets,
                    &mut let_memo,
                    &mut hit_cycle,
                )
            } else {
                let mut tr = [(0usize, used.as_mut_slice())];
                expr_semantic_level(
                    &op.body,
                    &None,
                    locals,
                    &levels,
                    &weights,
                    &mut tr,
                    &mut seen_lets,
                    &mut let_memo,
                    &mut hit_cycle,
                )
            };
            if l > levels[i] {
                levels[i] = l;
                changed = true;
            }
            for (w, u) in weights[i].iter_mut().zip(used) {
                if u && !*w {
                    *w = true;
                    changed = true;
                }
            }
        }
        if !changed {
            return (levels, weights);
        }
    }
}

/// SANY lexical level of an IR expression (0 = constant, 1 = state, 2 = action, 3 = temporal).
/// Formal operator/value parameters and bound variables have lexical level 0; local `LET`
/// definitions inherit the lexical level of their bodies (and unused `LET` definitions and
/// zero-weight operator arguments do not raise the level). Cycle-safe via `seen_lets` and
/// linear on DAGs via `let_memo`.
#[allow(clippy::too_many_arguments)]
fn expr_semantic_level<'p>(
    e: &'p Expr,
    env: &Env<'p>,
    local_frames: &[Option<&'p [crate::ir::LetDef]>],
    op_levels: &[u8],
    op_weights: &[Vec<bool>],
    tracks: &mut [(usize, &mut [bool])],
    seen_lets: &mut std::collections::HashSet<*const crate::ir::LetDef>,
    let_memo: &mut LetMemo,
    hit_cycle: &mut bool,
) -> u8 {
    let resolve_let_def = |s: crate::ir::Slot,
                           trs: &mut [(usize, &mut [bool])],
                           seen: &mut std::collections::HashSet<*const crate::ir::LetDef>,
                           memo: &mut LetMemo,
                           cycled: &mut bool|
     -> (u8, Option<Vec<bool>>) {
        let depth = s.depth as usize;
        if depth < local_frames.len() {
            let frame_idx = local_frames.len() - 1 - depth;
            return match local_frames[frame_idx] {
                None => {
                    for (ti, bits) in trs.iter_mut() {
                        if frame_idx == *ti
                            && let Some(slot) = bits.get_mut(s.idx as usize)
                        {
                            *slot = true;
                        }
                    }
                    (0, None)
                }
                Some(defs) => {
                    let Some(d) = defs.get(s.idx as usize) else {
                        return (0, None);
                    };
                    let ptr = std::ptr::from_ref(d);
                    let env_key = env.as_ref().map_or(0, |r| std::rc::Rc::as_ptr(r) as usize);
                    if let Some((lvl, pw, outer_bits)) = memo.get(&(ptr, env_key)) {
                        for (ti, cached_bits) in outer_bits {
                            if let Some((_, dst)) = trs.iter_mut().find(|(k, _)| k == ti) {
                                for (a, &b) in dst.iter_mut().zip(cached_bits) {
                                    *a |= b;
                                }
                            }
                        }
                        return (*lvl, pw.clone());
                    }
                    if !seen.insert(ptr) {
                        *cycled = true;
                        return (0, None);
                    }
                    // Only tracks for frames still in scope (`*ti <= frame_idx`) survive frame
                    // truncation; tracks for sibling/inner frames (`*ti > frame_idx`) are dropped
                    // so sibling LET parameter frames never alias one another.
                    let mut outer_bufs: Vec<(usize, Vec<bool>)> = trs
                        .iter()
                        .filter(|(ti, _)| *ti <= frame_idx)
                        .map(|(ti, b)| (*ti, vec![false; b.len()]))
                        .collect();
                    let mut prefix = local_frames[..=frame_idx].to_vec();
                    let mut local_cycle = false;
                    let (l, pw) = if d.params.is_empty() {
                        let mut next_trs: Vec<(usize, &mut [bool])> = outer_bufs
                            .iter_mut()
                            .map(|(ti, b)| (*ti, b.as_mut_slice()))
                            .collect();
                        let l = expr_semantic_level(
                            &d.body,
                            env,
                            &prefix,
                            op_levels,
                            op_weights,
                            &mut next_trs,
                            seen,
                            memo,
                            &mut local_cycle,
                        );
                        (l, None)
                    } else {
                        let param_frame = prefix.len();
                        prefix.push(None);
                        let mut d_used = vec![false; d.params.len()];
                        let mut next_trs: Vec<(usize, &mut [bool])> =
                            Vec::with_capacity(outer_bufs.len() + 1);
                        for (ti, b) in outer_bufs.iter_mut() {
                            next_trs.push((*ti, b.as_mut_slice()));
                        }
                        next_trs.push((param_frame, d_used.as_mut_slice()));
                        let l = expr_semantic_level(
                            &d.body,
                            env,
                            &prefix,
                            op_levels,
                            op_weights,
                            &mut next_trs,
                            seen,
                            memo,
                            &mut local_cycle,
                        );
                        (l, Some(d_used))
                    };
                    seen.remove(&ptr);
                    for (ti, local_bits) in &outer_bufs {
                        if let Some((_, dst)) = trs.iter_mut().find(|(k, _)| k == ti) {
                            for (a, &b) in dst.iter_mut().zip(local_bits) {
                                *a |= b;
                            }
                        }
                    }
                    if local_cycle {
                        *cycled = true;
                    } else {
                        memo.insert((ptr, env_key), (l, pw.clone(), outer_bufs));
                    }
                    (l, pw)
                }
            };
        }
        let outer = crate::ir::Slot {
            depth: (depth - local_frames.len()) as u32,
            idx: s.idx,
        };
        let (b, frame) = lookup(env, outer);
        match b {
            // SANY assigns formal value and higher-order operator parameters lexical level 0
            // (constant), regardless of the caller's actual argument.
            Binding::Val(_) | Binding::Thunk(..) | Binding::Arg(..) | Binding::Op(..) => (0, None),
            Binding::Let(d, ..) => {
                let ptr = std::ptr::from_ref(*d);
                let env_key = std::rc::Rc::as_ptr(frame) as usize;
                if let Some((lvl, pw, _)) = memo.get(&(ptr, env_key)) {
                    return (*lvl, pw.clone());
                }
                if !seen.insert(ptr) {
                    *cycled = true;
                    return (0, None);
                }
                let mut local_cycle = false;
                let (l, pw) = if d.params.is_empty() {
                    let l = expr_semantic_level(
                        &d.body,
                        &Some(frame.clone()),
                        &[],
                        op_levels,
                        op_weights,
                        &mut [],
                        seen,
                        memo,
                        &mut local_cycle,
                    );
                    (l, None)
                } else {
                    let mut d_used = vec![false; d.params.len()];
                    let mut tr = [(0usize, d_used.as_mut_slice())];
                    let l = expr_semantic_level(
                        &d.body,
                        &Some(frame.clone()),
                        &[None],
                        op_levels,
                        op_weights,
                        &mut tr,
                        seen,
                        memo,
                        &mut local_cycle,
                    );
                    (l, Some(d_used))
                };
                seen.remove(&ptr);
                if local_cycle {
                    *cycled = true;
                } else {
                    memo.insert((ptr, env_key), (l, pw.clone(), Vec::new()));
                }
                (l, pw)
            }
        }
    };
    let with_local = |extra: Option<&'p [crate::ir::LetDef]>, count: usize| {
        let mut next = Vec::with_capacity(local_frames.len() + count);
        next.extend_from_slice(local_frames);
        for _ in 0..count {
            next.push(extra);
        }
        next
    };
    match e {
        Expr::Var(_) | Expr::Fresh(_) | Expr::Enabled(_) => 1,
        Expr::Builtin(Bi::Java(j), _) if j.reach() == Reach::Runs => 1,
        Expr::Primed(_)
        | Expr::Prime(_)
        | Expr::Unchanged(_)
        | Expr::SquareAct(..)
        | Expr::AngleAct(..) => 2,
        Expr::Temporal(..) => 3,
        Expr::Local(s) => resolve_let_def(*s, tracks, seen_lets, let_memo, hit_cycle).0,
        Expr::CallLocal(s, args) => {
            let (mut l, param_weights) =
                resolve_let_def(*s, tracks, seen_lets, let_memo, hit_cycle);
            for (idx, a) in args.iter().enumerate() {
                if param_weights
                    .as_ref()
                    .is_none_or(|w| w.get(idx).copied().unwrap_or(true))
                {
                    l = l.max(expr_semantic_level(
                        a,
                        env,
                        local_frames,
                        op_levels,
                        op_weights,
                        tracks,
                        seen_lets,
                        let_memo,
                        hit_cycle,
                    ));
                }
            }
            l
        }
        Expr::Call(id, args) => {
            let mut l = op_levels[*id as usize];
            let w = &op_weights[*id as usize];
            for (idx, a) in args.iter().enumerate() {
                if w.get(idx).copied().unwrap_or(true) {
                    l = l.max(expr_semantic_level(
                        a,
                        env,
                        local_frames,
                        op_levels,
                        op_weights,
                        tracks,
                        seen_lets,
                        let_memo,
                        hit_cycle,
                    ));
                }
            }
            l
        }
        Expr::OpRef(id) => op_levels[*id as usize],
        // SANY defines a LET's level solely by its body while resolving referenced LET defs.
        Expr::Let(g, body) => {
            let next = with_local(Some(&g.defs), 1);
            expr_semantic_level(
                body, env, &next, op_levels, op_weights, tracks, seen_lets, let_memo, hit_cycle,
            )
        }
        Expr::Lambda(lam) => {
            let next = with_local(None, 1);
            expr_semantic_level(
                &lam.body, env, &next, op_levels, op_weights, tracks, seen_lets, let_memo,
                hit_cycle,
            )
        }
        Expr::Quant(_, bs, body) | Expr::FuncCons(bs, body) | Expr::SetMap(body, bs) => {
            let next = with_local(None, bs.len());
            let mut l = expr_semantic_level(
                body, env, &next, op_levels, op_weights, tracks, seen_lets, let_memo, hit_cycle,
            );
            for b in bs {
                l = l.max(expr_semantic_level(
                    &b.set,
                    env,
                    local_frames,
                    op_levels,
                    op_weights,
                    tracks,
                    seen_lets,
                    let_memo,
                    hit_cycle,
                ));
            }
            l
        }
        Expr::Choose(b, body) | Expr::SetFilter(b, body) => {
            let next = with_local(None, 1);
            let l1 = expr_semantic_level(
                &b.set,
                env,
                local_frames,
                op_levels,
                op_weights,
                tracks,
                seen_lets,
                let_memo,
                hit_cycle,
            );
            let l2 = expr_semantic_level(
                body, env, &next, op_levels, op_weights, tracks, seen_lets, let_memo, hit_cycle,
            );
            l1.max(l2)
        }
        Expr::Except(g, ups) => {
            let mut l = expr_semantic_level(
                g,
                env,
                local_frames,
                op_levels,
                op_weights,
                tracks,
                seen_lets,
                let_memo,
                hit_cycle,
            );
            let next = with_local(None, 1);
            for (path, x) in ups {
                for el in path {
                    if let PathEl::Idx(ix) = el {
                        for i in ix {
                            l = l.max(expr_semantic_level(
                                i,
                                env,
                                local_frames,
                                op_levels,
                                op_weights,
                                tracks,
                                seen_lets,
                                let_memo,
                                hit_cycle,
                            ));
                        }
                    }
                }
                l = l.max(expr_semantic_level(
                    x, env, &next, op_levels, op_weights, tracks, seen_lets, let_memo, hit_cycle,
                ));
            }
            l
        }
        _ => {
            let mut l = 0;
            e.each_child(&mut |c| {
                l = l.max(expr_semantic_level(
                    c,
                    env,
                    local_frames,
                    op_levels,
                    op_weights,
                    tracks,
                    seen_lets,
                    let_memo,
                    hit_cycle,
                ));
            });
            l
        }
    }
}

/// `Bags!IsABag(v)`: `TRUE` iff `v` is a function (sequence, record, or general function)
/// whose every image value is a positive integer (`n > 0`), and `FALSE` for any other value.
fn is_a_bag(v: &Value) -> bool {
    let pos_int = |x: &Value| matches!(x, Value::Int(n) if *n > 0);
    match v {
        Value::Seq(xs, _) => xs.iter().all(pos_int),
        Value::Rec(fs) => fs.iter().all(|(_, x)| pos_int(x)),
        Value::Fun(kv, _) => kv.iter().all(|(_, x)| pos_int(x)),
        _ => false,
    }
}

/// `Functions!IsInjective(v)` as TLC's Java computes it: whether no two of the values of the
/// function, tuple or record `v`, or of the sets a set of records `[a : S, ...]` gives its
/// fields, are equal. TLC fails on any other value, and on two values it cannot compare,
/// which it meets in an order that depends on how it holds `v`; the interpreter refuses both
/// rather than word TLC's error
fn is_injective(v: &Value, budget: Budget<'_>) -> R<bool> {
    let values: Vec<&Value> = match v {
        Value::Seq(xs, _) => xs.iter().collect(),
        Value::Rec(fs) => fs.iter().map(|(_, x)| x).collect(),
        Value::Fun(kv, _) => kv.iter().map(|(_, x)| x).collect(),
        Value::Lazy(l) => match &**l {
            Lazy::RecSet(fs) => fs.iter().map(|(_, s)| s).collect(),
            _ => {
                return Err(Fault::unsupported(format!(
                    "Functions!IsInjective of the set {v}, which TLC's Java fails on"
                )));
            }
        },
        _ => {
            return Err(Fault::unsupported(format!(
                "Functions!IsInjective of {v}, which is not a function and which TLC's Java fails on"
            )));
        }
    };
    // every pair is compared, even past a duplicate: TLC's Java visits the values in its own
    // order, so an incomparable pair anywhere may fail there before any duplicate is found
    let mut injective = true;
    for (i, a) in values.iter().enumerate() {
        for b in &values[i + 1..] {
            match crate::value::eq(a, b, budget) {
                Ok(true) => injective = false,
                Ok(false) => {}
                Err(Fault::Eval(m)) => {
                    return Err(Fault::unsupported(format!(
                        "Functions!IsInjective over values TLC's Java may compare in another order: {m}"
                    )));
                }
                Err(e) => return Err(e),
            }
        }
    }
    Ok(injective)
}

/// Exact finite cardinality of a lazy set for `RandomSubset` unranking.
#[derive(Clone, Copy, Debug)]
enum LazyCard {
    Exact(u128),
    Huge,
}

fn lazy_card_u128(s: &Value, budget: Budget<'_>) -> R<Option<LazyCard>> {
    match s {
        Value::Set(xs) => Ok(Some(LazyCard::Exact(xs.len() as u128))),
        Value::Lazy(l) => match &**l {
            crate::value::Lazy::Interval(lo, hi) => {
                if hi < lo {
                    Ok(Some(LazyCard::Exact(0)))
                } else {
                    Ok(Some(LazyCard::Exact(
                        (*hi as i128 - *lo as i128 + 1) as u128,
                    )))
                }
            }
            crate::value::Lazy::Product(ss) => {
                let mut prod: u128 = 1;
                let mut huge = false;
                let mut unknown = false;
                for comp in ss {
                    budget.tick()?;
                    match lazy_card_u128(comp, budget)? {
                        Some(LazyCard::Exact(0)) => return Ok(Some(LazyCard::Exact(0))),
                        None => unknown = true,
                        Some(LazyCard::Exact(c)) => match prod.checked_mul(c) {
                            Some(p) => prod = p,
                            None => huge = true,
                        },
                        Some(LazyCard::Huge) => huge = true,
                    }
                }
                if unknown {
                    return Ok(None);
                }
                Ok(Some(if huge {
                    LazyCard::Huge
                } else {
                    LazyCard::Exact(prod)
                }))
            }
            crate::value::Lazy::FunSet(dom, rng) => {
                let rng_card = lazy_card_u128(rng, budget)?;
                if matches!(rng_card, Some(LazyCard::Exact(0))) {
                    match lazy_card_u128(dom, budget)? {
                        Some(LazyCard::Exact(0)) => return Ok(Some(LazyCard::Exact(1))),
                        Some(_) => return Ok(Some(LazyCard::Exact(0))),
                        None => {
                            let nonempty = matches!(
                                dom,
                                Value::Lazy(dl)
                                    if matches!(
                                        **dl,
                                        crate::value::Lazy::Nat
                                            | crate::value::Lazy::Int
                                            | crate::value::Lazy::Strings
                                            | crate::value::Lazy::Seq(_)
                                            | crate::value::Lazy::Subset(_)
                                    )
                            );
                            return Ok(nonempty.then_some(LazyCard::Exact(0)));
                        }
                    }
                }
                let d_card = match lazy_card_u128(dom, budget)? {
                    None => return Ok(None),
                    Some(LazyCard::Exact(0)) => return Ok(Some(LazyCard::Exact(1))),
                    Some(LazyCard::Exact(d)) => d,
                    Some(LazyCard::Huge) => {
                        return match rng_card {
                            None => Ok(None),
                            Some(LazyCard::Exact(0)) => Ok(Some(LazyCard::Exact(0))),
                            Some(LazyCard::Exact(1)) => Ok(Some(LazyCard::Exact(1))),
                            Some(_) => Ok(Some(LazyCard::Huge)),
                        };
                    }
                };
                match rng_card {
                    None => Ok(None),
                    Some(LazyCard::Exact(0)) => Ok(Some(LazyCard::Exact(0))),
                    Some(LazyCard::Exact(1)) => Ok(Some(LazyCard::Exact(1))),
                    Some(LazyCard::Huge) => Ok(Some(LazyCard::Huge)),
                    Some(LazyCard::Exact(r)) => {
                        if let Ok(exp) = u32::try_from(d_card)
                            && let Some(p) = r.checked_pow(exp)
                        {
                            Ok(Some(LazyCard::Exact(p)))
                        } else {
                            Ok(Some(LazyCard::Huge))
                        }
                    }
                }
            }
            crate::value::Lazy::RecSet(fs) => {
                let mut prod: u128 = 1;
                let mut huge = false;
                let mut unknown = false;
                for (_, set) in fs {
                    budget.tick()?;
                    match lazy_card_u128(set, budget)? {
                        Some(LazyCard::Exact(0)) => return Ok(Some(LazyCard::Exact(0))),
                        None => unknown = true,
                        Some(LazyCard::Exact(c)) => match prod.checked_mul(c) {
                            Some(p) => prod = p,
                            None => huge = true,
                        },
                        Some(LazyCard::Huge) => huge = true,
                    }
                }
                if unknown {
                    return Ok(None);
                }
                Ok(Some(if huge {
                    LazyCard::Huge
                } else {
                    LazyCard::Exact(prod)
                }))
            }
            crate::value::Lazy::Subset(inner) => match lazy_card_u128(inner, budget)? {
                None => Ok(None),
                Some(LazyCard::Exact(n)) if n < 128 => Ok(Some(LazyCard::Exact(1u128 << n))),
                Some(_) => Ok(Some(LazyCard::Huge)),
            },
            _ => Ok(None),
        },
        _ => Ok(None),
    }
}

/// Unranks the `idx`-th element (0-based) of finite set `s` without enumerating `s`.
fn unrank_value(s: &Value, idx: u128, budget: Budget<'_>) -> R<Value> {
    match s {
        Value::Set(xs) => Ok(xs[idx as usize].clone()),
        Value::Lazy(l) => match &**l {
            crate::value::Lazy::Interval(lo, _) => {
                Ok(Value::Int((*lo as i128 + idx as i128) as i64))
            }
            crate::value::Lazy::Product(ss) => {
                let mut rem = idx;
                let mut elems = Vec::with_capacity(ss.len());
                for comp in ss {
                    budget.tick()?;
                    let Some(LazyCard::Exact(c)) = lazy_card_u128(comp, budget)? else {
                        return Err(Fault::eval(
                            "RandomSubset: component cardinality unavailable",
                        ));
                    };
                    let sub = rem % c;
                    rem /= c;
                    elems.push(unrank_value(comp, sub, budget)?);
                }
                Ok(Value::tuple(budget.items(elems)?))
            }
            crate::value::Lazy::FunSet(dom, rng) => {
                let keys = dom.members(budget)?;
                if keys.is_empty() {
                    return Ok(Value::empty_seq());
                }
                let Some(LazyCard::Exact(c_rng)) = lazy_card_u128(rng, budget)? else {
                    return Err(Fault::eval(
                        "RandomSubset: codomain cardinality unavailable",
                    ));
                };
                let mut rem = idx;
                let mut pairs = Vec::with_capacity(keys.len());
                for k in keys.iter() {
                    budget.tick()?;
                    let sub = rem % c_rng;
                    rem /= c_rng;
                    pairs.push((k.clone(), unrank_value(rng, sub, budget)?));
                }
                let dom_form = if matches!(
                    dom,
                    Value::Lazy(dl) if matches!(**dl, crate::value::Lazy::Interval(..))
                ) {
                    crate::value::Dom::Interval
                } else {
                    crate::value::Dom::Listed
                };
                Value::fun(pairs, dom_form, budget)
            }
            crate::value::Lazy::RecSet(fs) => {
                let mut rem = idx;
                let mut pairs = Vec::with_capacity(fs.len());
                for (name, set) in fs {
                    budget.tick()?;
                    let Some(LazyCard::Exact(c)) = lazy_card_u128(set, budget)? else {
                        return Err(Fault::eval(
                            "RandomSubset: field set cardinality unavailable",
                        ));
                    };
                    let sub = rem % c;
                    rem /= c;
                    pairs.push((name.clone(), unrank_value(set, sub, budget)?));
                }
                Value::rec(pairs, budget)
            }
            crate::value::Lazy::Subset(inner) => {
                let elems = inner.members(budget)?;
                let mut out = Vec::new();
                for (i, x) in elems.iter().enumerate() {
                    if (idx >> i) & 1 == 1 {
                        out.push(x.clone());
                    }
                }
                Value::set(out, budget, false)
            }
            _ => {
                let xs = s.members(budget)?;
                Ok(xs[idx as usize].clone())
            }
        },
        _ => Err(Fault::eval(format!(
            "RandomSubset of {s}, which is not a set"
        ))),
    }
}

/// The greatest common divisor of `a` and `b`, 0 for two zeros
fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        (a, b) = (b, a % b);
    }
    a
}
