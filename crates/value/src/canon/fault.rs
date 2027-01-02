//! Why an operation on canonical values gives no value: TLC's own error ([`OpFault`]), a
//! comparison or construction this core has not proven to agree with TLC ([`Decline`]), or a
//! store's limit ([`ResourceStop`])

use std::fmt;

use crate::error::{Failure, Fault, FaultClass, Refusal, ResourceStop, TlcError, TlcException};

/// Which TLC error class an [`OpFault`] belongs to, determining TLC's Java exception and exit
/// code without relying on callers to choose one
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum OpErrorClass {
    /// Core TLC evaluator error (`util.Assert$TLCRuntimeException`, exit 75 in Next)
    Core,
    /// Standard-module operator error (`tlc2.tool.EvalException`, exit 255 in Next)
    Module,
    /// Standard-module 32-bit integer overflow (`tlc2.tool.EvalException` code 2178, exit 255 in Next)
    Overflow,
}

impl OpErrorClass {
    /// The corresponding [`FaultClass`]
    pub const fn fault_class(self) -> FaultClass {
        match self {
            Self::Core => FaultClass::Core,
            Self::Module => FaultClass::Module,
            Self::Overflow => FaultClass::Overflow,
        }
    }

    /// The Java exception TLC throws for this class
    pub const fn tlc_exception(self) -> TlcException {
        match self {
            Self::Core => TlcException::Runtime,
            Self::Module | Self::Overflow => TlcException::Eval,
        }
    }
}

/// An error TLC's evaluation raises too, from an operator on canonical values, whatever form
/// TLC holds the operands in. `OpFault` owns its TLC error class ([`OpFault::error_class`],
/// [`OpFault::fault_class`], [`OpFault::tlc_exception`]) so callers do not hand-pick core vs
/// standard-module exceptions
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum OpFault {
    /// An integer outside TLC's 32-bit range
    IntOverflow {
        /// The operation, written out
        expr: String,
    },
    /// A sequence indexed (`Core`), or a `SubSeq` bound (`Module`), outside `1..Len(s)`
    IndexOutOfBounds {
        class: OpErrorClass,
        index: i64,
        len: usize,
    },
    /// `Head` or `Tail` of `<<>>`
    EmptySeq { op: &'static str },
    /// `CHOOSE x \in {} : ...`, or no member satisfying the predicate
    ChooseEmpty,
    /// A function applied outside its domain
    NotInDomain {
        /// The argument, as TLC prints it
        arg: String,
        /// The function, as TLC prints it
        func: String,
    },
    /// An operator applied to a value of the wrong kind
    TypeMismatch {
        class: OpErrorClass,
        op: &'static str,
        expected: &'static str,
        got: String,
    },
    /// A record with a field twice, or a function graph with one key mapped to two values
    DuplicateKey { key: String },
    /// An operation that sorts a set two of whose members TLC never compares
    Unsorted {
        /// The set, as TLC would print it
        value: String,
    },
    /// Two values TLC fails to compare, such as `1` and `"a"` ([`super::Compared::Fails`])
    KindClash {
        /// What compared them
        op: &'static str,
        /// The values, as TLC prints them
        a: String,
        b: String,
    },
}

impl OpFault {
    /// The typed TLC operator error class owned by this fault
    pub const fn error_class(&self) -> OpErrorClass {
        match self {
            OpFault::IntOverflow { .. } => OpErrorClass::Overflow,
            OpFault::EmptySeq { .. } => OpErrorClass::Module,
            OpFault::IndexOutOfBounds { class, .. } => *class,
            OpFault::ChooseEmpty
            | OpFault::NotInDomain { .. }
            | OpFault::DuplicateKey { .. }
            | OpFault::Unsorted { .. }
            | OpFault::KindClash { .. } => OpErrorClass::Core,
            OpFault::TypeMismatch { class, .. } => *class,
        }
    }

    /// The [`FaultClass`] owned by this fault
    pub const fn fault_class(&self) -> FaultClass {
        self.error_class().fault_class()
    }

    /// The Java exception TLC throws for this fault
    pub const fn tlc_exception(&self) -> TlcException {
        self.error_class().tlc_exception()
    }
}

impl fmt::Display for OpFault {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            OpFault::IntOverflow { expr } => {
                write!(f, "overflow computing {expr}: TLC's integers are 32-bit")
            }
            OpFault::IndexOutOfBounds { index, len, .. } => write!(
                f,
                "index {index} is out of the domain 1..{len} of a sequence of length {len}"
            ),
            OpFault::EmptySeq { op } => {
                write!(f, "attempted to apply {op} to the empty sequence")
            }
            OpFault::ChooseEmpty => write!(
                f,
                "attempted to compute the value of an expression of form CHOOSE x \\in S: P, \
                 but no element of S satisfied P"
            ),
            OpFault::NotInDomain { arg, func } => write!(
                f,
                "attempted to apply function {func} to argument {arg}, which is not in its domain"
            ),
            OpFault::TypeMismatch {
                op, expected, got, ..
            } => {
                write!(f, "{op} expects {expected}, but got {got}")
            }
            OpFault::DuplicateKey { key } => write!(f, "{key} is given twice"),
            OpFault::Unsorted { value } => write!(
                f,
                "attempted to sort the set {value}, whose members do not all compare"
            ),
            OpFault::KindClash { op, a, b } => {
                write!(f, "attempted to {op} {a} with {b}, which do not compare")
            }
        }
    }
}

impl std::error::Error for OpFault {}

/// What is known of a lazy function or filter that lives in the machine that made it
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum LazyState {
    /// TLC still holds every function in the value unbuilt
    Unbuilt,
    /// The value is one function and TLC has built it
    Built,
    /// A filter, or functions that are not all held alike
    Unsettled,
}

/// Why this core gives no canonical value or comparison where TLC may still give an answer:
/// never TLC's error, so no caller may catch it as one. The reference evaluator, which keeps
/// what TLC's heap keeps, must answer instead
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Decline {
    /// Two values TLC's comparison of which depends on the classes it holds them in
    /// ([`super::Compared::Unfixed`])
    Incomparable {
        /// What compared them
        op: &'static str,
        /// The values, as TLC prints them
        a: String,
        b: String,
    },
    /// Members of a set, or keys of a function, that are not all comparable, where whether
    /// TLC's sort of them fails depends on the order it meets them in
    Mixed {
        /// What was being built
        what: &'static str,
        /// The collection, as TLC would print it
        value: String,
    },
    /// A value whose behavior depends on how TLC's heap holds it, not only on the value, such
    /// as a lazy set, an order TLC has yet to normalize, or a Java class the canonical form
    /// does not stand for
    Identity(String),
    /// A lazy function or filter, which has no value apart from its machine
    Lazy(LazyState),
    /// A layout a canonical store never holds: members out of order or repeated, a function
    /// in the form of a sequence or record, or a part of another store
    Layout(String),
    /// A name whose rank in TLC's order is unknown or contradicts the table's
    NameOrder(String),
    /// The evaluator reading the value refused to answer
    Refused(Refusal),
}

impl fmt::Display for Decline {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Decline::Incomparable { op, a, b } => write!(
                f,
                "cannot {op} {a} with {b} as TLC does whichever is the receiver"
            ),
            Decline::Mixed { what, value } => write!(
                f,
                "cannot build {what} {value}: TLC's order cannot compare every pair of its members"
            ),
            Decline::Identity(why) => {
                write!(f, "TLC holds this value in a form that matters: {why}")
            }
            Decline::Lazy(state) => write!(
                f,
                "a lazy function or filter lives in one machine, {}",
                match state {
                    LazyState::Unbuilt => "and TLC holds it unbuilt",
                    LazyState::Built => "where TLC has built it",
                    LazyState::Unsettled => "which does not tell what TLC has built of it",
                }
            ),
            Decline::Layout(why) => write!(f, "not a canonical layout: {why}"),
            Decline::NameOrder(why) => write!(f, "TLC's order of names is not known here: {why}"),
            Decline::Refused(r) => f.write_str(r.message()),
        }
    }
}

impl std::error::Error for Decline {}

impl Decline {
    /// The refusal a caller that speaks [`Fault`] reports, never a TLC error
    pub fn into_refusal(self) -> Refusal {
        match self {
            Decline::Refused(r) => r,
            other => Refusal::Unsupported(other.to_string()),
        }
    }
}

impl From<Decline> for Fault {
    fn from(d: Decline) -> Self {
        d.into_refusal().into_fault()
    }
}

/// Why an operator on canonical values gave no value
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum OpError {
    /// TLC raises this error too
    Tlc(OpFault),
    /// TLC's answer is not proven here
    Decline(Decline),
    /// The store cannot hold the result
    Stop(ResourceStop),
}

impl From<OpFault> for OpError {
    fn from(f: OpFault) -> Self {
        OpError::Tlc(f)
    }
}

impl From<Decline> for OpError {
    fn from(d: Decline) -> Self {
        OpError::Decline(d)
    }
}

impl From<ResourceStop> for OpError {
    fn from(s: ResourceStop) -> Self {
        OpError::Stop(s)
    }
}

impl fmt::Display for OpError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            OpError::Tlc(e) => e.fmt(f),
            OpError::Decline(d) => d.fmt(f),
            OpError::Stop(s) => s.fmt(f),
        }
    }
}

impl std::error::Error for OpError {}

/// Why a value was not admitted as a canonical value: this core declines it, a limit stopped
/// the walk, or reading it raised an error TLC raises too
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum AdmissionError {
    /// A signed integer the canonical representation cannot hold
    IntegerWidth(i64),
    /// The value has no canonical form whose every operation is proven to agree with TLC
    Decline(Decline),
    /// A limit, such as the time limit or the memory gate, stopped the walk
    Stop(ResourceStop),
    /// Reading the value raised this error, which TLC raises too
    Tlc(TlcError),
}

impl From<Decline> for AdmissionError {
    fn from(d: Decline) -> Self {
        AdmissionError::Decline(d)
    }
}

impl From<ResourceStop> for AdmissionError {
    fn from(s: ResourceStop) -> Self {
        AdmissionError::Stop(s)
    }
}

impl From<Fault> for AdmissionError {
    fn from(f: Fault) -> Self {
        match f.split() {
            Failure::Tlc(e) => AdmissionError::Tlc(e),
            Failure::Refusal(r) => AdmissionError::Decline(Decline::Refused(r)),
            Failure::Stop(s) => AdmissionError::Stop(s),
        }
    }
}

impl fmt::Display for AdmissionError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            AdmissionError::IntegerWidth(i) => write!(f, "{i} exceeds the canonical integer width"),
            AdmissionError::Decline(d) => d.fmt(f),
            AdmissionError::Stop(s) => s.fmt(f),
            AdmissionError::Tlc(e) => e.fmt(f),
        }
    }
}

impl std::error::Error for AdmissionError {}
