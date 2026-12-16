//! The errors TLC's operators raise on canonical values

use std::fmt;

use crate::error::ResourceStop;

/// An error TLC's evaluation raises too, from an operator on canonical values. It says what
/// failed; which TLC exception it is, and so its exit code, is for the caller that compiled
/// the operator to decide
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum OpFault {
    /// An integer outside TLC's 32-bit range
    IntOverflow {
        /// The operation, written out
        expr: String,
    },
    /// A sequence indexed, or a `SubSeq` bound, outside `1..Len(s)`
    IndexOutOfBounds { index: i64, len: usize },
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
    /// Two values TLC cannot compare, such as an integer and a string, or two model values of
    /// different types
    Incomparable {
        op: &'static str,
        a: String,
        b: String,
    },
    /// An operator applied to a value of the wrong kind
    TypeMismatch {
        op: &'static str,
        expected: &'static str,
        got: String,
    },
    /// A record with a field twice, or a function graph with one key mapped to two values
    DuplicateKey { key: String },
}

impl fmt::Display for OpFault {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            OpFault::IntOverflow { expr } => {
                write!(f, "overflow computing {expr}: TLC's integers are 32-bit")
            }
            OpFault::IndexOutOfBounds { index, len } => write!(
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
            OpFault::Incomparable { op, a, b } => write!(f, "attempted to {op} {a} with {b}"),
            OpFault::TypeMismatch { op, expected, got } => {
                write!(f, "{op} expects {expected}, but got {got}")
            }
            OpFault::DuplicateKey { key } => write!(f, "{key} is given twice"),
        }
    }
}

impl std::error::Error for OpFault {}

/// Why an operator on canonical values gave no value: TLC's error, or a limit of the store
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum OpError {
    /// TLC raises this error too
    Tlc(OpFault),
    /// The store cannot hold the result
    Stop(ResourceStop),
}

impl From<OpFault> for OpError {
    fn from(f: OpFault) -> Self {
        OpError::Tlc(f)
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
            OpError::Stop(s) => s.fmt(f),
        }
    }
}

impl std::error::Error for OpError {}
