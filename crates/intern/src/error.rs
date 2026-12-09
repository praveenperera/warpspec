//! Errors the runtime operations raise
//!
//! Each kind is one TLC stops on (an evaluation error); the wording is close to TLC's but
//! not copied from it

use std::fmt;

/// A runtime error: an evaluation error TLC also reports, or a limit of the arena
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RtError {
    /// An integer outside TLC's 32-bit range
    IntOverflow { expr: String },
    /// A sequence indexed, or a SubSeq bound, outside `1..Len(s)`
    IndexOutOfBounds { index: i64, len: usize },
    /// `Head` or `Tail` of `<<>>`
    EmptySeq { op: &'static str },
    /// `CHOOSE x \in {} : ...`
    ChooseEmpty,
    /// A function applied outside its domain
    NotInDomain { arg: String, func: String },
    /// Two values TLC cannot compare, such as an integer and a string, or two model values
    /// of different types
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
    /// A value too large to build, such as `SUBSET` of a large set
    TooLarge { what: &'static str, size: usize },
    /// The arena's table for this kind of value is full
    Capacity { table: &'static str },
    /// A callback passed to a C helper returned this nonzero status
    Callback(i32),
}

/// A runtime result
pub type Rt<T> = Result<T, RtError>;

impl fmt::Display for RtError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            RtError::IntOverflow { expr } => {
                write!(f, "overflow computing {expr}: TLC's integers are 32-bit")
            }
            RtError::IndexOutOfBounds { index, len } => write!(
                f,
                "index {index} is out of the domain 1..{len} of a sequence of length {len}"
            ),
            RtError::EmptySeq { op } => {
                write!(f, "attempted to apply {op} to the empty sequence")
            }
            RtError::ChooseEmpty => write!(
                f,
                "attempted to compute the value of an expression of form CHOOSE x \\in S: P, \
                 but no element of S satisfied P"
            ),
            RtError::NotInDomain { arg, func } => {
                write!(
                    f,
                    "attempted to apply function {func} to argument {arg}, which is not in its domain"
                )
            }
            RtError::Incomparable { op, a, b } => write!(f, "attempted to {op} {a} with {b}"),
            RtError::TypeMismatch { op, expected, got } => {
                write!(f, "{op} expects {expected}, but got {got}")
            }
            RtError::DuplicateKey { key } => write!(f, "{key} is given twice"),
            RtError::TooLarge { what, size } => write!(f, "{what} of {size} is too large"),
            RtError::Capacity { table } => {
                write!(f, "the intern arena's {table} table is full")
            }
            RtError::Callback(code) => write!(f, "a callback failed with status {code}"),
        }
    }
}

impl std::error::Error for RtError {}

/// A status code for the C helpers: 0 is success, and each [`RtError`] kind has its own
#[repr(i32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RtStatus {
    Ok = 0,
    IntOverflow = 1,
    IndexOutOfBounds = 2,
    EmptySeq = 3,
    ChooseEmpty = 4,
    NotInDomain = 5,
    Incomparable = 6,
    TypeMismatch = 7,
    DuplicateKey = 8,
    TooLarge = 9,
    Capacity = 10,
    Callback = 11,
    /// A null pointer or invalid UTF-8 passed to a C helper
    InvalidArgument = 12,
    /// The output buffer of `warpspec_rt_fmt_tlc` is too small; the length it needs is
    /// written
    BufferTooSmall = 13,
}

impl RtError {
    /// The C status for this error
    pub fn status(&self) -> RtStatus {
        match self {
            RtError::IntOverflow { .. } => RtStatus::IntOverflow,
            RtError::IndexOutOfBounds { .. } => RtStatus::IndexOutOfBounds,
            RtError::EmptySeq { .. } => RtStatus::EmptySeq,
            RtError::ChooseEmpty => RtStatus::ChooseEmpty,
            RtError::NotInDomain { .. } => RtStatus::NotInDomain,
            RtError::Incomparable { .. } => RtStatus::Incomparable,
            RtError::TypeMismatch { .. } => RtStatus::TypeMismatch,
            RtError::DuplicateKey { .. } => RtStatus::DuplicateKey,
            RtError::TooLarge { .. } => RtStatus::TooLarge,
            RtError::Capacity { .. } => RtStatus::Capacity,
            RtError::Callback(_) => RtStatus::Callback,
        }
    }
}
