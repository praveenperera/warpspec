//! Errors the runtime operations raise
//!
//! What TLC raises too ([`OpFault`]) and the arena's limits ([`ResourceStop`]), both owned by
//! `warpspec-value`, which words them, beside the status a C callback returned

use std::fmt;

use warpspec_value::ResourceStop;
use warpspec_value::canon::{OpError, OpFault};

/// A runtime error: an evaluation error TLC also reports, a limit of the arena, or a C
/// callback's failure
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RtError {
    /// An error TLC's evaluation raises too
    Tlc(OpFault),
    /// The arena cannot build or hold the value, such as when its table is full
    Stop(ResourceStop),
    /// A callback passed to a C helper returned this nonzero status
    Callback(i32),
}

/// A runtime result
pub type Rt<T> = Result<T, RtError>;

impl From<OpFault> for RtError {
    fn from(f: OpFault) -> Self {
        RtError::Tlc(f)
    }
}

impl From<ResourceStop> for RtError {
    fn from(s: ResourceStop) -> Self {
        RtError::Stop(s)
    }
}

impl From<OpError> for RtError {
    fn from(e: OpError) -> Self {
        match e {
            OpError::Tlc(f) => RtError::Tlc(f),
            OpError::Stop(s) => RtError::Stop(s),
        }
    }
}

impl fmt::Display for RtError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            RtError::Tlc(e) => e.fmt(f),
            RtError::Stop(s) => s.fmt(f),
            RtError::Callback(code) => write!(f, "a callback failed with status {code}"),
        }
    }
}

impl std::error::Error for RtError {}

/// A status code for the C helpers: 0 is success, and each kind of [`RtError`] has its own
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
            RtError::Tlc(OpFault::IntOverflow { .. }) => RtStatus::IntOverflow,
            RtError::Tlc(OpFault::IndexOutOfBounds { .. }) => RtStatus::IndexOutOfBounds,
            RtError::Tlc(OpFault::EmptySeq { .. }) => RtStatus::EmptySeq,
            RtError::Tlc(OpFault::ChooseEmpty) => RtStatus::ChooseEmpty,
            RtError::Tlc(OpFault::NotInDomain { .. }) => RtStatus::NotInDomain,
            RtError::Tlc(OpFault::Incomparable { .. }) => RtStatus::Incomparable,
            RtError::Tlc(OpFault::TypeMismatch { .. }) => RtStatus::TypeMismatch,
            RtError::Tlc(OpFault::DuplicateKey { .. }) => RtStatus::DuplicateKey,
            // the arena holds every value it is asked for until a table fills, so a value it
            // will not build is one too large to list
            RtError::Stop(
                ResourceStop::TooLarge { .. }
                | ResourceStop::Encoding(_)
                | ResourceStop::Memory(_)
                | ResourceStop::Deadline,
            ) => RtStatus::TooLarge,
            RtError::Stop(ResourceStop::Capacity { .. }) => RtStatus::Capacity,
            RtError::Callback(_) => RtStatus::Callback,
        }
    }
}
