//! Errors the runtime operations raise
//!
//! What TLC raises too ([`OpFault`]), what the value core declines to answer ([`Decline`])
//! and the arena's limits ([`ResourceStop`]), all owned by `warpspec-value`, which words them

use std::fmt;

use crate::Handle;

use warpspec_value::ResourceStop;
use warpspec_value::canon::{CheckError, Decline, OpError, OpFault};

/// A runtime error: an evaluation error TLC also reports, an answer the value core does not
/// prove, or a limit of the arena
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RtError {
    /// An error TLC's evaluation raises too
    Tlc(OpFault),
    /// TLC's answer is not proven here, such as comparing values whose sorts do not join:
    /// never TLC's error, so the reference evaluator must answer
    Decline(Decline),
    /// The arena cannot build or hold the value, such as when its table is full
    Stop(ResourceStop),
    /// A raw id that names no value in this arena, including a failed result
    InvalidHandle(Handle),
}

/// A runtime result
pub type Rt<T> = Result<T, RtError>;

impl From<OpFault> for RtError {
    fn from(f: OpFault) -> Self {
        RtError::Tlc(f)
    }
}

impl From<Decline> for RtError {
    fn from(d: Decline) -> Self {
        RtError::Decline(d)
    }
}

impl From<ResourceStop> for RtError {
    fn from(s: ResourceStop) -> Self {
        RtError::Stop(s)
    }
}

impl From<CheckError> for RtError {
    fn from(e: CheckError) -> Self {
        OpError::from(e).into()
    }
}

impl From<OpError> for RtError {
    fn from(e: OpError) -> Self {
        match e {
            OpError::Tlc(f) => RtError::Tlc(f),
            OpError::Decline(d) => RtError::Decline(d),
            OpError::Stop(s) => RtError::Stop(s),
        }
    }
}

impl fmt::Display for RtError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            RtError::Tlc(e) => e.fmt(f),
            RtError::Decline(d) => d.fmt(f),
            RtError::Stop(s) => s.fmt(f),
            RtError::InvalidHandle(h) => write!(f, "no value for arena handle {h}"),
        }
    }
}

impl std::error::Error for RtError {}

/// Why an operation has neither a value nor TLC's error: the value core declined to answer
/// it, or the arena could not hold the result. A run that met one has no verdict of its own
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Unanswered {
    /// A state or compiled operation named a value the arena does not hold
    InvalidHandle(Handle),
    /// TLC's answer is not proven here
    Declined(Decline),
    /// The arena ran out of room or met a value larger than it builds
    Stopped(ResourceStop),
}

impl RtError {
    /// Why this error leaves the operation unanswered, when it is not TLC's own error
    pub fn unanswered(&self) -> Option<Unanswered> {
        match self {
            RtError::Decline(d) => Some(Unanswered::Declined(d.clone())),
            RtError::Stop(s) => Some(Unanswered::Stopped(s.clone())),
            RtError::InvalidHandle(h) => Some(Unanswered::InvalidHandle(*h)),
            RtError::Tlc(_) => None,
        }
    }
}

impl fmt::Display for Unanswered {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Unanswered::InvalidHandle(h) => RtError::InvalidHandle(*h).fmt(f),
            Unanswered::Declined(d) => write!(f, "the value core declined an operation: {d}"),
            Unanswered::Stopped(s) => write!(f, "the interned-value arena stopped: {s}"),
        }
    }
}
