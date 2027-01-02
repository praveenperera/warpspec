//! Evaluation faults re-exported from [`warpspec_value::error`], and the walk faults this crate
//! tells apart

pub use warpspec_value::error::{Fault, R, RecoveryGap, TlcError};

/// Why a set gave no walk of its members
// no `From<WalkFault>` for `Fault`: a second `From` into `Fault` leaves `?` in closures
// without an inferable error type
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum WalkFault {
    /// Walking it reaches a lazy `UNION` TLC walks with repeats or out of order until it
    /// converts it in place to its sorted listing, which the interpreter does not track. A
    /// filter TLC keeps over the union meets the same walk later, so keeping it lazy decides
    /// nothing
    UnionOrder(Fault),
    /// Any other fault
    Other(Fault),
}

impl WalkFault {
    /// The fault itself, for a caller that treats every kind alike
    pub(crate) fn into_fault(self) -> Fault {
        match self {
            Self::UnionOrder(f) | Self::Other(f) => f,
        }
    }

    /// The same kind of failure with its fault passed through `f`
    pub(crate) fn map(self, f: impl FnOnce(Fault) -> Fault) -> Self {
        match self {
            Self::UnionOrder(fault) => Self::UnionOrder(f(fault)),
            Self::Other(fault) => Self::Other(f(fault)),
        }
    }
}

impl From<Fault> for WalkFault {
    fn from(fault: Fault) -> Self {
        Self::Other(fault)
    }
}
