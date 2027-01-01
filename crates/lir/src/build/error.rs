//! Why a construction step is refused

use std::fmt;

use crate::budget::BudgetExceeded;
use crate::ir::{Int, Label, Ty};

/// Error returned when constructing malformed or ill-typed IR through the builder API.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BuildError {
    /// The model exhausted its expansion budget
    Budget(BudgetExceeded),
    InvalidIdent(String),
    DuplicateConst(String),
    DuplicateFunc(String),
    UnknownConst(String),
    UnknownFunc(String),
    UndefinedFunc(String),
    SignatureMismatch {
        func: String,
        detail: String,
    },
    TypeMismatch {
        context: &'static str,
        expected: String,
        found: Ty,
    },
    ArityMismatch {
        context: String,
        expected: usize,
        found: usize,
    },
    IntOutOfRange {
        ty: Int,
        value: i128,
    },
    InvalidConstVal {
        name: String,
        ty: Ty,
    },
    FieldOutOfBounds {
        index: u32,
        len: usize,
    },
    WriteThroughSharedRef {
        local: String,
    },
    MissingSink {
        context: String,
    },
    InvalidPass {
        func: String,
        param: usize,
        detail: &'static str,
    },
    InvalidSwitch(String),
    InvalidLabel(Label),
    ForeignLocal(String),
    ForeignConst(String),
    OutOfScopeLocal(String),
    ControlFlowCrossing(&'static str),
    MissingReturn {
        func: String,
        ret: Ty,
    },
    CapacityOverflow(&'static str),
    InvalidLiveness(String),
    /// A staged expression outside the builder's supported vocabulary
    UnsupportedExpression(String),
    InvalidMeta(String),
    /// A literal index past the end of a fixed-length array
    IndexOutOfBounds {
        index: u64,
        len: u64,
    },
    /// A literal zero divisor, which would trap whenever it ran
    DivisionByZero(&'static str),
    /// A literal shift amount outside `0..bits`, which the IR would silently mask
    ShiftOutOfRange {
        amount: i128,
        bits: u32,
    },
    /// A packed leaf or wide carrier whose bits do not fit where they are placed
    InvalidLayout(String),
    /// A finished module the verifier refuses
    Unverified(crate::verify::VerifyError),
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Budget(e) => write!(f, "model expansion needs {} nodes", e.size),
            Self::InvalidIdent(name) => write!(f, "invalid IR identifier `{name}`"),
            Self::DuplicateConst(name) => write!(f, "duplicate constant `{name}`"),
            Self::DuplicateFunc(name) => write!(f, "duplicate function `{name}`"),
            Self::UnknownConst(name) => write!(f, "unknown constant `{name}`"),
            Self::UnknownFunc(name) => write!(f, "unknown function `{name}`"),
            Self::UndefinedFunc(name) => {
                write!(f, "declared function `{name}` was never defined")
            }
            Self::SignatureMismatch { func, detail } => {
                write!(f, "signature mismatch for `{func}`: {detail}")
            }
            Self::TypeMismatch {
                context,
                expected,
                found,
            } => write!(f, "{context}: expected {expected}, found {found:?}"),
            Self::ArityMismatch {
                context,
                expected,
                found,
            } => write!(
                f,
                "{context}: expected {expected} argument(s), found {found}"
            ),
            Self::IntOutOfRange { ty, value } => {
                write!(f, "integer literal {value} is out of range for {ty:?}")
            }
            Self::InvalidConstVal { name, ty } => {
                write!(f, "constant `{name}` value does not match type {ty:?}")
            }
            Self::FieldOutOfBounds { index, len } => {
                write!(f, "tuple field {index} out of bounds for arity {len}")
            }
            Self::WriteThroughSharedRef { local } => {
                write!(f, "cannot mutate through shared reference `{local}`")
            }
            Self::MissingSink { context } => {
                write!(f, "{context}: enclosing function has no sink")
            }
            Self::InvalidPass {
                func,
                param,
                detail,
            } => write!(f, "call to `{func}` parameter {param}: {detail}"),
            Self::InvalidSwitch(msg) => write!(f, "invalid switch: {msg}"),
            Self::InvalidLabel(l) => write!(f, "invalid label {}", l.0),
            Self::ForeignLocal(name) => {
                write!(f, "local handle `{name}` belongs to a different function")
            }
            Self::ForeignConst(name) => {
                write!(f, "constant handle `{name}` belongs to a different module")
            }
            Self::OutOfScopeLocal(name) => {
                write!(f, "local handle `{name}` is out of lexical scope")
            }
            Self::ControlFlowCrossing(msg) => write!(f, "invalid control flow: {msg}"),
            Self::MissingReturn { func, ret } => write!(
                f,
                "function `{func}` with return type `{ret:?}` may fall through without returning"
            ),
            Self::CapacityOverflow(what) => write!(f, "IR builder capacity overflow: {what}"),
            Self::InvalidLiveness(msg) => write!(f, "invalid liveness tables: {msg}"),
            Self::UnsupportedExpression(msg) => write!(f, "unsupported staged scalar: {msg}"),
            Self::InvalidMeta(msg) => write!(f, "inconsistent module metadata: {msg}"),
            Self::Unverified(e) => write!(f, "a module the verifier refuses: {e}"),
            Self::IndexOutOfBounds { index, len } => {
                write!(f, "index {index} out of bounds for array of length {len}")
            }
            Self::DivisionByZero(context) => write!(f, "{context}: literal zero divisor"),
            Self::ShiftOutOfRange { amount, bits } => {
                write!(
                    f,
                    "shift amount {amount} out of range for a {bits}-bit operand"
                )
            }
            Self::InvalidLayout(msg) => write!(f, "invalid packed layout: {msg}"),
        }
    }
}

impl std::error::Error for BuildError {}

/// Result type returned by checked IR builder operations.
pub type BuildResult<T> = Result<T, BuildError>;
