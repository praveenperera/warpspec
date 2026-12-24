//! A compiled search's claim, checked against the interpreter's own run of what it states

pub(super) mod claim;
pub(super) mod cursor;
pub(super) mod path;
pub(super) mod words;

use crate::error::{Fault, R};

pub(crate) fn mismatch() -> Fault {
    Fault::Internal("compiled evidence differs from the started interpreter".into())
}

pub(super) fn require(ok: bool) -> R<()> {
    ok.then_some(()).ok_or_else(mismatch)
}
