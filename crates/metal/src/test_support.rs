//! The model of `crates/lir/tests/support/trapped_key.rs`, lowered as a run lowers it

#[path = "../../lir/tests/support/trapped_key.rs"]
mod trapped_key;

use warpspec_lir::Dialect;
use warpspec_lir::admission::{Admitted, KernelMode};

use crate::Model;

/// Two states, 0 and 1: 0 steps to 1, and fingerprinting 1 divides by zero. Init's key is one a
/// stand-in for the missing key would take, so looking one up would find state 1 a repeat
pub(crate) fn trapped_key(live: bool) -> Model {
    let module = warpspec_lir::verify(trapped_key::module(live)).expect("the model verifies");
    let lowered = warpspec_lir::lower_module(module, "trapped_key", Dialect::Msl)
        .expect("the model lowers")
        .into_runnable();
    Model::from_runnable(&lowered).expect("an MSL model")
}

/// A launch of `model`'s kernels
pub(crate) fn admit<M: KernelMode>(model: &Model) -> Admitted<'_, M, Model> {
    Admitted::check(model).expect("the model is admitted")
}
