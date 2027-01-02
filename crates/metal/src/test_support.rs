//! The models of `crates/lir/tests/support` whose states trap, lowered as a run lowers them

#[path = "../../lir/tests/support/trap_order.rs"]
pub(crate) mod trap_order;
#[path = "../../lir/tests/support/trapped_key.rs"]
mod trapped_key;

use warpspec_lir::Dialect;
use warpspec_lir::admission::{Admitted, KernelMode};
use warpspec_lir::ir::Module;

use crate::Model;

fn sealed(module: Module, name: &str) -> Model {
    let module = warpspec_lir::verify(module).expect("the model verifies");
    let lowered = warpspec_lir::lower_module(module, name, Dialect::Msl)
        .expect("the model lowers")
        .into_runnable();
    Model::from_runnable(&lowered).expect("an MSL model")
}

/// Two states, 0 and 1: 0 steps to 1, and fingerprinting 1 divides by zero. Init's key is one a
/// stand-in for the missing key would take, so looking one up would find state 1 a repeat
pub(crate) fn trapped_key(live: bool) -> Model {
    sealed(trapped_key::module(live), "trapped_key")
}

/// A state that steps to both ends of `pair`
pub(crate) fn trap_level(pair: [trap_order::End; 2]) -> Model {
    sealed(trap_order::module(trap_order::parent(pair)), "trap_order")
}

/// A launch of `model`'s kernels
pub(crate) fn admit<M: KernelMode>(model: &Model) -> Admitted<'_, M, Model> {
    Admitted::check(model).expect("the model is admitted")
}
