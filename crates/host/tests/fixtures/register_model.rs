//! A scalar model whose startup writes a TLC register
#[path = "../../../../model/gen/continue_all.rs"]
mod scalar;
pub use scalar::*;

pub const RT_ONE_WORKER: bool = true;
pub const RT_PRINTS: bool = false;

pub fn rt_start() {
    warpspec_host::rt::reg_set(true, 0, 0, 3, -8);
}
