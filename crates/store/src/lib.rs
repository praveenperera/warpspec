//! The storage warpspec's searches share across backends: the keys a visited set holds
//! ([`fp`]), the compact visited set's geometry ([`cset`]), the dense bitmap a one-word
//! model's plain search keeps ([`dense`]), the spill tier that lets a compact search outgrow it
//! ([`spill`]), and the physical memory the system has available ([`memory`]), which sizes the
//! spill tier's default `--spill-ram` and the liveness graph's budget
//!
//! The host runner (warpspec-host) and the CUDA and Metal backends use these modules as they are

#![warn(clippy::fn_params_excessive_bools, clippy::struct_excessive_bools, clippy::match_bool)]

pub mod cset;
pub mod dense;
pub mod fp;
pub mod memory;
pub mod packed;
pub mod spill;

#[cfg(kani)]
mod kani_proofs;
