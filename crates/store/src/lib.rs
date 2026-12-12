//! The storage warpspec's searches share across backends: the keys a visited set holds
//! ([`fp`]), the compact visited set's geometry ([`cset`]), the dense bitmap a one-word
//! model's plain search keeps ([`dense`]), the spill tier that lets a compact search outgrow it
//! ([`spill`]), and the physical memory the system has available ([`memory`]), which sizes the
//! spill tier's default `--spill-ram` and the liveness graph's budget
//!
//! The host runner (warpspec-host), the CUDA and Metal backends use these modules as they are;
//! the cuda-oxide kernels, which build for the GPU with no std, include `cset.rs` by path

// cset.rs asks cuda-oxide to unroll its scan; nothing to do on the CPU
macro_rules! unroll_full {
    () => {};
}

pub mod cset;
pub mod dense;
pub mod executor;
pub mod fp;
pub mod memory;
pub mod packed;
pub mod partition;
pub mod distributed;
pub mod spill;
