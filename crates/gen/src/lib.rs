//! Compile resolved checks into verified LIR
#![forbid(unsafe_code)]
#![deny(
    clippy::allow_attributes_without_reason,
    clippy::dbg_macro,
    clippy::fn_params_excessive_bools,
    clippy::todo,
    clippy::unimplemented
)]

pub mod pipeline;
pub(crate) const DEFAULT_INT_BITS: u32 = 5;
#[cfg(feature = "fixtures")]
pub mod fixtures;
