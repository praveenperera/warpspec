//! Compile resolved checks into verified LIR
pub mod pipeline;
pub(crate) const DEFAULT_INT_BITS: u32 = 5;
#[cfg(feature = "fixtures")]
pub mod fixtures;
