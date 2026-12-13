//! The modules TLC builds in beyond the standard ones, from the table tla-gpu-gen bundles
//! (`warpspec-modules`): Bags, TLC's TLCExt and Randomization, the CommunityModules and the
//! TLAPS proof modules. A module in the spec's directory or a `--lib` directory wins over
//! these

/// Every bundled module's name and text, and the bundled text of a module by name
pub use warpspec_modules::{all, source};
