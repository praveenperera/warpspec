//! A runner: the host driver (the `warpspec_host` library) with the generated models it was
//! built for. Without the `sweep` feature those are the repository's own (model/gen), which
//! the library lists in a checkout and a packaged crate has none of; with it, the `models!` list in the file `TLA_SWEEP_MODELS` names at
//! build time, which `cargo xtask verify sweep-check` writes for a batch of corpus models and
//! `warpspec check` for the one model it checks. Only this file changes between runners, so
//! a new model recompiles the model and the drivers' instances for it, not the library

#[cfg(not(feature = "sweep"))]
use warpspec_host::generated::{self, Registry, WithModel};
#[cfg(feature = "sweep")]
use warpspec_host::models;

#[cfg(feature = "sweep")]
include!(env!("TLA_SWEEP_MODELS"));

/// The repository's models, which answer a packed request whatever artifact it names
#[cfg(not(feature = "sweep"))]
struct Models;

#[cfg(not(feature = "sweep"))]
impl Registry for Models {
    const NAMES: &'static [&'static str] = generated::Models::NAMES;

    fn with<F: WithModel>(name: &str, f: F) -> warpspec_host::ModelResult<F::Out> {
        generated::Models::with(name, f)
    }

    fn name_of(installed: &str) -> &str {
        installed.split_once(':').map_or(installed, |(model, _)| model)
    }
}

fn main() -> warpspec_host::ModelResult<()> {
    warpspec_host::main::<Models>()
}
