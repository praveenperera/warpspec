//! A runner: the host driver (the `warpspec_host` library) with the generated models it was
//! built for. Without the `sweep` feature those are the repository's own (model/gen), which
//! the library lists in a checkout and a packaged crate has none of; with it, the `models!` list in the file `TLA_SWEEP_MODELS` names at
//! build time, which `cargo xtask verify sweep-check` writes for a batch of corpus models and
//! `warpspec check` for the one model it checks. Only this file changes between runners, so
//! a new model recompiles the model and the drivers' instances for it, not the library
//! When `EXIT_REQUEST_ENV` is set, the runner executes the encoded exit request and takes no
//! command-line arguments: it refuses any rather than ignore them

#[cfg(not(feature = "sweep"))]
use warpspec_host::generated::Models;
#[cfg(feature = "sweep")]
use warpspec_host::models;

#[cfg(feature = "sweep")]
include!(env!("TLA_SWEEP_MODELS"));

fn main() -> warpspec_host::ModelResult<()> {
    if std::env::var_os(warpspec_host::EXIT_REQUEST_ENV).is_some() && std::env::args_os().len() > 1
    {
        color_eyre::eyre::bail!(
            "{} takes no command-line arguments",
            warpspec_host::EXIT_REQUEST_ENV
        );
    }
    warpspec_host::main::<Models>()
}
