//! Model libraries (`--lib PATH`): a shared library that exports [`ENTRY_SYMBOL`], returning
//! the table `include/model_abi.h` lays out
//!
//! [`decode`] turns a table of any version this runner reads into the facts and code of a
//! [`compiled`](crate::compiled) model once, as the library is opened, and is the only place a
//! version number is read. What a version does not say stays unknown in the types: the actions
//! behind a build, the tableaux's state atoms, or whether the states a CONSTRAINT prunes are
//! checked. [`code`] runs the callbacks

use std::path::Path;

use color_eyre::eyre::{Result, WrapErr};

use crate::compiled::{Model, Properties, run_alone, run_alone_wide};
use crate::CHECK_THE_SPEC;
use crate::generated::{Answer, GenArgs, ModelCode, WithModel};
use table::ModelVTable;
use warpspec_abi::ENTRY_SYMBOL;

mod code;
mod decode;
mod table;
#[cfg(test)]
mod tests;

/// A run's result, telling how to get the answer a library cannot give
fn advised<T: Answer>(out: Result<T>) -> Result<T> {
    out.map(|out| out.advised(CHECK_THE_SPEC)).advised(CHECK_THE_SPEC)
}

/// Runs `run` on the model library at `path`, loaded for this run alone
pub(crate) fn run<F: WithModel<Out: Answer>>(path: &Path, args: &GenArgs, run: F) -> Result<F::Out> {
    advised(run_alone(|| open(path), properties(args), run))
}

/// [`run`] keyed on 128-bit fingerprints
pub(crate) fn run_wide<F: WithModel<Out: Answer>>(path: &Path, args: &GenArgs, run: F) -> Result<F::Out> {
    advised(run_alone_wide(|| open(path), properties(args), run))
}

fn properties(args: &GenArgs) -> Properties {
    if args.skip_liveness { Properties::Skipped } else { Properties::Checked }
}

/// Opens the model library at `path` and decodes its table
///
/// The decoder checks every pointer and length the table gives, but cannot tell a dangling
/// pointer from a live one: the library must export a table whose pointers all point at
/// readable memory of the lengths they claim, as the ABI requires
fn open(path: &Path) -> Result<Model> {
    // dlopen searches the library path for a name without a slash, not the working directory
    let path = &std::path::absolute(path).wrap_err_with(|| format!("resolve {}", path.display()))?;
    // a checkpoint of this library resumes only under the same bytes
    let bytes = std::fs::read(path).wrap_err_with(|| format!("read model library {}", path.display()))?;
    let identity = ModelCode::Library(crate::checkpoint::fnv(&bytes));
    // SAFETY: loading a library runs its initializers; the user asked for this library
    let lib = unsafe { libloading::Library::new(path) }.wrap_err_with(|| format!("load model library {}", path.display()))?;
    let table = {
        // SAFETY: the ABI gives the entry point this signature
        let entry = unsafe { lib.get::<unsafe extern "C" fn() -> *const ModelVTable>(ENTRY_SYMBOL.as_bytes()) }
            .wrap_err_with(|| format!("{} exports no {ENTRY_SYMBOL}", path.display()))?;
        // SAFETY: as above
        unsafe { entry() }
    };
    // SAFETY: the code decoded keeps the library mapped for as long as it is called
    unsafe { decode::model(table, Some(lib), identity) }.wrap_err_with(|| format!("model library {}", path.display()))
}
