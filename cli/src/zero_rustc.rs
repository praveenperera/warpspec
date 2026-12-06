//! CPU checks with no rustc: the host drivers (`tla_gpu_host`, built into `warpspec` with its
//! `dynamic` feature) run a model whose code Cranelift compiles in-process ([`jit`]) from the
//! warpspec-lir lowering of the generated model
//!
//! `warpspec check` runs the drivers in its own process ([`inproc`]), reading their output
//! as it reads a runner rustc built: the same command line, JSON on stdout and verdicts. A
//! run that saves checkpoints, which pauses on Ctrl-C, runs them in a child process,
//! `warpspec __runner`, as does every run off Unix. Either way the model's code comes from
//! the code cache ([`code_cache`]) when an earlier check compiled it. It runs the liveness
//! pass the PROPERTIES need, over atoms lowered from the generated model's `live` module. A
//! model the JIT cannot lower or compile (constructs or liveness atoms the lowering refuses)
//! goes to the tier-0 interpreter under `auto`; only `--cpu-backend rustc` builds the rustc
//! runner

pub mod code_cache;
pub mod inproc;
pub mod jit;

use std::ffi::OsString;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use color_eyre::eyre::{Result, WrapErr, eyre};
use serde::Deserialize;
use warpspec_lir::ModelMeta;
use warpspec_lir::meta::Liveness;
use warpspec_trace::Layout;

use crate::runner::ZeroModel;

/// What the generator writes beside its CPU lowering (`--emit-lir`): the model's metadata and
/// the layout its states decode by, which the JIT reads
pub struct Description {
    pub meta: ModelMeta,
    pub layout: Layout,
}

#[derive(Deserialize)]
struct RawDescription {
    #[serde(flatten)]
    meta: ModelMeta,
    layout: Option<Layout>,
    layout_error: Option<String>,
}

impl Description {
    /// The description `text`, read from `path`
    pub fn parse(text: &str, path: &Path) -> Result<Self> {
        let raw: RawDescription = serde_json::from_str(text)
            .wrap_err_with(|| format!("parse the model description {}", path.display()))?;
        let layout = match (raw.layout, raw.layout_error) {
            (Some(l), None) => l,
            (None, Some(e)) => {
                return Err(eyre!(
                    "the generator could not describe the state layout: {e}"
                ));
            }
            _ => {
                return Err(eyre!(
                    "{} holds neither one layout nor one layout error",
                    path.display()
                ));
            }
        };
        if layout.words() != raw.meta.words {
            return Err(eyre!(
                "a {}-word layout for {}-word states",
                layout.words(),
                raw.meta.words
            ));
        }
        if !(1..=tla_gpu_host::model_abi::MAX_WORDS).contains(&raw.meta.words) {
            return Err(eyre!(
                "a state of {} words; the model ABI's drivers take 1 to {}",
                raw.meta.words,
                tla_gpu_host::model_abi::MAX_WORDS
            ));
        }
        // the CPU lowering refuses atoms it cannot translate, so a description that says so
        // never stands for a model whose liveness checks go unchecked
        if let Some(Liveness::Unsupported(why)) = &raw.meta.liveness {
            return Err(eyre!(
                "the model's liveness atoms did not lower, so only the rustc runner checks its PROPERTIES: {why}"
            ));
        }
        // the runner reads an invariant code's flags at the model ABI's bits
        if raw.meta.inv_eval_error != tla_gpu_host::model_abi::INV_EVAL_ERROR
            || raw.meta.inv_overflow != tla_gpu_host::model_abi::INV_OVERFLOW
        {
            return Err(eyre!(
                "the model's invariant code flags are not the model ABI's"
            ));
        }
        Ok(Self {
            meta: raw.meta,
            layout,
        })
    }
}

/// The model files a zero-rustc check reads, in the model's cache directory
pub struct ModelFiles {
    /// The generated Rust model, which the JIT lowers when the generator wrote no IR
    pub rust: PathBuf,
    /// The IR the generator lowered it to (`--emit-lir`), liveness atoms included, which the
    /// JIT loads rather than lowering the Rust model again
    pub lir: PathBuf,
    /// The description beside it: the metadata and the state layout
    pub description: PathBuf,
}

impl ModelFiles {
    /// The files as the generator writes them, side by side in `dir`
    pub fn in_dir(dir: &Path) -> Self {
        Self {
            rust: dir.join("model.rs"),
            lir: dir.join("model.lir"),
            description: dir.join("model.json"),
        }
    }

    /// The files as the cache keeps them: the model in its directory, and the lowering with
    /// what was built from it under `zero/` and the lowering's hash `lowered`
    pub fn cached(model_dir: &Path, lowered: &str) -> Self {
        let dir = model_dir
            .join("zero")
            .join(crate::cache::lowered_dir_key(lowered));
        Self {
            rust: model_dir.join("model.rs"),
            lir: dir.join("model.lir"),
            description: dir.join("model.json"),
        }
    }

    /// The IR beside `description`, where the generator writes it
    pub fn lir_of(description: &Path) -> PathBuf {
        description.with_extension("lir")
    }

    /// Whether the CPU lowering in the root-anchored cache directory `dir` is held as regular
    /// files (never following symlinks) and hashes to `lowered`
    pub fn holds_in(dir: &warpspec_cachefile::CacheDir, lowered: &str) -> bool {
        use std::io::Read;
        let Ok(mut desc_file) = dir.open_regular("model.json") else {
            return false;
        };
        let mut desc = Vec::new();
        if desc_file.read_to_end(&mut desc).is_err() {
            return false;
        }
        let lir = match dir.open_regular("model.lir") {
            Ok(mut f) => {
                let mut buf = Vec::new();
                if f.read_to_end(&mut buf).is_err() {
                    return false;
                }
                Some(buf)
            }
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
            Err(_) => return false,
        };
        crate::generator::lowering_hash_bytes(&desc, lir.as_deref()) == lowered
    }

    /// The directory of the lowering
    pub fn lowering_dir(&self) -> &Path {
        self.description
            .parent()
            .expect("the lowering is a file in a directory")
    }
}

/// A runner process with no models compiled in: `warpspec __runner` runs installed models only
pub struct NoModels;

impl tla_gpu_host::Registry for NoModels {
    const NAMES: &'static [&'static str] = &[];

    fn with<F: tla_gpu_host::WithModel>(name: &str, _: F) -> Result<F::Out> {
        Err(tla_gpu_host::generated::unknown_model(name, Self::NAMES))
    }
}

/// `warpspec __runner [--model MODEL --description JSON [--code-cache DIR]] -- ARGS`: the
/// host drivers in this process, run as a runner rustc built would be with ARGS, over the
/// model the JIT compiles from the generated MODEL described by JSON, or reads from the
/// warpspec cache DIR's code cache. It is named by MODEL's source, so a checkpoint resumes
/// under either CPU backend. Errors print as a runner's do, so `warpspec check` reads them the
/// same way
pub fn runner_main(
    installed: Option<ZeroModel>,
    cache: Option<PathBuf>,
    args: Vec<OsString>,
) -> ExitCode {
    let run = || -> Result<()> {
        color_eyre::install()?;
        if let Some(ZeroModel { model, description }) = &installed {
            let code = cache
                .as_deref()
                .map(code_cache::CodeCache::new)
                .transpose()
                .map_err(|e| eyre!(e))?;
            jit::install(model, description, code.as_ref())?;
        }
        let argv = std::iter::once(OsString::from("warpspec-runner")).chain(args);
        tla_gpu_host::main_from::<NoModels, _, _>(argv)
    };
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            // as a `fn main() -> Result` runner prints its error
            eprintln!("Error: {e:?}");
            ExitCode::from(1)
        }
    }
}

#[cfg(test)]
mod tests {
    /// The CPU lowering refuses past the width the model ABI's drivers hold, and no narrower
    #[test]
    fn the_lowering_and_the_drivers_agree_on_the_widest_state() {
        assert_eq!(
            warpspec_lir::cpu::MAX_WORDS,
            tla_gpu_host::model_abi::MAX_WORDS
        );
    }

    /// A GPU search stopped at `INIT_ERROR` says what the CPU drivers say there, so the CLI
    /// reads both as the same error
    #[test]
    fn the_gpu_and_the_drivers_name_the_init_view_error_alike() {
        assert_eq!(
            warpspec_lir::meta::INIT_VIEW_ERROR,
            tla_gpu_host::generated::INIT_VIEW_ERROR
        );
    }
}
