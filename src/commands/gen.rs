use clap::{Args, ValueEnum};
use std::path::{Path, PathBuf};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, ValueEnum, serde::Serialize)]
#[serde(rename_all = "lowercase")]
pub(crate) enum Target {
    #[value(alias = "rs")]
    Rust,
    Lir,
    /// GPU-target LIR with its companion Rust source
    #[serde(rename = "gpu-lir")]
    GpuLir,
    #[value(alias = "metal")]
    Msl,
    Cuda,
    #[value(alias = "jit")]
    Wscode,
}

#[derive(Args)]
pub(crate) struct Gen {
    /// Root TLA+ module
    pub spec: PathBuf,
    /// TLC configuration
    pub cfg: PathBuf,
    /// Rust file or directory for selected targets
    pub out: PathBuf,
    /// Output formats, separated by commas or repeated
    #[arg(long, alias = "emit", value_delimiter = ',', default_value = "rust")]
    pub target: Vec<Target>,
    /// Write the verified intermediate code to FILE, which ends in .lir
    #[arg(long, value_name = "FILE", value_parser = lir_file)]
    pub emit_lir: Option<PathBuf>,
    /// Write Metal source to FILE
    #[arg(long, value_name = "FILE")]
    pub emit_msl: Option<PathBuf>,
    /// Write CUDA source to FILE
    #[arg(long, value_name = "FILE")]
    pub emit_cuda: Option<PathBuf>,
    /// Write a native image to FILE
    #[arg(long, value_name = "FILE")]
    pub emit_wscode: Option<PathBuf>,
    /// Set the output manifest path
    #[arg(long, value_name = "FILE")]
    pub manifest: Option<PathBuf>,
    /// Extra module search directory, repeatable
    #[arg(long = "lib", value_parser = crate::request::library_dir)]
    pub libs: Vec<PathBuf>,
    #[command(flatten)]
    pub limits: crate::request::limits::Limits,
    /// Skip liveness, initial-state and [][A]_v PROPERTY checks (retaining only []P invariants)
    #[arg(long)]
    pub skip_liveness: bool,
    /// Cache directory for compiled code
    #[arg(long)]
    pub cache_dir: Option<PathBuf>,
}

/// Names the intermediate code, which readers find by its extension
fn lir_file(path: &str) -> Result<PathBuf, String> {
    let path = PathBuf::from(path);
    let null = path == Path::new("/dev/null");
    if null || path.extension().is_some_and(|e| e == "lir") {
        Ok(path)
    } else {
        Err(format!("{} does not end in .lir", path.display()))
    }
}
