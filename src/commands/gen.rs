use clap::{Args, ValueEnum};
use std::path::PathBuf;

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
    /// Write the verified intermediate code to FILE
    #[arg(long, value_name = "FILE")]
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
    /// Width of open-ended integers
    #[arg(long,value_parser=clap::value_parser!(u32).range(1..=32))]
    pub int_bits: Option<u32>,
    /// Use TLC integer bounds and overflow checks
    #[arg(long, conflicts_with = "int_bits")]
    pub tlc_ints: bool,
    /// Words per unbounded sequence
    #[arg(long,value_parser=clap::value_parser!(u32).range(1..=16))]
    pub seq_words: Option<u32>,
    /// Capacity of unbounded sparse sets
    #[arg(long,value_parser=clap::value_parser!(u32).range(1..=64))]
    pub set_cap: Option<u32>,
    /// Skip liveness, initial-state and [][A]_v PROPERTY checks (retaining only []P invariants)
    #[arg(long)]
    pub skip_liveness: bool,
    /// Cache directory for compiled code
    #[arg(long)]
    pub cache_dir: Option<PathBuf>,
    /// Maximum generated Rust size in MiB, zero for no limit
    #[arg(long)]
    pub max_code_mb: Option<u64>,
    /// Limit the number of lowered temporaries, zero for no limit
    #[arg(long)]
    pub max_temps: Option<u64>,
    /// Reserve one extra element in sequences capped by a constraint
    #[arg(long)]
    pub seq_cap_room: bool,
}
