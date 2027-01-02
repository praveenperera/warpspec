//! Benchmarks of the `warpspec check` command against a pinned release

pub mod cli;
pub mod host;

use clap::Subcommand;
use color_eyre::eyre::Result;

use crate::bench::host::RepoRoot;

#[derive(Debug, Subcommand)]
pub enum BenchCommand {
    /// Time `warpspec check` against a pinned release on the cases in specs/bench/cases.toml
    Cli(cli::CliBenchArgs),
    /// List the regression models that ran on the JIT in a pinned release and no longer do
    JitCoverage(cli::JitCoverageArgs),
}

/// Dispatches one `bench` subcommand
pub fn run(root: &RepoRoot, command: BenchCommand) -> Result<()> {
    match command {
        BenchCommand::Cli(args) => cli::run(root, args),
        BenchCommand::JitCoverage(args) => cli::jit_coverage(root, args),
    }
}
