//! Workspace-internal standalone CLI wrapper for `warpspec-gen`

use std::process::ExitCode;

fn main() -> ExitCode {
    let _ = color_eyre::install();
    warpspec_gen::run_cli(std::env::args_os())
}
