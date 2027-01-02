//! The one way a suite starts the runner

use std::process::Command;

/// `warpspec-host`, with no stack backtrace in what it prints, whatever the caller's environment
/// asks of Rust programs: CI sets `RUST_BACKTRACE`, and a backtrace names the types of the
/// build, not what the run found
pub fn warpspec_host() -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec-host"));
    cmd.env("RUST_BACKTRACE", "0").env_remove("RUST_LIB_BACKTRACE");
    cmd
}
