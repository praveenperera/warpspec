//! Check a specification from a single interpreter startup
mod atomic;
mod cache;
mod cli;
mod commands;
mod conform;
pub mod device;
mod dispatch;
mod download;
mod engine;
#[path = "gen.rs"]
mod generate;
mod install;
mod java;
mod nvrtc;
mod pcal;
mod progress;
mod report;
mod request;
pub mod runner;
pub(crate) use runner::proc;
mod sany;
mod sany_xml;
mod tlc;
mod trap;
mod upgrade;

use std::process::ExitCode;

fn main() -> ExitCode {
    cli::run()
}
