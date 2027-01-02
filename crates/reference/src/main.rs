//! The warpspec check with each model built by rustc in the JIT's place
//!
//! Differential tests run this binary beside `warpspec`. It compiles the product's own sources,
//! so startup, lowering, claim binding and the report are the same code, and the two can differ
//! only in how the compiled model ran. Nothing here is part of `warpspec`: no package depends on
//! this one and it is never published

use std::process::ExitCode;

mod config;
mod engine;
// tests that build a package by hand mount this too, and use the rest of it
#[allow(dead_code)]
mod rustc;
mod sources;
mod store;

// the product's JIT and its code cache stay unused behind the rustc engine
#[allow(dead_code)]
#[path = "../../../src"]
pub mod product {
    pub(crate) mod atomic;
    pub(crate) mod cache;
    pub(crate) mod cli;
    pub(crate) mod commands;
    pub(crate) mod conform;
    pub mod device;
    pub(crate) mod dispatch;
    pub(crate) mod download;
    #[path = "gen.rs"]
    pub(crate) mod generate;
    pub(crate) mod install;
    pub(crate) mod java;
    pub(crate) mod nvrtc;
    pub(crate) mod pcal;
    pub(crate) mod progress;
    pub(crate) mod report;
    pub(crate) mod request;
    pub mod runner;
    pub(crate) mod sany;
    pub(crate) mod sany_xml;
    pub(crate) mod tlc;
    pub(crate) mod trap;
    pub(crate) mod upgrade;
}
pub(crate) use product::runner::proc;
pub(crate) use product::*;

fn main() -> ExitCode {
    cli::run()
}
