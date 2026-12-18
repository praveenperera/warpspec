//! Repository automation for warpspec, run as `cargo xtask <task>` (see `cargo xtask --help`);
//! the library half exists so the integration tests can drive the same code the binary runs

pub mod arch;
mod audit;
mod audit_shards;
pub mod bench;
pub mod build;
pub mod cli;
pub mod fuzz;
// `gen` is a reserved word in edition 2024
#[path = "gen.rs"]
pub mod generate;
pub mod gpu_run;
pub mod package_check;
pub mod package_smoke;
pub mod ptx_sweep;
pub mod publish;
pub mod scan;
pub mod submit;
pub mod tlc;
pub mod tlc_cache;
pub mod util;
pub mod verify;

mod check_sweep;
mod ids;
mod maintenance;
mod profile;
