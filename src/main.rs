#![warn(
    clippy::rest_pat_in_fully_bound_structs,
    clippy::unnecessary_self_imports,
    clippy::fn_params_excessive_bools
)]
//! Check a specification from a single interpreter startup
mod atomic;
mod cache;
mod commands;
mod conform;
pub mod device;
mod dispatch;
mod download;
#[path = "gen.rs"]
mod generate;
mod install;
mod java;
mod pcal;
mod progress;
mod report;
mod request;
pub mod runner;
pub(crate) use runner::proc;
mod sany;
mod sany_xml;
mod tlc;
mod upgrade;

use request::Cmd;
use std::process::ExitCode;

fn main() -> ExitCode {
    proc::install_signal_handlers();
    let cmd = match request::parse() {
        Ok(cmd) => cmd,
        Err(code) => return code,
    };
    match cmd {
        Cmd::Conform(args) => conform::run(*args),
        Cmd::Gen(args) => commands::finish(generate::run(*args)),
        Cmd::Cache(args) => commands::finish(commands::cache::run(args)),
        Cmd::Doctor(args) => commands::finish(commands::doctor::run(args)),
        Cmd::Upgrade(a) => upgrade::run(&a),
        Cmd::Pcal(p) => pcal::run(&p),
        Cmd::Sany(a) => sany::main(&a.args, sany::Search::Warpspec),
        Cmd::Java(a) => java::main(&a.args),
        Cmd::Tlc(a) => tlc::main(
            &a.args,
            &java::ModulePath::default(),
            &warpspec_interp::JvmProperties::default(),
        ),
        Cmd::Check(args) => match args.try_into_request() {
            Ok(req) => dispatch::check(req),
            Err(err) => request::show_usage_error(&err),
        },
    }
}
