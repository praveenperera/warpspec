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
<<<<<<< HEAD
    proc::install_signal_handlers();
    let cmd = match request::parse() {
        Ok(cmd) => cmd,
        Err(code) => return code,
    };
    match cmd {
        Cmd::Conform(args) => conform::run(*args),
        Cmd::Gen(args) => commands::finish(generate::run(*args)),
        Cmd::Cache(args) => commands::cache::run(args),
        Cmd::Doctor(args) => commands::doctor::run(args),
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
||||||| 3e86a7b80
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
=======
    cli::run()
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
}
