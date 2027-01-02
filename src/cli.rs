//! Run the command line this process was given
use crate::request::{self, Cmd};
use crate::{commands, conform, dispatch, generate, java, pcal, proc, sany, tlc, upgrade};
use std::process::ExitCode;

pub(crate) fn run() -> ExitCode {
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
