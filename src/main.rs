//! Check a specification from a single interpreter startup
mod dispatch;
mod download;
mod java;
mod jvm;
mod pcal;
mod proc;
mod report;
mod request;
mod sany;
mod sany_xml;
mod tlc;
mod upgrade;
mod zero_rustc;

use dispatch::tlc_check as check;
use request::{Cmd, Cpu};
use std::process::ExitCode;

fn main() -> ExitCode {
    let cmd = match request::parse() {
        Ok(cmd) => cmd,
        Err(code) => return code,
    };
    match cmd {
        Cmd::Upgrade(a) => upgrade::run(&a),
        Cmd::Pcal(p) => pcal::run(&p),
        Cmd::Sany(a) => sany::main(&a.args, sany::Search::Warpspec),
        Cmd::Java(a) => java::main(&a.args),
        Cmd::Tlc(a) => tlc::main(
            &a.args,
            &java::ModulePath::default(),
            &jvm::JvmProperties::default(),
        ),
        Cmd::Check(args) => dispatch::check(args.into_request()),
    }
}
