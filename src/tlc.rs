//! TLC command-line entry point
use crate::{Cpu, java::ModulePath, jvm::JvmProperties};
use std::{ffi::OsString, path::PathBuf, process::ExitCode};
pub fn main(args: &[OsString], path: &ModulePath, jvm: &JvmProperties) -> ExitCode {
    let mut opts = warpspec_interp::Options {
        libs: path.dirs().collect(),
        jvm: jvm.to_sema(),
        ..Default::default()
    };
    let mut cfg = None;
    let mut spec = None;
    let mut args = args.iter();
    while let Some(a) = args.next() {
        match a.to_str() {
            Some("-deadlock") => opts.no_deadlock = true,
            Some("-config") => {
                let Some(file) = args.next() else {
                    eprintln!("-config requires a file");
                    return ExitCode::FAILURE;
                };
                cfg = Some(PathBuf::from(file));
            }
            Some("-workers") => match args
                .next()
                .and_then(|v| v.to_str()?.parse::<std::num::NonZeroU32>().ok())
            {
                Some(n) => opts.workers = n.get(),
                None => return ExitCode::FAILURE,
            },
            Some(s) if !s.starts_with('-') && spec.is_none() => spec = Some(PathBuf::from(a)),
            _ => {
                eprintln!("unsupported TLC argument: {}", a.display());
                return ExitCode::FAILURE;
            }
        }
    }
    let Some(mut spec) = spec else {
        return ExitCode::FAILURE;
    };
    if spec.extension().is_none() {
        spec.set_extension("tla");
    }
    crate::check(
        path.find(&spec),
        cfg,
        opts,
        Cpu::Auto,
        false,
        (false, false),
        Default::default(),
    )
}
