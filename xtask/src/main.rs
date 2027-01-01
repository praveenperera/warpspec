use std::process::ExitCode;

mod continuous;
use xtask::bench::host::ChildFailed;

fn main() -> ExitCode {
    if let Err(report) = color_eyre::install() {
        eprintln!("{report:?}");
        return ExitCode::FAILURE;
    }

    match continuous::dispatch() {
        Ok(code) => code,
        // a failed child keeps its own exit status, as the scripts' `set -e` and `exec` did
        Err(report) => match report.downcast_ref::<ChildFailed>() {
            Some(failed) => {
                eprintln!("{failed}");
                ExitCode::from(failed.exit_code())
            }
            None => {
                eprintln!("Error: {report:?}");
                ExitCode::FAILURE
            }
        },
    }
}
