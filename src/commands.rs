pub(crate) mod cache;
pub(crate) mod doctor;
#[path = "commands/gen.rs"]
pub(crate) mod generate;

use std::process::ExitCode;

pub(crate) fn finish(result: color_eyre::Result<()>) -> ExitCode {
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e:#}");
            ExitCode::FAILURE
        }
    }
}
