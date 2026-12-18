//! Capture external command results
use std::process::{Command, Output};

pub fn output(command: &mut Command) -> std::io::Result<Output> {
    command.output()
}
