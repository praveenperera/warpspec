//! Run growth regressions with process limits on Linux

use std::ffi::OsStr;
use std::process::Command;

/// Stop the child before an expansion regression exhausts memory on the build host
pub fn limited(program: impl AsRef<OsStr>) -> Command {
    if cfg!(target_os = "linux") {
        let mut cmd = Command::new("sh");
        cmd.args([
            "-c",
            r#"ulimit -c 0 && ulimit -v 1048576 && exec timeout 15s "$@""#,
            "check",
        ])
        .arg(program);
        cmd
    } else {
        Command::new(program)
    }
}
