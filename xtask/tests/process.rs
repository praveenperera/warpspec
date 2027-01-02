//! Child processes run under a time limit

use std::os::unix::process::ExitStatusExt;
use std::path::Path;
use std::process::{Child, Command};
use std::time::{Duration, Instant};

use xtask::util::{Waited, capture, capture_merged};

#[test]
fn a_limited_run_returns_its_output() {
    let mut cmd = Command::new("sh");
    cmd.args(["-c", "echo out; echo err >&2"]);
    let Waited::Done(c) = capture(&mut cmd, Some(Duration::from_secs(10))).unwrap() else {
        panic!("timed out")
    };
    assert!(c.status.success());
    assert_eq!((c.stdout.as_str(), c.stderr.as_str()), ("out\n", "err\n"));
}

#[test]
fn the_limit_covers_what_the_child_left_holding_its_pipes() {
    // the child exits at once, but the sleep it started keeps stdout open
    for merged in [false, true] {
        let mut cmd = Command::new("sh");
        cmd.args(["-c", "sleep 30 & echo started"]);
        let start = Instant::now();
        let timed_out = if merged {
            matches!(
                capture_merged(&mut cmd, Some(Duration::from_millis(500))).unwrap(),
                Waited::TimedOut
            )
        } else {
            matches!(
                capture(&mut cmd, Some(Duration::from_millis(500))).unwrap(),
                Waited::TimedOut
            )
        };
        assert!(timed_out, "merged {merged}");
        assert!(
            start.elapsed() < Duration::from_secs(10),
            "merged {merged}: {:?}",
            start.elapsed()
        );
    }
}

/// Starts this binary's test `name` again, which runs `script` under a limit, and gives the
/// process whose id the script writes to `$1`. Without a result, this is that inner run
fn started(name: &str, script: &str) -> Option<(Child, libc::pid_t)> {
    const INNER: &str = "XTASK_SIGNALED_PIDFILE";
    if let Some(pidfile) = std::env::var_os(INNER) {
        let mut cmd = Command::new("sh");
        cmd.args(["-c", script, "sh"]).arg(pidfile);
        let _ = capture(&mut cmd, Some(Duration::from_secs(60)));
        return None;
    }
    let dir = tempfile::tempdir().unwrap();
    let pidfile = dir.path().join("child.pid");
    let mut inner = Command::new(std::env::current_exe().unwrap())
        .args(["--exact", name])
        .env(INNER, &pidfile)
        .spawn()
        .unwrap();
    let Some(child) = written(&pidfile) else {
        inner.kill().unwrap();
        let status = inner.wait().unwrap();
        panic!("no child started: {status:?}");
    };
    Some((inner, child))
}

/// The process id that appears in `pidfile`
fn written(pidfile: &Path) -> Option<libc::pid_t> {
    let start = Instant::now();
    while start.elapsed() < Duration::from_secs(20) {
        let text = std::fs::read_to_string(pidfile).unwrap_or_default();
        if let Ok(pid) = text.trim().parse() {
            return Some(pid);
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    None
}

/// Sends `signal` to the process that runs `child`, and fails if `child` stays
fn child_ends_with(mut inner: Child, signal: libc::c_int, child: libc::pid_t) {
    // SAFETY: a signal to the child this test started
    unsafe { libc::kill(inner.id() as libc::pid_t, signal) };
    let status = inner.wait().unwrap();
    assert_eq!(status.signal(), Some(signal), "{status:?}");
    // init reaps it
    let start = Instant::now();
    // SAFETY: kill(2) with signal 0 only asks whether the process exists
    while unsafe { libc::kill(child, 0) } == 0 {
        assert!(
            start.elapsed() < Duration::from_secs(10),
            "{child} outlived the signal"
        );
        std::thread::sleep(Duration::from_millis(20));
    }
}

#[test]
fn a_signal_to_xtask_kills_its_limited_children() {
    // a limited child runs in its own process group, which the terminal's Ctrl-C misses
    let holding_a_sleep = "sleep 60 & echo $! > \"$1\"; wait";
    let test = "a_signal_to_xtask_kills_its_limited_children";
    if let Some((inner, sleep)) = started(test, holding_a_sleep) {
        child_ends_with(inner, libc::SIGINT, sleep);
    }
}

#[cfg(target_os = "linux")]
#[test]
fn a_limited_child_ends_with_an_xtask_that_could_not_stop_it() {
    let test = "a_limited_child_ends_with_an_xtask_that_could_not_stop_it";
    if let Some((inner, child)) = started(test, "echo $$ > \"$1\"; exec sleep 60") {
        child_ends_with(inner, libc::SIGKILL, child);
    }
}

#[test]
fn a_timed_out_child_gets_sigterm_before_sigkill() {
    // warpspec kills the compiler and runner groups it started on SIGTERM, which an
    // immediate SIGKILL would leave running
    let dir = tempfile::tempdir().unwrap();
    let marker = dir.path().join("cleaned");
    let mut cmd = Command::new("sh");
    cmd.args([
        "-c",
        "trap 'echo cleaned > \"$1\"; exit 0' TERM; sleep 60 & wait",
        "sh",
    ])
    .arg(&marker);
    let start = Instant::now();
    let waited = capture(&mut cmd, Some(Duration::from_millis(300))).unwrap();
    assert!(matches!(waited, Waited::TimedOut));
    assert!(marker.exists(), "the child's TERM trap never ran");
    assert!(
        start.elapsed() < Duration::from_secs(10),
        "{:?}",
        start.elapsed()
    );
}
