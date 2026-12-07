//! Live progress on long runs: `warpspec check` on stderr, and `warpspec tlc`'s progress
//! messages, framed as TLC's `-tool` frames them, before the closing messages

#[path = "support/harness.rs"]
mod harness;

use std::process::{Command, Output};

use harness::{json, repo, stdout, warpspec};

/// A search of Grid's 1.6 million states runs past many reports this often
const INTERVAL: &str = "0.05";

fn tlc(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .arg("tlc")
        .args(args)
        .env("WARPSPEC_CACHE_DIR", harness::cache_dir())
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_PROGRESS_INTERVAL", INTERVAL)
        .current_dir(repo())
        .output()
        .expect("run warpspec tlc")
}

/// The `-tool` frames of `out`, as (code, text), with nothing outside them
fn frames(out: &str) -> Vec<(u16, String)> {
    let mut frames = Vec::new();
    let mut lines = out.lines();
    while let Some(line) = lines.next() {
        let head = line
            .strip_prefix("@!@!@STARTMSG ")
            .and_then(|l| l.strip_suffix(" @!@!@"))
            .unwrap_or_else(|| panic!("a line outside a frame: {line:?}\n{out}"));
        let code: u16 = head
            .split(':')
            .next()
            .and_then(|c| c.parse().ok())
            .expect("a code");
        let end = format!("@!@!@ENDMSG {code} @!@!@");
        let text: Vec<&str> = lines.by_ref().take_while(|l| *l != end).collect();
        frames.push((code, text.join("\n")));
    }
    frames
}

/// The counts of a `Progress(depth) at ...: G states generated (...), D distinct states found
/// (...), Q states left on queue.` message
fn progress_counts(text: &str) -> (u64, u64, u64) {
    let (_, rest) = text.split_once(": ").expect("a timestamp then the counts");
    let num = |s: &str| {
        s.replace(',', "")
            .parse::<u64>()
            .unwrap_or_else(|_| panic!("{s:?} in {text}"))
    };
    let words: Vec<&str> = rest.split(' ').collect();
    assert_eq!(words[1..3], ["states", "generated"], "{text}");
    let distinct = words
        .iter()
        .position(|w| *w == "distinct")
        .expect("distinct")
        - 1;
    let queue = words.iter().position(|w| *w == "left").expect("left") - 2;
    (num(words[0]), num(words[distinct]), num(words[queue]))
}

#[test]
fn tool_reports_progress_in_tlcs_frames_and_order() {
    let out = tlc(&["-tool", "-workers", "1", "cli/tests/specs/tlc/Grid"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    let f = frames(&text);
    let codes: Vec<u16> = f.iter().map(|(c, _)| *c).collect();
    // the messages before the search print with the first report, in TLC's order
    assert_eq!(
        codes[..8],
        [2262, 2187, 2220, 2219, 2185, 2189, 2190, 2200],
        "{codes:?}"
    );
    assert!(
        f[6].1
            .starts_with("Finished computing initial states: 1 distinct state generated at "),
        "{:?}",
        f[6]
    );
    // under -tool TLC repeats its last report before its totals
    let tail = &codes[codes.len() - 5..];
    assert_eq!(tail, [2193, 2200, 2199, 2194, 2186], "{codes:?}");
    let reports: Vec<&String> = f
        .iter()
        .filter(|(c, _)| *c == 2200)
        .map(|(_, t)| t)
        .collect();
    assert!(reports.len() >= 3, "{codes:?}");
    for r in &reports {
        assert!(r.starts_with("Progress("), "{r}");
        assert!(r.ends_with(" states left on queue."), "{r}");
    }
    // the counts only grow, and the last report is the search's totals
    let counts: Vec<(u64, u64, u64)> = reports.iter().map(|r| progress_counts(r)).collect();
    assert!(
        counts
            .windows(2)
            .all(|w| w[0].0 <= w[1].0 && w[0].1 <= w[1].1),
        "{counts:?}"
    );
    // the last is the search's totals, which TLC's closing message gives too
    let (generated, distinct, queue) = *counts.last().expect("a report");
    assert_eq!(queue, 0);
    assert_eq!(
        f[f.len() - 3].1,
        format!(
            "{generated} states generated, {distinct} distinct states found, 0 states left on queue."
        )
    );
    // Grid's 201 * 201 * 41 states
    assert_eq!(distinct, 1_656_441);
}

#[test]
fn tool_reports_dfid_progress_after_the_initial_states() {
    let out = tlc(&[
        "-tool",
        "-workers",
        "1",
        "-dfid",
        "90",
        "cli/tests/specs/tlc/Grid",
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    let f = frames(&text);
    let codes: Vec<u16> = f.iter().map(|(c, _)| *c).collect();
    // as TLC does, the initial states are announced once, before the first report
    assert_eq!(
        codes[..7],
        [2262, 2271, 2220, 2219, 2185, 2208, 2206],
        "{codes:?}"
    );
    assert_eq!(codes.iter().filter(|c| **c == 2208).count(), 1, "{codes:?}");
    assert_eq!(
        f[5].1, "Finished computing initial states: 1 distinct state generated.",
        "{codes:?}"
    );
    let tail = &codes[codes.len() - 3..];
    assert_eq!(tail, [2206, 2204, 2186], "{codes:?}");
}

#[test]
fn plain_tlc_prints_progress_lines_before_the_verdict() {
    let out = tlc(&["-workers", "1", "cli/tests/specs/tlc/Grid"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    let lines: Vec<&str> = text.lines().collect();
    let first = lines
        .iter()
        .position(|l| l.starts_with("Progress("))
        .expect("a progress line");
    let verdict = lines
        .iter()
        .position(|l| *l == "Model checking completed. No error has been found.")
        .expect("the verdict");
    assert!(first < verdict, "{text}");
    assert_eq!(lines[first - 2], "Computing initial states...", "{text}");
    // only -tool repeats the last report before the totals
    assert!(
        !lines[verdict..].iter().any(|l| l.starts_with("Progress(")),
        "{text}"
    );
}

#[test]
fn check_shows_progress_on_stderr_unless_json_or_quiet() {
    let args = [
        "check",
        "cli/tests/specs/tlc/Grid.tla",
        "--cpu",
        "--threads",
        "1",
    ];
    let run = |extra: &[&str]| {
        warpspec(&[&args[..], extra].concat())
            .env("WARPSPEC_PROGRESS_INTERVAL", INTERVAL)
            .output()
            .expect("run warpspec check")
    };
    let shown = run(&[]);
    assert_eq!(shown.status.code(), Some(0), "{}", stdout(&shown));
    let err = String::from_utf8_lossy(&shown.stderr);
    // stderr is a pipe, so each report is a line of its own
    let lines: Vec<&str> = err
        .lines()
        .filter(|l| l.starts_with("progress: depth "))
        .collect();
    assert!(lines.len() >= 2, "{err}");
    assert!(
        lines
            .iter()
            .all(|l| l.contains(" states generated, ") && l.contains(" on queue (")),
        "{err}"
    );
    // the runner's own progress lines never reach the output
    assert!(!err.contains("warpspec-progress"), "{err}");
    assert!(!stdout(&shown).contains("progress"), "{}", stdout(&shown));

    for quiet in ["--json", "--quiet"] {
        let out = run(&[quiet]);
        assert_eq!(out.status.code(), Some(0));
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!err.contains("progress:"), "{quiet}: {err}");
        if quiet == "--json" {
            assert_eq!(json(&out)["stats"]["distinct"], 1_656_441);
        }
    }
}

/// A caller that reads all of stdout before stderr, with stderr a small pipe, still gets
/// the report: progress lines that fill the pipe block only the reporter, not the verdict
#[cfg(target_os = "linux")]
#[test]
fn a_full_stderr_pipe_does_not_hold_back_the_report() {
    use std::io::Read;
    use std::os::fd::AsRawFd;
    use std::process::Stdio;
    use std::sync::mpsc;
    use std::time::Duration;

    let (_unread, err) = std::io::pipe().expect("a pipe");
    // a page of room fills after a few dozen progress lines
    // SAFETY: fcntl on a pipe descriptor this function owns
    let sized = unsafe { libc::fcntl(err.as_raw_fd(), libc::F_SETPIPE_SZ, 4096) };
    assert!(sized >= 4096, "F_SETPIPE_SZ failed");
    let mut child = warpspec(&[
        "check",
        "cli/tests/specs/tlc/Grid.tla",
        "--cpu",
        "--threads",
        "1",
    ])
    .env("WARPSPEC_PROGRESS_INTERVAL", "0.001")
    .stdout(Stdio::piped())
    .stderr(err)
    .spawn()
    .expect("run warpspec check");
    let mut out = child.stdout.take().expect("stdout");
    let (tx, rx) = mpsc::channel();
    std::thread::spawn(move || {
        let mut text = String::new();
        let _ = out.read_to_string(&mut text);
        let _ = tx.send(text);
    });
    let text = rx.recv_timeout(Duration::from_secs(120));
    // the progress thread may still sit on the full pipe, so the process is ended either way
    let _ = child.kill();
    let _ = child.wait();
    let Ok(text) = text else {
        panic!("warpspec check never finished its report with stderr full");
    };
    assert!(text.contains("No error has been found"), "{text}");
}
