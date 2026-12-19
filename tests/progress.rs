//! Live progress on long runs: `warpspec check` on stderr, and `warpspec tlc`'s progress
//! messages, framed as TLC's `-tool` frames them, before the closing messages

#[path = "support/harness.rs"]
mod harness;

use std::process::{Command, Output};
use std::time::Duration;

use harness::{json, repo, stdout, wait_for_exit, warpspec};

/// The compiled Grid search can finish in under 100 ms with a warm cache
const WARM_GRID_INTERVAL: &str = "0.005";
const INTERVAL: &str = "0.05";

fn tlc(args: &[&str], interval: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .arg("tlc")
        .args(args)
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_PROGRESS_INTERVAL", interval)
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
        let mut text = Vec::new();
        loop {
            let line = lines.next().unwrap_or_else(|| panic!("missing {end}"));
            if line == end {
                break;
            }
            text.push(line);
        }
        frames.push((code, text.join("\n")));
    }
    assert!(!frames.is_empty(), "no TLC frames");
    frames
}

#[test]
fn incomplete_progress_frames_fail() {
    let head = "@!@!@STARTMSG 2187:0 @!@!@";
    assert_eq!(
        frames(&format!("{head}\nsearch\n@!@!@ENDMSG 2187 @!@!@")),
        [(2187, "search".into())]
    );
    for bad in ["", head, &format!("{head}\nsearch\n@!@!@ENDMSG 1000 @!@!@")] {
        assert!(
            std::panic::catch_unwind(|| frames(bad)).is_err(),
            "accepted {bad:?}"
        );
    }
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
    let words: Vec<&str> = rest
        .split(' ')
        .map(|word| word.trim_end_matches(','))
        .collect();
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
    // let the cold interpreter report before a compiled search starts again at Init
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(["tlc", "-tool", "-workers", "1", "tests/specs/tlc/Grid"])
        .current_dir(repo())
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_PROGRESS_INTERVAL", INTERVAL)
        .env_remove("WARPSPEC_TIER0")
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env("WARPSPEC_TIER0_MAX_MS", "500")
        .env("WARPSPEC_TIER0_MAX_STATES", "1000000")
        .env("WARPSPEC_TIER0_RACE", "off")
        .output()
        .unwrap();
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
    // TLC opens once. Counts can restart only after an explicit handoff
    assert_eq!(codes.iter().filter(|c| **c == 2187).count(), 1, "{codes:?}");
    assert!(f[1].1.contains("interpreter"), "{text}");
    assert_eq!(
        f.iter()
            .filter(|(code, msg)| *code == 1000
                && msg.starts_with("Search restarted on the Cranelift JIT."))
            .count(),
        1,
        "{text}"
    );
    let mut previous = (0, 0, 0);
    for (code, msg) in &f {
        if *code == 1000 && msg.starts_with("Search restarted on the ") {
            previous = (0, 0, 0);
        } else if *code == 2200 {
            let counts = progress_counts(msg);
            assert!(counts.0 >= previous.0 && counts.1 >= previous.1, "{text}");
            previous = counts;
        }
    }
    // the last is the search's totals, which TLC's closing message gives too
    let (generated, distinct, queue) = previous;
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
    let out = tlc(
        &[
            "-tool",
            "-workers",
            "1",
            "-dfid",
            "90",
            "tests/specs/tlc/Grid",
        ],
        INTERVAL,
    );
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
    let out = tlc(
        &["-workers", "1", "tests/specs/tlc/Grid"],
        WARM_GRID_INTERVAL,
    );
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
        "tests/specs/tlc/Grid.tla",
        "--cpu",
        "--threads",
        "1",
    ];
    let run = |extra: &[&str]| {
        warpspec(&[&args[..], extra].concat())
            .env("WARPSPEC_PROGRESS_INTERVAL", WARM_GRID_INTERVAL)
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
    assert!(!err.contains("Search restarted"), "{err}");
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

    for backend in ["jit", harness::AUTO_COLD] {
        let (mut unread, err) = std::io::pipe().expect("a pipe");
        // a page of room fills after a few dozen progress lines
        // SAFETY: fcntl on a pipe descriptor this function owns
        let sized = unsafe { libc::fcntl(err.as_raw_fd(), libc::F_SETPIPE_SZ, 4096) };
        assert!(sized >= 4096, "F_SETPIPE_SZ failed");
        let mut child = warpspec(&[
            "check",
            "tests/specs/tlc/Grid.tla",
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
        ])
        .env("WARPSPEC_PROGRESS_INTERVAL", "0.0002")
        .env("WARPSPEC_TIER0_RACE", "off")
        .env("WARPSPEC_TIER0_MAX_STATES", "500000")
        .env("WARPSPEC_TIER0_MAX_MS", "1000")
        .stdout(Stdio::piped())
        .stderr(err)
        .spawn()
        .expect("run warpspec check");
        let status = wait_for_exit(&mut child, Duration::from_secs(30));
        let mut text = String::new();
        child
            .stdout
            .take()
            .unwrap()
            .read_to_string(&mut text)
            .unwrap();
        let mut log = String::new();
        unread.read_to_string(&mut log).unwrap();
        assert_eq!(status.code(), Some(0), "{backend}: {text}\n{log}");
        assert!(text.contains("No error has been found"), "{text}");
        assert!(text.contains("Cranelift JIT"), "{text}");
        assert!(text.contains("1656441 distinct states found"), "{text}");
        assert!(log.len() >= 3900, "{backend}: {log}");
        assert_eq!(
            log.contains("[interpreter]"),
            backend == harness::AUTO_COLD,
            "{log}"
        );
    }
}

/// Run a private copy so the long search can use a larger bound
fn model(name: &str, dir: &std::path::Path, n: u32) -> std::path::PathBuf {
    let source = repo().join(match name {
        "Grid" => "tests/specs/tlc/Grid",
        "SymView" => "tests/specs/tier0/SymView",
        _ => unreachable!(),
    });
    let spec = dir.join(name).with_extension("tla");
    std::fs::copy(source.with_extension("tla"), &spec).unwrap();
    let cfg = std::fs::read_to_string(source.with_extension("cfg")).unwrap();
    let bound = if name == "Grid" { 200 } else { 100 };
    std::fs::write(
        spec.with_extension("cfg"),
        cfg.replace(&format!("N = {bound}"), &format!("N = {n}")),
    )
    .unwrap();
    spec
}

/// Extend the cycle so that even optimized builds report progress after Init
fn live_tlc(name: &str, tool: bool, user_file: bool) -> (String, String) {
    use std::fs::{File, copy, read_to_string, write};

    let dir = tempfile::tempdir().unwrap();
    let fixtures = repo().join("tests/specs/tlc");
    let cfg = if name == "Prints" {
        "Prints.cfg"
    } else {
        "InitBadInv.cfg"
    };
    copy(fixtures.join(cfg), dir.path().join(cfg)).unwrap();
    let tla = format!("{name}.tla");
    let source = read_to_string(fixtures.join(&tla)).unwrap();
    let (before, next) = source.split_once("Next == ").unwrap();
    let (_, after) = next.split_once('\n').unwrap();
    let after = after.replace("Inv == x < 5", "Inv == x # 5");
    write(
        dir.path().join(tla),
        format!("{before}Next == x' = (x + 1) % 10000\n{after}"),
    )
    .unwrap();
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.current_dir(dir.path())
        .args(["tlc", "-workers", "1", "-config", cfg])
        .env_remove("WARPSPEC_CPU_BACKEND")
        .env_remove("WARPSPEC_TIER0")
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_TIER0_MAX_MS", "10000")
        .env("WARPSPEC_TIER0_MAX_STATES", "20000")
        .env("WARPSPEC_PROGRESS_INTERVAL", "0.001");
    if name == "InitBad" {
        cmd.arg("-continue").env("WARPSPEC_CPU_BACKEND", "interp");
    }
    if tool {
        cmd.arg("-tool");
    }
    let file = dir.path().join("user.txt");
    if user_file {
        cmd.arg("-userFile").arg(&file);
    }
    let output = dir.path().join("out");
    let mut child = cmd
        .arg(name)
        .stdout(File::create(&output).unwrap())
        .spawn()
        .unwrap();
    let status = wait_for_exit(&mut child, Duration::from_secs(20));
    let text = read_to_string(output).unwrap();
    assert_eq!(status.code(), Some(0), "{text}");
    let (live, _) = text
        .split_once("Model checking completed")
        .expect("verdict");
    assert!(live.contains("CPU (interpreter)"), "{text}");
    assert!(
        live.lines()
            .any(|line| line.starts_with("Progress(") && !line.starts_with("Progress(0)")),
        "{text}"
    );
    assert_eq!(
        text.matches("Computing initial states...").count(),
        1,
        "{text}"
    );
    assert_eq!(
        text.matches("Finished computing initial states:").count(),
        1,
        "{text}"
    );
    (text, read_to_string(file).unwrap_or_default())
}

#[test]
fn live_assume_prints_precede_init_and_are_written_once() {
    let prints = "\"hello\"\n<<1, \"a\">>  TRUE\n";
    for tool in [false, true] {
        for diverted in [false, true] {
            let (text, file) = live_tlc("Prints", tool, diverted);
            let (startup, search) = text.split_once("Computing initial states...").unwrap();
            let (_, startup) = startup.split_once("Starting... (").unwrap();
            assert_eq!(file, if diverted { prints } else { "" });
            assert_eq!(
                startup.matches(prints).count(),
                usize::from(!diverted),
                "{text}"
            );
            assert_eq!(
                text.matches("\"hello\"").count(),
                usize::from(!diverted),
                "{text}"
            );
            assert_eq!(
                text.matches("<<1, \"a\">>").count(),
                usize::from(!diverted),
                "{text}"
            );
            assert!(
                !search.contains("hello") && !search.contains("<<1,"),
                "{text}"
            );
            assert!(
                search.contains("10001 states generated, 10000 distinct states found"),
                "{text}"
            );
            if tool {
                let f = frames(&text.replace(prints, ""));
                let codes: Vec<_> = f
                    .iter()
                    .map(|(code, _)| *code)
                    .filter(|c| *c != 2200)
                    .collect();
                assert_eq!(
                    codes,
                    [
                        2262, 2187, 2220, 2219, 2185, 2189, 2190, 2193, 2199, 2194, 2186
                    ]
                );
            }
        }
    }
}

#[test]
fn live_continue_reports_initial_violations_before_init_totals() {
    for tool in [false, true] {
        let (text, _) = live_tlc("InitBad", tool, false);
        let (_, init) = text.split_once("Computing initial states...").unwrap();
        let (init, search) = init
            .split_once("Finished computing initial states: 2 distinct")
            .unwrap();
        let error = "Invariant Inv is violated by the initial state:\nx = 5";
        assert!(init.contains(error), "{text}");
        assert_eq!(text.matches(error).count(), 1, "{text}");
        assert!(
            search.contains("10002 states generated, 10000 distinct states found"),
            "{text}"
        );
        if tool {
            let codes: Vec<_> = frames(&text)
                .into_iter()
                .map(|(code, _)| code)
                .filter(|c| *c != 2200)
                .collect();
            assert_eq!(
                codes,
                [
                    2262, 2187, 2220, 2219, 2185, 2189, 2107, 2190, 2193, 2199, 2194, 2186
                ]
            );
        }
    }
}

#[test]
fn a_short_compiled_search_explains_the_restart_before_totals() {
    use std::fs::{File, read_to_string};

    for args in [
        &["check", "--cpu", "--threads", "1"][..],
        &["tlc", "-workers", "1"],
        &["tlc", "-tool", "-workers", "1"],
    ] {
        let dir = tempfile::tempdir().unwrap();
        let spec = model("Grid", dir.path(), 22);
        // spend time in the interpreter without increasing the compiled state space
        let source = read_to_string(&spec).unwrap();
        std::fs::write(
            &spec,
            source.replace(
                "0..M\nInit",
                "0..M /\\ (\\A i \\in 1..256 : x + i >= i)\nInit",
            ),
        )
        .unwrap();
        let path = dir.path().join("output");
        let out = File::create(&path).unwrap();
        let mut cmd = harness::tier0(args);
        // a shared file records the order of check's stderr notices and stdout totals
        if args[0] == "check" {
            cmd.stderr(out.try_clone().unwrap());
        } else {
            cmd.stderr(std::process::Stdio::null());
        }
        let mut child = cmd
            .arg(spec)
            .stdout(out)
            .env("WARPSPEC_NO_GPU", "1")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env("WARPSPEC_TIER0_RACE", "off")
            .env("WARPSPEC_TIER0_MAX_MS", "550")
            // force promotion before all 21,689 states even on fast release builds
            .env("WARPSPEC_TIER0_MAX_STATES", "16000")
            .env("WARPSPEC_PROGRESS_INTERVAL", "0.1")
            .spawn()
            .unwrap();
        // a standalone run may still have to hash the full debug binary
        let status = wait_for_exit(&mut child, Duration::from_secs(90));
        let text = read_to_string(path).unwrap();
        assert_eq!(status.code(), Some(0), "{text}");
        let notice = "Search restarted on the Cranelift JIT. Counts start again at Init.";
        assert_eq!(text.matches(notice).count(), 1, "{args:?}: {text}");
        let (before, after) = text.split_once(notice).unwrap();
        assert!(
            before.contains("interpreter")
                && before.contains(if args[0] == "check" {
                    "progress: depth"
                } else {
                    "Progress("
                }),
            "{text}"
        );
        assert!(
            after.contains(
                "62653 states generated, 21689 distinct states found, 0 states left on queue."
            ),
            "{text}"
        );
        if args.contains(&"-tool") {
            assert!(
                frames(&text)
                    .iter()
                    .any(|(code, msg)| *code == 1000 && msg == notice),
                "{text}"
            );
        }
    }
}

#[cfg(unix)]
mod interrupted {
    use super::*;
    use std::fs::{File, read_to_string};
    use std::os::unix::process::ExitStatusExt;
    use std::time::Instant;

    const REFUSAL: &str = "VIEW Snapshot together with SYMMETRY Sym";

    fn generated(line: &str) -> Option<u64> {
        let (before, _) = line.split_once(" states generated")?;
        before
            .split_whitespace()
            .next_back()?
            .replace(',', "")
            .parse()
            .ok()
    }

    /// Wait for two increasing reports in the redirected file before sending SIGTERM
    fn interrupt(mut cmd: Command, tlc: bool, refused: bool) -> String {
        let logs = tempfile::tempdir().unwrap();
        let out = logs.path().join("out");
        let err = logs.path().join("err");
        let live = if tlc { &out } else { &err };
        let mut child = cmd
            .env("WARPSPEC_PROGRESS_INTERVAL", "0.1")
            .env("WARPSPEC_NO_GPU", "1")
            .stdout(File::create(&out).unwrap())
            .stderr(File::create(&err).unwrap())
            .spawn()
            .unwrap();
        let deadline = Instant::now() + Duration::from_secs(8);
        let last = loop {
            let text = read_to_string(live).unwrap();
            let mut reports = text
                .lines()
                .filter(|line| line.starts_with(if tlc { "Progress(" } else { "progress: depth " }))
                .filter_map(generated);
            if let Some(first) = reports.next()
                && let Some(last) = reports.next_back()
                && last > first
                && first > 0
                && (!refused || text.contains(REFUSAL))
            {
                break last;
            }
            if child.try_wait().unwrap().is_some() || Instant::now() >= deadline {
                let _ = child.kill();
                let _ = child.wait();
                panic!(
                    "no advancing search: {}\n{}",
                    read_to_string(&out).unwrap(),
                    read_to_string(&err).unwrap()
                );
            }
            std::thread::sleep(Duration::from_millis(20));
        };
        assert!(child.try_wait().unwrap().is_none());
        // SAFETY: the child has not been reaped
        assert_eq!(unsafe { libc::kill(child.id() as i32, libc::SIGTERM) }, 0);
        let status = wait_for_exit(&mut child, Duration::from_secs(5));
        assert_eq!(status.signal(), Some(libc::SIGTERM), "{status}");
        let text = read_to_string(live).unwrap();
        let partial = text
            .lines()
            .find(|line| line.starts_with("Interpreter interrupted (partial counts"))
            .unwrap_or_else(|| panic!("missing partial counts: {text}"));
        let (total, distinct, queue) = progress_counts(partial);
        assert!(
            total >= last && total >= distinct && distinct >= queue && queue > 0,
            "{text}"
        );
        if refused {
            // SymView is a chain with one new state on each step
            assert_eq!((distinct, queue), (total, 1), "{text}");
        }
        assert!(
            !text.contains("Model checking completed") && !text.contains("Finished in "),
            "{text}"
        );
        if !tlc {
            assert_eq!(read_to_string(out).unwrap(), "");
            assert!(text.contains("[interpreter]"), "{text}");
        }
        assert_eq!(
            text.matches(REFUSAL).count(),
            usize::from(refused),
            "{text}"
        );
        text
    }

    #[test]
    #[cfg(target_os = "linux")]
    fn sigterm_exits_with_a_full_open_pipe_and_preserves_flags() {
        use std::io::{ErrorKind, Write, pipe};
        use std::os::fd::AsRawFd;
        use std::os::unix::fs::OpenOptionsExt;

        let dir = tempfile::tempdir().unwrap();
        let spec = model("Grid", dir.path(), 500);
        let (reader, writer) = pipe().unwrap();
        let fd = writer.as_raw_fd();
        // fill through a separate open file description so the child's pipe stays blocking
        let mut fill = File::options()
            .write(true)
            .custom_flags(libc::O_NONBLOCK)
            .open(format!("/proc/self/fd/{fd}"))
            .unwrap();
        // SAFETY: writer owns fd throughout the test
        let flags = || unsafe { libc::fcntl(fd, libc::F_GETFL) };
        let original = flags();
        assert!(original >= 0 && original & libc::O_NONBLOCK == 0);
        let mut child = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["tlc", "-tool", "-workers", "1"])
            .arg(spec)
            .env("WARPSPEC_CPU_BACKEND", "interp")
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_PROGRESS_INTERVAL", "0.1")
            .stdout(writer.try_clone().unwrap())
            .spawn()
            .unwrap();
        // TLC writes its opening with the first progress frame. Keep the reader open
        // without draining it until the child has died of the signal
        let mut input = libc::pollfd {
            fd: reader.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        // SAFETY: input is a live pollfd for the only descriptor to poll
        if unsafe { libc::poll(&mut input, 1, 8000) } != 1 {
            let _ = child.kill();
            let _ = child.wait();
            panic!("no live progress on the pipe");
        }
        for bytes in [&[0u8; 4096][..], &[0]] {
            let error = loop {
                if let Err(error) = fill.write_all(bytes) {
                    break error;
                }
            };
            assert_eq!(error.kind(), ErrorKind::WouldBlock);
        }
        // SAFETY: the child has not been reaped
        assert_eq!(unsafe { libc::kill(child.id() as i32, libc::SIGTERM) }, 0);
        let status = wait_for_exit(&mut child, Duration::from_secs(5));
        assert_eq!(status.signal(), Some(libc::SIGTERM), "{status}");
        assert_eq!(flags(), original);
    }

    #[test]
    fn forced_grid_reports_serial_and_parallel_progress_before_sigterm() {
        let dir = tempfile::tempdir().unwrap();
        let spec = model("Grid", dir.path(), 500);
        for workers in ["1", "4"] {
            interrupt(
                warpspec(&[
                    "check",
                    spec.to_str().unwrap(),
                    "--cpu-backend",
                    "interp",
                    "--threads",
                    workers,
                ]),
                false,
                false,
            );
        }
    }

    #[test]
    fn tlc_reports_live_interpreter_counts_and_frames_the_interruption() {
        let dir = tempfile::tempdir().unwrap();
        let spec = model("Grid", dir.path(), 500);
        for tool in [false, true] {
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
            cmd.arg("tlc")
                .args(tool.then_some("-tool"))
                .args(["-workers", "4"])
                .arg(&spec)
                .env("WARPSPEC_CPU_BACKEND", "interp");
            let text = interrupt(cmd, true, false);
            assert!(text.contains("on the CPU (interpreter)"), "{text}");
            assert_eq!(
                text.matches("Finished computing initial states: 1 distinct state")
                    .count(),
                1,
                "{text}"
            );
            if tool {
                let msgs = frames(&text);
                assert_eq!(msgs[7].0, 2200);
                assert_eq!(msgs.last().unwrap().0, 1000);
                assert!(!msgs.iter().any(|(c, _)| matches!(c, 2193 | 2199 | 2186)));
            }
        }
    }

    #[test]
    fn default_cold_search_reports_the_generator_refusal_while_running() {
        let dir = tempfile::tempdir().unwrap();
        let spec = model("SymView", dir.path(), 1_000_000);
        for tlc in [false, true] {
            let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
            if tlc {
                cmd.args(["tlc", "-tool"]);
            } else {
                cmd.arg("check");
            }
            cmd.arg(&spec)
                .env_remove("WARPSPEC_CACHE_DIR")
                .env_remove("WARPSPEC_CACHE_MAX")
                .env_remove("WARPSPEC_CODE_CACHE_MAX")
                .env_remove("WARPSPEC_CPU_BACKEND")
                .env_remove("WARPSPEC_TIER0")
                .env_remove("WARPSPEC_TIER0_MAX_STATES")
                .env_remove("WARPSPEC_TIER0_MAX_MS")
                .env_remove("WARPSPEC_TIER0_RACE");
            let text = interrupt(cmd, tlc, true);
            if tlc {
                assert!(
                    frames(&text)
                        .iter()
                        .any(|(code, msg)| *code == 1000 && msg.contains(REFUSAL)),
                    "{text}"
                );
            } else {
                assert!(text.contains("interpreter promoted"), "{text}");
            }
        }
    }

    fn printing_model(dir: &std::path::Path) -> std::path::PathBuf {
        let spec = model("SymView", dir, 1_000_000);
        let source = read_to_string(&spec).unwrap();
        std::fs::write(
            &spec,
            source.replace(
                "VARIABLES q, x",
                "VARIABLES q, x\nASSUME PrintT(\"startup\")",
            ),
        )
        .unwrap();
        spec
    }

    #[test]
    fn speculative_startup_keeps_the_print_private_on_decline() {
        use warpspec_gen::pipeline::{
            self, CompileRequest, CompileTarget, DeclineReason, EffectGrant, lower::LowerError,
        };
        use warpspec_interp::{
            Limits, NoEffects, Options, RunConfig, StartupOutcome, Stop, startup,
        };

        let dir = tempfile::tempdir().unwrap();
        let spec = printing_model(dir.path());
        let cfg = spec.with_extension("cfg");
        let dry = RunConfig {
            grant: NoEffects,
            limits: Limits::default(),
            options: Options::default(),
        };
        let stopped = startup(&spec, &cfg, dry, |_| Ok(())).unwrap_err();
        assert!(
            matches!(
                &stopped,
                Stop::Unsupported(msg) if msg.contains("a print in an evaluation that may have no effects")
            ),
            "{stopped:?}"
        );

        // recorded startup owns the one private print, even after the compiler declines
        startup(
            &spec,
            &cfg,
            RunConfig::recorded(Options::default(), Limits::default()),
            |outcome| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("expected a search")
                };
                let snapshot = ready.snapshot().unwrap();
                let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
                let input = snapshot.compiler_input(request).unwrap();
                let err = pipeline::compile(&input, Default::default())
                    .expect_err("SymView with symmetry declines compilation");
                assert!(
                    matches!(
                        &err,
                        LowerError::Declined(DeclineReason::StartupAdmission { slot, .. })
                            if slot == "definition Sym"
                    ),
                    "expected StartupAdmission decline for definition Sym, got {err:?}"
                );
                assert_eq!(ready.startup_prints(), [vec![r#""startup""#]]);
                Ok(())
            },
        )
        .unwrap();
    }

    #[test]
    fn a_speculative_print_and_a_refusal_after_skipping_it_stay_private() {
        let dir = tempfile::tempdir().unwrap();
        let spec = printing_model(dir.path());
        let prints = dir.path().join("prints");
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.args(["tlc", "-tool", "-userFile"])
            .arg(&prints)
            .arg(&spec)
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env_remove("WARPSPEC_TIER0")
            .env("WARPSPEC_TIER0_MAX_STATES", "1")
            .env("WARPSPEC_TIER0_RACE", "on");
        let text = interrupt(cmd, true, false);
        assert!(
            frames(&text)
                .iter()
                .any(|(code, msg)| *code == 2187 && msg.contains("interpreter")),
            "{text}"
        );
        assert_eq!(read_to_string(prints).unwrap(), "");
    }

    #[test]
    fn symmetry_refusal_is_visible_during_fallback() {
        let dir = tempfile::tempdir().unwrap();
        let spec = model("SymView", dir.path(), 1_000_000);
        let mut cmd = harness::tier0(&["check", spec.to_str().unwrap(), "--cpu", "--threads", "1"]);
        cmd.env("WARPSPEC_TIER0_MAX_STATES", "1")
            .env("WARPSPEC_TIER0_RACE", "off");
        let text = interrupt(cmd, false, true);
        assert!(
            text.contains("the compiled pipeline refused the spec"),
            "{text}"
        );

        // the live TLC opening owns warnings even if the interpreter uses a fresh draft
        let source = read_to_string(&spec).unwrap();
        let stale = r#"(*--algorithm Queue
variable x = 0;
begin Step: x := x + 1; end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) \in STRING /\ chksum(tla) = "00000000")
VARIABLES q, x
\* END TRANSLATION"#;
        std::fs::write(&spec, source.replace("VARIABLES q, x", stale)).unwrap();
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.args(["tlc", "-tool"])
            .arg(&spec)
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env_remove("WARPSPEC_TIER0")
            .env("WARPSPEC_TIER0_MAX_STATES", "1")
            .env("WARPSPEC_TIER0_RACE", "off");
        let text = interrupt(cmd, true, true);
        assert_eq!(
            text.matches("The TLA+ translation in module SymView has changed")
                .count(),
            1,
            "{text}"
        );
    }
}

#[test]
fn a_race_refusal_does_not_change_a_checked_json_result() {
    let dir = tempfile::tempdir().unwrap();
    let spec = model("SymView", dir.path(), 30_000);
    let out = harness::tier0(&["check", spec.to_str().unwrap(), "--cpu", "--json"])
        .env("WARPSPEC_TIER0_MAX_STATES", "1")
        .env("WARPSPEC_TIER0_RACE", "on")
        .env("WARPSPEC_PROGRESS_INTERVAL", "0.1")
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert!(out.stderr.is_empty(), "{out:?}");
    let result = json(&out);
    assert_eq!(harness::counts(&result), (30_001, 30_001, 30_001));
    assert_eq!(result["tier0"]["outcome"], "checked");
    assert!(result["tier0"].get("reason").is_none(), "{result}");
}

#[test]
fn interpreter_suppresses_progress_and_keeps_exact_totals() {
    let dir = tempfile::tempdir().unwrap();
    let spec = model("Grid", dir.path(), 45);
    for flag in ["--quiet", "--json"] {
        let out = warpspec(&[
            "check",
            spec.to_str().unwrap(),
            "--cpu-backend",
            "interp",
            "--threads",
            "2",
            flag,
        ])
        .env("WARPSPEC_PROGRESS_INTERVAL", "0.1")
        .output()
        .unwrap();
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        assert!(out.stderr.is_empty(), "{out:?}");
        if flag == "--json" {
            assert_eq!(harness::counts(&json(&out)), (86_756, 254_381, 131));
        } else {
            assert!(stdout(&out).contains("86756 distinct states found"));
        }
    }
}
