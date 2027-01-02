//! A cache that cannot be used changes only stderr: `check` and `tlc` warn there once, in text,
//! and give the answer, the exit code and the output they give with a good cache

#[path = "support/harness.rs"]
mod harness;

use std::{
    ffi::OsStr,
    fs,
    path::{Path, PathBuf},
    process::Output,
};

use harness::{json, repo, stdout, warpspec};

const SPEC: &str = "specs/regress/InternShapes.tla";

/// The runs the warning reaches, each of a different path through the dispatcher
const CHECKS: &[&[&str]] = &[
    &["--cpu"],
    &["--cpu", "--cpu-backend", "jit"],
    &["--cpu", "--cpu-backend", "interp"],
    &[
        "--cpu",
        "--simulate",
        "--num-traces",
        "5",
        "--depth",
        "9",
        "--seed",
        "1",
    ],
];

fn run(args: &[&str], cache: &Path) -> Output {
    warpspec(args)
        .current_dir(repo())
        .env("WARPSPEC_CACHE_DIR", cache)
        .output()
        .expect("run warpspec")
}

fn check(args: &[&str], cache: &Path) -> Output {
    run(&[&["check", SPEC], args].concat(), cache)
}

fn warnings(out: &Output) -> Vec<String> {
    String::from_utf8_lossy(&out.stderr)
        .lines()
        .filter(|line| line.starts_with("warning: "))
        .map(str::to_owned)
        .collect()
}

/// The one warning of `out` names `path`, where the cache fails
#[track_caller]
fn warns_once(out: &Output, path: &Path) {
    let warnings = warnings(out);
    assert_eq!(warnings.len(), 1, "{out:?}");
    let path = path.to_str().expect("utf-8 path");
    assert!(warnings[0].contains(path), "{path}: {warnings:?}");
}

/// Caches no check can use, each with the path that fails
fn unusable(dir: &Path) -> Vec<(PathBuf, PathBuf)> {
    let file = dir.join("file");
    fs::write(&file, "mine").expect("write a file");
    let layout = dir.join("layout");
    fs::create_dir(&layout).expect("make a directory");
    fs::write(layout.join("v1"), "mine").expect("write a file");
    let area = dir.join("area");
    fs::create_dir_all(area.join("v1")).expect("make a directory");
    fs::write(area.join("v1/code"), "mine").expect("write a file");
    vec![
        (file.clone(), file.clone()),
        (file.join("below"), file),
        (layout.clone(), layout.join("v1")),
        (area.clone(), area.join("v1/code")),
    ]
}

/// `text` without the run times a report ends with
fn timeless(text: &str) -> Vec<&str> {
    text.lines()
        .filter(|line| !line.contains(" in ") && !line.contains("/s"))
        .collect()
}

#[test]
fn a_check_warns_once_and_answers_as_with_a_good_cache() {
    let dir = tempfile::tempdir().expect("temp dir");
    for args in CHECKS {
        let good = check(args, &dir.path().join("good"));
        assert_eq!(good.status.code(), Some(0), "{good:?}");
        assert_eq!(warnings(&good), [""; 0], "{args:?}");
        let bad = tempfile::tempdir().expect("temp dir");
        for (cache, at) in unusable(bad.path()) {
            let out = check(args, &cache);
            warns_once(&out, &at);
            assert_eq!(out.status.code(), Some(0), "{out:?}");
            assert_eq!(
                timeless(&stdout(&out)),
                timeless(&stdout(&good)),
                "{args:?}"
            );
        }
    }
}

/// The failures of the spec keep their exit code and their trace
#[test]
fn a_violation_and_a_stop_keep_their_exit_codes() {
    let dir = tempfile::tempdir().expect("temp dir");
    let file = dir.path().join("file");
    fs::write(&file, "mine").expect("write a file");
    for (spec, extra, code) in [
        ("tests/specs/ContinueGrid.tla", &[][..], 12),
        (SPEC, &["--slots", "64"], 1),
    ] {
        for command in ["check", "tlc"] {
            if command == "tlc" && !extra.is_empty() {
                continue;
            }
            let args = [&[command, spec][..], extra].concat();
            let good = run(&args, &dir.path().join("good"));
            let bad = run(&args, &file);
            assert_eq!(good.status.code(), Some(code), "{good:?}");
            assert_eq!(bad.status.code(), Some(code), "{bad:?}");
            assert_eq!(warnings(&good), [""; 0], "{args:?}");
            warns_once(&bad, &file);
        }
    }
}

#[test]
fn tlc_warns_on_stderr_alone() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (cache, at) in unusable(dir.path()) {
        for tool in [&[][..], &["-tool"]] {
            let out = run(&[&["tlc"], tool, &[SPEC]].concat(), &cache);
            warns_once(&out, &at);
            assert_eq!(out.status.code(), Some(0), "{out:?}");
            assert!(!stdout(&out).contains("warning: "), "{out:?}");
        }
    }
}

/// A JSON report says nothing on stderr, a quiet check prints no note, and a check told to keep
/// nothing needs no cache
#[test]
fn json_quiet_and_no_cache_do_not_warn() {
    let dir = tempfile::tempdir().expect("temp dir");
    let file = dir.path().join("file");
    fs::write(&file, "mine").expect("write a file");
    for option in ["--json", "--quiet", "--no-cache"] {
        let out = check(&["--cpu", option], &file);
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        assert_eq!(String::from_utf8_lossy(&out.stderr), "", "{option}");
        if option == "--json" {
            assert_eq!(json(&out)["result"], "ok");
        }
    }
    let out = check(&["--cpu", "--cache-max", "0"], &file);
    assert_eq!(warnings(&out), [""; 0], "{out:?}");
}

/// A cache that served the check was used, whatever keeps it from taking more
#[test]
fn a_cache_that_serves_the_check_gives_no_warning() {
    let dir = tempfile::tempdir().expect("temp dir");
    let args = ["--cpu", "--cpu-backend", "jit"];
    let cache = dir.path().join("cache");
    assert_eq!(check(&args, &cache).status.code(), Some(0));
    // the GPU kernels' area, which no CPU check reads
    fs::write(cache.join("v1/ptx"), "mine").expect("write a file");
    let out = check(&[&args[..], &["--json"]].concat(), &cache);
    assert_eq!(json(&out)["cache"]["hit"], true, "{out:?}");
    let out = check(&args, &cache);
    assert_eq!(warnings(&out), [""; 0], "{out:?}");
    // the interpreter took nothing from it
    let out = check(&["--cpu", "--cpu-backend", "interp"], &cache);
    assert_eq!(warnings(&out).len(), 1, "{out:?}");
}

/// The warning looks at the cache directory and leaves nothing there
#[test]
fn looking_for_the_problem_makes_no_file() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (cache, _) = unusable(dir.path()).pop().expect("a cache");
    let names = || {
        let mut names: Vec<_> = walk(&cache);
        names.retain(|path| path.file_name() != Some(OsStr::new("cache.lock")));
        names.sort();
        names
    };
    check(&["--cpu", "--cpu-backend", "interp"], &cache);
    let before = names();
    check(&["--cpu", "--cpu-backend", "interp"], &cache);
    assert_eq!(names(), before);
}

fn walk(dir: &Path) -> Vec<PathBuf> {
    fs::read_dir(dir)
        .expect("read a directory")
        .flat_map(|entry| {
            let path = entry.expect("read an entry").path();
            if path.is_dir() {
                walk(&path)
            } else {
                vec![path]
            }
        })
        .collect()
}

/// A user for whom the system has no home directory has no default cache directory either
#[cfg(target_os = "linux")]
#[test]
fn a_user_without_a_home_gets_an_answer_and_the_warning() {
    use std::os::unix::{fs::PermissionsExt, process::CommandExt};

    // SAFETY: geteuid has no preconditions
    if unsafe { libc::geteuid() } != 0 {
        eprintln!("skipped: only root can run as a user the system does not know");
        return;
    }
    const UNKNOWN: u32 = 61_234;
    let dir = tempfile::tempdir().expect("temp dir");
    let exe = dir.path().join("warpspec");
    fs::copy(env!("CARGO_BIN_EXE_warpspec"), &exe).expect("copy warpspec");
    for name in ["InternShapes.tla", "InternShapes.cfg"] {
        fs::copy(
            repo().join("specs/regress").join(name),
            dir.path().join(name),
        )
        .expect("copy the spec");
    }
    fs::set_permissions(dir.path(), fs::Permissions::from_mode(0o755)).expect("open the directory");
    for (args, count) in [
        (&["check"][..], 1),
        (&["check", "--cpu-backend", "jit"], 1),
        (&["tlc"], 1),
        (&["check", "--no-cache"], 0),
    ] {
        let out = std::process::Command::new(&exe)
            .args(args)
            .arg("InternShapes.tla")
            .current_dir(dir.path())
            .env_clear()
            .env("WARPSPEC_NO_GPU", "1")
            .uid(UNKNOWN)
            .gid(UNKNOWN)
            .output()
            .expect("run warpspec");
        assert_eq!(out.status.code(), Some(0), "{args:?}: {out:?}");
        assert_eq!(warnings(&out).len(), count, "{args:?}: {out:?}");
    }
}
