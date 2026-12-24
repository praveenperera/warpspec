use crate::bench::{cli, host};
use crate::util::{self, run_checked};
use color_eyre::eyre::{Result, ensure, eyre};
use std::{
    env, fs,
    num::NonZeroU32,
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

fn profile(out: &Path, name: &str, cmd: &Command) -> Result<()> {
    let cg = out.join(format!("{name}.cg"));
    run_checked(
        Command::new("valgrind")
            .current_dir(cmd.get_current_dir().unwrap())
            .arg("--tool=callgrind")
            .arg(format!("--callgrind-out-file={}", cg.display()))
            .arg(cmd.get_program())
            .args(cmd.get_args()),
    )?;
    for (flag, label, count) in [("no", "self", 60), ("yes", "incl", 80)] {
        let report = util::capture_now(
            Command::new("callgrind_annotate")
                .arg(format!("--inclusive={flag}"))
                .arg(&cg),
        )?;
        ensure!(report.status.success(), "{}", report.stderr);
        fs::write(
            out.join(format!("{name}-{label}.txt")),
            report
                .stdout
                .split_inclusive('\n')
                .take(count)
                .collect::<String>(),
        )?;
    }
    Ok(())
}

/// `warpspec` built from this checkout with the `profiling` profile, whose symbols Callgrind
/// names functions by: the release profile strips them
fn profiling_bin(root: &Path) -> Result<PathBuf> {
    let target =
        host::env_nonempty("CARGO_TARGET_DIR").map_or_else(|| root.join("target"), PathBuf::from);
    let target = util::absolute(&target)?;
    run_checked(
        util::cargo()
            .current_dir(root)
            .env("CARGO_TARGET_DIR", &target)
            .args(["build", "--locked", "--profile", "profiling"])
            .args(["--bin", "warpspec"]),
    )?;
    Ok(target.join("profiling/warpspec"))
}

pub(crate) fn run(root: &Path, out: Option<PathBuf>, warpspec: Option<PathBuf>) -> Result<()> {
    let home = util::home()?;
    let out = out.unwrap_or_else(|| root.join("_scratch/paxos-profile"));
    fs::create_dir_all(&out)?;
    let out = out.canonicalize()?;
    let warpspec = match warpspec {
        Some(_) => warpspec,
        None => Some(profiling_bin(root)?),
    };
    let warpspec = cli::candidate_bin(root, warpspec)?;
    run_checked(Command::new(env::current_exe()?).current_dir(root).args([
        "bench",
        "tlamc",
        "1",
        "specs/paxos_commit/PaxosCommit.tla",
        "PaxosCommit.cfg",
        "pc-r2-w1-prof",
    ]))?;
    let mut crates = Vec::new();
    for item in fs::read_dir(home.join(".cache/tla-mc/gen"))? {
        let dir = item?.path();
        if dir
            .file_name()
            .is_some_and(|s| s.to_string_lossy().starts_with("paxoscommit-"))
            && dir.join("Cargo.toml").is_file()
        {
            crates.push((dir.metadata()?.modified()?, dir));
        }
    }
    let (_, source) = crates
        .into_iter()
        .max()
        .ok_or_else(|| eyre!("no generated PaxosCommit crate"))?;
    let work = tempfile::tempdir_in(&out)?;
    let copy = work.path().join("crate");
    run_checked(Command::new("cp").arg("-R").arg(source).arg(&copy))?;
    // valgrind cannot execute the GFNI instructions in a native build
    let build = util::capture_now(
        util::cargo()
            .current_dir(copy)
            .env("RUSTFLAGS", "-C target-cpu=x86-64-v3")
            .env("CARGO_PROFILE_RELEASE_DEBUG", "line-tables-only")
            .env("CARGO_TARGET_DIR", out.join("target"))
            .args([
                "build",
                "--release",
                "--message-format=json-render-diagnostics",
            ]),
    )?;
    ensure!(build.status.success(), "{}", build.stderr);
    let mut exe = None;
    for line in build.stdout.lines() {
        let msg: serde_json::Value = serde_json::from_str(line)?;
        if let Some(file) = msg["executable"].as_str()
            && msg["target"]["name"]
                .as_str()
                .is_some_and(|n| n.starts_with("tlcgen-paxoscommit-"))
        {
            ensure!(
                exe.replace(file.to_owned()).is_none(),
                "multiple checker binaries"
            );
        }
    }
    let spec = root.join("specs/paxos_commit");
    // the first run compiles the model into the cache, so the second and the profiled one
    // show a warm check
    let cache = work.path().join("cache");
    let mut warm = None;
    for n in 1..=2 {
        let (mut check, run) = cli::jit_command(
            &warpspec,
            &spec.join("PaxosCommit.tla"),
            &spec.join("PaxosCommit.cfg"),
            NonZeroU32::MIN,
            &cache,
            Duration::from_secs(600),
        )?;
        println!(
            "warpspec run {n}: {:?} in all, {:?} searching: {}",
            run.wall, run.search, run.answer
        );
        check.current_dir(&spec);
        warm = Some(check);
    }
    let check = warm.ok_or_else(|| eyre!("no warpspec run"))?;
    profile(&out, "warpspec", &check)?;
    let mut checker = Command::new(exe.ok_or_else(|| eyre!("missing checker executable"))?);
    checker
        .current_dir(spec)
        .args(["-workers", "1", "-lib"])
        .arg(util::community_modules(root))
        .arg("-metadir");
    let start = Instant::now();
    let meta = tempfile::tempdir()?;
    let mut timed = Command::new(checker.get_program());
    run_checked(
        timed
            .current_dir(checker.get_current_dir().unwrap())
            .args(checker.get_args())
            .arg(meta.path())
            .args(["-config", "PaxosCommit.cfg", "PaxosCommit.tla"]),
    )?;
    println!("tla-mc {:?}", start.elapsed());
    profile(
        &out,
        "tlamc",
        checker.arg(work.path().join("meta")).args([
            "-config",
            "PaxosCommit.cfg",
            "PaxosCommit.tla",
        ]),
    )
}
