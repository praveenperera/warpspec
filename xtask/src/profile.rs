use crate::util::{self, run_checked};
use color_eyre::eyre::{Result, ensure, eyre};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    time::Instant,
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

pub(crate) fn run(root: &Path, out: Option<PathBuf>, host: Option<PathBuf>) -> Result<()> {
    let home = util::home()?;
    let out = out.unwrap_or_else(|| root.join("_scratch/paxos-profile"));
    fs::create_dir_all(&out)?;
    let out = out.canonicalize()?;
    let host = host
        .unwrap_or_else(|| home.join(crate::bench::COMPACT_HOST))
        .canonicalize()?;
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
    let mut generated = Command::new(host);
    generated.current_dir(&spec).args([
        "gen-cpu-bfs",
        "--model",
        "pc_r2",
        "--threads",
        "1",
        "--slots",
        "4194304",
    ]);
    for n in 1..=2 {
        let start = Instant::now();
        let result = util::capture_now(&mut generated)?;
        ensure!(result.status.success(), "{}", result.stderr);
        println!("generated {:?} {}", start.elapsed(), result.stdout);
        fs::write(out.join(format!("gen-r{n}.json")), result.stdout)?;
    }
    profile(&out, "gen", &generated)?;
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
