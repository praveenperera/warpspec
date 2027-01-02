//! TLC's own answer for a spec, where Java and the pinned jar are installed

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, Instant};

use crate::parity::repo_root;

fn tlc_jar() -> Option<PathBuf> {
    let jar = std::env::var_os("TLA2TOOLS_JAR")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("tools/tla2tools.jar"));
    let java = Command::new("java").arg("-version").output();
    (jar.is_file() && java.is_ok_and(|o| o.status.success())).then_some(jar)
}

#[derive(Debug, PartialEq, Eq)]
pub struct TlcAnswer {
    pub exit: i32,
    pub distinct: u64,
    pub generated: u64,
    pub depth: u64,
}

pub fn run_tlc(dir: &Path, module: &str, cfg: &str) -> Option<TlcAnswer> {
    let jar = tlc_jar()?;
    let meta = dir.join(format!("tlc-meta-{module}"));
    let log = tempfile::NamedTempFile::new().expect("tlc log file");
    let mut child = Command::new("java")
        .args(["-XX:+UseSerialGC", "-Xmx1g", "-cp"])
        .arg(&jar)
        .args([
            "tlc2.TLC",
            "-workers",
            "1",
            "-cleanup",
            "-noGenerateSpecTE",
            "-metadir",
        ])
        .arg(&meta)
        .args(["-config", cfg, module])
        .current_dir(dir)
        .stdout(log.reopen().expect("reopen tlc log"))
        .spawn()
        .expect("spawn TLC");
    let deadline = Instant::now() + Duration::from_secs(60);
    loop {
        if child.try_wait().expect("poll TLC").is_some() {
            break;
        }
        assert!(Instant::now() < deadline, "TLC timed out on {module}");
        std::thread::sleep(Duration::from_millis(25));
    }
    let out: Output = child.wait_with_output().expect("collect TLC output");
    let text = fs::read_to_string(log.path()).expect("read TLC log");
    assert!(
        text.lines()
            .any(|line| line.starts_with("TLC2 Version ") && line.ends_with("(rev: faafd17)")),
        "expected pinned TLC faafd17, got:\n{text}"
    );
    let exit = out.status.code().expect("TLC exit code");
    let (generated, distinct) = text
        .lines()
        .rev()
        .find_map(|line| {
            let (g, rest) = line.split_once(" states generated, ")?;
            let (d, _) = rest.split_once(" distinct states found")?;
            Some((g.trim().parse::<u64>().ok()?, d.trim().parse::<u64>().ok()?))
        })
        .unwrap_or_else(|| panic!("missing TLC state counts for {module}:\n{text}"));
    let depth = text
        .lines()
        .rev()
        .find_map(|line| {
            let rest = line.strip_prefix("The depth of the complete state graph search is ")?;
            rest.trim_end_matches('.').parse::<u64>().ok()
        })
        .unwrap_or(0);
    Some(TlcAnswer {
        exit,
        distinct,
        generated,
        depth,
    })
}

pub fn write_case(module: &str, body: &str, cfg: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(
        dir.path().join(format!("{module}.tla")),
        format!("---- MODULE {module} ----\n{body}\n====\n"),
    )
    .expect("write spec");
    fs::write(dir.path().join(format!("{module}.cfg")), cfg).expect("write cfg");
    fs::create_dir(dir.path().join("spill")).expect("create spill dir");
    dir
}
