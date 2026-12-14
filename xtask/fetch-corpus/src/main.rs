use std::{error::Error, fs, path::Path, process::Command};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn git(args: &[&str]) -> Result<()> {
    let status = Command::new("git").args(args).status()?;
    if !status.success() {
        return Err(format!("git {args:?} failed ({status})").into());
    }
    Ok(())
}

fn fetch(path: &str, repo: &str, rev: &str) -> Result<()> {
    git(&["init", "-q", path])?;
    git(&[
        "-C",
        path,
        "fetch",
        "-q",
        "--depth",
        "1",
        &format!("https://github.com/tlaplus/{repo}"),
        rev,
    ])?;
    git(&["-C", path, "checkout", "-q", "FETCH_HEAD"])
}

fn main() -> Result<()> {
    std::env::set_current_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))?;
    fetch(
        "corpus/examples",
        "Examples",
        include_str!("../../../results/examples-revision.txt").trim(),
    )?;
    git(&[
        "-C",
        "corpus/examples",
        "submodule",
        "update",
        "-q",
        "--init",
        "--depth",
        "1",
    ])?;
    fetch(
        "third_party/CommunityModules",
        "CommunityModules",
        "cbf7a667423a3768aa3c87fe622faf7db1baa2e7",
    )?;
    fetch(
        "tools/tlapm-src",
        "tlapm",
        "8759f9cb99d3b52d2ba8b7b904b9fd73438f5de0",
    )?;
    let link = Path::new("tools/tlapm-lib");
    let target = Path::new("tlapm-src/library");
    if fs::read_link(link).as_deref().ok() != Some(target) {
        #[cfg(unix)]
        std::os::unix::fs::symlink(target, link)?;
        #[cfg(windows)]
        std::os::windows::fs::symlink_dir(target, link)?;
    }
    Ok(())
}
