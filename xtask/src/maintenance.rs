use crate::{
    util::run_checked,
    verify::release_record::{Sha256Digest, Version},
};
use color_eyre::eyre::{Result, ensure, eyre};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

fn stdout(cmd: &mut Command) -> Result<String> {
    let out = cmd.stderr(Stdio::inherit()).output()?;
    ensure!(out.status.success(), "{cmd:?} failed ({})", out.status);
    Ok(String::from_utf8(out.stdout)?)
}

pub(crate) fn homebrew(root: &Path, tag: &str, path: Option<&Path>) -> Result<()> {
    let version = tag
        .strip_prefix('v')
        .unwrap_or(tag)
        .parse::<Version>()
        .map_err(|e| eyre!(e))?;
    let sums = match path {
        Some(path) => fs::read_to_string(path)?,
        None => stdout(Command::new("curl").arg("-fsSL").arg(format!(
            "https://github.com/praveenperera/warpspec/releases/download/v{version}/SHA256SUMS.txt"
        )))?,
    };
    let template = fs::read_to_string(root.join("packaging/homebrew/warpspec.rb.in"))?;
    print!("{}", render(&template, &version, &sums)?);
    Ok(())
}

fn render(template: &str, version: &Version, sums: &str) -> Result<String> {
    let mut formula = template.replace("@VERSION@", version.as_str());
    for target in [
        "aarch64-apple-darwin",
        "x86_64-apple-darwin",
        "aarch64-unknown-linux-gnu",
        "x86_64-unknown-linux-gnu",
    ] {
        let archive = format!("warpspec-v{version}-{target}.tar.gz");
        let mut found = sums.lines().filter_map(|line| {
            let mut fields = line.split_whitespace();
            let hash = fields.next()?;
            let name = fields.next()?;
            (fields.next().is_none() && name.strip_prefix('*').unwrap_or(name) == archive)
                .then_some(hash)
        });
        let hash = found
            .next()
            .ok_or_else(|| eyre!("missing checksum for {archive}"))?
            .parse::<Sha256Digest>()
            .map_err(|e| eyre!(e))?;
        ensure!(found.next().is_none(), "duplicate checksum for {archive}");
        let key = target.to_ascii_uppercase().replace('-', "_");
        formula = formula.replace(&format!("@SHA256_{key}@"), hash.as_str());
    }
    Ok(formula)
}

fn jar(root: &Path, path: Option<PathBuf>) -> Result<PathBuf> {
    Ok(path
        .unwrap_or_else(|| root.join("tools/tla2tools.jar"))
        .canonicalize()?)
}

pub(crate) fn oracle(root: &Path, spec: &Path, output: &Path, path: Option<PathBuf>) -> Result<()> {
    let jar = jar(root, path)?;
    let harness = root.join("crates/pcal/testdata/explode/harness");
    let tmp = tempfile::tempdir()?;
    let classes = tmp.path().join("classes");
    run_checked(
        Command::new(env::var_os("JAVAC").unwrap_or_else(|| "javac".into()))
            .current_dir(harness)
            .args(["-nowarn", "-cp"])
            .arg(&jar)
            .arg("-d")
            .arg(&classes)
            .args(["AstDump.java", "PCalTLAGenerator.java"]),
    )?;
    let file = spec.file_name().ok_or_else(|| eyre!("missing spec name"))?;
    fs::copy(spec, tmp.path().join(file))?;
    let result = tmp.path().join("fixture.oracle");
    let status = Command::new("java")
        .current_dir(tmp.path())
        .env("ORACLE", &result)
        .args(["-Xmx256m", "-cp"])
        .arg(env::join_paths([classes, jar])?)
        .args(["pcal.trans", "-nocfg"])
        .arg(file)
        .stdout(Stdio::null())
        .status()?;
    // the instrumented translator can stop after writing the oracle
    ensure!(
        result.is_file() && result.metadata()?.len() > 0,
        "translator produced no oracle ({status})"
    );
    fs::copy(result, output)?;
    Ok(())
}

pub(crate) fn regen(root: &Path, path: Option<PathBuf>) -> Result<()> {
    let jar = jar(root, path)?;
    let fixtures = root.join("crates/pcal/src/tlagen/fixtures");
    let src = fixtures.join("oracle");
    let tmp = tempfile::tempdir()?;
    let cases: &[(&str, &str, &[&str])] = &[
        ("A1", "", &[]),
        ("A1", "_wf_termination", &["-wf", "-termination"]),
        ("MP1", "", &[]),
        ("MP2", "_wf_termination", &["-wf", "-termination"]),
        ("MP3", "_wfnext_nodone", &["-wfNext", "-noDoneDisjunct"]),
        ("MP4", "_wf", &["-wf"]),
        ("MP5", "", &[]),
        ("U2", "_sf", &["-sf"]),
        ("U3", "_wf", &["-wf"]),
    ];
    for &(spec, suffix, flags) in cases {
        let name = spec.to_ascii_lowercase();
        let file = format!("{spec}.tla");
        let copy = tmp.path().join(&file);
        fs::copy(src.join(&file), &copy)?;
        run_checked(
            Command::new("java")
                .current_dir(tmp.path())
                .arg("-cp")
                .arg(&jar)
                .args(["pcal.trans", "-nocfg"])
                .args(flags)
                .arg(&file)
                .stdout(Stdio::null()),
        )?;
        let rust = stdout(
            Command::new("java")
                .current_dir(&src)
                .arg("-cp")
                .arg(&jar)
                .args(["Emit.java", &file, &name])
                .args(flags),
        )?;
        let text = fs::read_to_string(copy)?;
        let mut lines = text.lines();
        ensure!(
            lines.any(|l| l.starts_with(r"\* BEGIN TRANSLATION")),
            "no translation in {file}"
        );
        let mut expected = String::new();
        loop {
            let line = lines
                .next()
                .ok_or_else(|| eyre!("incomplete translation in {file}"))?;
            if line.starts_with(r"\* END TRANSLATION") {
                break;
            }
            expected.push_str(line);
            expected.push('\n');
        }
        fs::write(fixtures.join(format!("{name}.rs")), rust)?;
        fs::write(fixtures.join(format!("{name}{suffix}.expected")), expected)?;
    }
    Ok(())
}
