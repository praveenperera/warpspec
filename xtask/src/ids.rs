use crate::util;
use clap::Args;
use color_eyre::eyre::{Result, ensure};
use regex::Regex;
use std::{
    env, fs,
    path::Path,
    process::{Command, ExitCode},
};

#[derive(Debug, Args)]
pub struct Options {
    #[arg(long)]
    files: bool,
    #[arg(long)]
    include_untracked: bool,
    #[arg(long)]
    commit_range: Option<String>,
    #[arg(long,num_args=2,value_names=["BASE","HEAD"])]
    check_commits: Option<Vec<String>>,
    #[arg(long,num_args=2,value_names=["LABEL","VAR"], action=clap::ArgAction::Append)]
    check_env: Vec<String>,
}

const RULES: &[(&str, &str)] = &[
    ("wave", r"\bWave\s+[0-9]+[A-Za-z0-9-]*\b"),
    ("track", r"\bTrack\s+[0-9]+[A-Za-z0-9-]*\b"),
    ("gate", r"\bGate\s+[0-9]+[A-Za-z0-9-]*\b"),
    ("pr-round", r"\bPR\s+#[0-9]+\s+r[0-9]+\b"),
    ("priority-item", r"\bP[0-2]-[0-9]+\b"),
    (
        "paren-tag",
        r"(?:^|\s)\((?:r[0-9]+|[WM][0-9]+[A-Za-z0-9-]*)\)",
    ),
    ("roadmap-doc", r"\bv0[0-9]-(?:roadmap|TASKS)\b"),
];
fn included(path: &Path) -> bool {
    !["corpus", "third_party", "tools", "model/gen", "results"]
        .iter()
        .any(|p| path.starts_with(p))
        && matches!(
            path.extension().and_then(|x| x.to_str()),
            Some(
                "rs" | "md" | "toml" | "yml" | "yaml" | "sh" | "ps1" | "py" | "js" | "ts" | "json"
            )
        )
}

fn scan(rules: &[(&str, Regex)], label: &str, text: &str) -> usize {
    let mut hits = 0;
    for (i, line) in text.lines().enumerate() {
        for (rule, re) in rules {
            for token in re.find_iter(line) {
                eprintln!(
                    "{label}:{}: [{rule}] {:?} :: {}",
                    i + 1,
                    token.as_str().trim(),
                    line.trim()
                );
                hits += 1;
            }
        }
    }
    hits
}

pub(crate) fn run(root: &Path, opts: Options) -> Result<ExitCode> {
    let mut rules = RULES
        .iter()
        .map(|&(name, re)| Ok((name, Regex::new(re)?)))
        .collect::<Result<Vec<_>>>()?;
    let mut hits = 0;
    let mut ranges = opts.commit_range.into_iter().collect::<Vec<_>>();
    if let Some(pair) = opts.check_commits {
        ranges.push(pair.join(".."))
    }
    if opts.files || (ranges.is_empty() && opts.check_env.is_empty()) {
        let mut cmd = Command::new("git");
        cmd.current_dir(root).args(["ls-files", "-z", "--cached"]);
        if opts.include_untracked {
            cmd.args(["--others", "--exclude-standard"]);
        }
        let listing = cmd.output()?;
        ensure!(listing.status.success(), "git ls-files failed");
        for name in listing.stdout.split(|b| *b == 0).filter(|n| !n.is_empty()) {
            #[cfg(unix)]
            let rel = {
                use std::os::unix::ffi::OsStrExt;
                Path::new(std::ffi::OsStr::from_bytes(name))
            };
            #[cfg(not(unix))]
            let rel = Path::new(std::str::from_utf8(name)?);
            let path = root.join(rel);
            if included(rel) && !path.is_symlink() && path.is_file() {
                hits += scan(
                    &rules,
                    &rel.to_string_lossy(),
                    &String::from_utf8_lossy(&fs::read(path)?),
                );
            }
        }
    }
    rules.push(("phase", Regex::new(r"\bPhase\s+[0-9]+[A-Za-z0-9-]*\b")?));
    for range in ranges {
        let log = util::capture_now(Command::new("git").current_dir(root).args([
            "log",
            "--format=%H%x1f%B%x1e",
            "--end-of-options",
            &range,
            "--",
        ]))?;
        if !log.status.success() {
            eprint!("{}", log.stderr);
            return Ok(ExitCode::from(2));
        }
        for record in log.stdout.split('\x1e') {
            if let Some((sha, body)) = record.trim_start().split_once('\x1f') {
                hits += scan(&rules, &format!("commit {:.12}", sha), body);
            }
        }
    }
    for pair in opts.check_env.as_chunks::<2>().0 {
        hits += scan(&rules, &pair[0], &env::var(&pair[1]).unwrap_or_default());
    }
    ensure!(hits == 0, "found {hits} internal IDs");
    Ok(ExitCode::SUCCESS)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn planning_tags_and_source_expressions() {
        for ((name, pattern), sample) in RULES
            .iter()
            .zip(["Wave", "Track", "Gate", "PR #149", "P0", "", "v02"])
        {
            let tail = match *name {
                "pr-round" => " r7",
                "priority-item" => "-1",
                "paren-tag" => "(r9)",
                "roadmap-doc" => "-TASKS",
                _ => " 3C-1",
            };
            let re = Regex::new(pattern).unwrap();
            assert!(re.is_match(&format!("{sample}{tail}")), "{name}");
            assert!(!re.is_match("RMPrepare(r1) Some(r1) Ok(W1) Pair(M2) Waves Per SM"));
            assert!(!re.is_match(&format!("Phase {} Bump(P1) and MODULE P2 Wave <N> Track <N> Gate <N> PR #<N> r<N> P0-<N> (r<N>) v0<N>-roadmap","1a")));
        }
        for path in [
            "model/gen/a.rs",
            "corpus/a.rs",
            "third_party/a.rs",
            "tools/a.rs",
            "results/a.rs",
        ] {
            assert!(!included(Path::new(path)));
        }
        assert!(included(Path::new("src/main.rs")));
    }
}
