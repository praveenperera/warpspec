//! `warpspec pcal`: translates the PlusCal algorithm in a `.tla` file with the pure-Rust port of
//! pcal.trans (`warpspec-pcal`), writing the translation, `File.old` and `File.cfg` as
//! pcal.trans does, or with `--check` only reporting whether the translation is up to date

use std::path::PathBuf;
use std::process::ExitCode;

use clap::Args;
use color_eyre::eyre;
use warpspec_pcal::{FairnessOption, FileOptions, FileReport, Params, PcalError, translate_file};
use warpspec_syntax::ReadPolicy;

#[derive(Args)]
pub struct PcalArgs {
    /// TLA+ module containing the PlusCal algorithm
    pub spec: PathBuf,
    /// Conjoin weak fairness of each process action to Spec; alias -wf
    #[arg(long, group = "fairness")]
    pub wf: bool,
    /// Conjoin strong fairness of each process action to Spec; alias -sf
    #[arg(long, group = "fairness")]
    pub sf: bool,
    /// Conjoin weak fairness of Next to Spec; alias -wfNext
    #[arg(long, group = "fairness")]
    pub wf_next: bool,
    /// Omit fairness from Spec even with --termination; alias -nof
    #[arg(long, group = "fairness")]
    pub nof: bool,
    /// Add `PROPERTY Termination` to the cfg and default to --wf; alias -termination
    #[arg(long)]
    pub termination: bool,
    /// Do not write a .cfg file; alias -nocfg
    #[arg(long)]
    pub nocfg: bool,
    /// Do not save the previous file as File.old; alias -noold
    #[arg(long)]
    pub noold: bool,
    /// Insert missing labels automatically; alias -label
    #[arg(long)]
    pub label: bool,
    /// Insert missing labels and print them; alias -reportLabels
    #[arg(long)]
    pub report_labels: bool,
    /// Prefix for generated labels [default: Lbl_]; alias -labelRoot
    #[arg(long, value_name = "ROOT")]
    pub label_root: Option<String>,
    /// Target line width for translated TLA+, at least 60 [default: 78]; alias -lineWidth
    #[arg(long, value_name = "N")]
    pub line_width: Option<i32>,
    /// Omit the stuttering disjunct when all processes finish; alias -noDoneDisjunct
    #[arg(long)]
    pub no_done_disjunct: bool,
    /// PlusCal language version; alias -version
    #[arg(long, value_name = "VERSION")]
    pub pcal_version: Option<String>,
    /// Check that the translation is up to date without writing; exit 1 if stale
    #[arg(long)]
    pub check: bool,
    /// Output JSON instead of text
    #[arg(long)]
    pub json: bool,
}

/// pcal.trans's single-dash options, which `warpspec pcal` also accepts, and their long forms
const JAVA_OPTIONS: &[(&str, &str)] = &[
    ("-wf", "--wf"),
    ("-sf", "--sf"),
    ("-wfNext", "--wf-next"),
    ("-nof", "--nof"),
    ("-termination", "--termination"),
    ("-nocfg", "--nocfg"),
    ("-noold", "--noold"),
    ("-label", "--label"),
    ("-reportLabels", "--report-labels"),
    ("-labelRoot", "--label-root"),
    ("-lineWidth", "--line-width"),
    ("-noDoneDisjunct", "--no-done-disjunct"),
    ("-version", "--pcal-version"),
];

/// Rewrites pcal.trans's single-dash options after `pcal` to their long forms, so
/// `warpspec pcal -wf -termination Spec.tla` works as `pcal.trans -wf -termination Spec`
pub fn rewrite_java_options(args: Vec<std::ffi::OsString>) -> Vec<std::ffi::OsString> {
    let Some(at) = args.iter().position(|a| a == "pcal") else {
        return args;
    };
    if args[1..at]
        .iter()
        .any(|a| !a.to_string_lossy().starts_with('-'))
    {
        return args;
    }
    // arguments after `--` are file names, never options
    let end = args[at..]
        .iter()
        .position(|a| a == "--")
        .map_or(args.len(), |p| at + p);
    args.into_iter()
        .enumerate()
        .map(|(i, a)| {
            if i <= at || i >= end {
                return a;
            }
            let long = a
                .to_str()
                .and_then(|s| JAVA_OPTIONS.iter().find(|(java, _)| *java == s))
                .map(|(_, long)| (*long).into());
            long.unwrap_or(a)
        })
        .collect()
}

impl PcalArgs {
    fn params(&self) -> Result<Params, PcalError> {
        let mut params = Params {
            check_termination: self.termination,
            no_old: self.noold,
            nocfg: self.nocfg,
            no_done_disjunct: self.no_done_disjunct,
            label_flag: self.label || self.report_labels,
            report_labels_flag: self.report_labels,
            ..Params::default()
        };
        params.fairness_option = if self.wf {
            FairnessOption::Wf
        } else if self.sf {
            FairnessOption::Sf
        } else if self.wf_next {
            FairnessOption::WfNext
        } else if self.nof {
            FairnessOption::Nof
        } else {
            FairnessOption::None
        };
        if let Some(root) = &self.label_root {
            params.set_label_root(root)?;
        }
        if let Some(width) = self.line_width {
            params.set_line_width(width)?;
        }
        if let Some(version) = &self.pcal_version {
            params.process_version(version).map_err(|_| {
                PcalError::new(
                    warpspec_pcal::ErrorKind::Options,
                    "Command-line error: Bad version number.",
                )
            })?;
        }
        params.finish_fairness();
        Ok(params)
    }

    /// The command that rewrites `tla` with the translation options of this run, which
    /// `--check` suggests when the translation is stale
    fn repair_command(&self, tla: &std::path::Path) -> String {
        let flags = [
            (self.wf, "--wf"),
            (self.sf, "--sf"),
            (self.wf_next, "--wf-next"),
            (self.nof, "--nof"),
            (self.termination, "--termination"),
            (self.nocfg, "--nocfg"),
            (self.noold, "--noold"),
            (self.label, "--label"),
            (self.report_labels, "--report-labels"),
            (self.no_done_disjunct, "--no-done-disjunct"),
        ];
        let mut words = vec!["warpspec".to_string(), "pcal".to_string()];
        words.extend(
            flags
                .iter()
                .filter(|(on, _)| *on)
                .map(|(_, f)| f.to_string()),
        );
        if let Some(root) = &self.label_root {
            words.extend(["--label-root".to_string(), shell_word(root)]);
        }
        if let Some(width) = self.line_width {
            words.extend(["--line-width".to_string(), width.to_string()]);
        }
        if let Some(version) = &self.pcal_version {
            words.extend(["--pcal-version".to_string(), shell_word(version)]);
        }
        let file = tla.display().to_string();
        // a file name that starts with `-` would read as an option
        if file.starts_with('-') {
            words.push("--".to_string());
        }
        words.push(shell_word(&file));
        words.join(" ")
    }
}

/// `word` quoted for a POSIX shell when it holds anything but plain path characters
fn shell_word(word: &str) -> String {
    let plain = !word.is_empty()
        && word
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || "-_./+:,=@%".contains(c));
    if plain {
        word.to_string()
    } else {
        format!("'{}'", word.replace('\'', "'\\''"))
    }
}

/// Runs `warpspec pcal`
pub fn run(args: &PcalArgs) -> ExitCode {
    let file = args.spec.display().to_string();
    let result = args.params().map_err(eyre::Report::new).and_then(|params| {
        translate_file(
            &args.spec,
            &FileOptions {
                params,
                check: args.check,
            },
        )
    });
    match result {
        Ok(report) => success(args, &report),
        Err(e) => failure(args, &file, &e),
    }
}

fn success(args: &PcalArgs, report: &FileReport) -> ExitCode {
    let stale = args.check && report.changed;
    if args.json {
        // paths go out lossily, since serde refuses a path that is not UTF-8 and the files
        // are already written
        let path = |p: &Option<PathBuf>| p.as_ref().map(|p| p.display().to_string());
        let mut out = serde_json::json!({
            "file": report.tla.display().to_string(),
            "ok": !stale,
            "messages": report.messages,
        });
        if args.check {
            out["up_to_date"] = serde_json::json!(!report.changed);
        } else {
            out["changed"] = serde_json::json!(report.changed);
            out["old"] = serde_json::json!(path(&report.old));
            out["cfg"] = serde_json::json!(path(&report.cfg));
        }
        println!("{out}");
    } else {
        for message in &report.messages {
            println!("{message}");
        }
        if args.check {
            if stale {
                eprintln!(
                    "{}: the PlusCal translation is out of date; run `{}`",
                    report.tla.display(),
                    args.repair_command(&report.tla)
                );
            } else {
                println!("{}: translation is up to date", report.tla.display());
            }
        }
    }
    if stale {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    }
}

/// Whether the command line runs `warpspec pcal`, the first argument that is not an option
pub fn is_pcal_command(args: &[std::ffi::OsString]) -> bool {
    args.iter()
        .skip(1)
        .find(|a| !a.to_string_lossy().starts_with('-'))
        .is_some_and(|a| a == "pcal")
}

/// Checks whether `text` (for module `module`) contains a PlusCal translation whose
/// `chksum(pcal)` or `chksum(tla)` in `\* BEGIN TRANSLATION` no longer matches the current
/// algorithm or TLA+ translation, returning TLC's exact SANY warning string when stale
pub fn check_stale_translation(module: &str, text: &str) -> Option<String> {
    if !text.contains("\\* BEGIN TRANSLATION")
        || (!text.contains("--algorithm") && !text.contains("--fair"))
    {
        return None;
    }
    let lines = warpspec_pcal::split_lines(text);
    let begin = find_token_pair(&lines, 0, ("BEGIN", "TRANSLATION"))?;
    let end = find_token_pair(&lines, begin + 1, ("END", "TRANSLATION"))?;
    let recorded = parse_checksum_line(&lines[begin])?;
    if recorded.pcal.is_none() && recorded.tla.is_none() {
        return None;
    }

    let tla_stale = recorded.tla.as_deref().is_some_and(|want| {
        let actual = warpspec_pcal::checksum::checksum_lines(&lines[begin + 1..end]);
        want != actual
    });

    let pcal_stale = match recorded.pcal.as_deref() {
        Some(want) => {
            let mut params = Params::default();
            match warpspec_pcal::translate_source(text, &mut params) {
                Ok(tr) => {
                    let tr_begin = find_token_pair(&tr.lines, 0, ("BEGIN", "TRANSLATION"))
                        .and_then(|idx| parse_checksum_line(&tr.lines[idx]))
                        .and_then(|c| c.pcal);
                    tr_begin.is_some_and(|actual| want != actual)
                }
                // TLC's Validator treats an unparseable PlusCal algorithm with a recorded checksum
                // as a mismatch so syntax-breaking edits still warn while old TLA+ runs
                Err(_) => true,
            }
        }
        None => false,
    };

    match (pcal_stale, tla_stale) {
        (true, true) => Some(format!(
            "Both the PlusCal algorithm and its TLA+ translation in module {module} have changed since the last translation."
        )),
        (true, false) => Some(format!(
            "The PlusCal algorithm in module {module} has changed since the last translation."
        )),
        (false, true) => Some(format!(
            "The TLA+ translation in module {module} has changed since the last translation."
        )),
        (false, false) => None,
    }
}

/// Checks each on-disk `.tla` file in `paths` for stale PlusCal translations, returning
/// `(module_name, path, warning_message)` for each stale file in order (deduplicated by path)
pub fn check_stale_files(paths: &[PathBuf]) -> Vec<(String, PathBuf, String)> {
    let mut seen = std::collections::HashSet::new();
    let mut warnings = Vec::new();
    for path in paths {
        let key = std::fs::canonicalize(path).unwrap_or_else(|_| path.clone());
        if !seen.insert(key) {
            continue;
        }
        // the check already took what a pipe held, and a warning is not worth waiting for more
        let Ok(bytes) = ReadPolicy::RereadableOnly.read(path) else {
            continue;
        };
        let Ok(text) = String::from_utf8(bytes) else {
            continue;
        };
        let module = path
            .file_stem()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_default();
        if let Some(msg) = check_stale_translation(&module, &text) {
            warnings.push((module, path.clone(), msg));
        }
    }
    warnings
}

#[derive(Debug, PartialEq, Eq)]
struct Checksums {
    pcal: Option<String>,
    tla: Option<String>,
}

fn find_token_pair(lines: &[String], from: usize, (first, second): (&str, &str)) -> Option<usize> {
    lines.iter().enumerate().skip(from).find_map(|(i, line)| {
        let col = line.find(first)?;
        let after = &line[col + first.len()..];
        let next = col + first.len() + (after.len() - after.trim_start_matches(' ').len());
        (next < line.len() && line.find(second) == Some(next)).then_some(i)
    })
}

/// Parses TLC's `\* BEGIN TRANSLATION (chksum(pcal) = "hex" /\ chksum(tla) = "hex")` line
/// (accepting `\in STRING` wildcards and case-insensitive `checksum`/`pluscal`/`tla+` spellings)
fn parse_checksum_line(line: &str) -> Option<Checksums> {
    const PREFIX: &str = "\\* BEGIN TRANSLATION";
    let mut from = 0;
    while let Some(at) = line[from..].find(PREFIX) {
        let start = from + at;
        if let Some(c) = parse_checksum_at(line.as_bytes(), start + PREFIX.len()) {
            return Some(c);
        }
        from = start + 1;
    }
    None
}

fn parse_checksum_at(s: &[u8], mut i: usize) -> Option<Checksums> {
    let ws = |i: &mut usize| {
        while *i < s.len() && matches!(s[*i], b' ' | b'\t' | b'\n' | 0x0B | 0x0C | b'\r') {
            *i += 1;
        }
    };
    let lit = |i: &mut usize, text: &str, ci: bool| -> bool {
        let t = text.as_bytes();
        let ok = s.len() >= *i + t.len()
            && s[*i..*i + t.len()].iter().zip(t).all(|(a, b)| {
                if ci {
                    a.eq_ignore_ascii_case(b)
                } else {
                    a == b
                }
            });
        if ok {
            *i += t.len();
        }
        ok
    };
    let name = |i: &mut usize, alternatives: &[&str]| -> bool {
        if !lit(i, "ch", true) {
            return false;
        }
        let _ = lit(i, "ec", true);
        if !lit(i, "ksum(", true) {
            return false;
        }
        alternatives.iter().any(|alt| lit(i, alt, true))
    };
    let value = |i: &mut usize| -> Option<Option<String>> {
        if lit(i, "=", false) {
            ws(i);
            if !lit(i, "\"", false) {
                return None;
            }
            let begin = *i;
            while *i < s.len() && s[*i].is_ascii_hexdigit() {
                *i += 1;
            }
            let hex = std::str::from_utf8(&s[begin..*i]).ok()?.to_string();
            lit(i, "\"", false).then_some(Some(hex))
        } else if lit(i, "\\in", false) {
            ws(i);
            lit(i, "STRING", false).then_some(None)
        } else {
            None
        }
    };

    let before = i;
    ws(&mut i);
    if i == before || !lit(&mut i, "(", false) {
        return None;
    }
    ws(&mut i);
    if !name(&mut i, &["pluscal)", "pcal)"]) {
        return None;
    }
    ws(&mut i);
    let pcal = value(&mut i)?;
    ws(&mut i);
    if !lit(&mut i, "/\\", false) {
        return None;
    }
    ws(&mut i);
    if !name(&mut i, &["tla+)", "tla)"]) {
        return None;
    }
    ws(&mut i);
    let tla = value(&mut i)?;
    ws(&mut i);
    lit(&mut i, ")", false).then_some(Checksums { pcal, tla })
}

/// The `--json` object for a command line clap refused, in the shape of a failed translation
pub fn usage_error_json(message: &str) -> serde_json::Value {
    serde_json::json!({
        "file": null,
        "ok": false,
        "error": {
            "kind": "options",
            "message": message,
            "file": null,
            "line": null,
            "column": null,
        },
    })
}

fn failure(args: &PcalArgs, file: &str, e: &eyre::Report) -> ExitCode {
    let pcal = e.downcast_ref::<PcalError>();
    let span = pcal.and_then(|p| p.span);
    if args.json {
        let error = serde_json::json!({
            "kind": pcal.map_or("io", |p| p.kind.as_str()),
            "message": pcal.map_or_else(|| format!("{e:#}"), |p| p.message.clone()),
            "file": file,
            "line": span.map(|s| s.line),
            "column": span.map(|s| s.column),
        });
        println!(
            "{}",
            serde_json::json!({"file": file, "ok": false, "error": error})
        );
    } else {
        let at = match span {
            Some(s) => format!("{file}:{}:{}", s.line, s.column),
            None => file.to_string(),
        };
        let message = pcal.map_or_else(|| format!("{e:#}"), |p| p.message.clone());
        eprintln!("{at}: error: {message}");
    }
    ExitCode::from(1)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn java_options_become_long_options() {
        let args: Vec<std::ffi::OsString> = [
            "warpspec",
            "pcal",
            "-wf",
            "-labelRoot",
            "L",
            "-termination",
            "S.tla",
        ]
        .iter()
        .map(Into::into)
        .collect();
        let out: Vec<String> = rewrite_java_options(args)
            .into_iter()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        assert_eq!(
            out,
            [
                "warpspec",
                "pcal",
                "--wf",
                "--label-root",
                "L",
                "--termination",
                "S.tla"
            ]
        );
        // other subcommands keep their arguments
        let check: Vec<std::ffi::OsString> = ["warpspec", "check", "-wf"]
            .iter()
            .map(Into::into)
            .collect();
        assert_eq!(rewrite_java_options(check.clone()), check);
        // a file name after `--` is left alone
        let named: Vec<std::ffi::OsString> = ["warpspec", "pcal", "-wf", "--", "-wf"]
            .iter()
            .map(Into::into)
            .collect();
        let out: Vec<String> = rewrite_java_options(named)
            .into_iter()
            .map(|a| a.to_string_lossy().into_owned())
            .collect();
        assert_eq!(out, ["warpspec", "pcal", "--wf", "--", "-wf"]);
    }

    #[test]
    fn stale_check_suggests_the_same_options() {
        use clap::Parser;
        #[derive(Parser)]
        struct Wrap {
            #[command(flatten)]
            args: PcalArgs,
        }
        let w = Wrap::try_parse_from([
            "x",
            "--check",
            "--wf",
            "--termination",
            "--nocfg",
            "--label-root",
            "L 1",
            "--line-width",
            "70",
            "S.tla",
        ])
        .unwrap();
        assert_eq!(
            w.args.repair_command(std::path::Path::new("dir/S.tla")),
            "warpspec pcal --wf --termination --nocfg --label-root 'L 1' --line-width 70 dir/S.tla"
        );
        let w = Wrap::try_parse_from(["x", "--check", "--", "-it's.tla"]).unwrap();
        assert_eq!(
            w.args.repair_command(std::path::Path::new("-it's.tla")),
            "warpspec pcal -- '-it'\\''s.tla'"
        );
    }

    #[test]
    fn termination_defaults_to_weak_fairness() {
        use clap::Parser;
        #[derive(Parser)]
        struct Wrap {
            #[command(flatten)]
            args: PcalArgs,
        }
        let w = Wrap::try_parse_from(["x", "--termination", "S.tla"]).unwrap();
        assert_eq!(w.args.params().unwrap().fairness_option, FairnessOption::Wf);
        let w = Wrap::try_parse_from(["x", "--termination", "--nof", "S.tla"]).unwrap();
        assert_eq!(
            w.args.params().unwrap().fairness_option,
            FairnessOption::Nof
        );
        assert!(Wrap::try_parse_from(["x", "--wf", "--sf", "S.tla"]).is_err());
    }
}
