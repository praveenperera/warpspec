//! AST-based test ratchet: detects deleted tests and weakened test expectations in git diffs
//!
//! Parses Rust test sources under `tests/` and `crates/*/tests/` at both `base` and `head`
//! revisions using `syn`, catching:
//! - deleted `#[test]` functions (including tests deleted when an entire file is removed)
//! - test functions whose expectations weakened from concrete answers (e.g. `Verdict::Ok`,
//!   `Tlc::Passed`, `Some(0)`, `Some(12)`, `Some(75)`) to stops/refusals (`Some(1)`,
//!   `"stopped"`, `"unsupported"`, `Verdict::Unsupported`, `assert_compiled_declines`) or added
//!   disjunctive stop-or-answer branches

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::Path;
use std::process::{Command, ExitCode};

use clap::Args;
use color_eyre::eyre::{Result, ensure};
use proc_macro2::{TokenStream, TokenTree};
use quote::ToTokens;
use syn::Item;

/// CLI options for `cargo xtask check-test-ratchet`
#[derive(Debug, Args)]
pub struct Options {
    /// Base commit or ref to compare against
    #[arg(long)]
    pub base: String,
    /// Head commit or ref to check (defaults to HEAD)
    #[arg(long, default_value = "HEAD")]
    pub head: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RatchetFinding {
    DeletedTest {
        file: String,
        test: String,
    },
    WeakenedExpectation {
        file: String,
        test: String,
        detail: String,
    },
}

impl fmt::Display for RatchetFinding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::DeletedTest { file, test } => {
                write!(f, "[deleted-test] {file}: `{test}` was removed")
            }
            Self::WeakenedExpectation { file, test, detail } => {
                write!(f, "[weakened-expectation] {file}: `{test}`: {detail}")
            }
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct ExpectationProfile {
    answer_markers: usize,
    stop_markers: usize,
    disjunctive_stop: usize,
}

/// Extracted `#[test]` functions keyed by module-qualified name
fn extract_tests(source: &str) -> BTreeMap<String, ExpectationProfile> {
    let Ok(file) = syn::parse_file(source) else {
        return BTreeMap::new();
    };
    let mut out = BTreeMap::new();
    collect_items(&file.items, "", &mut out);
    out
}

fn collect_items(items: &[Item], prefix: &str, out: &mut BTreeMap<String, ExpectationProfile>) {
    for item in items {
        match item {
            Item::Fn(func) => {
                if func.attrs.iter().any(is_test_attr) {
                    let name = qualify(prefix, &func.sig.ident.to_string());
                    let tokens = func.block.to_token_stream();
                    out.insert(name, analyze_tokens(tokens));
                }
            }
            Item::Mod(module) => {
                if let Some((_, inner)) = &module.content {
                    let next = qualify(prefix, &module.ident.to_string());
                    collect_items(inner, &next, out);
                }
            }
            Item::Macro(mac) if mac.mac.path.is_ident("case_tests") => {
                collect_case_tests(mac.mac.tokens.clone(), prefix, out);
            }
            _ => {}
        }
    }
}

fn collect_case_tests(
    tokens: TokenStream,
    prefix: &str,
    out: &mut BTreeMap<String, ExpectationProfile>,
) {
    let trees: Vec<TokenTree> = tokens.into_iter().collect();
    // `case_tests!(group, check; name => expr, ...)`
    let Some(semi) = trees
        .iter()
        .position(|t| matches!(t, TokenTree::Punct(p) if p.as_char() == ';'))
    else {
        return;
    };
    let group = trees[..semi]
        .iter()
        .find_map(|t| match t {
            TokenTree::Ident(id) => Some(id.to_string()),
            _ => None,
        })
        .unwrap_or_default();
    let base_prefix = if group.is_empty() {
        prefix.to_string()
    } else {
        qualify(prefix, &group)
    };
    let mut i = semi + 1;
    while i < trees.len() {
        if let TokenTree::Ident(name) = &trees[i]
            && i + 2 < trees.len()
            && matches!(&trees[i + 1], TokenTree::Punct(p) if p.as_char() == '=')
            && matches!(&trees[i + 2], TokenTree::Punct(p) if p.as_char() == '>')
        {
            let mut end = i + 3;
            while end < trees.len()
                && !matches!(&trees[end], TokenTree::Punct(p) if p.as_char() == ',')
            {
                end += 1;
            }
            let body: TokenStream = trees[i + 3..end].iter().cloned().collect();
            out.insert(
                qualify(&base_prefix, &name.to_string()),
                analyze_tokens(body),
            );
            i = end + 1;
        } else {
            i += 1;
        }
    }
}

fn qualify(prefix: &str, name: &str) -> String {
    if prefix.is_empty() {
        name.to_string()
    } else {
        format!("{prefix}::{name}")
    }
}

fn is_test_attr(attr: &syn::Attribute) -> bool {
    attr.path().is_ident("test")
        || attr
            .path()
            .segments
            .last()
            .is_some_and(|s| s.ident == "test")
}

#[derive(Clone, Debug)]
enum FlatTok {
    Ident(String),
    Lit(String),
    Punct(char),
    Open,
    Close,
}

fn flatten_stream(stream: TokenStream, out: &mut Vec<FlatTok>) {
    for tt in stream {
        match tt {
            TokenTree::Group(g) => {
                out.push(FlatTok::Open);
                flatten_stream(g.stream(), out);
                out.push(FlatTok::Close);
            }
            TokenTree::Ident(id) => out.push(FlatTok::Ident(id.to_string())),
            TokenTree::Literal(lit) => out.push(FlatTok::Lit(lit.to_string())),
            TokenTree::Punct(p) => out.push(FlatTok::Punct(p.as_char())),
        }
    }
}

fn analyze_tokens(stream: TokenStream) -> ExpectationProfile {
    let mut toks = Vec::new();
    flatten_stream(stream, &mut toks);
    let mut profile = ExpectationProfile::default();

    let ident = |i: usize| match toks.get(i) {
        Some(FlatTok::Ident(s)) => Some(s.as_str()),
        _ => None,
    };
    let lit = |i: usize| match toks.get(i) {
        Some(FlatTok::Lit(s)) => Some(s.as_str()),
        _ => None,
    };
    let punct = |i: usize, c: char| matches!(toks.get(i), Some(FlatTok::Punct(p)) if *p == c);
    let path_sep = |i: usize| punct(i, ':') && punct(i + 1, ':');

    let mut has_if_code_one = false;
    let mut has_answer = false;

    for i in 0..toks.len() {
        // Qualified enum expectations: `Verdict::Ok`, `Tlc::Passed`, `Verdict::Unsupported`, etc.
        if let Some(ty) = ident(i)
            && path_sep(i + 1)
            && let Some(variant) = ident(i + 3)
        {
            match (ty, variant) {
                ("Verdict", "Ok" | "Violated" | "Error" | "ErrorTrace")
                | (
                    "Tlc",
                    "Passed" | "Violated" | "ActionViolated" | "InitViolated" | "Deadlock"
                    | "Evaluation" | "InvEvaluation" | "InvReplay" | "InitEvaluation" | "Successor",
                )
                | ("Ends", "Passes" | "Raises" | "Violates" | "Fails") => {
                    profile.answer_markers += 1;
                    has_answer = true;
                }
                ("Verdict", "Unsupported" | "Refused")
                | ("Tlc", "Unsupported" | "Refused" | "TooLarge" | "Stopped")
                | ("Ends", "Stops") => {
                    profile.stop_markers += 1;
                }
                _ => {}
            }
        }

        // `Some(0)` / `Some(12)` / `Some(13)` / `Some(75)` / `Some(76)` vs `Some(1)`
        if ident(i) == Some("Some")
            && matches!(toks.get(i + 1), Some(FlatTok::Open))
            && let Some(code) = lit(i + 2)
            && matches!(toks.get(i + 3), Some(FlatTok::Close))
        {
            match code {
                "0" | "10" | "11" | "12" | "13" | "75" | "76" => {
                    profile.answer_markers += 1;
                    has_answer = true;
                }
                "1" => {
                    profile.stop_markers += 1;
                    // `if ... == Some(1)` or `Some(0) | Some(1)`
                    if i >= 2 && punct(i - 2, '=') && punct(i - 1, '=') {
                        has_if_code_one = true;
                    }
                    if i >= 1 && punct(i - 1, '|') {
                        profile.disjunctive_stop += 1;
                    }
                }
                _ => {}
            }
        }

        // String report markers
        if let Some(text) = lit(i) {
            match text {
                "\"ok\"" | "\"violation\"" => {
                    profile.answer_markers += 1;
                    has_answer = true;
                }
                "\"stopped\"" | "\"unsupported\"" => {
                    profile.stop_markers += 1;
                }
                _ => {}
            }
        }

        // Helper calls that assert compiled declines / stops
        if let Some(name) = ident(i)
            && matches!(
                name,
                "assert_compiled_declines"
                    | "assert_refused"
                    | "assert_unsupported"
                    | "left_to_interpreter"
            )
        {
            profile.stop_markers += 1;
        }
    }

    if has_if_code_one && has_answer {
        profile.disjunctive_stop += 1;
    }

    profile
}

/// Compare test files between `base_files` and `head_files` (path -> file text)
pub fn compare_test_snapshots(
    base_files: &BTreeMap<String, String>,
    head_files: &BTreeMap<String, String>,
) -> Vec<RatchetFinding> {
    let mut base_tests_by_file: BTreeMap<String, BTreeMap<String, ExpectationProfile>> =
        BTreeMap::new();
    let mut head_tests_by_file: BTreeMap<String, BTreeMap<String, ExpectationProfile>> =
        BTreeMap::new();
    let mut all_head_test_names: BTreeSet<String> = BTreeSet::new();

    for (path, src) in base_files {
        base_tests_by_file.insert(path.clone(), extract_tests(src));
    }
    for (path, src) in head_files {
        let extracted = extract_tests(src);
        for name in extracted.keys() {
            all_head_test_names.insert(name.clone());
        }
        head_tests_by_file.insert(path.clone(), extracted);
    }

    let mut findings = Vec::new();
    for (path, base_tests) in &base_tests_by_file {
        let head_tests = head_tests_by_file.get(path);
        for (name, before) in base_tests {
            match head_tests.and_then(|m| m.get(name)) {
                None => {
                    if !all_head_test_names.contains(name) {
                        findings.push(RatchetFinding::DeletedTest {
                            file: path.clone(),
                            test: name.clone(),
                        });
                    }
                }
                Some(after) => {
                    let weakened_counts = after.stop_markers > before.stop_markers
                        && after.answer_markers < before.answer_markers;
                    let added_disjunctive = after.disjunctive_stop > before.disjunctive_stop;
                    if weakened_counts || added_disjunctive {
                        findings.push(RatchetFinding::WeakenedExpectation {
                            file: path.clone(),
                            test: name.clone(),
                            detail: format!(
                                "answer markers {} -> {}, stop markers {} -> {}, disjunctive {} -> {}",
                                before.answer_markers,
                                after.answer_markers,
                                before.stop_markers,
                                after.stop_markers,
                                before.disjunctive_stop,
                                after.disjunctive_stop,
                            ),
                        });
                    }
                }
            }
        }
    }

    findings
}

fn is_test_source(path: &str) -> bool {
    path.ends_with(".rs")
        && (path.starts_with("tests/") || (path.starts_with("crates/") && path.contains("/tests/")))
}

fn git_show(root: &Path, rev: &str, path: &str) -> Result<Option<String>> {
    let out = Command::new("git")
        .current_dir(root)
        .args(["show", &format!("{rev}:{path}")])
        .output()?;
    if out.status.success() {
        Ok(Some(String::from_utf8_lossy(&out.stdout).into_owned()))
    } else {
        Ok(None)
    }
}

/// Inspect all modified/deleted/added test files in `base..head`
pub fn check_range(root: &Path, base: &str, head: &str) -> Result<Vec<RatchetFinding>> {
    let diff = Command::new("git")
        .current_dir(root)
        .args([
            "diff",
            "--name-only",
            "--no-renames",
            "-z",
            "--end-of-options",
            base,
            head,
            "--",
            "tests/",
            "crates/",
        ])
        .output()?;
    ensure!(
        diff.status.success(),
        "git diff {base}..{head} failed: {}",
        String::from_utf8_lossy(&diff.stderr)
    );
    let paths: Vec<String> = String::from_utf8_lossy(&diff.stdout)
        .split('\0')
        .filter(|p| !p.is_empty() && is_test_source(p))
        .map(str::to_owned)
        .collect();

    let mut base_files = BTreeMap::new();
    let mut head_files = BTreeMap::new();
    for path in paths {
        if let Some(text) = git_show(root, base, &path)? {
            base_files.insert(path.clone(), text);
        }
        if let Some(text) = git_show(root, head, &path)? {
            head_files.insert(path.clone(), text);
        }
    }
    Ok(compare_test_snapshots(&base_files, &head_files))
}

pub fn run(root: &Path, opts: Options) -> Result<ExitCode> {
    let findings = check_range(root, &opts.base, &opts.head)?;
    if findings.is_empty() {
        println!(
            "check-test-ratchet: no deleted tests or weakened expectations in {}..{}",
            opts.base, opts.head
        );
        return Ok(ExitCode::SUCCESS);
    }
    eprintln!(
        "check-test-ratchet: {} regression(s) in {}..{}",
        findings.len(),
        opts.base,
        opts.head
    );
    for finding in findings.iter().take(40) {
        eprintln!("  {finding}");
    }
    if findings.len() > 40 {
        eprintln!("  ... and {} more", findings.len() - 40);
    }
    Ok(ExitCode::FAILURE)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn detects_deleted_test_function() {
        let base = BTreeMap::from([(
            "tests/sample.rs".to_string(),
            "#[test]\nfn keeps_answer() { assert_eq!(code, Some(0)); }\n\
             #[test]\nfn deleted_case() { assert_eq!(code, Some(12)); }\n"
                .to_string(),
        )]);
        let head = BTreeMap::from([(
            "tests/sample.rs".to_string(),
            "#[test]\nfn keeps_answer() { assert_eq!(code, Some(0)); }\n".to_string(),
        )]);
        let findings = compare_test_snapshots(&base, &head);
        assert_eq!(
            findings,
            vec![RatchetFinding::DeletedTest {
                file: "tests/sample.rs".to_string(),
                test: "deleted_case".to_string(),
            }]
        );
    }

    #[test]
    fn detects_weakened_answer_to_stop_and_disjunctive_branch() {
        let base = BTreeMap::from([(
            "tests/check.rs".to_string(),
            "#[test]\nfn model_answers() {\n    assert_eq!(code, Some(0));\n    assert_eq!(v[\"result\"], \"ok\");\n}\n\
             #[test]\nfn exact_violation() {\n    assert_eq!(code, Some(12));\n}\n"
                .to_string(),
        )]);
        let head = BTreeMap::from([(
            "tests/check.rs".to_string(),
            "#[test]\nfn model_answers() {\n    assert_eq!(code, Some(1));\n    assert_eq!(v[\"result\"], \"stopped\");\n    assert_eq!(v[\"error\"][\"reason\"], \"unsupported\");\n}\n\
             #[test]\nfn exact_violation() {\n    if code == Some(1) { assert_eq!(v[\"result\"], \"stopped\"); } else { assert_eq!(code, Some(12)); }\n}\n"
                .to_string(),
        )]);
        let findings = compare_test_snapshots(&base, &head);
        assert_eq!(findings.len(), 2, "{findings:?}");
        assert!(matches!(
            &findings[0],
            RatchetFinding::WeakenedExpectation { test, .. } if test == "exact_violation"
        ));
        assert!(matches!(
            &findings[1],
            RatchetFinding::WeakenedExpectation { test, .. } if test == "model_answers"
        ));
    }

    #[test]
    fn strengthening_or_adding_tests_passes() {
        let base = BTreeMap::from([(
            "tests/check.rs".to_string(),
            "#[test]\nfn restored() { assert_eq!(code, Some(1)); assert_eq!(v[\"result\"], \"stopped\"); }\n"
                .to_string(),
        )]);
        let head = BTreeMap::from([(
            "tests/check.rs".to_string(),
            "#[test]\nfn restored() { assert_eq!(code, Some(0)); assert_eq!(v[\"result\"], \"ok\"); }\n\
             #[test]\nfn brand_new() { assert_eq!(code, Some(12)); }\n"
                .to_string(),
        )]);
        assert!(compare_test_snapshots(&base, &head).is_empty());
    }
}
