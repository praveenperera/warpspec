//! Integration tests that could pass without running their binary

use std::collections::BTreeSet;
use std::fs;
use std::ops::Range;
use std::path::{Path, PathBuf};

use proc_macro2::Delimiter;
use quote::ToTokens;

use super::report::{Found, RuleKind};
use super::rules::{OptionalBinary, TEST_BINARIES};
use super::scan::{
    Tok, at_level, brace_at, flatten, group_end, has_ident, ident_at, literal_text, paren_at,
    parse, punct_at, rel, rust_files,
};

/// The integration tests' source roots: the CLI's, then each crate's that has one
pub(super) fn test_sources(root: &Path, found: &mut Found) -> Vec<PathBuf> {
    let mut dirs = vec![root.join("tests")];
    match fs::read_dir(root.join("crates")) {
        Ok(entries) => dirs.extend(
            entries
                .flatten()
                .map(|entry| entry.path().join("tests"))
                .filter(|tests| tests.is_dir()),
        ),
        Err(e) => found.at_path(
            RuleKind::MissingSource,
            Path::new("crates"),
            None,
            format!("cannot list the crates, so the test-binary rule reads none: {e}"),
        ),
    }
    let mut files = Vec::new();
    for dir in dirs {
        if let Err(e) = rust_files(&dir, &mut files) {
            found.at_path(
                RuleKind::MissingSource,
                &rel(root, &dir),
                None,
                format!("cannot list it, so the test-binary rule reads no test there: {e}"),
            );
        }
    }
    files.sort();
    files
}

/// One function of a test file, by its tokens
pub(super) struct TestFn<'a> {
    pub(super) name: &'a str,
    line: usize,
    returns: &'a [Tok],
    /// Where `body` stands among the file's tokens
    pub(super) at: Range<usize>,
    pub(super) body: &'a [Tok],
}

impl TestFn<'_> {
    fn returns_option(&self) -> bool {
        has_ident(self.returns, &["Option"])
    }

    /// Whether it returns a path or command, rather than what running one gave
    fn returns_optional_path(&self) -> bool {
        let paths = ["PathBuf", "Path", "OsString", "OsStr", "Command"];
        self.returns_option() && has_ident(self.returns, &paths)
    }
}

/// Every function with a body, nested ones included
pub(super) fn test_fns(toks: &[Tok]) -> Vec<TestFn<'_>> {
    (0..toks.len())
        .filter_map(|i| {
            ident_at(toks, i).filter(|(s, _)| *s == "fn")?;
            let (name, line) = ident_at(toks, i + 1)?;
            let open = at_level(toks, i + 2, |j| brace_at(toks, j) || punct_at(toks, j, ';'))
                .filter(|&j| brace_at(toks, j))?;
            let arrow = at_level(toks, i + 2, |j| {
                j >= open || (punct_at(toks, j, '-') && punct_at(toks, j + 1, '>'))
            })?;
            let returns = at_level(toks, arrow, |j| {
                j >= open || ident_at(toks, j).is_some_and(|(s, _)| s == "where")
            })?;
            let at = open..group_end(toks, open);
            Some(TestFn {
                name,
                line,
                returns: &toks[arrow..returns],
                body: &toks[at.clone()],
                at,
            })
        })
        .collect()
}

/// The `/`-separated components of a string literal
pub(super) fn components(lit: &str) -> Vec<String> {
    literal_text(lit)
        .map(|text| text.split(['/', '\\']).map(str::to_owned).collect())
        .unwrap_or_default()
}

/// Whether `component` is one of [`TEST_BINARIES`], with or without an executable suffix
pub(super) fn is_test_binary(component: &str) -> bool {
    let name = component
        .strip_suffix(".exe")
        .or_else(|| component.strip_suffix("{}"))
        .unwrap_or(component);
    TEST_BINARIES.contains(&name)
}

/// The lines where `CARGO_BIN_EXE_*` is named, with whether `env!` names it
pub(super) fn bin_exe_lines(toks: &[Tok]) -> Vec<(usize, bool)> {
    toks.iter()
        .enumerate()
        .filter_map(|(i, t)| {
            let Tok::Lit(lit, line) = t else { return None };
            if !literal_text(lit)?.starts_with("CARGO_BIN_EXE_") {
                return None;
            }
            let by_env = i >= 3
                && ident_at(toks, i - 3).is_some_and(|(s, _)| s == "env")
                && punct_at(toks, i - 2, '!')
                && matches!(toks[i - 1], Tok::Open(_));
            Some((*line, by_env))
        })
        .collect()
}

/// The line where `body` names a test binary in a build directory, in one path or across the
/// parts it joins
pub(super) fn build_directory_line(body: &[Tok]) -> Option<usize> {
    let mut profile = false;
    let mut binary = None;
    for t in body {
        let Tok::Lit(lit, line) = t else { continue };
        let parts = components(lit);
        profile |= parts.iter().any(|p| p == "release" || p == "debug")
            || parts.iter().any(|p| p == "target") && parts.iter().any(|p| p.starts_with('{'));
        if binary.is_none() && parts.last().is_some_and(|p| is_test_binary(p)) {
            binary = Some(*line);
        }
    }
    binary.filter(|_| profile)
}

/// Whether `toks` name a test binary: its Cargo variable, a helper that finds it, or a
/// variable bound to either
pub(super) fn names_binary(
    toks: &[Tok],
    helpers: &BTreeSet<String>,
    locals: &BTreeSet<&str>,
) -> bool {
    !bin_exe_lines(toks).is_empty()
        || (0..toks.len()).any(|i| {
            ident_at(toks, i).is_some_and(|(s, _)| {
                locals.contains(s) || (helpers.contains(s) && paren_at(toks, i + 1))
            })
        })
}

/// What tells whether a path or a lookup has a binary
pub(super) const PRESENCE_TESTS: &[&str] = &[
    "exists",
    "try_exists",
    "is_file",
    "metadata",
    "is_some",
    "is_none",
    "is_ok",
    "is_err",
];

/// Whether `toks` start a process, whose result says more than whether its binary exists
pub(super) fn runs_process(toks: &[Tok]) -> bool {
    has_ident(toks, &["Command", "output", "status", "spawn"])
}

/// Whether `toks` are a started process's own `Result`, which fails when its binary is missing
pub(super) fn is_start_result(toks: &[Tok]) -> bool {
    matches!(
        toks,
        [.., Tok::Punct('.', _), Tok::Ident(start, _), Tok::Open(Delimiter::Parenthesis), Tok::Close]
            if matches!(start.as_str(), "output" | "status" | "spawn")
    )
}

/// The lines where `body` returns because a test binary is missing
pub(super) fn skip_lines(body: &[Tok], helpers: &BTreeSet<String>) -> Vec<usize> {
    let returns = |open: usize| has_ident(&body[open..group_end(body, open)], &["return"]);
    let mut locals = BTreeSet::new();
    let mut lines = Vec::new();
    for i in 0..body.len() {
        let Some((keyword, line)) = ident_at(body, i) else {
            continue;
        };
        match keyword {
            // `if let` and `while let` bind in their condition, read below
            "let" if !matches!(&body[i - 1], Tok::Ident(s, _) if s == "if" || s == "while") => {
                let Some(assign) = at_level(body, i + 1, |j| {
                    punct_at(body, j, '=') || punct_at(body, j, ';')
                })
                .filter(|&j| punct_at(body, j, '=')) else {
                    continue;
                };
                let end = at_level(body, assign, |j| punct_at(body, j, ';')).unwrap_or(body.len());
                let otherwise = at_level(body, assign, |j| {
                    j >= end
                        || (ident_at(body, j).is_some_and(|(s, _)| s == "else")
                            && brace_at(body, j + 1)
                            && group_end(body, j + 1) == end)
                })
                .filter(|&j| j < end);
                let value = &body[assign..otherwise.unwrap_or(end)];
                if !names_binary(value, helpers, &locals) {
                    continue;
                }
                let runs = runs_process(value);
                if let Some(at) = otherwise
                    && (!runs || is_start_result(value))
                    && returns(at + 1)
                {
                    lines.push(line);
                }
                if runs {
                    continue;
                }
                let named = body[i + 1..assign].iter().filter_map(|t| match t {
                    Tok::Ident(s, _) => Some(s.as_str()),
                    _ => None,
                });
                locals.extend(named.filter(|s| {
                    s.starts_with(|c: char| c.is_ascii_lowercase()) && *s != "mut" && *s != "ref"
                }));
            }
            "if" | "match" => {
                let Some(open) = at_level(body, i + 1, |j| brace_at(body, j)) else {
                    continue;
                };
                let subject = &body[i + 1..open];
                let looked_up = (0..subject.len()).any(|j| {
                    ident_at(subject, j).is_some_and(|(s, _)| helpers.contains(s))
                        && paren_at(subject, j + 1)
                });
                let tested = has_ident(subject, PRESENCE_TESTS) || is_start_result(subject);
                if !looked_up && !(tested && names_binary(subject, helpers, &locals)) {
                    continue;
                }
                let end = group_end(body, open);
                let otherwise = ident_at(body, end).is_some_and(|(s, _)| s == "else")
                    && brace_at(body, end + 1)
                    && returns(end + 1);
                if returns(open) || otherwise {
                    lines.push(line);
                }
            }
            _ => {}
        }
    }
    lines
}

pub(super) fn check_test_binaries(root: &Path, found: &mut Found) {
    let files: Vec<(PathBuf, Vec<Tok>)> = test_sources(root, found)
        .into_iter()
        .filter_map(|path| {
            let (_, file) = parse(root, &path, found)?;
            let mut toks = Vec::new();
            flatten(file.into_token_stream(), &mut toks, true);
            Some((rel(root, &path), toks))
        })
        .collect();
    if files.is_empty() {
        found.at_path(
            RuleKind::MissingSource,
            Path::new("tests"),
            None,
            "has no test, so the test-binary rule reads nothing; update test_sources in \
             xtask/src/arch/rules.rs if the tests moved"
                .to_owned(),
        );
    }

    let mut hit = |how: OptionalBinary, path: &Path, line: usize| {
        found.at_path(
            RuleKind::OptionalTestBinary(how),
            path,
            Some(line),
            how.why().to_owned(),
        );
    };
    let mut helpers = BTreeSet::new();
    for (path, toks) in &files {
        for (line, by_env) in bin_exe_lines(toks) {
            if !by_env {
                hit(OptionalBinary::RuntimeVariable, path, line);
            }
        }
        for f in test_fns(toks) {
            let directory = build_directory_line(f.body);
            if let Some(line) = directory {
                hit(OptionalBinary::BuildDirectory, path, line);
            }
            let at_run_time = bin_exe_lines(f.body).iter().any(|(_, by_env)| !by_env);
            if f.returns_option() && (directory.is_some() || at_run_time) {
                helpers.insert(f.name.to_owned());
            }
        }
    }
    // a helper can wrap another
    loop {
        let known = helpers.len();
        for f in files.iter().flat_map(|(_, toks)| test_fns(toks)) {
            if f.returns_optional_path() && names_binary(f.body, &helpers, &BTreeSet::new()) {
                helpers.insert(f.name.to_owned());
            }
        }
        if helpers.len() == known {
            break;
        }
    }
    for (path, toks) in &files {
        for f in test_fns(toks) {
            if f.returns_option() && helpers.contains(f.name) {
                hit(OptionalBinary::OptionalHelper, path, f.line);
            }
        }
    }
    for (path, toks) in &files {
        for f in test_fns(toks) {
            for line in skip_lines(f.body, &helpers) {
                hit(OptionalBinary::SkippedTest, path, line);
            }
        }
    }
}
