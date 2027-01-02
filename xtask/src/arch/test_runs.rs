//! Tests that run the command line from another package, or the `rustc` backend when nobody
//! asked for it

use std::collections::BTreeSet;
use std::ops::Range;
use std::path::{Path, PathBuf};

use proc_macro2::Delimiter;
use quote::ToTokens;

use super::binaries::{test_fns, test_sources};
use super::report::{Found, RuleKind};
use super::rules::{CLI, CPU_ENGINES, RUNNER_BUILDS, RUSTC_GATES, RUSTC_TESTS, TEST_GATE};
use super::scan::{
    Tok, at_level, brace_at, flatten, group_end, has_ident, ident_at, literal_text, paren_at,
    parse, path_sep_at, punct_at, rel, rust_files, use_leaves,
};

pub(super) fn check_test_runs(root: &Path, found: &mut Found) {
    // `check_test_binaries` reads the same files and reports one it cannot list or parse
    let mut unreadable = Found::default();
    for path in test_sources(root, &mut unreadable) {
        let Some((_, file)) = parse(root, &path, &mut unreadable) else {
            continue;
        };
        let mut toks = Vec::new();
        flatten(file.into_token_stream(), &mut toks, true);
        let path: PathBuf = rel(root, &path);
        if path.starts_with("crates") {
            for line in cli_run_lines(&toks) {
                found.at_path(
                    RuleKind::CliRunOutsidePackage,
                    &path,
                    Some(line),
                    "builds or starts the command line, which Cargo builds only for the tests of \
                     its own package; move the test to tests/ and run it through \
                     tests/support/harness.rs"
                        .to_owned(),
                );
            }
        }
        if path == Path::new(TEST_GATE) {
            continue;
        }
        if path.starts_with("tests") {
            let about: Vec<_> = RUSTC_TESTS
                .iter()
                .filter(|t| path == Path::new(t.path))
                .collect();
            let names: Vec<_> = about.iter().map(|t| t.test).collect();
            let mut lone = lone_rustc_lines(&toks, &names);
            let builds = ungated_builds(&toks, &names);
            lone.exempted.extend(builds.exempted);
            report_builds(&path, builds.ungated, found);
            for line in lone.ungated {
                found.at_path(
                    RuleKind::UngatedRustcRun,
                    &path,
                    Some(line),
                    "selects `rustc` on every test run; take the backend from \
                     `harness::active_backends` or `harness::active_rows`, which keep `rustc` for \
                     WARPSPEC_TEST_RUSTC=1"
                        .to_owned(),
                );
            }
            for line in rustc_return_lines(&toks) {
                found.at_path(
                    RuleKind::RustcTestReturns,
                    &path,
                    Some(line),
                    "returns where `rustc` is left out, so the test passes without a check; loop \
                     over `harness::active_backends`, which panics when nothing is left to run"
                        .to_owned(),
                );
            }
            for t in about {
                if !lone.exempted.contains(t.test) {
                    found.at_path(
                        RuleKind::StaleRustcTest { test: t.test },
                        &path,
                        None,
                        format!(
                            "`{}`, listed in RUSTC_TESTS as it {}, runs no `rustc` of its own; \
                             drop it from the list",
                            t.test, t.reason
                        ),
                    );
                }
            }
        }
        for line in ungated_rustc_lines(&toks) {
            found.at_path(
                RuleKind::UngatedRustcRun,
                &path,
                Some(line),
                "runs each backend of a list that names `rustc` on every test run; iterate it \
                 through `harness::active_backends`, which keeps `rustc` for \
                 WARPSPEC_TEST_RUSTC=1"
                    .to_owned(),
            );
        }
    }
}

/// Reports each unit test of the command that builds a runner past the gate
pub(super) fn check_unit_test_builds(root: &Path, found: &mut Found) {
    // the rules of the single owners read the same files and report one they cannot list or parse
    let (mut files, mut unreadable) = (Vec::new(), Found::default());
    let _ = rust_files(&root.join("src"), &mut files);
    for path in files {
        let Some((_, file)) = parse(root, &path, &mut unreadable) else {
            continue;
        };
        let mut toks = Vec::new();
        flatten(file.into_token_stream(), &mut toks, true);
        let path = rel(root, &path);
        let own: Vec<_> = RUNNER_BUILDS
            .iter()
            .filter(|(file, _)| path == Path::new(file))
            .map(|&(_, name)| name)
            .collect();
        report_builds(&path, ungated_builds(&toks, &own).ungated, found);
    }
}

fn report_builds(path: &Path, lines: BTreeSet<usize>, found: &mut Found) {
    for line in lines {
        found.at_path(
            RuleKind::UngatedRustcRun,
            path,
            Some(line),
            "builds a `rustc` runner on every test run; take the engine from \
             `active_rows([.., (\"rustc\", Engine::Rustc)], ..)` of tests/support/backends.rs and \
             build in its `Engine::Rustc =>` arm"
                .to_owned(),
        );
    }
}

fn text_at(toks: &[Tok], i: usize) -> Option<(String, usize)> {
    match toks.get(i) {
        Some(Tok::Lit(lit, line)) => Some((literal_text(lit)?, *line)),
        _ => None,
    }
}

/// The lines that name the command line's binary, build it, or start one on `PATH`
fn cli_run_lines(toks: &[Tok]) -> Vec<usize> {
    let names_cli = |i: usize| text_at(toks, i).is_some_and(|(text, _)| text == CLI);
    (0..toks.len())
        .filter_map(|i| {
            if let Some((name, line)) = ident_at(toks, i) {
                let starts = name == "Command"
                    && path_sep_at(toks, i + 1)
                    && ident_at(toks, i + 3).is_some_and(|(s, _)| s == "new")
                    && paren_at(toks, i + 4)
                    && names_cli(i + 5);
                return starts.then_some(line);
            }
            let (text, line) = text_at(toks, i)?;
            let selects = match text.split_once('=') {
                Some((flag, name)) => is_cargo_selector(flag) && name == CLI,
                None => is_cargo_selector(&text) && punct_at(toks, i + 1, ',') && names_cli(i + 2),
            };
            (selects || text.strip_prefix("CARGO_BIN_EXE_") == Some(CLI)).then_some(line)
        })
        .collect()
}

fn is_cargo_selector(flag: &str) -> bool {
    matches!(flag, "--bin" | "--package" | "-p")
}

/// The names bound to a list of backends with `rustc` in it
#[derive(Clone, Default, PartialEq)]
struct Lists {
    variables: BTreeSet<String>,
    fields: BTreeSet<String>,
}

/// The lines that run each backend of a list that names `rustc`, past the harness
fn ungated_rustc_lines(toks: &[Tok]) -> BTreeSet<usize> {
    let mut lines = BTreeSet::new();
    let shared = shared_lists(toks, &mut lines);
    for f in test_fns(toks) {
        let scan = Scan::new(f.body);
        let mut lists = shared.clone();
        loop {
            let before = lists.clone();
            scan.bind_locals(&mut lists);
            if lists == before {
                break;
            }
        }
        lines.extend(scan.runs(&lists));
    }
    lines
}

/// The file's constants and struct fields that hold a list. One another file can see is a
/// violation itself, since no rule here follows it there
fn shared_lists(toks: &[Tok], lines: &mut BTreeSet<usize>) -> Lists {
    let scan = Scan::new(toks);
    let mut lists = Lists::default();
    loop {
        let before = lists.clone();
        for i in 0..toks.len() {
            let Some((keyword, _)) = ident_at(toks, i) else {
                continue;
            };
            if matches!(keyword, "const" | "static")
                && let Some((name, line)) = ident_at(toks, i + 1)
                && let Some(value) = scan.assigned(i + 2)
                && scan.holds_list(value, &lists)
            {
                lists.variables.insert(name.to_owned());
                if is_public(toks, i) {
                    lines.insert(line);
                }
            }
            if scan.is_field(i) && scan.field_holds_list(i, &lists) {
                lists.fields.insert(keyword.to_owned());
            }
        }
        if lists == before {
            return lists;
        }
    }
}

/// Whether the item whose keyword is at `at` starts with `pub` or `pub(..)`
fn is_public(toks: &[Tok], at: usize) -> bool {
    (0..at).rev().take(8).any(|i| {
        ident_at(toks, i).is_some_and(|(s, _)| s == "pub")
            && (i + 1 == at || paren_at(toks, i + 1) && group_end(toks, i + 1) == at)
    })
}

/// The condition and the opening token of the body of the `if` at `i`
fn if_block(toks: &[Tok], i: usize) -> Option<(&[Tok], usize)> {
    ident_at(toks, i).filter(|(s, _)| *s == "if")?;
    let open = at_level(toks, i + 1, |j| brace_at(toks, j))?;
    Some((&toks[i + 1..open], open))
}

/// The body of the `if` at `i` where its condition holds only for a backend that is `rustc`
fn is_rustc_branch(toks: &[Tok], i: usize) -> Option<usize> {
    let (condition, open) = if_block(toks, i)?;
    let compares = (2..condition.len()).any(|j| {
        is_backend(condition, j, "rustc")
            && punct_at(condition, j - 1, '=')
            && punct_at(condition, j - 2, '=')
    });
    let weakened =
        (0..condition.len()).any(|j| punct_at(condition, j, '!') || punct_at(condition, j, '|'));
    (compares && !weakened).then_some(open)
}

/// The lines of each `if` that asks whether `rustc` runs and returns, which ends a test that
/// has checked nothing as passed
fn rustc_return_lines(toks: &[Tok]) -> Vec<usize> {
    (0..toks.len())
        .filter_map(|i| {
            let (condition, open) = if_block(toks, i)?;
            let returns = has_ident(condition, &["test_rustc_enabled"])
                && has_ident(&toks[open..group_end(toks, open)], &["return"]);
            returns.then(|| ident_at(toks, i).map(|(_, line)| line))?
        })
        .collect()
}

fn is_backend(toks: &[Tok], i: usize, name: &str) -> bool {
    text_at(toks, i).is_some_and(|(text, _)| text == name)
}

/// Whether the `rustc::prepare` at `i` is asked only for its refusal or the label of its model,
/// which builds nothing
fn only_emits(toks: &[Tok], i: usize, opens: &[Option<usize>]) -> bool {
    let mut end = i + 4;
    if !paren_at(toks, end) {
        return false;
    }
    loop {
        end = group_end(toks, end);
        if !punct_at(toks, end, '.') {
            break;
        }
        match ident_at(toks, end + 1) {
            Some(("label" | "is_ok" | "is_err" | "unwrap_err", _)) => return true,
            Some(("unwrap" | "expect", _)) if paren_at(toks, end + 2) => end += 2,
            _ => return false,
        }
    }
    opens[i].is_some_and(|open| {
        open >= 2
            && ident_at(toks, open - 2).is_some_and(|(s, _)| s == "matches")
            && punct_at(toks, open - 1, '!')
            && !(open + 1..i).any(|j| punct_at(toks, j, ','))
    })
}

/// The places that name `rustc::prepare`, where each runner starts, other than in a function of
/// `about` or in the arm for an engine that came through the gate
fn ungated_builds(toks: &[Tok], about: &[&str]) -> Lone {
    let scan = Scan::new(toks);
    let opens = enclosing(toks);
    let fns = test_fns(toks);
    let engine = |i: usize| {
        ident_at(toks, i).is_some_and(|(s, _)| s == "Engine")
            && path_sep_at(toks, i + 1)
            && ident_at(toks, i + 3).is_some_and(|(s, _)| s == "Rustc")
    };
    let arm = |i: usize| engine(i) && punct_at(toks, i + 4, '=') && punct_at(toks, i + 5, '>');
    // an import would let a call go by another name
    let mut lone = Lone {
        ungated: use_leaves(toks)
            .into_iter()
            .filter(|leaf| {
                let from = leaf.path.iter().rev().nth(1);
                from.is_some_and(|s| s == "rustc")
                    && leaf.path.last().is_some_and(|s| s == "prepare" || s == "*")
            })
            .map(|leaf| leaf.line)
            .collect(),
        ..Lone::default()
    };
    for i in 0..toks.len() {
        let Some(("rustc", line)) = ident_at(toks, i) else {
            continue;
        };
        if !(path_sep_at(toks, i + 1) && ident_at(toks, i + 3).is_some_and(|(s, _)| s == "prepare"))
            || only_emits(toks, i, &opens)
        {
            continue;
        }
        let within = fns.iter().rev().find(|f| f.at.contains(&i));
        if let Some(f) = within.filter(|f| about.contains(&f.name)) {
            lone.exempted.insert(f.name.to_owned());
            continue;
        }
        let gated = within.is_some_and(|f| {
            let mut values = f.at.clone().filter(|&j| engine(j) && !arm(j)).peekable();
            let in_arm = f.at.clone().filter(|&j| arm(j)).any(|j| {
                let value = j + 6;
                let end = if brace_at(toks, value) {
                    Some(group_end(toks, value))
                } else {
                    at_level(toks, value, |k| {
                        punct_at(toks, k, ',') || matches!(toks[k], Tok::Close)
                    })
                };
                end.is_some_and(|end| (value..end).contains(&i))
            });
            in_arm && values.peek().is_some() && values.all(|j| scan.is_gated(j))
        });
        if !gated {
            lone.ungated.insert(line);
        }
    }
    lone
}

/// The places that select `rustc` outside a list of backends
#[derive(Default)]
struct Lone {
    ungated: BTreeSet<usize>,
    /// The functions of `about` with such a place
    exempted: BTreeSet<String>,
}

/// Each `rustc` that is a run rather than a name: an element of a row or of an argument list,
/// an argument of a call or macro, or a value kept for one
fn lone_rustc_lines(toks: &[Tok], about: &[&str]) -> Lone {
    let scan = Scan::new(toks);
    let opens = enclosing(toks);
    let exempt: Vec<_> = test_fns(toks)
        .into_iter()
        .filter(|f| about.contains(&f.name))
        .collect();
    let mut lone = Lone::default();
    for i in 0..toks.len() {
        let Some((text, line)) = text_at(toks, i) else {
            continue;
        };
        let flag = text == "--cpu-backend=rustc";
        if !(flag || text == "rustc" && !scan.only_names(i, &opens)) || scan.is_gated(i) {
            continue;
        }
        match exempt.iter().find(|f| f.at.contains(&i)) {
            Some(f) => lone.exempted.insert(f.name.to_owned()),
            None => lone.ungated.insert(line),
        };
    }
    lone
}

/// The opening token of the group each token stands in
fn enclosing(toks: &[Tok]) -> Vec<Option<usize>> {
    let mut stack = Vec::new();
    toks.iter()
        .enumerate()
        .map(|(i, t)| {
            if matches!(t, Tok::Close) {
                stack.pop();
            }
            let open = stack.last().copied();
            if matches!(t, Tok::Open(_)) {
                stack.push(i);
            }
            open
        })
        .collect()
}

/// One token range with the groups the harness filters marked
struct Scan<'a> {
    toks: &'a [Tok],
    gated: Vec<Range<usize>>,
}

impl<'a> Scan<'a> {
    fn new(toks: &'a [Tok]) -> Self {
        let gated = (0..toks.len())
            .filter(|&i| {
                ident_at(toks, i).is_some_and(|(s, _)| RUSTC_GATES.contains(&s))
                    && (paren_at(toks, i + 1) || brace_at(toks, i + 1))
            })
            .map(|i| i + 1)
            .chain((0..toks.len()).filter_map(|i| is_rustc_branch(toks, i)))
            .map(|open| open..group_end(toks, open))
            .collect();
        Scan { toks, gated }
    }

    fn is_gated(&self, i: usize) -> bool {
        self.gated.iter().any(|group| group.contains(&i))
    }

    fn opens_bracket(&self, i: usize) -> bool {
        matches!(self.toks.get(i), Some(Tok::Open(Delimiter::Bracket)))
    }

    /// Whether the `rustc` at `i` starts no run where it stands: a pattern, a comparison, an
    /// expected value, a key, a tool's name, or an element of a list of backends, which
    /// [`ungated_rustc_lines`] follows
    fn only_names(&self, i: usize, opens: &[Option<usize>]) -> bool {
        let mut value = i..i + 1;
        loop {
            if self.is_compared(&value) {
                return true;
            }
            let Some(open) = opens[value.start] else {
                return false;
            };
            let before = |back: usize| open.checked_sub(back).and_then(|j| ident_at(self.toks, j));
            match self.toks[open] {
                _ if open > 0 && punct_at(self.toks, open - 1, '!') && before(2).is_some() => {
                    return before(2).is_some_and(|(name, _)| {
                        name == "matches"
                            || name.starts_with("assert")
                            || self.asks_harness("macro_rules", name)
                    });
                }
                Tok::Open(Delimiter::Bracket) => {
                    let indexes = open > 0
                        && (before(1).is_some_and(|(s, _)| s != "in")
                            || matches!(self.toks[open - 1], Tok::Close));
                    let tools = split_items(self.toks, open)
                        .iter()
                        .any(|item| item.len() == 1 && is_backend(self.toks, item.start, "cargo"));
                    let list = self.is_list(open) && !self.is_argument(open, opens);
                    return value.start == i && (indexes || tools || list);
                }
                Tok::Open(Delimiter::Parenthesis) => match before(1) {
                    Some(("Some", _)) => value = open - 1..group_end(self.toks, open),
                    Some(("join", _)) => return true,
                    Some(("new", _)) => {
                        return before(4).is_some_and(|(s, _)| s == "Command");
                    }
                    Some(("in", _)) | None => value = open..group_end(self.toks, open),
                    Some(_) => return false,
                },
                _ => return false,
            }
        }
    }

    /// Whether the bracket at `open` is an argument of a function that no rule here sees go
    /// through the harness
    fn is_argument(&self, open: usize, opens: &[Option<usize>]) -> bool {
        opens[open].is_some_and(|call| {
            paren_at(self.toks, call)
                && call > 0
                && ident_at(self.toks, call - 1).is_some_and(|(s, _)| {
                    !matches!(s, "in" | "Some") && !self.asks_harness("fn", s)
                })
        })
    }

    /// Whether `value` is a pattern, one side of `==` or `!=`, or the value of the arm for
    /// `rustc`
    fn is_compared(&self, value: &Range<usize>) -> bool {
        let pair = |i: usize, first: &[char]| {
            first.iter().any(|&c| punct_at(self.toks, i, c)) && punct_at(self.toks, i + 1, '=')
        };
        let (start, end) = (value.start, value.end);
        let literal = |i: usize| matches!(self.toks.get(i), Some(Tok::Lit(..)));
        pair(end, &['=', '!'])
            || start >= 2 && pair(start - 2, &['=', '!'])
            || punct_at(self.toks, end, '=') && punct_at(self.toks, end + 1, '>')
            || punct_at(self.toks, end, '|') && literal(end + 1)
            || start >= 2 && punct_at(self.toks, start - 1, '|') && literal(start - 2)
            || start >= 3
                && punct_at(self.toks, start - 2, '=')
                && punct_at(self.toks, start - 1, '>')
                && (is_backend(self.toks, start - 3, "rustc")
                    || ident_at(self.toks, start - 3).is_some_and(|(s, _)| s == "Rustc"))
    }

    /// Whether this file defines a `fn` or `macro_rules!` of that name that goes through the
    /// harness
    fn asks_harness(&self, keyword: &str, name: &str) -> bool {
        (0..self.toks.len()).any(|i| {
            let named = if keyword == "fn" { i + 1 } else { i + 2 };
            ident_at(self.toks, i).is_some_and(|(s, _)| s == keyword)
                && ident_at(self.toks, named).is_some_and(|(s, _)| s == name)
                && at_level(self.toks, named, |j| brace_at(self.toks, j)).is_some_and(|open| {
                    has_ident(&self.toks[open..group_end(self.toks, open)], RUSTC_GATES)
                })
        })
    }

    /// Whether the bracket at `open` lists `rustc` beside another engine
    fn is_list(&self, open: usize) -> bool {
        if !self.opens_bracket(open) {
            return false;
        }
        let (mut rustc, mut other) = (false, false);
        for item in split_items(self.toks, open) {
            let Some(last) = item.clone().next_back() else {
                continue;
            };
            if let (1, Some((name, _))) = (item.len(), text_at(self.toks, last)) {
                rustc |= name == "rustc";
                other |= CPU_ENGINES.contains(&name.as_str());
            }
            other |= ident_at(self.toks, last).is_some_and(|(s, _)| s == "AUTO_COLD");
        }
        rustc && other
    }

    /// The end of a list written or named at `i`, unless the harness filters it
    fn list_at(&self, i: usize, lists: &Lists) -> Option<usize> {
        if self.is_gated(i) {
            return None;
        }
        if self.is_list(i) {
            return Some(group_end(self.toks, i));
        }
        let (name, _) = ident_at(self.toks, i)?;
        let names = if i > 0 && punct_at(self.toks, i - 1, '.') {
            &lists.fields
        } else {
            &lists.variables
        };
        names.contains(name).then_some(i + 1)
    }

    /// The list at `i` as a value, rather than the receiver of a method or a macro's name
    fn value_at(&self, i: usize, lists: &Lists) -> bool {
        self.list_at(i, lists)
            .is_some_and(|end| !punct_at(self.toks, end, '.'))
    }

    /// Whether a list is the value of `range`, or of one of its branches
    fn holds_list(&self, range: Range<usize>, lists: &Lists) -> bool {
        let mut i = range.start;
        while i < range.end {
            if self.value_at(i, lists) {
                return true;
            }
            // an argument is the callee's, and an array's element is a row of a table
            let called = paren_at(self.toks, i) && i > 0 && ident_at(self.toks, i - 1).is_some();
            i = if called || self.opens_bracket(i) {
                group_end(self.toks, i)
            } else {
                i + 1
            };
        }
        false
    }

    /// What the binding whose pattern or type starts at `from` is assigned
    fn assigned(&self, from: usize) -> Option<Range<usize>> {
        let stop = |j: usize| punct_at(self.toks, j, '=') || punct_at(self.toks, j, ';');
        let assign = at_level(self.toks, from, stop).filter(|&j| punct_at(self.toks, j, '='))?;
        let end = at_level(self.toks, assign, |j| punct_at(self.toks, j, ';'))?;
        Some(assign + 1..end)
    }

    fn is_field(&self, i: usize) -> bool {
        punct_at(self.toks, i + 1, ':') && !path_sep_at(self.toks, i + 1)
    }

    fn field_holds_list(&self, i: usize, lists: &Lists) -> bool {
        let value = i + 2 + usize::from(punct_at(self.toks, i + 2, '&'));
        self.value_at(value, lists)
    }

    /// Adds the variables that `let` or a loop over a table binds to a list
    fn bind_locals(&self, lists: &mut Lists) {
        for i in 0..self.toks.len() {
            match ident_at(self.toks, i) {
                Some(("let", _)) => {
                    let mutable = ident_at(self.toks, i + 1).is_some_and(|(s, _)| s == "mut");
                    let at = i + 1 + usize::from(mutable);
                    if let Some((name, _)) = ident_at(self.toks, at)
                        && let Some(value) = self.assigned(at + 1)
                        && self.holds_list(value, lists)
                    {
                        lists.variables.insert(name.to_owned());
                    }
                }
                Some(("for", _)) => {
                    if let Some(table) = self.loop_at(i) {
                        self.bind_row(&table, lists);
                    }
                }
                _ => {}
            }
        }
    }

    /// Binds the part of a loop's pattern that takes a list from each row of the table it reads
    fn bind_row(&self, each: &Loop, lists: &mut Lists) {
        let open = each.over.start + usize::from(punct_at(self.toks, each.over.start, '&'));
        if !self.opens_bracket(open) {
            return;
        }
        for row in split_items(self.toks, open) {
            if !paren_at(self.toks, row.start) {
                if self.holds_list(row, lists) {
                    self.bind_pattern(each.pattern.clone(), lists);
                }
                continue;
            }
            let parts = if paren_at(self.toks, each.pattern.start) {
                split_items(self.toks, each.pattern.start)
            } else {
                Vec::new()
            };
            for (value, part) in split_items(self.toks, row.start).into_iter().zip(parts) {
                if self.holds_list(value, lists) {
                    self.bind_pattern(part, lists);
                }
            }
        }
    }

    fn bind_pattern(&self, pattern: Range<usize>, lists: &mut Lists) {
        if let Some((name, _)) = pattern
            .last()
            .and_then(|last| ident_at(self.toks, last))
            .filter(|(s, _)| *s != "_")
        {
            lists.variables.insert(name.to_owned());
        }
    }

    fn loop_at(&self, at: usize) -> Option<Loop> {
        let word = |j: usize| ident_at(self.toks, j).is_some_and(|(s, _)| s == "in");
        let start = at_level(self.toks, at + 1, |j| word(j) || brace_at(self.toks, j))
            .filter(|&j| word(j))?;
        let open = at_level(self.toks, start + 1, |j| brace_at(self.toks, j))?;
        Some(Loop {
            pattern: at + 1..start,
            over: start + 1..open,
            body: open..group_end(self.toks, open),
        })
    }

    /// The lines that go through a list
    fn runs(&self, lists: &Lists) -> Vec<usize> {
        let mut lines = Vec::new();
        let mut asked = Vec::new();
        for i in 0..self.toks.len() {
            let Some(("for", line)) = ident_at(self.toks, i) else {
                continue;
            };
            let Some(each) = self.loop_at(i) else {
                continue;
            };
            if has_ident(&self.toks[each.body.clone()], &["test_rustc_enabled"]) {
                asked.push(each.over);
            } else if self.goes_through(each.over, lists) {
                lines.push(line);
            }
        }
        for i in 0..self.toks.len() {
            let Some(end) = self.list_at(i, lists) else {
                continue;
            };
            if let Some((method, line)) = ident_at(self.toks, end + 1)
                && punct_at(self.toks, end, '.')
                && matches!(method, "iter" | "into_iter")
                && !asked.iter().any(|over| over.contains(&i))
            {
                lines.push(line);
            }
        }
        lines
    }

    /// Whether a loop over `range` takes its items from a list itself or one chained to it
    fn goes_through(&self, range: Range<usize>, lists: &Lists) -> bool {
        let mut i = range.start;
        while i < range.end {
            if self.value_at(i, lists) {
                return true;
            }
            let joins = i > 0
                && paren_at(self.toks, i)
                && ident_at(self.toks, i - 1).is_some_and(|(s, _)| matches!(s, "chain" | "zip"));
            i = match self.toks[i] {
                Tok::Open(_) if !joins => group_end(self.toks, i),
                _ => i + 1,
            };
        }
        false
    }
}

/// The parts of `for pattern in over body`
struct Loop {
    pattern: Range<usize>,
    over: Range<usize>,
    body: Range<usize>,
}

/// The comma-separated items of the group at `open`
fn split_items(toks: &[Tok], open: usize) -> Vec<Range<usize>> {
    let close = group_end(toks, open) - 1;
    let mut items = Vec::new();
    let mut start = open + 1;
    while start < close {
        let end = at_level(toks, start, |j| punct_at(toks, j, ',')).unwrap_or(close);
        items.push(start..end);
        start = end + 1;
    }
    items
}
