//! Tests that run the command line from another package, or the `rustc` backend when nobody
//! asked for it

use std::collections::BTreeSet;
use std::ops::Range;
use std::path::{Path, PathBuf};

use proc_macro2::Delimiter;
use quote::ToTokens;

use super::binaries::{test_fns, test_sources};
use super::report::{Found, RuleKind};
use super::rules::{CLI, CPU_ENGINES, TEST_HARNESS};
use super::scan::{
    Tok, at_level, brace_at, flatten, group_end, has_ident, ident_at, literal_text, paren_at,
    parse, path_sep_at, punct_at, rel,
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
        if path != Path::new(TEST_HARNESS) {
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

/// One token range with the groups the harness filters marked
struct Scan<'a> {
    toks: &'a [Tok],
    gated: Vec<Range<usize>>,
}

impl<'a> Scan<'a> {
    fn new(toks: &'a [Tok]) -> Self {
        let gated = (0..toks.len())
            .filter(|&i| {
                ident_at(toks, i).is_some_and(|(s, _)| match s {
                    "active_backends" => paren_at(toks, i + 1),
                    "BackendList" => brace_at(toks, i + 1),
                    _ => false,
                })
            })
            .map(|i| i + 1..group_end(toks, i + 1))
            .collect();
        Scan { toks, gated }
    }

    fn is_gated(&self, i: usize) -> bool {
        self.gated.iter().any(|group| group.contains(&i))
    }

    fn opens_bracket(&self, i: usize) -> bool {
        matches!(self.toks.get(i), Some(Tok::Open(Delimiter::Bracket)))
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
