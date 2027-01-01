//! The workspace patterns npm's glob reads, parsed once into segments
//!
//! [`parse`] expands braces and refuses whatever it does not read as npm does, so a pattern
//! that exists always matches exactly what npm would

use std::ops::RangeInclusive;

/// A `/`-separated pattern without braces
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Pattern(Vec<Segment>);

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Segment {
    /// `**`, any number of directories
    Globstar,
    /// Exactly this name
    Literal(String),
    Wildcard(Wildcard),
}

/// A segment with `*`, `?` or a bracket class
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Wildcard(Vec<Element>);

#[derive(Clone, Debug, PartialEq, Eq)]
enum Element {
    /// `*`, any run of characters
    Run,
    /// One character
    One(Single),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Single {
    Any,
    Exactly(char),
    /// `[a-z]`, or `[!a-z]` when negated
    Class {
        negated: bool,
        members: Vec<RangeInclusive<char>>,
    },
}

/// The patterns `raw` stands for, without those that name no directory. None when any of them
/// uses syntax npm's glob reads and this does not: an extglob (`@(a|b)`, `!(a)`, `+(a)`, `*(a)`,
/// `?(a)`), an escape, a POSIX class (`[[:alpha:]]`), an unclosed bracket or a brace that
/// [`expand_braces`] does not expand, such as the sequence `{01..10}`
pub(super) fn parse(raw: &str) -> Option<Vec<Pattern>> {
    let patterns: Vec<Pattern> = expand_braces(raw)?
        .iter()
        .map(|pattern| Pattern::parse(pattern))
        .collect::<Option<_>>()?;
    Some(patterns.into_iter().filter(|p| !p.0.is_empty()).collect())
}

impl Pattern {
    fn parse(pattern: &str) -> Option<Self> {
        pattern
            .trim()
            .split('/')
            .filter(|s| !s.is_empty() && *s != ".")
            .map(Segment::parse)
            .collect::<Option<_>>()
            .map(Self)
    }

    pub(super) fn segments(&self) -> &[Segment] {
        &self.0
    }

    /// Whether the pattern names the relative path of segments `path`
    pub(super) fn matches(&self, path: &[&str]) -> bool {
        segments_match(&self.0, path)
    }
}

fn segments_match(pattern: &[Segment], path: &[&str]) -> bool {
    match (pattern.split_first(), path.split_first()) {
        (None, None) => true,
        (Some((Segment::Globstar, rest)), _) => {
            segments_match(rest, path) || (!path.is_empty() && segments_match(pattern, &path[1..]))
        }
        (Some((Segment::Literal(name), rest)), Some((head, tail))) => {
            name == head && segments_match(rest, tail)
        }
        (Some((Segment::Wildcard(wildcard), rest)), Some((head, tail))) => {
            wildcard.matches(head) && segments_match(rest, tail)
        }
        (Some(_), None) | (None, Some(_)) => false,
    }
}

impl Segment {
    fn parse(segment: &str) -> Option<Self> {
        if segment == "**" {
            return Some(Self::Globstar);
        }
        let mut rest = segment.chars();
        let mut elements = vec![];
        while let Some(c) = rest.next() {
            elements.push(match c {
                '\\' | '(' | ')' | '|' | '{' | '}' => return None,
                '*' => Element::Run,
                '?' => Element::One(Single::Any),
                '[' => Element::One(Single::parse_class(&mut rest)?),
                literal => Element::One(Single::Exactly(literal)),
            });
        }
        let is_literal = elements
            .iter()
            .all(|e| matches!(e, Element::One(Single::Exactly(_))));
        Some(if is_literal {
            Self::Literal(segment.to_owned())
        } else {
            Self::Wildcard(Wildcard(elements))
        })
    }
}

impl Single {
    /// The class whose `[` was just read, leaving `rest` after its `]`. A `]` first in the
    /// class, after any `!` or `^`, is a member of it
    fn parse_class(rest: &mut std::str::Chars<'_>) -> Option<Self> {
        let text = rest.as_str();
        let body = text.strip_prefix(['!', '^']).unwrap_or(text);
        let negated = body.len() < text.len();
        let first = body.chars().next()?.len_utf8();
        let close = first + body[first..].find(']')?;
        let class: Vec<char> = body[..close].chars().collect();
        // a POSIX class, equivalence class or collating symbol
        if class
            .windows(2)
            .any(|pair| matches!(pair, ['[', ':' | '.' | '=']))
        {
            return None;
        }
        let mut members = vec![];
        let mut left = &class[..];
        while let Some((&from, after)) = left.split_first() {
            (members, left) = match after {
                ['-', to, tail @ ..] => (pushed(members, from..=*to), tail),
                _ => (pushed(members, from..=from), after),
            };
        }
        *rest = body[close + 1..].chars();
        Some(Self::Class { negated, members })
    }

    fn matches(&self, c: char) -> bool {
        match self {
            Self::Any => true,
            Self::Exactly(only) => *only == c,
            Self::Class { negated, members } => members.iter().any(|r| r.contains(&c)) != *negated,
        }
    }
}

fn pushed<T>(mut list: Vec<T>, item: T) -> Vec<T> {
    list.push(item);
    list
}

impl Wildcard {
    /// Whether the whole of `name` matches. No wildcard matches a leading dot, which only a
    /// segment that starts with one does
    pub(super) fn matches(&self, name: &str) -> bool {
        let starts_with_dot = self.0.first() == Some(&Element::One(Single::Exactly('.')));
        if name.starts_with('.') && !starts_with_dot {
            return false;
        }
        let name: Vec<char> = name.chars().collect();
        let (mut element, mut at) = (0, 0);
        // the element after the last `*`, and how much of the name that `*` has taken
        let mut run: Option<(usize, usize)> = None;
        while at < name.len() {
            match self.0.get(element) {
                Some(Element::Run) => {
                    element += 1;
                    run = Some((element, at));
                }
                Some(Element::One(single)) if single.matches(name[at]) => {
                    element += 1;
                    at += 1;
                }
                _ => {
                    let Some((after_run, taken)) = run else {
                        return false;
                    };
                    (element, at) = (after_run, taken + 1);
                    run = Some((after_run, at));
                }
            }
        }
        self.0[element..].iter().all(|e| *e == Element::Run)
    }
}

/// The most items one brace sequence expands to; a larger one is left unexpanded, so its
/// pattern is unresolved rather than listed
const MAX_BRACE_SEQUENCE: u64 = 1024;

/// The items of a brace sequence's `body` as npm's brace expansion lists them: an integer
/// range `1..3` (`1`, `2`, `3`) or a range of letters of one case `a..c`, either with an
/// optional step (`1..9..2`), counting down when the end is below the start. None for any
/// other body, including a zero-padded range such as `01..10` and a letter range across
/// cases, whose items this matcher does not list as npm does
fn brace_sequence(body: &str) -> Option<Vec<String>> {
    let parts: Vec<&str> = body.split("..").collect();
    let (from, to, step) = match parts.as_slice() {
        [from, to] => (*from, *to, None),
        [from, to, step] => (*from, *to, Some(*step)),
        _ => return None,
    };
    let step = match step {
        None => 1,
        // npm never finishes a sequence with a zero step
        Some(s) => match parse_brace_int(s)?.unsigned_abs() {
            0 => return None,
            n => n,
        },
    };
    if let (Some(a), Some(b)) = (parse_brace_int(from), parse_brace_int(to)) {
        // a padded endpoint pads every item, which this matcher leaves to npm
        let padded = |s: &str| {
            s.trim_start_matches('-').len() > 1 && s.trim_start_matches('-').starts_with('0')
        };
        if padded(from) || padded(to) || a.abs_diff(b) / step >= MAX_BRACE_SEQUENCE {
            return None;
        }
        return Some(stepped(a, b, step).map(|n| n.to_string()).collect());
    }
    let letter = |s: &str| {
        let mut chars = s.chars();
        match (chars.next(), chars.next()) {
            (Some(c), None) if c.is_ascii_alphabetic() => Some(c),
            _ => None,
        }
    };
    let (a, b) = (letter(from)?, letter(to)?);
    if a.is_ascii_lowercase() != b.is_ascii_lowercase() {
        return None;
    }
    Some(
        stepped(i64::from(a as u8), i64::from(b as u8), step)
            .map(|n| char::from(n as u8).to_string())
            .collect(),
    )
}

/// A brace sequence endpoint or step: an optional `-` and ASCII digits
fn parse_brace_int(s: &str) -> Option<i64> {
    let digits = s.strip_prefix('-').unwrap_or(s);
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    s.parse().ok()
}

/// `from` to `to` inclusive by `step`, counting down when `to` is below `from`
fn stepped(from: i64, to: i64, step: u64) -> impl Iterator<Item = i64> {
    let count = from.abs_diff(to) / step;
    let down = to < from;
    // each item lies between `from` and `to`, so it fits back in an i64
    (0..=count).map(move |k| {
        let off = i128::from(k) * i128::from(step);
        let n = if down {
            i128::from(from) - off
        } else {
            i128::from(from) + off
        };
        i64::try_from(n).expect("an item between the endpoints")
    })
}

/// Maximum cumulative patterns [`expand_braces`] produces before leaving a pattern literal
const MAX_BRACE_EXPANSIONS: usize = MAX_BRACE_SEQUENCE as usize;
/// Maximum brace-expansion recursion depth before leaving a pattern literal
const MAX_BRACE_DEPTH: usize = 32;

/// The patterns `pattern` stands for after brace expansion, as npm's glob expands them: each
/// `{a,b}` with a top-level comma becomes one pattern per alternative, nested braces included,
/// and each sequence [`brace_sequence`] reads becomes one pattern per item. Other braces and
/// braces without a match stay in the pattern. None when the expansion exceeds
/// [`MAX_BRACE_EXPANSIONS`] or [`MAX_BRACE_DEPTH`]
fn expand_braces(pattern: &str) -> Option<Vec<String>> {
    let mut out = vec![];
    expand_into(pattern, 0, &mut out).then_some(out)
}

fn expand_into(pattern: &str, depth: usize, out: &mut Vec<String>) -> bool {
    if depth >= MAX_BRACE_DEPTH {
        return false;
    }
    for (open, _) in pattern.match_indices('{') {
        let Some(group) = BraceGroup::at(pattern, open) else {
            break;
        };
        let Some(items) = group.items() else {
            continue;
        };
        let (before, after) = (&pattern[..open], group.after);
        return items
            .iter()
            .all(|item| expand_into(&format!("{before}{item}{after}"), depth + 1, out));
    }
    if out.len() >= MAX_BRACE_EXPANSIONS {
        return false;
    }
    out.push(pattern.to_owned());
    true
}

/// One balanced `{...}` of a pattern
struct BraceGroup<'p> {
    /// What the braces hold, split at the commas outside any nested braces
    parts: Vec<&'p str>,
    /// The pattern after the closing brace
    after: &'p str,
}

impl<'p> BraceGroup<'p> {
    /// The group the `{` at `open` starts, none when nothing closes it
    fn at(pattern: &'p str, open: usize) -> Option<Self> {
        let mut depth = 0usize;
        let mut parts = vec![];
        let mut start = open + 1;
        for (i, c) in pattern[open..].char_indices() {
            let at = open + i;
            match c {
                '{' => depth += 1,
                '}' if depth == 1 => {
                    parts.push(&pattern[start..at]);
                    return Some(Self {
                        parts,
                        after: &pattern[at + 1..],
                    });
                }
                '}' => depth -= 1,
                ',' if depth == 1 => {
                    parts.push(&pattern[start..at]);
                    start = at + 1;
                }
                _ => {}
            }
        }
        None
    }

    /// What the group expands to, none when npm leaves it, or this leaves it to npm
    fn items(&self) -> Option<Vec<String>> {
        match self.parts[..] {
            [body] => brace_sequence(body),
            _ => Some(self.parts.iter().map(|&part| part.to_owned()).collect()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Whether any pattern `raw` stands for matches `path`, none when it is not read
    fn matches(raw: &str, path: &str) -> Option<bool> {
        let segments: Vec<&str> = path.split('/').collect();
        Some(parse(raw)?.iter().any(|p| p.matches(&segments)))
    }

    #[test]
    fn patterns_match_as_npm_matches_them() {
        for (raw, path, expected) in [
            ("packages/*", "packages/a", true),
            ("packages/*", "packages/a/b", false),
            ("./packages/a/", "packages/a", true),
            ("packages/**", "packages", true),
            ("packages/**", "packages/a/b", true),
            ("**/tool", "a/b/tool", true),
            ("**/tool", "a/b/tools", false),
            ("p?", "p1", true),
            ("p?", "p", false),
            ("a*b*c", "axxbxbyc", true),
            ("a*b*c", "axxbxby", false),
            ("a**", "abc", true),
            ("[a-c]x", "bx", true),
            ("[a-c]x", "dx", false),
            ("[!a-c]x", "dx", true),
            ("[^a]x", "ax", false),
            ("[]a]x", "]x", true),
            ("[a-]x", "-x", true),
            ("*", ".hidden", false),
            (".*", ".hidden", true),
            ("[.]hidden", ".hidden", false),
            ("p{1..3}", "p2", true),
            ("p{3..1..2}", "p2", false),
            ("p{a,b{1,2}}", "pb2", true),
            ("{a,b}/{c,d}", "b/c", true),
        ] {
            assert_eq!(matches(raw, path), Some(expected), "{raw} {path}");
        }
        assert_eq!(parse("./"), Some(vec![]));
    }

    #[test]
    fn braces_expand_as_npm_expands_them() {
        for (raw, expected) in [
            (
                "packages/{checker,other}",
                &["packages/checker", "packages/other"][..],
            ),
            ("{apps,libs/{a,b}}/*", &["apps/*", "libs/a/*", "libs/b/*"]),
            ("x/{a}", &["x/{a}"]),
            ("x/{a,b", &["x/{a,b"]),
            ("p{1..3}", &["p1", "p2", "p3"]),
            ("p{3..1}", &["p3", "p2", "p1"]),
            ("p{-1..1}", &["p-1", "p0", "p1"]),
            ("p{1..7..3}", &["p1", "p4", "p7"]),
            ("{a..c}", &["a", "b", "c"]),
            ("{x,{1..2}}", &["x", "1", "2"]),
        ] {
            assert_eq!(expand_braces(raw).unwrap(), expected, "{raw}");
        }
    }

    #[test]
    fn syntax_this_does_not_read_is_refused() {
        let deep = format!("{}x{}", "{a,".repeat(40), "}".repeat(40));
        let many = "{a,b}".repeat(25);
        for raw in [
            "packages/@(a|b)",
            "packages/!(x)",
            "p/+(a)",
            "p/*(a)",
            "p/?(a)",
            r"packages/\*",
            "p/[[:alpha:]]",
            "p/[ab",
            "[a/b]",
            "x/{a}",
            "x/{a,b",
            "p{01..10}",
            "p{Z..a}",
            "p{1..2..0}",
            "p{a..1}",
            "p{1..2000}",
            "packages/{1..1000}/{1..1000}",
            &many,
            &deep,
        ] {
            assert_eq!(parse(raw), None, "{raw}");
        }
    }
}
