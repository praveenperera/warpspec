//! What a test expects, read from its tokens, and whether a later version expects less

use std::collections::{BTreeMap, BTreeSet};

use proc_macro2::{Delimiter, Spacing, TokenStream, TokenTree};

use super::words::Phrase;
use crate::verify::release_record::Sha256Digest;

/// A body as its statements and table rows. A nested block or table is its own rows, and `{..}`
/// or `[..]` in the row that holds it
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct Body {
    rows: Vec<Row>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Row {
    tokens: Vec<String>,
    expects: Expects,
    /// The strings that name the input it is about: its own, else those of the binding or the
    /// loop it follows
    about: BTreeSet<String>,
    /// The strings a condition around it singles out
    only_for: BTreeSet<String>,
}

/// The exit codes of an answer that is no pass. A 0 is too often a count to read as one
const ANSWER_EXITS: [&str; 9] = ["10", "11", "12", "13", "14", "75", "76", "77", "255"];
const STOP_EXIT: &str = "1";

/// What a row says the tool does
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Expects {
    /// A stop without an answer
    Refusal,
    /// An answer, or nothing at all
    Other,
}

/// How a body expects less than it did
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Weaker {
    /// Rows are gone, and more rows than before expect a refusal
    AnswerBecameRefusal(Vec<Refused>),
    /// Rows are gone and none is new
    OnlyLostRows { gone: Vec<String> },
    /// A tracked table gives another answer, or a worse class
    OtherRow { was: String, now: String },
}

/// Inputs whose answers became the same refusals
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Refused {
    /// The strings that name them, or none where the body as a whole refuses more
    pub inputs: Vec<String>,
    pub gone: Vec<String>,
    pub now: Vec<String>,
}

impl Body {
    pub fn of(tokens: TokenStream) -> Self {
        let mut reader = Reader::default();
        reader.split(tokens, true, &Around::default());
        Self { rows: reader.rows }
    }

    pub fn append(&mut self, other: Self) {
        self.rows.extend(other.rows);
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub fn digest(&self) -> Sha256Digest {
        let text: Vec<String> = self.rows.iter().map(Row::text).collect();
        crate::verify::kept_answers::sha256(text.join("\n").as_bytes())
    }

    /// The strings and numbers it holds, each once
    pub fn literals(&self) -> BTreeSet<&str> {
        self.rows
            .iter()
            .flat_map(|row| &row.tokens)
            .map(String::as_str)
            .filter(|token| is_literal(token))
            .collect()
    }

    pub fn mentions(&self, name: &str) -> bool {
        self.rows
            .iter()
            .any(|row| row.tokens.iter().any(|token| token == name))
    }

    /// Whether its strings, in order, have `phrase`. Each element of a list may be its own row
    pub fn says(&self, phrase: &Phrase) -> bool {
        let strings = (self.rows.iter().flat_map(|row| &row.tokens)).filter(|t| is_string(t));
        phrase.is_in(strings.map(|token| token.trim_start_matches(['b', 'c', 'r', '#'])))
    }

    /// How `now` expects less than this body did, if it does
    pub fn weaker(&self, now: &Self) -> Option<Weaker> {
        let (all, all_now): (Vec<_>, Vec<_>) =
            (self.rows.iter().collect(), now.rows.iter().collect());
        let gone = left(&all, &all_now);
        if !gone.is_empty() && left(&all_now, &all).is_empty() {
            let gone: Vec<_> = lost_checks(&gone).into_iter().map(Row::text).collect();
            return (!gone.is_empty()).then_some(Weaker::OnlyLostRows { gone });
        }
        // an input that gained an answer must not hide one that lost its own
        let (was, by_input) = (self.by_input(), now.by_input());
        let mut refused: Vec<Refused> = Vec::new();
        for (input, rows) in &was {
            let Some(found) = by_input
                .get(input)
                .and_then(|now| refused_instead(rows, now))
            else {
                continue;
            };
            let same = (refused.iter_mut()).find(|r| r.gone == found.gone && r.now == found.now);
            match same {
                Some(same) => same.inputs.push((*input).to_owned()),
                None => refused.push(Refused {
                    inputs: vec![(*input).to_owned()],
                    ..found
                }),
            }
        }
        let mut refused_before = self.refused_only_for();
        for (input, now) in now.refused_only_for() {
            let was = refused_before.remove(input).unwrap_or_default();
            let new = left(&now, &was);
            let known = refused.iter().any(|r| r.inputs.iter().any(|i| i == input));
            if now.len() <= was.len() || known || !self.literals().contains(input) {
                continue;
            }
            let now: Vec<_> = new.into_iter().map(Row::text).collect();
            match refused
                .iter_mut()
                .find(|r| r.gone.is_empty() && r.now == now)
            {
                Some(same) => same.inputs.push(input.to_owned()),
                None => refused.push(Refused {
                    inputs: vec![input.to_owned()],
                    gone: Vec::new(),
                    now,
                }),
            }
        }
        if refused.is_empty() {
            refused.extend(refused_instead(&all, &all_now));
        }
        let new = left(&all_now, &all);
        let found =
            (exits_now_stops(&gone, &new).into_iter()).chain(self.stops_also_accepted(&gone, &new));
        for found in found {
            let known = |now: &String| refused.iter().any(|r| r.now.contains(now));
            if !found.now.iter().all(known) {
                refused.push(found);
            }
        }
        (!refused.is_empty()).then_some(Weaker::AnswerBecameRefusal(refused))
    }

    /// The conditions of `new` that accept a stop of an input this body already had, whose answer
    /// may still be accepted beside it. One that edits a condition of `gone` and is no wider
    /// accepts nothing more
    fn stops_also_accepted(&self, gone: &[&Row], new: &[&Row]) -> Vec<Refused> {
        let had = self.literals();
        let accepts_stop = |row: &&&Row| row.expects == Expects::Refusal && row.tokens[0] == "if";
        let mut before: Vec<_> = gone.iter().filter(accepts_stop).collect();
        (new.iter().filter(accepts_stop))
            .filter(|row| row.about.iter().all(|input| had.contains(input.as_str())))
            .filter(|row| {
                let edited = before.iter().position(|was| was.is_narrowed_into(row));
                edited.map(|at| before.swap_remove(at)).is_none()
            })
            .map(|row| Refused {
                inputs: row.about.iter().cloned().collect(),
                gone: Vec::new(),
                now: vec![row.text()],
            })
            .collect()
    }

    fn by_input(&self) -> BTreeMap<&str, Vec<&Row>> {
        grouped(self.rows.iter().map(|row| (&row.about, row)))
    }

    /// The refusals a condition expects of some inputs alone
    fn refused_only_for(&self) -> BTreeMap<&str, Vec<&Row>> {
        let refusals = (self.rows.iter()).filter(|row| row.expects == Expects::Refusal);
        grouped(refusals.map(|row| (&row.only_for, row)))
    }

    /// Whether `now` is this body edited: it keeps every literal, and with them the inputs and
    /// expected values, and most of the text
    pub fn is_edited_into(&self, now: &Self) -> bool {
        let count = |body: &Self, literals: bool| {
            let mut counts: BTreeMap<String, usize> = BTreeMap::new();
            for token in body.rows.iter().flat_map(|row| &row.tokens) {
                if !literals || is_literal(token) {
                    *counts.entry(token.clone()).or_default() += 1;
                }
            }
            counts
        };
        let size = |counts: &BTreeMap<String, usize>| -> usize {
            counts.iter().map(|(token, n)| token.len() * n).sum()
        };
        let literals = count(self, true);
        let kept = count(now, true);
        if literals.is_empty() || literals.iter().any(|(t, n)| kept.get(t).unwrap_or(&0) < n) {
            return false;
        }
        let (old, new) = (count(self, false), count(now, false));
        let shared: usize = old
            .iter()
            .map(|(token, n)| token.len() * n.min(new.get(token).unwrap_or(&0)))
            .sum();
        // four fifths of the longer one
        shared * 5 >= size(&old).max(size(&new)) * 4
    }
}

fn grouped<'a>(
    rows: impl Iterator<Item = (&'a BTreeSet<String>, &'a Row)>,
) -> BTreeMap<&'a str, Vec<&'a Row>> {
    let mut out: BTreeMap<&str, Vec<&Row>> = BTreeMap::new();
    for (inputs, row) in rows {
        for input in inputs {
            out.entry(input).or_default().push(row);
        }
    }
    out
}

/// The inputs the code around a row names
#[derive(Clone, Debug, Default)]
struct Around {
    about: BTreeSet<String>,
    only_for: BTreeSet<String>,
}

/// A row not yet read to its end, and what the rows after it are about
struct Open {
    tokens: Vec<String>,
    /// Where its nested rows start
    nested: usize,
    around: Around,
}

/// Splits a body into rows
#[derive(Default)]
struct Reader {
    rows: Vec<Row>,
    /// The strings of each list a `let` names
    lists: BTreeMap<String, BTreeSet<String>>,
}

impl Reader {
    /// Reads `tokens` into rows and returns what stays in the row around them
    fn split(&mut self, tokens: TokenStream, rows: bool, around: &Around) -> Vec<String> {
        let trees: Vec<_> = tokens.into_iter().collect();
        let mut open = Open {
            tokens: Vec::new(),
            nested: self.rows.len(),
            around: around.clone(),
        };
        for (at, tree) in trees.iter().enumerate() {
            match tree {
                TokenTree::Punct(p) if matches!(p.as_char(), ';' | ',') => {
                    if rows {
                        self.end(&mut open);
                    } else if at + 1 < trees.len() {
                        open.tokens.push(p.to_string());
                    }
                }
                TokenTree::Group(group) => {
                    let (start, close) = match group.delimiter() {
                        Delimiter::Parenthesis => ("(", ")"),
                        Delimiter::Brace => ("{", "}"),
                        Delimiter::Bracket => ("[", "]"),
                        Delimiter::None => ("", ""),
                    };
                    let inner = match group.delimiter() {
                        Delimiter::Brace if !is_struct_literal(group.stream()) => true,
                        Delimiter::Bracket => has_group(group.stream()),
                        Delimiter::Brace | Delimiter::Parenthesis | Delimiter::None => false,
                    };
                    open.tokens.push(start.to_owned());
                    let inside = self.split(group.stream(), inner, &self.inside(&open));
                    open.tokens.extend(inside);
                    open.tokens.push(close.to_owned());
                    let ends = group.delimiter() == Delimiter::Brace
                        && match trees.get(at + 1) {
                            Some(TokenTree::Ident(next)) => next != "else" && next != "as",
                            Some(TokenTree::Punct(next)) => next.as_char() == '#',
                            Some(TokenTree::Group(_) | TokenTree::Literal(_)) | None => false,
                        };
                    if rows && ends {
                        self.end(&mut open);
                    }
                }
                other => open.tokens.push(other.to_string()),
            }
        }
        if rows {
            self.end(&mut open);
        }
        open.tokens
    }

    /// What the rows inside `open` are about, read from what comes before them
    fn inside(&self, open: &Open) -> Around {
        let mut around = open.around.clone();
        let mut named = self.inputs(open);
        for token in &open.tokens {
            named.extend(self.lists.get(token).into_iter().flatten().cloned());
        }
        let is_condition = (open.tokens.windows(2)).any(|two| two == ["=", ">"])
            || open
                .tokens
                .iter()
                .any(|token| token == "if" || token == "match");
        if is_condition {
            around.only_for.extend(named.iter().cloned());
        }
        if !named.is_empty() {
            around.about = named;
        }
        around
    }

    fn end(&mut self, open: &mut Open) {
        if !open.tokens.is_empty() {
            if open.tokens[0] == "let" {
                let named = self.inputs(open);
                if !named.is_empty() {
                    open.around.about = named;
                }
                self.list(&open.tokens);
            }
            let tokens = std::mem::take(&mut open.tokens);
            let expects = Expects::of(&tokens);
            let own = inputs(&tokens);
            let about = match own.is_empty() {
                true => open.around.about.clone(),
                false => own,
            };
            self.rows.push(Row {
                tokens,
                expects,
                about,
                only_for: open.around.only_for.clone(),
            });
        }
        open.nested = self.rows.len();
    }

    /// The inputs an unfinished row names, with those of its nested rows
    fn inputs(&self, open: &Open) -> BTreeSet<String> {
        let nested = self.rows[open.nested..].iter().flat_map(|row| &row.about);
        inputs(&open.tokens)
            .into_iter()
            .chain(nested.cloned())
            .collect()
    }

    /// Notes a `let` that names a list of strings, or another name of one
    fn list(&mut self, binding: &[String]) {
        let Some(equals) = binding.iter().position(|token| token == "=") else {
            return;
        };
        let name = (binding[1..equals].iter()).find(|token| *token != "mut");
        let value: Vec<_> = (binding[equals + 1..].iter())
            .filter(|token| !matches!(token.as_str(), "&" | "[" | "]" | ","))
            .collect();
        let strings = match value.as_slice() {
            [one] if self.lists.contains_key(*one) => self.lists[*one].clone(),
            value if value.iter().all(|token| is_string(token)) => {
                value.iter().map(|&token| token.clone()).collect()
            }
            _ => return,
        };
        if let Some(name) = name {
            self.lists.insert(name.clone(), strings);
        }
    }
}

/// The rows of `from` that `other` does not have
fn left<'a>(from: &[&'a Row], other: &[&Row]) -> Vec<&'a Row> {
    let mut other = other.to_vec();
    from.iter()
        .filter(|row| {
            let found = other.iter().position(|o| o.tokens == row.tokens);
            found.map(|at| other.swap_remove(at)).is_none()
        })
        .copied()
        .collect()
}

/// The rows of `gone` that checked something, without those of an input that no longer has to
/// be refused
fn lost_checks<'a>(gone: &[&'a Row]) -> Vec<&'a Row> {
    let refused: BTreeSet<&String> = (gone.iter())
        .filter(|row| row.expects == Expects::Refusal)
        .flat_map(|row| &row.about)
        .collect();
    (gone.iter().copied())
        .filter(|row| {
            row.expects != Expects::Refusal
                && !matches!(row.tokens[0].as_str(), "use" | "continue" | "break")
                && !row.about.iter().any(|input| refused.contains(input))
        })
        .collect()
}

/// Whether more of `now` expects a refusal than of `was`, where `was` expected something else
fn refused_instead(was: &[&Row], now: &[&Row]) -> Option<Refused> {
    let refuses = |row: &&Row| row.expects == Expects::Refusal;
    let (gone, new) = (left(was, now), left(now, was));
    let (refused, answers): (Vec<_>, Vec<_>) = gone.into_iter().partition(refuses);
    let refusals: Vec<_> = new.into_iter().filter(refuses).collect();
    (refusals.len() > refused.len() && !answers.is_empty()).then(|| Refused {
        inputs: Vec::new(),
        gone: answers.into_iter().map(Row::text).collect(),
        now: refusals.into_iter().map(Row::text).collect(),
    })
}

/// The rows of `gone` that `new` still has but for an exit code of an answer, which is a stop's now
fn exits_now_stops(gone: &[&Row], new: &[&Row]) -> Vec<Refused> {
    let stops = |was: &Row, now: &Row| {
        let mut changed = (was.tokens.iter().zip(&now.tokens)).filter(|(was, now)| was != now);
        was.tokens.len() == now.tokens.len()
            && changed.all(|(was, now)| ANSWER_EXITS.contains(&was.as_str()) && now == STOP_EXIT)
    };
    (gone.iter())
        .filter_map(|was| {
            let now = new.iter().find(|now| stops(was, now))?;
            Some(Refused {
                inputs: was.about.iter().cloned().collect(),
                gone: vec![was.text()],
                now: vec![now.text()],
            })
        })
        .collect()
}

/// The strings of a row that name an input: not a field's name, nor what an `assert` compares
/// with or prints
fn inputs(row: &[String]) -> BTreeSet<String> {
    let asserts = row.first().is_some_and(|name| name.contains("assert"))
        && row.get(1).is_some_and(|bang| bang == "!");
    let mut depth = 0_usize;
    let mut out = BTreeSet::new();
    for (at, token) in row.iter().enumerate() {
        match token.as_str() {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" => depth = depth.saturating_sub(1),
            "," if asserts && depth == 1 => break,
            _ => {
                let is_field = row.get(at + 1).is_some_and(|t| t == "]")
                    && matches!(&row[..at], [.., of, open] if open == "[" && is_value(of));
                if is_string(token) && !is_field {
                    out.insert(token.clone());
                }
            }
        }
    }
    out
}

/// Whether an index can follow `token`, where a list follows `in` or an operator
fn is_value(token: &str) -> bool {
    matches!(token, ")" | "]")
        || token != "in" && token.ends_with(|c: char| c.is_alphanumeric() || c == '_')
}

impl Row {
    /// Whether the condition `now` keeps every part of this one and adds no alternative
    fn is_narrowed_into(&self, now: &Self) -> bool {
        let count = |row: &Self, token: &str| row.tokens.iter().filter(|t| *t == token).count();
        (self.tokens.iter()).all(|token| count(self, token) <= count(now, token))
            && count(self, "|") == count(now, "|")
    }

    fn text(&self) -> String {
        self.tokens.join(" ")
    }
}

impl Expects {
    fn of(tokens: &[String]) -> Self {
        let exit = tokens
            .iter()
            .any(|t| matches!(t.trim_matches('"'), "code" | "exit" | "exit_code"));
        let refuses = tokens
            .iter()
            .enumerate()
            .any(|(at, token)| match token.as_bytes().first() {
                Some(b'"') => {
                    let text = token.trim_matches('"').to_lowercase();
                    text == "stopped" || words(&text).any(|w| is_refusal(&w))
                }
                Some(b'1') => exit && token == "1",
                // a variable `stopped` is a search that a failure ended
                _ if token == "stopped" => tokens.get(at + 1).is_some_and(|next| next == "("),
                _ => {
                    let words: Vec<_> = words(token).collect();
                    words.iter().any(|w| is_refusal(w))
                        || words.last().is_some_and(|w| w == "stopped")
                }
            });
        if refuses { Self::Refusal } else { Self::Other }
    }
}

fn is_refusal(word: &str) -> bool {
    matches!(
        word,
        "decline"
            | "declined"
            | "declines"
            | "refusal"
            | "refusals"
            | "refuse"
            | "refused"
            | "refuses"
            | "unsupported"
    )
}

/// The lower-case words of a `snake_case` or `CamelCase` name, or of prose
fn words(text: &str) -> impl Iterator<Item = String> {
    let mut out = vec![String::new()];
    let mut lower = false;
    for c in text.chars() {
        if !c.is_alphanumeric() || (c.is_uppercase() && lower) {
            out.push(String::new());
        }
        if c.is_alphanumeric()
            && let Some(word) = out.last_mut()
        {
            word.extend(c.to_lowercase());
        }
        lower = c.is_lowercase();
    }
    out.into_iter().filter(|word| !word.is_empty())
}

fn is_string(token: &str) -> bool {
    is_literal(token) && token.ends_with(['"', '#'])
}

fn is_literal(token: &str) -> bool {
    token.starts_with(|c: char| c.is_ascii_digit() || matches!(c, '"' | '\''))
        || ["r\"", "r#", "b\"", "br"]
            .iter()
            .any(|p| token.starts_with(p))
            && token.ends_with(['"', '#'])
}

/// Whether a brace group is `{ field: .. }` rather than a block
fn is_struct_literal(tokens: TokenStream) -> bool {
    let mut trees = tokens.into_iter();
    matches!(
        (trees.next(), trees.next()),
        (Some(TokenTree::Ident(_)), Some(TokenTree::Punct(p)))
            if p.as_char() == ':' && p.spacing() == Spacing::Alone
    )
}

fn has_group(tokens: TokenStream) -> bool {
    tokens.into_iter().any(|t| matches!(t, TokenTree::Group(_)))
}
