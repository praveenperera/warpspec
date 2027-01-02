//! Expansion of the `macro_rules!` macros that write tests, so each case they write is known
//! by its name

use std::collections::{BTreeMap, BTreeSet};

use color_eyre::eyre::{Result, bail, eyre};
use proc_macro2::{Delimiter, Group, Ident, TokenStream, TokenTree};
use quote::ToTokens;
use syn::parse::{ParseStream, Parser};

/// A `macro_rules!` definition
#[derive(Clone)]
pub(super) struct Macro {
    name: String,
    rules: Vec<Rule>,
}

#[derive(Clone)]
struct Rule {
    pattern: Vec<Pattern>,
    body: TokenStream,
}

#[derive(Clone)]
enum Pattern {
    Token(String),
    Variable {
        name: String,
        kind: String,
    },
    Group(Delimiter, Vec<Self>),
    Repeat {
        body: Vec<Self>,
        separator: Option<String>,
        limit: Limit,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Limit {
    Optional,
    Any,
    AtLeastOnce,
}

/// What one match of a pattern bound
#[derive(Clone, Debug, Default)]
struct Bindings {
    variables: BTreeMap<String, TokenStream>,
    repeats: Vec<Repeated>,
}

#[derive(Clone, Debug)]
struct Repeated {
    names: BTreeSet<String>,
    each: Vec<Bindings>,
}

impl Macro {
    pub fn parse(name: &str, definition: TokenStream) -> Result<Self> {
        let trees: Vec<_> = definition.into_iter().collect();
        let rules = trees
            .split(|t| is_punct(t, ';'))
            .filter(|rule| !rule.is_empty())
            .map(|rule| {
                let [TokenTree::Group(pattern), eq, gt, TokenTree::Group(body)] = rule else {
                    bail!("macro {name} has an unreadable rule");
                };
                if !is_punct(eq, '=') || !is_punct(gt, '>') {
                    bail!("macro {name} has a rule without an arrow");
                }
                Ok(Rule {
                    pattern: patterns(pattern.stream())?,
                    body: body.stream(),
                })
            })
            .collect::<Result<_>>()?;
        Ok(Self {
            name: name.to_owned(),
            rules,
        })
    }

    /// Whether the macro writes a test itself
    pub fn writes_tests(&self) -> bool {
        self.rules.iter().any(|rule| has_test(&rule.body))
    }

    /// Whether the macro calls one of `names`
    pub fn calls(&self, names: &BTreeSet<String>) -> bool {
        self.rules.iter().any(|rule| has_call(&rule.body, names))
    }

    pub fn expand(&self, input: TokenStream) -> Result<TokenStream> {
        let input: Vec<_> = input.into_iter().collect();
        for rule in &self.rules {
            let mut found = Bindings::default();
            if match_all(&rule.pattern, &input, &mut found) == Some(input.len()) {
                return transcribe(rule.body.clone(), &[&found]);
            }
        }
        Err(eyre!("no rule of macro {} matches its input", self.name))
    }
}

/// Whether the tokens hold `#[test]`
pub(super) fn has_test(tokens: &TokenStream) -> bool {
    let trees: Vec<_> = tokens.clone().into_iter().collect();
    trees.iter().enumerate().any(|(at, tree)| match tree {
        TokenTree::Group(group) => {
            (at > 0
                && is_punct(&trees[at - 1], '#')
                && group.delimiter() == Delimiter::Bracket
                && group.stream().to_string() == "test")
                || has_test(&group.stream())
        }
        _ => false,
    })
}

fn has_call(tokens: &TokenStream, names: &BTreeSet<String>) -> bool {
    let trees: Vec<_> = tokens.clone().into_iter().collect();
    trees.iter().enumerate().any(|(at, tree)| match tree {
        TokenTree::Ident(ident) => {
            names.contains(&ident.to_string())
                && trees.get(at + 1).is_some_and(|t| is_punct(t, '!'))
        }
        TokenTree::Group(group) => has_call(&group.stream(), names),
        _ => false,
    })
}

fn is_punct(tree: &TokenTree, c: char) -> bool {
    matches!(tree, TokenTree::Punct(p) if p.as_char() == c)
}

fn patterns(tokens: TokenStream) -> Result<Vec<Pattern>> {
    let mut out = Vec::new();
    let mut trees = tokens.into_iter().peekable();
    while let Some(tree) = trees.next() {
        if !is_punct(&tree, '$') {
            out.push(match tree {
                TokenTree::Group(g) => Pattern::Group(g.delimiter(), patterns(g.stream())?),
                other => Pattern::Token(other.to_string()),
            });
            continue;
        }
        match trees.next() {
            Some(TokenTree::Ident(name)) => {
                let (colon, kind) = (trees.next(), trees.next());
                let (Some(colon), Some(TokenTree::Ident(kind))) = (colon, kind) else {
                    bail!("macro variable {name} has no kind");
                };
                if !is_punct(&colon, ':') {
                    bail!("macro variable {name} has no kind");
                }
                out.push(Pattern::Variable {
                    name: name.to_string(),
                    kind: kind.to_string(),
                });
            }
            Some(TokenTree::Group(body)) => {
                let (separator, limit) = repetition(&mut trees)?;
                out.push(Pattern::Repeat {
                    body: patterns(body.stream())?,
                    separator: separator.map(|t| t.to_string()),
                    limit,
                });
            }
            _ => bail!("unreadable macro pattern"),
        }
    }
    Ok(out)
}

/// The separator and the operator after `$( .. )`
fn repetition(trees: &mut impl Iterator<Item = TokenTree>) -> Result<(Option<TokenTree>, Limit)> {
    let limit = |tree: &TokenTree| match tree {
        TokenTree::Punct(p) => match p.as_char() {
            '?' => Some(Limit::Optional),
            '*' => Some(Limit::Any),
            '+' => Some(Limit::AtLeastOnce),
            _ => None,
        },
        _ => None,
    };
    let unended = || eyre!("a macro repetition has no operator");
    let first = trees.next().ok_or_else(unended)?;
    if let Some(limit) = limit(&first) {
        return Ok((None, limit));
    }
    let operator = trees.next().ok_or_else(unended)?;
    Ok((Some(first), limit(&operator).ok_or_else(unended)?))
}

/// How many trees of `input` the patterns take, if they match
fn match_all(patterns: &[Pattern], input: &[TokenTree], found: &mut Bindings) -> Option<usize> {
    let mut at = 0;
    for pattern in patterns {
        at += match_one(pattern, &input[at..], found)?;
    }
    Some(at)
}

fn match_one(pattern: &Pattern, input: &[TokenTree], found: &mut Bindings) -> Option<usize> {
    match pattern {
        Pattern::Token(token) => (input.first()?.to_string() == *token).then_some(1),
        Pattern::Variable { name, kind } => {
            let (bound, taken) = fragment(kind, input)?;
            found.variables.insert(name.clone(), bound);
            Some(taken)
        }
        Pattern::Group(delimiter, inner) => {
            let TokenTree::Group(group) = input.first()? else {
                return None;
            };
            let trees: Vec<_> = group.stream().into_iter().collect();
            (group.delimiter() == *delimiter && match_all(inner, &trees, found)? == trees.len())
                .then_some(1)
        }
        Pattern::Repeat {
            body,
            separator,
            limit,
        } => {
            let mut each = Vec::new();
            let mut at = 0;
            loop {
                let start = match separator {
                    Some(separator) if !each.is_empty() => {
                        if input.get(at).map(ToString::to_string).as_ref() != Some(separator) {
                            break;
                        }
                        at + 1
                    }
                    _ => at,
                };
                let mut bound = Bindings::default();
                let Some(taken) = match_all(body, &input[start..], &mut bound) else {
                    break;
                };
                if taken == 0 {
                    break;
                }
                each.push(bound);
                at = start + taken;
                if *limit == Limit::Optional {
                    break;
                }
            }
            if *limit == Limit::AtLeastOnce && each.is_empty() {
                return None;
            }
            found.repeats.push(Repeated {
                names: names(body),
                each,
            });
            Some(at)
        }
    }
}

fn names(patterns: &[Pattern]) -> BTreeSet<String> {
    patterns
        .iter()
        .flat_map(|pattern| match pattern {
            Pattern::Token(_) => BTreeSet::new(),
            Pattern::Variable { name, .. } => BTreeSet::from([name.clone()]),
            Pattern::Group(_, inner) | Pattern::Repeat { body: inner, .. } => names(inner),
        })
        .collect()
}

/// The tokens a variable of `kind` takes from the front of `input`, and how many trees
fn fragment(kind: &str, input: &[TokenTree]) -> Option<(TokenStream, usize)> {
    fn front<T: syn::parse::Parse + ToTokens>(input: &[TokenTree]) -> Option<(TokenStream, usize)> {
        let parse = |stream: ParseStream| {
            let value: T = stream.parse()?;
            let rest: TokenStream = stream.parse()?;
            Ok(rest.into_iter().count()).map(|rest| (value.to_token_stream(), rest))
        };
        let tokens: TokenStream = input.iter().cloned().collect();
        let (_, rest) = parse.parse2(tokens).ok()?;
        let taken = input.len() - rest;
        Some((input[..taken].iter().cloned().collect(), taken))
    }
    match kind {
        "ident" => front::<Ident>(input),
        "expr" => front::<syn::Expr>(input),
        "literal" => front::<syn::Lit>(input),
        "ty" => front::<syn::Type>(input),
        "path" => front::<syn::Path>(input),
        "meta" => front::<syn::Meta>(input),
        "block" => front::<syn::Block>(input),
        "item" => front::<syn::Item>(input),
        "tt" => input.first().map(|t| (t.clone().into(), 1)),
        _ => None,
    }
}

/// Writes `body` with the variables of `scopes`, the innermost last
fn transcribe(body: TokenStream, scopes: &[&Bindings]) -> Result<TokenStream> {
    let mut out = TokenStream::new();
    let mut trees = body.into_iter();
    while let Some(tree) = trees.next() {
        match tree {
            TokenTree::Group(group) => {
                let inner = transcribe(group.stream(), scopes)?;
                out.extend([TokenTree::from(Group::new(group.delimiter(), inner))]);
            }
            tree if is_punct(&tree, '$') => match trees.next() {
                Some(TokenTree::Ident(name)) if name == "crate" => {
                    out.extend([TokenTree::from(name)]);
                }
                Some(TokenTree::Ident(name)) => {
                    let name = name.to_string();
                    let bound = scopes
                        .iter()
                        .rev()
                        .find_map(|scope| scope.variables.get(&name))
                        .ok_or_else(|| eyre!("macro variable {name} is not bound"))?;
                    out.extend(bound.clone());
                }
                Some(TokenTree::Group(group)) => {
                    let (separator, _) = repetition(&mut trees)?;
                    let used = used(&group.stream());
                    let repeated = scopes
                        .iter()
                        .rev()
                        .flat_map(|scope| &scope.repeats)
                        .find(|r| !r.names.is_disjoint(&used))
                        .ok_or_else(|| eyre!("a macro repeats nothing it bound"))?;
                    for (n, each) in repeated.each.iter().enumerate() {
                        if n > 0 {
                            out.extend(separator.clone());
                        }
                        let scopes: Vec<_> = scopes.iter().copied().chain([each]).collect();
                        out.extend(transcribe(group.stream(), &scopes)?);
                    }
                }
                _ => bail!("unreadable macro body"),
            },
            tree => out.extend([tree]),
        }
    }
    Ok(out)
}

/// The variables `tokens` names
fn used(tokens: &TokenStream) -> BTreeSet<String> {
    let trees: Vec<_> = tokens.clone().into_iter().collect();
    trees
        .iter()
        .enumerate()
        .flat_map(|(at, tree)| match tree {
            TokenTree::Group(group) => used(&group.stream()),
            TokenTree::Ident(name) if at > 0 && is_punct(&trees[at - 1], '$') => {
                BTreeSet::from([name.to_string()])
            }
            _ => BTreeSet::new(),
        })
        .collect()
}
