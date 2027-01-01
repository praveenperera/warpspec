//! Matches that must name every decision variant

use std::collections::BTreeSet;
use std::path::Path;

use proc_macro2::{TokenStream, TokenTree};
use syn::{Item, Token};

use super::report::{Found, RuleKind};
use super::rules::decision_names;
use super::scan::Tok;

pub(super) fn decision_pattern(pat: &syn::Pat, names: &BTreeSet<String>) -> bool {
    let path = match pat {
        syn::Pat::Path(p) => &p.path,
        syn::Pat::Struct(p) => &p.path,
        syn::Pat::TupleStruct(p) => &p.path,
        syn::Pat::Or(p) => return p.cases.iter().any(|p| decision_pattern(p, names)),
        syn::Pat::Tuple(p) => return p.elems.iter().any(|p| decision_pattern(p, names)),
        syn::Pat::Reference(p) => return decision_pattern(&p.pat, names),
        syn::Pat::Paren(p) => return decision_pattern(&p.pat, names),
        syn::Pat::Ident(p) => {
            return p
                .subpat
                .as_ref()
                .is_some_and(|(_, p)| decision_pattern(p, names));
        }
        _ => return false,
    };
    path.segments
        .iter()
        .rev()
        .nth(1)
        .is_some_and(|s| names.contains(&s.ident.to_string()))
}

pub(super) fn check_decisions(
    path: &Path,
    streams: Vec<TokenStream>,
    toks: &[Tok],
    found: &mut Found,
) {
    use syn::parse::{ParseStream, Parser};
    let decisions = decision_names(path);
    if decisions.is_empty()
        || !toks
            .iter()
            .any(|t| matches!(t, Tok::Ident(name, _) if name == "_"))
        || !toks
            .iter()
            .any(|t| matches!(t, Tok::Ident(name, _) if decisions.contains(&name.as_str())))
    {
        return;
    }
    fn scan(
        input: ParseStream<'_>,
        names: &BTreeSet<String>,
        lines: &mut Vec<usize>,
    ) -> syn::Result<()> {
        while !input.is_empty() {
            if input.peek(Token![match])
                && let Ok(expr) = input.fork().parse::<syn::ExprMatch>()
                && expr
                    .arms
                    .iter()
                    .any(|arm| decision_pattern(&arm.pat, names))
            {
                for arm in expr.arms {
                    if let syn::Pat::Wild(pat) = arm.pat {
                        lines.push(pat.underscore_token.span.start().line);
                    }
                }
            }
            if let TokenTree::Group(group) = input.parse::<TokenTree>()? {
                (|input: ParseStream<'_>| scan(input, names, lines)).parse2(group.stream())?;
            }
        }
        Ok(())
    }
    let mut names: BTreeSet<_> = decisions.iter().map(|name| name.to_string()).collect();
    for window in toks.windows(3) {
        if let [
            Tok::Ident(name, _),
            Tok::Ident(as_kw, _),
            Tok::Ident(alias, _),
        ] = window
            && as_kw == "as"
            && names.contains(name)
        {
            names.insert(alias.clone());
        }
    }
    let mut lines = Vec::new();
    for ts in streams {
        if path == Path::new("src/report/answer.rs")
            && let Ok(Item::Fn(function)) = syn::parse2(ts.clone())
            && !matches!(
                function.sig.ident.to_string().as_str(),
                "outcome"
                    | "closing_stats"
                    | "has_counterexample"
                    | "prepare_trace"
                    | "prepare_rows"
            )
        {
            continue;
        }
        (|input: ParseStream<'_>| scan(input, &names, &mut lines))
            .parse2(ts)
            .expect("token tree");
    }
    for line in lines {
        found.at_path(
            RuleKind::WildcardDecision,
            path,
            Some(line),
            "name each decision variant instead of using a wildcard".into(),
        );
    }
}
