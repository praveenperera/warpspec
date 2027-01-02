//! A trace row keeps TLC's text and the corresponding JSON from the same concrete values

use serde_json::{Map, Value as Json, json};
use warpspec_tlc_value::formats::java_format;
use warpspec_value::kind::value_vec_limit;

use crate::check::Trace;
use crate::error::{Fault, R};
use crate::finalize::{AliasedTrace, DisplayKind, DisplayRow};
use crate::load::Program;
use crate::value::{Atom, Budget, Lazy, Value, lazy_len};

/// A state as TLC prints it in a trace, and as the runner's JSON gives it
#[derive(Clone, Debug, PartialEq)]
pub struct ShownState {
    /// TLC's lines, `/\ x = 1` for each variable where there are several
    pub text: String,
    /// Each variable's value as JSON
    pub vars: Json,
    /// Each variable's TLA+ text
    pub tla: Json,
}

impl ShownState {
    /// A state TLC prints as `text` alone, with no value of its own for each variable
    pub(crate) fn text(text: String) -> Self {
        ShownState {
            text,
            vars: Json::Object(Map::new()),
            tla: Json::Object(Map::new()),
        }
    }

    /// Whether `text` lists the fields as TLC lays them out by default, so that a report can
    /// print the state from [`Self::tla`]
    pub(crate) fn listed(&self) -> bool {
        let Some(fields) = self.tla.as_object() else {
            return false;
        };
        let and = if fields.len() > 1 { "/\\ " } else { "" };
        let lines: Vec<String> = fields
            .iter()
            .map(|(k, v)| format!("{and}{k} = {}", v.as_str().unwrap_or_default()))
            .collect();
        lines.join("\n") == self.text.trim_end_matches('\n')
    }
}

/// The number of values is independent of how many of them Next assigned
pub(crate) fn check_width(prog: &Program, width: usize) -> R<()> {
    let expected = prog.hir.vars.len();
    if width != expected {
        return Err(Fault::Internal(format!(
            "trace state has {width} values for {expected} variables"
        )));
    }
    Ok(())
}

/// Whether `l` is a set of functions, records or tuples past `-maxSetSize`, which TLC fails to
/// list
pub(crate) fn unlisted(prog: &Program, l: &Lazy) -> bool {
    matches!(l, Lazy::Product(_) | Lazy::FunSet(..) | Lazy::RecSet(_))
        && !matches!(
            lazy_len(l, Budget::outside_eval(prog.integers)),
            Ok(Some(n)) if n <= value_vec_limit(prog.max_set_size)
        )
}

/// `v` as TLC prints a state's value, where a set it fails to list is the expression it is
fn shown_value(prog: &Program, v: &Value) -> String {
    let mut out = String::new();
    push_value(&mut out, prog, v);
    out
}

fn push_value(out: &mut String, prog: &Program, v: &Value) {
    let part = |v: &Value| shown_value(prog, v);
    let Value::Lazy(l) = v else {
        return v.write_tla(out);
    };
    if !unlisted(prog, l) {
        return v.write_tla(out);
    }
    let shown = match &**l {
        Lazy::Product(sets) => {
            let sets: Vec<_> = sets.iter().map(part).collect();
            format!("({})", sets.join(r" \X "))
        }
        Lazy::FunSet(domain, range) => format!("[{} -> {}]", part(domain), part(range)),
        Lazy::RecSet(fields) => {
            let fields: Vec<_> = fields
                .iter()
                .map(|(name, set)| format!("{}: {}", name.as_str(), part(set)))
                .collect();
            format!("[{}]", fields.join(", "))
        }
        _ => return v.write_tla(out),
    };
    out.push_str(&shown);
}

/// State variables in declaration order, including any unassigned variables
pub(crate) fn show_state<'v>(
    prog: &Program,
    b: Budget<'_>,
    s: impl ExactSizeIterator<Item = Option<&'v Value>>,
) -> R<(String, Json, Json)> {
    check_width(prog, s.len())?;
    let shown = render(
        prog,
        b,
        prog.hir.vars.iter().map(String::as_str).zip(s),
        None,
    )?;
    Ok((shown.text, shown.vars, shown.tla))
}

impl Trace {
    /// Shows the states by the rows the cfg's ALIAS gave them, keeping their variables under
    /// `unaliased`. Changes nothing where the rows are not the states'
    pub(crate) fn show(&mut self, alias: &AliasedTrace) {
        let Some(steps) = self.json["trace"].as_array_mut() else {
            return;
        };
        if steps.len() != alias.rows.len() {
            return;
        }
        // an initial state's error shows the state in its header, with no number
        let first = [
            ("State 1: <", false),
            (" by the initial state:\n", true),
            ("While working on the initial state:\n", true),
        ]
        .into_iter()
        .filter_map(|(start, whole)| Some((self.text.find(start)?, start, whole)))
        .min_by_key(|(at, ..)| *at);
        let mut text = String::new();
        for (i, (step, row)) in steps.iter_mut().zip(&alias.rows).enumerate() {
            match first {
                Some((at, start, true)) if i == 0 => text.push_str(&self.text[..at + start.len()]),
                Some((at, _, false)) if i == 0 => text.push_str(&self.text[..at]),
                _ => {}
            }
            if i > 0 || matches!(first, Some((_, _, false))) {
                let action = step["action"].as_str().unwrap_or_default();
                text.push_str(&format!("State {}: <{action}>\n", i + 1));
            }
            text.push_str(row.shown.text.trim_end_matches('\n'));
            text.push_str("\n\n");
            let raw = json!({
                "vars": std::mem::replace(&mut step["vars"], row.shown.vars.clone()),
                "tla": std::mem::replace(&mut step["tla"], row.shown.tla.clone()),
            });
            step["unaliased"] = raw;
        }
        self.text = text.trim_end().to_string();
    }

    /// Whether the states are shown by `alias`'s rows
    pub(crate) fn shows(&self, alias: &AliasedTrace) -> bool {
        self.json["trace"].as_array().is_some_and(|steps| {
            steps.len() == alias.rows.len()
                && (steps.iter().zip(&alias.rows)).all(|(s, r)| s["tla"] == r.shown.tla)
        })
    }
}

/// A record in TLC field order, with the optional format applied only to the printed fields
pub(crate) fn show_record(
    prog: &Program,
    b: Budget<'_>,
    fields: &[(Atom, Value)],
) -> R<DisplayRow> {
    let format = fields.iter().find(|(k, _)| k.as_str() == "_format");
    let template = match format {
        None => None,
        Some((_, Value::Str(s))) => Some(s.as_str()),
        Some(_) => return Err(Fault::unsupported("ALIAS _format is not a string")),
    };
    let fields = fields
        .iter()
        .filter(|(k, _)| k.as_str() != "_format")
        .map(|(k, v)| (k.as_str(), Some(v)));
    Ok(DisplayRow {
        kind: if template.is_some() {
            DisplayKind::Formatted
        } else {
            DisplayKind::Record
        },
        shown: render(prog, b, fields, template)?,
    })
}

/// The value TLC prints for `v`, where its text is known: `v` itself, or the one `converted`
/// then holds
fn printable<'v>(
    prog: &Program,
    b: Budget<'_>,
    v: &'v Value,
    converted: &'v mut Option<Value>,
) -> R<&'v Value> {
    let v = if v.has_opaque_lazy() {
        let listed = converted.insert(v.graph_copy(b).map_err(|f| {
            Fault::unsupported(format!(
                "printing a stored function whose conversion fails: {f}"
            ))
        })?);
        if listed.has_opaque_lazy() {
            return Err(Fault::unsupported(
                "printing a state containing a lazy function or filter whose TLA+ text is not preserved",
            ));
        }
        listed
    } else {
        v
    };
    if prog.replay_trace {
        crate::value::check_replay_text(v)?;
    }
    Ok(v)
}

/// Starts the line of a state's field `name`, the `first` and the `last` of them
fn push_line(text: &mut String, first: bool, last: bool, name: &str) {
    if !first {
        text.push('\n');
    }
    if !first || !last {
        text.push_str("/\\ ");
    }
    text.push_str(name);
    text.push_str(" = ");
}

/// Writes the text [`show_state`] gives a complete state, for a dump, which needs no JSON of it
pub(crate) fn push_state(
    text: &mut String,
    prog: &Program,
    b: Budget<'_>,
    state: &[Value],
) -> R<()> {
    check_width(prog, state.len())?;
    for (i, (name, v)) in prog.hir.vars.iter().zip(state).enumerate() {
        push_line(text, i == 0, i + 1 == state.len(), name);
        push_value(text, prog, printable(prog, b, v, &mut None)?);
    }
    Ok(())
}

fn render<'a, 'v>(
    prog: &Program,
    b: Budget<'_>,
    fields: impl Iterator<Item = (&'a str, Option<&'v Value>)>,
    template: Option<&str>,
) -> R<ShownState> {
    let mut vars = Map::new();
    let mut tla = Map::new();
    let mut text = String::new();
    let mut fields = fields.peekable();
    while let Some((name, value)) = fields.next() {
        let (shown, json) = match value {
            Some(v) => {
                let mut converted = None;
                let v = printable(prog, b, v, &mut converted)?;
                (shown_value(prog, v), v.to_json())
            }
            None => ("null".into(), Json::Null),
        };
        if let Some(template) = template {
            let line = java_format(template, &[name.to_owned(), shown.clone()]).map_err(|_| {
                Fault::unsupported(format!("unsupported ALIAS _format {template:?}"))
            })?;
            text.push_str(&line);
        } else {
            push_line(&mut text, vars.is_empty(), fields.peek().is_none(), name);
            text.push_str(&shown);
        }
        vars.insert(name.to_owned(), json);
        tla.insert(name.to_owned(), Json::String(shown));
    }
    Ok(ShownState {
        text,
        vars: Json::Object(vars),
        tla: Json::Object(tla),
    })
}
