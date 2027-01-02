//! A trace row keeps TLC's text and the corresponding JSON from the same concrete values

use std::borrow::Cow;

use serde_json::{Map, Value as Json, json};
use warpspec_tlc_value::cast_message;
use warpspec_tlc_value::formats::{FormatException, FormatFailure, format_strings};
use warpspec_value::kind::value_vec_limit;

use crate::check::Trace;
use crate::error::{Fault, R};
use crate::finalize::{AliasedTrace, DisplayKind, DisplayRow, RowFault};
use crate::load::Program;
use crate::value::{Atom, Budget, Lazy, LazySet, Value, lazy_len};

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
pub(crate) fn unlisted(prog: &Program, l: &LazySet) -> bool {
    matches!(**l, Lazy::Product(_) | Lazy::FunSet(..) | Lazy::RecSet(_))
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
    let fields = prog.hir.vars.iter().map(String::as_str).zip(s);
    let shown = render(prog, b, fields, None)?
        .map_err(|_| Fault::Internal("a state formatted by a _format".into()))?;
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

/// The field of an ALIAS's record that formats the others
pub(crate) const FORMAT: &str = "_format";

/// A record in TLC field order, with the optional format applied only to the printed fields, or
/// why that format gives no text
pub(crate) fn show_record(
    prog: &Program,
    b: Budget<'_>,
    fields: &[(Atom, Value)],
) -> R<Result<DisplayRow, RowFault>> {
    let format = fields.iter().find(|(k, _)| k.as_str() == FORMAT);
    let template = match format {
        None => None,
        Some((_, v @ Value::Str(s))) => Some((s.as_str(), v)),
        Some((_, v)) => {
            return Ok(Err(RowFault::Format {
                format: shown_value(prog, v),
                thrown: FormatException {
                    class: "java.lang.ClassCastException",
                    message: cast_message(v, "StringValue"),
                },
            }));
        }
    };
    let fields = fields.iter().map(|(k, v)| (k.as_str(), Some(v)));
    let kind = match template {
        Some(_) => DisplayKind::Formatted,
        None => DisplayKind::Record,
    };
    Ok(render(prog, b, fields, template)?.map(|shown| DisplayRow { kind, shown }))
}

/// What TLC prints for a variable's value
enum Printable<'v> {
    /// The value, or the one its functions are built in, whose text is known
    Value(Cow<'v, Value>),
    /// The text TLC writes of a value holding a function with a failing entry, or a filter it
    /// cannot list, as its constructor, which is all either form can give of it
    Written(String),
}

impl Printable<'_> {
    fn push(&self, out: &mut String, prog: &Program) {
        match self {
            Self::Value(v) => push_value(out, prog, v),
            Self::Written(text) => out.push_str(text),
        }
    }

    fn shown(self, prog: &Program) -> (String, Json) {
        match self {
            Self::Value(v) => (shown_value(prog, &v), v.to_json()),
            Self::Written(text) => (text.clone(), Json::String(text)),
        }
    }
}

fn printable<'v>(prog: &Program, b: Budget<'_>, v: &'v Value) -> R<Printable<'v>> {
    let value = if v.has_opaque_lazy() {
        match v.graph_copy(b) {
            Ok(built) if !built.has_opaque_lazy() => Cow::Owned(built),
            Ok(_) if prog.replay_trace => {
                return Err(Fault::unsupported(
                    "printing a state containing a lazy function or filter whose TLA+ text is not preserved",
                ));
            }
            Err(f) if prog.replay_trace || !f.is_tlc_error() => {
                return Err(Fault::unsupported(format!(
                    "printing a stored function whose conversion fails: {f}"
                )));
            }
            Ok(_) | Err(_) => {
                return v
                    .with_print_copy(b, |copy, b| copy.argument_text(b))
                    .map(Printable::Written);
            }
        }
    } else {
        Cow::Borrowed(v)
    };
    if prog.replay_trace {
        crate::value::check_replay_text(&value)?;
    }
    Ok(Printable::Value(value))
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
        printable(prog, b, v)?.push(text, prog);
    }
    Ok(())
}

fn render<'a, 'v>(
    prog: &Program,
    b: Budget<'_>,
    fields: impl Iterator<Item = (&'a str, Option<&'v Value>)>,
    template: Option<(&str, &Value)>,
) -> R<Result<ShownState, RowFault>> {
    let mut vars = Map::new();
    let mut tla = Map::new();
    let mut text = String::new();
    let mut fields = fields.peekable();
    while let Some((name, value)) = fields.next() {
        let (shown, json) = match value {
            Some(v) => printable(prog, b, v)?.shown(prog),
            None => ("null".into(), Json::Null),
        };
        if let Some((template, format)) = template {
            // the format shows every other field
            if name == FORMAT {
                vars.insert(name.to_owned(), json);
                tla.insert(name.to_owned(), Json::String(shown));
                continue;
            }
            let format = || format.to_string();
            match format_strings(template, &[name.to_owned(), shown.clone()]) {
                Ok(line) => text.push_str(&line),
                Err(FormatFailure::Thrown(thrown)) => {
                    let format = format();
                    return Ok(Err(RowFault::Format { format, thrown }));
                }
                Err(FormatFailure::Unwritten(why)) => {
                    let format = format();
                    return Ok(Err(RowFault::Unreproduced { format, why }));
                }
            }
        } else {
            push_line(&mut text, vars.is_empty(), fields.peek().is_none(), name);
            text.push_str(&shown);
        }
        vars.insert(name.to_owned(), json);
        tla.insert(name.to_owned(), Json::String(shown));
    }
    Ok(Ok(ShownState {
        text,
        vars: Json::Object(vars),
        tla: Json::Object(tla),
    }))
}
