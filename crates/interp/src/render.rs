//! A trace row keeps TLC's text and the corresponding JSON from the same concrete values

use serde_json::{Map, Value as Json};
use warpspec_tlc_value::formats::java_format;

use crate::error::{Fault, R};
use crate::finalize::{DisplayKind, DisplayRow};
use crate::load::Program;
use crate::value::{Atom, Value};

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

/// State variables in declaration order, including any unassigned variables
pub(crate) fn show_state<'v>(
    prog: &Program,
    s: impl ExactSizeIterator<Item = Option<&'v Value>>,
) -> R<(String, Json, Json)> {
    check_width(prog, s.len())?;
    let shown = render(prog, prog.hir.vars.iter().map(String::as_str).zip(s), None)?;
    Ok((shown.text, shown.vars, shown.tla))
}

/// A record in TLC field order, with the optional format applied only to the printed fields
pub(crate) fn show_record(prog: &Program, fields: &[(Atom, Value)]) -> R<DisplayRow> {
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
        shown: render(prog, fields, template)?,
    })
}

fn render<'a, 'v>(
    prog: &Program,
    fields: impl Iterator<Item = (&'a str, Option<&'v Value>)>,
    template: Option<&str>,
) -> R<ShownState> {
    let mut vars = Map::new();
    let mut tla = Map::new();
    let mut text = String::new();
    let mut fields = fields.peekable();
    while let Some((name, value)) = fields.next() {
        let shown = match value {
            Some(v) => {
                if v.has_opaque_lazy() {
                    return Err(Fault::unsupported(
                        "printing a state containing a lazy function or filter whose TLA+ text is not preserved",
                    ));
                }
                if prog.replay_trace {
                    crate::value::check_replay_text(v)?;
                }
                v.to_string()
            }
            None => "null".into(),
        };
        if let Some(template) = template {
            let line = java_format(template, &[name.to_owned(), shown.clone()]).map_err(|_| {
                Fault::unsupported(format!("unsupported ALIAS _format {template:?}"))
            })?;
            text.push_str(&line);
        } else {
            if !vars.is_empty() {
                text.push('\n');
            }
            if !vars.is_empty() || fields.peek().is_some() {
                text.push_str("/\\ ");
            }
            text.push_str(name);
            text.push_str(" = ");
            text.push_str(&shown);
        }
        vars.insert(name.to_owned(), value.map_or(Json::Null, Value::to_json));
        tla.insert(name.to_owned(), Json::String(shown));
    }
    Ok(ShownState {
        text,
        vars: Json::Object(vars),
        tla: Json::Object(tla),
    })
}
