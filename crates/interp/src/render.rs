//! How TLC prints what a check found: a state's variables, a record an ALIAS gives in their
//! place, each with the runner's JSON beside TLC's text. Rendering reads a value and the run's
//! names, and never evaluates the spec

use serde_json::{Map, Value as Json};

use crate::error::{Fault, R};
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

/// State `s` as TLC prints it in a trace, `/\ x = 1` a line for each variable when there
/// are several, and as the runner's JSON: each variable's value, and its TLA+ text
pub(crate) fn show_state<'v>(
    prog: &Program,
    s: impl IntoIterator<Item = Option<&'v Value>>,
) -> R<(String, Json, Json)> {
    render_state(prog, s, Display::Trace)
}

/// Log diagnostics can show an opaque function without claiming its text can be replayed
pub(crate) fn show_observation(prog: &Program, state: &[Value]) -> R<(String, Json, Json)> {
    render_state(prog, state.iter().map(Some), Display::Observation)
}

enum Display {
    Trace,
    Observation,
}

fn render_state<'v>(
    prog: &Program,
    s: impl IntoIterator<Item = Option<&'v Value>>,
    display: Display,
) -> R<(String, Json, Json)> {
    let mut text = String::new();
    let mut vars = Map::new();
    let mut tla = Map::new();
    let many = prog.hir.vars.len() > 1;
    for (k, (var, v)) in prog.hir.vars.iter().zip(s).enumerate() {
        if k > 0 {
            text.push('\n');
        }
        if many {
            text.push_str("/\\ ");
        }
        // TLC shows a variable Next left unassigned as null
        let mut shown = String::new();
        match v {
            Some(v) => {
                if matches!(display, Display::Trace) && v.has_opaque_lazy() {
                    return Err(Fault::unsupported(
                        "printing a state containing a lazy function or filter whose TLA+ text is not preserved",
                    ));
                }
                if prog.replay_trace {
                    crate::value::check_replay_text(v)?;
                }
                v.write_tla(&mut shown);
            }
            None => shown.push_str("null"),
        }
        text.push_str(var);
        text.push_str(" = ");
        text.push_str(&shown);
        vars.insert(var.clone(), v.map_or(Json::Null, |v| v.to_json()));
        tla.insert(var.clone(), Json::String(shown));
    }
    Ok((text, Json::Object(vars), Json::Object(tla)))
}

/// The record an ALIAS gave, printed as TLC prints it in place of a state: a line for each
/// field, in the record's order, as it prints variables
pub(crate) fn show_record(prog: &Program, fields: &[(Atom, Value)]) -> R<ShownState> {
    let mut text = String::new();
    let mut vars = Map::new();
    let mut tla = Map::new();
    let many = fields.len() > 1;
    for (k, (name, v)) in fields.iter().enumerate() {
        if k > 0 {
            text.push('\n');
        }
        if many {
            text.push_str("/\\ ");
        }
        if v.has_opaque_lazy() {
            return Err(Fault::unsupported(
                "printing an ALIAS record holding a lazy function or filter whose TLA+ text is not preserved",
            ));
        }
        if prog.replay_trace {
            crate::value::check_replay_text(v)?;
        }
        let mut shown = String::new();
        v.write_tla(&mut shown);
        text.push_str(name.as_str());
        text.push_str(" = ");
        text.push_str(&shown);
        vars.insert(name.as_str().to_string(), v.to_json());
        tla.insert(name.as_str().to_string(), Json::String(shown));
    }
    Ok(ShownState {
        text,
        vars: Json::Object(vars),
        tla: Json::Object(tla),
    })
}
