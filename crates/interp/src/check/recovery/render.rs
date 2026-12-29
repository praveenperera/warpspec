//! The trace as TLC words it and as the runner's JSON holds it

use serde_json::{Value as Json, json};
use warpspec_abi::{RaisedKind, ViolationKind};

use crate::action::Label;
use crate::error::{Fault, R};
use crate::render::show_state;
use crate::value::Value;

use crate::check::recovery::{PartialStep, Step};
use crate::check::report::Trace;
use crate::check::search::Search;
use crate::check::verdict::{NextCause, PropertyKind};
use crate::check::witness::Evidence;

/// One state of a rendered trace, `None` for a variable Next left unassigned
struct Row<'a> {
    vars: Vec<Option<&'a Value>>,
    label: Option<&'a Label>,
    pruned: bool,
}

impl<'m, 'p, E: Evidence> Search<'m, 'p, E> {
    pub(in crate::check) fn render(&self, path: &[Step], head: Head<'_>) -> R<Trace> {
        self.render_with(path, None, head)
    }

    /// [`Self::render`], with `last` after `path`: the state computing it failed on,
    /// `None` where Init or Next left a variable unassigned, as TLC traces it
    pub(in crate::check) fn render_with(
        &self,
        path: &[Step],
        last: Option<&PartialStep>,
        head: Head<'_>,
    ) -> R<Trace> {
        let (displayed, last) = match self.finalizing.as_ref().and_then(|f| f.interrupted.get()) {
            None => (path, last),
            // the recovered path ends at the state a constraint failed on, which `last` holds
            // and TLC's printer never reached
            Some(prefix)
                if prefix.path == path.len() + usize::from(last.is_some())
                    && prefix.shown < prefix.path =>
            {
                (&path[..prefix.shown], None)
            }
            Some(_) => {
                return Err(Fault::Internal(
                    "interrupted recovery does not match the trace".into(),
                ));
            }
        };
        let done = self.finalizing.as_ref().map(|f| f.done.borrow());
        let labels = done.as_deref().and_then(Option::as_ref).map(|d| &d.labels);
        let rows: Vec<Row<'_>> = displayed
            .iter()
            .enumerate()
            .map(|(index, (s, label, pruned, _))| Row {
                vars: s.iter().map(Some).collect(),
                label: labels.and_then(|l| l.get(&index)).or(label.as_ref()),
                pruned: *pruned,
            })
            .chain(last.map(|(vars, label, pruned)| Row {
                vars: vars.iter().map(Option::as_ref).collect(),
                label: label.as_ref(),
                pruned: *pruned,
            }))
            .collect();
        let n = path.len();
        let (kind, name, mut text) = match head {
            Head::Deadlock => (
                ViolationKind::Deadlock.as_wire(),
                None,
                "Error: Deadlock reached.".to_string(),
            ),
            Head::Violated(x) => (
                ViolationKind::Invariant.as_wire(),
                Some(x),
                format!("Error: Invariant {x} is violated"),
            ),
            Head::InvariantError(x) => (
                ViolationKind::InvariantEvaluation.as_wire(),
                Some(x),
                format!("Error: Evaluating invariant {x} failed"),
            ),
            Head::Property(PropertyKind::Initial, x) => (
                "initial",
                Some(x),
                format!("Error: Property {x} is violated"),
            ),
            Head::Property(PropertyKind::Action, x) => (
                "action",
                Some(x),
                format!("Error: Action property {x} is violated"),
            ),
            Head::ActionPropertyError(x) => (
                ViolationKind::ActionError.as_wire(),
                Some(x),
                format!("Error: Evaluating action property {x} failed."),
            ),
            Head::Property(PropertyKind::SafetyTemporal, x) => (
                "temporal",
                Some(x),
                format!("Error: Temporal property {x} was violated."),
            ),
            Head::InitTemporal(atom) => (
                ViolationKind::AtomError.as_wire(),
                Some(atom),
                String::new(),
            ),
            Head::InitIncomplete => (
                "init evaluation",
                None,
                "Error: current state is not a legal state".to_string(),
            ),
            Head::Liveness(atom, assert) => (
                ViolationKind::AtomError.as_wire(),
                Some(atom),
                if assert {
                    format!(
                        "Error: Evaluating the liveness check {atom} failed.\nThe first argument of Assert evaluated to FALSE"
                    )
                } else {
                    format!("Error: Evaluating the liveness check {atom} failed")
                },
            ),
            Head::Next(a, cause) => {
                let with = a.map(|a| format!(" with action {a}")).unwrap_or_default();
                if cause.raised() == RaisedKind::Assert {
                    (
                        ViolationKind::Assert.as_wire(),
                        a,
                        format!(
                            "Error: The first argument of Assert evaluated to FALSE computing a successor of state {n}{with}"
                        ),
                    )
                } else {
                    (
                        "next evaluation",
                        a,
                        format!(
                            "Error: Evaluating Next failed computing a successor of state {n}{with}"
                        ),
                    )
                }
            }
        };
        let mut steps = Vec::new();
        for (i, row) in rows.iter().enumerate() {
            let Row {
                vars: s,
                label,
                pruned,
            } = row;
            let action = label.map_or("Initial predicate", |l| &*l.name);
            let initial = matches!(
                head,
                Head::Violated(_) | Head::Property(PropertyKind::Initial, _)
            );
            if matches!(head, Head::InitTemporal(_) | Head::InitIncomplete) {
                if !text.is_empty() {
                    text.push('\n');
                }
                text.push_str("While working on the initial state:\n");
            } else if initial && n == 1 {
                text.push_str(" by the initial state:\n");
            } else {
                if i == 0 {
                    if matches!(head, Head::Property(PropertyKind::SafetyTemporal, _)) {
                        text.push_str(
                            "\n\nError: The following behavior constitutes a counter-example:\n\n",
                        );
                    } else {
                        text.push_str(if matches!(head, Head::Deadlock) {
                            "\n"
                        } else {
                            ".\n"
                        });
                        text.push_str("Error: The behavior up to this point is:\n");
                    }
                }
                text.push_str(&format!("State {}: <{action}>\n", i + 1));
            }
            let (shown, vars, tla) = show_state(self.prog, self.m.budget(), s.iter().copied())?;
            text.push_str(&shown);
            text.push_str("\n\n");
            let mut step = json!({
                "action": action,
                "state": i + 1,
                "tla": tla,
                "vars": vars,
            });
            // the dumps read an action's context from the arguments it was applied to
            if let Some(call) = label.and_then(Label::call) {
                step["call"] = json!(call);
            }
            if *pruned {
                step["pruned"] = json!(true);
            }
            sort_step_keys(&mut step);
            steps.push(step);
        }
        let json = json!({
            "trace": steps,
            "violation": {"kind": kind, "name": name},
        });
        Ok(Trace {
            recovery: None,
            text: text.trim_end().to_string(),
            json,
        })
    }
}

#[derive(Clone, Copy)]
pub(in crate::check) enum Head<'a> {
    Deadlock,
    Violated(&'a str),
    InvariantError(&'a str),
    Property(PropertyKind, &'a str),
    ActionPropertyError(&'a str),
    InitIncomplete,
    InitTemporal(&'a str),
    Next(Option<&'a str>, NextCause),
    /// An error evaluating the named liveness atom, `true` for a false Assert
    Liveness(&'a str, bool),
}

// keep the report's stable metadata order without changing the record order in a state value
fn sort_step_keys(step: &mut Json) {
    if let Json::Object(fields) = step {
        fields.sort_keys();
        for key in ["tla", "vars"] {
            if let Some(Json::Object(vars)) = fields.get_mut(key) {
                vars.sort_keys();
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn trace_metadata_sort_preserves_record_field_order() {
        let mut v = json!({"vars": {"y": 1, "x": [ {"d": 1, "c": 2} ]}, "state": 1});
        sort_step_keys(&mut v);
        assert_eq!(
            serde_json::to_string(&v).unwrap(),
            r#"{"state":1,"vars":{"x":[{"d":1,"c":2}],"y":1}}"#
        );
    }
}
