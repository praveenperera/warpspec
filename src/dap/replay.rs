//! Restore full interpreter values by matching recorded states against Init and Next

use std::collections::BTreeMap;
use std::fs::File;
use std::io::BufReader;
use std::path::Path;

use color_eyre::eyre::{Result, WrapErr, ensure, eyre};
use serde::Deserialize;
use serde_json::{Map, Value};
use warpspec_interp::debug::{
    Closing, PathRun, RecordedAction, RecordedValues, Select, Value as TlaValue,
};

use super::interp_error;
use crate::trace_dump::{Tv, call_args, parse_value, tlc_json, typed_value};

// set order depends on the interner, and a runner can expand an interval in its report
fn canonical(value: Tv) -> Tv {
    match value {
        Tv::Set(xs) => {
            let mut xs: Vec<_> = xs.into_iter().map(canonical).collect();
            xs.sort_unstable();
            if let (Some(Tv::Int(lo)), Some(Tv::Int(hi))) = (xs.first(), xs.last())
                && lo.abs_diff(*hi) == xs.len() as u64 - 1
                && xs.windows(2).all(|p| p[0] != p[1])
            {
                return Tv::Interval(*lo, *hi);
            }
            Tv::Set(xs)
        }
        Tv::Seq(xs) => Tv::Seq(xs.into_iter().map(canonical).collect()),
        Tv::Rec(fields) => {
            let mut fields: Vec<_> = fields.into_iter().map(|(k, v)| (k, canonical(v))).collect();
            fields.sort_unstable();
            Tv::Rec(fields)
        }
        Tv::Fun(pairs) => {
            let mut pairs: Vec<_> = pairs
                .into_iter()
                .map(|(_, k, v)| (String::new(), canonical(k), canonical(v)))
                .collect();
            pairs.sort_unstable();
            Tv::Fun(pairs)
        }
        Tv::Interval(lo, hi) if lo > hi => Tv::Set(vec![]),
        other => other,
    }
}

// the printed form alone reads a model value named `123` as a number
fn candidate(value: &TlaValue) -> Option<Tv> {
    typed_value(&value.to_string(), Some(&value.to_json())).ok()
}

struct ReportValues(BTreeMap<String, Tv>);

impl RecordedValues for ReportValues {
    fn matches(&self, vars: &[String], state: &[TlaValue]) -> bool {
        vars.len() == self.0.len()
            && vars.iter().zip(state).all(|(k, value)| {
                self.0
                    .get(k)
                    .is_some_and(|v| candidate(value).is_some_and(|c| canonical(c) == *v))
            })
    }

    fn lossy(&self) -> bool {
        false
    }
}

// TLC encodes both sets and sequences as arrays. Only a set can change order
fn matches_json(candidate: &Tv, recorded: &Value) -> bool {
    match (candidate, recorded) {
        (Tv::Interval(lo, hi), Value::Array(xs)) => {
            if *hi < *lo {
                return xs.is_empty();
            }
            lo.abs_diff(*hi).checked_add(1) == Some(xs.len() as u64)
                && xs.iter().zip(*lo..=*hi).all(|(x, n)| x.as_i64() == Some(n))
        }
        (Tv::Set(items), Value::Array(xs)) => {
            if items.len() != xs.len() {
                return false;
            }
            let mut remaining: Vec<_> = xs.iter().rev().collect();
            for item in items {
                let Some(i) = remaining.iter().rposition(|x| matches_json(item, x)) else {
                    return false;
                };
                remaining.swap_remove(i);
            }
            true
        }
        (Tv::Seq(items), Value::Array(xs)) => {
            items.len() == xs.len() && items.iter().zip(xs).all(|(item, x)| matches_json(item, x))
        }
        (Tv::Rec(fields), Value::Object(obj)) => {
            fields.len() == obj.len()
                && fields
                    .iter()
                    .all(|(k, v)| obj.get(k).is_some_and(|x| matches_json(v, x)))
        }
        (Tv::Fun(pairs), Value::Object(obj)) => {
            pairs.len() == obj.len()
                && pairs.iter().all(|(text, key, v)| {
                    let k = match key {
                        Tv::Str(s) => s,
                        _ => text,
                    };
                    obj.get(k).is_some_and(|x| matches_json(v, x))
                })
        }
        (Tv::Set(_) | Tv::Seq(_) | Tv::Interval(..) | Tv::Rec(_) | Tv::Fun(_), _) => false,
        _ => tlc_json(candidate) == *recorded,
    }
}

struct DumpValues<'a>(&'a Map<String, Value>);

impl RecordedValues for DumpValues<'_> {
    fn matches(&self, vars: &[String], state: &[TlaValue]) -> bool {
        vars.len() == self.0.len()
            && vars.iter().zip(state).all(|(k, value)| {
                self.0
                    .get(k)
                    .is_some_and(|v| candidate(value).is_some_and(|c| matches_json(&c, v)))
            })
    }

    fn lossy(&self) -> bool {
        true
    }
}

#[derive(Deserialize)]
struct State {
    state: usize,
    action: String,
    call: Option<String>,
    unaliased: Option<Original>,
    #[serde(flatten)]
    shown: Original,
}

/// Variables as printed and, in a report, as JSON
#[derive(Deserialize)]
struct Original {
    tla: BTreeMap<String, String>,
    #[serde(default)]
    vars: Map<String, Value>,
}

#[derive(Deserialize)]
struct Lasso {
    stem: Vec<State>,
    cycle: Vec<State>,
    back_to: BackTo,
}

#[derive(Deserialize)]
struct BackTo {
    state: usize,
    action: String,
    call: Option<String>,
}

type Numbered = (usize, Map<String, Value>);

#[derive(Deserialize, PartialEq)]
struct Action {
    name: String,
    #[serde(default)]
    parameters: Vec<String>,
    #[serde(default)]
    context: Map<String, Value>,
}

impl RecordedAction for Action {
    fn matches(&self, name: &str, call: Option<&str>) -> bool {
        if self.name != name {
            return false;
        }
        if self.parameters.is_empty() {
            return self.context.is_empty();
        }
        let Some(call) = call else {
            return false;
        };
        let args = call_args(call);
        args.len() == self.parameters.len()
            && self.parameters.iter().zip(args).all(|(param, text)| {
                self.context.get(param).is_some_and(|value| {
                    parse_value(&text).is_ok_and(|arg| matches_json(&arg, value))
                })
            })
    }
}

#[derive(Deserialize)]
struct Dump {
    state: Vec<Numbered>,
    action: Vec<(Numbered, Action, Numbered)>,
}

#[derive(Deserialize)]
#[serde(untagged)]
enum Trace {
    Lasso { lasso_trace: Lasso },
    Safety { trace: Vec<State> },
    Dump { counterexample: Dump },
}

#[derive(Deserialize)]
pub(super) struct Recording {
    /// The check's settings, which a TLC dump omits
    pub(super) settings: Option<Map<String, Value>>,
    /// The check's config, which a TLC dump omits
    pub(super) cfg: Option<std::path::PathBuf>,
    #[serde(flatten)]
    trace: Trace,
}

impl Recording {
    pub(super) fn read(file: &Path) -> Result<Self> {
        serde_json::from_reader(BufReader::new(File::open(file)?))
            .wrap_err_with(|| format!("invalid trace {}", file.display()))
    }
}

pub(super) enum Mode {
    Live,
    Replay,
}

impl Mode {
    pub(super) fn load(recording: Option<&Recording>, path: &mut PathRun<'_>) -> Result<Self> {
        let Some(recording) = recording else {
            ensure!(
                path.advance(Select::First).map_err(interp_error)?,
                "no initial state"
            );
            return Ok(Self::Live);
        };
        match &recording.trace {
            Trace::Safety { trace } => {
                restore(path, trace)?;
            }
            Trace::Lasso { lasso_trace: lasso } => {
                ensure!(
                    !lasso.cycle.is_empty() && lasso.back_to.state == lasso.stem.len() + 1,
                    "invalid trace cycle"
                );
                restore(path, lasso.stem.iter().chain(&lasso.cycle))?;
                let close = &lasso.back_to;
                let step = match (close.action.as_str(), &close.call) {
                    ("Stuttering", None) => Closing::Stuttering,
                    (_, call) => Closing::Action(call.as_ref().unwrap_or(&close.action)),
                };
                path.close(close.state - 1, step).map_err(interp_error)?;
            }
            Trace::Dump {
                counterexample: dump,
            } => {
                let len = dump.state.len();
                ensure!(
                    len > 0 && (dump.action.len() == len || dump.action.len() + 1 == len),
                    "incomplete trace"
                );
                for (i, (n, vars)) in dump.state.iter().enumerate() {
                    ensure!(*n == i + 1, "out-of-order trace state");
                    let action = if i == 0 {
                        None
                    } else {
                        let (from, label, to) = &dump.action[i - 1];
                        ensure!(
                            from == &dump.state[i - 1] && to == &dump.state[i],
                            "invalid trace step"
                        );
                        Some(label as &dyn RecordedAction)
                    };
                    path.advance(Select::Recorded {
                        action,
                        values: &DumpValues(vars),
                    })
                    .map_err(interp_error)?;
                }
                if let Some((from, label, to)) = dump.action.get(len - 1) {
                    ensure!(
                        from == &dump.state[len - 1] && dump.state.contains(to),
                        "invalid trace cycle"
                    );
                    // a dump records stuttering as a step from the last state to itself, by
                    // the action that reached it or, on an initial state, by `UnnamedAction`
                    let stutters = from == to
                        && match len {
                            1 => label.name == "UnnamedAction",
                            _ => dump
                                .action
                                .get(len - 2)
                                .is_some_and(|(_, last, _)| last == label),
                        };
                    let step = if stutters {
                        Closing::Stuttering
                    } else {
                        Closing::Action(label)
                    };
                    path.close(to.0 - 1, step).map_err(interp_error)?;
                }
            }
        };
        Ok(Self::Replay)
    }

    pub(super) fn is_replay(&self) -> bool {
        matches!(self, Self::Replay)
    }
}

fn restore<'a>(path: &mut PathRun<'_>, states: impl IntoIterator<Item = &'a State>) -> Result<()> {
    for s in states {
        ensure!(s.state == path.count() + 1, "out-of-order trace state");
        let vars = s.unaliased.as_ref().unwrap_or(&s.shown);
        let values = vars
            .tla
            .iter()
            .map(|(k, v)| {
                let value = typed_value(v, vars.vars.get(k)).map_err(|e| eyre!("{e}"))?;
                Ok((k.clone(), canonical(value)))
            })
            .collect::<Result<_>>()?;
        path.advance(Select::Recorded {
            action: (s.state > 1)
                .then_some(s.call.as_ref().unwrap_or(&s.action) as &dyn RecordedAction),
            values: &ReportValues(values),
        })
        .map_err(interp_error)?;
    }
    ensure!(path.count() > 0, "empty trace");
    Ok(())
}
