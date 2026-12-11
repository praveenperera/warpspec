//! Restore full interpreter values by matching recorded states against Init and Next

use std::collections::BTreeMap;
use std::fs::File;
use std::io::BufReader;
use std::path::PathBuf;

use color_eyre::eyre::{Result, WrapErr, ensure, eyre};
use serde::Deserialize;
use serde_json::{Map, Value};
use warpspec_interp::debug::{PathRun, RecordedValues, Select};

use super::interp_error;
use crate::trace_dump::{Tv, parse_value, tlc_json};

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

struct ReportValues(BTreeMap<String, Tv>);

impl RecordedValues for ReportValues {
    fn matches(&self, vars: &[String], state: &[String]) -> bool {
        vars.len() == self.0.len()
            && vars.iter().zip(state).all(|(k, text)| {
                self.0.get(k).is_some_and(|v| {
                    parse_value(text).is_ok_and(|candidate| canonical(candidate) == *v)
                })
            })
    }

    fn lossy(&self) -> bool {
        false
    }
}

struct DumpValues<'a>(&'a Map<String, Value>);

impl RecordedValues for DumpValues<'_> {
    fn matches(&self, vars: &[String], state: &[String]) -> bool {
        vars.len() == self.0.len()
            && vars.iter().zip(state).all(|(k, text)| {
                self.0.get(k).is_some_and(|v| {
                    parse_value(text).is_ok_and(|candidate| tlc_json(&candidate) == *v)
                })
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
    tla: BTreeMap<String, String>,
}

#[derive(Deserialize)]
struct Original {
    tla: BTreeMap<String, String>,
}

#[derive(Deserialize)]
struct Lasso {
    stem: Vec<State>,
    cycle: Vec<State>,
    back_to: Closing,
}

#[derive(Deserialize)]
struct Closing {
    state: usize,
    action: String,
    call: Option<String>,
}

type Numbered = (usize, Map<String, Value>);

#[derive(Deserialize)]
struct Action {
    name: String,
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

pub(super) enum Mode {
    Live,
    Replay,
}

impl Mode {
    pub(super) fn load(file: Option<PathBuf>, path: &mut PathRun<'_>) -> Result<Self> {
        let Some(file) = file else {
            ensure!(
                path.advance(Select::First).map_err(interp_error)?,
                "no initial state"
            );
            return Ok(Self::Live);
        };
        let trace: Trace = serde_json::from_reader(BufReader::new(File::open(&file)?))
            .wrap_err_with(|| format!("invalid trace {}", file.display()))?;
        match trace {
            Trace::Safety { trace } => {
                restore(path, trace)?;
            }
            Trace::Lasso { lasso_trace: lasso } => {
                ensure!(
                    !lasso.cycle.is_empty() && lasso.back_to.state == lasso.stem.len() + 1,
                    "invalid trace cycle"
                );
                restore(path, lasso.stem.into_iter().chain(lasso.cycle))?;
                let close = lasso.back_to;
                path.close(
                    close.state - 1,
                    close.call.as_deref().unwrap_or(&close.action),
                )
                .map_err(interp_error)?;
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
                        Some(label.name.as_str())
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
                    path.close(to.0 - 1, &label.name).map_err(interp_error)?;
                }
            }
        };
        Ok(Self::Replay)
    }

    pub(super) fn is_replay(&self) -> bool {
        matches!(self, Self::Replay)
    }
}

fn restore(path: &mut PathRun<'_>, states: impl IntoIterator<Item = State>) -> Result<()> {
    for s in states {
        ensure!(s.state == path.count() + 1, "out-of-order trace state");
        let vars = s.unaliased.map_or(s.tla, |u| u.tla);
        let values = vars
            .into_iter()
            .map(|(k, v)| {
                let value = parse_value(&v).map_err(|e| eyre!("{e}"))?;
                Ok((k, canonical(value)))
            })
            .collect::<Result<_>>()?;
        path.advance(Select::Recorded {
            action: (s.state > 1).then_some(s.call.as_deref().unwrap_or(&s.action)),
            values: &ReportValues(values),
        })
        .map_err(interp_error)?;
    }
    ensure!(path.count() > 0, "empty trace");
    Ok(())
}
