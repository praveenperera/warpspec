//! Observable effects and values that an exit code and trace length cannot establish

use std::collections::BTreeMap;
use std::sync::LazyLock;

use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::verify::traces::{canon_tla, parse_tlc_trace};

type State = BTreeMap<String, String>;

/// Evidence from a completed search, in TLC order
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Evidence {
    pub(super) temporal_violation: bool,
    pub(super) depth: Option<u64>,
    states: Vec<State>,
    pub(super) prints: Vec<String>,
    postcondition_failure: Option<(String, String)>,
    pub(super) passed_posts: Vec<String>,
}

static DEPTH: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^The depth of the complete state graph search is (\d+)\.")
        .expect("depth pattern")
});

impl Evidence {
    pub(super) fn tlc(output: &str) -> Self {
        let postcondition_failure = output.lines().find_map(|line| {
            if let Some(name) = line
                .strip_prefix(": The post condition ")
                .and_then(|s| s.strip_suffix(" cannot be a constant."))
            {
                return Some((name.to_owned(), "failed".into()));
            }
            for (prefix, outcome) in [
                ("Error: Postcondition ", "false"),
                ("Error: Evaluating postcondition ", "failed"),
            ] {
                if let Some((name, _)) =
                    line.strip_prefix(prefix).and_then(|s| s.split_once(" at "))
                {
                    return Some((name.to_owned(), outcome.to_owned()));
                }
            }
            None
        });
        Self {
            temporal_violation: output.lines().any(|line| {
                line.starts_with("Error: Temporal property ")
                    || line.starts_with("Error: Temporal properties ")
            }),
            depth: DEPTH
                .captures_iter(output)
                .last()
                .and_then(|c| c[1].parse().ok()),
            states: parse_tlc_trace(output)
                .into_iter()
                .map(|step| {
                    step.vars
                        .into_iter()
                        .map(|(k, v)| (k, canon_tla(&v)))
                        .collect()
                })
                .collect(),
            postcondition_failure,
            ..Self::default()
        }
    }

    pub(super) fn warpspec(report: &Value, stats: &Value) -> Result<Self, String> {
        let mut evidence = Self {
            temporal_violation: !report["lasso_trace"].is_null(),
            depth: stats["depth"].as_u64(),
            ..Self::default()
        };
        if let Some(steps) = report["trace"].as_array() {
            for step in steps {
                let vars = step["tla"].as_object().ok_or("missing trace assignments")?;
                let mut state = State::new();
                for (name, value) in vars {
                    state.insert(
                        name.clone(),
                        canon_tla(value.as_str().ok_or("invalid trace value")?),
                    );
                }
                evidence.states.push(state);
            }
        }
        let post = &report["postcondition"];
        for lines in [&report["prints"], &post["printed"]] {
            if !lines.is_null() {
                for line in lines.as_array().ok_or("invalid print list")? {
                    evidence
                        .prints
                        .push(line.as_str().ok_or("invalid print line")?.to_owned());
                }
            }
        }
        if !post.is_null() {
            for item in post["checked"]
                .as_array()
                .ok_or("missing postcondition results")?
            {
                if item["kind"] == "possible" {
                    continue;
                }
                let name = item["name"]
                    .as_str()
                    .ok_or("missing postcondition name")?
                    .to_owned();
                match item["outcome"].as_str() {
                    Some("true") => evidence.passed_posts.push(name),
                    Some(outcome @ ("false" | "failed")) => {
                        evidence.postcondition_failure = Some((name, outcome.to_owned()))
                    }
                    _ => return Err("invalid postcondition outcome".into()),
                }
            }
        }
        Ok(evidence)
    }

    pub(super) fn difference(&self, other: &Self, exit: i32) -> Option<String> {
        if self.depth.is_some() && self.depth != other.depth {
            return Some(format!(
                "depth: TLC {:?}, warpspec {:?}",
                self.depth, other.depth
            ));
        }
        if self.prints != other.prints {
            return Some("printed output differs in value or order".into());
        }
        if self.postcondition_failure != other.postcondition_failure
            || (exit == 0 && self.passed_posts != other.passed_posts)
        {
            return Some("postcondition results differ".into());
        }
        if matches!(exit, 11..=13) && !self.states.is_empty() && self.states != other.states {
            let index = self
                .states
                .iter()
                .zip(&other.states)
                .take_while(|(a, b)| a == b)
                .count()
                + 1;
            return Some(format!("trace state {index} differs"));
        }
        None
    }
}
