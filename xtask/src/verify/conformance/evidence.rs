//! Observable effects and values that an exit code and trace length cannot establish

use std::collections::BTreeMap;
use std::sync::LazyLock;

use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;

use crate::verify::traces::{canon_tla, parse_tlc_trace};

type State = BTreeMap<String, String>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum PostFailure {
    False,
    Failed,
    Unwitnessed,
}

/// Evidence from a completed search, in TLC order
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Evidence {
    pub(super) temporal_violation: bool,
    pub(crate) depth: Option<u64>,
    states: Vec<State>,
    pub(super) prints: Vec<String>,
    post_prints: Vec<String>,
    pub(crate) postcondition_failure: Option<(String, PostFailure)>,
    pub(super) passed_posts: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub(crate) unverified_post: Option<String>,
}

static DEPTH: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^The depth of the complete state graph search is (\d+)\.")
        .expect("depth pattern")
});

impl Evidence {
    pub(crate) fn tlc(output: &str, exit: Option<i32>) -> Self {
        let postcondition_failure = output.lines().find_map(|line| {
            if let Some(name) = line
                .strip_prefix(": The post condition ")
                .and_then(|s| s.strip_suffix(" cannot be a constant."))
            {
                return Some((name.to_owned(), PostFailure::Failed));
            }
            if let Some((name, _)) = line
                .strip_prefix("Error: The _POSSIBLE predicate ")
                .and_then(|s| s.strip_suffix(" was never witnessed."))
                .and_then(|s| s.split_once(" at "))
            {
                return Some((name.to_owned(), PostFailure::Unwitnessed));
            }
            for (prefix, outcome) in [
                ("Error: Postcondition ", PostFailure::False),
                ("Error: Evaluating postcondition ", PostFailure::Failed),
            ] {
                if let Some((name, _)) =
                    line.strip_prefix(prefix).and_then(|s| s.split_once(" at "))
                {
                    return Some((name.to_owned(), outcome));
                }
            }
            None
        });
        let temporal_violation = exit == Some(13)
            && output.lines().any(|line| {
                line.starts_with("Error: Temporal property ")
                    || line.starts_with("Error: Temporal properties ")
            });
        Self {
            temporal_violation,
            depth: DEPTH
                .captures_iter(output)
                .last()
                .and_then(|c| c[1].parse().ok()),
            states: if temporal_violation {
                Vec::new()
            } else {
                parse_tlc_trace(output)
                    .into_iter()
                    .map(|step| {
                        step.vars
                            .into_iter()
                            .map(|(k, v)| (k, canon_tla(&v)))
                            .collect()
                    })
                    .collect()
            },
            postcondition_failure,
            ..Self::default()
        }
    }

    /// TLC stops at the first postcondition that does not hold
    pub(super) fn record_posts(&mut self, cfg: &warpspec_syntax::cfg::Config) {
        let failed = self
            .postcondition_failure
            .as_ref()
            .map(|(name, _)| name.as_str());
        self.passed_posts = cfg
            .postconditions
            .iter()
            .map(|n| n.as_str())
            .take_while(|name| Some(*name) != failed)
            .map(str::to_owned)
            .collect();
    }

    /// TLC runs command-line postconditions before the ones in the config
    pub(super) fn split_prints(&mut self, marker: &str) -> color_eyre::Result<()> {
        let mut at = self
            .prints
            .iter()
            .enumerate()
            .filter(|(_, line)| line.as_str() == marker);
        let (Some((index, _)), None) = (at.next(), at.next()) else {
            color_eyre::eyre::bail!("missing or ambiguous TLC postcondition boundary");
        };
        self.post_prints = self.prints.split_off(index + 1);
        self.prints.pop();
        Ok(())
    }

    /// Postconditions see the reduced counts but the final counterexample. When
    /// liveness changes, use the postconditions from the run with that verdict
    pub(super) fn merge_liveness(&mut self, full: &mut Self) {
        if self.temporal_violation != full.temporal_violation {
            self.post_prints = std::mem::take(&mut full.post_prints);
            self.passed_posts = std::mem::take(&mut full.passed_posts);
            self.postcondition_failure = full.postcondition_failure.take();
        }
        self.temporal_violation = full.temporal_violation;
    }

    /// Checking stops at the first postcondition that does not hold, so a report naming
    /// any after it is refused
    pub(crate) fn warpspec(report: &Value, stats: &Value) -> Result<Self, String> {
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
        for (lines, dest) in [
            (&report["prints"], &mut evidence.prints),
            (&post["printed"], &mut evidence.post_prints),
        ] {
            if !lines.is_null() {
                for line in lines.as_array().ok_or("invalid print list")? {
                    dest.push(line.as_str().ok_or("invalid print line")?.to_owned());
                }
            }
        }
        if !post.is_null() {
            let mut stopped = false;
            for item in post["checked"]
                .as_array()
                .ok_or("missing postcondition results")?
            {
                let name = item["name"]
                    .as_str()
                    .filter(|s| !s.is_empty())
                    .ok_or("missing postcondition name")?
                    .to_owned();
                if stopped {
                    return Err(format!(
                        "postcondition {name} checked after one that did not hold"
                    ));
                }
                stopped = item["outcome"] != "true";
                match item["outcome"].as_str() {
                    Some("true") if item["kind"] == "possible" => {}
                    Some("false") if item["kind"] == "possible" => {
                        evidence.postcondition_failure = Some((name, PostFailure::Unwitnessed))
                    }
                    Some("true") => evidence.passed_posts.push(name),
                    Some("refused" | "unknown") => {
                        evidence.unverified_post = Some(name);
                    }
                    Some("false") => {
                        evidence.postcondition_failure = Some((name, PostFailure::False))
                    }
                    Some("failed") => {
                        evidence.postcondition_failure = Some((name, PostFailure::Failed))
                    }
                    _ => return Err("invalid postcondition outcome".into()),
                }
            }
        }
        Ok(evidence)
    }

    /// Number of states with assignments in the finite counterexample
    pub(crate) fn trace_len(&self) -> usize {
        self.states.len()
    }

    /// The last state's assignments on one line
    pub(crate) fn last_state(&self) -> Option<String> {
        let state = self.states.last()?;
        let vars: Vec<String> = state.iter().map(|(k, v)| format!("{k} = {v}")).collect();
        Some(vars.join(", "))
    }

    pub(crate) fn unwitnessed(&self) -> Option<&str> {
        let (name, outcome) = self.postcondition_failure.as_ref()?;
        (*outcome == PostFailure::Unwitnessed).then_some(name)
    }

    pub(crate) fn trace_extends(&self, prefix: &Self) -> bool {
        self.states.len() == prefix.states.len() + 1 && self.states.starts_with(&prefix.states)
    }

    /// Whether the traces took different paths at a depth both reached
    pub(crate) fn diverges_from(&self, other: &Self) -> bool {
        self.diverges_within(other, self.trace_len())
    }

    pub(crate) fn diverges_within(&self, other: &Self, depth: usize) -> bool {
        self.states
            .iter()
            .zip(&other.states)
            .take(depth)
            .any(|(a, b)| !a.is_empty() && a.keys().eq(b.keys()) && a != b)
    }

    /// First unequal state, including a missing suffix
    pub(crate) fn trace_difference(&self, other: &Self) -> Option<String> {
        (self.states != other.states).then(|| {
            let index = self
                .states
                .iter()
                .zip(&other.states)
                .take_while(|(a, b)| a == b)
                .count()
                + 1;
            format!("trace state {index} differs")
        })
    }

    pub(super) fn difference(&self, other: &Self, exit: i32) -> Option<String> {
        if self.depth.is_some() && self.depth != other.depth {
            return Some(format!(
                "depth: TLC {:?}, warpspec {:?}",
                self.depth, other.depth
            ));
        }
        if self
            .prints
            .iter()
            .chain(&self.post_prints)
            .ne(other.prints.iter().chain(&other.post_prints))
        {
            return Some("printed output differs in value or order".into());
        }
        if self.postcondition_failure != other.postcondition_failure
            || ((exit == 0 || self.temporal_violation) && self.passed_posts != other.passed_posts)
        {
            return Some("postcondition results differ".into());
        }
        if matches!(exit, 11..=13) && !self.states.is_empty() {
            return self.trace_difference(other);
        }
        None
    }
}
