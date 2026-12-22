//! What `--coverage`, the dumps and the counterexample files add to a report

use std::path::PathBuf;

use serde_json::{Value, json};
use warpspec_interp::{CoverageReport, DumpFormat, DumpReport, TraceDump, TraceFormat};

use super::dump;

/// The state dump put at its destination and what it holds
pub(super) struct WrittenDump {
    pub path: PathBuf,
    pub format: DumpFormat,
    pub holds: DumpReport,
}

/// The parts present only when asked for, so the default report keeps its shape
pub(super) struct Diagnostics<'a> {
    pub coverage: Option<&'a CoverageReport>,
    pub dump: Option<WrittenDump>,
    pub traces: &'a [TraceDump],
}

impl Diagnostics<'_> {
    pub(super) fn json(&self, out: &mut Value) {
        if let Some(c) = self.coverage {
            let rows = c.actions.iter().map(|a| {
                let mut row =
                    json!({"action":a.action,"distinct":a.distinct,"generated":a.generated});
                if let Some(at) = &a.location {
                    row["location"] = json!(at);
                }
                row
            });
            out["coverage"] = rows.collect();
            out["coverage_constraint_pruned"] = json!(c.constraint_pruned);
        }
        if let Some(d) = &self.dump {
            out[dump::field(d.format)] = match d.holds {
                DumpReport::Dot { nodes, edges } => {
                    json!({"path":d.path,"nodes":nodes,"edges":edges})
                }
                DumpReport::States { states } => json!({"path":d.path,"states":states}),
            };
        }
        if !self.traces.is_empty() {
            let files = self.traces.iter().map(|t| {
                let format = match t.format {
                    TraceFormat::Json => "json",
                    TraceFormat::Tla { .. } => "tla",
                };
                json!({"format":format,"path":t.path})
            });
            out["trace_dumps"] = files.collect();
        }
    }

    pub(super) fn text(&self) {
        if let Some(c) = self.coverage {
            coverage(c);
        }
        if let Some(d) = &self.dump {
            let path = d.path.display();
            match d.holds {
                DumpReport::Dot { nodes, edges } => println!(
                    "Wrote the state graph ({nodes} states, {edges} transitions) to {path}."
                ),
                DumpReport::States { states } => println!("Wrote {states} states to {path}."),
            }
        }
        for t in self.traces {
            println!("Wrote the counterexample to {}.", t.path);
        }
    }
}

/// The table as TLC prints it, `<Action location>: distinct:generated`, with the actions that
/// generated no state flagged
fn coverage(c: &CoverageReport) {
    // a pruned successor is in no action's count, so an action at 0 may have fired
    let (flag, none) = if c.constraint_pruned == 0 {
        ("never generated a state", "generated no states")
    } else {
        (
            "generated no state the CONSTRAINT kept",
            "generated no states the CONSTRAINT kept",
        )
    };
    println!("Coverage (distinct states found:states generated, per action):");
    let mut zero = Vec::new();
    for a in &c.actions {
        let row = format!("  <{}>: {}:{}", a.placed(), a.distinct, a.generated);
        if a.generated == 0 {
            println!("{row}  <- {flag}");
            zero.push(a.name.as_str());
        } else {
            println!("{row}");
        }
    }
    if !zero.is_empty() {
        let what = if zero.len() == 1 {
            "1 action"
        } else {
            "these actions"
        };
        println!(
            "Warning: {what} {none} (zero coverage): {}.",
            zero.join(", ")
        );
    }
    if c.constraint_pruned > 0 {
        println!(
            "{} generated successors the CONSTRAINT pruned are not in any action's count (TLC counts them under the action that generated them).",
            c.constraint_pruned
        );
    }
}
