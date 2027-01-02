//! The state dump, counterexample files, coverage and trace form a check is asked for

use std::path::{Path, PathBuf};

use clap::Args;
use warpspec_host::GraphReader;
use warpspec_interp::{CommandCheck, DumpFormat, TraceDump, TraceFormat};

use super::module_path;

/// `warpspec check`'s options for them
#[derive(Args, Default)]
pub(crate) struct DumpArgs {
    /// Write the explored state graph to PATH in Graphviz DOT format
    #[arg(long, value_name = "PATH", conflicts_with_all = ["compact", "continue_search", "dfid", "simulate", "checkpoint", "recover", "slots"])]
    dump_dot: Option<PathBuf>,
    /// Write all distinct states to PATH in TLC dump format
    #[arg(long, value_name = "PATH", conflicts_with_all = ["dump_dot", "compact", "continue_search", "dfid", "simulate", "checkpoint", "recover", "slots"])]
    dump_states: Option<PathBuf>,
    /// Report generated and distinct state counts per action
    #[arg(long, conflicts_with_all = ["compact", "continue_search", "dfid", "simulate", "checkpoint", "recover", "slots"])]
    coverage: bool,
    /// Show only changed variables after the first state in traces
    #[arg(long)]
    diff_trace: bool,
    /// Write the counterexample trace to PATH as JSON
    #[arg(long, value_name = "PATH", conflicts_with_all = ["continue_search", "dfid"])]
    dump_trace_json: Option<PathBuf>,
    /// Write the counterexample trace to PATH as a TLA+ module
    #[arg(long, value_name = "PATH", value_parser = module_path, conflicts_with_all = ["continue_search", "dfid"])]
    dump_trace_tla: Option<PathBuf>,
}

/// The file a search's states go to
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct StateDump {
    pub path: PathBuf,
    pub format: DumpFormat,
}

/// What a check writes, evaluates and reports beside its verdict
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Dumps {
    pub state: Option<StateDump>,
    /// The counterexample files and `-postCondition`s, in the order TLC checks them
    pub command: Vec<CommandCheck>,
    pub coverage: bool,
    /// Print each state after the first with only the variables that changed
    pub diff_trace: bool,
}

impl Dumps {
    /// The option that needs the whole labeled state graph, which only a CPU search gives
    pub fn graph_flag(&self) -> Option<&'static str> {
        match &self.state {
            Some(StateDump {
                format: DumpFormat::Dot { .. },
                ..
            }) => Some("--dump-dot"),
            Some(_) => Some("--dump-states"),
            None => self.coverage.then_some("--coverage"),
        }
    }

    /// What reads the whole state graph of the search
    pub fn graph_reader(&self) -> Option<GraphReader> {
        match (self.coverage, &self.state) {
            (true, _) => Some(GraphReader::Coverage),
            (false, Some(_)) => Some(GraphReader::Dump),
            (false, None) => None,
        }
    }

    /// The counterexample files, in the order TLC writes them
    pub fn traces(&self) -> impl Iterator<Item = &TraceDump> {
        self.command.iter().filter_map(CommandCheck::trace_dump)
    }

    /// Writes no counterexample file
    pub fn drop_traces(&mut self) {
        self.command.retain(|c| c.trace_dump().is_none());
    }

    /// The option a search that prints its own traces does not take
    pub fn trace_flag(&self) -> Option<&'static str> {
        match self.traces().next().map(|t| &t.format) {
            Some(TraceFormat::Json) => Some("--dump-trace-json"),
            Some(TraceFormat::Tla { .. }) => Some("--dump-trace-tla"),
            None => self.diff_trace.then_some("--diff-trace"),
        }
    }

    /// Refuses two of these files at one path, which the last writer would overwrite
    pub fn distinct(self) -> Result<Self, String> {
        let resolved = |p: &Path| std::path::absolute(p).unwrap_or_else(|_| p.to_path_buf());
        let mut files: Vec<(PathBuf, String)> = Vec::new();
        for t in self.traces() {
            let what = match t.format {
                TraceFormat::Json => "the json counterexample",
                TraceFormat::Tla { .. } => "the tla counterexample",
            };
            // TLC writes one format's file once for each place it is named
            let file = (resolved(Path::new(&t.path)), what.to_owned());
            if !files.contains(&file) {
                files.push(file);
            }
        }
        if let Some(d) = &self.state {
            files.push((resolved(&d.path), "the state dump".into()));
        }
        for (i, (path, what)) in files.iter().enumerate() {
            if let Some((_, other)) = files[i + 1..].iter().find(|(p, _)| p == path) {
                return Err(format!(
                    "{what} and {other} would both be written to {}",
                    path.display()
                ));
            }
        }
        Ok(self)
    }
}

impl TryFrom<DumpArgs> for Dumps {
    type Error = String;

    fn try_from(a: DumpArgs) -> Result<Self, String> {
        let text = |p: PathBuf| {
            p.into_os_string()
                .into_string()
                .map_err(|p| format!("the counterexample path {p:?} is not UTF-8"))
        };
        let dot = DumpFormat::Dot {
            labels: true,
            colorize: false,
        };
        let state = match (a.dump_dot, a.dump_states) {
            (Some(path), _) => Some(StateDump { path, format: dot }),
            (None, Some(path)) => Some(StateDump {
                path,
                format: DumpFormat::States,
            }),
            (None, None) => None,
        };
        let mut traces = Vec::new();
        if let Some(path) = a.dump_trace_json {
            traces.push(TraceDump {
                format: TraceFormat::Json,
                path: text(path)?,
                announce: false,
            });
        }
        if let Some(path) = a.dump_trace_tla {
            let module = path.file_stem().unwrap_or_default().to_string_lossy();
            traces.push(TraceDump {
                format: TraceFormat::Tla {
                    module: module.into_owned(),
                },
                path: text(path)?,
                announce: false,
            });
        }
        Self {
            state,
            command: traces.into_iter().map(CommandCheck::TraceDump).collect(),
            coverage: a.coverage,
            diff_trace: a.diff_trace,
        }
        .distinct()
    }
}
