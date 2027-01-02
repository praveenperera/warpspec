//! The state dump, counterexample files, coverage and trace form a check is asked for

use std::path::PathBuf;

use clap::Args;
use warpspec_interp::{CommandCheck, DumpFormat, OutputPath, TraceDump, TraceFormat};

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

    /// The files these write, each with the option of `command` that names it
    pub fn outputs(&self, command: Command) -> Vec<(String, OutputPath)> {
        let trace = |t: &TraceDump| {
            let option = match (command, &t.format) {
                (Command::Check, TraceFormat::Json) => "--dump-trace-json",
                (Command::Check, TraceFormat::Tla { .. }) => "--dump-trace-tla",
                (Command::Tlc, TraceFormat::Json) => "-dumpTrace json",
                (Command::Tlc, TraceFormat::Tla { .. }) => "-dumpTrace tla",
            };
            (option.to_owned(), OutputPath::File(PathBuf::from(&t.path)))
        };
        let state = |d: &StateDump| {
            let option = match (command, d.format) {
                (Command::Check, DumpFormat::Dot { .. }) => "--dump-dot",
                (Command::Check, DumpFormat::States) => "--dump-states",
                (Command::Tlc, DumpFormat::Dot { .. } | DumpFormat::States) => "-dump",
            };
            (option.to_owned(), OutputPath::File(d.path.clone()))
        };
        let traces = self.traces().map(trace);
        traces.chain(self.state.as_ref().map(state)).collect()
    }
}

/// The command whose options name the files
#[derive(Clone, Copy)]
pub(crate) enum Command {
    Check,
    Tlc,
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
        Ok(Self {
            state,
            command: traces.into_iter().map(CommandCheck::TraceDump).collect(),
            coverage: a.coverage,
            diff_trace: a.diff_trace,
        })
    }
}
