//! Diagnostics and `--continue` tracking for tier-0 (`warpspec-interp`):
//! per-action coverage (`--coverage`), state/graph dumps (`--dump-dot`, `--dump-states`),
//! and collecting all failure kinds (`--continue`).

use std::collections::HashMap;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};

use crate::capability::Authority;
use crate::check::{CheckError, InitTotals, Trace};
use crate::error::{Fault, R};
use crate::finalize::Transcript;
use crate::host::OutputPermit;
use crate::load::Program;
use crate::render::show_state;
use crate::value::{Budget, Value};
use warpspec_tlc_value::tlc_ext::ValueFp64;

/// How `--dump-dot` / `--dump-states` writes explored states.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DumpFormat {
    /// Graphviz DOT (`-dump dot[,actionlabels][,colorize]`).
    Dot { labels: bool, colorize: bool },
    /// TLC's plain list of states (`State n:\n...`).
    States,
}

/// Request to write explored states to `path` in `format`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DumpOption {
    pub path: PathBuf,
    pub format: DumpFormat,
}

/// Summary of the dump written by a tier-0 search.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DumpReport {
    Dot {
        path: PathBuf,
        nodes: u64,
        edges: u64,
    },
    States {
        path: PathBuf,
        states: u64,
    },
}

/// One row of a `--coverage` table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActionCoverage {
    pub action: String,
    pub distinct: u64,
    pub generated: u64,
}

/// Per-action coverage reported by a tier-0 search.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoverageReport {
    pub actions: Vec<ActionCoverage>,
    pub constraint_pruned: u64,
}

/// Tracks `--coverage` counts during tier-0 BFS.
pub(crate) struct CoverageTracker {
    init: (u64, u64),
    actions: Vec<(String, u64, u64)>,
    index: HashMap<String, usize>,
    pruned: u64,
}

impl CoverageTracker {
    pub(crate) fn new(action_names: &[String]) -> Self {
        let mut actions = Vec::new();
        let mut index = HashMap::new();
        for name in action_names {
            let base = base_action(name);
            if !index.contains_key(base) {
                index.insert(base.to_string(), actions.len());
                actions.push((base.to_string(), 0, 0));
            }
        }
        Self {
            init: (0, 0),
            actions,
            index,
            pruned: 0,
        }
    }

    pub(crate) fn init(&mut self, generated: u64, distinct: u64) {
        self.init.0 += generated;
        self.init.1 += distinct;
    }

    pub(crate) fn step(&mut self, action: &str, new: bool) {
        let base = base_action(action);
        let idx = match self.index.get(base) {
            Some(&i) => i,
            None => {
                let i = self.actions.len();
                self.index.insert(base.to_string(), i);
                self.actions.push((base.to_string(), 0, 0));
                i
            }
        };
        self.actions[idx].1 += 1;
        self.actions[idx].2 += u64::from(new);
    }

    pub(crate) fn pruned(&mut self) {
        self.pruned += 1;
    }

    pub(crate) fn finish(self) -> CoverageReport {
        let mut rows = Vec::with_capacity(self.actions.len() + 1);
        rows.push(ActionCoverage {
            action: "Init".to_string(),
            generated: self.init.0,
            distinct: self.init.1,
        });
        for (action, generated, distinct) in self.actions {
            rows.push(ActionCoverage {
                action,
                distinct,
                generated,
            });
        }
        CoverageReport {
            actions: rows,
            constraint_pruned: self.pruned,
        }
    }
}

fn base_action(name: &str) -> &str {
    name.split_once('(').map_or(name, |(b, _)| b)
}

/// Computes a 64-bit TLC-style fingerprint for a state (used as DOT node IDs).
pub(crate) fn state_fp(prog: &Program, state: &[Value], budget: Budget<'_>) -> R<i64> {
    let fp64 = ValueFp64::new(usize::from(prog.fp.unwrap_or(0)))?;
    let mut h: u64 = 0x9e37_79b9_7f4a_7c15;
    for (name, val) in prog.hir.vars.iter().zip(state.iter()) {
        let vfp = match fp64.fingerprint(val, budget) {
            Ok(x) => x as u64,
            Err(_) => {
                // Fall back to deterministic FNV-1a over TLA+ text when a lazy value
                // has no FP64 implementation, so DOT dumping never fails on valid states.
                let mut s = String::new();
                val.write_tla(&mut s);
                fnv1a(s.as_bytes())
            }
        };
        h ^= fnv1a(name.as_bytes()).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        h = h.rotate_left(27) ^ vfp.wrapping_mul(0x94d0_49bb_1331_11eb);
        h = h.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
    Ok(h as i64)
}

fn fnv1a(bytes: &[u8]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// Escapes `text` for a Graphviz DOT string, matching TLC's escaping.
fn escape_dot(text: &str, out: &mut String) {
    for c in text.trim().chars() {
        match c {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            c => out.push(c),
        }
    }
}

/// Java `HashMap` bucket index matching TLC's `DotStateWriter` color assignment.
fn java_bucket(key: &str, len: usize) -> u32 {
    let mut buckets = 16usize;
    while len * 4 > buckets * 3 {
        buckets *= 2;
    }
    let h = key
        .encode_utf16()
        .fold(0u32, |h, c| h.wrapping_mul(31).wrapping_add(u32::from(c)));
    (h ^ (h >> 16)) & (buckets as u32 - 1)
}

/// Writes explored states to a file in TLC's `-dump` or `-dump dot` format.
pub(crate) struct DumpWriter {
    out: BufWriter<File>,
    path: PathBuf,
    format: DumpFormat,
    nodes: u64,
    edges: u64,
    colors: HashMap<String, u32>,
    rank: Vec<i64>,
    init_level: bool,
    stopped: bool,
}

impl DumpWriter {
    /// Creates the dump `opt` names, with the live gate owner's permit for it
    pub(crate) fn create(opt: &DumpOption, permit: OutputPermit<'_>) -> R<Self> {
        let file = permit.create().map_err(|e| {
            Fault::Internal(format!("create dump file {}: {e}", opt.path.display()))
        })?;
        let mut w = Self {
            out: BufWriter::with_capacity(1 << 16, file),
            path: opt.path.clone(),
            format: opt.format,
            nodes: 0,
            edges: 0,
            colors: HashMap::new(),
            rank: Vec::new(),
            init_level: false,
            stopped: false,
        };
        if let DumpFormat::Dot { colorize, .. } = opt.format {
            w.write_bytes(b"strict digraph DiskGraph {\nnode [shape=box,style=rounded]\n")?;
            if colorize {
                w.write_bytes(b"edge [colorscheme=\"paired12\"]\n")?;
            }
            w.write_bytes(b"nodesep=0.35;\nsubgraph cluster_graph {\ncolor=\"white\";\n")?;
        }
        Ok(w)
    }

    fn write_bytes(&mut self, b: &[u8]) -> R<()> {
        self.out
            .write_all(b)
            .map_err(|e| Fault::Internal(format!("write dump {}: {e}", self.path.display())))
    }

    fn write_fmt(&mut self, args: std::fmt::Arguments<'_>) -> R<()> {
        self.out
            .write_fmt(args)
            .map_err(|e| Fault::Internal(format!("write dump {}: {e}", self.path.display())))
    }

    pub(crate) fn stop(&mut self) {
        self.stopped = true;
    }

    pub(crate) fn init(&mut self, prog: &Program, fp: i64, state: &[Value]) -> R<()> {
        if self.stopped {
            return Ok(());
        }
        self.nodes += 1;
        let (shown, _, _) = show_state(prog, state.iter().map(Some))?;
        match self.format {
            DumpFormat::States => {
                let n = self.nodes;
                self.write_fmt(format_args!("State {n}:\n{shown}\n\n"))?;
            }
            DumpFormat::Dot { .. } => {
                let mut esc = String::new();
                escape_dot(&shown, &mut esc);
                self.write_fmt(format_args!("{fp} [label=\"{esc}\",style = filled]\n"))?;
                self.rank.push(fp);
                self.init_level = true;
            }
        }
        Ok(())
    }

    pub(crate) fn node(&mut self, prog: &Program, fp: i64, state: &[Value]) -> R<()> {
        if self.stopped {
            return Ok(());
        }
        self.nodes += 1;
        let (shown, _, _) = show_state(prog, state.iter().map(Some))?;
        match self.format {
            DumpFormat::States => {
                let n = self.nodes;
                self.write_fmt(format_args!("State {n}:\n{shown}\n\n"))?;
            }
            DumpFormat::Dot { .. } => {
                let mut esc = String::new();
                escape_dot(&shown, &mut esc);
                self.write_fmt(format_args!("{fp} [label=\"{esc}\"]\n"))?;
            }
        }
        Ok(())
    }

    pub(crate) fn edge(&mut self, from: i64, to: i64, action: &str) -> R<()> {
        if self.stopped {
            return Ok(());
        }
        let DumpFormat::Dot { labels, colorize } = self.format else {
            return Ok(());
        };
        if !self.init_level && self.rank.last() != Some(&from) {
            self.rank.push(from);
        }
        self.edges += 1;
        let base = base_action(action);
        let label = if labels { base } else { "" };
        let mut esc = String::new();
        escape_dot(label, &mut esc);
        if colorize {
            let next_color = (self.colors.len() as u32) + 2;
            let color = *self.colors.entry(base.to_string()).or_insert(next_color);
            self.write_fmt(format_args!(
                "{from} -> {to} [label=\"{esc}\",color=\"{color}\",fontcolor=\"{color}\"];\n"
            ))?;
        } else {
            self.write_fmt(format_args!("{from} -> {to} [label=\"{esc}\"];\n"))?;
        }
        Ok(())
    }

    pub(crate) fn rank_group(&mut self) -> R<()> {
        let DumpFormat::Dot { .. } = self.format else {
            return Ok(());
        };
        if self.rank.is_empty() {
            self.init_level = false;
            return Ok(());
        }
        self.write_bytes(b"{rank = same;")?;
        for id in std::mem::take(&mut self.rank) {
            self.write_fmt(format_args!(" {id};"))?;
        }
        self.write_bytes(b"}\n")?;
        self.init_level = false;
        Ok(())
    }

    pub(crate) fn finish(mut self) -> R<DumpReport> {
        if let DumpFormat::Dot { colorize, .. } = self.format {
            self.rank_group()?;
            self.write_bytes(b"}\n")?;
            if colorize && !self.colors.is_empty() {
                let mut entries: Vec<(String, u32)> = self.colors.drain().collect();
                let len = entries.len();
                entries.sort_by_key(|(k, _)| java_bucket(k, len));
                self.write_bytes(b"subgraph cluster_legend {\n")?;
                for (name, color) in entries {
                    let mut esc = String::new();
                    escape_dot(&name, &mut esc);
                    self.write_fmt(format_args!(
                        "\"{esc}\" [color=\"{color}\",fontcolor=\"{color}\"];\n"
                    ))?;
                }
                self.write_bytes(b"}\n")?;
            }
            self.write_bytes(b"}\n")?;
        }
        self.out
            .flush()
            .map_err(|e| Fault::Internal(format!("flush dump {}: {e}", self.path.display())))?;
        Ok(match self.format {
            DumpFormat::Dot { .. } => DumpReport::Dot {
                path: self.path,
                nodes: self.nodes,
                edges: self.edges,
            },
            DumpFormat::States => DumpReport::States {
                path: self.path,
                states: self.nodes,
            },
        })
    }
}

/// Writes an empty dump when a search stops before admitting any state.
pub(crate) fn empty_dump(opt: &DumpOption, permit: OutputPermit<'_>) -> R<DumpReport> {
    DumpWriter::create(opt, permit)?.finish()
}

/// The dump `opt` names, created with the permit `authority` grants for it: a run that may
/// not create host files stops instead, even where the dump would hold no state
pub(crate) fn dump_writer(opt: &DumpOption, authority: &Authority<'_>) -> R<DumpWriter> {
    let permit = authority
        .output_file(&opt.path)
        .map_err(Fault::unsupported)?;
    DumpWriter::create(opt, permit)
}

/// Kind of failure recorded by `--continue` on tier 0.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ContinueKind {
    Invariant(String),
    InvariantError {
        name: String,
        at: ContinueRaise,
        message: CheckError,
    },
    InitError {
        message: CheckError,
        totals: InitTotals,
    },
    InitIncomplete {
        message: String,
    },
    NextError {
        message: CheckError,
        action: Option<String>,
        cause: crate::check::NextCause,
    },
    Deadlock,
}

/// The search boundary and the trace walks printed at one continued failure
#[derive(Clone, Debug, PartialEq)]
pub struct ContinueDisplay {
    /// Number of prints before recovery began
    pub before: usize,
    /// The first trace, including the prints between its rows
    pub first: Transcript,
    /// The trace TLC recovered under a second error header
    pub repeated: Option<Transcript>,
}

/// One kind of failure collected during a `--continue` search on tier 0.
#[derive(Clone, Debug, PartialEq)]
pub struct ContinueFailure {
    pub kind: ContinueKind,
    /// Search prints before this violation and the events during its recovery
    pub display: Option<ContinueDisplay>,
    /// Violations printed only during the diagnostic pass after this stop
    pub diagnostics: Vec<(String, Trace)>,
    pub states: u64,
    pub depth: u64,
    pub trace: Option<Trace>,
    /// `(expanded_level, parent_pos, successor_seq)` of the first state failing this way.
    pub first: (u64, u64, u64),
    /// Strictly increasing chronological event index for ordering nonfatal vs fatal events.
    pub first_seq: u64,
    /// TLC's closing totals when this failure is the first fatal stop (deadlock / error)
    /// where TLC's `-continue` stops.
    pub stop_totals: Option<crate::check::Stats>,
}

impl ContinueFailure {
    /// Whether TLC reports this failure before the initial counts
    pub fn initial(&self) -> bool {
        match self.kind {
            ContinueKind::Invariant(_) => self.depth == 1,
            ContinueKind::InvariantError { at, .. } => matches!(at, ContinueRaise::Initial(_)),
            ContinueKind::InitError { .. } | ContinueKind::InitIncomplete { .. } => true,
            ContinueKind::NextError { .. } | ContinueKind::Deadlock => false,
        }
    }
}

/// The site of a continued invariant error determines its closing totals and exit
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ContinueRaise {
    /// The diagnostic pass over Init determines the generated count
    Initial(InitTotals),
    /// The worker records the error again before replaying the expansion
    Kept {
        own: warpspec_abi::RaisedKind,
        replay: crate::check::Replay,
    },
    /// A pruned successor stops with the error's own class
    Pruned(warpspec_abi::RaisedKind),
}

/// Collects all distinct failure kinds during `--continue` BFS.
#[derive(Default)]
pub(crate) struct ContinueTracker {
    every_occurrence: bool,
    entries: Vec<ContinueFailure>,
    index: HashMap<String, usize>,
    diagnostics: Vec<(String, Trace)>,
    has_fatal_stop: bool,
    seq: u64,
}

impl ContinueTracker {
    pub(crate) fn new(policy: warpspec_abi::check_order::ContinueExitPolicy) -> Self {
        Self {
            every_occurrence: policy == warpspec_abi::check_order::ContinueExitPolicy::TlcLastRaise,
            ..Self::default()
        }
    }

    pub(crate) fn record(
        &mut self,
        kind: ContinueKind,
        depth: u64,
        first: (u64, u64, u64),
        stop_totals: Option<crate::check::Stats>,
        trace: Option<Trace>,
        display: Option<ContinueDisplay>,
    ) {
        self.seq += 1;
        let seq = self.seq;
        if !self.every_occurrence
            && let ContinueKind::Invariant(name) = &kind
            && let Some(&idx) = self.index.get(name)
        {
            self.entries[idx].states += 1;
            if depth < self.entries[idx].depth {
                self.entries[idx].depth = depth;
            }
        } else {
            let stop_totals = if !self.has_fatal_stop && stop_totals.is_some() {
                self.has_fatal_stop = true;
                stop_totals
            } else {
                None
            };
            let idx = self.entries.len();
            if !self.every_occurrence
                && let ContinueKind::Invariant(name) = &kind
            {
                self.index.insert(name.clone(), idx);
            }
            self.entries.push(ContinueFailure {
                display,
                diagnostics: std::mem::take(&mut self.diagnostics),
                kind,
                states: 1,
                depth,
                trace: trace.map(|mut trace| {
                    // the TLC stream renders structured rows, never the native text copy
                    if self.every_occurrence {
                        trace.text = String::new();
                    }
                    trace
                }),
                first,
                first_seq: seq,
                stop_totals,
            });
        }
    }

    pub(crate) fn shows_diagnostics(&self) -> bool {
        self.every_occurrence
    }

    pub(crate) fn diagnostic(&mut self, name: String, trace: Trace) {
        if self.every_occurrence {
            self.diagnostics.push((name, trace));
        }
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(crate) fn finish(self) -> Vec<ContinueFailure> {
        self.entries
    }
}

/// Include actions that never produce a successor
pub(crate) fn next_action_names(m: &crate::eval::Machine<'_>) -> Vec<String> {
    m.actions
        .get()
        .expect("actions split at startup")
        .iter()
        .map(|a| a.act.name.to_string())
        .collect()
}

/// Hold one completed behavior until the whole report is ready to publish
pub(crate) fn sim_behavior_file(
    prefix: &Path,
    worker: u64,
    local_id: u64,
    prog: &Program,
    states: &[(Vec<Value>, Option<String>)],
) -> R<crate::HeldWrite> {
    let mut os = prefix.as_os_str().to_os_string();
    os.push(format!("_{worker}_{local_id}"));
    let path = PathBuf::from(os);
    let mod_name = path
        .file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| format!("sim_{worker}_{local_id}"));
    let mut out = String::new();
    out.push_str(&format!(
        "---------------- MODULE {mod_name} -----------------\n"
    ));
    let mut idx = 0usize;
    let mut prev: Option<&[Value]> = None;
    for (st, action) in states {
        if prev.is_some_and(|p| p == st.as_slice()) {
            continue;
        }
        prev = Some(st.as_slice());
        idx += 1;
        let act = action.as_deref().unwrap_or("Initial predicate");
        out.push_str(&format!("\\* <{act}>\n"));
        out.push_str(&format!("STATE_{idx} == \n"));
        let (shown, _, _) = show_state(prog, st.iter().map(Some))?;
        out.push_str(&shown);
        out.push_str("\n\n\n");
    }
    out.push_str("=================================================\n");
    Ok(crate::HeldWrite {
        path,
        data: out.into_bytes(),
        append: false,
        create_parents: true,
    })
}
