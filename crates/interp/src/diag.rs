//! Diagnostics and `--continue` tracking for tier-0 (`warpspec-interp`):
//! per-action coverage (`--coverage`), state/graph dumps (`--dump-dot`, `--dump-states`),
//! and collecting all failure kinds (`--continue`).
//!
//! One [`Graph`] writes both for every engine: the interpreter's search feeds it each step as
//! it meets it, and a compiled search's log of its steps is read into it once the search ends,
//! so the labels, the order and the counts come from the same place

use std::collections::HashMap;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::ops::Range;
use std::path::{Path, PathBuf};

use warpspec_abi::fp::{FpWidth, StateKey};
use warpspec_abi::wire::graph::{Entry, GraphDetail, GraphLog, GraphTotals, InvalidGraph, Unread};

use crate::action::split::Planned;
use crate::action::{Act, Called};
use crate::capability::Authority;
use crate::check::PrintAt;
use crate::check::{CheckError, InitTotals, Trace};
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::execution::{NodeLabel, RunningCounts};
use crate::finalize::{AliasedTrace, Transcript, node_label};
use crate::host::OutputPermit;
use crate::live::{NumberedWalk, Plan, RowEnd};
use crate::load::Program;
use crate::memory::BudgetedDeque;
use crate::regenerated::{ActionRows, Regenerated, Rewritten, RewrittenTo};
use crate::render::{push_state, show_state};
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

impl DumpFormat {
    /// What the dump needs to know of a compiled search
    pub fn detail(self) -> GraphDetail {
        match self {
            Self::States => GraphDetail::States,
            Self::Dot { .. } => GraphDetail::Edges,
        }
    }
}

impl DumpFormat {
    fn header(self) -> &'static str {
        match self {
            DumpFormat::States => "",
            DumpFormat::Dot { colorize: true, .. } => {
                "strict digraph DiskGraph {\nnode [shape=box,style=rounded]\nedge [colorscheme=\"paired12\"]\nnodesep=0.35;\nsubgraph cluster_graph {\ncolor=\"white\";\n"
            }
            DumpFormat::Dot { .. } => {
                "strict digraph DiskGraph {\nnode [shape=box,style=rounded]\nnodesep=0.35;\nsubgraph cluster_graph {\ncolor=\"white\";\n"
            }
        }
    }

    /// The dump of a check that ended before its search met a state
    pub fn empty(self) -> String {
        match self {
            DumpFormat::States => String::new(),
            DumpFormat::Dot { .. } => format!("{}}}\n}}\n", self.header()),
        }
    }
}

/// Request to write explored states to `path` in `format`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DumpOption {
    pub path: PathBuf,
    /// The file the dump is for, which errors name where `path` only stages it
    pub shown: PathBuf,
    pub format: DumpFormat,
    /// The width of the keys the run tells states apart by, which names a graph's nodes
    pub width: FpWidth,
}

/// Which of TLC's `-dumpTrace` formats a counterexample file has
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TraceFormat {
    Json,
    /// A TLA+ module of this name
    Tla {
        module: String,
    },
}

/// A counterexample file to write, which TLC writes as a POSTCONDITION of its own
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceDump {
    pub format: TraceFormat,
    /// As given, relative to the working directory as in TLC
    pub path: String,
    /// Print TLC's `CounterExample written: PATH` once it is
    pub announce: bool,
}

/// A check the command line adds to those TLC makes once its search ended, which come before
/// the cfg's in the order the command gives them
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CommandCheck {
    /// `-dumpTrace`: writes a counterexample file
    TraceDump(TraceDump),
    /// `-postCondition MODULE!OPERATOR`: evaluates an operator of a module the spec need not
    /// extend
    Postcondition { module: String, operator: String },
}

impl CommandCheck {
    /// The counterexample file it writes
    pub fn trace_dump(&self) -> Option<&TraceDump> {
        match self {
            CommandCheck::TraceDump(dump) => Some(dump),
            CommandCheck::Postcondition { .. } => None,
        }
    }
}

/// What a search's dump holds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DumpReport {
    Dot { nodes: u64, edges: u64 },
    States { states: u64 },
}

/// One row of a `--coverage` table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ActionCoverage {
    /// `Init`, or the action's name
    pub action: String,
    /// The name TLC gives the row: the cfg's initial predicate for Init's
    pub name: String,
    /// Where the spec writes that definition, when its text shows it
    pub location: Option<String>,
    /// The distinct states an action found. For Init, every state it gave, one met before or
    /// pruned by a CONSTRAINT included
    pub distinct: u64,
    /// The states an action generated. For Init, `distinct` with the candidates it rejected once
    /// every variable had its value
    pub generated: u64,
}

impl ActionCoverage {
    /// The row's definition as TLC names it, with where it is written when that is known
    pub fn placed(&self) -> String {
        match &self.location {
            Some(at) => format!("{} {at}", self.name),
            None => self.name.clone(),
        }
    }
}

/// Per-action coverage reported by a tier-0 search.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CoverageReport {
    /// Init's row, then each action's by where the spec writes it, the root module's first
    pub actions: Vec<ActionCoverage>,
    /// How many of the generated successors the constraints pruned
    pub constraint_pruned: u64,
}

impl CoverageReport {
    /// Adds the states TLC generates again outside its search
    pub(crate) fn add(&mut self, again: &Regenerated) {
        let (init, rejected) = (again.init(), again.rejected());
        let again = again.take_actions();
        for (i, row) in self.actions.iter_mut().enumerate() {
            if i == 0 {
                row.distinct = row.distinct.saturating_add(init);
                row.generated = row.distinct.saturating_add(rejected);
            } else if let Some(more) = again.get(row.action.as_str()) {
                row.generated = row.generated.saturating_add(more.generated);
                row.distinct = row.distinct.saturating_add(more.distinct);
            }
        }
    }
}

/// Tracks `--coverage` counts during tier-0 BFS.
struct CoverageTracker {
    /// How many states Init gave, where it ended
    init: Option<u64>,
    /// Each action's name with the states it generated and those that were new
    actions: Vec<(String, u64, u64)>,
    /// What each state's own expansion generated, where TLC may expand it again
    by_state: Option<ActionRows>,
    /// TLC's walk over the states by number, where the run makes none of its own
    walk: Option<NumberedWalk>,
    index: HashMap<String, usize>,
    pruned: u64,
}

impl CoverageTracker {
    /// Every action Next splits into, those never taken included
    fn new<'n>(
        names: impl Iterator<Item = &'n str>,
        follows: LiveSteps,
        walk: Option<NumberedWalk>,
    ) -> Self {
        let mut tracker = Self {
            init: None,
            by_state: (follows == LiveSteps::Revisit).then(ActionRows::default),
            walk,
            actions: Vec::new(),
            index: HashMap::new(),
            pruned: 0,
        };
        names.for_each(|name| {
            tracker.row(name);
        });
        tracker
    }

    fn row(&mut self, name: &str) -> &mut (String, u64, u64) {
        let i = match self.index.get(name) {
            Some(&i) => i,
            None => {
                let i = self.actions.len();
                self.index.insert(name.to_owned(), i);
                self.actions.push((name.to_owned(), 0, 0));
                i
            }
        };
        &mut self.actions[i]
    }

    fn step(&mut self, action: &str, to: Target) {
        let row = self.row(action);
        row.1 += 1;
        row.2 += u64::from(to == Target::New);
        self.pruned += u64::from(to == Target::Pruned);
    }

    /// `init` is how many states Init gave, for a search it stopped
    fn finish(self, prog: &Program, init: u64) -> CoverageReport {
        let site = |name: &str| prog.sites.as_ref()?.action(name);
        let given = self.init.unwrap_or(init);
        let init = prog.sites.as_ref().and_then(|s| s.init.as_deref());
        let name = init.unwrap_or("Init");
        let mut rows = vec![ActionCoverage {
            action: "Init".into(),
            name: name.into(),
            location: site(name).map(|s| s.head.location()),
            generated: given,
            distinct: given,
        }];
        let mut actions: Vec<_> = self
            .actions
            .into_iter()
            .map(|(name, generated, distinct)| {
                let site = site(&name);
                // what the spec's text does not place comes last, in Next's order
                let at = site.as_ref().map_or((usize::MAX, 0, 0), |s| {
                    (s.place, s.head.begin_line, s.head.begin_col)
                });
                let row = ActionCoverage {
                    action: name.clone(),
                    location: site.map(|s| s.head.location()),
                    name,
                    distinct,
                    generated,
                };
                (at, row)
            })
            .collect();
        actions.sort_by_key(|(at, _)| *at);
        rows.extend(actions.into_iter().map(|(_, row)| row));
        CoverageReport {
            actions: rows,
            constraint_pruned: self.pruned,
        }
    }
}

/// What a generated successor counts as
#[derive(Clone, Copy, PartialEq, Eq)]
enum Target {
    New,
    Seen,
    Pruned,
}

/// Where a generated successor went
#[derive(Clone, Copy)]
pub(crate) enum Went<'s> {
    /// A state met for the first time
    New(u32, &'s [Value]),
    /// A state met before, by the one that stands for it
    Seen(u32, &'s [Value]),
    /// The CONSTRAINT or ACTION_CONSTRAINT rejected it
    Pruned,
}

/// A search's state dump and action coverage, fed in the order one-worker TLC meets the
/// states and stopped where it stops
pub(crate) struct Graph {
    cov: Option<CoverageTracker>,
    dump: Option<DumpWriter>,
    /// The node of the state being expanded, once a step names it
    from: Option<Node>,
    /// The steps of that state in a graph, each with its action, none for one pruned
    row: Vec<DrawnStep>,
    /// The nodes of its successors past the one the search stopped at, by their place, where
    /// the search names no state for them
    past: Vec<(u64, Node)>,
    stopped: bool,
    follows: LiveSteps,
    /// What the cfg's ALIAS labels each initial state with ([`Label`]), in the order Init kept
    /// them, where it labels the nodes of a graph
    initial: Vec<Label>,
    /// The level of the states the next steps find, and the counters TLC has there
    level: u64,
    counts: RunningCounts,
}

/// What TLC's liveness step does once the search expanded a state, as the cfg's PROPERTIES ask
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum LiveSteps {
    /// The run checks no temporal property, so it makes none
    None,
    /// It adds the state to its own successors and steps the behavior graph over them
    Stutter,
    /// It also expands states again, to step them from each new node of a tableau
    Revisit,
}

type Node = StateKey;

/// A step a graph draws: the action that takes it, by its index, and where it goes
type DrawnStep = Option<(usize, Node)>;

/// What the cfg's ALIAS gives in place of a node's variables, none where those are its label
type Label = Option<String>;

/// The label of `state`'s node under the cfg's ALIAS, if it has one
fn alias_label(
    m: &Machine<'_>,
    state: &[Value],
    level: u64,
    counts: Option<RunningCounts>,
) -> R<Label> {
    match m.prog.node_alias() {
        Some(alias) => node_label(m, alias, state, NodeLabel { level, counts }),
        None => Ok(None),
    }
}

impl Graph {
    /// What the run asked for, none when it asked for neither. A dump's file is created with
    /// the permit the run's authority grants for it, so a run that may not create host files
    /// stops instead, even where the dump would hold no state
    ///
    /// TLC's liveness step follows each state as `follows` says, and `numbered` are the checks
    /// of a run that makes that step for its coverage alone
    pub(crate) fn new<'p>(
        m: &Machine<'p>,
        follows: LiveSteps,
        numbered: Option<&Plan<'p>>,
    ) -> R<Option<Self>> {
        let prog = m.prog;
        if !prog.coverage && prog.dump.is_none() {
            return Ok(None);
        }
        let actions = m.actions.get().map_or(&[][..], |a| a);
        Ok(Some(Self {
            cov: prog.coverage.then(|| {
                let names = actions.iter().map(|a| &*a.act.name);
                CoverageTracker::new(names, follows, numbered.and_then(NumberedWalk::of))
            }),
            dump: prog
                .dump
                .as_ref()
                .map(|opt| dump_writer(opt, prog, &m.authority))
                .transpose()?,
            from: None,
            row: Vec::new(),
            past: Vec::new(),
            stopped: false,
            follows,
            initial: Vec::new(),
            level: 1,
            counts: RunningCounts {
                generated: 0,
                queue: 0,
                diameter: 1,
            },
        }))
    }

    /// Init kept `state` as the `kept`th one, of the `generated` it gave so far
    pub(crate) fn initial(
        &mut self,
        m: &Machine<'_>,
        state: &[Value],
        generated: u64,
        kept: u64,
    ) -> R<()> {
        if m.prog.node_alias().is_some() {
            let counts = RunningCounts {
                generated,
                // TLC queues the state once its node is written
                queue: kept - 1,
                diameter: 1,
            };
            self.initial.push(alias_label(m, state, 1, Some(counts))?);
        }
        Ok(())
    }

    /// Writes the initial `states` with the labels they have
    fn roots<'s>(&mut self, m: &Machine<'_>, states: impl Iterator<Item = &'s [Value]>) -> R<()> {
        let Some(w) = &mut self.dump else {
            return Ok(());
        };
        let aliased = m.prog.node_alias().is_some();
        let mut labels = std::mem::take(&mut self.initial).into_iter();
        for s in states {
            let label = match labels.next() {
                Some(label) => label,
                None if aliased => {
                    return Err(Fault::Internal("an initial state without its label".into()));
                }
                None => None,
            };
            w.init(m.prog, m.budget(), s, label)?;
        }
        Ok(())
    }

    /// Init generated `generated` states, all of which pass, `states` the distinct ones
    pub(crate) fn init<'s>(
        &mut self,
        m: &Machine<'_>,
        generated: u64,
        states: impl ExactSizeIterator<Item = &'s [Value]>,
    ) -> R<()> {
        if let Some(c) = &mut self.cov {
            c.init = Some(generated);
        }
        self.roots(m, states)
    }

    /// An error stopped Init once it had `generated` as many states, before TLC runs it again,
    /// whose totals the search closes with
    pub(crate) fn init_stopped(&mut self, generated: u64) {
        if let Some(c) = &mut self.cov {
            c.init = Some(generated);
        }
    }

    /// An error stopped the search in Init, which had kept `states`
    pub(crate) fn init_raised<'s>(
        &mut self,
        m: &Machine<'_>,
        states: impl Iterator<Item = &'s [Value]>,
    ) -> R<()> {
        self.roots(m, states)
    }

    /// The next step's state is another one, of `level`, which the search takes off its queue
    /// of `queue` states once it has `generated` as many
    pub(crate) fn expand(
        &mut self,
        m: &Machine<'_>,
        level: u64,
        generated: u64,
        queue: u64,
    ) -> R<()> {
        self.from = None;
        self.row.clear();
        self.level = level + 1;
        self.counts.generated = generated;
        self.counts.queue = queue - 1;
        match self.cov.as_mut().and_then(|c| c.by_state.as_mut()) {
            Some(rows) => rows.begin(m),
            None => Ok(()),
        }
    }

    /// The search is done with `state`, all its successors met or a failure found among them:
    /// TLC's liveness step adds `state` to them, which its list of states shows as a new one
    pub(crate) fn expanded(&mut self, m: &Machine<'_>, state: &[Value]) -> R<()> {
        match &mut self.dump {
            Some(w) if w.format == DumpFormat::States && self.follows != LiveSteps::None => {
                w.state(m.prog, m.budget(), state)
            }
            _ => Ok(()),
        }
    }

    /// Brings TLC's walk over the states by number up to the `found` ones the search has, the
    /// newest at `level` and initial where `root`. It has taken the search's own steps, and
    /// where not `root` the search is done with a whole state
    pub(crate) fn walked<'p, S>(
        &mut self,
        m: &Machine<'p>,
        plan: &Plan<'p>,
        states: &[S],
        state: impl Fn(&S) -> &[Value],
        level: u64,
        root: bool,
    ) -> R<()> {
        let Some(CoverageTracker {
            walk: Some(walk),
            by_state: Some(counts),
            ..
        }) = &mut self.cov
        else {
            return Ok(());
        };
        for new in states.get(walk.found()..).unwrap_or_default() {
            walk.state(m, plan, state(new), level, root)?;
        }
        match root {
            true => Ok(()),
            false => walk.expanded(m, plan, counts, RowEnd::default()),
        }
    }

    /// TLC expands the state the search expanded as its `state`th again, whose successors are
    /// those of its first expansion
    pub(crate) fn again(&self, m: &Machine<'_>, state: u32) {
        if let Some(rows) = self.cov.as_ref().and_then(|c| c.by_state.as_ref()) {
            rows.again(m, state);
        }
    }

    /// `act` generated a successor of `from`, which went `to`
    pub(crate) fn step(
        &mut self,
        m: &Machine<'_>,
        from: &[Value],
        act: &Act,
        to: Went<'_>,
    ) -> R<()> {
        if self.stopped {
            return Ok(());
        }
        self.counts.generated += 1;
        if let Some(c) = &mut self.cov {
            let (to, number) = match to {
                Went::New(id, _) => (Target::New, Some(id)),
                Went::Seen(id, _) => (Target::Seen, Some(id)),
                Went::Pruned => (Target::Pruned, None),
            };
            if let Some(walk) = &mut c.walk {
                walk.step(number);
            }
            c.step(&act.name, to);
            if let Some(rows) = &mut c.by_state {
                rows.step(m, act.split() as u32)?;
            }
        }
        let Some(w) = &mut self.dump else {
            return Ok(());
        };
        let (state, new) = match to {
            Went::New(_, s) => (s, true),
            Went::Seen(_, s) => (s, false),
            // TLC writes nothing of it, not even the rank of `from`
            Went::Pruned => {
                if w.format != DumpFormat::States {
                    self.row.push(None);
                }
                return Ok(());
            }
        };
        if w.format == DumpFormat::States {
            return if new {
                w.state(m.prog, m.budget(), state)
            } else {
                Ok(())
            };
        }
        let from = match self.from {
            Some(id) => id,
            None => *self.from.insert(w.id(m.prog, from, m.budget())?),
        };
        let to = w.id(m.prog, state, m.budget())?;
        let drawn = w.drawn(act);
        w.edge(from, to, &drawn)?;
        self.row.push(Some((act.split() as usize, to)));
        if new {
            let label = alias_label(m, state, self.level, Some(self.counts))?;
            w.node(m.prog, m.budget(), to, state, label)?;
            self.counts.queue += 1;
            self.counts.diameter = self.level;
        }
        Ok(())
    }

    /// The search expanded every state of a level
    pub(crate) fn level(&mut self) -> R<()> {
        match &mut self.dump {
            Some(w) => w.level(),
            None => Ok(()),
        }
    }

    /// The search met the failure it stops at, so what it evaluates again is no step of it
    pub(crate) fn stop(&mut self) {
        self.stopped = true;
    }

    /// The level of the states the last step of a compiled search found
    pub(crate) fn reached(&self) -> u64 {
        self.level
    }

    /// Successor `at` of the state the search stopped at goes to `state`, which it found before
    pub(crate) fn stands(&mut self, m: &Machine<'_>, at: u64, state: &[Value]) -> R<()> {
        if let Some(w) = &self.dump {
            self.past.push((at, w.id(m.prog, state, m.budget())?));
        }
        Ok(())
    }

    /// Writes what the replay of the error the search stopped at writes again
    fn rewrite(&mut self, m: &Machine<'_>) -> R<()> {
        let again = m.output.regenerated.take_written();
        let Some(w) = &mut self.dump else {
            return Ok(());
        };
        let (prog, budget) = (m.prog, m.budget());
        let unnamed = || Fault::Internal("a step written again that names no state".into());
        for again in again.as_slice() {
            let (from, at, act, to) = match again {
                Rewritten::Row => {
                    let actions = m.actions.get().map_or(&[][..], |a| a);
                    for &(action, to) in self.row.iter().flatten() {
                        let drawn = w.drawn(&actions[action].act);
                        w.edge(self.from.ok_or_else(unnamed)?, to, &drawn)?;
                    }
                    continue;
                }
                Rewritten::Step { from, at, act, to } => (from, *at, act, to),
            };
            if w.format == DumpFormat::States {
                if let RewrittenTo::New(state, _) = to {
                    w.state(prog, budget, state)?;
                }
                continue;
            }
            let from = match self.from {
                Some(node) => node,
                None => w.id(prog, from, budget)?,
            };
            let drawn = w.drawn(act);
            let taken = usize::try_from(at).ok().and_then(|at| self.row.get(at));
            let past = self.past.iter().find(|(past, _)| *past == at);
            let named = (taken.copied().flatten().map(|(_, node)| node))
                .or_else(|| past.map(|&(_, node)| node));
            let node = match (named, to) {
                (Some(node), _) => node,
                (_, RewrittenTo::New(state, _) | RewrittenTo::Seen(Some(state))) => {
                    w.id(prog, state, budget)?
                }
                (None, RewrittenTo::Seen(None)) => return Err(unnamed()),
            };
            w.edge(from, node, &drawn)?;
            if let RewrittenTo::New(state, label) = to {
                w.node(prog, budget, node, state, label.clone())?;
            }
        }
        Ok(())
    }

    /// The reports of a search, its dump written out. Where it stopped in Init, that had
    /// generated and found the `init` states
    pub(crate) fn finish(
        mut self,
        m: &Machine<'_>,
        init: u64,
    ) -> R<(Option<CoverageReport>, Option<DumpReport>)> {
        self.rewrite(m)?;
        let dump = self.dump.map(DumpWriter::finish).transpose()?;
        Ok((self.cov.map(|c| c.finish(m.prog, init)), dump))
    }

    /// Feeds the steps a compiled search logged, whose Init generated `initial` states of `words`
    /// words each. `decode` reads a state once, where the dump writes it
    pub(crate) fn replay(
        &mut self,
        m: &Machine<'_>,
        log: &GraphLog,
        words: usize,
        initial: u64,
        decode: impl Fn(&[u64]) -> R<Vec<Value>>,
    ) -> R<GraphTotals> {
        let invalid =
            |InvalidGraph(why)| Fault::Internal(format!("the log of a state graph has {why}"));
        let actions = m
            .actions
            .get()
            .ok_or_else(|| invalid(InvalidGraph("no actions")))?;
        if m.prog.node_alias().is_some() {
            // the ALIAS that labels each node runs as part of the search this log is of
            m.enter_stage(crate::eval::Stage::Search);
        }
        let mut counts = vec![[0u64; 3]; actions.len()];
        let mut steps = self
            .dump
            .as_mut()
            .map(|w| LoggedSteps::new(w, m, actions, self.follows));
        let totals = log
            .read(words, actions.len(), |entry| {
                match entry {
                    Entry::New { action, .. } => counts[action][0] += 1,
                    Entry::Seen { action, .. } => counts[action][1] += 1,
                    Entry::Pruned { action } => counts[action][2] += 1,
                    Entry::Root(_) | Entry::End(_) => {}
                }
                match &mut steps {
                    Some(steps) => steps.write(entry, &decode),
                    None => Ok(()),
                }
            })
            .map_err(|e| match e {
                Unread::Invalid(why) => invalid(why),
                Unread::Reader(fault) => fault,
            })?;
        if let Some(steps) = steps {
            self.level = steps.level + 1;
            self.from = steps.last;
            self.row = steps.drawn_row;
        }
        if let Some(c) = &mut self.cov {
            c.init = Some(initial);
            for ([new, seen, pruned], action) in counts.into_iter().zip(actions) {
                let row = c.row(&action.act.name);
                row.1 += new + seen + pruned;
                row.2 += new;
                c.pruned += pruned;
            }
        }
        Ok(totals)
    }
}

/// What a dump needs of a log, which a search that knows of the dump has recorded
fn logged<T>(part: Option<T>) -> R<T> {
    part.ok_or_else(|| Fault::Internal("the log of a state graph lacks what its dump shows".into()))
}

/// The dump of a compiled search's log
struct LoggedSteps<'a, 'p> {
    w: &'a mut DumpWriter,
    m: &'a Machine<'p>,
    actions: &'a [Planned<'p>],
    /// How each action's edges are drawn, once it has one
    drawn: Vec<Option<String>>,
    /// The node of each state found, in a graph
    nodes: Vec<Node>,
    /// States found, those found before the level being expanded ends, and that level
    found: usize,
    level_end: usize,
    level: u64,
    /// States expanded, and whether the next entry starts another one
    row: usize,
    fresh: bool,
    /// The node of the state expanded last in a graph, and its steps
    last: Option<Node>,
    drawn_row: Vec<DrawnStep>,
    /// The words of the states found and not yet expanded, where each is listed again once the
    /// search is done with it
    waiting: Option<BudgetedDeque<u64>>,
    words: Vec<u64>,
}

impl<'a, 'p> LoggedSteps<'a, 'p> {
    fn new(
        w: &'a mut DumpWriter,
        m: &'a Machine<'p>,
        actions: &'a [Planned<'p>],
        follows: LiveSteps,
    ) -> Self {
        let again = w.format == DumpFormat::States && follows != LiveSteps::None;
        Self {
            waiting: again.then(BudgetedDeque::new),
            words: Vec::new(),
            w,
            m,
            actions,
            drawn: vec![None; actions.len()],
            nodes: Vec::new(),
            found: 0,
            level_end: 0,
            level: 1,
            row: 0,
            fresh: true,
            last: None,
            drawn_row: Vec::new(),
        }
    }

    fn write(&mut self, entry: Entry<'_>, decode: impl Fn(&[u64]) -> R<Vec<Value>>) -> R<()> {
        let m = self.m;
        let w = &mut *self.w;
        let (prog, budget) = (m.prog, m.budget());
        let graph = w.format != DumpFormat::States;
        let found = match entry {
            Entry::Root(words) => Some(words),
            Entry::New { state, .. } => Some(state),
            Entry::Seen { .. } | Entry::Pruned { .. } | Entry::End(_) => None,
        };
        if let (Some(waiting), Some(words)) = (&mut self.waiting, found) {
            let words = logged(words)?;
            self.words.resize(words.len(), 0);
            for &word in words {
                waiting.push_back(word, Some(&m.limits.memory), || {
                    "the states a dump lists again".into()
                })?;
            }
        }
        if let Entry::Root(words) = entry {
            let state = decode(logged(words)?)?;
            let label = alias_label(m, &state, self.level, None)?;
            let node = w.init(prog, budget, &state, label)?;
            self.nodes.extend(node);
            self.found += 1;
            self.level_end = self.found;
            return Ok(());
        }
        if std::mem::take(&mut self.fresh) {
            if graph {
                self.last = self.nodes.get(self.row).copied();
                self.drawn_row.clear();
            }
            if self.row == self.level_end {
                w.level()?;
                self.level_end = self.found;
                self.level += 1;
            }
        }
        match entry {
            Entry::Root(_) => {}
            Entry::New { action, state } => {
                let state = decode(logged(state)?)?;
                self.found += 1;
                if graph {
                    let to = w.id(prog, &state, budget)?;
                    self.edge(action, to)?;
                    self.nodes.push(to);
                    let label = alias_label(m, &state, self.level + 1, None)?;
                    self.w.node(prog, budget, to, &state, label)?;
                } else {
                    w.state(prog, budget, &state)?;
                }
            }
            Entry::Seen { action, discovery } if graph => {
                self.edge(action, self.nodes[logged(discovery)?])?
            }
            // TLC writes nothing of a pruned successor, not even the rank of its predecessor
            Entry::Pruned { .. } if graph => self.drawn_row.push(None),
            Entry::Seen { .. } | Entry::Pruned { .. } => {}
            Entry::End(_) => {
                if let Some(waiting) = &mut self.waiting {
                    for word in &mut self.words {
                        *word = logged(waiting.pop_front())?;
                    }
                    let state = decode(&self.words)?;
                    w.state(prog, budget, &state)?;
                }
                self.row += 1;
                self.fresh = true;
            }
        }
        Ok(())
    }

    fn edge(&mut self, action: usize, to: Node) -> R<()> {
        let drawn = match &mut self.drawn[action] {
            Some(drawn) => drawn,
            none => none.insert(self.w.drawn(&self.actions[action].act)),
        };
        self.w.edge(self.nodes[self.row], to, drawn)?;
        self.drawn_row.push(Some((action, to)));
        Ok(())
    }
}

fn fnv1a(bytes: &[u8]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// A second hash of `bytes`, unrelated to [`fnv1a`]
fn text_hi(bytes: &[u8]) -> u64 {
    let seed = fmix_hi(bytes.len() as u64 ^ 0x6a09_e667_f3bc_c909);
    bytes.chunks(8).fold(seed, |h, chunk| {
        let mut word = [0u8; 8];
        word[..chunk.len()].copy_from_slice(chunk);
        fmix_hi(h ^ u64::from_le_bytes(word))
    })
}

/// MurmurHash3's 64-bit finalizer
fn fmix_hi(mut x: u64) -> u64 {
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
    x ^= x >> 33;
    x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    x ^ (x >> 33)
}

/// Escapes `text` for a Graphviz DOT string, matching TLC's escaping.
fn escape_dot(text: &str, out: &mut String) {
    // Java's `trim`, which keeps every space past U+0020
    let text = text.trim_matches(|c| c <= ' ');
    let mut plain = 0;
    for (i, c) in text.bytes().enumerate() {
        let escaped = match c {
            b'\\' => "\\\\",
            b'"' => "\\\"",
            b'\n' => "\\n",
            _ => continue,
        };
        out.push_str(&text[plain..i]);
        out.push_str(escaped);
        plain = i + 1;
    }
    out.push_str(&text[plain..]);
}

fn push_int(out: &mut String, n: impl itoa::Integer) {
    out.push_str(itoa::Buffer::new().format(n));
}

fn push_node(out: &mut String, node: Node) {
    push_int(out, node.signed());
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

/// Writes explored states to a file in TLC's `-dump` or `-dump dot` format: each state keyed
/// by a fingerprint, one edge per successor kept, and one `rank = same` group per level of the
/// states with a successor, the first of which holds every initial state
struct DumpWriter {
    out: BufWriter<File>,
    path: PathBuf,
    format: DumpFormat,
    fp64: ValueFp64,
    /// TLC's fingerprints under another polynomial, for the high words of wide keys
    fp64_hi: Option<ValueFp64>,
    width: FpWidth,
    nodes: u64,
    edges: u64,
    /// Each action's color under `colorize`, numbered from 2 in the order the search meets
    /// them
    colors: HashMap<String, u32>,
    rank: Vec<Node>,
    /// The open group is Init's, which holds every initial state already
    init_level: bool,
    /// The text of the state written last, and what the file says of it or of an edge, whose
    /// memory the next one takes
    shown: String,
    line: String,
}

impl DumpWriter {
    /// Creates the dump `opt` names, with the live gate owner's permit for it
    fn create(opt: &DumpOption, prog: &Program, permit: OutputPermit<'_>) -> R<Self> {
        let file = permit.create().map_err(|e| {
            Fault::Internal(format!(
                "cannot write the state dump: {}: {e}",
                opt.shown.display()
            ))
        })?;
        let polynomial = usize::from(prog.fp.unwrap_or(0));
        let fp64 = ValueFp64::new(polynomial)?;
        let fp64_hi = match opt.width {
            FpWidth::Narrow => None,
            FpWidth::Wide => Some(ValueFp64::new(
                (polynomial + 1) % warpspec_modules::fp64::POLYS.len(),
            )?),
        };
        let mut w = Self {
            out: BufWriter::with_capacity(1 << 16, file),
            path: opt.shown.clone(),
            format: opt.format,
            fp64,
            fp64_hi,
            width: opt.width,
            nodes: 0,
            edges: 0,
            colors: HashMap::new(),
            shown: String::new(),
            line: String::new(),
            rank: Vec::new(),
            init_level: false,
        };
        w.text(opt.format.header())?;
        Ok(w)
    }

    fn text(&mut self, text: &str) -> R<()> {
        self.out
            .write_all(text.as_bytes())
            .map_err(|e| self.failed(e))
    }

    /// Writes what `fill` puts on an empty line
    fn lined(&mut self, fill: impl FnOnce(&mut String)) -> R<()> {
        let mut line = std::mem::take(&mut self.line);
        line.clear();
        fill(&mut line);
        let written = self.text(&line);
        self.line = line;
        written
    }

    fn failed(&self, e: std::io::Error) -> Fault {
        Fault::Internal(format!(
            "cannot write the state dump: {}: {e}",
            self.path.display()
        ))
    }

    /// The node a graph names `state` by: a 64-bit fingerprint of TLC's form, beside a second,
    /// independent one where the run's keys are wide
    fn id(&self, prog: &Program, state: &[Value], budget: Budget<'_>) -> R<Node> {
        let mut h: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut hi: u64 = 0xbb67_ae85_84ca_a73b;
        for (name, val) in prog.hir.vars.iter().zip(state) {
            let text = || {
                let mut s = String::new();
                val.write_tla(&mut s);
                s
            };
            // a lazy value with no FP64 of its own still has its text
            let (fp, second) = match self.fp64.fingerprint(val, budget) {
                Ok(fp) => {
                    let second = self.fp64_hi.as_ref().map(|second| {
                        second
                            .fingerprint(val, budget)
                            .map_or_else(|_| text_hi(text().as_bytes()), |fp| fp as u64)
                    });
                    (fp as u64, second)
                }
                Err(_) => {
                    let s = text();
                    let second = self.fp64_hi.as_ref().map(|_| text_hi(s.as_bytes()));
                    (fnv1a(s.as_bytes()), second)
                }
            };
            if let Some(second) = second {
                hi = fmix_hi(fmix_hi(hi ^ text_hi(name.as_bytes())) ^ second);
            }
            h ^= fnv1a(name.as_bytes()).wrapping_mul(0xbf58_476d_1ce4_e5b9);
            h = h.rotate_left(27) ^ fp.wrapping_mul(0x94d0_49bb_1331_11eb);
            h = h.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        }
        Ok(self.width.key(h, || hi))
    }

    /// The next state of a plain dump
    fn state(&mut self, prog: &Program, budget: Budget<'_>, state: &[Value]) -> R<()> {
        self.nodes += 1;
        let mut shown = std::mem::take(&mut self.shown);
        shown.clear();
        shown.push_str("State ");
        push_int(&mut shown, self.nodes);
        shown.push_str(":\n");
        push_state(&mut shown, prog, budget, state)?;
        shown.push_str("\n\n");
        self.text(&shown)?;
        self.shown = shown;
        Ok(())
    }

    /// Writes the node `id` of `state`, whose label goes before the first of `after` and its
    /// variables before each of the others. The label is its variables too where the ALIAS
    /// gives it none
    fn labelled<const N: usize>(
        &mut self,
        prog: &Program,
        budget: Budget<'_>,
        id: Node,
        state: &[Value],
        label: Label,
        after: [&str; N],
    ) -> R<()> {
        self.nodes += 1;
        let mut shown = std::mem::take(&mut self.shown);
        shown.clear();
        push_state(&mut shown, prog, budget, state)?;
        self.lined(|line| {
            push_node(line, id);
            line.push_str(" [label=\"");
            let mut variables = None;
            for (i, after) in after.into_iter().enumerate() {
                match (&label, &variables) {
                    (Some(label), _) if i == 0 => escape_dot(label, line),
                    (_, Some(at)) => line.extend_from_within(Range::clone(at)),
                    (_, None) => {
                        let start = line.len();
                        escape_dot(&shown, line);
                        variables = Some(start..line.len());
                    }
                }
                line.push_str(after);
            }
        })?;
        self.shown = shown;
        Ok(())
    }

    /// Writes an initial state, whose node it gives in a graph
    fn init(
        &mut self,
        prog: &Program,
        budget: Budget<'_>,
        state: &[Value],
        label: Label,
    ) -> R<Option<Node>> {
        if self.format == DumpFormat::States {
            return self.state(prog, budget, state).map(|()| None);
        }
        let id = self.id(prog, state, budget)?;
        self.rank.push(id);
        self.init_level = true;
        self.labelled(prog, budget, id, state, label, ["\",style = filled]\n"])?;
        Ok(Some(id))
    }

    fn node(
        &mut self,
        prog: &Program,
        budget: Budget<'_>,
        id: Node,
        state: &[Value],
        label: Label,
    ) -> R<()> {
        self.labelled(prog, budget, id, state, label, ["\",tooltip=\"", "\"];\n"])
    }

    /// Puts `from` in its level's group, once: a state's successors are written together
    fn rank(&mut self, from: Node) {
        if !self.init_level && self.rank.last() != Some(&from) {
            self.rank.push(from);
        }
    }

    /// How a graph draws the edges of `act`, which stays the same from the first one on
    fn drawn(&mut self, act: &Called) -> String {
        let DumpFormat::Dot { labels, colorize } = self.format else {
            return String::new();
        };
        let mut label = String::new();
        if labels {
            escape_dot(&act.graph_label(), &mut label);
        }
        let color = if colorize {
            // the calls `A(1)` and `A(2)` of one action share a color
            let next = self.colors.len() as u32 + 2;
            self.colors
                .entry(act.name.to_string())
                .or_insert(next)
                .to_string()
        } else {
            "black".into()
        };
        format!(" [label=\"{label}\",color=\"{color}\",fontcolor=\"{color}\"];\n")
    }

    /// An edge drawn as [`Self::drawn`] says for its action
    fn edge(&mut self, from: Node, to: Node, drawn: &str) -> R<()> {
        self.rank(from);
        self.edges += 1;
        self.lined(|line| {
            push_node(line, from);
            line.push_str(" -> ");
            push_node(line, to);
            line.push_str(drawn);
        })
    }

    /// Closes the group of the level just expanded
    fn level(&mut self) -> R<()> {
        self.init_level = false;
        if self.rank.is_empty() {
            return Ok(());
        }
        let mut group = String::from("{rank = same; ");
        for id in self.rank.drain(..) {
            push_node(&mut group, id);
            group.push(';');
        }
        group.push_str("}\n");
        self.text(&group)
    }

    /// The legend `colorize` adds for more than one action, each action in its color, listed
    /// in the order TLC's Java `HashMap` of them iterates
    fn legend(&mut self) -> R<()> {
        self.text("subgraph cluster_legend {graph[style=bold];label = \"Next State Actions\" style=\"solid\"\nnode [ labeljust=\"l\",colorscheme=\"paired12\",style=filled,shape=record ]\n")?;
        let mut actions: Vec<(String, u32)> = self.colors.drain().collect();
        let len = actions.len();
        // colors count up in the order the actions were added, which breaks ties in a bucket
        actions.sort_by_key(|(name, color)| (java_bucket(name, len), *color));
        for (name, color) in actions {
            let mut label = String::new();
            escape_dot(&name, &mut label);
            // a node id cannot hold the `!` of an instance's action, so TLC writes `:`
            let id = name.replace('!', ":");
            self.text(&format!("{id} [label=\"{label}\",fillcolor={color}]\n"))?;
        }
        self.text("}")
    }

    fn finish(mut self) -> R<DumpReport> {
        if self.format != DumpFormat::States {
            self.level()?;
            if self.colors.len() > 1 {
                self.text("}\n")?;
                self.legend()?;
                self.text("}\n")?;
            } else {
                self.text("}\n}\n")?;
            }
        }
        self.out.flush().map_err(|e| self.failed(e))?;
        Ok(match self.format {
            DumpFormat::Dot { .. } => DumpReport::Dot {
                nodes: self.nodes,
                edges: self.edges,
            },
            DumpFormat::States => DumpReport::States { states: self.nodes },
        })
    }
}

/// Writes an empty dump when a search stops before admitting any state.
pub(crate) fn empty_dump(prog: &Program, authority: &Authority<'_>) -> R<Option<DumpReport>> {
    let Some(opt) = &prog.dump else {
        return Ok(None);
    };
    dump_writer(opt, prog, authority)?.finish().map(Some)
}

/// The dump `opt` names, created with the permit `authority` grants for it
fn dump_writer(opt: &DumpOption, prog: &Program, authority: &Authority<'_>) -> R<DumpWriter> {
    let permit = authority
        .output_file(&opt.path)
        .map_err(Fault::unsupported)?;
    DumpWriter::create(opt, prog, permit)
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
    /// Where the recovery's prints begin
    pub before: PrintAt,
    /// The first trace, including the prints between its rows. The trace the search stopped
    /// at ends with the checks after it
    pub first: Transcript,
    /// The trace TLC recovered under a second error header
    pub repeated: Option<Transcript>,
}

/// A violation TLC prints while its diagnostic pass replays the step or Init that raised
#[derive(Clone, Debug, PartialEq)]
pub struct RepeatedViolation {
    /// The false invariant
    pub name: String,
    pub trace: Trace,
    /// How TLC shows it, none where no finalizer schedules that
    pub display: Option<RepeatedDisplay>,
}

/// What TLC printed as it showed a violation again
#[derive(Clone, Debug, PartialEq)]
pub enum RepeatedDisplay {
    /// An initial state, inside the error the second pass over Init reports
    Initial {
        alias: Option<AliasedTrace>,
        /// What the ALIAS printed before the error. That pass's prints are not the check's, so
        /// they are in no log
        prints: Vec<Vec<String>>,
    },
    /// The trace of a successor
    Trace(ContinueDisplay),
}

impl RepeatedDisplay {
    /// The rows that show its states, where the cfg has an ALIAS or `-view`
    pub fn alias(&self) -> Option<&AliasedTrace> {
        match self {
            Self::Initial { alias, .. } => alias.as_ref(),
            Self::Trace(display) => display.first.alias(),
        }
    }
}

/// One kind of failure collected during a `--continue` search on tier 0.
#[derive(Clone, Debug, PartialEq)]
pub struct ContinueFailure {
    pub kind: ContinueKind,
    /// Search prints before this violation and the events during its recovery
    pub display: Option<ContinueDisplay>,
    /// Violations printed only during the diagnostic pass after this stop
    pub diagnostics: Vec<RepeatedViolation>,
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
    /// The replay of the expansion gives the class on a pruned successor, its own error's where
    /// building the action raises nothing first
    Pruned {
        own: warpspec_abi::RaisedKind,
        replay: crate::check::Replay,
    },
}

/// Collects all distinct failure kinds during `--continue` BFS.
#[derive(Default)]
pub(crate) struct ContinueTracker {
    every_occurrence: bool,
    entries: Vec<ContinueFailure>,
    index: HashMap<String, usize>,
    diagnostics: Vec<RepeatedViolation>,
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
                diagnostics: std::mem::take(&mut self.diagnostics),
                kind,
                states: 1,
                depth,
                trace: trace.map(|mut trace| {
                    if let Some(alias) = display.as_ref().and_then(|d| d.first.alias()) {
                        trace.show(alias);
                    }
                    // the TLC stream renders structured rows, never the native text copy
                    if self.every_occurrence {
                        trace.text = String::new();
                    }
                    trace
                }),
                first,
                first_seq: seq,
                stop_totals,
                display,
            });
        }
    }

    pub(crate) fn shows_diagnostics(&self) -> bool {
        self.every_occurrence
    }

    pub(crate) fn diagnostic(
        &mut self,
        name: String,
        mut trace: Trace,
        display: Option<RepeatedDisplay>,
    ) {
        if !self.every_occurrence {
            return;
        }
        if let Some(alias) = display.as_ref().and_then(RepeatedDisplay::alias) {
            trace.show(alias);
        }
        self.diagnostics.push(RepeatedViolation {
            name,
            trace,
            display,
        });
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub(crate) fn finish(self) -> Vec<ContinueFailure> {
        self.entries
    }
}

/// Hold one completed behavior until the whole report is ready to publish
pub(crate) fn sim_behavior_file(
    prefix: &Path,
    worker: u64,
    local_id: u64,
    m: &Machine<'_>,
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
        let (shown, _, _) = show_state(m.prog, m.budget(), st.iter().map(Some))?;
        out.push_str(&shown);
        out.push_str("\n\n\n");
    }
    out.push_str("=================================================\n");
    Ok(crate::HeldWrite {
        path,
        data: out.into_bytes(),
        update: crate::HeldUpdate::Replace,
        create_parents: true,
    })
}
