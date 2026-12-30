//! The atoms a worker reads for TLC's liveness step on a parent it expands, so the coordinator
//! need not evaluate them as it commits the parent
//!
//! Only a check whose predicates compute nothing but values reads ahead
//! ([`Repeats::Recorded`](crate::uses::Repeats)), and only on [`settled`] states, where a
//! worker's evaluation gives what the coordinator's would. A worker keeps the values alone: it
//! stops at the first atom that raises, and the coordinator evaluates whatever was not read
//! where TLC would, so every error, its order and every stop stay the coordinator's

use std::collections::HashSet;
use std::ops::Range;
use std::sync::Arc;

use warpspec_tableau::tlc_schedule::ActionCheck;

use super::formula::{Atom, Plan, ScopedTemporal, translated};
use super::graph::{settled, state_atom, step_atom};
use crate::eval::Machine;
use crate::list::List;
use crate::value::Value;

/// The atoms of a [`Plan`] an expansion reads, as another machine over the same program can
/// find them in its own translation
#[derive(Debug)]
pub(crate) struct ReadPlan {
    state: Vec<Numbered>,
    step: Vec<Numbered>,
    /// Every solution's action checks, each once
    checks: Vec<ActionCheck>,
    /// Every solution's checks of the expanded state, each once
    source: Vec<usize>,
}

/// An atom by its number in the translation, and its name there
#[derive(Debug)]
struct Numbered {
    at: usize,
    label: String,
}

fn numbered(order: &[usize], atoms: &[Atom<'_>]) -> Vec<Numbered> {
    let labelled = order.iter().zip(atoms);
    labelled
        .map(|(&at, atom)| Numbered {
            at,
            label: atom.label.clone(),
        })
        .collect()
}

fn push_new<T: PartialEq>(all: &mut Vec<T>, one: T) {
    if !all.contains(&one) {
        all.push(one);
    }
}

impl ReadPlan {
    pub(super) fn of(plan: &Plan<'_>) -> Self {
        let (mut checks, mut source) = (Vec::new(), Vec::new());
        for solution in &plan.schedule.solutions {
            for &check in &solution.action_checks {
                push_new(&mut checks, check);
            }
            for &k in &solution.state {
                push_new(&mut source, k as usize);
            }
        }
        ReadPlan {
            state: numbered(&plan.state_order, &plan.state),
            step: numbered(&plan.step_order, &plan.step),
            checks,
            source,
        }
    }
}

/// Which atoms were read on a state or a step, then their values, in as many words each
struct Row<'a>(&'a [u64]);

impl Row<'_> {
    fn words(atoms: usize) -> usize {
        2 * atoms.div_ceil(64)
    }

    fn get(&self, k: usize) -> Option<bool> {
        let (read, values) = self.0.split_at(self.0.len() / 2);
        let bit = |words: &[u64]| words.get(k / 64).is_some_and(|w| w >> (k % 64) & 1 != 0);
        bit(read).then(|| bit(values))
    }

    fn set(row: &mut [u64], k: usize, value: bool) {
        let (read, values) = row.split_at_mut(row.len() / 2);
        read[k / 64] |= 1 << (k % 64);
        values[k / 64] |= u64::from(value) << (k % 64);
    }
}

/// The step atoms read on one step, by where they are in the parent's [`ReadAhead`]
#[derive(Clone, Debug, Default)]
pub(crate) struct StepRow(Range<usize>);

/// What a worker read of one parent and its steps
#[derive(Clone, Debug, Default)]
pub(crate) struct ReadAhead {
    source: Vec<u64>,
    steps: Vec<u64>,
    stutter: StepRow,
}

impl ReadAhead {
    pub(super) fn source(&self, k: usize) -> Option<bool> {
        Row(&self.source).get(k)
    }

    pub(super) fn step(&self, step: &StepRow, k: usize) -> Option<bool> {
        Row(&self.steps[step.0.clone()]).get(k)
    }

    /// The parent's implicit step to itself
    pub(super) fn stutter(&self) -> StepRow {
        self.stutter.clone()
    }

    /// Forgets what was read, keeping the room it took
    pub(crate) fn clear(&mut self) {
        self.source.clear();
        self.steps.clear();
        self.stutter = StepRow::default();
    }

    pub(crate) fn capacity(&self) -> usize {
        (self.source.capacity() + self.steps.capacity()) * size_of::<u64>()
    }

    fn add_step(&mut self, atoms: usize) -> StepRow {
        let start = self.steps.len();
        self.steps.resize(start + Row::words(atoms), 0);
        StepRow(start..self.steps.len())
    }
}

/// A worker's own translation of the atoms of a [`ReadPlan`]
pub(crate) struct Reader<'p> {
    plan: Arc<ReadPlan>,
    state: Vec<Atom<'p>>,
    step: Vec<Atom<'p>>,
}

impl<'p> Reader<'p> {
    /// The reader of `plan`, made from `temporal`, or none where this machine's translation is
    /// not the one `plan` numbers
    pub(crate) fn new(
        m: &Machine<'p>,
        temporal: &[ScopedTemporal<'p>],
        plan: &Arc<ReadPlan>,
    ) -> Option<Self> {
        let atoms = translated(m, temporal)?;
        let find = |from: &[Atom<'p>], wanted: &[Numbered]| -> Option<Vec<Atom<'p>>> {
            let found = wanted.iter().map(|n| {
                let atom = from.get(n.at).filter(|a| a.label == n.label)?;
                Some(atom.clone())
            });
            found.collect()
        };
        Some(Reader {
            state: find(&atoms.state, &plan.state)?,
            step: find(&atoms.step, &plan.step)?,
            plan: Arc::clone(plan),
        })
    }

    /// Starts reading for the expansion of `source` at depth `level`, into `out`
    pub(crate) fn read<'r>(
        &'r self,
        m: &'r Machine<'p>,
        source: &'r [Value],
        level: u64,
        mut out: ReadAhead,
    ) -> Reading<'r, 'p> {
        out.clear();
        out.source.resize(Row::words(self.state.len()), 0);
        out.stutter = out.add_step(self.step.len());
        Reading {
            m,
            reader: self,
            source,
            level,
            // evaluating an atom may normalize a state that is not settled, which Next reads
            ended: !settled(source),
            met: HashSet::new(),
            waiting: Vec::new(),
            out,
        }
    }
}

/// How many successors a parent holds before their steps are read, so few are held at once
const STEPS_HELD: usize = 1024;

/// What a worker is reading of one parent
pub(crate) struct Reading<'r, 'p> {
    m: &'r Machine<'p>,
    reader: &'r Reader<'p>,
    source: &'r [Value],
    level: u64,
    /// Whether an atom raised, or could change what it reads: nothing more is read
    ended: bool,
    /// The hashes of the successors met, as the step to a repeated one is recorded once
    met: HashSet<u64>,
    /// The steps not read yet, as reading each between two successors would lose what the
    /// parent's evaluations keep
    waiting: Vec<(StepRow, List<Value>)>,
    out: ReadAhead,
}

/// An atom raised, which the coordinator meets again where TLC does
struct Raised;

impl Reading<'_, '_> {
    /// Takes the step to settled successor `t` of hash `hash`, whose atoms are read by the time
    /// [`Self::finish`] returns
    pub(crate) fn step(&mut self, hash: u64, t: impl FnOnce() -> List<Value>) -> StepRow {
        if self.ended || !self.met.insert(hash) {
            return StepRow::default();
        }
        let row = self.out.add_step(self.reader.step.len());
        self.waiting.push((row.clone(), t()));
        if self.waiting.len() == STEPS_HELD {
            self.read_waiting();
        }
        row
    }

    fn read_waiting(&mut self) {
        for (row, t) in std::mem::take(&mut self.waiting) {
            self.read_step(&row, &t, None);
        }
    }

    /// Reads the action checks on the step to `t`, at depth `next` where not one deeper
    fn read_step(&mut self, row: &StepRow, t: &[Value], next: Option<u64>) {
        let (m, reader, source, level) = (self.m, self.reader, self.source, self.level);
        let ReadAhead {
            source: read,
            steps,
            ..
        } = &mut self.out;
        let steps = &mut steps[row.0.clone()];
        for check in &reader.plan.checks {
            if self.ended {
                return;
            }
            let checked = check.evaluate(
                |k| reader.source_atom(m, source, level, read, k),
                |k| {
                    read_once(steps, k, || {
                        m.with_levels(level, next, || step_atom(m, &reader.step[k], source, t))
                            .map_err(|_| Raised)
                    })
                },
            );
            self.ended = checked.is_err();
        }
    }

    /// Reads what is left: the steps waiting, the stuttering step and the checks of the parent
    pub(crate) fn finish(mut self) -> ReadAhead {
        self.read_waiting();
        let stutter = self.out.stutter();
        self.read_step(&stutter, self.source, Some(self.level));
        for &k in &self.reader.plan.source {
            if self.ended {
                break;
            }
            let read = &mut self.out.source;
            let checked = self
                .reader
                .source_atom(self.m, self.source, self.level, read, k);
            self.ended = checked.is_err();
        }
        self.out
    }

    /// Leaves the steps not read yet to the coordinator
    pub(crate) fn abandon(self) -> ReadAhead {
        self.out
    }
}

impl<'p> Reader<'p> {
    fn source_atom(
        &self,
        m: &Machine<'p>,
        source: &[Value],
        level: u64,
        read: &mut [u64],
        k: usize,
    ) -> Result<bool, Raised> {
        read_once(read, k, || {
            let _level = m.at_level(level);
            state_atom(m, &self.state[k], source).map_err(|_| Raised)
        })
    }
}

/// Atom `k` of `row`, from `evaluate` the first time
fn read_once(
    row: &mut [u64],
    k: usize,
    evaluate: impl FnOnce() -> Result<bool, Raised>,
) -> Result<bool, Raised> {
    if let Some(value) = Row(row).get(k) {
        return Ok(value);
    }
    let value = evaluate()?;
    Row::set(row, k, value);
    Ok(value)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::eval::stack_for;
    use crate::load::{LoadMode, Options, Program, load};

    fn counter(tag: &str) -> Program {
        let name = format!("warpspec-interp-ahead-{tag}-{}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        std::fs::create_dir_all(&dir).expect("a spec directory");
        let (spec, cfg) = (dir.join("Up.tla"), dir.join("Up.cfg"));
        let text = "---- MODULE Up ----\nEXTENDS Integers, Sequences\nVARIABLE x\n\
                    Init == x = 0\nInc == x < 3 /\\ x' = x + 1\n\
                    Spec == Init /\\ [][Inc]_x /\\ WF_x(Inc)\n\
                    Back == []<><<x' = 0>>_x\n\
                    Bad == []<>(IF x = 2 THEN Head(<<>>) = x ELSE x = 3)\n====\n";
        std::fs::write(&spec, text).expect("write the spec");
        let config = "SPECIFICATION Spec\nPROPERTIES Back Bad\nCHECK_DEADLOCK FALSE\n";
        std::fs::write(&cfg, config).expect("write the configuration");
        let prog = load(&spec, &cfg, &Options::default(), LoadMode::Bfs).expect("load the counter");
        std::fs::remove_dir_all(&dir).expect("remove the spec directory");
        prog
    }

    fn machine(prog: &Program) -> Machine<'_> {
        Machine::with_limits(
            prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Default::default(),
            Default::default(),
            stack_for(None),
        )
    }

    fn planned<'p>(m: &Machine<'p>) -> (Vec<ScopedTemporal<'p>>, Plan<'p>) {
        let props = crate::live::resolve_props(m).unwrap_or_else(|_| panic!("the properties"));
        let plan = Plan::new(m, &props.temporal)
            .unwrap_or_else(|_| panic!("the plan"))
            .expect("a temporal property");
        (props.temporal, plan)
    }

    #[test]
    fn a_worker_reads_what_the_step_evaluates_until_an_atom_raises() {
        let prog = counter("read");
        let m = machine(&prog);
        let (temporal, plan) = planned(&m);
        let fair = plan.fair[0];
        assert_eq!((plan.state.len(), plan.step.len()), (2, 2));
        let (back, bad) = (1 - fair.step, 1 - fair.enabled);
        let reader = Reader::new(&m, &temporal, &Arc::new(ReadPlan::of(&plan)))
            .expect("the translation the plan numbers");
        let state = |x: i64| -> List<Value> { [Value::Int(x)].as_slice().into() };

        let one = state(1);
        let mut reading = reader.read(&m, &one, 2, ReadAhead::default());
        let (up, again, down) = (
            reading.step(7, || state(2)),
            reading.step(7, || state(2)),
            reading.step(8, || state(0)),
        );
        let read = reading.finish();
        assert_eq!(read.source(fair.enabled), Some(true));
        assert_eq!(read.source(bad), Some(false));
        let steps = [&up, &down, &read.stutter()];
        let values = |k| steps.map(|step| read.step(step, k));
        assert_eq!(values(fair.step), [Some(true), Some(false), Some(false)]);
        assert_eq!(values(back), [Some(false), Some(true), Some(false)]);
        assert_eq!(read.step(&again, back), None);

        let two = state(2);
        let mut reading = reader.read(&m, &two, 3, read);
        reading.step(7, || state(3));
        let read = reading.finish();
        assert_eq!(read.source(bad), None);
        assert_eq!(read.step(&read.stutter(), back), None);
    }

    #[test]
    fn a_reader_takes_no_translation_but_the_plans() {
        let prog = counter("plan");
        let m = machine(&prog);
        let (temporal, plan) = planned(&m);
        let read_plan = Arc::new(ReadPlan::of(&plan));
        assert!(Reader::new(&m, &temporal, &read_plan).is_some());
        assert!(Reader::new(&m, &temporal[..1], &read_plan).is_none());
    }
}
