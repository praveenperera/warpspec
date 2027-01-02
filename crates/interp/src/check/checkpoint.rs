//! A breadth-first search saved between two levels, and the search that goes on from one.
//!
//! What is saved is what no later run computes again: the kept states with how each was
//! reached, the next level, the counts, the registers, the constants computed at their first use
//! and the strings interned since startup.
//! The run that goes on computes startup itself, which must give what the saving run's gave. A
//! value or an effect that lives in one machine keeps a search from being saved
//! ([`Unsaved`]), as the run that read it back could then answer otherwise

use std::collections::HashMap;
use std::fmt;
use std::io::{self, Read, Write};
use std::rc::Rc;

use crate::action::{Called, Label, LabelArgs};
use crate::check::report::{InitCount, Stats};
use crate::check::search::Search;
use crate::check::store::Node;
use crate::check::witness::Evidence;
use crate::error::{Fault, R};
use crate::eval::{Draws, Machine, Register};
use crate::list::List;
use crate::memory::BudgetedVec;
use crate::par;
use crate::reach::Reached;
use crate::snapshot::{
    CompileDecline, FrozenSemanticStore, Holding, KeptRoot, Redefined, Refolded,
};
use crate::value::{Atom, Value};

/// What starts a saved search, whose last byte is the version of its form
const HEAD: &[u8; 8] = b"WSSRCH\0\x01";

/// Saves a search between two levels, and gives a saved one back
pub trait Checkpoints {
    /// The saved search to go on from, its bytes checked, or none to start at Init. Asked once
    fn resume(&mut self) -> Result<Option<Box<dyn Read>>, String>;

    /// Before a level expands, with the search counted `at` it: saves the search through `save`
    /// where a save is due, and says whether to go on
    fn boundary(
        &mut self,
        at: &Stats,
        save: &mut dyn FnMut(&mut dyn Write) -> Result<(), SaveError>,
    ) -> Result<Boundary, String>;
}

/// What a search does between two levels
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Boundary {
    Continue,
    /// It is saved, and stops here
    Pause,
}

/// Why a search was not saved
#[derive(Debug)]
pub enum SaveError {
    /// It holds what no file can, so it goes on unsaved
    Unsaved(Unsaved),
    Write(io::Error),
}

impl From<io::Error> for SaveError {
    fn from(e: io::Error) -> Self {
        Self::Write(e)
    }
}

impl From<Unsaved> for SaveError {
    fn from(why: Unsaved) -> Self {
        Self::Unsaved(why)
    }
}

/// What of a search lives in one machine, which a run that read the search back would lack
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Unsaved {
    /// What startup or the search left in the evaluator
    Evaluator(CompileDecline),
    /// A kept state, a register or an action's argument holds a value TLC has yet to compute
    /// or normalize
    Value,
    /// The search changed what startup left beyond the values of definitions
    Changed,
    /// The check drew at random or read the clock
    Draw,
    /// The search wrote a file, started a process or read the environment
    Host,
    /// The search records more than its states
    Recorded,
}

impl fmt::Display for Unsaved {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Evaluator(why) => return write!(f, "{why}"),
            Self::Value => "the search keeps a value TLC has yet to compute or normalize",
            Self::Changed => "the search changed what startup left in the evaluator",
            Self::Draw => "the check draws at random or reads the clock",
            Self::Host => "the search used the file system, a process or the environment",
            Self::Recorded => "the search records more than its states",
        })
    }
}

/// Where a search saves itself, and what its startup left
pub(super) struct Saving<'s> {
    to: &'s mut dyn Checkpoints,
    start: Result<Start, Unsaved>,
}

/// What startup left in the evaluator, which the run that goes on must find again
struct Start {
    /// Everything it left
    all: u64,
    /// What it kept for definitions, to tell what the search left otherwise
    store: FrozenSemanticStore,
    /// How many strings it interned
    names: usize,
    random: u64,
    environment: bool,
}

impl Start {
    fn of(m: &Machine<'_>) -> Result<Self, Unsaved> {
        let store = freeze(m)?;
        Ok(Self {
            all: store.digest(),
            names: store.names().len(),
            random: m.rng_state(),
            environment: m.io_utils_initialized(),
            store,
        })
    }

    /// What the search left of definitions, where the evaluator holds nothing else that startup
    /// did not leave there and no file holds
    fn refolded(&self, m: &Machine<'_>) -> Result<Refolded, Unsaved> {
        if m.rng_state() != self.random
            || m.prog.uses_random_search
            || !matches!(m.random.draws.get(), Draws::None)
        {
            return Err(Unsaved::Draw);
        }
        if m.io_utils_initialized() != self.environment
            || m.output.changed_world.get()
            || !m.output.pending_writes.borrow().is_empty()
        {
            return Err(Unsaved::Host);
        }
        freeze(m)?.since(&self.store).ok_or(Unsaved::Changed)
    }
}

fn freeze(m: &Machine<'_>) -> Result<FrozenSemanticStore, Unsaved> {
    FrozenSemanticStore::freeze(m, Holding::Reached(&Reached::by_search(m)))
        .map_err(Unsaved::Evaluator)
}

impl<'s> Saving<'s> {
    /// Saves into `to` the search about to start on `m`
    pub(super) fn begin(to: &'s mut dyn Checkpoints, m: &Machine<'_>) -> Self {
        let start = Start::of(m);
        Self { to, start }
    }
}

/// Writes numbers, strings and values of one machine, whose strings go by rank
struct Writer<'a> {
    out: &'a mut dyn Write,
    buf: Vec<u8>,
    ranked: usize,
}

impl Writer<'_> {
    fn number(&mut self, n: u64) -> io::Result<()> {
        self.out.write_all(&n.to_le_bytes())
    }

    fn maybe(&mut self, n: Option<u64>) -> io::Result<()> {
        self.number(u64::from(n.is_some()))?;
        n.map_or(Ok(()), |n| self.number(n))
    }

    fn bytes(&mut self, bytes: &[u8]) -> io::Result<()> {
        self.number(bytes.len() as u64)?;
        self.out.write_all(bytes)
    }

    fn values<'v>(&mut self, values: impl IntoIterator<Item = &'v Value>) -> Result<(), SaveError> {
        self.buf.clear();
        let mut local = false;
        for v in values {
            if !par::encodable(v) {
                return Err(Unsaved::Value.into());
            }
            par::encode_value(&mut self.buf, v, self.ranked, &mut local);
        }
        if local {
            return Err(Unsaved::Value.into());
        }
        let buf = std::mem::take(&mut self.buf);
        self.bytes(&buf)?;
        self.buf = buf;
        Ok(())
    }

    fn registers(&mut self, registers: &HashMap<Register, Value>) -> Result<(), SaveError> {
        self.number(registers.len() as u64)?;
        for (register, v) in registers {
            match register {
                Register::Index(i) => {
                    self.number(0)?;
                    self.number(i.cast_unsigned())?;
                }
                Register::Named(name) => {
                    self.number(1)?;
                    self.number(name.rank() as u64)?;
                }
            }
            self.values([v])?;
        }
        Ok(())
    }

    fn definitions(&mut self, kept: &Refolded) -> io::Result<()> {
        let Refolded {
            definitions,
            built_early,
        } = kept;
        self.number(u64::from(*built_early))?;
        self.number(definitions.len() as u64)?;
        for kept in definitions {
            let Redefined {
                op,
                memo,
                unfolded,
                root,
                rec_dom,
                rec_dom_unfolded,
            } = kept;
            self.number(*op as u64)?;
            self.number(u64::from(*unfolded))?;
            self.list(memo.as_ref().map(std::slice::from_ref))?;
            match root {
                KeptRoot::Definition => self.number(0)?,
                KeptRoot::Declared => self.number(1)?,
                KeptRoot::Function => self.number(2)?,
                KeptRoot::Value(bytes) => {
                    self.number(3)?;
                    self.bytes(bytes)?;
                }
            }
            self.number(u64::from(*rec_dom_unfolded))?;
            self.list(rec_dom.as_deref())?;
        }
        Ok(())
    }

    fn list(&mut self, list: Option<&[Vec<u8>]>) -> io::Result<()> {
        self.maybe(list.map(|list| list.len() as u64))?;
        for bytes in list.into_iter().flatten() {
            self.bytes(bytes)?;
        }
        Ok(())
    }

    fn label(&mut self, label: &Label) -> Result<(), SaveError> {
        self.bytes(label.name.as_bytes())?;
        self.number(label.split)?;
        match &label.args {
            None => self.number(0)?,
            Some(LabelArgs::Values(args)) => {
                self.number(1)?;
                self.number(args.len() as u64)?;
                self.values(args.iter())?;
            }
            Some(LabelArgs::WithOperator(args)) => {
                self.number(2)?;
                self.bytes(args.as_bytes())?;
            }
        }
        Ok(())
    }
}

/// Reads what a [`Writer`] wrote, whose bytes the caller checked
struct Reader<'m, 'p> {
    from: Box<dyn Read>,
    buf: Vec<u8>,
    m: &'m Machine<'p>,
    atoms: Vec<Atom>,
}

fn unreadable(e: impl fmt::Display) -> Fault {
    Fault::Internal(format!("reading the saved search: {e}"))
}

impl Reader<'_, '_> {
    fn number(&mut self) -> R<u64> {
        let mut n = [0; 8];
        self.from.read_exact(&mut n).map_err(unreadable)?;
        Ok(u64::from_le_bytes(n))
    }

    fn size(&mut self) -> R<usize> {
        usize::try_from(self.number()?).map_err(unreadable)
    }

    fn maybe(&mut self) -> R<Option<u64>> {
        match self.number()? {
            0 => Ok(None),
            _ => self.number().map(Some),
        }
    }

    /// Reads the next run of bytes into `self.buf`
    fn bytes(&mut self) -> R<()> {
        let n = self.size()?;
        self.buf.clear();
        let most = n as u64;
        let read = (&mut self.from)
            .take(most)
            .read_to_end(&mut self.buf)
            .map_err(unreadable)?;
        match read == n {
            true => Ok(()),
            false => Err(unreadable("it is cut short")),
        }
    }

    fn text(&mut self) -> R<String> {
        self.bytes()?;
        std::str::from_utf8(&self.buf)
            .map(str::to_owned)
            .map_err(unreadable)
    }

    fn atom(&mut self) -> R<Atom> {
        let rank = self.size()?;
        self.atoms
            .get(rank)
            .cloned()
            .ok_or_else(|| unreadable("a string it does not name"))
    }

    fn value(&mut self) -> R<Value> {
        self.bytes()?;
        let (m, atoms) = (self.m, &self.atoms);
        par::decode_value(&self.buf, atoms, &m.prog.interner, m.budget())
    }

    fn registers(&mut self) -> R<HashMap<Register, Value>> {
        let n = self.size()?;
        let mut registers = HashMap::new();
        for _ in 0..n {
            let register = match self.number()? {
                0 => Register::Index(self.number()?.cast_signed()),
                _ => Register::Named(self.atom()?),
            };
            registers.insert(register, self.value()?);
        }
        Ok(registers)
    }

    fn definitions(&mut self) -> R<Refolded> {
        let built_early = self.number()? != 0;
        let mut definitions = Vec::new();
        for _ in 0..self.number()? {
            definitions.push(Redefined {
                op: self.size()?,
                unfolded: self.number()? != 0,
                memo: self.list()?.and_then(|mut list| list.pop()),
                root: match self.number()? {
                    0 => KeptRoot::Definition,
                    1 => KeptRoot::Declared,
                    2 => KeptRoot::Function,
                    _ => KeptRoot::Value(self.owned()?),
                },
                rec_dom_unfolded: self.number()? != 0,
                rec_dom: self.list()?,
            });
        }
        Ok(Refolded {
            definitions,
            built_early,
        })
    }

    fn owned(&mut self) -> R<Vec<u8>> {
        self.bytes()?;
        Ok(std::mem::take(&mut self.buf))
    }

    fn list(&mut self) -> R<Option<Vec<Vec<u8>>>> {
        let n = self.maybe()?;
        n.map(|n| (0..n).map(|_| self.owned()).collect())
            .transpose()
    }

    fn label(&mut self) -> R<Label> {
        let name = Rc::from(self.text()?);
        let split = self.number()?;
        let args = match self.number()? {
            0 => None,
            1 => {
                let vars = self.size()?;
                self.bytes()?;
                let m = self.m;
                let args = par::decode_state(
                    &self.buf,
                    None,
                    vars,
                    &self.atoms,
                    &m.prog.interner,
                    m.budget(),
                )?;
                Some(LabelArgs::Values(args))
            }
            _ => Some(LabelArgs::WithOperator(Rc::from(self.text()?))),
        };
        Ok(Label::new(Called { name, args, split }))
    }
}

impl<'m, 'p, E: Evidence> Search<'m, 'p, E> {
    /// Takes the search a checkpoint saved in place of Init, with its next level, if the run
    /// goes on from one
    pub(super) fn restored(&mut self) -> R<Option<BudgetedVec<u32>>> {
        let Some(saving) = &mut self.saving else {
            return Ok(None);
        };
        let Some(from) = saving.to.resume().map_err(Fault::Internal)? else {
            return Ok(None);
        };
        let start = match &saving.start {
            Ok(start) => start.all,
            Err(why) => {
                return Err(Fault::unsupported(format!(
                    "a saved search needs a startup that leaves its machine: {why}"
                )));
            }
        };
        self.restore(from, start).map(Some)
    }

    fn restore(&mut self, mut from: Box<dyn Read>, start: u64) -> R<BudgetedVec<u32>> {
        let (m, prog) = (self.m, self.prog);
        let mut head = [0; HEAD.len()];
        from.read_exact(&mut head).map_err(unreadable)?;
        if head != *HEAD {
            return Err(unreadable("it has another form"));
        }
        let mut r = Reader {
            from,
            buf: Vec::new(),
            m,
            atoms: Vec::new(),
        };
        if r.number()? != start {
            return Err(Fault::Internal(
                "the run that saved the search started from other values: an environment \
                 variable, a file or a random draw its startup reads has changed"
                    .into(),
            ));
        }
        for _ in 0..r.number()? {
            let name = r.text()?;
            prog.interner.atom(&name);
        }
        let names = prog.interner.names();
        r.atoms = names.iter().map(|n| prog.interner.atom(n)).collect();
        r.definitions()?.restore(m, &r.atoms)?;

        let init = InitCount {
            generated: r.number()?,
            distinct: r.number()?,
        };
        let stats = Stats {
            init: Some(init),
            generated: r.number()?,
            distinct: r.number()?,
            widest_level: r.number()?,
            queue: r.number()?,
            ..Stats::default()
        };
        let diameter = r.maybe()?;
        let values = r.registers()?;
        *m.registers.values.borrow_mut() = values;
        let after_init = match r.number()? {
            0 => None,
            _ => Some(r.registers()?),
        };
        *m.registers.after_init.borrow_mut() = after_init;
        m.registers.named_after_init.set(r.number()? != 0);
        let degrees = match r.number()? {
            0 => None,
            _ => {
                let mut counts = [0; 32];
                for n in &mut counts {
                    *n = r.number()?;
                }
                Some(Box::new(crate::check::report::Outdegree::of(counts)))
            }
        };
        m.output.messages.borrow_mut().outdegree = degrees;

        let mut labels = Vec::new();
        for _ in 0..r.number()? {
            labels.push(r.label()?);
        }
        let keyed = prog.plan.view.is_some() || !self.perms.is_empty();
        for _ in 0..r.number()? {
            self.room(None)?;
            let parent = match r.maybe()? {
                None => None,
                Some(at) => Some(u32::try_from(at).map_err(unreadable)?),
            };
            let action = match r.maybe()? {
                None => None,
                Some(at) => labels.get(at as usize).cloned(),
            };
            let level = match parent {
                None => 1,
                Some(at) => match self.nodes.get(at as usize) {
                    Some(parent) => parent.level + 1,
                    None => return Err(unreadable("a state's parent is missing")),
                },
            };
            r.bytes()?;
            let (pool, budget, gate) = (&mut self.pool, m.budget(), &m.limits.memory);
            let state = par::decode_state_pooled(
                &r.buf,
                parent.map(|at| &*self.nodes[at as usize].state),
                prog.hir.vars.len(),
                &r.atoms,
                &prog.interner,
                budget,
                &mut |v| pool.intern(v, gate),
            )?;
            let key = match keyed {
                true => Some(r.value()?),
                false => None,
            };
            let key = match key {
                Some(key) => Some(self.pool.key(key, gate)?),
                None => None,
            };
            let id = self.keep(Node {
                state,
                parent,
                action,
                level,
            })?;
            let hash = match &key {
                Some(key) => key.hash64(),
                None => Value::seq_hash(self.nodes[id as usize].state.iter()),
            };
            self.index(id, key, hash)?;
        }
        let mut level = BudgetedVec::new();
        for _ in 0..r.number()? {
            let id = u32::try_from(r.number()?).map_err(unreadable)?;
            level.push(id, Some(&m.limits.memory), || "saved level".into())?;
        }
        if r.number()? != start {
            return Err(unreadable("it is cut short"));
        }
        if self.nodes.len() as u64 != stats.distinct {
            return Err(unreadable("it lacks states it counts"));
        }
        self.end_of_level()?;
        self.stats.restore(stats);
        m.search.diameter.set(diameter);
        m.output.prints.enter(crate::PrintPhase::Search);
        Ok(level)
    }

    /// Gives the search to what saves it, before `level` expands as level `depth`
    pub(super) fn boundary(&mut self, depth: u64, level: &[u32]) -> R<Boundary> {
        let Some(mut saving) = self.saving.take() else {
            return Ok(Boundary::Continue);
        };
        let at = Stats {
            depth,
            queue: level.len() as u64,
            ..(*self.stats).clone()
        };
        let Saving { to, start } = &mut saving;
        let out = to
            .boundary(&at, &mut |out| match start {
                Ok(start) => self.save(start, level, out),
                Err(why) => Err(why.clone().into()),
            })
            .map_err(Fault::Internal);
        self.saving = Some(saving);
        out
    }

    fn save(&self, start: &Start, level: &[u32], out: &mut dyn Write) -> Result<(), SaveError> {
        let m = self.m;
        let (graph, temporal) = (self.graph.is_some(), self.live.is_some());
        if graph || temporal || self.cont.is_some() || self.unrecorded.is_some() {
            return Err(Unsaved::Recorded.into());
        }
        let refolded = start.refolded(m)?;
        let names = self.prog.interner.names();
        let mut w = Writer {
            out,
            buf: Vec::new(),
            ranked: names.len(),
        };
        w.out.write_all(HEAD)?;
        w.number(start.all)?;
        // the names startup interned come first, which the run that goes on interns itself
        let made = names.get(start.names..).unwrap_or_default();
        w.number(made.len() as u64)?;
        for name in made {
            w.bytes(name.as_bytes())?;
        }
        w.definitions(&refolded)?;

        let init = self.stats.init.unwrap_or_default();
        for n in [
            init.generated,
            init.distinct,
            self.stats.generated,
            self.stats.distinct,
            self.stats.widest_level,
            level.len() as u64,
        ] {
            w.number(n)?;
        }
        w.maybe(m.search.diameter.get())?;
        w.registers(&m.registers.values.borrow())?;
        let after_init = m.registers.after_init.borrow();
        w.number(u64::from(after_init.is_some()))?;
        if let Some(registers) = &*after_init {
            w.registers(registers)?;
        }
        w.number(u64::from(m.registers.named_after_init.get()))?;
        let messages = m.output.messages.borrow();
        w.number(u64::from(messages.outdegree.is_some()))?;
        if let Some(degrees) = &messages.outdegree {
            for &n in degrees.counts() {
                w.number(n)?;
            }
        }

        // every step an action takes shares one label
        let mut ids: HashMap<*const Called, u64> = HashMap::new();
        let mut labels = Vec::new();
        for label in self.nodes.iter().filter_map(|n| n.action.as_ref()) {
            let next = labels.len() as u64;
            ids.entry(label.address()).or_insert_with(|| {
                labels.push(label);
                next
            });
        }
        w.number(labels.len() as u64)?;
        for label in labels {
            w.label(label)?;
        }
        w.number(self.nodes.len() as u64)?;
        for (id, node) in self.nodes.iter().enumerate() {
            w.maybe(node.parent.map(u64::from))?;
            w.maybe(node.action.as_ref().map(|l| ids[&l.address()]))?;
            let parent = node.parent.map(|at| &self.nodes[at as usize].state);
            self.state(&mut w, parent, &node.state)?;
            if let Some(key) = self.seen.keys.get(id) {
                w.values([key])?;
            }
        }
        w.number(level.len() as u64)?;
        for &id in level {
            w.number(u64::from(id))?;
        }
        w.number(start.all)?;
        Ok(())
    }

    /// Writes `state`, a variable it shares with its `parent` as that one's
    fn state(
        &self,
        w: &mut Writer<'_>,
        parent: Option<&List<Value>>,
        state: &List<Value>,
    ) -> Result<(), SaveError> {
        if !state.iter().all(par::encodable) {
            return Err(Unsaved::Value.into());
        }
        w.buf.clear();
        let mut local = false;
        par::encode_kept(
            &mut w.buf,
            parent.map(|p| &**p),
            state,
            w.ranked,
            &mut local,
        );
        if local {
            return Err(Unsaved::Value.into());
        }
        let buf = std::mem::take(&mut w.buf);
        w.bytes(&buf)?;
        w.buf = buf;
        Ok(())
    }
}
