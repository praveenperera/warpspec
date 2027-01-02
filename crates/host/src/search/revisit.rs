//! The states TLC expands again while it searches, for its temporal checks
//!
//! TLC keeps a graph of states and tableau particles for each of its liveness solutions. When
//! an expansion steps to a state expanded before with a particle the state never had, TLC runs
//! Next and the constraints on that state again at once. That adds nothing to the counts, but it
//! prints, reads and writes again. [`TlcGraph`] says which states those are. This module keeps
//! one graph per solution beside the search of a model whose Next or constraints call the runtime
//!
//! TLC takes an expansion's successors in an order its fingerprints decide, so an expansion whose
//! effects another order would change has no answer here

use std::cell::Cell;
use std::collections::HashMap;
use std::rc::Rc;

use color_eyre::eyre::Result;
use warpspec_abi::wire::PrintedValues as Line;
use warpspec_tableau::tlc_graph::{Expand, TlcGraph};
use warpspec_tableau::tlc_schedule::Particle;

use super::row::check_ordered_walk;
use super::visited::Visited;
use crate::generated::{BuildOutcome, Spec};
use crate::rt::{self, Nested, Used};

const ORDER: &str = "a temporal check that expands several states again in an order TLC's fingerprints give, whose prints or register values depend on it";
const LEVEL: &str = "a temporal check that expands a state again at a level TLC's fingerprints decide, where Next reads the level";
const VIOLATION: &str = "a safety-temporal violation met among states TLC expands again in an order its fingerprints give";
const ORBIT: &str = "a safety-temporal violation TLC meets in the graph of orbits under SYMMETRY, where the search prints or writes registers";
const VIEWED: &str = "a temporal check under a VIEW that expands one of several successors with the same VIEW again";
const STOPPED: &str = "a temporal check that prints or writes registers again after the search stopped";
pub(super) const ATOM: &str = "a temporal predicate that raises on a state TLC expands again";
const PRUNED: &str = "a temporal check that expands a state again whose pruned successor an invariant prints for";
const CHECKS: &str = "a temporal check that expands a state again where a CONSTRAINT uses a register the expansion writes";
const FAILED: &str = "a temporal check that expands a state again, where Next or a constraint now fails";
const UNKNOWN: &str = "a temporal check that expands a state again to a successor the search never found";
const TOO_MANY: &str = "a temporal check of over 2^32 pairs of a state and a tableau particle";

/// What an expanded state's temporal checks did
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Revisited {
    /// They did every effect TLC does here
    Settled,
    /// A predicate raised on a successor, which the liveness step on the state reports
    Raised,
    Refused(&'static str),
}

/// The pairs of states and particles a search reached so far
pub(super) struct Revisits {
    /// Registers used only as counters, whose bumps give one value in every order
    counters: &'static [i64],
    invariants: bool,
    graphs: Vec<TlcGraph>,
    actions: Vec<Action>,
    /// TLC stops at the last expansion, on a violation the orbits alone do not prove
    stops: bool,
}

/// One of the actions TLC splits Next into
#[derive(Clone, Copy)]
struct Action {
    id: u32,
    /// The last effect through it
    cut: u32,
}

/// The atoms of a state, undefined where one raised
#[derive(Clone)]
struct Atoms {
    bits: Rc<[u64]>,
    raised: bool,
}

/// A state as an expansion meets it
#[derive(Clone)]
struct Visit<St> {
    state: St,
    level: u64,
    atoms: Atoms,
    /// What its constraints decided, where an expansion again built it
    built: Option<Rc<Built>>,
}

struct Built {
    kept: bool,
    /// What its constraints printed
    lines: Vec<Line>,
}

enum Stop {
    Raised,
    Refused(&'static str),
    Failed(color_eyre::Report),
}

impl<St: Copy> Visit<St> {
    fn of<P: Spec<St = St>>(state: &St, level: u64, initial: bool, built: Option<Rc<Built>>) -> Self {
        let mut bits = vec![0; P::meta().live.state_atoms.div_ceil(64).max(1)];
        let raised = P::live_state(state, initial, &mut bits) != 0;
        Self { state: *state, level, atoms: Atoms { bits: bits.into(), raised }, built }
    }

    fn consistent(&self, particle: &Particle) -> std::result::Result<bool, Stop> {
        if self.atoms.raised {
            return Err(Stop::Raised);
        }
        let holds = |lit: u32| {
            let atom = lit >> 1;
            (self.atoms.bits[atom as usize / 64] >> (atom % 64) & 1 != 0) == (lit & 1 != 0)
        };
        Ok(!particle.blocked && particle.lits.iter().all(|&lit| holds(lit)))
    }
}

impl Revisits {
    /// None where expanding a state again shows nothing
    pub(super) fn of<P: Spec>() -> Option<Self> {
        let meta = P::meta();
        let recovery = meta.runtime?.recovery?;
        let revisits = recovery.revisits?;
        let ids = meta.tlc_action_ids;
        let last = |&(slot, &id): &(usize, &u32)| id != warpspec_abi::NO_SLOT && ids.get(slot + 1) != Some(&id);
        Some(Self {
            counters: revisits.counters,
            invariants: recovery.checks.invariants,
            graphs: revisits.tableaux.iter().map(graph).collect(),
            actions: ids
                .iter()
                .enumerate()
                .filter(last)
                .map(|(slot, &id)| Action { id, cut: recovery.through.get(slot).copied().unwrap_or(0) })
                .collect(),
            stops: false,
        })
    }

    /// Adds discovery `id`, the initial state `state`
    pub(super) fn add_init<P: Spec>(&mut self, table: &Visited, id: u32, state: &P::St) -> Result<Revisited> {
        let visit = Visit::of::<P>(state, 1, true, None);
        for at in 0..self.graphs.len() {
            let added = self.on::<P, _>(table, at, &[], |x, graph| graph.add_init(x, id, &visit));
            match added.0 {
                Ok(()) => {}
                Err(Stop::Raised) => return Ok(Revisited::Refused(ATOM)),
                Err(Stop::Refused(why)) => return Ok(Revisited::Refused(why)),
                Err(Stop::Failed(e)) => return Err(e),
            }
        }
        Ok(Revisited::Settled)
    }

    /// Does again what TLC does again once it expanded discovery `from`, a state of `level`,
    /// into `kept`, the successors its constraints kept with their discoveries. `stopped` says
    /// that the search ends at it
    pub(super) fn expanded<P: Spec>(
        &mut self,
        table: &Visited,
        from: u32,
        state: &P::St,
        level: u64,
        kept: &[(u32, P::St)],
        stopped: bool,
    ) -> Result<Revisited> {
        if self.stops {
            return Ok(Revisited::Refused(ORBIT));
        }
        let before = rt::effects();
        let meta = P::meta();
        let same = |a: &P::St, b: &P::St| a.as_ref()[..P::words()] == b.as_ref()[..P::words()];
        let mut targets: Vec<(u32, u64, P::St)> = kept.iter().map(|(id, t)| (*id, level + 1, *t)).collect();
        targets.push((from, level, *state));
        // TLC keeps the first successor of each fingerprint, the state itself last
        targets.sort_by_key(|&(id, ..)| id);
        targets.dedup_by(|later, first| later.0 == first.0 && (!meta.view || same(&later.2, &first.2)));
        let succs: Vec<(u32, Visit<P::St>)> =
            targets.iter().map(|(id, level, t)| (*id, Visit::of::<P>(t, *level, false, None))).collect();
        for at in 0..self.graphs.len() {
            let alone = succs.len() == 1 && self.graphs[at].pairs_of(from) <= 1;
            let raised = Cell::new(false);
            let particles = self.graphs[at].particles().to_vec();
            let (stepped, units) = self.on::<P, _>(table, at, &succs, |x, graph| {
                graph.add_next(x, from, &succs, |i, p| {
                    succs[i].1.consistent(&particles[p as usize]).unwrap_or_else(|_| {
                        raised.set(true);
                        false
                    })
                })
            });
            let violation = match stepped {
                Ok(path) => path.is_some(),
                Err(Stop::Raised) => return Ok(Revisited::Refused(ATOM)),
                Err(Stop::Refused(why)) => return Ok(Revisited::Refused(why)),
                Err(Stop::Failed(e)) => return Err(e),
            };
            if raised.get() {
                // another solution's states may be expanded again before the one that raises
                return Ok(if self.graphs.len() == 1 && units.is_empty() { Revisited::Raised } else { Revisited::Refused(ATOM) });
            }
            if let Some(why) = self.depends_on_order(&units, alone, violation) {
                return Ok(Revisited::Refused(why));
            }
            self.stops |= violation && meta.symmetry;
        }
        Ok(if stopped && rt::effects() != before { Revisited::Refused(STOPPED) } else { Revisited::Settled })
    }

    /// Why the effects of `units`, each a state expanded again with those it led to, are TLC's in
    /// some orders only
    fn depends_on_order(&self, units: &[Used], alone: bool, violation: bool) -> Option<&'static str> {
        let shared = |key: &&i64| !self.counters.contains(key);
        let written = |key: &&i64| units.iter().any(|unit| unit.writes.contains(*key));
        if units.iter().any(|unit| unit.checked.iter().filter(shared).any(|key| written(&key))) {
            return Some(CHECKS);
        }
        if alone {
            return None;
        }
        if violation && units.iter().any(|unit| !unit.is_empty()) {
            return Some(VIOLATION);
        }
        for (i, unit) in units.iter().enumerate() {
            let others = || units.iter().enumerate().filter(move |&(j, _)| i != j).map(|(_, other)| other);
            if unit.writes.iter().filter(shared).any(|key| others().any(|o| o.reads.contains(key) || o.writes.contains(key))) {
                return Some(ORDER);
            }
        }
        let mut printing = units.iter().filter(|unit| !unit.lines.is_empty());
        let first = &printing.next()?.lines[0];
        let mut rest = printing.peekable();
        let differs = rest.peek().is_some()
            && units.iter().flat_map(|unit| &unit.lines).any(|line| line != first);
        differs.then_some(ORDER)
    }

    /// `run` on the graph at `at`, with what each state expanded again used
    fn on<P: Spec, T>(
        &mut self,
        table: &Visited,
        at: usize,
        succs: &[(u32, Visit<P::St>)],
        run: impl FnOnce(&mut Expansion<'_, P>, &mut TlcGraph) -> std::result::Result<T, Stop>,
    ) -> (std::result::Result<T, Stop>, Vec<Used>) {
        let particles = self.graphs[at].particles().to_vec();
        let mut x = Expansion::<P> {
            table,
            succs,
            particles,
            actions: &self.actions,
            invariants: self.invariants,
            units: Vec::new(),
            depths: HashMap::new(),
            nested: Vec::new(),
        };
        let result = run(&mut x, &mut self.graphs[at]);
        x.end_unit();
        (result, std::mem::take(&mut x.units))
    }
}

fn graph(&(init, safety, particles): &rt::Tableau) -> TlcGraph {
    let particle = |&(lits, blocked, next, accepting): &rt::Particle| Particle {
        lits: lits.to_vec(),
        blocked,
        next: next.to_vec(),
        accepting,
    };
    TlcGraph::new(particles.iter().map(particle).collect(), init, safety)
}

/// The level a pair was expanded at, and whether that expansion read it
struct Depth {
    unit: usize,
    level: u64,
    before: u64,
    read: bool,
}

/// One step of a graph, which expands states again as it meets them
struct Expansion<'a, P: Spec> {
    table: &'a Visited,
    succs: &'a [(u32, Visit<P::St>)],
    particles: Vec<Particle>,
    actions: &'a [Action],
    invariants: bool,
    /// What each state expanded again used, with the states it led to
    units: Vec<Used>,
    depths: HashMap<u32, Depth>,
    /// The expansions the current one is nested in
    nested: Vec<Nested>,
}

impl<P: Spec> Expansion<'_, P> {
    fn end_unit(&mut self) {
        while let Some(outer) = self.nested.pop() {
            rt::unnest(outer);
        }
        if let Some(used) = rt::unwatch() {
            self.units.push(used);
        }
    }
}

impl<P: Spec> Expand for Expansion<'_, P> {
    type State = Visit<P::St>;
    type Err = Stop;

    fn grow(&mut self) -> std::result::Result<(), Stop> {
        Ok(())
    }

    fn full(&mut self) -> Stop {
        Stop::Refused(TOO_MANY)
    }

    fn consistent(&mut self, p: u32, _: u32, s: &Self::State) -> std::result::Result<bool, Stop> {
        s.consistent(&self.particles[p as usize])
    }

    fn check_state(&mut self, _: u32, s: &Self::State) -> std::result::Result<(), Stop> {
        // the search evaluated the predicates on the state that stands for this one
        let another = P::meta().view || P::meta().symmetry;
        if another && s.atoms.raised { Err(Stop::Raised) } else { Ok(()) }
    }

    fn check_action(&mut self, _: u32, _: u32, s: &Self::State, t: &Self::State) -> std::result::Result<(), Stop> {
        let meta = P::meta();
        if !(meta.view || meta.symmetry) {
            return Ok(());
        }
        let mut bits = vec![0; meta.live.step_atoms.div_ceil(64).max(1)];
        if P::live_step(&s.state, &t.state, false, &mut bits) != 0 { Err(Stop::Raised) } else { Ok(()) }
    }

    fn actions(&mut self) -> std::result::Result<usize, Stop> {
        Ok(self.actions.len())
    }

    fn next_states(&mut self, action: usize, s: &Self::State) -> std::result::Result<Vec<Self::State>, Stop> {
        let Action { id, cut } = self.actions[action];
        let ids = P::meta().tlc_action_ids;
        let (mut built, mut visited, mut failed) = (Vec::new(), 0u64, false);
        let (walked, lines) = rt::generate(rt::ActionCut::through(cut), || {
            P::ordered_builds(&s.state, &mut |b| {
                visited = visited.saturating_add(u64::from(b.copies));
                match ids.get(b.slot as usize) {
                    Some(of) if *of == id => {}
                    Some(of) => {
                        rt::generated(false);
                        return *of > id;
                    }
                    None => {
                        failed = true;
                        return true;
                    }
                }
                let kept = match b.outcome {
                    BuildOutcome::Intermediate => return false,
                    BuildOutcome::Kept => true,
                    BuildOutcome::Pruned { .. } => false,
                    BuildOutcome::Failed { .. } | BuildOutcome::Fork => {
                        failed = true;
                        return true;
                    }
                };
                built.push((*b.state, b.copies, kept));
                rt::generated(true);
                false
            })
        });
        if failed || check_ordered_walk(walked, visited).is_err() || lines.len() != built.len() {
            return Err(Stop::Refused(FAILED));
        }
        let level = s.level + 1;
        let mut next = Vec::new();
        for ((state, copies, kept), lines) in built.into_iter().zip(lines) {
            let first = Visit::of::<P>(&state, level, false, Some(Rc::new(Built { kept, lines })));
            let again = Visit { built: Some(Rc::new(Built { kept, lines: Vec::new() })), ..first.clone() };
            next.push(first);
            next.extend((1..copies).map(|_| again.clone()));
        }
        Ok(next)
    }

    fn kept(&mut self, _: &Self::State, t: &Self::State) -> std::result::Result<Option<u32>, Stop> {
        let Some(built) = &t.built else { return Err(Stop::Refused(UNKNOWN)) };
        if !built.lines.is_empty() {
            if !built.kept && self.invariants {
                return Err(Stop::Refused(PRUNED));
            }
            rt::print(&built.lines);
        }
        if !built.kept {
            return Ok(None);
        }
        let found = self.table.find(self.table.key::<P>(&t.state)).map_err(Stop::Failed)?;
        let id = found.and_then(|id| u32::try_from(id).ok()).ok_or(Stop::Refused(UNKNOWN))?;
        Ok(Some(id))
    }

    fn candidate(&mut self, i: usize) -> std::result::Result<(), Stop> {
        let id = |i: usize| self.succs.get(i).map(|(id, _)| *id);
        let twin = i > 0 && id(i - 1) == id(i) || id(i + 1) == id(i);
        if twin { Err(Stop::Refused(VIEWED)) } else { Ok(()) }
    }

    fn enter(&mut self) {
        self.end_unit();
        rt::watch();
    }

    fn begin_pair(&mut self, pair: u32, s: &Self::State) {
        self.nested.push(rt::nest(s.level));
        self.depths.insert(pair, Depth { unit: self.units.len(), level: s.level, before: rt::level_reads(), read: false });
    }

    fn end_pair(&mut self, pair: u32) {
        if let Some(outer) = self.nested.pop() {
            rt::unnest(outer);
        }
        if let Some(depth) = self.depths.get_mut(&pair) {
            depth.read = rt::level_reads() != depth.before;
        }
    }

    fn reached(&mut self, pair: u32, s: &Self::State, root: bool) -> std::result::Result<(), Stop> {
        let depends = self.depths.get(&pair).is_some_and(|depth| {
            (root || depth.unit != self.units.len()) && depth.level != s.level && depth.read
        });
        if depends { Err(Stop::Refused(LEVEL)) } else { Ok(()) }
    }
}
