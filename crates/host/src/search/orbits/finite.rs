//! The finite counterexample TLC's liveness step meets on a search by orbits
//!
//! A compiled search under SYMMETRY records no graph of orbits. Once an error ends it, or a
//! finite counterexample on every state follows it, this builds TLC's graph of orbits and
//! tableau nodes again from the states the search kept, in the order TLC built it

use std::collections::HashMap;
use std::collections::hash_map::Entry;
use std::marker::PhantomData;

use color_eyre::eyre::{Report, Result};
use warpspec_tableau::tlc_graph::{Expand, TlcGraph};
use warpspec_tableau::tlc_schedule::{Particle, Solution};

use super::super::frontier::Discovered;
use super::super::lineage::Lineage;
use super::super::visited::Visited;
use super::{Before, distinct, scratch, successors, unsettled};
use crate::check_order::{NextStateOutcome, walk_next_state_solutions};
use crate::generated::{Fp128, LiveMeta, Spec};
use crate::liveness::safety_solutions;

/// The last discovery a search by orbits stepped from, and the successors it kept of it
pub(in crate::search) struct LastStep<'a, P: Spec> {
    pub index: usize,
    pub state: &'a P::St,
    pub initial: bool,
    pub kept: &'a [(u32, P::St)],
}

/// Where a path through orbits first ended a tableau
pub(in crate::search) enum Finite {
    Never,
    /// On the step from a discovery before the last one
    Earlier,
    /// On the last step: the check, and the discoveries of the path
    Last { check: usize, path: Vec<u32> },
}

enum Halt {
    /// An evaluation raised
    Raised,
    Failed(Report),
}

impl From<Report> for Halt {
    fn from(e: Report) -> Self {
        Self::Failed(e)
    }
}

/// The first path through orbits that ended a tableau
pub(in crate::search) struct Ended {
    /// The discovery whose step ended it
    pub row: usize,
    pub check: usize,
    /// The discoveries on it
    pub path: Vec<u32>,
}

/// One check a finite behavior can violate, with TLC's graph for it
struct Tracked {
    check: usize,
    solution: usize,
    graph: TlcGraph,
}

/// TLC's graphs of orbits for the checks a finite behavior can violate
struct Graphs<'a, P: Spec> {
    states: &'a Discovered<P>,
    graphs: Vec<Tracked>,
    orbits: Orbits<'a, P>,
}

impl<'a, P: Spec> Graphs<'a, P> {
    /// The graphs as Init leaves them, with the first `roots` discoveries
    fn new(states: &'a Discovered<P>, table: &'a Visited, roots: usize) -> Result<Self> {
        let live = &P::meta().live;
        let mut graphs: Vec<Tracked> = safety_solutions(live)
            .into_iter()
            .map(|(check, solution)| Tracked { check, solution, graph: TlcGraph::of(&tableau(live, check)) })
            .collect();
        graphs.sort_by_key(|g| g.solution);
        let mut orbits = Orbits::<P> { table, unmet: HashMap::new(), first_unmet: states.len(), particles: Vec::new(), bits: scratch::<P>(), spec: PhantomData };
        for id in 0..roots {
            let s = states.get(id)?;
            for g in &mut graphs {
                orbits.on(&g.graph);
                g.graph.add_init(&mut orbits, u32::try_from(id)?, &s).map_err(Halt::report)?;
            }
        }
        Ok(Self { states, graphs, orbits })
    }

    /// Steps from discoveries `0..rows`, up to the first path that ends a tableau
    fn expand(&mut self, rows: usize) -> Result<Option<Ended>> {
        for row in 0..rows {
            let s = self.states.get(row)?;
            let (next, _) = successors::<P>(&s)?;
            let next = self.orbits.numbered(&distinct::<P>(next.into_iter(), &s))?;
            for g in &mut self.graphs {
                if let Some(path) = self.orbits.step(&mut g.graph, row, &next).map_err(Halt::report)? {
                    return Ok(Some(Ended { row, check: g.check, path }));
                }
            }
        }
        Ok(None)
    }
}

/// The first path through orbits that ends a tableau in a search that stepped from every
/// discovery, `roots` of them initial
pub(in crate::search) fn first<P: Spec>(states: &Discovered<P>, table: &Visited, roots: usize) -> Result<Option<Ended>> {
    Graphs::<P>::new(states, table, roots)?.expand(states.len())
}

/// Steps TLC's graphs from each discovery before `last`, `roots` of them initial, and
/// then makes `last`
pub(in crate::search) fn finite<P: Spec>(
    states: &Discovered<P>,
    table: &Visited,
    roots: usize,
    last: &LastStep<'_, P>,
) -> Result<Finite> {
    if !P::meta().live.has_safety_temporal() {
        return Ok(Finite::Never);
    }
    let mut met = Graphs::<P>::new(states, table, roots)?;
    if met.expand(last.index)?.is_some() {
        return Ok(Finite::Earlier);
    }
    let Graphs { graphs, orbits, .. } = &mut met;
    let next = distinct::<P>(last.kept.iter().map(|(_, t)| *t), last.state);
    let numbered = orbits.numbered(&next)?;
    let walked = walk_next_state_solutions::<P, _>(last.state, last.initial, &next, |solution| {
        for g in graphs.iter_mut().filter(|g| g.solution == solution) {
            match orbits.step(&mut g.graph, last.index, &numbered) {
                Ok(None) => {}
                Ok(Some(path)) => return Ok(Some(Finite::Last { check: g.check, path })),
                // the error that stopped the search raises again, and no violation follows it
                Err(Halt::Raised) => return Ok(Some(Finite::Never)),
                Err(Halt::Failed(e)) => return Err(e),
            }
        }
        Ok(None)
    })?;
    Ok(match walked {
        NextStateOutcome::Early(finite) => finite,
        NextStateOutcome::Ok | NextStateOutcome::Atom(_) => Finite::Never,
    })
}

/// Whether `path` is a behavior that violates `check`. A step through orbits that did not find
/// the state kept for its orbit may belong to none
pub(in crate::search) fn ends_badly<P: Spec>(states: &Discovered<P>, lineage: &Lineage, check: usize, path: &[u32]) -> Result<bool> {
    let mut scratch_bytes = Vec::new();
    for step in path.windows(2) {
        let parent = lineage.step_of(u64::from(step[1]), &mut scratch_bytes)?.map(|(parent, _)| parent);
        if step[0] != step[1] && parent != Some(u64::from(step[0])) {
            return Ok(false);
        }
    }
    let live = &P::meta().live;
    let (_, nodes, _) = live.checks[check];
    let mut bits = scratch::<P>();
    let mut met: Option<Vec<bool>> = None;
    for &id in path {
        let s = states.get(id as usize)?;
        let mut open: Vec<usize> = match &met {
            None => (0..nodes.len()).filter(|&n| nodes[n].0).collect(),
            Some(met) => (0..nodes.len()).filter(|&n| met[n]).flat_map(|n| nodes[n].2.iter().map(|&m| m as usize)).collect(),
        };
        let mut here = vec![false; nodes.len()];
        while let Some(n) = open.pop() {
            // a predicate that raises gives its node no run, as TLC never got past it
            if !here[n] && matches!(holds::<P>(nodes[n].1, &s, &mut bits), Ok(true)) {
                here[n] = true;
                open.extend(nodes[n].2.iter().map(|&m| m as usize));
            }
        }
        met = Some(here);
    }
    Ok(met.is_some_and(|met| met.get(live.safety_sinks[check] as usize).copied().unwrap_or(false)))
}

/// The tableau of `check` as TLC's graph steps it, its initial nodes first
fn tableau(live: &'static LiveMeta, check: usize) -> Solution {
    let (_, nodes, _) = live.checks[check];
    let sink = live.safety_sinks[check] as usize;
    let mut order: Vec<usize> = (0..nodes.len()).collect();
    order.sort_by_key(|&n| !nodes[n].0);
    let mut place = vec![0u32; nodes.len()];
    for (at, &n) in (0u32..).zip(&order) {
        place[n] = at;
    }
    let particle = |&n: &usize| Particle {
        lits: nodes[n].1.to_vec(),
        blocked: false,
        next: nodes[n].2.iter().map(|&m| place[m as usize]).collect(),
        accepting: n == sink,
    };
    Solution {
        action: Vec::new(),
        action_checks: Vec::new(),
        state: Vec::new(),
        init_nodes: 0,
        nodes: Vec::new(),
        particles: order.iter().map(particle).collect(),
        init_particles: nodes.iter().filter(|n| n.0).count(),
        safety_checks: vec![check],
    }
}

/// Whether every literal of a node holds on `s`, read in order up to the first that does not
fn holds<P: Spec>(lits: &[u32], s: &P::St, bits: &mut [u64]) -> Result<bool, Halt> {
    bits.fill(0);
    let raised = P::live_state(s, false, bits);
    for &l in lits {
        let atom = l >> 2;
        if raised == atom + 1 {
            return Err(Halt::Raised);
        }
        if ((bits[atom as usize / 64] >> (atom % 64)) & 1 != 0) != (l & 1 != 0) {
            return Ok(false);
        }
    }
    Ok(true)
}

impl Halt {
    fn report(self) -> Report {
        match self {
            Self::Raised => unsettled::<()>(&Before::Failed),
            Self::Failed(e) => e,
        }
    }
}

/// The orbits as TLC's graph numbers them: the search's discoveries, then those a stopped
/// expansion never reached
struct Orbits<'a, P: Spec> {
    table: &'a Visited,
    unmet: HashMap<Fp128, u32>,
    first_unmet: usize,
    /// The literals of each particle of the graph stepped
    particles: Vec<Vec<u32>>,
    bits: Vec<u64>,
    spec: PhantomData<fn() -> P>,
}

impl<P: Spec> Orbits<'_, P> {
    fn on(&mut self, graph: &TlcGraph) {
        self.particles = graph.particles().iter().map(|p| p.lits.clone()).collect();
    }

    fn number(&mut self, s: &P::St) -> Result<u32> {
        let key = self.table.key::<P>(s);
        if let Some(id) = self.table.find(key)? {
            return Ok(u32::try_from(id)?);
        }
        let next = self.first_unmet + self.unmet.len();
        Ok(match self.unmet.entry(key) {
            Entry::Occupied(id) => *id.get(),
            Entry::Vacant(new) => *new.insert(u32::try_from(next)?),
        })
    }

    fn numbered(&mut self, next: &[P::St]) -> Result<Vec<(u32, P::St)>> {
        next.iter().map(|t| Ok((self.number(t)?, *t))).collect()
    }

    /// TLC's step from discovery `id` on `graph`, and the path of a violation it met
    fn step(&mut self, graph: &mut TlcGraph, id: usize, next: &[(u32, P::St)]) -> Result<Option<Vec<u32>>, Halt> {
        self.on(graph);
        let id = u32::try_from(id).map_err(|e| Halt::Failed(e.into()))?;
        let mut held = Vec::with_capacity(next.len());
        for (_, t) in next {
            let on_state: Vec<bool> = (0..self.particles.len())
                .map(|p| holds::<P>(&self.particles[p], t, &mut self.bits))
                .collect::<Result<_, _>>()?;
            held.push(on_state);
        }
        graph.add_next(self, id, next, |at, particle| held[at][particle as usize])
    }
}

impl<P: Spec> Expand for Orbits<'_, P> {
    type State = P::St;
    type Err = Halt;

    fn grow(&mut self) -> Result<(), Halt> {
        Ok(())
    }

    fn full(&mut self) -> Halt {
        Halt::Failed(crate::HostStop::unsupported("a graph of orbits past 2^32 nodes").into())
    }

    fn consistent(&mut self, p: u32, _: u32, s: &P::St) -> Result<bool, Halt> {
        holds::<P>(&self.particles[p as usize], s, &mut self.bits)
    }

    // [`super::before`] read these checks on every state a revisit can start from
    fn check_state(&mut self, _: u32, _: &P::St) -> Result<(), Halt> {
        Ok(())
    }

    fn check_action(&mut self, _: u32, _: u32, _: &P::St, _: &P::St) -> Result<(), Halt> {
        Ok(())
    }

    fn actions(&mut self) -> Result<usize, Halt> {
        Ok(1)
    }

    fn next_states(&mut self, _: usize, s: &P::St) -> Result<Vec<P::St>, Halt> {
        match successors::<P>(s)? {
            (next, false) => Ok(next),
            (_, true) => Err(Halt::Raised),
        }
    }

    fn kept(&mut self, _: &P::St, t: &P::St) -> Result<Option<u32>, Halt> {
        Ok(Some(self.number(t)?))
    }
}
