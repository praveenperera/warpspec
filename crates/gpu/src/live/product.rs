//! Fair accepting cycles in the product of the graph and a check's tableau: reachability,
//! components by coloring with trimming, and the lasso found in one

use warpspec_lir::meta::{Check, LiveMeta, ModelMeta};
use warpspec_trace::Lasso;

use crate::abi::{
    F_CYCLIC, HERE, NEED_ACCEPT, NEED_ANY_EDGE, NEED_CELL, NEED_DISABLED, NEED_TAKEN, NONE,
    P_ACTIVE, P_AGAIN, P_CHANGED, P_CUR, P_FOUND, P_HIT, P_HIT_U, P_HIT_V, P_NODES, P_ROOT,
    P_START, fair_bit, flag_words,
};
use crate::error::LiveError;
use crate::live::record::Order;
use crate::live::tableau::BAND_EDGES;
use crate::live::validate::validate_lasso;
use crate::live::{LiveDevice, ProductWalk, Sweep, SweepArgs, checker};

#[derive(Clone, Copy, Debug)]
pub(super) struct Band {
    pub(super) states: (u32, u32),
    pub(super) edges: (u32, u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Need {
    Accept(u32),
    Disabled(u32),
    Taken(u32),
    AnyEdge,
    Cell(u32),
}

impl Need {
    fn code(self) -> (u32, u32) {
        match self {
            Need::Accept(i) => (NEED_ACCEPT, i),
            Need::Disabled(j) => (NEED_DISABLED, j),
            Need::Taken(j) => (NEED_TAKEN, j),
            Need::AnyEdge => (NEED_ANY_EDGE, 0),
            Need::Cell(v) => (NEED_CELL, v),
        }
    }
}

pub(super) struct State<'a, D: LiveDevice> {
    pub(super) dev: &'a mut D,
    pub(super) meta: &'a ModelMeta,
    pub(super) live: &'a LiveMeta,
    pub(super) n: u32,
    pub(super) m: u32,
    pub(super) n_init: u32,
    pub(super) kept_id: Vec<usize>,
    pub(super) levels: Vec<Band>,
    pub(super) bands: Vec<Band>,
    pub(super) launches: u64,
}

impl<D: LiveDevice> State<'_, D> {
    fn sweep_batch(&mut self, c: usize, sweeps: &[(Sweep, SweepArgs)]) -> Result<(), LiveError> {
        let non_empty: Vec<(Sweep, SweepArgs)> =
            sweeps.iter().copied().filter(|(_, a)| a.n > 0).collect();
        if non_empty.is_empty() {
            return Ok(());
        }
        self.dev.run_sweeps(c, &non_empty)?;
        self.launches += non_empty.len() as u64;
        Ok(())
    }

    fn over_states(&mut self, c: usize, sweep: Sweep, base: SweepArgs) -> Result<(), LiveError> {
        let n = if sweep == Sweep::ReachInit {
            self.n_init
        } else {
            self.n
        };
        self.sweep_batch(
            c,
            &[(
                sweep,
                SweepArgs {
                    lo: 0,
                    n: u64::from(n),
                    ..base
                },
            )],
        )
    }

    fn over_edges(&mut self, c: usize, sweep: Sweep, base: SweepArgs) -> Result<(), LiveError> {
        let n = u64::from(self.n) + u64::from(self.m);
        self.sweep_batch(c, &[(sweep, SweepArgs { lo: 0, n, ..base })])
    }

    fn fixpoint(&mut self, c: usize, sweep: Sweep, order: Order) -> Result<(), LiveError> {
        loop {
            self.dev.write_pctl(P_CHANGED, 0)?;
            let mut batch = Vec::with_capacity(self.bands.len() * 2);
            let push_band = |batch: &mut Vec<(Sweep, SweepArgs)>, band: Band, n_states: u32| {
                let stutter = SweepArgs {
                    lo: u64::from(band.states.0),
                    n: u64::from(band.states.1 - band.states.0),
                    ..SweepArgs::default()
                };
                // Real edges follow the n stuttering ones.
                let real = SweepArgs {
                    lo: u64::from(n_states) + u64::from(band.edges.0),
                    n: u64::from(band.edges.1 - band.edges.0),
                    ..SweepArgs::default()
                };
                match order {
                    Order::Up => {
                        batch.push((sweep, stutter));
                        batch.push((sweep, real));
                    }
                    Order::Down => {
                        batch.push((sweep, real));
                        batch.push((sweep, stutter));
                    }
                }
            };
            match order {
                Order::Up => {
                    for &band in &self.bands {
                        push_band(&mut batch, band, self.n);
                    }
                }
                Order::Down => {
                    for &band in self.bands.iter().rev() {
                        push_band(&mut batch, band, self.n);
                    }
                }
            }
            self.sweep_batch(c, &batch)?;
            if self.dev.read_pctl(P_CHANGED)? == 0 {
                return Ok(());
            }
        }
    }

    pub(super) fn bands_push(&mut self, level: Band) {
        self.levels.push(level);
        match self.bands.last_mut() {
            Some(b)
                if u64::from(b.edges.1 - b.edges.0) + u64::from(b.states.1 - b.states.0)
                    < BAND_EDGES =>
            {
                b.states.1 = level.states.1;
                b.edges.1 = level.edges.1;
            }
            _ => self.bands.push(level),
        }
    }
}

pub(super) fn check<D: LiveDevice>(
    run: &mut State<D>,
    c: usize,
    chk: &Check,
) -> Result<(Option<(Lasso, ProductWalk)>, u64), LiveError> {
    run.dev.prepare_check(c, chk)?;
    let base = SweepArgs::default();

    run.over_states(c, Sweep::ReachInit, base)?;
    run.fixpoint(c, Sweep::ReachStep, Order::Up)?;
    run.over_states(c, Sweep::LabInit, base)?;
    let nodes = u64::from(run.dev.read_pctl(P_NODES)?);
    if nodes == 0 {
        return Ok((None, 0));
    }

    loop {
        // Decompose every active work set into strongly connected components.
        loop {
            if !trim(run, c)? {
                break;
            }
            run.over_states(c, Sweep::ColInit, base)?;
            run.fixpoint(c, Sweep::ColStep, Order::Up)?;
            run.over_states(c, Sweep::MarkInit, base)?;
            run.fixpoint(c, Sweep::MarkStep, Order::Down)?;
            run.dev.write_pctl(P_ACTIVE, 0)?;
            run.over_states(c, Sweep::Settle, base)?;
            if run.dev.read_pctl(P_ACTIVE)? == 0 {
                break;
            }
        }

        run.dev.clear_flags()?;
        run.over_states(c, Sweep::FlagsCell, base)?;
        run.over_edges(c, Sweep::FlagsEdge, base)?;
        run.dev.write_pctl(P_FOUND, NONE)?;
        run.dev.write_pctl(P_AGAIN, 0)?;
        run.over_states(c, Sweep::Verdict, base)?;
        let found = run.dev.read_pctl(P_FOUND)?;
        if found != NONE {
            return Ok((Some(lasso(run, c, chk, found)?), nodes));
        }
        if run.dev.read_pctl(P_AGAIN)? == 0 {
            return Ok((None, nodes));
        }
        run.dev.write_pctl(P_ACTIVE, 0)?;
        run.over_states(c, Sweep::Prune, base)?;
        if run.dev.read_pctl(P_ACTIVE)? == 0 {
            return Ok((None, nodes));
        }
    }
}

fn trim<D: LiveDevice>(run: &mut State<D>, c: usize) -> Result<bool, LiveError> {
    let states = SweepArgs {
        lo: 0,
        n: u64::from(run.n),
        ..SweepArgs::default()
    };
    let edges = SweepArgs {
        lo: 0,
        n: u64::from(run.n) + u64::from(run.m),
        ..SweepArgs::default()
    };
    loop {
        run.dev.write_pctl(P_CHANGED, 0)?;
        run.dev.write_pctl(P_ACTIVE, 0)?;
        run.sweep_batch(
            c,
            &[
                (Sweep::TrimInit, states),
                (Sweep::TrimEdge, edges),
                (Sweep::TrimCell, states),
            ],
        )?;
        if run.dev.read_pctl(P_ACTIVE)? == 0 {
            return Ok(false);
        }
        if run.dev.read_pctl(P_CHANGED)? == 0 {
            return Ok(true);
        }
    }
}

pub(super) fn lasso<D: LiveDevice>(
    run: &mut State<D>,
    c: usize,
    chk: &Check,
    root: u32,
) -> Result<(Lasso, ProductWalk), LiveError> {
    let k = chk.nodes.len() as u32;
    let n_acc = chk.accept.len() as u32;
    let base = SweepArgs::default();
    run.dev.write_pctl(P_ROOT, root)?;
    run.dev.write_pctl(P_START, NONE)?;
    run.over_states(c, Sweep::Start, base)?;
    let start = run.dev.read_pctl(P_START)?;
    let cells = u64::from(run.n) * u64::from(k);
    if u64::from(start) >= cells {
        return Err(checker(format!(
            "the liveness pass reported an out-of-range lasso start cell {start} (cells {cells})"
        )));
    }

    let mut stem = vec![start];
    let mut v = start;
    while run.dev.read_reach(v)? != 1 {
        if stem.len() as u64 > cells {
            return Err(checker(
                "the liveness pass's reachability parents form a cycle",
            ));
        }
        v = run.dev.read_par(v)?;
        if u64::from(v) >= cells {
            return Err(checker(format!(
                "the liveness pass reported an out-of-range parent cell {v} (cells {cells})"
            )));
        }
        stem.push(v);
    }
    stem.reverse();

    let fw = flag_words(n_acc as usize, run.live.fair.len())?;
    let flags = run.dev.read_flags(root, fw)?;
    let flag = |b: u32| flags[(b / 32) as usize] >> (b % 32) & 1 != 0;
    let mut needs: Vec<Need> = (0..n_acc).map(Need::Accept).collect();
    for (j, f) in run.live.fair.iter().enumerate() {
        let j = j as u32;
        if flag(fair_bit(n_acc, j, 2)) {
            needs.push(Need::Taken(j));
        } else if !f.strong {
            needs.push(Need::Disabled(j));
        }
    }
    if !flag(F_CYCLIC) {
        return Err(checker(
            "the liveness pass reported a component with no internal edge",
        ));
    }

    let mut cycle = vec![start];
    for need in needs {
        let cur = *cycle.last().expect("nonempty");
        cycle.extend(seek(run, c, k, cur, need)?);
    }
    if cycle.len() == 1 {
        cycle.extend(seek(run, c, k, start, Need::AnyEdge)?);
    }
    let cur = *cycle.last().expect("nonempty");
    cycle.extend(seek(run, c, k, cur, Need::Cell(start))?);

    let label = run.dev.backend_label();
    if let Err(e) = validate_lasso(run, chk, &run.live.fair, &stem, &cycle)? {
        return Err(checker(format!(
            "the {label} liveness pass found an invalid lasso: {e}"
        )));
    }
    let walk = product_walk(run, chk, &stem, &cycle)?;
    let state = |v: &u32| v / k;
    let (stem, cycle): (Vec<u32>, Vec<u32>) = (
        stem.iter().map(state).collect(),
        cycle.iter().map(state).collect(),
    );
    Ok((states(run, &stem, &cycle)?, walk))
}

/// The walk of a validated lasso, whose `stem` ends at the first cell of `cycle`, which ends
/// at its own first cell
fn product_walk<D: LiveDevice>(
    run: &State<D>,
    chk: &Check,
    stem: &[u32],
    cycle: &[u32],
) -> Result<ProductWalk, LiveError> {
    let k = chk.nodes.len() as u32;
    let close = stem.len() - 1;
    let ring = &cycle[..cycle.len() - 1];
    let nodes = stem[..close]
        .iter()
        .chain(ring)
        .map(|&v| Ok((run.dev.read_state_words(v / k, run.meta.words)?, v % k)))
        .collect::<Result<_, LiveError>>()?;
    let witnesses = chk
        .accept
        .iter()
        .map(|set| ring.iter().position(|&v| set.contains(&(v % k))))
        .map(|at| at.map(|i| close + i))
        .collect::<Option<_>>()
        .ok_or_else(|| checker("the cycle misses an acceptance set"))?;
    Ok(ProductWalk {
        nodes,
        close,
        witnesses,
    })
}

pub(super) fn states<D: LiveDevice>(
    run: &State<D>,
    stem: &[u32],
    cycle: &[u32],
) -> Result<Lasso, LiveError> {
    let w = run.meta.words;
    let words = |ids: &[u32]| -> Result<Vec<Vec<u64>>, LiveError> {
        let mut v = ids
            .iter()
            .map(|&s| run.dev.read_state_words(s, w))
            .collect::<Result<Vec<_>, _>>()?;
        v.dedup();
        Ok(v)
    };
    let mut cycle = words(cycle)?;
    while cycle.len() > 1 && cycle[0] == cycle[cycle.len() - 1] {
        cycle.pop();
    }
    let mut stem = words(stem)?;
    if stem.last().is_some_and(|s| Some(s) == cycle.first()) {
        stem.pop();
    }
    Ok(Lasso { stem, cycle })
}

fn seek<D: LiveDevice>(
    run: &mut State<D>,
    c: usize,
    k: u32,
    cur: u32,
    need: Need,
) -> Result<Vec<u32>, LiveError> {
    let (kind, x) = need.code();
    let base = SweepArgs {
        need: kind,
        need_x: x,
        ..SweepArgs::default()
    };
    run.dev.write_pctl(P_CUR, cur)?;
    run.dev.write_pctl(P_HIT, 0)?;
    run.over_states(c, Sweep::SeekInit, base)?;
    let mut round = 1u64;
    while run.dev.read_pctl(P_HIT)? == 0 {
        run.dev.write_pctl(P_CHANGED, 0)?;
        run.over_edges(c, Sweep::SeekStep, SweepArgs { round, ..base })?;
        if run.dev.read_pctl(P_HIT)? == 0 && run.dev.read_pctl(P_CHANGED)? == 0 {
            let label = run.dev.backend_label();
            return Err(checker(format!(
                "the {label} liveness pass's lasso search found no {need:?} in its component"
            )));
        }
        round += 1;
    }
    let (v, u) = (run.dev.read_pctl(P_HIT_V)?, run.dev.read_pctl(P_HIT_U)?);
    if u == HERE {
        return Ok(Vec::new());
    }
    let cells = u64::from(run.n) * u64::from(k);
    if u64::from(v) >= cells || u64::from(u) >= cells {
        let label = run.dev.backend_label();
        return Err(checker(format!(
            "the {label} liveness pass's seek returned out-of-range cells ({u}, {v}) (cells {cells})"
        )));
    }
    let mut path = vec![v];
    let mut x = u;
    while x != cur {
        if path.len() as u64 > cells {
            let label = run.dev.backend_label();
            return Err(checker(format!(
                "the {label} liveness pass's seek parents form a cycle"
            )));
        }
        path.push(x);
        x = run.dev.read_col(x)?;
        if u64::from(x) >= cells {
            let label = run.dev.backend_label();
            return Err(checker(format!(
                "the {label} liveness pass's seek parent {x} is out of range (cells {cells})"
            )));
        }
    }
    path.reverse();
    Ok(path)
}
