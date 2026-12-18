//! Temporal tables and state and transition atoms
use super::{
    BlockBuilder, Model, ModuleBuilder, Pass, R, StagedLocal, Ty, U32, Val, Values, array, refuse,
};
use crate::{
    liveness::{AtomChecks, LiveCode},
    plan::{self, FaultStage, Step},
};
use warpspec_abi::FaultKind;
fn code(k: usize) -> R<Val> {
    u32::try_from(k + 1)
        .map(Val::u32)
        .map_err(|_| super::BuildError::InvalidMeta("too many temporal atoms".into()))
}
fn check(
    b: &mut BlockBuilder<'_, '_>,
    v: &Values,
    checks: &AtomChecks,
    atom: Option<usize>,
) -> R<()> {
    for (ok, kind) in checks {
        let failure = match atom {
            Some(k) => code(k)?,
            None => Val::u32(FaultKind::new(plan::fault_cause(*kind), FaultStage::Next).to_code()),
        };
        b.guard(v.cond(ok)?, |b| b.ret(failure))?;
    }
    Ok(())
}

fn schedule(
    b: &mut BlockBuilder<'_, '_>,
    l: &LiveCode,
    vars: &Values,
    bits: &StagedLocal,
    steps: &[Step<'_>],
) -> R<()> {
    // checks read locals only, so revisiting a successful literal cannot repeat an effect
    let atom = |b: &mut BlockBuilder<'_, '_>, k: usize| {
        let (h, checks) = &l.state[k];
        check(b, vars, checks, Some(k))?;
        set(b, bits, k, vars.cond(h)?)
    };
    for step in steps {
        match *step {
            Step::Atom(k) => atom(b, k)?,
            Step::Node(node, last) => {
                let reached = b.let_val("reached", Val::bool(true))?;
                for (j, &lit) in node[..=last].iter().enumerate() {
                    let k = (lit >> 1) as usize;
                    b.if_then(reached.get(), |b| {
                        if !l.state[k].1.is_empty() {
                            atom(b, k)?;
                        }
                        if j < last {
                            let bit = bits
                                .get()
                                .index(Val::u64(k as u64 / 64))?
                                .shift_right(Val::u64(k as u64 % 64))?
                                .bit_and(Val::u64(1))?;
                            b.assign_local(&reached, bit.eq(Val::u64(u64::from(lit & 1)))?)?;
                        }
                        Ok(())
                    })?;
                }
            }
        }
    }
    Ok(())
}
use std::collections::BTreeMap;
use warpspec_lir::ir::Table::{self, Bool, Int, List, Str};

fn tables(l: &LiveCode, view: bool) -> BTreeMap<String, Table> {
    let numbers = |xs: &[u32]| List(xs.iter().map(|&x| Int(x.into())).collect());
    let indices = |xs: &[usize]| List(xs.iter().map(|&x| Int(x as u64)).collect());
    let pairs = |xs: &[(String, usize)]| {
        List(
            xs.iter()
                .map(|(s, k)| List(vec![Str(s.clone()), Int(*k as u64)]))
                .collect(),
        )
    };
    let mut tables = BTreeMap::new();
    tables.insert(
        "atom_names".into(),
        List(l.names.iter().cloned().map(Str).collect()),
    );
    tables.insert("init".into(), pairs(&l.inits));
    tables.insert("action".into(), pairs(&l.actions));
    tables.insert(
        "fair".into(),
        List(
            l.fair
                .iter()
                .map(|f| {
                    List(vec![
                        Bool(f.strong),
                        Int(f.enabled as u64),
                        Int(f.step as u64),
                    ])
                })
                .collect(),
        ),
    );
    tables.insert(
        "solutions".into(),
        List(
            l.solutions
                .iter()
                .map(|s| {
                    List(vec![
                        numbers(&s.action),
                        numbers(&s.state),
                        Int(s.init_nodes as u64),
                        List(s.nodes.iter().map(|n| numbers(n)).collect()),
                    ])
                })
                .collect(),
        ),
    );
    tables.insert(
        "checks".into(),
        List(
            l.checks
                .iter()
                .map(|(name, t)| {
                    let nodes = t
                        .nodes
                        .iter()
                        .map(|n| List(vec![Bool(n.init), numbers(&n.lits), indices(&n.succ)]))
                        .collect();
                    let accept = t.accept.iter().map(|a| indices(a)).collect();
                    List(vec![Str(name.clone()), List(nodes), List(accept)])
                })
                .collect(),
        ),
    );
    let sinks = if l.checks.iter().any(|(_, t)| t.safety_sink.is_some()) {
        l.checks
            .iter()
            .map(|(_, t)| Int(t.safety_sink.map_or(u64::from(u32::MAX), |x| x as u64)))
            .collect()
    } else {
        vec![]
    };
    tables.insert("safety_sinks".into(), List(sinks));
    if view {
        tables.insert("tableau_atoms".into(), indices(&l.tableau_atoms));
    }
    tables
}
fn set(b: &mut BlockBuilder<'_, '_>, bits: &StagedLocal, k: usize, cond: Val) -> R<()> {
    let w = bits.place().index(Val::u64(k as u64 / 64))?;
    b.if_then(cond, |b| {
        b.assign(w.clone(), w.get().bit_or(Val::u64(1 << (k % 64)))?)
    })
}
pub(super) fn build(out: &mut ModuleBuilder, m: &Model, words: u64) -> R<()> {
    let l = &m.live;
    if l.effectful.is_some() {
        return refuse("temporal effects require TLC evaluation order");
    }
    let ns = l.state.len() as u64;
    let ne = l.step.len() as u64;
    out.build_live(ns, ne, tables(l, m.view.is_some()), |live| {
        for name in ["live_state", "live_init", "live_tableau"] {
            if name == "live_tableau" && m.view.is_none() {
                continue;
            }
            live.func(name, U32, |f| {
                let s = f.param("s", array(words), Pass::Ref)?;
                let init = if name == "live_state" {
                    Some(f.param("init", Ty::Bool, Pass::Value)?)
                } else {
                    None
                };
                let bits = f.param("out", array(ns.div_ceil(64).max(1)), Pass::RefMut)?;
                let mut b = f.body();
                let mut indices = vec![];
                let (initial, other) = plan::state_steps(l);
                let mut table = vec![];
                match name {
                    "live_init" => {
                        for &(_, k) in &l.inits {
                            if !indices.contains(&k) {
                                indices.push(k);
                            }
                        }
                    }
                    "live_tableau" => {
                        indices.clone_from(&l.tableau_atoms);
                        for sol in &l.solutions {
                            for node in &sol.nodes {
                                plan::push_node(&mut table, node, &|k| {
                                    indices.contains(&k) && !l.state[k].1.is_empty()
                                });
                            }
                        }
                    }
                    _ => {
                        indices.extend((0..l.state.len()).filter(|&k| l.state[k].1.is_empty()));
                        for step in initial.iter().chain(&other) {
                            match *step {
                                Step::Atom(k) => indices.push(k),
                                Step::Node(xs, last) => {
                                    indices.extend(xs[..=last].iter().map(|x| (x >> 1) as usize))
                                }
                            }
                        }
                        indices.sort_unstable();
                        indices.dedup();
                    }
                }
                let roots: Vec<_> = indices
                    .iter()
                    .flat_map(|&k| {
                        let (h, checks) = &l.state[k];
                        std::iter::once(h.as_str()).chain(checks.iter().map(|(c, _)| c.as_str()))
                    })
                    .collect();
                let vars = Values::bind(&mut b, s.get(), &plan::needed(&l.state_stmts, &roots))?;
                for k in indices {
                    let (h, checks) = &l.state[k];
                    if name == "live_init" {
                        check(&mut b, &vars, checks, Some(k))?;
                    } else if !checks.is_empty() {
                        continue;
                    }
                    let mut cond = vars.cond(h)?;
                    if l.init_only.get(k) == Some(&true) {
                        if let Some(init) = &init {
                            cond = init.get().and(cond)?;
                        } else if name == "live_tableau" && table.is_empty() {
                            continue;
                        }
                    }
                    set(&mut b, &bits, k, cond)?;
                }
                if let Some(init) = init {
                    if !initial.is_empty() || !other.is_empty() {
                        b.if_else(
                            init.get(),
                            |b| schedule(b, l, &vars, &bits, &initial),
                            |b| schedule(b, l, &vars, &bits, &other),
                        )?;
                    }
                } else {
                    schedule(&mut b, l, &vars, &bits, &table)?;
                }
                b.ret(Val::u32(0))
            })?;
        }
        live.func("live_step", U32, |f| {
            let s = f.param("s", array(words), Pass::Ref)?;
            let t = f.param("t", array(words), Pass::Ref)?;
            let real = f.param("real", Ty::Bool, Pass::Value)?;
            let bits = f.param("out", array(ne.div_ceil(64).max(1)), Pass::RefMut)?;
            let mut b = f.body();
            for k in plan::step_order(l).0 {
                let (stmts, h, checks) = &l.step[k];
                let roots: Vec<_> = std::iter::once(h.as_str())
                    .chain(checks.iter().map(|(c, _)| c.as_str()))
                    .collect();
                let body = |b: &mut BlockBuilder<'_, '_>| {
                    let vars = Values::transition(
                        b,
                        s.get(),
                        Some(t.get()),
                        &plan::needed(stmts, &roots),
                    )?;
                    check(b, &vars, checks, Some(k))?;
                    set(b, &bits, k, vars.cond(h)?)
                };
                if let Some(enabled) = l.step_guards[k] {
                    // live_state owns the guard's faults; a failed guard cannot reach the step
                    let (h, checks) = &l.state[enabled];
                    let roots: Vec<_> = std::iter::once(h.as_str())
                        .chain(checks.iter().map(|(c, _)| c.as_str()))
                        .collect();
                    let vars =
                        Values::bind(&mut b, s.get(), &plan::needed(&l.state_stmts, &roots))?;
                    let mut reached = vars.cond(h)?;
                    for (ok, _) in checks {
                        reached = reached.and(vars.cond(ok)?)?;
                    }
                    b.if_then(reached, body)?
                } else if l.real_only.get(k) == Some(&true) {
                    b.if_then(real.get(), body)?
                } else {
                    b.block(body)?
                }
            }
            b.ret(Val::u32(0))
        })?;
        for name in ["live_step_fault", "live_atom_fault"] {
            live.func(name, U32, |f| {
                let s = f.param("s", array(words), Pass::Ref)?;
                let t = f.param("t", array(words), Pass::Ref)?;
                let which = if name == "live_atom_fault" {
                    Some(f.param("k", U32, Pass::Value)?)
                } else {
                    None
                };
                let mut b = f.body();
                let fault = |b: &mut BlockBuilder<'_, '_>,
                             stmts: &[crate::stage::Stmt],
                             checks: &AtomChecks| {
                    let roots: Vec<_> = checks.iter().map(|(c, _)| c.as_str()).collect();
                    let vars = Values::transition(
                        b,
                        s.get(),
                        Some(t.get()),
                        &plan::needed(stmts, &roots),
                    )?;
                    check(b, &vars, checks, None)
                };
                if let Some(k) = which {
                    for (i, (stmts, checks)) in l
                        .state
                        .iter()
                        .map(|(_, c)| (&l.state_stmts, c))
                        .chain(l.step.iter().map(|(st, _, c)| (st, c)))
                        .enumerate()
                    {
                        if !checks.is_empty() {
                            b.if_then(k.get().eq(code(i)?.wrapping_sub(Val::u32(1))?)?, |b| {
                                fault(b, stmts, checks)
                            })?;
                        }
                    }
                } else {
                    let (order, actions) = plan::step_order(l);
                    for &k in &order[..actions] {
                        let (st, _, c) = &l.step[k];
                        fault(&mut b, st, c)?;
                    }
                }
                b.ret(Val::u32(0))
            })?;
        }
        Ok(())
    })
}
