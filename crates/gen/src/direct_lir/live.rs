//! Temporal tables and infallible state and transition atoms
use super::{
    BlockBuilder, Model, ModuleBuilder, Pass, R, StagedLocal, Ty, U32, Val, Values, array, refuse,
};
use crate::liveness::LiveCode;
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
    if l.state.iter().any(|(_, checks)| !checks.is_empty())
        || l.step.iter().any(|(_, _, checks)| !checks.is_empty())
        || l.effectful.is_some()
    {
        return refuse("fallible or effectful temporal atom");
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
                let active = |k: usize| match name {
                    "live_init" => l.inits.iter().any(|(_, i)| *i == k),
                    "live_tableau" => {
                        l.init_only.get(k) != Some(&true) && l.tableau_atoms.contains(&k)
                    }
                    _ => true,
                };
                let roots: Vec<_> = l
                    .state
                    .iter()
                    .enumerate()
                    .filter(|(k, _)| active(*k))
                    .map(|(_, (h, _))| h.as_str())
                    .collect();
                let vars = Values::bind(
                    &mut b,
                    s.get(),
                    &crate::emit::needed(&l.state_stmts, &roots),
                )?;
                for (k, (h, _)) in l.state.iter().enumerate() {
                    let only = l.init_only.get(k) == Some(&true);
                    if !active(k) {
                        continue;
                    }
                    let mut cond = vars.cond(h)?;
                    if only && let Some(init) = &init {
                        cond = init.get().and(cond)?;
                    }
                    set(&mut b, &bits, k, cond)?;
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
            for (k, (stmts, h, _)) in l.step.iter().enumerate() {
                let body = |b: &mut BlockBuilder<'_, '_>| {
                    let vars = Values::transition(
                        b,
                        s.get(),
                        Some(t.get()),
                        &crate::emit::needed(stmts, &[h]),
                    )?;
                    set(b, &bits, k, vars.cond(h)?)
                };
                if l.real_only.get(k) == Some(&true) {
                    b.if_then(real.get(), body)?
                } else {
                    b.block(body)?
                }
            }
            b.ret(Val::u32(0))
        })?;
        for name in ["live_step_fault", "live_atom_fault"] {
            live.func(name, U32, |f| {
                f.param("s", array(words), Pass::Ref)?;
                f.param("t", array(words), Pass::Ref)?;
                if name == "live_atom_fault" {
                    f.param("k", U32, Pass::Value)?;
                }
                f.body().ret(Val::u32(0))
            })?;
        }
        Ok(())
    })
}
