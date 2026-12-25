//! Delta minimization of a failing case: greedy shrinking under a predicate, which `fuzz diff`
//! sets to "the same checker comparison still fails on the same field"
//!
//! Each round lists the case's one-step shrinks, largest reduction first, and takes the first
//! that keeps the failure; it stops when none does or the test budget runs out. Two kinds of
//! case shrink:
//!
//! - a generated [`Spec`], node by node: whole actions, invariants, constraints, variables
//!   nothing reads and unused definitions go, guards and updates drop out, integer bounds
//!   narrow, nondeterministic initial values become one value, and any subexpression gives
//!   way to a plainer value or to a subexpression of its own of the same type
//! - any module and cfg as text ([`TextCase`]), as `fuzz minimize` reduces a FuzzTLA
//!   candidate: runs of module lines and cfg lines go, and integer literals halve

use std::collections::{BTreeSet, HashSet};
use std::sync::LazyLock;

use color_eyre::eyre::Result;
use regex::Regex;

use super::spec::{Env, Expr, Init, Kind, Site, Spec, Ty, Update, default_value};

/// A case the minimizer can shrink
pub trait Shrink: Clone {
    /// Ordered measure that shrinking drives down; every candidate must be strictly smaller
    type Size: Ord + Copy;
    /// What shrinking drives down; every candidate must be smaller than its source
    fn size(&self) -> Self::Size;
    /// The cases one step smaller
    fn candidates(&self) -> Vec<Self>;
    /// Identifies a case, so a rejected one is not tested twice
    fn key(&self) -> String;
}

/// The smallest case found, and what finding it took
#[derive(Clone, Debug)]
pub struct Minimized<T> {
    pub value: T,
    /// Predicate evaluations
    pub tests: usize,
    /// Shrinks kept
    pub steps: usize,
    /// Whether the budget ran out before no shrink was left
    pub exhausted: bool,
}

/// Shrinks `start`, which `keeps` must hold for, while `keeps` still holds, in at most
/// `budget` evaluations of `keeps`
pub fn minimize<T: Shrink>(
    start: T,
    budget: usize,
    mut keeps: impl FnMut(&T) -> Result<bool>,
) -> Result<Minimized<T>> {
    let mut cur = start;
    let mut tested: HashSet<String> = HashSet::new();
    let (mut tests, mut steps) = (0, 0);
    'round: loop {
        let size = cur.size();
        let mut cands: Vec<(T::Size, T)> = cur
            .candidates()
            .into_iter()
            .map(|c| (c.size(), c))
            .filter(|(s, _)| *s < size)
            .collect();
        cands.sort_by_key(|(s, _)| *s);
        for (_, c) in cands {
            if !tested.insert(c.key()) {
                continue;
            }
            if tests >= budget {
                return Ok(Minimized {
                    value: cur,
                    tests,
                    steps,
                    exhausted: true,
                });
            }
            tests += 1;
            if keeps(&c)? {
                cur = c;
                steps += 1;
                continue 'round;
            }
        }
        return Ok(Minimized {
            value: cur,
            tests,
            steps,
            exhausted: false,
        });
    }
}

impl Shrink for Spec {
    type Size = usize;

    fn size(&self) -> usize {
        Spec::size(self)
    }

    fn key(&self) -> String {
        format!("{}\n{}", self.module(), self.cfg())
    }

    fn candidates(&self) -> Vec<Self> {
        let mut out = Vec::new();
        let mut with = |f: &dyn Fn(&mut Spec)| {
            let mut c = self.clone();
            f(&mut c);
            out.push(c);
        };
        if self.actions.len() > 1 {
            for a in 0..self.actions.len() {
                with(&|c| {
                    c.actions.remove(a);
                });
            }
        }
        for i in 0..self.invariants.len() {
            with(&|c| {
                c.invariants.remove(i);
            });
        }
        for i in 0..self.constraints.len() {
            with(&|c| {
                c.constraints.remove(i);
            });
        }
        for i in 0..self.action_constraints.len() {
            with(&|c| {
                c.action_constraints.remove(i);
            });
        }
        if self.type_ok {
            with(&|c| c.type_ok = false);
        }
        if self.bounds {
            with(&|c| c.bounds = false);
        }
        if self.type_slack > 0 {
            with(&|c| c.type_slack = 0);
            with(&|c| c.type_slack /= 2);
        }
        if self.check_deadlock {
            with(&|c| c.check_deadlock = false);
        }
        if self.vars.len() > 1 {
            for v in 0..self.vars.len() {
                if !self.var_is_read(v) {
                    with(&|c| c.remove_var(v));
                }
            }
        }
        for d in 0..self.defs.len() {
            let name = &self.defs[d].name;
            let used = self
                .sites()
                .into_iter()
                .any(|k| k != Site::Def(d) && self.site(k).mentions_def(name));
            if !used {
                with(&|c| {
                    c.defs.remove(d);
                });
            }
        }
        for (a, act) in self.actions.iter().enumerate() {
            for g in 0..act.guards.len() {
                with(&|c| {
                    c.actions[a].guards.remove(g);
                });
            }
            for v in 0..act.updates.len() {
                if !matches!(act.updates[v], Update::Unchanged) {
                    with(&|c| c.actions[a].updates[v] = Update::Unchanged);
                }
            }
            if let Some((p, lo, hi)) = act.param.clone() {
                let reads_p = act
                    .guards
                    .iter()
                    .chain(act.updates.iter().filter_map(|u| match u {
                        Update::Eq(e) | Update::In(e) => Some(e),
                        Update::Unchanged => None,
                    }))
                    .any(|e| e.free_bound().contains(&p));
                if !reads_p {
                    with(&|c| c.actions[a].param = None);
                }
                if lo < hi {
                    let p2 = p.clone();
                    with(&|c| c.actions[a].param = Some((p2.clone(), lo + 1, hi)));
                    with(&|c| c.actions[a].param = Some((p.clone(), lo, hi - 1)));
                }
            }
        }
        for (v, var) in self.vars.iter().enumerate() {
            if var.lo < var.hi {
                with(&|c| c.vars[v].lo += 1);
                with(&|c| c.vars[v].hi -= 1);
            }
            if let Kind::Seq { max } = var.kind
                && max > 1
            {
                with(&|c| c.vars[v].kind = Kind::Seq { max: max - 1 });
            }
            if let Init::In(_) = var.init {
                let (ty, lo, hi) = (var.ty(), var.lo, var.hi);
                with(&|c| c.vars[v].init = Init::Eq(default_value(ty, lo, hi)));
            }
        }
        for k in self.sites() {
            let env = self.site_env(k);
            let mut alts = Vec::new();
            alternatives(self.site(k), &env, &mut alts);
            for alt in alts {
                let mut c = self.clone();
                *c.site_mut(k) = alt;
                out.push(c);
            }
        }
        out
    }
}

/// Every expression one step plainer than `e`: one node replaced by a plainer value of its
/// type, or by a child of the same type that reads no name it would leave unbound
pub fn alternatives(e: &Expr, env: &Env, out: &mut Vec<Expr>) {
    let names: BTreeSet<String> = env.bound.iter().map(|(n, _)| n.clone()).collect();
    if let Some(t) = e.ty(env) {
        let mut plain = vec![default_value(t, i64::MIN, i64::MAX)];
        if t == Ty::Bool {
            plain.push(Expr::Bool(true));
        }
        for p in plain {
            if p != *e && p.size() < e.size() {
                out.push(p);
            }
        }
        for (i, c) in e.children().into_iter().enumerate() {
            let mut cenv = env.clone();
            if let Some(bind) = e.binds(i, env) {
                cenv.bound.push(bind);
            }
            if c.ty(&cenv) == Some(t) && c.free_bound().is_subset(&names) {
                out.push(c.clone());
            }
        }
    }
    match e {
        Expr::Int(n) if *n != 0 && n / 2 != 0 => out.push(Expr::Int(n / 2)),
        Expr::And(v) | Expr::Or(v) if v.len() > 1 => {
            for i in 0..v.len() {
                let mut rest = v.clone();
                rest.remove(i);
                out.push(match e {
                    Expr::And(_) => Expr::And(rest),
                    _ => Expr::Or(rest),
                });
            }
        }
        _ => {}
    }
    for (i, c) in e.children().into_iter().enumerate() {
        // a function literal's domain fixes its type
        if matches!(e, Expr::FunLit(..)) && i == 0 {
            continue;
        }
        let mut cenv = env.clone();
        if let Some(bind) = e.binds(i, env) {
            cenv.bound.push(bind);
        }
        let mut sub = Vec::new();
        alternatives(c, &cenv, &mut sub);
        for s in sub {
            let mut e2 = e.clone();
            *e2.children_mut()[i] = s;
            out.push(e2);
        }
    }
}

/// A module and cfg as text, for cases no generator wrote
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TextCase {
    /// The module's lines, its header and closing line included
    pub module: Vec<String>,
    pub cfg: Vec<String>,
}

static NUMBER: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"\b\d+\b").expect("regex"));

impl TextCase {
    pub fn new(module: &str, cfg: &str) -> Self {
        let lines = |t: &str| t.lines().map(str::to_string).collect();
        Self {
            module: lines(module),
            cfg: lines(cfg),
        }
    }

    pub fn module_text(&self) -> String {
        self.module.iter().map(|l| format!("{l}\n")).collect()
    }

    pub fn cfg_text(&self) -> String {
        self.cfg.iter().map(|l| format!("{l}\n")).collect()
    }

    /// Total serialized byte length of the module and cfg texts
    pub fn bytes(&self) -> usize {
        self.module
            .iter()
            .chain(&self.cfg)
            .map(|l| l.len() + 1)
            .sum()
    }

    /// The lines that may go: all but the `MODULE` header and the closing `====`
    fn body(&self) -> std::ops::Range<usize> {
        let first = self
            .module
            .iter()
            .position(|l| l.contains("MODULE"))
            .map_or(0, |i| i + 1);
        let last = self
            .module
            .iter()
            .rposition(|l| l.trim_start().starts_with("===="))
            .unwrap_or(self.module.len());
        first..last.max(first)
    }
}

impl Shrink for TextCase {
    type Size = (usize, u128);

    fn size(&self) -> (usize, u128) {
        let chars = self.bytes();
        // rank text length ahead of numeric literal sum so large literals never saturate out
        // line removals, while same-digit shrinks (`40 -> 20`, `9 -> 0`) still strictly decrease
        let numbers: u128 = self.module[self.body()]
            .iter()
            .flat_map(|line| NUMBER.find_iter(line))
            .filter_map(|m| m.as_str().parse::<u128>().ok())
            .fold(0u128, u128::saturating_add);
        (chars, numbers)
    }

    fn key(&self) -> String {
        format!("{}\u{0}{}", self.module_text(), self.cfg_text())
    }

    fn candidates(&self) -> Vec<Self> {
        let mut out = Vec::new();
        let body = self.body();
        let n = body.len();
        let mut chunk = n.max(1).next_power_of_two();
        while chunk >= 1 {
            let mut start = body.start;
            while start < body.end {
                let end = (start + chunk).min(body.end);
                let mut c = self.clone();
                c.module.drain(start..end);
                out.push(c);
                start += chunk;
            }
            chunk /= 2;
        }
        for i in 0..self.cfg.len() {
            let keep = ["SPECIFICATION", "INIT", "NEXT"];
            if keep.iter().any(|k| self.cfg[i].trim_start().starts_with(k)) {
                continue;
            }
            let mut c = self.clone();
            c.cfg.remove(i);
            out.push(c);
        }
        for i in body {
            for m in NUMBER.find_iter(&self.module[i]) {
                let Ok(v) = m.as_str().parse::<u64>() else {
                    continue;
                };
                for smaller in [0, v / 2] {
                    if smaller < v {
                        let mut c = self.clone();
                        c.module[i].replace_range(m.range(), &smaller.to_string());
                        out.push(c);
                    }
                }
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fuzz::spec::generate;

    #[test]
    fn a_lower_sequence_cap_is_a_candidate_the_size_filter_keeps() {
        let (spec, v, max) = (0..)
            .map(generate)
            .find_map(|s| {
                let found = s.vars.iter().enumerate().find_map(|(i, v)| match v.kind {
                    Kind::Seq { max } if max > 1 => Some((i, max)),
                    _ => None,
                });
                found.map(|(i, max)| (s, i, max))
            })
            .expect("some seed generates a sequence with a cap above 1");
        let mut lowered = spec.clone();
        lowered.vars[v].kind = Kind::Seq { max: max - 1 };
        assert!(
            lowered.size() < spec.size(),
            "{} vs {}",
            lowered.size(),
            spec.size()
        );
        assert!(
            spec.candidates().contains(&lowered),
            "no candidate lowers the cap of {}",
            spec.vars[v].name
        );
    }

    #[test]
    fn greedy_stops_at_a_local_minimum() {
        // numbers shrink by one; the predicate holds from 7 up
        #[derive(Clone)]
        struct N(usize);
        impl Shrink for N {
            type Size = usize;
            fn size(&self) -> usize {
                self.0
            }
            fn candidates(&self) -> Vec<Self> {
                (0..self.0).map(N).collect()
            }
            fn key(&self) -> String {
                self.0.to_string()
            }
        }
        let m = minimize(N(40), 1000, |n| Ok(n.0 >= 7)).unwrap();
        assert_eq!(m.value.0, 7);
        assert!(!m.exhausted);
        let m = minimize(N(40), 3, |n| Ok(n.0 >= 7)).unwrap();
        assert!(m.exhausted);
        assert_eq!(m.tests, 3);
    }

    #[test]
    fn a_multi_action_multi_variable_spec_shrinks_to_the_failing_core() {
        // the synthetic failure: a CHOOSE assigned to an integer variable by an action
        let fails = |s: &Spec| {
            s.actions.iter().any(|a| {
                a.updates.iter().enumerate().any(|(v, u)| {
                    s.vars[v].kind == Kind::Int
                        && matches!(u, Update::Eq(e) if {
                            let mut found = false;
                            e.walk(&mut |x| found |= matches!(x, Expr::Choose(..)));
                            found
                        })
                })
            })
        };
        let (seed, start) = (0..5000)
            .map(|seed| (seed, generate(seed)))
            .find(|(_, s)| {
                s.vars.len() >= 3 && s.actions.len() >= 3 && !s.invariants.is_empty() && fails(s)
            })
            .expect("a seed with three variables, three actions and the failure");
        let m = minimize(start.clone(), 5000, |s| Ok(fails(s))).unwrap();
        let min = &m.value;
        assert!(!m.exhausted, "seed {seed}");
        assert!(fails(min), "seed {seed}: the failure is kept");
        assert_eq!(min.vars.len(), 1, "seed {seed}: {}", min.module());
        assert_eq!(min.vars[0].kind, Kind::Int);
        assert_eq!(min.actions.len(), 1);
        assert!(min.actions[0].guards.is_empty() && min.actions[0].param.is_none());
        assert!(min.invariants.is_empty() && min.defs.is_empty() && !min.type_ok);
        assert!(!min.bounds && min.constraints.is_empty() && min.action_constraints.is_empty());
        // the CHOOSE itself is as plain as its type allows: a range and a constant predicate
        let Update::Eq(e) = &min.actions[0].updates[0] else {
            panic!("seed {seed}: no update")
        };
        assert!(
            matches!(e, Expr::Choose(_, set, body)
                if matches!(set.as_ref(), Expr::Range(..)) && matches!(**body, Expr::Bool(_))),
            "seed {seed}: {}",
            e.render(&min.vars)
        );
        // and no single further step keeps the failure
        assert!(min.candidates().iter().all(|c| !fails(c)), "seed {seed}");
        assert!(min.size() * 4 < start.size(), "seed {seed}");
    }

    #[test]
    fn alternatives_keep_types_and_bindings() {
        for seed in 0..60 {
            let spec = generate(seed);
            for k in spec.sites() {
                let env = spec.site_env(k);
                let names: BTreeSet<String> = env.bound.iter().map(|(n, _)| n.clone()).collect();
                let e = spec.site(k);
                let mut alts = Vec::new();
                alternatives(e, &env, &mut alts);
                for a in alts {
                    assert!(
                        a.free_bound().is_subset(&names),
                        "seed {seed} {k:?}: {} reads an unbound name",
                        a.render(&spec.vars)
                    );
                    if let Some(t) = e.ty(&env) {
                        assert_eq!(a.ty(&env), Some(t), "seed {seed} {k:?}");
                    }
                }
            }
        }
    }

    #[test]
    fn text_case_drops_lines_and_halves_numbers() {
        // same-digit reductions must strictly decrease size
        assert!(
            TextCase::new("---- MODULE M ----\nX == 20\n====\n", "").size()
                < TextCase::new("---- MODULE M ----\nX == 40\n====\n", "").size()
        );
        assert!(
            TextCase::new("---- MODULE M ----\nX == 0\n====\n", "").size()
                < TextCase::new("---- MODULE M ----\nX == 9\n====\n", "").size()
        );
        let module = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 5\nBad == x \\div 0 = 1\nOther == x < 40\n====\n";
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Other\nINVARIANT Bad\n";
        let case = TextCase::new(module, cfg);
        // keep Bad and a bound of at least 15 on Other so unrelated lines drop and 40 halves to 20
        let keeps = |c: &TextCase| {
            let has_bad = c.module.iter().any(|l| l == "Bad == x \\div 0 = 1");
            let has_bound = c.module.iter().any(|l| {
                l.strip_prefix("Other == x < ")
                    .and_then(|n| n.parse::<u64>().ok())
                    .is_some_and(|n| n >= 15)
            });
            let has_cfg = c.cfg.iter().any(|l| l == "INVARIANT Bad");
            Ok(has_bad && has_bound && has_cfg)
        };
        let m = minimize(case, 500, keeps).unwrap();
        assert_eq!(
            m.value.module_text(),
            "---- MODULE M ----\nBad == x \\div 0 = 1\nOther == x < 20\n====\n"
        );
        assert_eq!(m.value.cfg_text(), "INIT Init\nNEXT Next\nINVARIANT Bad\n");
        assert!(!m.exhausted);
    }

    #[test]
    fn text_case_line_removal_ranks_ahead_of_large_literal_halving() {
        let huge = u64::MAX;
        let module = format!(
            "---- MODULE M ----\nNoise == 1\nBig == {huge}\nCap == 2147483647\nSmall == 40\n====\n"
        );
        let start = TextCase::new(&module, "INIT Init\n");
        let drop_noise = TextCase::new(
            &format!("---- MODULE M ----\nBig == {huge}\nCap == 2147483647\nSmall == 40\n====\n"),
            "INIT Init\n",
        );
        let halve_cap = TextCase::new(
            &format!(
                "---- MODULE M ----\nNoise == 1\nBig == {huge}\nCap == 1073741823\nSmall == 40\n====\n"
            ),
            "INIT Init\n",
        );
        let halve_huge = TextCase::new(
            &format!(
                "---- MODULE M ----\nNoise == 1\nBig == {}\nCap == 2147483647\nSmall == 40\n====\n",
                huge / 2
            ),
            "INIT Init\n",
        );
        // line removal stays strictly smaller than start even with u64::MAX present, and ranks
        // ahead of halving large literals
        assert!(drop_noise.size() < start.size());
        assert!(drop_noise.size() < halve_cap.size());
        assert!(drop_noise.size() < halve_huge.size());
        // and minimizing still removes Noise and halves 40 -> 20 while preserving Big & Cap
        let keeps = |c: &TextCase| {
            let has_big = c.module.iter().any(|l| l == &format!("Big == {huge}"));
            let has_cap = c.module.iter().any(|l| l == "Cap == 2147483647");
            let has_small = c.module.iter().any(|l| {
                l.strip_prefix("Small == ")
                    .and_then(|n| n.parse::<u64>().ok())
                    .is_some_and(|n| n >= 15)
            });
            Ok(has_big && has_cap && has_small)
        };
        let m = minimize(start, 200, keeps).unwrap();
        assert_eq!(
            m.value.module_text(),
            format!("---- MODULE M ----\nBig == {huge}\nCap == 2147483647\nSmall == 20\n====\n")
        );
        assert!(!m.exhausted);
    }
}
