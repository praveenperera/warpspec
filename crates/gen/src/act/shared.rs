//! Which definitions TLC may build in place before a walk enumerates them.
//!
//! TLC evaluates a definition without parameters once and shares the value between its
//! uses. A union or filter it leaves unbuilt (`SetCupValue`, `UnionValue`, `SetPredValue`)
//! enumerates its operands lazily, repeats kept, until a use compares, counts, fingerprints
//! or writes it (`convertAndCache`), and sorted, each member once, after. `member` and
//! `elements` never build it, so a definition whose every use is a membership test or the
//! set of a quantifier, CHOOSE, set map or filter is enumerated as written at every use.
//! Any other use may build it, and a walk cannot know whether that happened first.

use crate::cfg;
use std::collections::{HashMap, HashSet};
use warpspec_syntax::lower::{Ast, Def, Module, children};

/// The names a use somewhere in the spec may build in place, scanned once over every loaded
/// module, its ASSUMEs and INSTANCE substitutions, and the names the cfg reads
#[derive(Debug, Default)]
pub(crate) struct SharedSetUses {
    built: HashSet<String>,
    /// The cfg's `x <- y`, so a use of `x` is a use of `y`
    subst: HashMap<String, String>,
    /// The cfg's `x <-[M] y`, by `x`
    scoped: HashMap<String, Vec<String>>,
}

impl SharedSetUses {
    /// Scans `modules` and the names `cfg` reads
    pub(crate) fn scan(modules: &[Module], cfg: &cfg::Base) -> Self {
        let mut uses = SharedSetUses {
            built: HashSet::new(),
            subst: cfg.substitutions.iter().cloned().collect(),
            scoped: HashMap::new(),
        };
        for (_, x, y) in &cfg.scoped_substitutions {
            uses.scoped.entry(x.clone()).or_default().push(y.clone());
        }
        for m in modules {
            for d in &m.defs {
                uses.scan_ast(&d.body);
            }
            for a in &m.assumes {
                uses.scan_ast(&a.expr);
            }
            for i in &m.instances {
                for (_, e) in &i.subs {
                    uses.scan_ast(e);
                }
            }
        }
        // a cfg check, VIEW, SYMMETRY or ALIAS that names the set fingerprints or builds it
        let named = cfg
            .spec
            .iter()
            .chain(&cfg.init)
            .chain(&cfg.next)
            .chain(&cfg.invariants)
            .chain(&cfg.properties)
            .chain(&cfg.constraints)
            .chain(&cfg.action_constraints)
            .chain(&cfg.symmetry)
            .chain(&cfg.view)
            .chain(&cfg.alias)
            .chain(&cfg.postconditions)
            .cloned()
            .collect::<Vec<_>>();
        for n in named {
            uses.mark(&n);
        }
        uses
    }

    /// Adds the uses in definitions the modules no longer hold, such as a cfg check's written
    /// body a module-scoped override replaced
    pub(crate) fn scan_defs<'d>(&mut self, defs: impl IntoIterator<Item = &'d Def>) {
        for d in defs {
            self.scan_ast(&d.body);
        }
    }

    /// Whether no use of definition `name` may build it in place, so TLC enumerates it as
    /// written wherever it is enumerated
    pub(crate) fn only_enumerated(&self, name: &str) -> bool {
        !self.built.contains(name)
    }

    fn scan_ast(&mut self, a: &Ast) {
        match a {
            Ast::Ident(n) => self.mark(n),
            Ast::Bin("\\in" | "\\notin", x, s) => {
                self.scan_ast(x);
                self.scan_enumerated(s);
            }
            Ast::Quant(_, bounds, body) | Ast::SetMap(body, bounds) => {
                for b in bounds {
                    self.scan_enumerated(&b.set);
                }
                self.scan_ast(body);
            }
            Ast::Choose(b, body) | Ast::SetFilter(b, body) => {
                self.scan_enumerated(&b.set);
                self.scan_ast(body);
            }
            _ => {
                for c in children(a) {
                    self.scan_ast(c);
                }
            }
        }
    }

    /// A set TLC only enumerates or tests membership in: a bare name there builds nothing
    fn scan_enumerated(&mut self, s: &Ast) {
        if !matches!(s, Ast::Ident(_)) {
            self.scan_ast(s);
        }
    }

    /// Records a use of `n` that may build it: under every name it may stand for, its
    /// unqualified one (`I!S` of an instance), and the definitions the cfg substitutes for it
    fn mark(&mut self, n: &str) {
        let mut todo = vec![n.to_string()];
        if let Some((_, last)) = n.rsplit_once('!') {
            todo.push(last.to_string());
        }
        while let Some(x) = todo.pop() {
            if !self.built.insert(x.clone()) {
                continue;
            }
            if let Some(y) = self.subst.get(&x) {
                todo.push(y.clone());
            }
            if let Some(ys) = self.scoped.get(&x) {
                todo.extend(ys.iter().cloned());
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_syntax::lower::parse_module;

    fn base(substitutions: Vec<(String, String)>, symmetry: Option<String>) -> cfg::Base {
        cfg::Base {
            spec: None,
            init: Some("Init".into()),
            next: Some("Next".into()),
            constants: Vec::new(),
            substitutions,
            scoped_substitutions: Vec::new(),
            tables: Vec::new(),
            invariants: Vec::new(),
            properties: Vec::new(),
            constraints: Vec::new(),
            action_constraints: Vec::new(),
            symmetry,
            view: None,
            alias: None,
            postconditions: Vec::new(),
            possible: Vec::new(),
            rl_reward: None,
            check_deadlock: true,
        }
    }

    fn uses(src: &str, cfg: &cfg::Base) -> SharedSetUses {
        let m = parse_module("M", src).expect("module parses");
        SharedSetUses::scan(std::slice::from_ref(&m), cfg)
    }

    #[test]
    fn membership_and_bounds_build_nothing() {
        let src = "---- MODULE M ----\nEXTENDS Integers, FiniteSets\nVARIABLE x\n\
            U == (0..1) \\cup (1..2)\nV == (0..1) \\cup (1..2)\nW == (0..1) \\cup (1..2)\n\
            Init == x \\in U /\\ \\E y \\in U : y \\notin V\n\
            Next == x' = Cardinality(V) /\\ x' = CHOOSE y \\in W : TRUE\n\
            Inv == x \\in {y \\in W : y > 0} /\\ x \\in {y + 1 : y \\in W}\n====\n";
        let u = uses(src, &base(Vec::new(), None));
        assert!(u.only_enumerated("U"));
        assert!(!u.only_enumerated("V"));
        assert!(u.only_enumerated("W"));
    }

    #[test]
    fn aliases_substitutions_and_cfg_names_build() {
        let src = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\n\
            A == (0..1) \\cup (1..2)\nB == (0..1) \\cup (1..2)\nC == (0..1) \\cup (1..2)\n\
            D == (0..1) \\cup (1..2)\nAlias == A\nInit == x \\in B /\\ x = Nat\nNext == x' \\in D\n====\n";
        let cfg = base(vec![("Nat".into(), "B".into())], Some("C".into()));
        let u = uses(src, &cfg);
        assert!(!u.only_enumerated("A"));
        assert!(!u.only_enumerated("B"));
        assert!(!u.only_enumerated("C"));
        assert!(u.only_enumerated("D"));
    }
}
