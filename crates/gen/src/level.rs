//! The level TLC bounds a formula by once the cfg's values and substitutions are in place
//! (`Tool.getLevelBound`), which decides what TLC evaluates once at startup: a definition
//! without parameters bounded at constant level becomes its value before TLC reads the cfg's
//! INVARIANTs and PROPERTYs, whatever level SANY gave the definition as the spec wrote it

use std::collections::{HashMap, HashSet};

use warpspec_syntax::lower::{Ast, Def, children};

use crate::stage::Gen;

/// The operators TLC implements in Java and levels above constant whatever their arguments
/// (`minLevel = 1`), as they read the checker's state: TLC's `TLCGet` and TLCExt's `Trace`
/// and `CounterExample`
const STATE_LEVEL_JAVA: &[&str] = &["TLCGet", "Trace", "CounterExample"];

/// Whether the name `n` the spec uses, unbound in its formula, is one of the Java operators
/// that read the checker's state ([`STATE_LEVEL_JAVA`]): a spec's own definition of the
/// name, a declared constant of it the cfg gives a value, and a cfg substitution for it are
/// no such operator
pub fn reads_checker_state(g: &Gen, n: &str) -> bool {
    let r = g.subst.get(n).map_or(n, String::as_str);
    STATE_LEVEL_JAVA.contains(&r)
        && !g.defs.contains_key(r)
        && !g.consts.contains_key(r)
        && !g.vars.iter().any(|v| v == r)
}

/// How much of a behavior a formula reads, in TLC's order
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Bound {
    /// No variable: a constant, a cfg value or a name the cfg replaces by one
    Constant,
    /// The current state's variables
    State,
    /// A primed variable or an action operator
    Action,
    /// A temporal operator
    Temporal,
}

/// The level TLC bounds the definition `n` by, the cfg's substitution for it applied
pub fn of_def(g: &Gen, n: &str) -> Bound {
    Walk {
        g,
        open: HashSet::new(),
        done: HashMap::new(),
    }
    .name(n, &[], &mut Vec::new())
}

struct Walk<'g, 'a> {
    g: &'g Gen<'a>,
    /// The top-level definitions being walked, so a recursive one ends
    open: HashSet<String>,
    /// Each definition's bound, by its address, so a definition many others reach is
    /// walked once: its parameters are bound whatever the arguments, which count apart
    done: HashMap<*const Def, Bound>,
}

impl<'a> Walk<'_, 'a> {
    /// The bound of `n` applied to `args`, where `scope` holds the names bound inside the
    /// formula: a bound variable, a parameter, whose argument's level its use already
    /// counted, and a LET definition, which counts once where it is written
    fn name<'s>(&mut self, n: &'s str, args: &'s [Ast], scope: &mut Vec<&'s str>) -> Bound
    where
        'a: 's,
    {
        let l = args
            .iter()
            .map(|a| self.ast(a, scope))
            .max()
            .unwrap_or(Bound::Constant);
        if scope.contains(&n) {
            return l;
        }
        if self.g.vars.iter().any(|v| v == n) {
            return l.max(Bound::State);
        }
        let r = self.g.subst.get(n).map_or(n, String::as_str);
        let Some(d) = self.g.defs.get(r).copied() else {
            // a Java operator that reads the checker's state is above constant level, so TLC
            // computes a definition calling it at each use, not once at startup
            if reads_checker_state(self.g, n) {
                return l.max(Bound::State);
            }
            // a cfg value, a declared constant or any other built-in operator
            return l;
        };
        if let Some(&b) = self.done.get(&(d as *const Def)) {
            return l.max(b);
        }
        if !self.open.insert(r.to_string()) {
            return l;
        }
        let mut inner = d.params.iter().map(String::as_str).collect();
        let b = self.ast(&d.body, &mut inner);
        self.open.remove(r);
        self.done.insert(d, b);
        l.max(b)
    }

    fn ast<'s>(&mut self, a: &'s Ast, scope: &mut Vec<&'s str>) -> Bound
    where
        'a: 's,
    {
        let depth = scope.len();
        let kids = |w: &mut Self, scope: &mut Vec<&'s str>| {
            children(a)
                .into_iter()
                .map(|c| w.ast(c, scope))
                .max()
                .unwrap_or(Bound::Constant)
        };
        let l = match a {
            Ast::Ident(n) => self.name(n, &[], scope),
            Ast::Apply(n, args) => self.name(n, args, scope),
            Ast::Temporal("ENABLED", _) => Bound::State,
            Ast::Temporal("<<>>_", _) | Ast::BoxAction(..) => Bound::Action,
            Ast::Temporal(..) => Bound::Temporal,
            Ast::Prime(_) | Ast::Unchanged(_) | Ast::Bin("\\cdot", ..) => Bound::Action,
            Ast::Quant(_, bs, _) | Ast::SetMap(_, bs) | Ast::FuncCons(bs, _) => {
                let sets = bs.iter().map(|b| self.ast(&b.set, scope)).max();
                let names = bs.iter().flat_map(|b| &b.names);
                scope.extend(names.map(String::as_str));
                let body = match a {
                    Ast::Quant(_, _, e) | Ast::SetMap(e, _) | Ast::FuncCons(_, e) => {
                        self.ast(e, scope)
                    }
                    _ => unreachable!(),
                };
                body.max(sets.unwrap_or(Bound::Constant))
            }
            Ast::Choose(b, e) | Ast::SetFilter(b, e) => {
                let set = self.ast(&b.set, scope);
                scope.extend(b.names.iter().map(String::as_str));
                set.max(self.ast(e, scope))
            }
            Ast::Lambda(ps, e) => {
                scope.extend(ps.iter().map(String::as_str));
                self.ast(e, scope)
            }
            // each LET definition counts once, used or not, as TLC walks every one; a use
            // of it, its own recursive ones included, then adds nothing
            Ast::Let(ds, e) => {
                let mut l = Bound::Constant;
                for d in ds {
                    scope.push(&d.name);
                    let at = scope.len();
                    scope.extend(d.params.iter().map(String::as_str));
                    l = l.max(self.ast(&d.body, scope));
                    scope.truncate(at);
                }
                l.max(self.ast(e, scope))
            }
            _ => kids(self, scope),
        };
        scope.truncate(depth);
        l
    }
}
