//! Tracking substituted variables that `ENABLED`, `WF`, and `SF` inside `INSTANCE` copies
//! prime apart from the enclosing module's state variables

use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

use warpspec_sema::hir::OpId;
use warpspec_sema::resolve::{Branched, DefScope, FreshScopes, Scope};
use warpspec_syntax::lower::{self, Ast, Def, Module};

use super::Loader;

/// The substituted variables an `ENABLED` stated in a definition an INSTANCE copied primes as
/// variables of their own, by the module holding the copy and its name there: those of each
/// instance that encloses the statement, as TLC primes an instantiated module's own variables
/// apart from what the instance substitutes for them. A variable an instance substitutes is
/// named by its substitution's definition, `I!__sub_x`, and one it substitutes implicitly by a
/// definition, constant or parameter of the same name by that name
pub(super) type Apart = HashMap<(String, String), BTreeSet<String>>;

/// Records in `apart` the variables an ENABLED stated in each definition instance `inst` of
/// the modules `group` copies into module `m` primes apart (see [`Apart`]): the instance's
/// own substituted variables, and those of the instances the copied definition's module
/// made, renamed as the copy names them. The substitutions' definitions are stated in `m`,
/// so none is recorded for them
pub(super) fn record_apart(
    inst: &lower::Instance,
    group: &[Module],
    m: &Module,
    out: &[Module],
    copies: &[Arc<Def>],
    apart: &mut Apart,
) {
    let owner = if inst.name.is_empty() {
        &inst.module
    } else {
        &inst.name
    };
    let prefix = if inst.name.is_empty() {
        String::new()
    } else {
        format!("{}!", inst.name)
    };
    // the modules whose names the instance sees: `m` and those it extends
    let mut here: Vec<&Module> = vec![m];
    let mut k = 0;
    while k < here.len() {
        for e in &here[k].extends {
            if let Some(x) = out.iter().find(|x| x.name == *e)
                && !here.iter().any(|h| h.name == x.name)
            {
                here.push(x);
            }
        }
        k += 1;
    }
    let vars: BTreeSet<&String> = group.iter().flat_map(|g| &g.variables).collect();
    let mut direct = BTreeSet::new();
    for v in vars {
        if inst.subs.iter().any(|(x, _)| x == v) {
            direct.insert(format!("{owner}!__sub_{v}"));
        } else if here.iter().any(|h| {
            h.constants.contains(v) || h.defs.iter().any(|d| d.name == *v && d.params.is_empty())
        }) {
            // substituted implicitly by a constant or definition of the same name; one by a
            // variable of the same name is that variable, primed as it is anyway
            direct.insert(v.clone());
        }
    }
    let own: HashSet<String> = inst
        .subs
        .iter()
        .map(|(x, _)| format!("{owner}!__sub_{x}"))
        .collect();
    for d in copies {
        let Some(inner) = d.name.strip_prefix(&prefix) else {
            continue;
        };
        if own.contains(&d.name) {
            continue;
        }
        let carried = group
            .iter()
            .find(|g| g.defs.iter().any(|gd| gd.name == inner))
            .and_then(|g| apart.get(&(g.name.clone(), inner.to_string())))
            .into_iter()
            .flatten()
            .filter_map(|v| {
                if v.contains("!/") {
                    Some(v.clone())
                } else if group.iter().any(|g| g.defs.iter().any(|gd| gd.name == *v)) {
                    Some(format!("{prefix}{v}"))
                } else if inst.subs.iter().any(|(x, _)| x == v) {
                    Some(format!("{owner}!__sub_{v}"))
                } else if let Some(pos) = inst.params.iter().position(|(p, _)| p == v) {
                    d.params.get(pos).cloned()
                } else if here.iter().any(|h| {
                    h.constants.contains(v)
                        || h.defs
                            .iter()
                            .any(|hd| hd.name == *v && hd.params.is_empty())
                }) {
                    Some(v.clone())
                } else {
                    None
                }
            });
        let set: BTreeSet<String> = direct.iter().cloned().chain(carried).collect();
        if !set.is_empty() {
            apart.insert((m.name.clone(), d.name.clone()), set);
        }
    }
}

impl Loader<'_> {
    /// Binds the scope of each definition, before any copy a substitution makes: where two
    /// modules define a name alike inside different instances, whose ENABLEDs would prime
    /// different variables apart, neither is read there ([`DefScope::Ambiguous`])
    pub(super) fn bind_scopes(&mut self, apart: &Apart) {
        let mut scopes: Vec<Option<DefScope>> = vec![None; self.defs.len()];
        for m in self.modules {
            for d in &m.defs {
                let Some(&id) = self.index.get(&d.name) else {
                    continue;
                };
                if *self.defs[id.index()] != **d {
                    continue;
                }
                let scope = match apart.get(&(m.name.clone(), d.name.clone())) {
                    Some(vs) => DefScope::Inside(Rc::new(vs.clone())),
                    None => DefScope::Outside,
                };
                let at = &mut scopes[id.index()];
                *at = match at.take() {
                    Some(was) if was != scope => Some(DefScope::Ambiguous),
                    _ => Some(scope),
                };
            }
        }
        self.scopes = scopes
            .into_iter()
            .map(|s| s.unwrap_or(DefScope::Outside))
            .collect();
    }

    /// The variables the instances' ENABLEDs prime apart, each with its slot past the state's
    /// variables, the scope of each definition and of each ENABLED, WF and SF in one, and the
    /// copies of the definitions such an ENABLED reaches that read one of them: a definition
    /// `h` reached where the variables `f` are primed apart is read as its copy under those of
    /// `f` its own scope holds, where it or a definition it reaches reads one. Each copy is
    /// listed with the definition it copies and the variables it reads apart, its id the
    /// definitions' count plus its place in the list
    pub(super) fn fresh_scopes(&self) -> (FreshScopes, Vec<(OpId, Scope)>) {
        let first = self.var_names.len() as u32;
        let names: BTreeSet<&String> = self
            .scopes
            .iter()
            .filter_map(|s| match s {
                DefScope::Inside(vs) => Some(vs.iter()),
                _ => None,
            })
            .flatten()
            .collect();
        let slots: HashMap<String, u32> = names
            .into_iter()
            .enumerate()
            .map(|(k, n)| (n.clone(), first + k as u32))
            .collect();
        let Stated {
            at,
            roots,
            branched,
            ..
        } = Stated::by(self, !slots.is_empty());
        let mut reach = ApartReach {
            loader: self,
            pairs: Vec::new(),
            index: HashMap::new(),
            reads: Vec::new(),
            calls: Vec::new(),
            todo: Vec::new(),
        };
        for (a, f) in &roots {
            reach.visit(a, f, None);
        }
        while let Some(j) = reach.todo.pop() {
            let (h, f) = reach.pairs[j].clone();
            reach.visit(&self.defs[h.index()].body, &f, Some(j));
        }
        // a copy reads a variable apart where its body does or a copy it calls does
        let mut reads = reach.reads.clone();
        loop {
            let mut changed = false;
            for i in 0..reads.len() {
                if !reads[i] && reach.calls[i].iter().any(|&j| reads[j]) {
                    reads[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut specials = Vec::new();
        let mut special = HashMap::new();
        for (i, (h, f)) in reach.pairs.iter().enumerate() {
            let id = if reads[i] {
                specials.push((*h, f.clone()));
                OpId::from_index(self.defs.len() + specials.len() - 1)
            } else {
                *h
            };
            special.insert((*h, (**f).clone()), id);
        }
        let mut scopes = FreshScopes::new(slots, self.scopes.clone(), special, branched);
        for (a, scope) in &at {
            scopes.place(a, scope);
        }
        (scopes, specials)
    }

    /// The operator parameters read under an ENABLED, those of the LET definitions in the
    /// top-level expression `a` included
    pub(super) fn branched_in(&self, a: &Ast, scopes: &FreshScopes) -> Rc<Branched> {
        let mut s = Stated::new(self, scopes.branched().clone());
        s.grew = !scopes.slots.is_empty();
        while std::mem::take(&mut s.grew) {
            s.used.clear();
            s.walk(a, false);
        }
        Rc::new(s.branched)
    }
}

/// What the definitions state under an ENABLED, WF or SF, as TLC reads it: the statement's own
/// operands, and the operator arguments and LET operators used there, which TLC evaluates where
/// they are used rather than where they are written ([`Branched`])
struct Stated<'l, 'a> {
    loader: &'l Loader<'a>,
    /// Each ENABLED, WF and SF stated inside an instance, and each application there that
    /// passes an operator to a parameter in `branched`, with its scope
    at: Vec<(&'l Ast, DefScope)>,
    /// The code an ENABLED reads, with the variables it primes apart there
    roots: Vec<(&'l Ast, Scope)>,
    branched: Branched,
    /// Whether the pass over the definitions listed another parameter in `branched`
    grew: bool,
    /// The scope of the definition being walked
    scope: &'l DefScope,
    /// The names bound around the code being walked, outermost first
    names: Vec<(&'l str, Lexical<'l>)>,
    /// The LET operators of the definition being walked an ENABLED has been seen to use
    used: HashSet<*const Def>,
}

/// What a name bound in a definition stands for
#[derive(Clone, Copy)]
enum Lexical<'l> {
    /// A bound variable or a value parameter
    Value,
    /// The operator parameter at this position of the definition
    Parameter(&'l Def, u32),
    /// A LET definition, with how many names are bound around its body
    Let(&'l Def, usize),
}

impl<'l, 'a> Stated<'l, 'a> {
    fn new(loader: &'l Loader<'a>, branched: Branched) -> Self {
        Stated {
            loader,
            at: Vec::new(),
            roots: Vec::new(),
            branched,
            grew: false,
            scope: &DefScope::Outside,
            names: Vec::new(),
            used: HashSet::new(),
        }
    }

    /// What every definition `loader` holds states, or nothing where no ENABLED primes a
    /// variable apart
    fn by(loader: &'l Loader<'a>, any: bool) -> Self {
        let mut s = Self::new(loader, Branched::default());
        s.grew = any;
        // a definition passes its own parameter on to one read under an ENABLED elsewhere
        while std::mem::take(&mut s.grew) {
            s.at.clear();
            s.roots.clear();
            for (d, scope) in loader.defs.iter().zip(&loader.scopes) {
                s.scope = scope;
                s.used.clear();
                s.definition(d, false);
            }
        }
        s.branched.number(&loader.defs);
        s
    }

    /// Walks the body of `d` inside its parameters; `under` tells whether an ENABLED uses it
    fn definition(&mut self, d: &'l Def, under: bool) {
        let around = self.names.len();
        for (i, (p, &arity)) in d.params.iter().zip(&d.op_arity).enumerate() {
            let bound = match arity {
                0 => Lexical::Value,
                _ => Lexical::Parameter(d, i as u32),
            };
            self.names.push((p, bound));
        }
        self.walk(&d.body, under);
        self.names.truncate(around);
    }

    /// Records that an ENABLED reads `a`, and walks it as such code
    fn read(&mut self, a: &'l Ast) {
        if let DefScope::Inside(f) = self.scope {
            self.roots.push((a, f.clone()));
        }
        self.walk(a, true);
    }

    /// Walks `a`, where `under` tells whether an ENABLED of the definition is around it
    fn walk(&mut self, a: &'l Ast, under: bool) {
        let around = self.names.len();
        match a {
            Ast::Temporal(..) if FreshScopes::primes_apart(a) => {
                if *self.scope != DefScope::Outside {
                    self.at.push((a, self.scope.clone()));
                }
                for c in lower::children(a) {
                    self.read(c);
                }
                return;
            }
            Ast::Ident(n) => {
                self.used(n, &[], under);
            }
            Ast::Apply(n, args) => {
                if self.used(n, args, under) && *self.scope != DefScope::Outside {
                    self.at.push((a, self.scope.clone()));
                }
            }
            Ast::Let(defs, body) => {
                let within = around + defs.len();
                for d in defs {
                    self.names.push((&d.name, Lexical::Let(d, within)));
                }
                for d in defs {
                    self.definition(d, under);
                }
                self.walk(body, under);
                self.names.truncate(around);
                return;
            }
            Ast::Lambda(ps, _) => self.values(ps),
            Ast::Quant(_, bs, _) | Ast::SetMap(_, bs) | Ast::FuncCons(bs, _) => {
                bs.iter().for_each(|b| self.values(&b.names));
            }
            Ast::Choose(b, _) | Ast::SetFilter(b, _) => self.values(&b.names),
            _ => {}
        }
        for c in lower::children(a) {
            self.walk(c, under);
        }
        self.names.truncate(around);
    }

    fn values(&mut self, names: &'l [String]) {
        self.names
            .extend(names.iter().map(|n| (n.as_str(), Lexical::Value)));
    }

    /// The name `n` with the arguments `args`, which the caller walks where they are
    /// written. Tells whether `n` reads one of them under an ENABLED
    fn used(&mut self, n: &lower::Name, args: &'l [Ast], under: bool) -> bool {
        let bound = self.names.iter().rev().find(|(b, _)| *b == n.as_str());
        let operator = match bound.map(|&(_, bound)| bound) {
            Some(Lexical::Value) => return false,
            Some(Lexical::Parameter(d, i)) => {
                if under {
                    self.grew |= self.branched.insert(d, i);
                }
                return false;
            }
            Some(Lexical::Let(d, within)) => {
                // one with no parameters keeps the context of the LET where TLC evaluates it, and
                // is read here where TLC enumerates it
                if under && self.used.insert(std::ptr::from_ref(d)) {
                    let inner = self.names.split_off(within);
                    if let DefScope::Inside(f) = self.scope {
                        self.roots.push((&d.body, f.clone()));
                    }
                    self.definition(d, true);
                    self.names.extend(inner);
                }
                d
            }
            // a refused occurrence stops loading where its definition is compiled
            None => match self.loader.resolve_op(n) {
                Ok(Some(id)) => &self.loader.defs[id.index()],
                Ok(None) | Err(_) => return false,
            },
        };
        let branched = self.branched.of(operator);
        for &i in branched.iter() {
            if let Some(a) = args.get(i as usize) {
                self.read(a);
            }
        }
        !branched.is_empty()
    }
}

/// The definitions an ENABLED that primes variables apart reaches, each with the variables of
/// its own scope it primes apart, which the compiler reads as a copy of the definition
struct ApartReach<'l, 'a> {
    loader: &'l Loader<'a>,
    /// Each definition reached, with those variables
    pairs: Vec<(OpId, Scope)>,
    index: HashMap<(OpId, BTreeSet<String>), usize>,
    /// Whether each one's body names one of its variables
    reads: Vec<bool>,
    /// The ones each one's body reaches
    calls: Vec<Vec<usize>>,
    /// The ones whose bodies are still to walk
    todo: Vec<usize>,
}

impl ApartReach<'_, '_> {
    /// Walks `a`, where the variables `f` are primed apart, in the body of the definition
    /// `from` lists, or in the ENABLED itself where `from` is none. A nested ENABLED starts
    /// afresh with the variables of its own statement, so it is a root of its own
    fn visit(&mut self, a: &Ast, f: &Scope, from: Option<usize>) {
        if FreshScopes::primes_apart(a) {
            return;
        }
        if let Ast::Ident(n) | Ast::Apply(n, _) = a {
            if f.contains(n.as_str()) {
                if let Some(i) = from
                    && let Some(read) = self.reads.get_mut(i)
                {
                    *read = true;
                }
            // a refused occurrence stops loading where its definition is compiled
            } else if let Ok(Some(h)) = self.loader.resolve_op(n)
                && let Some(both) = self.loader.scopes[h.index()].narrowed(f)
            {
                let j = match self.index.get(&(h, both.clone())) {
                    Some(&j) => j,
                    None => {
                        let j = self.pairs.len();
                        self.pairs.push((h, Rc::new(both.clone())));
                        self.index.insert((h, both), j);
                        self.reads.push(false);
                        self.calls.push(Vec::new());
                        self.todo.push(j);
                        j
                    }
                };
                if let Some(i) = from
                    && let Some(calls) = self.calls.get_mut(i)
                {
                    calls.push(j);
                }
            }
        }
        for c in lower::children(a) {
            self.visit(c, f, from);
        }
    }
}
