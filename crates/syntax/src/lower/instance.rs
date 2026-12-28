//! `I == INSTANCE M WITH x <- e, ...`, by rewriting
//!
//! Every definition D of M (and of the modules M extends) becomes a definition `I!D` of the
//! instantiating module, its body renamed so that
//! - a reference to another definition of M is to its `I!` copy
//! - a constant or variable x of M named in WITH is a reference to a new zero-argument
//!   definition `I!__sub_x == e`, evaluated in the instantiating module's scope, so nothing M
//!   binds can capture a name in e (and `x'` is `e'`: e evaluated in the next state)
//! - a constant or variable of M not named in WITH is left as it is: the same name in the
//!   instantiating module (TLA+'s implicit substitution)
//! - names M binds (parameters, quantifiers, LET) shadow all of the above
//!
//! M's operator symbols are resolved already ([`resolve_symbols`](super::resolve_symbols)):
//! an application of a symbol M defines or declares is a call of it, renamed as any other
//! (`I!++(a, b)`, `I!-.(a)`, `I!^+(a)`), while [`Ast::Bin`] and [`Ast::Neg`] are TLA+'s and the
//! standard modules' operators, which no expansion renames
//!
//! A bare `INSTANCE M` does the same with no `I!` prefix, naming its substitutions
//! `M!__sub_x`. A parameterized instance's parameters are left to the caller. An operator
//! constant of M, `F(_, _)` or an infix, prefix or postfix one such as `_ ++ _`, that WITH
//! substitutes by a LAMBDA, by an operator's name or by an operator symbol (which lowers to a
//! LAMBDA) makes `I!__sub_F` an operator of the same arity ([`operator_substitute`]), which
//! M's applications of F call, symbol or not, and its uses of F as an argument pass. Any other
//! substitution of an operator constant cannot be expanded where M applies it or passes it on;
//! that is an error. So is an instance brought from a LET whose implicit substitution would
//! take a name bound around it, which module level cannot see

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::{
    Ast, Bound, Def, Instance, InstanceRole, InternalRef, Module, Name, Origin, PathEl, Site,
};

/// The definitions and assumptions an instance brings into the instantiating module
#[derive(Debug)]
pub struct Expanded {
    /// The substitutions' definitions `I!__sub_x`, then each renamed definition of the group
    pub defs: Vec<Arc<Def>>,
    /// The group's assumptions, renamed
    pub assumes: Vec<Ast>,
    /// Each renamed definition: its new name, then its module of origin and its name there
    pub origins: Vec<(String, (String, String))>,
    /// Each renamed definition that is a bare INSTANCE's copy in its module: its new name,
    /// then the module that made the copy
    pub copied_by: Vec<(String, String)>,
    /// Each renamed definition whose body a substituting bare INSTANCE wrapped: its new name,
    /// then those modules, innermost first
    pub wrapped_by: Vec<(String, Vec<String>)>,
    /// The names the renamed definitions read that stand for the group's own declarations,
    /// under their new names ([`Module::internal_refs`])
    pub internal_refs: Vec<InternalRef>,
}

struct Rewrite {
    prefix: String,
    /// Each definition in the instantiated group mapped to whether it was already wrapped in a
    /// `SubstInNode` before this expansion
    defs: HashMap<String, bool>,
    subs: HashMap<String, String>,
    /// The operator constants substituted other than by themselves
    operators: HashSet<String>,
    /// Those of them whose `__sub_` definition is an operator of their arity, which M applies
    /// and passes on in their place
    callable: HashSet<String>,
    /// The names substituted by themselves, `F <- F`, whose applications keep naming the
    /// instantiating module's F, as TLA+ means
    identity: HashSet<String>,
    /// The first substituted name found applied to arguments, and the definition applying it
    applied: RefCell<Option<(String, String)>>,
    /// The definition being rewritten, for that error
    current: RefCell<String>,
    /// The group's definitions the one being rewritten reads, by their names in the group
    reads: RefCell<HashSet<String>>,
}

impl Rewrite {
    fn name(&self, n: &Name, bound: &[String]) -> Option<(String, Origin)> {
        if bound.iter().any(|b| b == n.as_str()) {
            return None;
        }
        if let Some(s) = self.subs.get(n.as_str()) {
            return Some((s.clone(), n.origin()));
        }
        if let Some(&was_wrapped) = self.defs.get(n.as_str()) {
            self.reads.borrow_mut().insert(n.as_str().to_owned());
            let origin = match n.origin() {
                Origin::Internal => Origin::Internal,
                Origin::Written if was_wrapped => Origin::Written,
                Origin::Written => Origin::Internal,
            };
            return Some((format!("{}{}", self.prefix, n.as_str()), origin));
        }
        None
    }

    fn def(
        &self,
        d: &Def,
        bound: &mut Vec<String>,
        name: String,
        origin: Option<(String, String)>,
        instance: InstanceRole,
    ) -> Arc<Def> {
        let n = bound.len();
        bound.extend(d.params.iter().cloned());
        let body = self.ast(&d.body, bound);
        bound.truncate(n);
        Arc::new(Def {
            name,
            params: d.params.clone(),
            op_arity: d.op_arity.clone(),
            body,
            in_recursive: d.in_recursive,
            instance,
            origin,
        })
    }

    fn bound(&self, b: &Bound, bound: &mut Vec<String>) -> Bound {
        Bound {
            names: b.names.clone(),
            tuple: b.tuple,
            set: self.ast(&b.set, bound),
            shares_set: b.shares_set,
        }
    }

    /// A binder: the sets are rewritten outside the scope they open
    fn scoped(&self, bs: &[Bound], body: &Ast, bound: &mut Vec<String>) -> (Vec<Bound>, Ast) {
        let bs: Vec<Bound> = bs.iter().map(|b| self.bound(b, bound)).collect();
        let n = bound.len();
        bound.extend(bs.iter().flat_map(|b| b.names.iter().cloned()));
        let body = self.ast(body, bound);
        bound.truncate(n);
        (bs, body)
    }

    fn all(&self, v: &[Ast], bound: &mut Vec<String>) -> Vec<Ast> {
        v.iter().map(|x| self.ast(x, bound)).collect()
    }

    /// Records that the definition being rewritten uses the substituted operator `n`
    fn operator_use(&self, n: &str, bound: &[String]) {
        if !bound.iter().any(|b| b == n) && !self.identity.contains(n) {
            let mut applied = self.applied.borrow_mut();
            if applied.is_none() {
                *applied = Some((n.to_owned(), self.current.borrow().clone()));
            }
        }
    }

    fn ast(&self, a: &Ast, bound: &mut Vec<String>) -> Ast {
        let b = |x: Ast| Box::new(x);
        match a {
            Ast::Num(_) | Ast::Str(_) | Ast::Bool(_) | Ast::At => a.clone(),
            Ast::Ident(n) => {
                // an operator constant passed as an argument
                if self.operators.contains(n.as_str()) && !self.callable.contains(n.as_str()) {
                    self.operator_use(n, bound);
                }
                // the copy is an occurrence of its own, apart from the one it copies
                let (text, origin) = self
                    .name(n, bound)
                    .unwrap_or_else(|| (n.to_string(), n.origin()));
                Ast::Ident(n.copied_as_origin(text, origin))
            }
            Ast::Intrinsic(op, args) => Ast::Intrinsic(*op, self.all(args, bound)),
            Ast::Apply(n, args) => {
                // `I!__sub_F` takes no arguments unless it is callable, so an applied F
                // cannot become it otherwise
                let (text, origin) =
                    if self.subs.contains_key(n.as_str()) && !self.callable.contains(n.as_str()) {
                        self.operator_use(n, bound);
                        (n.to_string(), n.origin())
                    } else {
                        self.name(n, bound)
                            .unwrap_or_else(|| (n.to_string(), n.origin()))
                    };
                Ast::Apply(n.copied_as_origin(text, origin), self.all(args, bound))
            }
            Ast::Label(x) => Ast::Label(b(self.ast(x, bound))),
            Ast::Prime(x) => Ast::Prime(b(self.ast(x, bound))),
            Ast::Unchanged(x) => Ast::Unchanged(b(self.ast(x, bound))),
            Ast::Not(x) => Ast::Not(b(self.ast(x, bound))),
            Ast::Neg(x) => Ast::Neg(b(self.ast(x, bound))),
            Ast::And(v) => Ast::And(self.all(v, bound)),
            Ast::Or(v) => Ast::Or(self.all(v, bound)),
            Ast::Bin(op, l, r) => {
                let l = self.ast(l, bound);
                Ast::Bin(op, b(l), b(self.ast(r, bound)))
            }
            Ast::Product(v) => Ast::Product(self.all(v, bound)),
            Ast::Prefix(op, x) => Ast::Prefix(op, b(self.ast(x, bound))),
            Ast::If(c, t, e) => Ast::If(
                b(self.ast(c, bound)),
                b(self.ast(t, bound)),
                b(self.ast(e, bound)),
            ),
            Ast::Case(arms, other) => Ast::Case(
                arms.iter()
                    .map(|(p, e)| (self.ast(p, bound), self.ast(e, bound)))
                    .collect(),
                other.as_ref().map(|o| b(self.ast(o, bound))),
            ),
            Ast::Let(defs, body) => {
                let n = bound.len();
                bound.extend(defs.iter().map(|d| d.name.clone()));
                let defs = defs
                    .iter()
                    .map(|d| self.def(d, bound, d.name.clone(), d.origin.clone(), d.instance))
                    .collect();
                let body = self.ast(body, bound);
                bound.truncate(n);
                Ast::Let(defs, b(body))
            }
            Ast::LetInstance(inst, body) => {
                let n = bound.len();
                bound.extend(inst.params.iter().map(|(name, _)| name.clone()));
                let subs = inst
                    .subs
                    .iter()
                    .map(|(x, e)| (x.clone(), self.ast(e, bound)))
                    .collect();
                bound.truncate(n);
                Ast::LetInstance(
                    Box::new(Instance {
                        subs,
                        ..(**inst).clone()
                    }),
                    b(self.ast(body, bound)),
                )
            }
            Ast::Quant(forall, bs, body) => {
                let (bs, body) = self.scoped(bs, body, bound);
                Ast::Quant(*forall, bs, b(body))
            }
            Ast::Choose(bd, body) | Ast::SetFilter(bd, body) => {
                let (mut bs, body) = self.scoped(std::slice::from_ref(&**bd), body, bound);
                let bd = Box::new(bs.pop().expect("one bound in, one bound out"));
                if matches!(a, Ast::Choose(..)) {
                    Ast::Choose(bd, b(body))
                } else {
                    Ast::SetFilter(bd, b(body))
                }
            }
            Ast::SetMap(body, bs) => {
                let (bs, body) = self.scoped(bs, body, bound);
                Ast::SetMap(b(body), bs)
            }
            Ast::FuncCons(bs, body) => {
                let (bs, body) = self.scoped(bs, body, bound);
                Ast::FuncCons(bs, b(body))
            }
            Ast::SetEnum(v) => Ast::SetEnum(self.all(v, bound)),
            Ast::FuncSet(d, r) => Ast::FuncSet(b(self.ast(d, bound)), b(self.ast(r, bound))),
            Ast::Record(fs) => Ast::Record(
                fs.iter()
                    .map(|(f, e)| (f.clone(), self.ast(e, bound)))
                    .collect(),
            ),
            Ast::RecordSet(fs) => Ast::RecordSet(
                fs.iter()
                    .map(|(f, e)| (f.clone(), self.ast(e, bound)))
                    .collect(),
            ),
            Ast::Except(f, ups) => Ast::Except(
                b(self.ast(f, bound)),
                ups.iter()
                    .map(|(path, v)| {
                        let path = path
                            .iter()
                            .map(|el| match el {
                                PathEl::Idx(ix) => PathEl::Idx(self.all(ix, bound)),
                                PathEl::Field(f) => PathEl::Field(f.clone()),
                            })
                            .collect();
                        (path, self.ast(v, bound))
                    })
                    .collect(),
            ),
            Ast::App(f, args) => Ast::App(b(self.ast(f, bound)), self.all(args, bound)),
            Ast::Field(r, f) => Ast::Field(b(self.ast(r, bound)), f.clone()),
            Ast::Tuple(v) => Ast::Tuple(self.all(v, bound)),
            Ast::Lambda(ps, body) => {
                let n = bound.len();
                bound.extend(ps.iter().cloned());
                let body = self.ast(body, bound);
                bound.truncate(n);
                Ast::Lambda(ps.clone(), b(body))
            }
            Ast::BoxAction(x, v) => Ast::BoxAction(b(self.ast(x, bound)), b(self.ast(v, bound))),
            Ast::Temporal(k, v, _) => Ast::Temporal(k, self.all(v, bound), Site::fresh()),
        }
    }
}

/// The arity of `x` where a module of `group` declares it a constant: `F(_, _)` takes two,
/// and any other constant none
pub fn constant_arity(group: &[Module], x: &str) -> usize {
    group
        .iter()
        .find_map(|m| m.constant_arity.get(x))
        .copied()
        .unwrap_or(0)
}

/// The parameters and body of the definition `I!__sub_F` for the WITH substitution `F <- e` of
/// an operator constant `F` of `arity` arguments, when M can call it in F's place: a LAMBDA of
/// that many parameters is its own body, and an operator's name `G` is applied to parameters
/// named `F!1`, `F!2` and so on, which no TLA+ source can write. An infix, prefix or postfix
/// constant is no different: the expansion calls `I!__sub_F` where M applies its symbol. None
/// for a constant that takes no arguments, and for any other expression
pub fn operator_substitute(x: &str, arity: usize, e: &Ast) -> Option<(Vec<String>, Ast)> {
    if arity == 0 {
        return None;
    }
    match e {
        Ast::Lambda(ps, body) if ps.len() == arity => Some((ps.clone(), (**body).clone())),
        Ast::Ident(g) => {
            let ps: Vec<String> = (1..=arity).map(|i| format!("{x}!{i}")).collect();
            let args = ps
                .iter()
                .map(|p| Ast::Ident(Name::synthetic(p.as_str(), Origin::Written)))
                .collect();
            Some((ps, Ast::Apply(g.as_synthetic(), args)))
        }
        _ => None,
    }
}

/// The operator the definition `d` passes on unchanged, where an expansion made `d` for a
/// substitution `F <- G` ([`operator_substitute`]) rather than for a LAMBDA the source wrote. A
/// parameterized instance's parameters come before `d`'s own
pub fn passed_operator(d: &Def) -> Option<&Name> {
    let (_, x) = d.name.rsplit_once("!__sub_")?;
    let own = |p: &str| {
        p.strip_prefix(x)
            .and_then(|p| p.strip_prefix('!'))
            .is_some_and(|i| i.parse::<usize>().is_ok())
    };
    let params = &d.params[d.params.iter().position(|p| own(p))?..];
    let Ast::Apply(g, args) = &d.body else {
        return None;
    };
    let last = &args[args.len().checked_sub(params.len())?..];
    let same = |(p, a): (&String, &Ast)| matches!(a, Ast::Ident(n) if n == p);
    (d.instance == InstanceRole::Substitution && params.iter().zip(last).all(same)).then_some(g)
}

/// Expands `inst` over `group`: the instantiated module and the modules it extends, each with
/// its own instances already expanded into its definitions and the operator symbols it binds,
/// itself or through the modules it extends and instantiates, resolved
/// ([`resolve_symbols`](super::resolve_symbols))
///
/// Fails when WITH substitutes a name that no module of the group declares as a constant or
/// variable, or when it substitutes an operator constant that the group applies or passes on,
/// other than by itself (`F <- F`) or as [`operator_substitute`] allows. The instance's
/// parameters are not threaded through the definitions; a caller that supports parameterized
/// instances adds them
pub fn expand(inst: &Instance, group: &[Module]) -> Result<Expanded, String> {
    let prefix = if inst.name.is_empty() {
        String::new()
    } else {
        format!("{}!", inst.name)
    };
    let declared: HashSet<&str> = group
        .iter()
        .flat_map(|m| m.constants.iter().chain(m.variables.iter()))
        .map(String::as_str)
        .collect();
    let owner = if inst.name.is_empty() {
        &inst.module
    } else {
        &inst.name
    };
    let mut subs = HashMap::new();
    let mut callable = HashSet::new();
    let mut defs = Vec::new();
    for (x, e) in &inst.subs {
        if !declared.contains(x.as_str()) {
            return Err(format!(
                "INSTANCE {}: {x} is not a constant or variable of {}",
                inst.module, inst.module
            ));
        }
        let arity = constant_arity(group, x);
        // an identity substitution `F <- F` of an operator constant leaves `F` naming the
        // instantiating module's operator directly in both calls and higher-order uses, without
        // emitting a bogus 0-ary `I!__sub_F == F` definition
        if arity > 0 && matches!(e, Ast::Ident(y) if y == x) {
            continue;
        }
        let name = format!("{owner}!__sub_{x}");
        let (params, body) = match operator_substitute(x, arity, e) {
            Some((params, body)) => {
                callable.insert(x.clone());
                (params, body)
            }
            None => (vec![], e.clone()),
        };
        defs.push(Arc::new(Def {
            name: name.clone(),
            op_arity: vec![0; params.len()],
            params,
            body,
            in_recursive: false,
            origin: None,
            instance: InstanceRole::Substitution,
        }));
        subs.insert(x.clone(), name);
    }
    let identity: HashSet<String> = inst
        .subs
        .iter()
        .filter(|(x, e)| matches!(e, Ast::Ident(y) if y == x))
        .map(|(x, _)| x.clone())
        .collect();
    let operators = inst
        .subs
        .iter()
        .map(|(x, _)| x)
        .filter(|x| !identity.contains(*x))
        .filter(|x| group.iter().any(|m| m.constant_arity.contains_key(*x)))
        .cloned()
        .collect();
    let rw = Rewrite {
        prefix: prefix.clone(),
        defs: group
            .iter()
            .flat_map(|m| m.defs.iter().map(|d| (d.name.clone(), d.is_wrapped())))
            .collect(),
        subs,
        operators,
        callable,
        identity,
        applied: RefCell::new(None),
        current: RefCell::new(String::new()),
        reads: RefCell::new(HashSet::new()),
    };
    let mut origins = Vec::new();
    let mut copied_by = Vec::new();
    let mut wrapped_by = Vec::new();
    let mut internal_refs = Vec::new();
    for m in group {
        for d in &m.defs {
            *rw.current.borrow_mut() = d.name.clone();
            rw.reads.borrow_mut().clear();
            let name = format!("{prefix}{}", d.name);
            let origin = m
                .origins
                .get(&d.name)
                .cloned()
                .unwrap_or_else(|| (m.name.clone(), d.name.clone()));
            origins.push((name.clone(), origin.clone()));
            if let Some(by) = m.copied_by.get(&d.name) {
                copied_by.push((name.clone(), by.clone()));
            }
            if let Some(by) = m.wrapped_by.get(&d.name) {
                wrapped_by.push((name.clone(), by.clone()));
            }
            let role = if declared.is_empty() || d.instance == InstanceRole::Substitution {
                d.instance
            } else {
                InstanceRole::SubstitutedCopy
            };
            defs.push(rw.def(d, &mut Vec::new(), name.clone(), Some(origin), role));
            let mut reads: Vec<String> = rw.reads.borrow_mut().drain().collect();
            reads.sort();
            for n in reads {
                // a copy the group's module made reads that module's declarations already,
                // as the module recorded; a named copy it reads is a declaration of its own
                if let Some(r) = m
                    .internal_refs
                    .iter()
                    .find(|r| r.def == d.name && r.names == n)
                {
                    internal_refs.push(InternalRef {
                        def: name.clone(),
                        names: format!("{prefix}{n}"),
                        ..r.clone()
                    });
                    continue;
                }
                let Some(gm) = group.iter().find(|g| g.defs.iter().any(|x| x.name == n)) else {
                    continue;
                };
                if gm.named_copies.contains(&n) {
                    continue;
                }
                let (module, written) = gm
                    .origins
                    .get(&n)
                    .cloned()
                    .unwrap_or_else(|| (gm.name.clone(), n.clone()));
                internal_refs.push(InternalRef {
                    def: name.clone(),
                    names: format!("{prefix}{n}"),
                    module,
                    name: written,
                    copied_by: gm.copied_by.get(&n).cloned(),
                });
            }
        }
    }
    *rw.current.borrow_mut() = "an ASSUME".to_owned();
    let assumes = group
        .iter()
        .flat_map(|m| m.assumes.iter())
        .map(|a| rw.ast(&a.expr, &mut Vec::new()))
        .collect();
    if let Some((x, def)) = rw.applied.into_inner() {
        return Err(format!(
            "INSTANCE {}: WITH substitutes {x}, which {def} uses as an operator",
            inst.module
        ));
    }
    Ok(Expanded {
        defs,
        assumes,
        origins,
        copied_by,
        wrapped_by,
        internal_refs,
    })
}

/// All `CONSTANT` and `VARIABLE` names declared by any module in `group`
pub fn declared_params(group: &[Module]) -> HashSet<String> {
    group
        .iter()
        .flat_map(|m| m.constants.iter().chain(m.variables.iter()))
        .cloned()
        .collect()
}

/// Free names referenced by definitions of `group` that are neither defined in `group` nor
/// declared as a `CONSTANT` or `VARIABLE` of `group` (typically standard or imported operators
/// such as `Len`). Expanding a `LET`-scoped `INSTANCE` must not let surrounding caller locals
/// capture these names.
pub fn free_external_names(group: &[Module]) -> HashSet<String> {
    let own_defs: HashSet<&str> = group
        .iter()
        .flat_map(|m| m.defs.iter().map(|d| d.name.as_str()))
        .collect();
    let declared: HashSet<&str> = group
        .iter()
        .flat_map(|m| m.constants.iter().chain(m.variables.iter()))
        .map(String::as_str)
        .collect();

    fn walk(
        a: &Ast,
        own_defs: &HashSet<&str>,
        declared: &HashSet<&str>,
        bound: &mut Vec<String>,
        out: &mut HashSet<String>,
    ) {
        let mut record = |n: &str| {
            if !bound.iter().any(|b| b == n) && !own_defs.contains(n) && !declared.contains(n) {
                out.insert(n.to_string());
            }
        };
        match a {
            Ast::Ident(n) => record(n),
            Ast::Apply(n, args) => {
                record(n);
                for arg in args {
                    walk(arg, own_defs, declared, bound, out);
                }
            }
            Ast::Let(defs, body) => {
                let n = bound.len();
                bound.extend(defs.iter().map(|d| d.name.clone()));
                for d in defs {
                    let m = bound.len();
                    bound.extend(d.params.iter().cloned());
                    walk(&d.body, own_defs, declared, bound, out);
                    bound.truncate(m);
                }
                walk(body, own_defs, declared, bound, out);
                bound.truncate(n);
            }
            Ast::LetInstance(inst, body) => {
                let n = bound.len();
                bound.extend(inst.params.iter().map(|(name, _)| name.clone()));
                for (_, e) in &inst.subs {
                    walk(e, own_defs, declared, bound, out);
                }
                bound.truncate(n);
                walk(body, own_defs, declared, bound, out);
            }
            Ast::Quant(_, bs, body) | Ast::SetMap(body, bs) | Ast::FuncCons(bs, body) => {
                for b in bs {
                    walk(&b.set, own_defs, declared, bound, out);
                }
                let n = bound.len();
                for b in bs {
                    bound.extend(b.names.iter().cloned());
                }
                walk(body, own_defs, declared, bound, out);
                bound.truncate(n);
            }
            Ast::Choose(b, body) | Ast::SetFilter(b, body) => {
                walk(&b.set, own_defs, declared, bound, out);
                let n = bound.len();
                bound.extend(b.names.iter().cloned());
                walk(body, own_defs, declared, bound, out);
                bound.truncate(n);
            }
            Ast::Lambda(ps, body) => {
                let n = bound.len();
                bound.extend(ps.iter().cloned());
                walk(body, own_defs, declared, bound, out);
                bound.truncate(n);
            }
            _ => {
                for c in super::children(a) {
                    walk(c, own_defs, declared, bound, out);
                }
            }
        }
    }

    let mut out = HashSet::new();
    let mut bound = Vec::new();
    for m in group {
        for d in &m.defs {
            bound.clear();
            bound.extend(d.params.iter().cloned());
            walk(&d.body, &own_defs, &declared, &mut bound, &mut out);
        }
    }
    out
}

fn has_let_instance(a: &Ast) -> bool {
    matches!(a, Ast::LetInstance(..)) || super::children(a).into_iter().any(has_let_instance)
}

fn lookup_rename<'a>(renames: &'a [(String, String)], name: &str) -> Option<&'a str> {
    renames
        .iter()
        .rev()
        .find(|(k, _)| k == name)
        .map(|(_, v)| v.as_str())
}

fn fresh_shadow_name(orig: &str, next_id: &mut usize) -> String {
    let id = *next_id;
    *next_id += 1;
    format!("{orig}${id}")
}

/// Strips the `$<digits>` hygiene suffix added by [`alpha_rename_let_instance_shadows`] so
/// user-facing action labels show the original TLA+ identifier
pub fn strip_hygiene_suffix(name: &str) -> &str {
    match name.rsplit_once('$') {
        Some((orig, id))
            if !orig.is_empty() && !id.is_empty() && id.bytes().all(|b| b.is_ascii_digit()) =>
        {
            orig
        }
        _ => name,
    }
}

fn rename_ast_for_let_instances(
    a: &Ast,
    shadows: &HashSet<String>,
    inst_declared: &HashMap<String, HashSet<String>>,
    renames: &mut Vec<(String, String)>,
    next_id: &mut usize,
) -> Ast {
    match a {
        Ast::Ident(n) => {
            let n2 = lookup_rename(renames, n).unwrap_or(n);
            Ast::Ident(n.copied_as(n2))
        }
        Ast::Apply(n, args) => {
            let n2 = lookup_rename(renames, n).unwrap_or(n).to_string();
            let args = args
                .iter()
                .map(|x| rename_ast_for_let_instances(x, shadows, inst_declared, renames, next_id))
                .collect();
            Ast::Apply(n.copied_as(n2), args)
        }
        Ast::Let(defs, body) => {
            let encloses = has_let_instance(body) || defs.iter().any(|d| has_let_instance(&d.body));
            let mark = renames.len();
            let mut new_names = Vec::with_capacity(defs.len());
            for d in defs {
                if encloses && shadows.contains(&d.name) {
                    let f = fresh_shadow_name(&d.name, next_id);
                    renames.push((d.name.clone(), f.clone()));
                    new_names.push(f);
                } else {
                    if lookup_rename(renames, &d.name).is_some() {
                        renames.push((d.name.clone(), d.name.clone()));
                    }
                    new_names.push(d.name.clone());
                }
            }
            let mut new_defs = Vec::with_capacity(defs.len());
            for (d, name) in defs.iter().zip(new_names) {
                let d_encloses = has_let_instance(&d.body);
                let pmark = renames.len();
                let mut new_params = Vec::with_capacity(d.params.len());
                for p in &d.params {
                    if d_encloses && shadows.contains(p) {
                        let f = fresh_shadow_name(p, next_id);
                        renames.push((p.clone(), f.clone()));
                        new_params.push(f);
                    } else {
                        if lookup_rename(renames, p).is_some() {
                            renames.push((p.clone(), p.clone()));
                        }
                        new_params.push(p.clone());
                    }
                }
                let body =
                    rename_ast_for_let_instances(&d.body, shadows, inst_declared, renames, next_id);
                renames.truncate(pmark);
                new_defs.push(Arc::new(Def {
                    name,
                    params: new_params,
                    op_arity: d.op_arity.clone(),
                    in_recursive: d.in_recursive,
                    body,
                    instance: d.instance,
                    origin: d.origin.clone(),
                }));
            }
            let body = rename_ast_for_let_instances(body, shadows, inst_declared, renames, next_id);
            renames.truncate(mark);
            Ast::Let(new_defs, Box::new(body))
        }
        Ast::Quant(forall, bs, body) => {
            let (bs, body) = rename_scoped(bs, body, shadows, inst_declared, renames, next_id);
            Ast::Quant(*forall, bs, Box::new(body))
        }
        Ast::SetMap(body, bs) => {
            let (bs, body) = rename_scoped(bs, body, shadows, inst_declared, renames, next_id);
            Ast::SetMap(Box::new(body), bs)
        }
        Ast::FuncCons(bs, body) => {
            let (bs, body) = rename_scoped(bs, body, shadows, inst_declared, renames, next_id);
            Ast::FuncCons(bs, Box::new(body))
        }
        Ast::Choose(b, body) => {
            let (mut bs, body) = rename_scoped(
                std::slice::from_ref(b.as_ref()),
                body,
                shadows,
                inst_declared,
                renames,
                next_id,
            );
            Ast::Choose(Box::new(bs.remove(0)), Box::new(body))
        }
        Ast::SetFilter(b, body) => {
            let (mut bs, body) = rename_scoped(
                std::slice::from_ref(b.as_ref()),
                body,
                shadows,
                inst_declared,
                renames,
                next_id,
            );
            Ast::SetFilter(Box::new(bs.remove(0)), Box::new(body))
        }
        Ast::Lambda(ps, body) => {
            let encloses = has_let_instance(body);
            let mark = renames.len();
            let mut new_ps = Vec::with_capacity(ps.len());
            for p in ps {
                if encloses && shadows.contains(p) {
                    let f = fresh_shadow_name(p, next_id);
                    renames.push((p.clone(), f.clone()));
                    new_ps.push(f);
                } else {
                    if lookup_rename(renames, p).is_some() {
                        renames.push((p.clone(), p.clone()));
                    }
                    new_ps.push(p.clone());
                }
            }
            let body = rename_ast_for_let_instances(body, shadows, inst_declared, renames, next_id);
            renames.truncate(mark);
            Ast::Lambda(new_ps, Box::new(body))
        }
        Ast::LetInstance(inst, body) => {
            let mark = renames.len();
            let mut new_params = Vec::with_capacity(inst.params.len());
            for (p, arity) in &inst.params {
                if shadows.contains(p) {
                    let f = fresh_shadow_name(p, next_id);
                    renames.push((p.clone(), f.clone()));
                    new_params.push((f, *arity));
                } else {
                    if lookup_rename(renames, p).is_some() {
                        renames.push((p.clone(), p.clone()));
                    }
                    new_params.push((p.clone(), *arity));
                }
            }
            let mut new_subs: Vec<(String, Ast)> = inst
                .subs
                .iter()
                .map(|(x, e)| {
                    (
                        x.clone(),
                        rename_ast_for_let_instances(e, shadows, inst_declared, renames, next_id),
                    )
                })
                .collect();
            // If an enclosing local or instance parameter matching a declared parameter of this
            // instance was renamed for hygiene (because a sibling instance uses the same name as
            // an external operator), preserve its implicit capture as an explicit WITH
            // substitution to the renamed local.
            if let Some(declared) = inst_declared.get(&inst.module) {
                let mut implicit: Vec<&String> = declared
                    .iter()
                    .filter(|c| !new_subs.iter().any(|(y, _)| y == *c))
                    .collect();
                implicit.sort();
                for c in implicit {
                    if let Some(renamed) = lookup_rename(renames, c)
                        && renamed != c.as_str()
                    {
                        new_subs.push((
                            c.clone(),
                            Ast::Ident(Name::with_written(renamed, c.as_str())),
                        ));
                    }
                }
            }
            renames.truncate(mark);
            let new_inst = Instance {
                params: new_params,
                subs: new_subs,
                ..(**inst).clone()
            };
            let body = rename_ast_for_let_instances(body, shadows, inst_declared, renames, next_id);
            Ast::LetInstance(Box::new(new_inst), Box::new(body))
        }
        _ => super::map_children(a, &mut |c| {
            rename_ast_for_let_instances(c, shadows, inst_declared, renames, next_id)
        }),
    }
}

fn rename_scoped(
    bs: &[Bound],
    body: &Ast,
    shadows: &HashSet<String>,
    inst_declared: &HashMap<String, HashSet<String>>,
    renames: &mut Vec<(String, String)>,
    next_id: &mut usize,
) -> (Vec<Bound>, Ast) {
    let encloses = has_let_instance(body);
    let mut new_bs = Vec::with_capacity(bs.len());
    for b in bs {
        let set = rename_ast_for_let_instances(&b.set, shadows, inst_declared, renames, next_id);
        new_bs.push(Bound {
            names: b.names.clone(),
            tuple: b.tuple,
            set,
            shares_set: b.shares_set,
        });
    }
    let mark = renames.len();
    for b in &mut new_bs {
        for n in &mut b.names {
            if encloses && shadows.contains(n.as_str()) {
                let f = fresh_shadow_name(n, next_id);
                renames.push((n.clone(), f.clone()));
                *n = f;
            } else if lookup_rename(renames, n).is_some() {
                renames.push((n.clone(), n.clone()));
            }
        }
    }
    let body = rename_ast_for_let_instances(body, shadows, inst_declared, renames, next_id);
    renames.truncate(mark);
    (new_bs, body)
}

/// Alpha-renames local bindings in `def` that enclose an [`Ast::LetInstance`] and shadow any
/// name in `shadows` (free external names used by instantiated modules), preserving implicit
/// parameter capture via `inst_declared`
pub fn alpha_rename_let_instance_shadows(
    def: &Def,
    shadows: &HashSet<String>,
    inst_declared: &HashMap<String, HashSet<String>>,
) -> Def {
    if shadows.is_empty() || !has_let_instance(&def.body) {
        return Def {
            name: def.name.clone(),
            params: def.params.clone(),
            op_arity: def.op_arity.clone(),
            in_recursive: def.in_recursive,
            body: def.body.clone(),
            instance: def.instance,
            origin: def.origin.clone(),
        };
    }
    let mut renames = Vec::new();
    let mut next_id = 0usize;
    let mut new_params = Vec::with_capacity(def.params.len());
    for p in &def.params {
        if shadows.contains(p) {
            let f = fresh_shadow_name(p, &mut next_id);
            renames.push((p.clone(), f.clone()));
            new_params.push(f);
        } else {
            new_params.push(p.clone());
        }
    }
    let body = rename_ast_for_let_instances(
        &def.body,
        shadows,
        inst_declared,
        &mut renames,
        &mut next_id,
    );
    Def {
        name: def.name.clone(),
        params: new_params,
        op_arity: def.op_arity.clone(),
        in_recursive: def.in_recursive,
        body,
        instance: def.instance,
        origin: def.origin.clone(),
    }
}

/// Alpha-renames local bindings in an `ASSUME` expression that enclose an [`Ast::LetInstance`]
/// and shadow any name in `shadows`
pub fn alpha_rename_let_instance_shadows_ast(
    expr: &Ast,
    shadows: &HashSet<String>,
    inst_declared: &HashMap<String, HashSet<String>>,
) -> Ast {
    if shadows.is_empty() || !has_let_instance(expr) {
        return expr.clone();
    }
    let mut renames = Vec::new();
    let mut next_id = 0usize;
    rename_ast_for_let_instances(expr, shadows, inst_declared, &mut renames, &mut next_id)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower::parse_module;

    #[test]
    fn free_external_names_binds_let_instance_params_and_skips_spurious_rename() {
        let m = parse_module(
            "M",
            "\
---- MODULE M ----
Op == LET I(p) == INSTANCE Inner WITH c <- p, d <- Ext IN I(1)!Val
====
",
        )
        .unwrap();

        let free = free_external_names(std::slice::from_ref(&m));
        assert!(
            !free.contains("p"),
            "LetInstance parameter p must be bound, got {free:?}"
        );
        assert!(free.contains("Ext"));

        // caller local `p` enclosing a LET INSTANCE M must not be spuriously alpha-renamed,
        // while a caller local `Ext` that shadows M's free external name is alpha-renamed
        let caller_mod = parse_module(
            "CallerMod",
            "\
---- MODULE CallerMod ----
Caller(p, Ext) == LET J == INSTANCE M IN p + Ext + J!Op
====
",
        )
        .unwrap();
        let caller = &caller_mod.defs[0];
        let renamed = alpha_rename_let_instance_shadows(caller, &free, &HashMap::new());
        assert_eq!(renamed.params[0], "p");
        assert_ne!(renamed.params[1], "Ext");
    }
}
