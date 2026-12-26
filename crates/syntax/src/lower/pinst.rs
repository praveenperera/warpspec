//! Parameterized instances, `P(x) == INSTANCE M`
//!
//! `M`'s definitions expand as for `P == INSTANCE M` and each takes the instance's parameters
//! first, so a use `P(a)!Op(b)`, which the front end lowers to `P!Op(a, b)`, passes them, and
//! `P(a)!Thm` names the statement of a theorem `Thm` of `M`. A parameter is either a constant
//! of `M` that the `WITH` clause does not substitute, so `M`'s own definitions read it and
//! cannot bind it, or a name `M` does not declare, which only the `WITH` clause reads, and
//! which `M` may then use for names of its own. The definitions take the parameters under
//! names no TLA+ source can write (`param_name`), so neither meaning captures the other. `M`
//! may declare variables: the definition `P!__sub_v` of a substitution `v <- e` takes the
//! parameters too when `e` reads one, so `v` reads `e` with the instance's arguments, `v' = e2`
//! assigns the variable `e` names through them, and `UNCHANGED v` keeps it

use super::{
    Ast, Bound, Def, Expanded, Instance, Module, Name, Origin, children, constant_arity,
    map_children, operator_substitute, rename,
};
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

/// Every name `a` binds: quantified, CHOOSE, set and function variables, LAMBDA parameters, and
/// LET definitions with their parameters
fn bound_names(a: &Ast, out: &mut HashSet<String>) {
    let mut bs = |v: &[Bound]| out.extend(v.iter().flat_map(|b| b.names.clone()));
    match a {
        Ast::Quant(_, v, _) | Ast::SetMap(_, v) | Ast::FuncCons(v, _) => bs(v),
        Ast::Choose(b, _) | Ast::SetFilter(b, _) => bs(std::slice::from_ref(&**b)),
        Ast::Lambda(ps, _) => out.extend(ps.iter().cloned()),
        Ast::Let(ds, _) => {
            for d in ds {
                out.insert(d.name.clone());
                out.extend(d.params.iter().cloned());
            }
        }
        Ast::LetInstance(inst, _) => out.extend(inst.params.iter().map(|(name, _)| name.clone())),
        _ => {}
    }
    for c in children(a) {
        bound_names(c, out);
    }
}

/// Whether `a` calls `n` with arguments
fn applies(a: &Ast, n: &str) -> bool {
    matches!(a, Ast::Apply(x, _) if x == n) || children(a).into_iter().any(|c| applies(c, n))
}

/// Refuses an instance whose expansion (`lower::expand`) would not mean what TLA+ does: a
/// definition name two of `M`'s modules share (a LOCAL one, which the expansion does not keep
/// apart), one that clashes with the expansion's `__sub_` helpers, a WITH substitution for an
/// operator constant other than by the operator of the same name, a LAMBDA or an operator's
/// name, which the expansion cannot substitute where it is applied
pub fn check_group(inst: &Instance, group: &[Module]) -> Result<(), String> {
    let m = &inst.module;
    let mut seen: HashMap<&str, String> = HashMap::new();
    for d in group.iter().flat_map(|g| &g.defs) {
        let sig = format!("{:?}|{:?}|{:?}", d.params, d.op_arity, d.body);
        if let Some(prev) = seen.insert(d.name.as_str(), sig.clone())
            && prev != sig
        {
            return Err(format!("INSTANCE {m}: {} is defined twice", d.name));
        }
        if d.name.starts_with("__sub_") {
            return Err(format!("INSTANCE {m}: {} is a reserved name", d.name));
        }
        // `x <- x` leaves an applied x naming the instantiating module's operator, which is
        // what TLA+ means by it, and an operator constant substituted by a LAMBDA or an
        // operator's name becomes an operator `__sub_x` that its applications call
        if let Some((x, _)) = inst.subs.iter().find(|(x, e)| {
            !matches!(e, Ast::Ident(y) if y == x)
                && operator_substitute(x, constant_arity(group, x), e).is_none()
                && applies(&d.body, x)
        }) {
            return Err(format!(
                "INSTANCE {m}: WITH substitutes {x}, which {} applies as an operator",
                d.name
            ));
        }
    }
    Ok(())
}

/// Whether `a` holds the name `n` anywhere, bound or free
pub fn mentions(a: &Ast, n: &str) -> bool {
    matches!(a, Ast::Ident(x) | Ast::Apply(x, _) if x == n)
        || children(a).into_iter().any(|c| mentions(c, n))
}

/// The name the definitions of the parameterized instance `inst` take its parameter `p`
/// under, which no TLA+ source can write, bind or define. `taken` holds the parameters the
/// definitions already take, those of a parameterized instance `M` makes itself, which may
/// share the instance's name and the parameter's; each nesting adds a `/` to stay apart
fn param_name(inst: &Instance, p: &str, taken: &HashSet<&str>) -> String {
    let mut name = format!("{}!/{p}", inst.name);
    while taken.contains(name.as_str()) {
        name.insert(inst.name.len() + 1, '/');
    }
    name
}

/// How many arguments `d` takes as its module wrote it, without those a parameterized
/// instance passes it first ([`param_name`])
pub fn written_arity(d: &Def) -> usize {
    d.params.iter().filter(|p| !p.contains("!/")).count()
}

/// `P(v) == INSTANCE M` for a variable `v` of M substitutes `v` by the parameter, as TLA+'s
/// implicit substitution does: the parameter is renamed to `v!`, which no TLA+ source can
/// write, in the parameter list and in the WITH expressions, and `v <- v!` joins the substitutions, so `v`
/// in M reads the instance's argument and `v' = e` assigns the variable it names, as for any
/// substitution that reads a parameter. An explicit `WITH v <- e` keeps its place, and the
/// parameter is then read only by the WITH expressions. Returns `inst` unchanged when
/// no parameter names a variable of M
pub fn variable_params(inst: &Instance, group: &[Module]) -> Result<Instance, String> {
    let vars: HashSet<&str> = group
        .iter()
        .flat_map(|g| g.variables.iter().map(String::as_str))
        .collect();
    let mut inst = inst.clone();
    for (p, _) in inst
        .params
        .iter_mut()
        .filter(|(p, _)| vars.contains(p.as_str()))
    {
        // an explicit `WITH v <- e` replaces the implicit one, and the parameter is then read
        // only by the WITH expressions
        let explicit = inst.subs.iter().any(|(x, _)| x == p);
        let fresh = format!("{p}!");
        for (x, e) in &mut inst.subs {
            *e = rename(e, p, &fresh).map_err(|w| format!("WITH {x}: {w}"))?;
        }
        if !explicit {
            inst.subs.push((
                p.clone(),
                Ast::Ident(Name::with_written(fresh.as_str(), p.as_str())),
            ));
        }
        *p = fresh;
    }
    Ok(inst)
}

/// The definitions `P(x)!Op` of the parameterized instance `inst` of the modules `group`, each
/// taking the instance's parameters before its own; `M`'s ASSUMEs are dropped, since they
/// read the parameters and TLC checks only the root module's and those it extends
pub fn expand(inst: &Instance, group: &[Module]) -> Result<Expanded, String> {
    parameterize(inst, group, super::expand(inst, group)?)
}

/// Threads instance parameters through the calls that still name copies after cfg resolution
pub fn parameterize(inst: &Instance, group: &[Module], x: Expanded) -> Result<Expanded, String> {
    let ps: Vec<_> = inst.params.iter().map(|(name, _)| name.clone()).collect();
    let m = &inst.module;
    let consts: HashSet<&str> = group
        .iter()
        .flat_map(|g| g.constants.iter().map(String::as_str))
        .collect();
    let vars: HashSet<&str> = group
        .iter()
        .flat_map(|g| g.variables.iter().map(String::as_str))
        .collect();
    for p in &ps {
        // `variable_params` has made a variable parameter a substitution
        if vars.contains(p.as_str()) {
            return Err(format!(
                "parameter {p} of INSTANCE {m} is a variable of {m}"
            ));
        }
        if inst.subs.iter().any(|(x, _)| x == p) {
            return Err(format!(
                "parameter {p} of INSTANCE {m} is also substituted by WITH"
            ));
        }
    }
    check_group(inst, group)?;
    // M cannot bind a constant's name, which the renaming below relies on
    for d in group.iter().flat_map(|g| &g.defs) {
        let mut bound: HashSet<String> = d.params.iter().cloned().collect();
        bound_names(&d.body, &mut bound);
        if let Some(p) = ps
            .iter()
            .find(|p| consts.contains(p.as_str()) && bound.contains(*p))
        {
            return Err(format!(
                "{} of INSTANCE {m} binds the parameter {p}, a constant of {m}",
                d.name
            ));
        }
    }
    // a substitution that reads no parameter stays a nullary definition, so its variable is
    // assigned, kept and primed under ENABLED as for an unparameterized instance
    let constant_subs: HashSet<String> = inst
        .subs
        .iter()
        .filter(|(_, e)| !ps.iter().any(|p| mentions(e, p)))
        .map(|(x, _)| format!("{}!__sub_{x}", inst.name))
        .collect();
    let arity: HashMap<String, usize> = x
        .defs
        .iter()
        .filter(|d| !constant_subs.contains(&d.name))
        .map(|d| (d.name.clone(), d.params.len()))
        .collect();
    let subs: HashSet<String> = inst
        .subs
        .iter()
        .map(|(x, _)| format!("{}!__sub_{x}", inst.name))
        .collect();
    let taken: HashSet<&str> = x
        .defs
        .iter()
        .flat_map(|d| d.params.iter().map(String::as_str))
        .collect();
    let qs: Vec<String> = ps.iter().map(|p| param_name(inst, p, &taken)).collect();
    let mut defs = Vec::new();
    for d in &x.defs {
        if constant_subs.contains(&d.name) {
            defs.push(d.clone());
            continue;
        }
        // a substitution reads each parameter, and M's definitions read only those that are
        // constants of M; a name M binds for itself stays its own
        let mut body = d.body.clone();
        for (p, q) in ps.iter().zip(&qs) {
            if subs.contains(&d.name) || consts.contains(p.as_str()) {
                body = rename(&body, p, q).map_err(|w| format!("{}: {w}", d.name))?;
            }
        }
        let body = thread(&body, &qs, &arity);
        defs.push(Arc::new(Def {
            name: d.name.clone(),
            params: qs.iter().cloned().chain(d.params.iter().cloned()).collect(),
            op_arity: inst
                .params
                .iter()
                .map(|(_, arity)| *arity)
                .chain(d.op_arity.iter().copied())
                .collect(),
            body,
            in_recursive: d.in_recursive,
            instance: d.instance,
            origin: d.origin.clone(),
        }));
    }
    // `P(x)!Thm` for a theorem `Thm == e` of M is e; the front end names the statement `Thm!:`
    let names: HashSet<String> = defs.iter().map(|d| d.name.clone()).collect();
    let thms: Vec<Arc<Def>> = defs
        .iter()
        .filter_map(|d| {
            let base = d.name.strip_suffix("!:")?;
            (!names.contains(base)).then(|| {
                Arc::new(Def {
                    name: base.to_string(),
                    params: d.params.clone(),
                    op_arity: d.op_arity.clone(),
                    body: d.body.clone(),
                    in_recursive: d.in_recursive,
                    instance: d.instance,
                    origin: d.origin.clone(),
                })
            })
        })
        .collect();
    defs.extend(thms);
    Ok(Expanded {
        defs,
        assumes: vec![],
        origins: x.origins,
        copied_by: x.copied_by,
        wrapped_by: x.wrapped_by,
        internal_refs: x.internal_refs,
    })
}

/// `a` with the parameters passed first to every call of an instance definition; such a name
/// is never bound inside `a`, since it holds a `!`
fn thread(a: &Ast, ps: &[String], arity: &HashMap<String, usize>) -> Ast {
    let args = |rest: Vec<Ast>| -> Vec<Ast> {
        ps.iter()
            .map(|p| Ast::Ident(Name::synthetic(p.as_str(), Origin::Written)))
            .chain(rest)
            .collect()
    };
    let added = u32::try_from(ps.len()).expect("more than u32::MAX instance parameters");
    match a {
        // an operator passed as an argument takes the parameters bound in: `LAMBDA a : n(ps, a)`,
        // whose names hold a `!`, so they capture nothing
        Ast::Ident(n) if arity.get(n.as_str()).is_some_and(|k| *k > 0) => {
            let fresh: Vec<String> = (1..=arity[n.as_str()])
                .map(|i| format!("{n}!/{i}"))
                .collect();
            let call = Ast::Apply(
                n.as_synthetic().add_synthetic_args(added),
                args(
                    fresh
                        .iter()
                        .map(|f| Ast::Ident(Name::synthetic(f.as_str(), Origin::Written)))
                        .collect(),
                ),
            );
            Ast::Lambda(fresh, Box::new(call))
        }
        Ast::Ident(n) if arity.contains_key(n.as_str()) => {
            Ast::Apply(n.add_synthetic_args(added), args(vec![]))
        }
        Ast::Apply(n, xs) if arity.contains_key(n.as_str()) => Ast::Apply(
            n.add_synthetic_args(added),
            args(xs.iter().map(|x| thread(x, ps, arity)).collect()),
        ),
        _ => map_children(a, &mut |x| thread(x, ps, arity)),
    }
}
