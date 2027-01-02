//! Lowering a parsed module, one syntax node at a time (see [`super`] for the rules)

mod select;

use std::collections::HashSet;
use std::sync::Arc;

use crate::ast::{
    self, AssumeProveOrExpr, DefKind, ExceptComponent, ExprKind, GeneralId, LetItem, OpOrExpr,
    Quant, QuantBound, Unit,
};
use crate::diag::{Diagnostic, Phase, Range};
use crate::ops;

use super::{
    Assume, Ast, Bound, DECIMAL, Decl, Def, FUNCTION_APP, FUNCTION_ARG, Instance, Module, Name,
    PathEl, Site, THEOREM_STATEMENT, UNBOUNDED, children, map_children, resolve_def_symbols,
    resolve_symbols,
};

use select::Target;
pub use select::{Selections, Step, selection_name};

type R<T> = Result<T, Diagnostic>;

/// The spelling the lowered tree gives an operator symbol written in any of its synonyms, or
/// `None` when `symbol` is not one of TLA+'s operator symbols
///
/// It is SANY's canonical name except for the synonyms tla-mc spelled differently: `#` (for
/// `/=`, `#`, `≠`), `<=` (`\leq`, `=<`), `>=` (`\geq`), `<=>` (`\equiv`), `\cup`
/// (`\union`), `\cap` (`\intersect`), `\X` (`\times`), `/\` (`\land`), `\/` (`\lor`) and `~`
/// (`\lnot`, `\neg`)
pub fn spelling(symbol: &str) -> Option<&'static str> {
    let name = ops::get(symbol)?.name;
    Some(match name {
        "/=" => "#",
        "\\leq" => "<=",
        "\\geq" => ">=",
        "\\equiv" => "<=>",
        "\\union" => "\\cup",
        "\\intersect" => "\\cap",
        "\\times" => "\\X",
        "\\land" => "/\\",
        "\\lor" => "\\/",
        "\\lnot" => "~",
        other => other,
    })
}

/// SANY's canonical name of the operator symbol `symbol`, such as `\leq` for `=<`, or None
/// for a name that is no operator symbol
pub fn canonical_name(symbol: &str) -> Option<&'static str> {
    Some(ops::get(symbol)?.name)
}

/// A declared or defined name in the lowered spelling: an operator symbol in [`spelling`]'s,
/// any other name as it is
fn name(name: &str) -> String {
    spelling(name).unwrap_or(name).to_owned()
}

/// The lowered name of a formal parameter whose SANY symbol is `bound`: when SANY kept a
/// non-canonical synonym spelling (`bound != canonical`), no operator use in SANY can resolve
/// to it because every lookup resolves synonyms first, so lowering gives it a synthetic name
/// that cannot shadow the canonical operator
fn param_name(bound: &str, canonical: &str) -> String {
    if bound != canonical {
        format!("$syn:{bound}")
    } else {
        name(canonical)
    }
}

fn op_param_name(p: &ast::Decl) -> String {
    param_name(p.op_param_name(), &p.name.name)
}

fn instance_param_name(p: &ast::Decl) -> String {
    param_name(p.instance_param_name(), &p.name.name)
}

/// One step from a lowered expression to a direct subexpression, for [`expr_range`]
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AstStep {
    /// The `n`th child in [`super::children`] order (for nodes other than [`Ast::Let`])
    Child(usize),
    /// The body of the LET definition named `String`
    LetDef(String),
    /// The name of the LET definition named `String`, where a path ends
    LetName(String),
    /// The body of a [`Ast::Let`] expression
    LetBody,
}

/// The path from `root` to the exact lowered node `target` (matched by pointer identity)
pub fn ast_path(root: &Ast, target: *const Ast) -> Option<Vec<AstStep>> {
    fn go(cur: &Ast, target: *const Ast, out: &mut Vec<AstStep>) -> bool {
        if std::ptr::eq(cur, target) {
            return true;
        }
        if let Ast::Let(defs, body) = cur {
            for d in defs {
                out.push(AstStep::LetDef(d.name.clone()));
                if go(&d.body, target, out) {
                    return true;
                }
                out.pop();
            }
            out.push(AstStep::LetBody);
            if go(body, target, out) {
                return true;
            }
            out.pop();
            return false;
        }
        if let Ast::LetInstance(inst, body) = cur {
            for (i, (_, e)) in inst.subs.iter().enumerate() {
                out.push(AstStep::Child(i));
                if go(e, target, out) {
                    return true;
                }
                out.pop();
            }
            out.push(AstStep::LetBody);
            if go(body, target, out) {
                return true;
            }
            out.pop();
            return false;
        }
        for (i, child) in children(cur).into_iter().enumerate() {
            out.push(AstStep::Child(i));
            if go(child, target, out) {
                return true;
            }
            out.pop();
        }
        false
    }
    let mut path = Vec::new();
    go(root, target, &mut path).then_some(path)
}

/// The source range of the subexpression at `path` inside definition `def_name` of parsed
/// `module`, matching SANY's `OpApplNode.getLocation()` (outer parentheses and labels stripped)
pub fn expr_range(module: &ast::Module, def_name: &str, path: &[AstStep]) -> Option<Range> {
    expr_at(module, def_name, path).map(|node| match node {
        Node::Expr(e) => e.range,
        Node::Name(range) => range,
    })
}

/// How TLC names the subexpression at `path` inside definition `def_name` of the parsed `module`
pub fn expr_text(module: &ast::Module, def_name: &str, path: &[AstStep]) -> Option<String> {
    expr_at(module, def_name, path).map(|node| match node {
        Node::Expr(e) => node_text(module, e),
        Node::Name(range) => format!("{range} of module {}", module.name.name),
    })
}

/// What a path of [`AstStep`]s leads to
enum Node<'a> {
    Expr(&'a ast::Expr),
    /// The name of a LET definition
    Name(Range),
}

fn expr_at<'a>(module: &'a ast::Module, def_name: &str, path: &[AstStep]) -> Option<Node<'a>> {
    walk_expr(find_def_body(module, def_name)?, path)
}

/// SANY's `toString` of the lowered node `target` (matched by pointer identity) inside `body`,
/// the lowered right-hand side of definition `def_name` of the parsed `module`:
/// `line a, col b to line c, col d of module M`, which TLC names a PROPERTY's conjuncts by
pub fn locate(module: &ast::Module, def_name: &str, body: &Ast, target: &Ast) -> Option<String> {
    let path = ast_path(body, target)?;
    let range = expr_range(module, def_name, &path)?;
    Some(format!("{range} of module {}", module.name.name))
}

/// How TLC names the right-hand side of definition `def_name` of the parsed `module`
pub fn body_location(module: &ast::Module, def_name: &str) -> Option<String> {
    Some(node_text(module, find_def_body(module, def_name)?))
}

/// How TLC names the expression `e` of the parsed `module` (`SemanticNode.toString()`): numeral
/// and decimal literals print their source image, and every other expression prints
/// `line a, col b to line c, col d of module M` after unwrapping outer parentheses
pub fn node_text(module: &ast::Module, mut e: &ast::Expr) -> String {
    while let ExprKind::Paren(inner) = &e.kind {
        e = inner;
    }
    match &e.kind {
        ExprKind::Number(n) => n.to_string(),
        ExprKind::Decimal(i, f) => format!("{i}.{f}"),
        _ => format!("{} of module {}", e.range, module.name.name),
    }
}

fn find_def_body<'a>(module: &'a ast::Module, def_name: &str) -> Option<&'a ast::Expr> {
    // match the last definition of `def_name`, matching how the generator indexes module defs
    let mut found = None;
    for unit in &module.units {
        match unit {
            Unit::Def(d) if name(&d.name.name) == def_name => {
                if let DefKind::Op { body, .. } = &d.kind {
                    found = Some(body);
                }
            }
            Unit::Assume {
                name: Some(n),
                expr,
                ..
            } if &*n.name == def_name => {
                found = Some(expr);
            }
            _ => {}
        }
    }
    found
}

/// The definitions of `def_name` a LET holds
fn let_defs<'a>(
    items: &'a [LetItem],
    def_name: &str,
) -> impl DoubleEndedIterator<Item = &'a ast::Def> {
    items.iter().filter_map(move |item| match item {
        LetItem::Def(d) if name(&d.name.name) == def_name => Some(d),
        _ => None,
    })
}

fn walk_op_or_expr<'a>(arg: &'a OpOrExpr, path: &[AstStep]) -> Option<Node<'a>> {
    match arg {
        OpOrExpr::Expr(e) => walk_expr(e, path),
        OpOrExpr::Lambda(l) => match path {
            [] => None,
            [AstStep::Child(0), rest @ ..] => walk_expr(&l.body, rest),
            _ => None,
        },
        OpOrExpr::Op(_) => None,
    }
}

fn walk_expr<'a>(mut e: &'a ast::Expr, path: &[AstStep]) -> Option<Node<'a>> {
    while let ExprKind::Paren(inner) = &e.kind {
        e = inner;
    }
    let Some((first, rest)) = path.split_first() else {
        return Some(Node::Expr(e));
    };
    match (&e.kind, first) {
        (ExprKind::Let(_, body), AstStep::LetBody) => walk_expr(body, rest),
        (ExprKind::Let(items, _), AstStep::LetDef(def_name)) => {
            let body = let_defs(items, def_name)
                .rev()
                .find_map(|d| match &d.kind {
                    DefKind::Op { body, .. } => Some(body),
                    _ => None,
                })?;
            walk_expr(body, rest)
        }
        (ExprKind::Let(items, _), AstStep::LetName(def_name)) => {
            let d = let_defs(items, def_name).next_back()?;
            rest.is_empty().then_some(Node::Name(d.name.range))
        }
        (kind, &AstStep::Child(idx)) => match kind {
            ExprKind::Name(id) => {
                let mut args = id
                    .path
                    .iter()
                    .filter_map(|el| el.args.as_ref())
                    .flat_map(|a| a.items.iter());
                walk_op_or_expr(args.nth(idx)?, rest)
            }
            ExprKind::Prefix(_, x)
            | ExprKind::Postfix(_, x)
            | ExprKind::Select(x, _)
            | ExprKind::Label { body: x, .. } => (idx == 0).then(|| walk_expr(x, rest)).flatten(),
            ExprKind::Infix(_, l, r) | ExprKind::SetOfFcns(l, r) => {
                walk_expr([l, r].get(idx)?, rest)
            }
            ExprKind::Action { action, sub, .. } => walk_expr([action, sub].get(idx)?, rest),
            ExprKind::Fairness { sub, action, .. } => match idx {
                0 => walk_expr(sub, rest),
                1 => walk_op_or_expr(action, rest),
                _ => None,
            },
            ExprKind::Times(v)
            | ExprKind::SetEnum(v)
            | ExprKind::Tuple(v)
            | ExprKind::Conj(v)
            | ExprKind::Disj(v) => walk_expr(v.get(idx)?, rest),
            ExprKind::FcnAppl(f, args) => {
                if idx == 0 {
                    walk_expr(f, rest)
                } else {
                    walk_expr(args.get(idx - 1)?, rest)
                }
            }
            ExprKind::If(c, t, f) => walk_expr([c, t, f].get(idx)?, rest),
            ExprKind::Case { arms, other } => {
                let mut kids: Vec<&ast::Expr> = arms.iter().flat_map(|(p, x)| [p, x]).collect();
                if let Some(o) = other {
                    kids.push(o);
                }
                walk_expr(kids.get(idx)?, rest)
            }
            ExprKind::Quant { bounds, body, .. }
            | ExprKind::FcnConst(bounds, body)
            | ExprKind::SetOfAll(body, bounds) => {
                let mut kids: Vec<&ast::Expr> = Vec::new();
                for b in bounds {
                    let count = if b.tuple { 1 } else { b.names.len() };
                    for _ in 0..count {
                        kids.push(&b.set);
                    }
                }
                kids.push(body);
                walk_expr(kids.get(idx)?, rest)
            }
            ExprKind::UnboundQuant { names, body, .. } => (idx == names.len())
                .then(|| walk_expr(body, rest))
                .flatten(),
            ExprKind::TemporalQuant { body, .. } => {
                if idx == 0
                    && let [AstStep::Child(0), tail @ ..] = rest
                {
                    walk_expr(body, tail)
                } else {
                    None
                }
            }
            ExprKind::SubsetOf(b, p) => walk_expr([&b.set, p.as_ref()].get(idx)?, rest),
            ExprKind::Choose { set, body, .. } => match idx {
                0 => walk_expr(set.as_deref()?, rest),
                1 => walk_expr(body, rest),
                _ => None,
            },
            ExprKind::Record(fs) | ExprKind::RecordSet(fs) => walk_expr(&fs.get(idx)?.1, rest),
            ExprKind::Except(f, specs) => {
                let mut kids: Vec<&ast::Expr> = vec![f];
                for spec in specs {
                    for c in &spec.path {
                        if let ExceptComponent::Index(ix) = c {
                            kids.extend(ix.iter());
                        }
                    }
                    kids.push(&spec.value);
                }
                walk_expr(kids.get(idx)?, rest)
            }
            ExprKind::Number(_)
            | ExprKind::Decimal(..)
            | ExprKind::Str(_)
            | ExprKind::BareBracket { .. }
            | ExprKind::Let(..)
            | ExprKind::Paren(_) => None,
        },
        _ => None,
    }
}

/// Lowers `module` and its inner modules, defining each of `selections` that selects from
/// one of their definitions
pub fn module(module: &ast::Module, selections: &Selections) -> R<Module> {
    lower_in(
        module,
        HashSet::new(),
        selections,
        &mut Selections::default(),
    )
}

/// The selections `module` and its inner modules write
fn wanted(module: &ast::Module) -> R<Selections> {
    let mut wanted = Selections::default();
    lower_in(module, HashSet::new(), &Selections::default(), &mut wanted)?;
    Ok(wanted)
}

/// The names a module declares or defines, which its operator symbols' applications call
fn scope(outer: &HashSet<String>, m: &Module) -> HashSet<String> {
    let own = m.defs.iter().map(|d| &d.name).chain(&m.constants);
    outer.iter().chain(own).cloned().collect()
}

/// Lowers `module`, nested in modules that declare or define `outer`, adding the selectors
/// it writes to `wanted`
fn lower_in(
    module: &ast::Module,
    outer: HashSet<String>,
    selections: &Selections,
    wanted: &mut Selections,
) -> R<Module> {
    let mut lowerer = Lowerer {
        module: module.name.name.to_string(),
        outer,
        selections,
        wanted: Selections::default(),
        recursive_decls: HashSet::new(),
    };
    let mut out = Module {
        name: module.name.name.to_string(),
        extends: module.extends.iter().map(|e| e.name.to_string()).collect(),
        ..Module::default()
    };
    for unit in &module.units {
        lowerer.unit(unit, &mut out)?;
    }
    // an application of a symbol the module binds calls it, which SANY lets the module do only
    // where no standard module's operator of that symbol is in scope
    let scope = scope(&lowerer.outer, &out);
    let user = |n: &str| scope.contains(n);
    out.defs = out
        .defs
        .iter()
        .map(|d| Arc::new(resolve_def_symbols(d, &user)))
        .collect();
    for a in &mut out.assumes {
        a.expr = resolve_symbols(&a.expr, &user);
    }
    for inst in &mut out.instances {
        let user = |n: &str| scope.contains(n) || inst.params.iter().any(|(p, _)| p == n);
        for (_, e) in &mut inst.subs {
            *e = resolve_symbols(e, &user);
        }
    }
    wanted.extend(lowerer.wanted);
    Ok(out)
}

struct Lowerer<'s> {
    /// The module's name, for errors
    module: String,
    /// The names the modules enclosing it declare or define
    outer: HashSet<String>,
    /// The selections to define, of whichever definitions are here
    selections: &'s Selections,
    /// The selectors the module writes
    wanted: Selections,
    /// Names declared `RECURSIVE` at module level and awaiting their definitions
    recursive_decls: HashSet<String>,
}

impl Lowerer<'_> {
    fn error(&self, range: Range, message: String) -> Diagnostic {
        Diagnostic::new(Phase::Lower, self.module.clone(), Some(range), message)
    }

    fn unit(&mut self, unit: &Unit, out: &mut Module) -> R<()> {
        let sym = |name: String, local: bool, var: bool| Decl::Sym { name, local, var };
        match unit {
            Unit::Variables { names, .. } => {
                for v in names {
                    out.decls.push(sym(v.name.to_string(), false, true));
                    out.variables.push(v.name.to_string());
                }
            }
            Unit::Constants { decls, .. } => {
                for decl in decls {
                    let c = name(&decl.name.name);
                    out.decls.push(sym(c.clone(), false, false));
                    if decl.arity > 0 {
                        out.constant_arity.insert(c.clone(), decl.arity);
                    }
                    out.constants.push(c);
                }
            }
            Unit::Recursive(decls) => {
                for d in decls {
                    let n = name(&d.name.name);
                    out.decls.push(sym(n.clone(), false, false));
                    self.recursive_decls.insert(n);
                }
            }
            Unit::Def(def) => match &def.kind {
                DefKind::Instance { params, instance } => {
                    let instance = self.instance(
                        def.name.name.to_string(),
                        params
                            .iter()
                            .map(|p| (instance_param_name(p), p.arity))
                            .collect(),
                        instance,
                        def.local,
                    )?;
                    out.decls.push(Decl::Instance {
                        name: instance.name.clone(),
                        module: instance.module.clone(),
                        local: def.local,
                    });
                    out.instance_offsets.push(out.defs.len());
                    out.instances.push(instance);
                }
                _ => {
                    let def_name = name(&def.name.name);
                    if let DefKind::Op { body, .. } = &def.kind {
                        out.body_ranges.insert(def_name.clone(), body.range);
                    }
                    let in_recursive = self.recursive_decls.remove(&def_name);
                    let defs = self.def(def, in_recursive)?;
                    let last = defs.last().expect("a definition lowers to at least one");
                    out.decls.push(sym(last.name.clone(), def.local, false));
                    out.defs.extend(defs);
                    if let Some(target) = Target::def(def) {
                        self.add_selections(&target, def.local, out)?;
                    }
                }
            },
            Unit::Instance { local, instance } => {
                let instance = self.instance(String::new(), Vec::new(), instance, *local)?;
                out.decls.push(Decl::Instance {
                    name: String::new(),
                    module: instance.module.clone(),
                    local: *local,
                });
                out.instance_offsets.push(out.defs.len());
                out.instances.push(instance);
            }
            Unit::Assume {
                name,
                expr,
                is_axiom,
                ..
            } => {
                let e = self.expr(expr)?;
                if let Some(n) = name {
                    out.decls.push(sym(n.name.to_string(), false, false));
                    out.defs.push(Arc::new(Def {
                        name: n.name.to_string(),
                        params: vec![],
                        op_arity: vec![],
                        body: e.clone(),
                        in_recursive: false,
                        origin: None,
                        instance: Default::default(),
                    }));
                    self.add_selections(&Target::statement(n, expr), false, out)?;
                }
                out.assumes.push(Assume {
                    name: name.as_ref().map(|n| n.name.to_string()),
                    expr: e,
                    is_axiom: *is_axiom,
                    range: expr.range,
                });
            }
            Unit::Theorem(theorem) => {
                // a named theorem's statement is the definition `T!:`, as `T!:` names it;
                // an ASSUME/PROVE statement is no expression, and proofs are for TLAPS
                if let (Some(n), AssumeProveOrExpr::Expr(e)) = (&theorem.name, &theorem.body) {
                    let body = self.expr(e)?;
                    out.defs.push(Arc::new(Def {
                        name: format!("{}{THEOREM_STATEMENT}", n.name),
                        params: vec![],
                        op_arity: vec![],
                        body,
                        in_recursive: false,
                        origin: None,
                        instance: Default::default(),
                    }));
                    self.add_selections(&Target::statement(n, e), false, out)?;
                }
            }
            // a nested module sees what the enclosing one declares and defines before it
            Unit::Module(inner) => out.inner.push(lower_in(
                inner,
                scope(&self.outer, out),
                self.selections,
                &mut self.wanted,
            )?),
            Unit::UseOrHide(_) | Unit::Separator => {}
        }
        Ok(())
    }

    /// Defines the selections of `target`, a module-level definition, after it; a name
    /// already defined, `T!:` of a theorem, is kept
    fn add_selections(&mut self, target: &Target<'_>, local: bool, out: &mut Module) -> R<()> {
        for d in self.selections(target)? {
            if out.defs.iter().any(|x| x.name == d.name) {
                continue;
            }
            out.decls.push(Decl::Sym {
                name: d.name.clone(),
                local,
                var: false,
            });
            out.defs.push(d);
        }
        Ok(())
    }

    fn instance(
        &mut self,
        name: String,
        params: Vec<(String, usize)>,
        instance: &ast::Instance,
        local: bool,
    ) -> R<Instance> {
        let subs = instance
            .substs
            .iter()
            .map(|s| Ok((self::name(&s.target.name), self.op_or_expr(&s.value)?)))
            .collect::<R<Vec<_>>>()?;
        Ok(Instance {
            name,
            params,
            module: instance.module.name.to_string(),
            subs,
            local,
        })
    }

    /// An operator or function definition; a recursive function is two (see [`super::lower`])
    fn def(&mut self, def: &ast::Def, in_recursive: bool) -> R<Vec<Arc<Def>>> {
        let def_name = name(&def.name.name);
        match &def.kind {
            DefKind::Op { params, body } => Ok(vec![Arc::new(Def {
                name: def_name,
                params: params.iter().map(op_param_name).collect(),
                op_arity: params.iter().map(|p| p.arity).collect(),
                body: self.expr(body)?,
                in_recursive,
                origin: None,
                instance: Default::default(),
            })]),
            DefKind::Fcn { bounds, body } => {
                let bounds = self.bounds(bounds)?;
                let body = self.expr(body)?;
                Ok(function_def(def_name, bounds, body, in_recursive))
            }
            DefKind::Instance { .. } => Err(self.error(
                def.range,
                "a named INSTANCE is not an operator definition".to_owned(),
            )),
        }
    }

    fn bounds(&mut self, bounds: &[QuantBound]) -> R<Vec<Bound>> {
        let mut out = Vec::new();
        for b in bounds {
            let set = self.expr(&b.set)?;
            if b.tuple {
                out.push(Bound {
                    names: b.names.iter().map(|n| n.name.to_string()).collect(),
                    tuple: true,
                    set,
                    shares_set: false,
                });
            } else {
                for (i, n) in b.names.iter().enumerate() {
                    out.push(Bound {
                        names: vec![n.name.to_string()],
                        tuple: false,
                        set: set.clone(),
                        shares_set: i > 0,
                    });
                }
            }
        }
        Ok(out)
    }

    fn bound(&mut self, bound: &QuantBound) -> R<Bound> {
        Ok(Bound {
            names: bound.names.iter().map(|n| n.name.to_string()).collect(),
            tuple: bound.tuple,
            set: self.expr(&bound.set)?,
            shares_set: false,
        })
    }

    fn unbounded(names: &[ast::Ident]) -> Vec<Bound> {
        names
            .iter()
            .map(|n| Bound {
                names: vec![n.name.to_string()],
                tuple: false,
                set: Ast::Ident(Name::from(UNBOUNDED.to_owned())),
                shares_set: false,
            })
            .collect()
    }

    fn all(&mut self, exprs: &[ast::Expr]) -> R<Vec<Ast>> {
        exprs.iter().map(|e| self.expr(e)).collect()
    }

    fn boxed(&mut self, e: &ast::Expr) -> R<Box<Ast>> {
        Ok(Box::new(self.expr(e)?))
    }

    fn op_or_expr(&mut self, arg: &OpOrExpr) -> R<Ast> {
        match arg {
            OpOrExpr::Expr(e) => self.expr(e),
            OpOrExpr::Lambda(l) => Ok(Ast::Lambda(
                l.params.iter().map(|p| p.name.to_string()).collect(),
                self.boxed(&l.body)?,
            )),
            OpOrExpr::Op(op) => {
                let l = || Ast::Ident(Name::from("$l".to_owned()));
                let r = || Ast::Ident(Name::from("$r".to_owned()));
                let symbol = ops::get(&op.name)
                    .ok_or_else(|| self.error(op.range, format!("unknown operator {}", op.name)))?;
                let (params, body) = if symbol.is_prefix() {
                    (vec!["$l"], self.prefix(op, l())?)
                } else if symbol.is_postfix() {
                    (vec!["$l"], self.postfix(op, l()))
                } else {
                    (vec!["$l", "$r"], self.infix(op, l(), r())?)
                };
                Ok(Ast::Lambda(
                    params.into_iter().map(str::to_owned).collect(),
                    Box::new(body),
                ))
            }
        }
    }

    fn infix(&self, op: &ast::Ident, l: Ast, r: Ast) -> R<Ast> {
        let spelled = spelling(&op.name)
            .ok_or_else(|| self.error(op.range, format!("unknown infix operator {}", op.name)))?;
        Ok(match spelled {
            // SANY nests an infix chain to the left and keeps each node binary; TLC's
            // tableau makes any node below temporal level one atom, so flattening
            // `(A \/ B) \/ <>C` into one list would change which parts are atoms
            "/\\" => Ast::And(vec![l, r]),
            "\\/" => Ast::Or(vec![l, r]),
            "~>" => Ast::Temporal("~>", vec![l, r], Site::fresh()),
            "\\X" => Ast::Product(vec![l, r]),
            other => Ast::Bin(other, Box::new(l), Box::new(r)),
        })
    }

    fn prefix(&self, op: &ast::Ident, e: Ast) -> R<Ast> {
        let e = Box::new(e);
        Ok(match spelling(&op.name) {
            Some("~") => Ast::Not(e),
            Some("-.") => Ast::Neg(e),
            Some("UNCHANGED") => Ast::Unchanged(e),
            Some(k @ ("[]" | "<>" | "ENABLED")) => Ast::Temporal(k, vec![*e], Site::fresh()),
            Some(k @ ("SUBSET" | "UNION" | "DOMAIN")) => Ast::Prefix(k, e),
            _ => {
                return Err(self.error(op.range, format!("unknown prefix operator {}", op.name)));
            }
        })
    }

    fn postfix(&self, op: &ast::Ident, e: Ast) -> Ast {
        match &*op.name {
            "'" => Ast::Prime(Box::new(e)),
            other => Ast::Apply(Name::from(name(other)), vec![e]),
        }
    }

    fn name_expr(&mut self, id: &GeneralId) -> R<Ast> {
        if let Some(ident) = id.simple() {
            return Ok(match &*ident.name {
                "TRUE" => Ast::Bool(true),
                "FALSE" => Ast::Bool(false),
                "@" => Ast::At,
                n => Ast::Ident(Name::from(n.to_owned())),
            });
        }
        // a qualified name or a selector: the definition `selection_name` names, which the
        // module defining the selected definition defines
        let steps = select::path_steps(id);
        self.wanted.want(&steps);
        let mut args = Vec::new();
        let mut applied = false;
        for el in &id.path {
            if let Some(a) = &el.args {
                applied = true;
                for item in &a.items {
                    args.push(self.op_or_expr(item)?);
                }
            }
        }
        if id.path.len() == 1
            && applied
            && let ast::PathKind::Name(op) = &id.path[0].kind
            && let Some(symbol) = ops::get(&op.name)
        {
            if symbol.is_infix() && args.len() == 2 {
                let r = args.pop().expect("two args");
                let l = args.pop().expect("two args");
                return self.infix(op, l, r);
            }
            if symbol.is_prefix() && args.len() == 1 {
                let x = args.pop().expect("one arg");
                return self.prefix(op, x);
            }
            if symbol.is_postfix() && args.len() == 1 {
                let x = args.pop().expect("one arg");
                return Ok(self.postfix(op, x));
            }
        }
        let joined = select::path_name(&steps);
        Ok(if applied {
            Ast::Apply(Name::from(joined), args)
        } else {
            Ast::Ident(Name::from(joined))
        })
    }

    fn number(&self, text: &str, range: Range) -> R<i64> {
        let (digits, radix) = match text.get(..2) {
            Some("\\b" | "\\B") => (&text[2..], 2),
            Some("\\o" | "\\O") => (&text[2..], 8),
            Some("\\h" | "\\H") => (&text[2..], 16),
            _ => (text, 10),
        };
        i64::from_str_radix(digits, radix)
            .map_err(|_| self.error(range, format!("the number {text} does not fit in 64 bits")))
    }

    fn expr(&mut self, e: &ast::Expr) -> R<Ast> {
        let b = |x: Ast| Box::new(x);
        Ok(match &e.kind {
            ExprKind::Name(id) => self.name_expr(id)?,
            ExprKind::Prefix(op, x) => {
                let x = self.expr(x)?;
                self.prefix(op, x)?
            }
            ExprKind::Infix(op, l, r) => {
                let l = self.expr(l)?;
                let r = self.expr(r)?;
                self.infix(op, l, r)?
            }
            ExprKind::Postfix(op, x) => {
                let x = self.expr(x)?;
                self.postfix(op, x)
            }
            ExprKind::Times(v) => Ast::Product(self.all(v)?),
            ExprKind::FcnAppl(f, args) => Ast::App(self.boxed(f)?, self.all(args)?),
            ExprKind::Select(r, f) => Ast::Field(self.boxed(r)?, f.name.to_string()),
            ExprKind::Number(text) => Ast::Num(self.number(text, e.range)?),
            ExprKind::Decimal(int, frac) => Ast::Apply(
                Name::from(DECIMAL.to_owned()),
                vec![Ast::Str(format!("{int}.{frac}"))],
            ),
            ExprKind::Str(s) => Ast::Str(s.to_string()),
            ExprKind::Paren(x) => self.expr(x)?,
            ExprKind::SetEnum(v) => Ast::SetEnum(self.all(v)?),
            ExprKind::SubsetOf(bound, p) => {
                let bound = self.bound(bound)?;
                Ast::SetFilter(Box::new(bound), self.boxed(p)?)
            }
            ExprKind::SetOfAll(x, bounds) => {
                let x = self.boxed(x)?;
                Ast::SetMap(x, self.bounds(bounds)?)
            }
            ExprKind::FcnConst(bounds, body) => {
                let bounds = self.bounds(bounds)?;
                Ast::FuncCons(bounds, self.boxed(body)?)
            }
            ExprKind::SetOfFcns(d, r) => {
                let d = self.boxed(d)?;
                Ast::FuncSet(d, self.boxed(r)?)
            }
            ExprKind::Record(fields) => Ast::Record(self.fields(fields)?),
            ExprKind::RecordSet(fields) => Ast::RecordSet(self.fields(fields)?),
            ExprKind::Except(f, specs) => {
                let f = self.boxed(f)?;
                let mut updates = Vec::new();
                for spec in specs {
                    let mut path = Vec::new();
                    for c in &spec.path {
                        path.push(match c {
                            ExceptComponent::Field(n) => PathEl::Field(n.name.to_string()),
                            ExceptComponent::Index(ix) => PathEl::Idx(self.all(ix)?),
                        });
                    }
                    updates.push((path, self.expr(&spec.value)?));
                }
                Ast::Except(f, updates)
            }
            ExprKind::Action {
                square,
                action,
                sub,
            } => {
                let action = self.expr(action)?;
                let sub = self.expr(sub)?;
                if *square {
                    Ast::BoxAction(b(action), b(sub))
                } else {
                    Ast::Temporal("<<>>_", vec![action, sub], Site::fresh())
                }
            }
            ExprKind::Tuple(v) => Ast::Tuple(self.all(v)?),
            ExprKind::Fairness {
                strong,
                sub,
                action,
            } => {
                let sub = self.expr(sub)?;
                let action = self.op_or_expr(action)?;
                Ast::Temporal(
                    if *strong { "SF" } else { "WF" },
                    vec![sub, action],
                    Site::fresh(),
                )
            }
            ExprKind::BareBracket { open, .. } => {
                return Err(self.error(
                    *open,
                    "a bracket with no function before it, which SANY rejects".to_owned(),
                ));
            }
            ExprKind::Quant {
                quant,
                bounds,
                body,
            } => {
                let bounds = self.bounds(bounds)?;
                Ast::Quant(*quant == Quant::Forall, bounds, self.boxed(body)?)
            }
            ExprKind::UnboundQuant { quant, names, body } => Ast::Quant(
                *quant == Quant::Forall,
                Self::unbounded(names),
                self.boxed(body)?,
            ),
            ExprKind::TemporalQuant { quant, names, body } => {
                let k = if *quant == Quant::Forall {
                    "\\AA"
                } else {
                    "\\EE"
                };
                let names = names.iter().map(|n| n.name.to_string()).collect();
                Ast::Temporal(
                    k,
                    vec![Ast::Lambda(names, self.boxed(body)?)],
                    Site::fresh(),
                )
            }
            ExprKind::If(c, t, f) => {
                let c = self.boxed(c)?;
                let t = self.boxed(t)?;
                Ast::If(c, t, self.boxed(f)?)
            }
            ExprKind::Case { arms, other } => {
                let mut lowered = Vec::new();
                for (p, x) in arms {
                    let p = self.expr(p)?;
                    lowered.push((p, self.expr(x)?));
                }
                let other = match other {
                    Some(o) => Some(self.boxed(o)?),
                    None => None,
                };
                Ast::Case(lowered, other)
            }
            ExprKind::Let(items, body) => {
                let body = self.expr(body)?;
                self.let_wrap(items, body)?
            }
            ExprKind::Choose {
                names,
                tuple,
                set,
                body,
            } => {
                let set = match set {
                    Some(s) => self.expr(s)?,
                    None => Ast::Ident(Name::from(UNBOUNDED.to_owned())),
                };
                let bound = Bound {
                    names: names.iter().map(|n| n.name.to_string()).collect(),
                    tuple: *tuple,
                    set,
                    shares_set: false,
                };
                Ast::Choose(Box::new(bound), self.boxed(body)?)
            }
            ExprKind::Conj(v) => Ast::And(self.all(v)?),
            ExprKind::Disj(v) => Ast::Or(self.all(v)?),
            ExprKind::Label { body, .. } => Ast::Label(self.boxed(body)?),
        })
    }

    /// Wraps `body` in `LET items IN body`, keeping any `INSTANCE` in sequential lexical scope as
    /// [`Ast::LetInstance`] so implicit and explicit substitutions see earlier bindings
    fn let_wrap(&mut self, items: &[LetItem], body: Ast) -> R<Ast> {
        enum Chunk {
            Defs(Vec<Arc<Def>>),
            Inst(Instance),
        }
        let mut chunks: Vec<Chunk> = Vec::new();
        let mut cur_defs: Vec<Arc<Def>> = Vec::new();
        let mut let_recursive = HashSet::new();
        for item in items {
            match item {
                LetItem::Recursive(decls) => {
                    for d in decls {
                        let_recursive.insert(name(&d.name.name));
                    }
                }
                LetItem::Def(def) => match &def.kind {
                    DefKind::Instance { params, instance } => {
                        if !cur_defs.is_empty() {
                            chunks.push(Chunk::Defs(std::mem::take(&mut cur_defs)));
                        }
                        let ps = params
                            .iter()
                            .map(|p| (instance_param_name(p), p.arity))
                            .collect();
                        let inst = self.instance(def.name.name.to_string(), ps, instance, false)?;
                        chunks.push(Chunk::Inst(inst));
                    }
                    _ => {
                        let in_recursive = let_recursive.remove(&name(&def.name.name));
                        cur_defs.extend(self.def(def, in_recursive)?);
                        if let Some(target) = Target::def(def) {
                            cur_defs.extend(self.selections(&target)?);
                        }
                    }
                },
            }
        }
        if !cur_defs.is_empty() || chunks.is_empty() {
            chunks.push(Chunk::Defs(cur_defs));
        }
        let mut acc = body;
        for chunk in chunks.into_iter().rev() {
            acc = match chunk {
                Chunk::Defs(defs) => Ast::Let(defs, Box::new(acc)),
                Chunk::Inst(inst) => Ast::LetInstance(Box::new(inst), Box::new(acc)),
            };
        }
        Ok(acc)
    }

    fn fields(&mut self, fields: &[(ast::Ident, ast::Expr)]) -> R<Vec<(String, Ast)>> {
        fields
            .iter()
            .map(|(n, e)| Ok((n.name.to_string(), self.expr(e)?)))
            .collect()
    }
}

/// `f[x \in S, ...] == e`, as [`super::lower`] describes
fn function_def(name: String, bounds: Vec<Bound>, body: Ast, in_recursive: bool) -> Vec<Arc<Def>> {
    fn binds_name(bs: &[Bound], n: &str) -> bool {
        bs.iter().any(|b| b.names.iter().any(|x| x == n))
    }
    fn mentions(a: &Ast, n: &str) -> bool {
        match a {
            Ast::Ident(x) => x == n,
            Ast::Apply(x, args) => x == n || args.iter().any(|c| mentions(c, n)),
            Ast::Quant(_, bs, body) | Ast::FuncCons(bs, body) | Ast::SetMap(body, bs) => {
                bs.iter().any(|b| mentions(&b.set, n)) || (!binds_name(bs, n) && mentions(body, n))
            }
            Ast::Choose(b, body) | Ast::SetFilter(b, body) => {
                mentions(&b.set, n) || (!b.names.iter().any(|x| x == n) && mentions(body, n))
            }
            Ast::Lambda(ps, body) => !ps.iter().any(|p| p == n) && mentions(body, n),
            Ast::Let(defs, body) => {
                let mut shadowed = defs.iter().any(|d| d.in_recursive && d.name == n);
                for d in defs {
                    if !shadowed && !d.params.iter().any(|p| p == n) && mentions(&d.body, n) {
                        return true;
                    }
                    if d.name == n {
                        shadowed = true;
                    }
                }
                !shadowed && mentions(body, n)
            }
            Ast::LetInstance(inst, body) => {
                let subs_mention = !inst.params.iter().any(|(p, _)| p == n)
                    && inst.subs.iter().any(|(_, e)| mentions(e, n));
                subs_mention || (inst.name != n && mentions(body, n))
            }
            _ => children(a).into_iter().any(|c| mentions(c, n)),
        }
    }
    fn rewrite(a: &Ast, f: &str, app: &str, whole: &impl Fn(&Name) -> Ast) -> Ast {
        let map_bounds = |bs: &[Bound]| -> Vec<Bound> {
            bs.iter()
                .map(|b| Bound {
                    names: b.names.clone(),
                    tuple: b.tuple,
                    set: rewrite(&b.set, f, app, whole),
                    shares_set: b.shares_set,
                })
                .collect()
        };
        let map_bound = |b: &Bound| -> Box<Bound> {
            Box::new(Bound {
                names: b.names.clone(),
                tuple: b.tuple,
                set: rewrite(&b.set, f, app, whole),
                shares_set: b.shares_set,
            })
        };
        match a {
            Ast::App(g, args) => match &**g {
                Ast::Ident(x) if x == f => {
                    let mut args: Vec<Ast> =
                        args.iter().map(|a| rewrite(a, f, app, whole)).collect();
                    let arg = if args.len() == 1 {
                        args.remove(0)
                    } else {
                        Ast::Tuple(args)
                    };
                    Ast::Apply(x.copied_as(app), vec![arg])
                }
                _ => map_children(a, &mut |c| rewrite(c, f, app, whole)),
            },
            Ast::Ident(x) if x == f => whole(x),
            Ast::Quant(forall, bs, body) => {
                let new_bs = map_bounds(bs);
                let new_body = if binds_name(bs, f) {
                    body.clone()
                } else {
                    Box::new(rewrite(body, f, app, whole))
                };
                Ast::Quant(*forall, new_bs, new_body)
            }
            Ast::FuncCons(bs, body) => {
                let new_bs = map_bounds(bs);
                let new_body = if binds_name(bs, f) {
                    body.clone()
                } else {
                    Box::new(rewrite(body, f, app, whole))
                };
                Ast::FuncCons(new_bs, new_body)
            }
            Ast::SetMap(body, bs) => {
                let new_body = if binds_name(bs, f) {
                    body.clone()
                } else {
                    Box::new(rewrite(body, f, app, whole))
                };
                let new_bs = map_bounds(bs);
                Ast::SetMap(new_body, new_bs)
            }
            Ast::Choose(b, body) => {
                let new_b = map_bound(b);
                let new_body = if b.names.iter().any(|x| x == f) {
                    body.clone()
                } else {
                    Box::new(rewrite(body, f, app, whole))
                };
                Ast::Choose(new_b, new_body)
            }
            Ast::SetFilter(b, body) => {
                let new_b = map_bound(b);
                let new_body = if b.names.iter().any(|x| x == f) {
                    body.clone()
                } else {
                    Box::new(rewrite(body, f, app, whole))
                };
                Ast::SetFilter(new_b, new_body)
            }
            Ast::Lambda(ps, body) => {
                if ps.iter().any(|p| p == f) {
                    a.clone()
                } else {
                    Ast::Lambda(ps.clone(), Box::new(rewrite(body, f, app, whole)))
                }
            }
            Ast::Let(defs, body) => {
                let mut shadowed = defs.iter().any(|d| d.in_recursive && d.name == f);
                let new_defs = defs
                    .iter()
                    .map(|d| {
                        let out = if !shadowed && !d.params.iter().any(|p| p == f) {
                            Arc::new(Def {
                                name: d.name.clone(),
                                params: d.params.clone(),
                                op_arity: d.op_arity.clone(),
                                body: rewrite(&d.body, f, app, whole),
                                in_recursive: d.in_recursive,
                                instance: d.instance,
                                origin: d.origin.clone(),
                            })
                        } else {
                            d.clone()
                        };
                        if d.name == f {
                            shadowed = true;
                        }
                        out
                    })
                    .collect();
                let new_body = if shadowed {
                    body.clone()
                } else {
                    Box::new(rewrite(body, f, app, whole))
                };
                Ast::Let(new_defs, new_body)
            }
            Ast::LetInstance(inst, body) => {
                let new_subs = if inst.params.iter().any(|(p, _)| p == f) {
                    inst.subs.clone()
                } else {
                    inst.subs
                        .iter()
                        .map(|(x, e)| (x.clone(), rewrite(e, f, app, whole)))
                        .collect()
                };
                let new_body = if inst.name == f {
                    body.clone()
                } else {
                    Box::new(rewrite(body, f, app, whole))
                };
                Ast::LetInstance(
                    Box::new(Instance {
                        subs: new_subs,
                        ..(**inst).clone()
                    }),
                    new_body,
                )
            }
            _ => map_children(a, &mut |c| rewrite(c, f, app, whole)),
        }
    }
    let arg_of = |bs: &[Bound]| -> Ast {
        let mut parts: Vec<Ast> = bs
            .iter()
            .map(|b| {
                if b.tuple {
                    Ast::Tuple(
                        b.names
                            .iter()
                            .map(|n| Ast::Ident(Name::synthetic(n.clone(), super::Origin::Written)))
                            .collect(),
                    )
                } else {
                    Ast::Ident(Name::synthetic(b.names[0].clone(), super::Origin::Written))
                }
            })
            .collect();
        if parts.len() == 1 {
            parts.remove(0)
        } else {
            Ast::Tuple(parts)
        }
    };
    let app = format!("{name}{FUNCTION_APP}");
    let whole_with = |callee: Name| {
        Ast::FuncCons(
            bounds.clone(),
            Box::new(Ast::Apply(callee, vec![arg_of(&bounds)])),
        )
    };
    let whole = whole_with(Name::synthetic(app.clone(), super::Origin::Written));
    // the argument is destructured into the bound names
    let arg = Ast::Ident(Name::synthetic(
        FUNCTION_ARG.to_owned(),
        super::Origin::Written,
    ));
    let nth = |v: &Ast, i: usize| Ast::App(Box::new(v.clone()), vec![Ast::Num(i as i64 + 1)]);
    let part = |j: usize| {
        if bounds.len() == 1 {
            arg.clone()
        } else {
            nth(&arg, j)
        }
    };
    let mut lets = Vec::new();
    for (j, b) in bounds.iter().enumerate() {
        if b.tuple {
            for (i, n) in b.names.iter().enumerate() {
                lets.push(Arc::new(Def {
                    name: n.clone(),
                    params: vec![],
                    op_arity: vec![],
                    body: nth(&part(j), i),
                    in_recursive: false,
                    origin: None,
                    instance: Default::default(),
                }));
            }
        } else {
            lets.push(Arc::new(Def {
                name: b.names[0].clone(),
                params: vec![],
                op_arity: vec![],
                body: part(j),
                in_recursive: false,
                origin: None,
                instance: Default::default(),
            }));
        }
    }
    let body = if !binds_name(&bounds, &name) && mentions(&body, &name) {
        rewrite(&body, &name, &app, &|x| whole_with(x.copied_as(&app)))
    } else {
        body
    };
    // an argument outside the domain is an error, as in TLC: a CASE no arm matches;
    // multi-argument functions check membership in the Cartesian product so non-tuples and
    // wrong-length tuples are rejected
    let in_domain = if bounds.len() == 1 {
        Ast::And(vec![Ast::Bin(
            "\\in",
            Box::new(arg),
            Box::new(bounds[0].set.clone()),
        )])
    } else {
        Ast::Bin(
            "\\in",
            Box::new(arg),
            Box::new(Ast::Product(bounds.iter().map(|b| b.set.clone()).collect())),
        )
    };
    let app_body = Ast::Case(vec![(in_domain, Ast::Let(lets, Box::new(body)))], None);
    vec![
        Arc::new(Def {
            name: app,
            params: vec![FUNCTION_ARG.to_owned()],
            op_arity: vec![0],
            body: app_body,
            in_recursive: false,
            origin: None,
            instance: Default::default(),
        }),
        Arc::new(Def {
            name,
            params: vec![],
            op_arity: vec![],
            body: whole,
            in_recursive,
            origin: None,
            instance: Default::default(),
        }),
    ]
}
