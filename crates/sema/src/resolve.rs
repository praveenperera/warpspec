//! Resolves the lowered tree's names into the [`crate::hir`] tree: locals to frame slots, state
//! variables, the cfg's constants and overrides, global operators and the standard modules'
//! operators
//!
//! A name nothing defines, a form no engine evaluates and an operator no engine knows resolve to
//! [`ExprKind::Unsupported`], which fails only when evaluated, so a spec whose unused
//! definitions hold such things still checks

use std::cell::Cell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

use warpspec_syntax::lower::{Ast, Bound, Def, PathEl as LPathEl};

use crate::hir::{
    Bind, BuiltinId, ConstId, Expr, ExprKind, FreshVar, JavaNative, Lambda, LetDef, LetGroup,
    Literal, LocalSlot, NameTable, OpId, PathEl, Temporal, VarId,
};
use crate::order::Interner;
use crate::overrides::{
    BagCheck, ConfigBinding, JavaOverride as Id, OverrideEffect, OverrideResolution,
    StartupLiteral, resolve_declaration,
};

/// What a global name means, apart from the locals in scope
pub struct Globals<'a> {
    /// The bundled library modules the spec loads, whose Java-overridden definitions are
    /// computed as the method
    pub library: &'a HashSet<String>,
    pub vars: &'a HashMap<String, VarId>,
    /// The cfg's `X = v` values, which take a constant's place or override a definition
    pub consts: &'a HashMap<String, ConstId>,
    /// The cfg's `X <- Y` replacements
    pub replace: &'a HashMap<String, String>,
    /// Names whose cfg `X <- literal/const` replacement was folded into `consts`
    pub replaced_consts: &'a HashSet<String>,
    /// All cfg `CONSTANT` overrides `(module_scope, name)` so `LET INSTANCE` bindings never
    /// bypass an unscoped or module-scoped cfg replacement or value override
    pub cfg_overrides: &'a HashSet<(Option<String>, String)>,
    pub ops: &'a HashMap<String, OpId>,
    /// Each operator's parameter arities, by its id's index
    pub op_params: &'a [Vec<u32>],
    /// Names that resolve to no definition because two modules define them differently
    pub ambiguous: &'a HashMap<String, String>,
    /// The definitions computed natively, by the name in scope, with the arity of each
    /// parameter: the Java operators whose definition in scope is their module's own,
    /// inlined where applied
    pub natives: &'a HashMap<String, (BuiltinId, Vec<u32>)>,
    /// The instances not expanded, by name (a bare one's by its module's), whose qualified
    /// names are refused rather than read as the standard operator of the same name
    pub skipped: &'a HashSet<String>,
    pub interner: &'a Interner,
    /// The strings the program states, each given its [`Name`] as the resolver meets it
    pub names: &'a NameTable,
    /// The variables the instances' ENABLEDs prime apart, and where
    pub fresh: &'a FreshScopes,
}

/// The variables an ENABLED stated in an instantiated module's definition primes as its own:
/// the substituted variables of the instances that enclose the statement, each named by its
/// substitution's definition (`I!__sub_x`) or, substituted implicitly, by its own name
pub type Scope = Rc<BTreeSet<String>>;

/// Where a definition is stated, as it decides which variables an ENABLED in it primes apart
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DefScope {
    /// In no instance that substitutes a variable
    Outside,
    /// In instances that substitute these variables
    Inside(Scope),
    /// In two loaded modules that define it alike, inside different instances, which one
    /// namespace cannot tell apart, so an ENABLED in it or reaching it is refused
    Ambiguous,
}

impl DefScope {
    /// The variables of `f` a definition stated here primes apart too, none where it is
    /// stated outside every instance
    pub fn narrowed(&self, f: &BTreeSet<String>) -> Option<BTreeSet<String>> {
        match self {
            DefScope::Inside(s) => {
                let both: BTreeSet<String> = f.intersection(s).cloned().collect();
                (!both.is_empty()).then_some(both)
            }
            DefScope::Outside | DefScope::Ambiguous => None,
        }
    }
}

/// A node of the lowered tree, named by its address while the tree it belongs to is borrowed:
/// the loader keeps every module's tree alive and unmoved for the whole resolution
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AstSite(usize);

impl AstSite {
    /// The site of `a`
    pub fn of(a: &Ast) -> Self {
        AstSite(std::ptr::from_ref(a) as usize)
    }
}

/// The variables the instances' ENABLEDs prime apart (see [`Scope`]), and the operators that
/// read them so
#[derive(Debug, Default)]
pub struct FreshScopes {
    /// Each such variable's slot in an ENABLED's witness, past the state's variables
    pub slots: HashMap<String, u32>,
    /// Each global operator's [`DefScope`], by its id's index
    pub ops: Vec<DefScope>,
    /// The scope of each ENABLED, WF and SF a definition stated inside an instance holds; an
    /// ENABLED not listed is stated outside every instance
    pub at: HashMap<AstSite, DefScope>,
    /// The operator an operator `h` is read as under an ENABLED priming apart the variables
    /// `f` of those `h`'s scope holds: `h`'s copy that reads them as its own, or `h` itself
    /// where none of the operators it reaches reads one
    pub special: HashMap<(OpId, BTreeSet<String>), OpId>,
}

impl FreshScopes {
    /// Whether `a` is an ENABLED, or a WF or SF whose ENABLED it implies
    pub fn primes_apart(a: &Ast) -> bool {
        matches!(a, Ast::Temporal("ENABLED" | "WF" | "SF", _))
    }
}

#[derive(Clone)]
enum Entry {
    /// A value: a bound name, a value parameter or `@`
    Val,
    /// An operator parameter
    OpParam,
    /// A LET definition with these parameter arities
    LetDef(Rc<[u32]>),
    /// A LET-instantiated Java-overridden operator, inlined where applied like
    /// [`Globals::natives`]
    LetNative {
        bi: BuiltinId,
        arities: Rc<[u32]>,
        refusal: Arc<str>,
    },
    /// A LET-instantiated Java operator no engine computes, refused only where referenced so
    /// unused bindings pulled in by `LET I == INSTANCE Mod` do not trip startup reachability
    LetRefused(Arc<str>),
}

/// One frame of names
struct Frame {
    names: Vec<(String, Entry)>,
}

/// Resolves definitions and top-level expressions against one [`Globals`]
pub struct Resolver<'a> {
    g: &'a Globals<'a>,
    frames: Vec<Frame>,
    /// Inside an ENABLED, WF or SF an instance states: the variables it primes apart, which
    /// the code being resolved reads as such
    fresh: Option<Scope>,
    /// Whether resolution followed any cfg `CONSTANT X <- Y` operator replacement
    hit_replace: Cell<bool>,
}

fn mk(kind: ExprKind) -> Expr {
    Expr::new(kind)
}

fn unsupported(why: impl Into<String>) -> Expr {
    Expr::unsupported(why)
}

/// Whether `e` is `DOMAIN IOEnv`, the names of the whole environment
fn is_env_domain(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Builtin(BuiltinId::Domain, d)
        if matches!(d.as_slice(), [x] if matches!(&x.kind,
            ExprKind::Builtin(BuiltinId::Java(JavaNative::IoEnv), a) if a.is_empty())))
}

/// The CommunityModules operators taking an operator argument that TLC overrides in Java
/// (`@TLAPlusOperator`), by module of origin and name, with the arity of each parameter. TLC
/// runs the method wherever the module's definition is reached, through an INSTANCE or a cfg
/// `x <- y` too, and whatever the module's text, so such a definition is evaluated as the
/// method rather than as written. `MapThenFoldSet` has no method and is evaluated as written,
/// lazily, as are the folds TLC defines through it without one
fn java_override(id: Id) -> Option<(BuiltinId, &'static [u32])> {
    use BuiltinId as B;
    Some(match id {
        Id::FoldSet => (B::FoldSet, &[2, 0, 0]),
        Id::Quantify => (B::Quantify, &[0, 1]),
        Id::FoldFunction => (B::FoldFunction, &[2, 0, 0]),
        Id::FoldSeq => (B::FoldSeq, &[2, 0, 0]),
        Id::FoldFunctionOnSet => (B::FoldFunctionOnSet, &[2, 0, 0, 0]),
        Id::FoldLeft => (B::FoldLeft, &[2, 0, 0]),
        Id::FoldRight => (B::FoldRight, &[2, 0, 0]),
        Id::FoldLeftDomain => (B::FoldLeftDomain, &[2, 0, 0]),
        Id::FoldRightDomain => (B::FoldRightDomain, &[2, 0, 0]),
        Id::SelectInSeq => (B::SelectInSeq, &[0, 1]),
        Id::SelectInSubSeq => (B::SelectInSubSeq, &[0, 0, 0, 1]),
        Id::SelectLastInSeq => (B::SelectLastInSeq, &[0, 1]),
        Id::SelectLastInSubSeq => (B::SelectLastInSubSeq, &[0, 0, 0, 1]),
        Id::RemoveFirstMatch => (B::RemoveFirstMatch, &[0, 1]),
        Id::FoldBag => (B::FoldBag, &[2, 0, 0]),
        Id::DotDiGraph => (B::DotDiGraph, &[0, 1, 1]),
        _ => return None,
    })
}

/// Whether some operator taking an operator argument that TLC overrides in Java has this
/// unqualified name
pub fn is_java_override_name(name: &str) -> bool {
    Id::ALL
        .iter()
        .any(|&id| id.operator().name == name && java_override(id).is_some())
}

/// The body of a definition TLC overrides with the Java method `bi`: the method applied to
/// the definition's `n` parameters, which a call binds as it binds any definition's
pub fn java_body(bi: BuiltinId, n: usize) -> Expr {
    mk(ExprKind::Builtin(
        bi,
        (0..n as u32)
            .map(|idx| mk(ExprKind::Local(LocalSlot { depth: 0, idx })))
            .collect(),
    ))
}

/// The resolved body (or refusal) for a definition whose origin `(om, on)` TLC overrides in
/// Java, shared by module-level definitions and `LET`-expanded `INSTANCE` definitions. When
/// `inline_nullary` is true, 0-arity `TLCExt!Trace` and `TLCExt!CounterExample` resolve to
/// their builtin node so module-level references stay volatile; inside `LET`,
/// `Entry::LetNative` inlines them at each reference site so unused bindings do not trigger
/// trace collection
pub fn java_def_body(
    library: &HashSet<String>,
    om: &str,
    on: &str,
    params: &[u32],
    inline_nullary: bool,
) -> Option<Expr> {
    if !library.contains(om) {
        return None;
    }
    let id = Id::lookup(om, on)?;
    match resolve_declaration(om, on, params.len(), ConfigBinding::None) {
        OverrideResolution::SourceDefinition if !matches!(id, Id::Host | Id::Clock) => {
            return None;
        }
        OverrideResolution::Refused(_) => {
            return Some(unsupported(format!(
                "{om}!{on}, which TLC computes in Java"
            )));
        }
        _ => {}
    }
    match java_override(id) {
        _ if inline_nullary
            && matches!(
                JavaNative::of(om, on),
                Some((
                    JavaNative::Trace | JavaNative::CounterExample | JavaNative::Counts,
                    0
                ))
            )
            && params.is_empty() =>
        {
            let (op, _) = JavaNative::of(om, on).expect("matched Some");
            Some(java_body(BuiltinId::Java(op), 0))
        }
        _ if let Some((_, n)) = JavaNative::of(om, on) => {
            if n == params.len() {
                Some(unsupported(format!(
                    "{om}!{on} passed as an operator, which the interpreter computes only where it is applied"
                )))
            } else {
                Some(unsupported(format!(
                    "{om}!{on}, which TLC computes in Java, defined with other parameters"
                )))
            }
        }
        _ if matches!(
            id,
            Id::SimplePath
                | Id::IsStronglyConnected
                | Id::UndirectedSimplePath
                | Id::UndirectedAreConnectedIn
                | Id::Host
                | Id::Clock
        ) =>
        {
            Some(unsupported(format!(
                "{om}!{on}, which TLC computes in Java"
            )))
        }
        Some((bi, arities)) if arities == params => Some(java_body(bi, arities.len())),
        // TLC calls the method with the arguments a definition of another signature passes,
        // which no engine models
        Some(_) => Some(unsupported(format!(
            "{om}!{on}, which TLC computes in Java, defined with other parameters"
        ))),
        None => None,
    }
}

impl<'a> Resolver<'a> {
    /// A resolver of code outside every ENABLED that primes an instance's variables apart
    pub fn new(g: &'a Globals<'a>) -> Self {
        Resolver {
            g,
            frames: Vec::new(),
            fresh: None,
            hit_replace: Cell::new(false),
        }
    }

    /// A resolver of the code an ENABLED priming `fresh` apart reaches
    pub fn primed_apart(g: &'a Globals<'a>, fresh: Scope) -> Self {
        Resolver {
            g,
            frames: Vec::new(),
            fresh: Some(fresh),
            hit_replace: Cell::new(false),
        }
    }

    /// Whether resolving through this resolver followed any cfg operator replacement
    pub fn used_replace(&self) -> bool {
        self.hit_replace.get()
    }

    /// The operator global operator `id` is read as here: inside an ENABLED that primes
    /// variables apart, its copy that reads those of its own scope as such
    fn op_here(&self, id: OpId, name: &str) -> Result<OpId, Expr> {
        let Some(f) = &self.fresh else {
            return Ok(id);
        };
        let scope = &self.g.fresh.ops[id.index()];
        if *scope == DefScope::Ambiguous {
            return Err(unsupported(format!(
                "{name}, which two loaded modules define alike inside different instances, \
                 reached from an ENABLED an instance states"
            )));
        }
        match scope.narrowed(f) {
            None => Ok(id),
            Some(both) => self.g.fresh.special.get(&(id, both)).copied().ok_or_else(|| {
                unsupported(format!(
                    "{name}, reached from an ENABLED an instance states where the loader did not \
                     look for it"
                ))
            }),
        }
    }

    /// The variable `name` an enclosing ENABLED primes apart, when it is one
    fn fresh_var(&mut self, name: &str) -> Option<Expr> {
        let f = self.fresh.as_ref()?;
        if !f.contains(name) {
            return None;
        }
        let Some(&slot) = self.g.fresh.slots.get(name) else {
            return Some(unsupported(format!(
                "{name}, a variable an ENABLED primes apart that has no slot"
            )));
        };
        // the substitution is the instantiating module's, where no ENABLED primes apart
        let was = self.fresh.take();
        let sub = self.ident(name);
        self.fresh = was;
        Some(mk(ExprKind::Fresh(Box::new(FreshVar { slot, sub }))))
    }

    /// A definition's body, its parameters in one frame; one without parameters opens none
    pub fn def(&mut self, d: &Def) -> Expr {
        if d.params.is_empty() {
            return self.expr(&d.body);
        }
        self.with_frame(
            d.params
                .iter()
                .zip(&d.op_arity)
                .map(|(p, &a)| (p.clone(), param_entry(a)))
                .collect(),
            |c| c.expr(&d.body),
        )
    }

    /// A top-level expression, in no frame
    pub fn top(&mut self, a: &Ast) -> Expr {
        self.expr(a)
    }

    fn with_frame<T>(&mut self, names: Vec<(String, Entry)>, f: impl FnOnce(&mut Self) -> T) -> T {
        self.frames.push(Frame { names });
        let r = f(self);
        self.frames.pop();
        r
    }

    fn lookup(&self, name: &str) -> Option<(LocalSlot, Entry)> {
        for (depth, f) in self.frames.iter().rev().enumerate() {
            if let Some(idx) = f.names.iter().rposition(|(n, _)| n == name) {
                return Some((
                    LocalSlot {
                        depth: depth as u32,
                        idx: idx as u32,
                    },
                    f.names[idx].1.clone(),
                ));
            }
        }
        None
    }

    fn all(&mut self, v: &[Ast]) -> Vec<Expr> {
        v.iter().map(|a| self.expr(a)).collect()
    }

    fn b(&mut self, a: &Ast) -> Box<Expr> {
        Box::new(self.expr(a))
    }

    /// The name a global name means past the cfg's replacements, or the refusal of a name
    /// two loaded modules define differently; every use of a global name, an operator
    /// argument's too, resolves through here before it is dispatched, so a replaced standard
    /// or Java operator is never computed under its own name, as TLC's replacement takes the
    /// place of both
    fn target(&self, name: &str) -> Result<String, Expr> {
        let mut n = name;
        for _ in 0..16 {
            // a name two loaded modules define differently, as a LOCAL definition may, is
            // each module's own, which one namespace cannot tell apart
            if let Some(why) = self.g.ambiguous.get(n) {
                return Err(unsupported(why.clone()));
            }
            match self.g.replace.get(n) {
                Some(r) => {
                    self.hit_replace.set(true);
                    n = r;
                }
                None => break,
            }
        }
        Ok(n.to_string())
    }

    /// The global operator a name means, past the cfg's replacements
    fn global_op(&self, name: &str) -> Result<Option<OpId>, Expr> {
        Ok(self.g.ops.get(&self.target(name)?).copied())
    }

    fn params_of(&self, id: OpId) -> &'a [u32] {
        &self.g.op_params[id.index()]
    }

    /// The refusal of a standard operator named through an instance, `S!Seq`, that the cfg
    /// replaces: TLC replaces the one definition every module reads, which the qualified
    /// name does not resolve to here
    fn replaced_qualified(&self, name: &str) -> Option<Expr> {
        let base = unqualified(name);
        (base != name && self.g.replace.contains_key(base)).then(|| {
            unsupported(format!(
                "{name}, a standard operator the cfg replaces, named through an instance"
            ))
        })
    }

    /// The refusal of a name qualified by an instance that was not expanded
    fn skipped_instance(&self, name: &str) -> Option<Expr> {
        let (inst, _) = name.split_once('!')?;
        self.g.skipped.contains(inst).then(|| {
            unsupported(format!(
                "{name}, of the INSTANCE {inst}, which the interpreter does not expand"
            ))
        })
    }

    fn ident(&mut self, name: &str) -> Expr {
        if let Some((slot, e)) = self.lookup(name) {
            return match e {
                Entry::LetNative { refusal, .. } | Entry::LetRefused(refusal) => {
                    mk(ExprKind::Unsupported(refusal))
                }
                // an operator named without arguments is passed as one, a local all the same
                _ => mk(ExprKind::Local(slot)),
            };
        }
        if let Some(fresh) = self.fresh_var(name) {
            return fresh;
        }
        if let Some(&i) = self.g.vars.get(name) {
            return mk(ExprKind::Var(i));
        }
        if let Some(&c) = self.g.consts.get(name) {
            if self.g.replaced_consts.contains(name) {
                self.hit_replace.set(true);
            }
            return mk(ExprKind::Const(c));
        }
        let target = match self.target(name) {
            Ok(t) => t,
            Err(refused) => return refused,
        };
        let global = self.g.ops.get(&target).copied();
        if let Some((bi, arities)) = self.g.natives.get(&target)
            && arities.is_empty()
        {
            return mk(ExprKind::Builtin(*bi, Vec::new()));
        }
        if let Some(id) = global {
            let here = match self.op_here(id, name) {
                Ok(h) => h,
                Err(refused) => return refused,
            };
            return if self.params_of(id).is_empty() {
                mk(ExprKind::Call(here, Vec::new()))
            } else {
                mk(ExprKind::OpRef(here))
            };
        }
        if name == warpspec_syntax::lower::UNBOUNDED {
            return mk(ExprKind::EvalError(Arc::from(
                "TLC attempted to evaluate an unbounded CHOOSE or quantifier.",
            )));
        }
        if let Some(why) = self.skipped_instance(name) {
            return why;
        }
        if let Some(why) = self.replaced_qualified(name) {
            return why;
        }
        if let Some((bi, 0)) = BuiltinId::named(unqualified(&target)) {
            return mk(ExprKind::Builtin(bi, Vec::new()));
        }
        unsupported(format!(
            "the name {name}, which no loaded definition defines"
        ))
    }

    /// An argument for a parameter of arity `arity`: an operator when it is positive
    fn arg(&mut self, a: &Ast, arity: u32) -> Expr {
        if arity == 0 {
            return self.expr(a);
        }
        match a {
            Ast::Lambda(ps, body) => self.lambda(ps, body),
            Ast::Ident(n) => {
                if let Some((slot, e)) = self.lookup(n) {
                    return match e {
                        Entry::LetNative { refusal, .. } | Entry::LetRefused(refusal) => {
                            mk(ExprKind::Unsupported(refusal))
                        }
                        _ => mk(ExprKind::Local(slot)),
                    };
                }
                if self.g.consts.contains_key(n) {
                    return unsupported(format!(
                        "the operator constant {n}, which the cfg gives a value"
                    ));
                }
                match self.global_op(n) {
                    Ok(Some(id)) => {
                        // TLC looks up a substituted operator as a call, even when its
                        // target has a literal body that would resolve to a value
                        if self.g.replace.contains_key(n)
                            && self.params_of(id).iter().all(|&a| a == 0)
                        {
                            let ps: Vec<_> = (0..arity).map(|i| format!("$p{i}")).collect();
                            let args = ps.iter().cloned().map(Ast::Ident).collect();
                            return self.lambda(&ps, &Ast::Apply(n.clone(), args));
                        }
                        return match self.op_here(id, n) {
                            Ok(h) => mk(ExprKind::OpRef(h)),
                            Err(refused) => refused,
                        };
                    }
                    Ok(None) => {}
                    Err(refused) => return refused,
                }
                if let Some(why) = self.replaced_qualified(n) {
                    return why;
                }
                let target = match self.target(n) {
                    Ok(t) => t,
                    Err(refused) => return refused,
                };
                if let Some((_, k)) = BuiltinId::named(unqualified(&target)) {
                    // a built-in operator passed by name: a LAMBDA applying the name, which
                    // resolves through the cfg's replacements as any application does
                    let ps: Vec<String> = (0..k).map(|i| format!("$p{i}")).collect();
                    let args = ps.iter().map(|p| Ast::Ident(p.clone())).collect();
                    let applied = if target == *n { unqualified(n) } else { n };
                    return self.lambda(&ps, &Ast::Apply(applied.to_string(), args));
                }
                unsupported(format!("the operator argument {n}"))
            }
            other => self.expr(other),
        }
    }

    fn lambda(&mut self, ps: &[String], body: &Ast) -> Expr {
        let literal_body = StartupLiteral::of(body).is_some();
        let body = self.with_frame(ps.iter().map(|p| (p.clone(), Entry::Val)).collect(), |c| {
            c.expr(body)
        });
        mk(ExprKind::Lambda(Arc::new(Lambda {
            params: ps.len() as u32,
            literal_body,
            body,
        })))
    }

    fn apply_native(&mut self, bi: BuiltinId, arities: &[u32], args: &[Ast]) -> Expr {
        if bi == BuiltinId::Java(JavaNative::TlcCache) && args.len() == 2 {
            let prev = self.hit_replace.replace(false);
            let e0 = self.arg(&args[0], arities[0]);
            let e0_replaced = self.hit_replace.get();
            self.hit_replace.set(prev || e0_replaced);
            if e0_replaced {
                return unsupported(
                    "TLCExt!TLCCache over an expression referencing a cfg-replaced operator, whose pre-replacement SANY level differs",
                );
            }
            let e1 = self.arg(&args[1], arities[1]);
            return mk(ExprKind::Builtin(bi, vec![e0, e1]));
        }
        let args = args
            .iter()
            .zip(arities)
            .map(|(a, &k)| self.arg(a, k))
            .collect();
        mk(ExprKind::Builtin(bi, args))
    }

    fn apply(&mut self, name: &str, args: &[Ast]) -> Expr {
        if let Some((slot, e)) = self.lookup(name) {
            match e {
                Entry::LetNative {
                    bi,
                    arities,
                    refusal,
                } => {
                    if arities.len() == args.len() {
                        return self.apply_native(bi, &arities, args);
                    }
                    return mk(ExprKind::Unsupported(refusal));
                }
                Entry::LetRefused(refusal) => return mk(ExprKind::Unsupported(refusal)),
                Entry::LetDef(arities) => {
                    let args = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| self.arg(a, arities.get(i).copied().unwrap_or(0)))
                        .collect();
                    return mk(ExprKind::CallLocal(slot, args));
                }
                _ => {
                    let args = args.iter().map(|a| self.arg_guess(a)).collect();
                    return mk(ExprKind::CallLocal(slot, args));
                }
            }
        }
        let target = match self.target(name) {
            Ok(t) => t,
            Err(refused) => return refused,
        };
        let global = self.g.ops.get(&target).copied();
        if self.g.consts.contains_key(name) {
            return unsupported(format!(
                "the operator constant {name}, which the cfg gives a value"
            ));
        }
        if let Some((bi, arities)) = self.g.natives.get(&target)
            && arities.len() == args.len()
        {
            return self.apply_native(*bi, arities, args);
        }
        if let Some(id) = global {
            let here = match self.op_here(id, name) {
                Ok(h) => h,
                Err(refused) => return refused,
            };
            let arities = self.params_of(id);
            let args = args
                .iter()
                .enumerate()
                .map(|(i, a)| self.arg(a, arities.get(i).copied().unwrap_or(0)))
                .collect();
            return mk(ExprKind::Call(here, args));
        }
        if name == warpspec_syntax::lower::DECIMAL {
            return unsupported("a decimal number");
        }
        if let Some(why) = self.skipped_instance(name) {
            return why;
        }
        if let Some(why) = self.replaced_qualified(name) {
            return why;
        }
        if let Some((bi, k)) = BuiltinId::named(unqualified(&target))
            && k == args.len()
        {
            return mk(ExprKind::Builtin(bi, self.all(args)));
        }
        if args.len() == 2
            && let Some(e) = self.bin_op(unqualified(&target), &args[0], &args[1])
        {
            return e;
        }
        unsupported(format!(
            "the operator {name}, which no loaded definition defines"
        ))
    }

    /// An argument of an operator parameter, whose own parameters' arities are not known: an
    /// operator when it names one or is a LAMBDA
    fn arg_guess(&mut self, a: &Ast) -> Expr {
        match a {
            Ast::Lambda(ps, body) => self.lambda(ps, body),
            Ast::Ident(n) => {
                match self.lookup(n) {
                    Some((slot, Entry::OpParam)) => return mk(ExprKind::Local(slot)),
                    Some((slot, Entry::LetDef(ar))) if !ar.is_empty() => {
                        return mk(ExprKind::Local(slot));
                    }
                    Some((_, Entry::LetNative { refusal, .. } | Entry::LetRefused(refusal))) => {
                        return mk(ExprKind::Unsupported(refusal));
                    }
                    _ => {}
                }
                if self.lookup(n).is_none() {
                    match self.global_op(n) {
                        Ok(Some(id)) if !self.params_of(id).is_empty() => {
                            if self.g.consts.contains_key(n) {
                                return unsupported(format!(
                                    "the operator constant {n}, which the cfg gives a value"
                                ));
                            }
                            return self.arg(a, self.params_of(id).len() as u32);
                        }
                        Ok(_) => {}
                        Err(refused) => return refused,
                    }
                }
                self.expr(a)
            }
            _ => self.expr(a),
        }
    }

    fn bound(&mut self, b: &Bound) -> Bind {
        Bind {
            n: b.names.len() as u32,
            tuple: b.tuple,
            set: self.expr(&b.set),
            shares_set: b.shares_set,
        }
    }

    /// Binders: the sets in the current scope, the body in one frame per bound
    fn scoped<T>(&mut self, bs: &[Bound], body: impl FnOnce(&mut Self) -> T) -> (Vec<Bind>, T) {
        let binds: Vec<Bind> = bs.iter().map(|b| self.bound(b)).collect();
        let n = self.frames.len();
        for b in bs {
            self.frames.push(Frame {
                names: b.names.iter().map(|x| (x.clone(), Entry::Val)).collect(),
            });
        }
        let r = body(self);
        self.frames.truncate(n);
        (binds, r)
    }

    fn expr(&mut self, a: &Ast) -> Expr {
        if FreshScopes::primes_apart(a) {
            return self.primes_apart(a);
        }
        self.plain(a)
    }

    /// An ENABLED, or a WF or SF, whose ENABLED primes apart the variables of the instances
    /// enclosing the definition that states it, as TLC does; the arguments of a WF or SF are
    /// read as the ENABLED reads them, where a step of the behavior, whose states are no
    /// witness, reads each variable as its substitution
    fn primes_apart(&mut self, a: &Ast) -> Expr {
        let scope = self.g.fresh.at.get(&AstSite::of(a));
        if self.fresh.is_some() {
            return unsupported(
                "an ENABLED, WF or SF inside one that primes an instance's variables apart",
            );
        }
        match scope {
            None | Some(DefScope::Outside) => self.plain(a),
            Some(DefScope::Ambiguous) => unsupported(
                "an ENABLED, WF or SF in a definition two loaded modules define alike inside \
                 different instances",
            ),
            Some(DefScope::Inside(s)) => {
                self.fresh = Some(s.clone());
                let e = self.plain(a);
                self.fresh = None;
                e
            }
        }
    }

    fn plain(&mut self, a: &Ast) -> Expr {
        match a {
            Ast::Num(n) => mk(ExprKind::Lit(Literal::Int(*n))),
            Ast::Str(s) => mk(ExprKind::Lit(Literal::Str(
                self.g.names.name(self.g.interner, s),
            ))),
            Ast::Bool(b) => Expr::bool(*b),
            Ast::Ident(n) => self.ident(n),
            Ast::Intrinsic(warpspec_syntax::lower::Intrinsic::BagMethod, args) => {
                let [Ast::Str(name), rest @ ..] = args.as_slice() else {
                    unreachable!()
                };
                let check = BagCheck::of(name).expect("lowered Bags method");
                mk(ExprKind::Builtin(
                    BuiltinId::BagMethod(check),
                    self.all(rest),
                ))
            }
            Ast::Intrinsic(warpspec_syntax::lower::Intrinsic::StringCallback, args) => {
                let [Ast::Str(name), rest @ ..] = args.as_slice() else {
                    unreachable!()
                };
                let op = match Id::lookup("SequencesExt", name) {
                    Some(Id::ReplaceFirstSubSeq) => JavaNative::ReplaceFirstSubSeq,
                    Some(Id::ReplaceAllSubSeqs) => JavaNative::ReplaceAllSubSeqs,
                    _ => unreachable!(),
                };
                mk(ExprKind::Builtin(
                    BuiltinId::Java(op),
                    rest.iter().map(|a| self.expr(a)).collect(),
                ))
            }
            Ast::Intrinsic(..) => unsupported("generator-only intrinsic"),
            Ast::Apply(n, args) => self.apply(n, args),
            Ast::At => match self.lookup("@") {
                Some((slot, _)) => mk(ExprKind::Local(slot)),
                None => unsupported("@ outside an EXCEPT"),
            },
            Ast::Label(x) => mk(ExprKind::Label(self.b(x))),
            Ast::Prime(x) => match &**x {
                Ast::Ident(n) if self.lookup(n).is_none() && self.g.vars.contains_key(n) => {
                    mk(ExprKind::Primed(self.g.vars[n]))
                }
                // a variable an INSTANCE substitutes for a parameter is primed the same way
                _ => {
                    let e = self.expr(x);
                    match e.kind {
                        ExprKind::Var(i) => mk(ExprKind::Primed(i)),
                        _ => mk(ExprKind::Prime(Box::new(e))),
                    }
                }
            },
            Ast::Unchanged(x) => mk(ExprKind::Unchanged(self.b(x))),
            Ast::Not(x) => mk(ExprKind::Not(self.b(x))),
            Ast::Neg(x) => mk(ExprKind::Builtin(BuiltinId::Neg, vec![self.expr(x)])),
            Ast::And(v) => mk(ExprKind::And(self.all(v))),
            Ast::Or(v) => mk(ExprKind::Or(self.all(v))),
            Ast::Bin(op, x, y) => self
                .bin_op(op, x, y)
                .unwrap_or_else(|| unsupported(format!("the operator {op}"))),
            Ast::Product(v) => mk(ExprKind::Product(self.all(v))),
            Ast::Prefix(k, x) => {
                let x = self.expr(x);
                match *k {
                    "SUBSET" => mk(ExprKind::Builtin(BuiltinId::Subset, vec![x])),
                    "UNION" => mk(ExprKind::Builtin(BuiltinId::BigUnion, vec![x])),
                    "DOMAIN" => mk(ExprKind::Builtin(BuiltinId::Domain, vec![x])),
                    k => unsupported(format!("the operator {k}")),
                }
            }
            Ast::If(c, x, y) => mk(ExprKind::If(self.b(c), self.b(x), self.b(y))),
            Ast::Case(arms, other) => mk(ExprKind::Case(
                arms.iter()
                    .map(|(p, e)| (self.expr(p), self.expr(e)))
                    .collect(),
                other.as_deref().map(|o| self.b(o)),
            )),
            Ast::Let(defs, body) => self.let_in(defs, body),
            Ast::LetInstance(inst, _) => {
                unsupported(format!("the unexpanded LET INSTANCE {}", inst.module))
            }
            Ast::Quant(forall, bs, body) => {
                let (binds, body) = self.scoped(bs, |c| c.b(body));
                mk(ExprKind::Quant(*forall, binds, body))
            }
            Ast::Choose(b, body) => {
                let (mut binds, body) = self.scoped(std::slice::from_ref(&**b), |c| c.b(body));
                mk(ExprKind::Choose(Box::new(binds.remove(0)), body))
            }
            Ast::SetEnum(v) => mk(ExprKind::SetEnum(self.all(v))),
            Ast::SetFilter(b, body) => {
                let (mut binds, body) = self.scoped(std::slice::from_ref(&**b), |c| c.b(body));
                mk(ExprKind::SetFilter(Box::new(binds.remove(0)), body))
            }
            Ast::SetMap(body, bs) => {
                let (binds, body) = self.scoped(bs, |c| c.b(body));
                mk(ExprKind::SetMap(body, binds))
            }
            Ast::FuncCons(bs, body) => {
                let (binds, body) = self.scoped(bs, |c| c.b(body));
                mk(ExprKind::FuncCons(binds, body))
            }
            Ast::FuncSet(d, r) => mk(ExprKind::FuncSet(self.b(d), self.b(r))),
            Ast::Record(fs) => mk(ExprKind::Record(
                fs.iter()
                    .map(|(n, e)| (self.g.names.name(self.g.interner, n), self.expr(e)))
                    .collect(),
            )),
            Ast::RecordSet(fs) => mk(ExprKind::RecordSet(
                fs.iter()
                    .map(|(n, e)| (self.g.names.name(self.g.interner, n), self.expr(e)))
                    .collect(),
            )),
            Ast::Except(f, ups) => {
                let f = self.b(f);
                let ups = ups
                    .iter()
                    .map(|(path, e)| {
                        let path = path
                            .iter()
                            .map(|el| match el {
                                LPathEl::Idx(ix) => PathEl::Idx(self.all(ix)),
                                LPathEl::Field(n) => {
                                    PathEl::Field(self.g.names.name(self.g.interner, n))
                                }
                            })
                            .collect();
                        let e = self.with_frame(vec![("@".to_string(), Entry::Val)], |c| c.expr(e));
                        (path, e)
                    })
                    .collect();
                mk(ExprKind::Except(f, ups))
            }
            Ast::App(f, args) => mk(ExprKind::App(self.b(f), self.all(args))),
            Ast::Field(r, n) => {
                let field = self.g.names.name(self.g.interner, n);
                let r = self.expr(r);
                match &r.kind {
                    // one variable of the environment, rather than the whole record
                    ExprKind::Builtin(BuiltinId::Java(JavaNative::IoEnv), args)
                        if args.is_empty() =>
                    {
                        mk(ExprKind::Builtin(
                            BuiltinId::Java(JavaNative::IoEnvField),
                            vec![mk(ExprKind::Lit(Literal::Str(field)))],
                        ))
                    }
                    _ => mk(ExprKind::Field(Box::new(r), field)),
                }
            }
            Ast::Tuple(v) => mk(ExprKind::Tuple(self.all(v))),
            Ast::Lambda(ps, body) => self.lambda(ps, body),
            Ast::BoxAction(x, v) => mk(ExprKind::SquareAct(self.b(x), self.b(v))),
            Ast::Temporal(k, v) => {
                let t = match *k {
                    "[]" => Temporal::Always,
                    "<>" => Temporal::Eventually,
                    "~>" => Temporal::LeadsTo,
                    "WF" => Temporal::Wf,
                    "SF" => Temporal::Sf,
                    "\\EE" => Temporal::Eexists,
                    "\\AA" => Temporal::Aforall,
                    "ENABLED" if v.len() == 1 => return mk(ExprKind::Enabled(self.b(&v[0]))),
                    "<<>>_" if v.len() == 2 => {
                        return mk(ExprKind::AngleAct(self.b(&v[0]), self.b(&v[1])));
                    }
                    k => return unsupported(format!("the temporal operator {k}")),
                };
                mk(ExprKind::Temporal(t, self.all(v)))
            }
        }
    }

    fn bin_op(&mut self, op: &str, x: &Ast, y: &Ast) -> Option<Expr> {
        let is_known = matches!(op, "=" | "#" | "\\in" | "\\notin" | "=>" | "<=>" | "\\cdot")
            || BuiltinId::infix(op).is_some();
        if !is_known {
            return None;
        }
        let (x, y) = (self.b(x), self.b(y));
        Some(match op {
            "=" => mk(ExprKind::Eq(x, y)),
            "#" => mk(ExprKind::Neq(x, y)),
            "\\in" | "\\notin" if is_env_domain(&y) => {
                let has = mk(ExprKind::Builtin(
                    BuiltinId::Java(JavaNative::IoEnvHas),
                    vec![*x],
                ));
                if op == "\\in" {
                    has
                } else {
                    mk(ExprKind::Not(Box::new(has)))
                }
            }
            "\\in" => mk(ExprKind::In(x, y)),
            "\\notin" => mk(ExprKind::NotIn(x, y)),
            "=>" => mk(ExprKind::Implies(x, y)),
            "<=>" => mk(ExprKind::Equiv(x, y)),
            "\\cdot" => mk(ExprKind::Compose(x, y)),
            op => mk(ExprKind::Builtin(
                BuiltinId::infix(op).expect("checked above"),
                vec![*x, *y],
            )),
        })
    }

    fn let_in(&mut self, defs: &[Arc<Def>], body: &Ast) -> Expr {
        let mut names: Vec<(String, Entry)> = Vec::with_capacity(defs.len());
        let mut overrides: Vec<Option<Expr>> = Vec::with_capacity(defs.len());
        for d in defs {
            let arities: Rc<[u32]> = d.op_arity.iter().map(|&a| a as u32).collect();
            let (entry, override_body) = match &d.origin {
                Some((om, on))
                    if self.g.cfg_overrides.contains(&(None, on.clone()))
                        || self
                            .g
                            .cfg_overrides
                            .contains(&(Some(om.clone()), on.clone())) =>
                {
                    let why: Arc<str> = Arc::from(format!(
                        "{om}!{on} is overridden in the cfg, which the interpreter does not apply inside a LET INSTANCE"
                    ));
                    // refused only where referenced so unused LET INSTANCE bindings stay inert
                    (Entry::LetRefused(why), Some(Expr::bool(false)))
                }
                // TLC's `eval` binds 0-arity LET definitions to their pure TLA+ bodies while
                // `getNextStates` skips that binding and dispatches through Java overrides;
                // refuse referenced 0-arity Java-overridden LET INSTANCE definitions cleanly so
                // neither expression nor action evaluation can diverge from TLC
                Some((om, on))
                    if arities.is_empty()
                        && java_def_body(self.g.library, om, on, &arities, false).is_some() =>
                {
                    let why: Arc<str> = Arc::from(format!(
                        "0-arity Java-overridden {om}!{on} inside a LET INSTANCE, where TLC's expression and action evaluators differ"
                    ));
                    (Entry::LetRefused(why), Some(Expr::bool(false)))
                }
                // parameterized LET INSTANCE definitions dispatch through TLC's Java override
                // table
                Some((om, on)) if !arities.is_empty() => {
                    match java_def_body(self.g.library, om, on, &arities, false) {
                        Some(Expr {
                            kind: ExprKind::Unsupported(why),
                            ..
                        }) => {
                            if unqualified(&d.name) == on.as_str()
                                && let Some((op, n)) = JavaNative::of(om, on)
                                && n == arities.len()
                            {
                                (
                                    Entry::LetNative {
                                        bi: BuiltinId::Java(op),
                                        arities,
                                        refusal: why,
                                    },
                                    // every reference is inlined or refused by Entry::LetNative
                                    Some(Expr::bool(false)),
                                )
                            } else {
                                // every reference is refused by Entry::LetRefused so unused
                                // LET INSTANCE bindings do not trip startup reachability
                                (Entry::LetRefused(why), Some(Expr::bool(false)))
                            }
                        }
                        Some(body) => (Entry::LetDef(arities), Some(body)),
                        None => (Entry::LetDef(arities), None),
                    }
                }
                _ => (Entry::LetDef(arities), None),
            };
            names.push((d.name.clone(), entry));
            overrides.push(override_body);
        }
        self.frames.push(Frame { names });
        let group: Vec<LetDef> = defs
            .iter()
            .zip(overrides)
            .map(|(d, override_body)| {
                let params: Vec<u32> = d.op_arity.iter().map(|&a| a as u32).collect();
                let prev = self.hit_replace.replace(false);
                let body = override_body.unwrap_or_else(|| self.def(d));
                let def_replaced = self.hit_replace.get();
                self.hit_replace.set(prev || def_replaced);
                LetDef {
                    name: d.name.clone(),
                    literal_body: StartupLiteral::of(&d.body).is_some(),
                    params,
                    body,
                    memo: false,
                    uses_cfg_replace: def_replaced,
                    recursive: d.in_recursive
                        || (d.name.ends_with(warpspec_syntax::lower::FUNCTION_APP)
                            && warpspec_syntax::lower::pinst::mentions(&d.body, &d.name)),
                    instance: d.instance,
                }
            })
            .collect();
        let body = self.b(body);
        self.frames.pop();
        let mut group = LetGroup { defs: group };
        for d in &mut group.defs {
            d.memo = d.memo_with(|_| false);
        }
        mk(ExprKind::Let(Box::new(group), body))
    }
}

fn param_entry(arity: usize) -> Entry {
    if arity == 0 {
        Entry::Val
    } else {
        Entry::OpParam
    }
}

/// The name after the last `!` of a qualified name
pub fn unqualified(name: &str) -> &str {
    name.rsplit('!').next().unwrap_or(name)
}

/// For each of a definition's parameters, of the arities `params`, whether evaluating its
/// body `body` as an expression reads that parameter at most once: a value parameter the body
/// names once, outside any binder, LET definition, LAMBDA, ENABLED, `[A]_v`, `<<A>>_v` or
/// temporal formula, each of which may evaluate what it holds again. Its argument needs no
/// kept value, as TLC's `LazyValue` keeps one only for a later read
pub fn read_once(body: &Expr, params: &[u32]) -> Vec<bool> {
    let mut reads = vec![0u8; params.len()];
    count_reads(body, 0, false, &mut reads);
    reads
        .iter()
        .zip(params)
        .map(|(&n, &arity)| arity == 0 && n <= 1)
        .collect()
}

/// Adds to `reads` the reads `e` makes of the parameters of the frame `depth` frames out, two
/// for each read where `again` (one that may be evaluated more than once)
fn count_reads(e: &Expr, depth: u32, again: bool, reads: &mut [u8]) {
    let read = |s: &LocalSlot, reads: &mut [u8]| {
        if s.depth == depth
            && let Some(n) = reads.get_mut(s.idx as usize)
        {
            *n = n.saturating_add(if again { 2 } else { 1 });
        }
    };
    match &e.kind {
        ExprKind::Local(s) => read(s, reads),
        ExprKind::CallLocal(s, args) => {
            read(s, reads);
            args.iter()
                .for_each(|a| count_reads(a, depth, again, reads));
        }
        ExprKind::Let(g, body) => {
            for d in &g.defs {
                let params = u32::from(!d.params.is_empty());
                count_reads(&d.body, depth + 1 + params, true, reads);
            }
            count_reads(body, depth + 1, again, reads);
        }
        ExprKind::Quant(_, bs, body)
        | ExprKind::FuncCons(bs, body)
        | ExprKind::SetMap(body, bs) => {
            for (k, b) in bs.iter().enumerate() {
                count_reads(&b.set, depth, again || k > 0, reads);
            }
            count_reads(body, depth + bs.len() as u32, true, reads);
        }
        ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
            count_reads(&b.set, depth, again, reads);
            count_reads(body, depth + 1, true, reads);
        }
        ExprKind::Lambda(l) => count_reads(&l.body, depth + 1, true, reads),
        ExprKind::Except(f, ups) => {
            count_reads(f, depth, again, reads);
            for (path, x) in ups {
                for el in path {
                    if let PathEl::Idx(ix) = el {
                        ix.iter().for_each(|i| count_reads(i, depth, again, reads));
                    }
                }
                count_reads(x, depth + 1, again, reads);
            }
        }
        ExprKind::Enabled(_)
        | ExprKind::SquareAct(..)
        | ExprKind::AngleAct(..)
        | ExprKind::Compose(..)
        | ExprKind::Temporal(..) => {
            e.each_child(&mut |c| count_reads(c, depth, true, reads));
        }
        _ => e.each_child(&mut |c| count_reads(c, depth, again, reads)),
    }
}

impl LetDef {
    /// Whether a fixed current state and the given stable local bindings determine the value
    pub fn memo_with(&self, stable: impl Fn(LocalSlot) -> bool) -> bool {
        self.params.is_empty() && !reads_beyond_values(&self.body, 0, &stable)
    }
}

/// Whether `e` may read a primed variable or a local that is not a plain value of a frame
/// inside `e`, so its value can differ between two evaluations in one frame. `depth` counts
/// the frames `e` opened around the point reached
fn reads_beyond_values(e: &Expr, depth: u32, stable: &dyn Fn(LocalSlot) -> bool) -> bool {
    let reads_beyond_values = |e: &Expr, depth| reads_beyond_values(e, depth, stable);
    match &e.kind {
        ExprKind::Primed(_)
        | ExprKind::Fresh(_)
        | ExprKind::Prime(_)
        | ExprKind::Unchanged(_)
        | ExprKind::Enabled(_)
        | ExprKind::SquareAct(..)
        | ExprKind::AngleAct(..)
        | ExprKind::Compose(..)
        | ExprKind::Temporal(..)
        | ExprKind::Builtin(
            BuiltinId::TlcGet
            | BuiltinId::TlcSet
            | BuiltinId::RandomElement
            | BuiltinId::Print
            | BuiltinId::PrintT
            | BuiltinId::JavaTime,
            _,
        ) => true,
        ExprKind::Builtin(BuiltinId::Java(op), _) if op.reach() != OverrideEffect::Pure => true,
        // a local of a frame outside `e` may be a lazy argument, or a LET definition
        ExprKind::Local(s) if s.depth >= depth => !stable(LocalSlot {
            depth: s.depth - depth,
            idx: s.idx,
        }),
        ExprKind::CallLocal(s, _) if s.depth >= depth => true,
        // a global operator's level is not known here
        ExprKind::Call(..) | ExprKind::OpRef(_) => true,
        ExprKind::Let(g, body) => {
            g.defs.iter().any(|d| {
                let params = u32::from(!d.params.is_empty());
                reads_beyond_values(&d.body, depth + 1 + params)
            }) || reads_beyond_values(body, depth + 1)
        }
        ExprKind::Quant(_, bs, body)
        | ExprKind::FuncCons(bs, body)
        | ExprKind::SetMap(body, bs) => {
            bs.iter().any(|b| reads_beyond_values(&b.set, depth))
                || reads_beyond_values(body, depth + bs.len() as u32)
        }
        ExprKind::Choose(b, body) | ExprKind::SetFilter(b, body) => {
            reads_beyond_values(&b.set, depth) || reads_beyond_values(body, depth + 1)
        }
        ExprKind::Lambda(l) => reads_beyond_values(&l.body, depth + 1),
        ExprKind::Except(f, ups) => {
            reads_beyond_values(f, depth)
                || ups.iter().any(|(path, e)| {
                    path.iter().any(|el| match el {
                        PathEl::Idx(ix) => ix.iter().any(|x| reads_beyond_values(x, depth)),
                        PathEl::Field(_) => false,
                    }) || reads_beyond_values(e, depth + 1)
                })
        }
        _ => {
            let mut any = false;
            e.each_child(&mut |c| any |= reads_beyond_values(c, depth));
            any
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::{HashMap, HashSet};

    use warpspec_syntax::lower::parse_module;

    use super::{FreshScopes, Globals, Resolver};
    use crate::hir::{ConstId, ExprKind, Literal, LocalSlot, NameTable, OpId, VarId};
    use crate::order::Interner;

    const SPEC: &str = "---- MODULE M ----
CONSTANT C
VARIABLE x
F(a) == a = \"s\"
G == \\E y \\in {1, 2} : F(y) /\\ x' = C /\\ Missing
====
";

    /// Each name resolves once to its typed owner: the bound `y` to its frame slot, `F` to
    /// its operator id, `x'` to the primed variable, the cfg's `C` to its constant and an
    /// undefined name to an unsupported node that fails only when evaluated
    #[test]
    fn names_resolve_to_typed_owners() {
        let module = parse_module("M", SPEC).expect("the module parses");
        let def = |name: &str| {
            module
                .defs
                .iter()
                .find(|d| d.name == name)
                .unwrap_or_else(|| panic!("{name} is defined"))
                .clone()
        };
        let library = HashSet::new();
        let vars = HashMap::from([("x".to_string(), VarId::from_index(0))]);
        let consts = HashMap::from([("C".to_string(), ConstId::from_index(0))]);
        let ops = HashMap::from([
            ("F".to_string(), OpId::from_index(0)),
            ("G".to_string(), OpId::from_index(1)),
        ]);
        let op_params = [vec![0], vec![]];
        let (replace, replaced_consts, cfg_overrides) =
            (HashMap::new(), HashSet::new(), HashSet::new());
        let (ambiguous, natives, skipped) = (HashMap::new(), HashMap::new(), HashSet::new());
        let interner = Interner::default();
        let names = NameTable::default();
        let fresh = FreshScopes::default();
        let g = Globals {
            library: &library,
            vars: &vars,
            consts: &consts,
            replace: &replace,
            replaced_consts: &replaced_consts,
            cfg_overrides: &cfg_overrides,
            ops: &ops,
            op_params: &op_params,
            ambiguous: &ambiguous,
            natives: &natives,
            skipped: &skipped,
            interner: &interner,
            names: &names,
            fresh: &fresh,
        };

        let f = Resolver::new(&g).def(&def("F"));
        let ExprKind::Eq(a, s) = &f.kind else {
            panic!("F is an equality: {f:?}");
        };
        assert!(
            matches!(a.kind, ExprKind::Local(LocalSlot { depth: 0, idx: 0 })),
            "{a:?}"
        );
        assert!(
            matches!(&s.kind, ExprKind::Lit(Literal::Str(s)) if *s == names.name(&interner, "s")),
            "{s:?}"
        );

        let body = Resolver::new(&g).def(&def("G"));
        let ExprKind::Quant(false, binds, conj) = &body.kind else {
            panic!("G is an existential: {body:?}");
        };
        assert_eq!(binds.len(), 1);
        assert!(
            matches!(&binds[0].set.kind, ExprKind::SetEnum(xs) if xs.len() == 2),
            "{binds:?}"
        );
        let ExprKind::And(parts) = &conj.kind else {
            panic!("G's body is a conjunction: {conj:?}");
        };
        // an infix `/\` nests to its left as SANY parses it
        let [inner, missing] = parts.as_slice() else {
            panic!("two conjuncts: {parts:?}");
        };
        let ExprKind::And(inner) = &inner.kind else {
            panic!("a nested conjunction: {inner:?}");
        };
        let [call, eq] = inner.as_slice() else {
            panic!("two inner conjuncts: {inner:?}");
        };
        let ExprKind::Call(op, args) = &call.kind else {
            panic!("F applied: {call:?}");
        };
        assert_eq!(*op, OpId::from_index(0));
        assert!(
            matches!(
                args[0].kind,
                ExprKind::Local(LocalSlot { depth: 0, idx: 0 })
            ),
            "{args:?}"
        );
        let ExprKind::Eq(lhs, rhs) = &eq.kind else {
            panic!("x' = C: {eq:?}");
        };
        assert!(matches!(lhs.kind, ExprKind::Primed(v) if v == VarId::from_index(0)));
        assert!(matches!(rhs.kind, ExprKind::Const(c) if c == ConstId::from_index(0)));
        assert!(
            matches!(&missing.kind, ExprKind::Unsupported(why) if why.contains("Missing")),
            "{missing:?}"
        );
    }
}
