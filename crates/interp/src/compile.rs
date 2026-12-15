//! Resolves the lowered tree's names: locals to frame slots, state variables, the cfg's
//! constants and overrides, global operators and the standard modules' operators
//!
//! A name nothing defines, a form the interpreter does not evaluate and an operator it does
//! not know compile to [`Expr::Unsupported`], which fails only when evaluated, so a spec
//! whose unused definitions hold such things still checks

use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;

use warpspec_sema::overrides::{
    ConfigBinding, JavaOverride as Id, OverrideResolution, StartupLiteral, resolve_declaration,
};
use warpspec_syntax::lower::{Ast, Bound, Def, PathEl as LPathEl};

use crate::ir::{Bi, Bind, Expr, FreshVar, Lambda, LetDef, LetGroup, OpId, PathEl, Slot, Temporal};
use crate::java::{Java, Reach};
use crate::value::{Interner, Value};

/// What a global name means, apart from the locals in scope
pub(crate) struct Globals<'a> {
    pub library: &'a std::collections::HashSet<String>,
    pub vars: &'a HashMap<String, u32>,
    /// The cfg's `X = v` values, which take a constant's place or override a definition
    pub consts: &'a HashMap<String, Value>,
    /// The cfg's `X <- Y` replacements
    pub replace: &'a HashMap<String, String>,
    /// Names whose cfg `X <- literal/const` replacement was folded into `consts`
    pub replaced_consts: &'a std::collections::HashSet<String>,
    /// All cfg `CONSTANT` overrides `(module_scope, name)` so `LET INSTANCE` bindings never
    /// bypass an unscoped or module-scoped cfg replacement or value override
    pub cfg_overrides: &'a std::collections::HashSet<(Option<String>, String)>,
    pub ops: &'a HashMap<String, OpId>,
    /// Each operator's parameter arities
    pub op_params: &'a [Vec<u32>],
    /// Names that resolve to no definition because two modules define them differently
    pub ambiguous: &'a HashMap<String, String>,
    /// The definitions evaluated natively, by the name in scope, with the arity of each
    /// parameter: the Java operators whose definition in scope is their module's own,
    /// inlined where applied
    pub natives: &'a HashMap<String, (Bi, Vec<u32>)>,
    /// The instances not expanded, by name (a bare one's by its module's), whose qualified
    /// names are refused rather than read as the standard operator of the same name
    pub skipped: &'a std::collections::HashSet<String>,
    pub interner: &'a Interner,
    /// The variables the instances' ENABLEDs prime apart, and where
    pub fresh: &'a FreshScopes,
}

/// The variables an ENABLED stated in an instantiated module's definition primes as its own:
/// the substituted variables of the instances that enclose the statement, each named by its
/// substitution's definition (`I!__sub_x`) or, substituted implicitly, by its own name
pub(crate) type Scope = Rc<BTreeSet<String>>;

/// Where a definition is stated, as it decides which variables an ENABLED in it primes apart
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum DefScope {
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
    pub(crate) fn narrowed(&self, f: &BTreeSet<String>) -> Option<BTreeSet<String>> {
        match self {
            DefScope::Inside(s) => {
                let both: BTreeSet<String> = f.intersection(s).cloned().collect();
                (!both.is_empty()).then_some(both)
            }
            DefScope::Outside | DefScope::Ambiguous => None,
        }
    }
}

/// The variables the instances' ENABLEDs prime apart (see [`Scope`]), and the operators that
/// read them so
pub(crate) struct FreshScopes {
    /// Each such variable's slot in an ENABLED's witness, past the state's variables
    pub slots: HashMap<String, u32>,
    /// Each global operator's [`DefScope`], by its id
    pub ops: Vec<DefScope>,
    /// The scope of each ENABLED, WF and SF a definition stated inside an instance holds, by
    /// the node's address in that definition's body, which the loader keeps for the whole
    /// compilation; an ENABLED not listed is stated outside every instance
    pub at: HashMap<usize, DefScope>,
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
    /// A LET-instantiated Java-overridden operator, inlined where applied like `Globals::natives`
    LetNative {
        bi: Bi,
        arities: Rc<[u32]>,
        refusal: Rc<str>,
    },
    /// A LET-instantiated Java operator the interpreter refuses, emitted only where referenced so
    /// unused bindings pulled in by `LET I == INSTANCE Mod` do not trip startup reachability
    LetRefused(Rc<str>),
}

/// One frame of names
struct Frame {
    names: Vec<(String, Entry)>,
}

pub(crate) struct Compiler<'a> {
    g: &'a Globals<'a>,
    frames: Vec<Frame>,
    /// Inside an ENABLED, WF or SF an instance states: the variables it primes apart, which
    /// the code being compiled reads as such
    fresh: Option<Scope>,
    /// Whether compilation resolved any cfg `CONSTANT X <- Y` operator replacement
    hit_replace: std::cell::Cell<bool>,
}

fn unsupported(why: impl Into<String>) -> Expr {
    Expr::Unsupported(Rc::from(why.into()))
}

/// Whether `e` is `DOMAIN IOEnv`, the names of the whole environment
fn is_env_domain(e: &Expr) -> bool {
    matches!(e, Expr::Builtin(Bi::Domain, d)
        if matches!(d.as_slice(), [Expr::Builtin(Bi::Java(Java::IoEnv), a)] if a.is_empty()))
}

/// The built-in operator a name means, with its arity, when the name is one
pub(crate) fn builtin(name: &str) -> Option<(Bi, usize)> {
    Some(match name {
        "Nat" => (Bi::Nat, 0),
        "Int" => (Bi::IntSet, 0),
        "Real" => (Bi::Real, 0),
        "BOOLEAN" => (Bi::Boolean, 0),
        "STRING" => (Bi::Strings, 0),
        "Seq" => (Bi::Seq, 1),
        "Len" => (Bi::Len, 1),
        "Append" => (Bi::Append, 2),
        "Head" => (Bi::Head, 1),
        "Tail" => (Bi::Tail, 1),
        "SubSeq" => (Bi::SubSeq, 3),
        "SelectSeq" => (Bi::SelectSeq, 2),
        "IsFiniteSet" => (Bi::IsFiniteSet, 1),
        "Cardinality" => (Bi::Cardinality, 1),
        "Print" => (Bi::Print, 2),
        "PrintT" => (Bi::PrintT, 1),
        "Assert" => (Bi::Assert, 2),
        "JavaTime" => (Bi::JavaTime, 0),
        "TLCGet" => (Bi::TlcGet, 1),
        "TLCSet" => (Bi::TlcSet, 2),
        "Permutations" => (Bi::Permutations, 1),
        "SortSeq" => (Bi::SortSeq, 2),
        "RandomElement" => (Bi::RandomElement, 1),
        "Any" => (Bi::Any, 0),
        "ToString" => (Bi::ToString, 1),
        "TLCEval" => (Bi::TlcEval, 1),
        _ => return None,
    })
}

/// The built-in operator an infix symbol of the standard modules means
fn infix(op: &str) -> Option<Bi> {
    Some(match op {
        "+" => Bi::Plus,
        "-" => Bi::Minus,
        "*" => Bi::Times,
        "\\div" => Bi::Div,
        "%" => Bi::Mod,
        "^" => Bi::Pow,
        "<" => Bi::Lt,
        ">" => Bi::Gt,
        "<=" => Bi::Le,
        ">=" => Bi::Ge,
        ".." => Bi::Range,
        "\\cup" => Bi::Union,
        "\\cap" => Bi::Intersect,
        "\\" => Bi::SetMinus,
        "\\subseteq" => Bi::Subseteq,
        "\\o" => Bi::Concat,
        ":>" => Bi::ColonGt,
        "@@" => Bi::AtAt,
        _ => return None,
    })
}

/// The CommunityModules operators taking an operator argument that TLC overrides in Java
/// (`@TLAPlusOperator`), by module of origin and name, with the arity of each parameter. TLC
/// runs the method wherever the module's definition is reached, through an INSTANCE or a cfg
/// `x <- y` too, and whatever the module's text, so such a definition is evaluated as the
/// method rather than as written. `MapThenFoldSet` has no method and is evaluated as written,
/// lazily, as are the folds TLC defines through it without one
fn java_override(id: Id) -> Option<(Bi, &'static [u32])> {
    Some(match id {
        Id::FoldSet => (Bi::FoldSet, &[2, 0, 0]),
        Id::Quantify => (Bi::Quantify, &[0, 1]),
        Id::FoldFunction => (Bi::FoldFunction, &[2, 0, 0]),
        Id::FoldSeq => (Bi::FoldSeq, &[2, 0, 0]),
        Id::FoldFunctionOnSet => (Bi::FoldFunctionOnSet, &[2, 0, 0, 0]),
        Id::FoldLeft => (Bi::FoldLeft, &[2, 0, 0]),
        Id::FoldRight => (Bi::FoldRight, &[2, 0, 0]),
        Id::FoldLeftDomain => (Bi::FoldLeftDomain, &[2, 0, 0]),
        Id::FoldRightDomain => (Bi::FoldRightDomain, &[2, 0, 0]),
        Id::SelectInSeq => (Bi::SelectInSeq, &[0, 1]),
        Id::SelectInSubSeq => (Bi::SelectInSubSeq, &[0, 0, 0, 1]),
        Id::SelectLastInSeq => (Bi::SelectLastInSeq, &[0, 1]),
        Id::SelectLastInSubSeq => (Bi::SelectLastInSubSeq, &[0, 0, 0, 1]),
        Id::RemoveFirstMatch => (Bi::RemoveFirstMatch, &[0, 1]),
        Id::FoldBag => (Bi::FoldBag, &[2, 0, 0]),
        Id::DotDiGraph => (Bi::DotDiGraph, &[0, 1, 1]),
        _ => return None,
    })
}

pub(crate) fn is_java_override_name(name: &str) -> bool {
    Id::ALL
        .iter()
        .any(|&id| id.operator().name == name && java_override(id).is_some())
}

/// The body of a definition TLC overrides with the Java method `bi`: the method applied to
/// the definition's `n` parameters, which a call binds as it binds any definition's
pub(crate) fn java_body(bi: Bi, n: usize) -> Expr {
    Expr::Builtin(
        bi,
        (0..n as u32)
            .map(|idx| Expr::Local(Slot { depth: 0, idx }))
            .collect(),
    )
}

/// The compiled body (or refusal) for a definition whose origin `(om, on)` TLC overrides in Java,
/// shared by module-level definitions and `LET`-expanded `INSTANCE` definitions. When
/// `inline_nullary` is true, 0-arity `TLCExt!Trace` and `TLCExt!CounterExample` compile to their
/// builtin node so module-level references stay volatile; inside `LET`, `Entry::LetNative` inlines
/// them directly at each reference site so unused bindings do not trigger trace collection
pub(crate) fn java_def_body(
    library: &std::collections::HashSet<String>,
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
                Java::of(om, on),
                Some((Java::Trace | Java::CounterExample, 0))
            )
            && params.is_empty() =>
        {
            let (op, _) = Java::of(om, on).expect("matched Some");
            Some(java_body(Bi::Java(op), 0))
        }
        _ if let Some((_, n)) = Java::of(om, on) => {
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
        // which the interpreter does not model
        Some(_) => Some(unsupported(format!(
            "{om}!{on}, which TLC computes in Java, defined with other parameters"
        ))),
        None => None,
    }
}

impl<'a> Compiler<'a> {
    pub fn new(g: &'a Globals<'a>) -> Self {
        Compiler {
            g,
            frames: Vec::new(),
            fresh: None,
            hit_replace: std::cell::Cell::new(false),
        }
    }

    /// A compiler of the code an ENABLED priming `fresh` apart reaches
    pub fn primed_apart(g: &'a Globals<'a>, fresh: Scope) -> Self {
        Compiler {
            g,
            frames: Vec::new(),
            fresh: Some(fresh),
            hit_replace: std::cell::Cell::new(false),
        }
    }

    /// Whether compiling through this compiler followed any cfg operator replacement
    pub fn used_replace(&self) -> bool {
        self.hit_replace.get()
    }

    /// The operator global operator `id` is read as here: inside an ENABLED that primes
    /// variables apart, its copy that reads those of its own scope as such
    fn op_here(&self, id: OpId, name: &str) -> Result<OpId, Expr> {
        let Some(f) = &self.fresh else {
            return Ok(id);
        };
        let scope = &self.g.fresh.ops[id as usize];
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
        Some(Expr::Fresh(Box::new(FreshVar { slot, sub })))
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

    fn lookup(&self, name: &str) -> Option<(Slot, Entry)> {
        for (depth, f) in self.frames.iter().rev().enumerate() {
            if let Some(idx) = f.names.iter().rposition(|(n, _)| n == name) {
                return Some((
                    Slot {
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
                    Expr::Unsupported(refusal)
                }
                // an operator named without arguments is passed as one, a local all the same
                _ => Expr::Local(slot),
            };
        }
        if let Some(fresh) = self.fresh_var(name) {
            return fresh;
        }
        if let Some(&i) = self.g.vars.get(name) {
            return Expr::Var(i);
        }
        if let Some(v) = self.g.consts.get(name) {
            if self.g.replaced_consts.contains(name) {
                self.hit_replace.set(true);
            }
            return Expr::Lit(v.clone());
        }
        let target = match self.target(name) {
            Ok(t) => t,
            Err(refused) => return refused,
        };
        let global = self.g.ops.get(&target).copied();
        if let Some((bi, arities)) = self.g.natives.get(&target)
            && arities.is_empty()
        {
            return Expr::Builtin(*bi, Vec::new());
        }
        if let Some(id) = global {
            let here = match self.op_here(id, name) {
                Ok(h) => h,
                Err(refused) => return refused,
            };
            return if self.g.op_params[id as usize].is_empty() {
                Expr::Call(here, Vec::new())
            } else {
                Expr::OpRef(here)
            };
        }
        if name == warpspec_syntax::lower::UNBOUNDED {
            return Expr::EvalError(Rc::from(
                "TLC attempted to evaluate an unbounded CHOOSE or quantifier.",
            ));
        }
        if let Some(why) = self.skipped_instance(name) {
            return why;
        }
        if let Some(why) = self.replaced_qualified(name) {
            return why;
        }
        if let Some((bi, 0)) = builtin(unqualified(&target)) {
            return Expr::Builtin(bi, Vec::new());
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
                            Expr::Unsupported(refusal)
                        }
                        _ => Expr::Local(slot),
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
                            && self.g.op_params[id as usize].iter().all(|&a| a == 0)
                        {
                            let ps: Vec<_> = (0..arity).map(|i| format!("$p{i}")).collect();
                            let args = ps.iter().cloned().map(Ast::Ident).collect();
                            return self.lambda(&ps, &Ast::Apply(n.clone(), args));
                        }
                        return match self.op_here(id, n) {
                            Ok(h) => Expr::OpRef(h),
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
                if let Some((_, k)) = builtin(unqualified(&target)) {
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
        Expr::Lambda(Rc::new(Lambda {
            params: ps.len() as u32,
            literal_body,
            body,
        }))
    }

    fn apply_native(&mut self, bi: Bi, arities: &[u32], args: &[Ast]) -> Expr {
        if bi == Bi::Java(Java::TlcCache) && args.len() == 2 {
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
            return Expr::Builtin(bi, vec![e0, e1]);
        }
        let args = args
            .iter()
            .zip(arities)
            .map(|(a, &k)| self.arg(a, k))
            .collect();
        Expr::Builtin(bi, args)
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
                    return Expr::Unsupported(refusal);
                }
                Entry::LetRefused(refusal) => return Expr::Unsupported(refusal),
                Entry::LetDef(arities) => {
                    let args = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| self.arg(a, arities.get(i).copied().unwrap_or(0)))
                        .collect();
                    return Expr::CallLocal(slot, args);
                }
                _ => {
                    let args = args.iter().map(|a| self.arg_guess(a)).collect();
                    return Expr::CallLocal(slot, args);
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
            let arities = self.g.op_params[id as usize].clone();
            let args = args
                .iter()
                .enumerate()
                .map(|(i, a)| self.arg(a, arities.get(i).copied().unwrap_or(0)))
                .collect();
            return Expr::Call(here, args);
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
        if let Some((bi, k)) = builtin(unqualified(&target))
            && k == args.len()
        {
            return Expr::Builtin(bi, self.all(args));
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
                    Some((slot, Entry::OpParam)) => return Expr::Local(slot),
                    Some((slot, Entry::LetDef(ar))) if !ar.is_empty() => return Expr::Local(slot),
                    Some((_, Entry::LetNative { refusal, .. } | Entry::LetRefused(refusal))) => {
                        return Expr::Unsupported(refusal);
                    }
                    _ => {}
                }
                if self.lookup(n).is_none() {
                    match self.global_op(n) {
                        Ok(Some(id)) if !self.g.op_params[id as usize].is_empty() => {
                            if self.g.consts.contains_key(n) {
                                return unsupported(format!(
                                    "the operator constant {n}, which the cfg gives a value"
                                ));
                            }
                            return self.arg(a, self.g.op_params[id as usize].len() as u32);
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
        let scope = self.g.fresh.at.get(&(a as *const Ast as usize));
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
            Ast::Num(n) => Expr::Lit(Value::Int(*n)),
            Ast::Str(s) => Expr::Lit(Value::Str(self.g.interner.atom(s))),
            Ast::Bool(b) => Expr::Lit(Value::Bool(*b)),
            Ast::Ident(n) => self.ident(n),
            Ast::Intrinsic(warpspec_syntax::lower::Intrinsic::BagMethod, args) => {
                let [Ast::Str(name), rest @ ..] = args.as_slice() else {
                    unreachable!()
                };
                let check =
                    warpspec_sema::overrides::BagCheck::of(name).expect("lowered Bags method");
                Expr::Builtin(Bi::BagMethod(check), self.all(rest))
            }
            Ast::Intrinsic(warpspec_syntax::lower::Intrinsic::StringCallback, args) => {
                let [Ast::Str(name), rest @ ..] = args.as_slice() else {
                    unreachable!()
                };
                let op = match Id::lookup("SequencesExt", name) {
                    Some(Id::ReplaceFirstSubSeq) => Java::ReplaceFirstSubSeq,
                    Some(Id::ReplaceAllSubSeqs) => Java::ReplaceAllSubSeqs,
                    _ => unreachable!(),
                };
                Expr::Builtin(Bi::Java(op), rest.iter().map(|a| self.expr(a)).collect())
            }
            Ast::Intrinsic(..) => unsupported("generator-only intrinsic"),
            Ast::Apply(n, args) => self.apply(n, args),
            Ast::At => match self.lookup("@") {
                Some((slot, _)) => Expr::Local(slot),
                None => unsupported("@ outside an EXCEPT"),
            },
            Ast::Label(x) => Expr::Label(self.b(x)),
            Ast::Prime(x) => match &**x {
                Ast::Ident(n) if self.lookup(n).is_none() && self.g.vars.contains_key(n) => {
                    Expr::Primed(self.g.vars[n])
                }
                // a variable an INSTANCE substitutes for a parameter is primed the same way
                _ => match self.expr(x) {
                    Expr::Var(i) => Expr::Primed(i),
                    e => Expr::Prime(Box::new(e)),
                },
            },
            Ast::Unchanged(x) => Expr::Unchanged(self.b(x)),
            Ast::Not(x) => Expr::Not(self.b(x)),
            Ast::Neg(x) => Expr::Builtin(Bi::Neg, vec![self.expr(x)]),
            Ast::And(v) => Expr::And(self.all(v)),
            Ast::Or(v) => Expr::Or(self.all(v)),
            Ast::Bin(op, x, y) => self
                .bin_op(op, x, y)
                .unwrap_or_else(|| unsupported(format!("the operator {op}"))),
            Ast::Product(v) => Expr::Product(self.all(v)),
            Ast::Prefix(k, x) => {
                let x = self.expr(x);
                match *k {
                    "SUBSET" => Expr::Builtin(Bi::Subset, vec![x]),
                    "UNION" => Expr::Builtin(Bi::BigUnion, vec![x]),
                    "DOMAIN" => Expr::Builtin(Bi::Domain, vec![x]),
                    k => unsupported(format!("the operator {k}")),
                }
            }
            Ast::If(c, x, y) => Expr::If(self.b(c), self.b(x), self.b(y)),
            Ast::Case(arms, other) => Expr::Case(
                arms.iter()
                    .map(|(p, e)| (self.expr(p), self.expr(e)))
                    .collect(),
                other.as_deref().map(|o| self.b(o)),
            ),
            Ast::Let(defs, body) => self.let_in(defs, body),
            Ast::LetInstance(inst, _) => {
                unsupported(format!("the unexpanded LET INSTANCE {}", inst.module))
            }
            Ast::Quant(forall, bs, body) => {
                let (binds, body) = self.scoped(bs, |c| c.b(body));
                Expr::Quant(*forall, binds, body)
            }
            Ast::Choose(b, body) => {
                let (mut binds, body) = self.scoped(std::slice::from_ref(&**b), |c| c.b(body));
                Expr::Choose(Box::new(binds.remove(0)), body)
            }
            Ast::SetEnum(v) => Expr::SetEnum(self.all(v)),
            Ast::SetFilter(b, body) => {
                let (mut binds, body) = self.scoped(std::slice::from_ref(&**b), |c| c.b(body));
                Expr::SetFilter(Box::new(binds.remove(0)), body)
            }
            Ast::SetMap(body, bs) => {
                let (binds, body) = self.scoped(bs, |c| c.b(body));
                Expr::SetMap(body, binds)
            }
            Ast::FuncCons(bs, body) => {
                let (binds, body) = self.scoped(bs, |c| c.b(body));
                Expr::FuncCons(binds, body)
            }
            Ast::FuncSet(d, r) => Expr::FuncSet(self.b(d), self.b(r)),
            Ast::Record(fs) => Expr::Record(
                fs.iter()
                    .map(|(n, e)| (self.g.interner.atom(n), self.expr(e)))
                    .collect(),
            ),
            Ast::RecordSet(fs) => Expr::RecordSet(
                fs.iter()
                    .map(|(n, e)| (self.g.interner.atom(n), self.expr(e)))
                    .collect(),
            ),
            Ast::Except(f, ups) => {
                let f = self.b(f);
                let ups = ups
                    .iter()
                    .map(|(path, e)| {
                        let path = path
                            .iter()
                            .map(|el| match el {
                                LPathEl::Idx(ix) => PathEl::Idx(self.all(ix)),
                                LPathEl::Field(n) => PathEl::Field(self.g.interner.atom(n)),
                            })
                            .collect();
                        let e = self.with_frame(vec![("@".to_string(), Entry::Val)], |c| c.expr(e));
                        (path, e)
                    })
                    .collect();
                Expr::Except(f, ups)
            }
            Ast::App(f, args) => Expr::App(self.b(f), self.all(args)),
            Ast::Field(r, n) => {
                let field = self.g.interner.atom(n);
                match self.expr(r) {
                    // one variable of the environment, rather than the whole record
                    Expr::Builtin(Bi::Java(Java::IoEnv), args) if args.is_empty() => Expr::Builtin(
                        Bi::Java(Java::IoEnvField),
                        vec![Expr::Lit(Value::Str(field))],
                    ),
                    r => Expr::Field(Box::new(r), field),
                }
            }
            Ast::Tuple(v) => Expr::Tuple(self.all(v)),
            Ast::Lambda(ps, body) => self.lambda(ps, body),
            Ast::BoxAction(x, v) => Expr::SquareAct(self.b(x), self.b(v)),
            Ast::Temporal(k, v) => {
                let t = match *k {
                    "[]" => Temporal::Always,
                    "<>" => Temporal::Eventually,
                    "~>" => Temporal::LeadsTo,
                    "WF" => Temporal::Wf,
                    "SF" => Temporal::Sf,
                    "\\EE" => Temporal::Eexists,
                    "\\AA" => Temporal::Aforall,
                    "ENABLED" if v.len() == 1 => return Expr::Enabled(self.b(&v[0])),
                    "<<>>_" if v.len() == 2 => {
                        return Expr::AngleAct(self.b(&v[0]), self.b(&v[1]));
                    }
                    k => return unsupported(format!("the temporal operator {k}")),
                };
                Expr::Temporal(t, self.all(v))
            }
        }
    }

    fn bin_op(&mut self, op: &str, x: &Ast, y: &Ast) -> Option<Expr> {
        let is_known = matches!(op, "=" | "#" | "\\in" | "\\notin" | "=>" | "<=>" | "\\cdot")
            || infix(op).is_some();
        if !is_known {
            return None;
        }
        let (x, y) = (self.b(x), self.b(y));
        Some(match op {
            "=" => Expr::Eq(x, y),
            "#" => Expr::Neq(x, y),
            "\\in" | "\\notin" if is_env_domain(&y) => {
                let has = Expr::Builtin(Bi::Java(Java::IoEnvHas), vec![*x]);
                if op == "\\in" {
                    has
                } else {
                    Expr::Not(Box::new(has))
                }
            }
            "\\in" => Expr::In(x, y),
            "\\notin" => Expr::NotIn(x, y),
            "=>" => Expr::Implies(x, y),
            "<=>" => Expr::Equiv(x, y),
            "\\cdot" => Expr::Compose(x, y),
            op => Expr::Builtin(infix(op).expect("checked above"), vec![*x, *y]),
        })
    }

    fn let_in(&mut self, defs: &[Rc<Def>], body: &Ast) -> Expr {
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
                    let why: Rc<str> = Rc::from(format!(
                        "{om}!{on} is overridden in the cfg, which the interpreter does not apply inside a LET INSTANCE"
                    ));
                    // emit only where referenced so unused LET INSTANCE bindings stay inert
                    (Entry::LetRefused(why), Some(Expr::Lit(Value::Bool(false))))
                }
                // TLC's `eval` binds 0-arity LET definitions to their pure TLA+ bodies while
                // `getNextStates` skips that binding and dispatches through Java overrides;
                // refuse referenced 0-arity Java-overridden LET INSTANCE definitions cleanly so
                // neither expression nor action evaluation can diverge from TLC
                Some((om, on))
                    if arities.is_empty()
                        && java_def_body(self.g.library, om, on, &arities, false).is_some() =>
                {
                    let why: Rc<str> = Rc::from(format!(
                        "0-arity Java-overridden {om}!{on} inside a LET INSTANCE, where TLC's expression and action evaluators differ"
                    ));
                    (Entry::LetRefused(why), Some(Expr::Lit(Value::Bool(false))))
                }
                // Parameterized LET INSTANCE definitions dispatch through TLC's Java override table
                Some((om, on)) if !arities.is_empty() => {
                    match java_def_body(self.g.library, om, on, &arities, false) {
                        Some(Expr::Unsupported(why)) => {
                            if unqualified(&d.name) == on.as_str()
                                && let Some((op, n)) = Java::of(om, on)
                                && n == arities.len()
                            {
                                (
                                    Entry::LetNative {
                                        bi: Bi::Java(op),
                                        arities,
                                        refusal: why,
                                    },
                                    // every reference is inlined or refused directly by Entry::LetNative
                                    Some(Expr::Lit(Value::Bool(false))),
                                )
                            } else {
                                // every reference is refused directly by Entry::LetRefused so unused
                                // LET INSTANCE bindings do not trip startup reachability
                                (Entry::LetRefused(why), Some(Expr::Lit(Value::Bool(false))))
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
            d.memo = d.params.is_empty() && !reads_beyond_values(&d.body, 0);
        }
        Expr::Let(Box::new(group), body)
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
pub(crate) fn unqualified(name: &str) -> &str {
    name.rsplit('!').next().unwrap_or(name)
}

/// For each of a definition's parameters, of the arities `params`, whether evaluating its
/// body `body` as an expression reads that parameter at most once: a value parameter the body
/// names once, outside any binder, LET definition, LAMBDA, ENABLED, `[A]_v`, `<<A>>_v` or
/// temporal formula, each of which may evaluate what it holds again. Its argument needs no
/// kept value, as TLC's `LazyValue` keeps one only for a later read
pub(crate) fn read_once(body: &Expr, params: &[u32]) -> Vec<bool> {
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
    let read = |s: &Slot, reads: &mut [u8]| {
        if s.depth == depth
            && let Some(n) = reads.get_mut(s.idx as usize)
        {
            *n = n.saturating_add(if again { 2 } else { 1 });
        }
    };
    match e {
        Expr::Local(s) => read(s, reads),
        Expr::CallLocal(s, args) => {
            read(s, reads);
            args.iter()
                .for_each(|a| count_reads(a, depth, again, reads));
        }
        Expr::Let(g, body) => {
            for d in &g.defs {
                let params = u32::from(!d.params.is_empty());
                count_reads(&d.body, depth + 1 + params, true, reads);
            }
            count_reads(body, depth + 1, again, reads);
        }
        Expr::Quant(_, bs, body) | Expr::FuncCons(bs, body) | Expr::SetMap(body, bs) => {
            for (k, b) in bs.iter().enumerate() {
                count_reads(&b.set, depth, again || k > 0, reads);
            }
            count_reads(body, depth + bs.len() as u32, true, reads);
        }
        Expr::Choose(b, body) | Expr::SetFilter(b, body) => {
            count_reads(&b.set, depth, again, reads);
            count_reads(body, depth + 1, true, reads);
        }
        Expr::Lambda(l) => count_reads(&l.body, depth + 1, true, reads),
        Expr::Except(f, ups) => {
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
        Expr::Enabled(_)
        | Expr::SquareAct(..)
        | Expr::AngleAct(..)
        | Expr::Compose(..)
        | Expr::Temporal(..) => {
            e.each_child(&mut |c| count_reads(c, depth, true, reads));
        }
        _ => e.each_child(&mut |c| count_reads(c, depth, again, reads)),
    }
}

/// Whether `e` may read a primed variable or a local that is not a plain value of a frame
/// inside `e`, so its value can differ between two evaluations in one frame. `depth` counts
/// the frames `e` opened around the point reached
fn reads_beyond_values(e: &Expr, depth: u32) -> bool {
    match e {
        Expr::Primed(_)
        | Expr::Fresh(_)
        | Expr::Prime(_)
        | Expr::Unchanged(_)
        | Expr::Enabled(_)
        | Expr::SquareAct(..)
        | Expr::AngleAct(..)
        | Expr::Compose(..)
        | Expr::Temporal(..)
        | Expr::Builtin(
            Bi::TlcGet | Bi::TlcSet | Bi::RandomElement | Bi::Print | Bi::PrintT | Bi::JavaTime,
            _,
        ) => true,
        Expr::Builtin(Bi::Java(op), _) if op.reach() != Reach::Pure => true,
        // a local of a frame outside `e` may be a lazy argument, or a LET definition
        Expr::Local(s) | Expr::CallLocal(s, _) if s.depth >= depth => true,
        // a global operator's level is not known here
        Expr::Call(..) | Expr::OpRef(_) => true,
        Expr::Let(g, body) => {
            g.defs.iter().any(|d| {
                let params = u32::from(!d.params.is_empty());
                reads_beyond_values(&d.body, depth + 1 + params)
            }) || reads_beyond_values(body, depth + 1)
        }
        Expr::Quant(_, bs, body) | Expr::FuncCons(bs, body) | Expr::SetMap(body, bs) => {
            bs.iter().any(|b| reads_beyond_values(&b.set, depth))
                || reads_beyond_values(body, depth + bs.len() as u32)
        }
        Expr::Choose(b, body) | Expr::SetFilter(b, body) => {
            reads_beyond_values(&b.set, depth) || reads_beyond_values(body, depth + 1)
        }
        Expr::Lambda(l) => reads_beyond_values(&l.body, depth + 1),
        Expr::Except(f, ups) => {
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
