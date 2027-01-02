//! Resolves the lowered tree's names into the [`crate::hir`] tree: locals to frame slots, state
//! variables, the cfg's constants and overrides, global operators and the standard modules'
//! operators
//!
//! A name nothing defines, a form no engine evaluates and an operator no engine knows resolve to
//! [`ExprKind::Unsupported`], which fails only when evaluated, so a spec whose unused
//! definitions hold such things still checks

mod apply;
mod fresh;
mod java;
mod let_in;
mod reads;
mod references;

pub use fresh::{Branched, DefScope, FreshScopes, Scope};
pub use java::{is_java_override_name, java_def_body};
pub use reads::{frame_reads, names_old_value, read_once, written_operands};
pub use references::{
    HeldValue, Occurrence, ReferenceError, References, SiteBinding, Target, entry_for,
    root_reference,
};

use crate::binding::TableId;
use crate::hir::{
    Bind, BuiltinId, Expr, ExprId, ExprKind, FreshVar, JavaNative, Literal, LocalSlot, NameTable,
    OpId, PathEl, Reference, Temporal,
};
use crate::order::Interner;
use crate::overrides::{BagCheck, JavaOverride as Id};
use java::is_env_domain;
use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;
use warpspec_syntax::lower::{Ast, Bound, Def, Name, Origin, PathEl as LPathEl, QualifiedName};

/// What a global name means, apart from the locals in scope
pub struct Globals<'a> {
    /// References bound in the scope where they were written
    pub references: &'a References,
    /// The bundled library modules the spec loads, whose Java-overridden definitions are
    /// computed as the method
    pub library: &'a HashSet<String>,
    /// What TLC prints applying each cfg table to the wrong number of arguments
    pub table_arity_errors: &'a HashMap<TableId, Arc<str>>,
    /// All cfg `CONSTANT` overrides `(module_scope, name)` so `LET INSTANCE` bindings never
    /// bypass an unscoped or module-scoped cfg replacement or value override
    pub cfg_overrides: &'a HashSet<(Option<String>, String)>,
    pub ops: &'a HashMap<String, OpId>,
    /// Each operator's parameter arities, by its id's index
    pub op_params: &'a [Vec<u32>],
    /// Whether each operator's body is wrapped in an `INSTANCE` `SubstInNode`, by its id's index
    pub op_wrapped: &'a [bool],
    /// Names that resolve to no definition because two modules define them differently
    pub ambiguous: &'a HashMap<String, String>,
    /// Java methods keyed by the definition id selected by lexical lookup
    pub natives: &'a HashMap<OpId, BuiltinId>,
    /// The instances not expanded, by name (a bare one's by its module's), whose qualified
    /// names are refused rather than read as the standard operator of the same name
    pub skipped: &'a HashSet<String>,
    pub interner: &'a Interner,
    /// The strings the program states, each given its [`Name`] as the resolver meets it
    pub names: &'a NameTable,
    /// The variables the instances' ENABLEDs prime apart, and where
    pub fresh: &'a FreshScopes,
    /// The operator parameter each application names, recorded as the resolver meets it
    pub applied: &'a AppliedParameters,
}

/// The name of the operator parameter each `f(...)` applies, by the application's id, as TLC
/// names an undefined operator by the parameter that holds it where it is applied
#[derive(Debug, Default)]
pub struct AppliedParameters(RefCell<HashMap<ExprId, Arc<str>>>);

impl AppliedParameters {
    /// The names recorded so far, for the resolved program to keep
    pub fn into_names(self) -> HashMap<ExprId, Arc<str>> {
        self.0.into_inner()
    }
}

#[derive(Clone)]
enum LocalEntry {
    /// A value: a bound name, a value parameter or `@`
    Val,
    /// An operator parameter
    OpParam,
    /// A LET definition with its parameter arities, whether TLC wraps its body in a
    /// `SubstInNode`, whether a Java method stands in for it, and the parameters it takes
    /// twice ([`Branched`])
    LetDef {
        arities: Rc<[u32]>,
        wrapped: bool,
        native: bool,
        branched: Rc<[u32]>,
    },
    /// A LET-instantiated Java-overridden operator, inlined where applied like
    /// [`Globals::natives`], and the definition passed as an operator in its place or why none is
    LetNative {
        bi: BuiltinId,
        arities: Rc<[u32]>,
        passed: Result<(), Arc<str>>,
    },
    /// A LET-instantiated Java operator no engine computes, refused only where referenced so
    /// unused bindings pulled in by `LET I == INSTANCE Mod` do not trip startup reachability
    LetRefused(Arc<str>),
}

impl LocalEntry {
    /// Whether an occurrence names an operator, which an application gives its arguments
    fn is_operator(&self) -> bool {
        match self {
            LocalEntry::OpParam => true,
            LocalEntry::LetDef { arities, .. } => !arities.is_empty(),
            LocalEntry::Val | LocalEntry::LetNative { .. } | LocalEntry::LetRefused(_) => false,
        }
    }
}

/// An operator parameter can itself be applied without known operand arities.
enum Argument {
    Known(u32),
    Infer,
}

/// One frame of names
struct Frame {
    names: Vec<(String, LocalEntry)>,
    /// The ENABLED around the binder ([`Resolver::branch`])
    branch: u32,
    /// The variables that ENABLED primes apart
    fresh: Option<Scope>,
    /// The operators among the names an ENABLED inside the frame reads apart from the code
    /// around it, each in a slot of its own past the names
    branched: Vec<BranchedName>,
}

/// An operator bound in a [`Frame`], as an ENABLED inside the frame reads it
#[derive(Clone)]
struct BranchedName {
    /// Its place among the frame's names
    of: u32,
    /// The variables that ENABLED primes apart, which the body of a LET definition is resolved
    /// again with; an argument is resolved where it is written ([`Resolver::home`])
    fresh: Option<Scope>,
}

/// The definition that states the code a [`Resolver`] resolves, where an operator argument in
/// it is written
enum Home {
    Definition(DefScope),
    /// A top-level expression, which can hold the text of any definition a SPECIFICATION
    /// applies, so each application in it is placed by its own site
    Sites,
}

/// Resolves definitions and top-level expressions against one [`Globals`]
pub struct Resolver<'a> {
    g: &'a Globals<'a>,
    frames: Vec<Frame>,
    /// Inside an ENABLED, WF or SF an instance states: the variables it primes apart, which
    /// the code being resolved reads as such
    fresh: Option<Scope>,
    /// The definition that states the code being resolved
    home: Home,
    /// The innermost ENABLED, WF or SF around the code being resolved, numbered apart from
    /// every other, or 0 outside all of them
    branch: u32,
    /// The operator parameters read under an ENABLED
    branched: Rc<Branched>,
    /// The last number [`Resolver::branch`] took
    branches: u32,
    /// Whether resolution followed any cfg `CONSTANT X <- Y` operator replacement
    hit_replace: Cell<bool>,
    /// The first reference refused in the definition or expression being resolved, which
    /// [`Resolver::def`] or [`Resolver::top`] returns in place of the code
    refused: Option<ReferenceError>,
}

fn mk(kind: ExprKind) -> Expr {
    Expr::new(kind)
}

/// TLC's error for reading `name`, a constant no cfg value reaches, or what an INSTANCE
/// substitutes with one, which TLC names by the constant the instance's module declares
fn undefined(name: &str) -> Expr {
    let name = name.rsplit_once("!__sub_").map_or(name, |(_, x)| x);
    mk(ExprKind::EvalError(Arc::from(format!(
        "In evaluation, the identifier {name} is either undefined or not an operator."
    ))))
}

fn unsupported(why: impl Into<String>) -> Expr {
    Expr::unsupported(why)
}

impl<'a> Resolver<'a> {
    /// A resolver of code outside every ENABLED that primes an instance's variables apart
    pub fn new(g: &'a Globals<'a>) -> Self {
        Resolver {
            g,
            frames: Vec::new(),
            fresh: None,
            home: Home::Definition(DefScope::Outside),
            branch: 0,
            branches: 0,
            branched: g.fresh.branched.clone(),
            hit_replace: Cell::new(false),
            refused: None,
        }
    }

    /// A resolver of the definition of global operator `id`, as an ENABLED that primes `fresh`
    /// apart reaches it, or as code outside every such ENABLED does
    pub fn of(g: &'a Globals<'a>, id: OpId, fresh: Option<Scope>) -> Self {
        let stated = g.fresh.ops.get(id.index()).cloned();
        let home = Home::Definition(stated.unwrap_or(DefScope::Outside));
        Resolver {
            fresh,
            home,
            ..Self::new(g)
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

    /// The variable `name` an enclosing ENABLED primes apart, when it is one; `resolve_sub`
    /// resolves the substitution expression outside that ENABLED
    pub(super) fn fresh_var(
        &mut self,
        name: &str,
        resolve_sub: impl FnOnce(&mut Self) -> Expr,
    ) -> Option<Expr> {
        let f = self.fresh.as_ref()?;
        if !f.contains(name) {
            return None;
        }
        let Some(&slot) = self.g.fresh.slots.get(name) else {
            return Some(unsupported(format!(
                "{name}, a variable an ENABLED primes apart that has no slot"
            )));
        };
        let was = self.fresh.take();
        let sub = resolve_sub(self);
        self.fresh = was;
        Some(mk(ExprKind::Fresh(Box::new(FreshVar { slot, sub }))))
    }

    /// A definition's body, its parameters in one frame; one without parameters opens none.
    /// A reference the binding pass refused refuses the definition
    pub fn def(&mut self, d: &Def) -> Result<Expr, ReferenceError> {
        let e = self.body(d);
        self.settled(e)
    }

    fn body(&mut self, d: &Def) -> Expr {
        if d.params.is_empty() {
            return self.expr(&d.body);
        }
        let params = d
            .params
            .iter()
            .zip(&d.op_arity)
            .map(|(p, &a)| (p.clone(), param_entry(a)))
            .collect();
        let branched = self.branched.of(d);
        self.with_frame(params, |c| {
            if let Some(f) = c.frames.last_mut() {
                let names = branched.iter().map(|&of| BranchedName { of, fresh: None });
                f.branched = names.collect();
            }
            c.expr(&d.body)
        })
    }

    /// A top-level expression, in no frame, with the operator parameters its own LET
    /// definitions read under an ENABLED; a reference the binding pass refused refuses it
    pub fn top(&mut self, a: &Ast, branched: Rc<Branched>) -> Result<Expr, ReferenceError> {
        self.home = Home::Sites;
        self.branched = branched;
        let e = self.expr(a);
        self.settled(e)
    }

    /// The code `e` resolved to, unless a reference in it was refused
    fn settled(&mut self, e: Expr) -> Result<Expr, ReferenceError> {
        match self.refused.take() {
            Some(why) => Err(why),
            None => Ok(e),
        }
    }

    /// What the occurrence `name` reads beneath the frames, its refusal kept for
    /// [`Resolver::settled`]
    fn found(&mut self, name: &Name) -> Result<Occurrence, Expr> {
        let r = self.g.references.occurrence(name);
        r.map_err(|why| self.refuse(why))
    }

    fn refuse(&mut self, why: ReferenceError) -> Expr {
        let e = unsupported(why.to_string());
        self.refused.get_or_insert(why);
        e
    }

    fn with_frame<T>(
        &mut self,
        names: Vec<(String, LocalEntry)>,
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        self.push(names);
        let r = f(self);
        self.frames.pop();
        r
    }

    fn push(&mut self, names: Vec<(String, LocalEntry)>) {
        self.frames.push(Frame {
            names,
            branch: self.branch,
            fresh: self.fresh.clone(),
            branched: Vec::new(),
        });
    }

    /// Makes the code resolved next that of an ENABLED of its own
    fn enter_branch(&mut self) {
        self.branches += 1;
        self.branch = self.branches;
    }

    /// The slot `name`, which `slot` binds as `entry`, is read from here. TLC evaluates an
    /// operator argument and a LET operator with parameters where they are used, and a LET
    /// definition without parameters too where it enumerates the LET, so an ENABLED between
    /// the binder and the use primes their variables apart: the argument comes in a parameter
    /// of its own ([`Branched`]), and the LET definition is copied beside itself, which a LET
    /// TLC evaluates binds as the original where it takes no parameters
    /// ([`LetDef::evaluated_as`](crate::hir::LetDef))
    fn operator_slot(
        &mut self,
        name: &str,
        slot: LocalSlot,
        entry: &LocalEntry,
    ) -> Result<LocalSlot, Expr> {
        let at = self.frames.len() - 1 - slot.depth as usize;
        let (outer, rest) = self.frames.split_at_mut(at);
        let frame = &mut rest[0];
        if frame.branch == self.branch || self.g.fresh.slots.is_empty() {
            return Ok(slot);
        }
        let past = |k: usize| LocalSlot {
            depth: slot.depth,
            idx: (frame.names.len() + k) as u32,
        };
        if let Some(k) = frame.branched.iter().position(|b| b.of == slot.idx) {
            return Ok(past(k));
        }
        match entry {
            // a Java method reads only its arguments
            LocalEntry::LetDef { native: true, .. } => Ok(slot),
            LocalEntry::LetDef { native: false, .. } => {
                // it reads the same where nothing around it is read apart
                if frame.fresh == self.fresh && outer.iter().all(|f| f.branched.is_empty()) {
                    return Ok(slot);
                }
                let copy = past(frame.branched.len());
                frame.branched.push(BranchedName {
                    of: slot.idx,
                    fresh: self.fresh.clone(),
                });
                Ok(copy)
            }
            LocalEntry::OpParam => Err(unsupported(format!(
                "the operator parameter {name}, read under an ENABLED where the loader did not \
                 look for it"
            ))),
            LocalEntry::Val | LocalEntry::LetNative { .. } | LocalEntry::LetRefused(_) => Ok(slot),
        }
    }

    fn lookup(&self, name: &str) -> Option<(LocalSlot, LocalEntry)> {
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

    /// What computes `name`, which reads `found` once the local frames have had their say;
    /// none for a variable
    fn target(&self, name: &str, found: Occurrence) -> Result<Option<Target>, Expr> {
        match found {
            Occurrence::Bound(b) => {
                self.hit_replace.set(self.hit_replace.get() || b.rebound);
                Ok(Some(b.target))
            }
            Occurrence::Variable(_) | Occurrence::Undefined => Ok(None),
            Occurrence::Global => self.global(name),
        }
    }

    /// The global `name` names in the loaded namespace, which the binding pass left to it: a
    /// declaration as its module wrote it, which no cfg binding changes
    fn global(&self, name: &str) -> Result<Option<Target>, Expr> {
        if let Some(why) = self.g.ambiguous.get(name) {
            return Err(unsupported(why.clone()));
        }
        if let Some(&id) = self.g.ops.get(name) {
            return Ok(Some(Target::Operator(id)));
        }
        if let Some(why) = self.skipped_instance(name) {
            return Err(why);
        }
        Ok(BuiltinId::named(unqualified(name)).map(|(bi, k)| Target::Native(bi, k)))
    }

    fn params_of(&self, id: OpId) -> &'a [u32] {
        &self.g.op_params[id.index()]
    }

    fn op_wrapped(&self, id: OpId) -> bool {
        self.g.op_wrapped[id.index()]
    }

    /// The refusal of a name qualified by an instance that was not expanded
    fn skipped_instance(&self, name: &str) -> Option<Expr> {
        let inst = QualifiedName::parse(name).path().next()?;
        self.g.skipped.contains(inst).then(|| {
            unsupported(format!(
                "{name}, of the INSTANCE {inst}, which the interpreter does not expand"
            ))
        })
    }

    fn ident(&mut self, name: &Name) -> Expr {
        self.ident_read(
            name,
            name.written(),
            name.origin(),
            name.synthetic_args(),
            |r| r.occurrence(name),
        )
    }

    /// The name `name`, whose original written spelling is `written` (none if synthesized) and
    /// which `read` looks up beneath the frames and the ENABLED around it
    fn ident_read(
        &mut self,
        name: &str,
        written: Option<&str>,
        origin: Origin,
        synthetic_args: u32,
        read: impl Fn(&References) -> Result<Occurrence, ReferenceError> + Copy,
    ) -> Expr {
        let is_root_var = written.is_some_and(|w| self.g.references.is_root_var(w));
        let mark_var = |mut e: Expr| {
            if is_root_var {
                e.named_as_variable = true;
            }
            e
        };
        let local = self.lookup(name);
        // a parameter an instance takes, which no source can name or shadow, stands for a
        // variable of an instance inside it
        if (local.is_none() || name.contains("!/"))
            && let Some(fresh) = self.fresh_var(name, |r| {
                r.ident_read(name, written, origin, synthetic_args, read)
            })
        {
            return fresh;
        }
        if let Some((slot, e)) = local {
            return match e {
                LocalEntry::LetNative {
                    passed: Err(refusal),
                    ..
                } => mk(ExprKind::Unsupported(refusal)),
                LocalEntry::LetRefused(refusal) => mark_var(mk(ExprKind::Unsupported(refusal))),
                // an operator named without arguments is an OpArgNode, never an OpApplNode
                // a Java method reads only its arguments
                LocalEntry::LetNative { passed: Ok(()), .. } => {
                    Expr::with_reference(ExprKind::Local(slot), Reference::direct())
                }
                entry if entry.is_operator() => match self.operator_slot(name, slot, &entry) {
                    Ok(slot) => Expr::with_reference(ExprKind::Local(slot), Reference::direct()),
                    Err(refused) => refused,
                },
                LocalEntry::OpParam => unreachable!("an operator"),
                LocalEntry::Val => mark_var(Expr::with_reference(
                    ExprKind::Local(slot),
                    Reference::direct(),
                )),
                LocalEntry::LetDef { wrapped, .. } => match self.operator_slot(name, slot, &e) {
                    Ok(slot) => mark_var(Expr::with_reference(
                        ExprKind::Local(slot),
                        Reference {
                            entry: entry_for(wrapped, false, origin),
                            synthetic_args,
                        },
                    )),
                    Err(refused) => refused,
                },
            };
        }
        let found = match read(self.g.references) {
            Ok(Occurrence::Variable(i)) => return mk(ExprKind::Var(i)),
            Ok(Occurrence::Undefined) => return mark_var(undefined(name)),
            Ok(found) => found,
            Err(why) => return self.refuse(why),
        };
        if let Some(e) = self.java_mismatch(name, found, &[]) {
            return mark_var(e);
        }
        match self.target(name, found) {
            Err(why) => return why,
            Ok(Some(Target::Value(c))) => return mark_var(mk(ExprKind::Const(c))),
            Ok(Some(Target::Native(bi, 0))) => {
                return mark_var(mk(ExprKind::Builtin(bi, Vec::new())));
            }
            Ok(Some(Target::Table {
                table,
                value,
                arity,
            })) => {
                return mark_var(self.apply_table(table, value, arity, &[]));
            }
            Ok(Some(Target::Operator(id))) => {
                if let Some(bi) = self.g.natives.get(&id)
                    && self.params_of(id).is_empty()
                {
                    return mark_var(mk(ExprKind::Builtin(*bi, Vec::new())));
                }
                let here = match self.op_here(id, name) {
                    Ok(h) => h,
                    Err(refused) => return refused,
                };
                return if self.params_of(id).is_empty() {
                    let rebound = matches!(found, Occurrence::Bound(b) if b.rebound);
                    let reference = Reference {
                        entry: entry_for(self.op_wrapped(id), rebound, origin),
                        synthetic_args,
                    };
                    mark_var(Expr::with_reference(
                        ExprKind::Call(here, Vec::new()),
                        reference,
                    ))
                } else {
                    mk(ExprKind::OpRef(here))
                };
            }
            _ => {}
        }
        if name == warpspec_syntax::lower::UNBOUNDED {
            return mk(ExprKind::EvalError(Arc::from(
                "TLC attempted to evaluate an unbounded CHOOSE or quantifier.",
            )));
        }
        mark_var(unsupported(format!(
            "the name {name}, which no loaded definition defines"
        )))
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
            let names = b.names.iter().map(|x| (x.clone(), LocalEntry::Val));
            self.push(names.collect());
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
    /// enclosing the definition that states it, as TLC does. A WF or SF also holds its operands
    /// as a step of the behavior reads them, outside that ENABLED: a value argument of an
    /// ENABLED nested in the action keeps that context ([`Expr::fair`])
    fn primes_apart(&mut self, a: &Ast) -> Expr {
        let scope = match self.g.fresh.scope_at(a) {
            None | Some(DefScope::Outside) => None,
            Some(DefScope::Inside(s)) => Some(s.clone()),
            Some(DefScope::Ambiguous) => {
                return unsupported(
                    "an ENABLED, WF or SF stated alike inside different instances, which one \
                     namespace cannot tell apart",
                );
            }
        };
        let (fresh, branch) = (std::mem::replace(&mut self.fresh, scope), self.branch);
        self.enter_branch();
        let mut e = self.plain(a);
        self.fresh = fresh;
        self.branch = branch;
        if let (ExprKind::Temporal(_, operands), Ast::Temporal(_, written, _)) = (&mut e.kind, a)
            && !self.g.fresh.slots.is_empty()
        {
            // the step's, past the ENABLED's ([`Expr::fair`])
            operands.extend(self.all(written));
        }
        e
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
                Some((slot, _)) => Expr::with_reference(ExprKind::Local(slot), Reference::direct()),
                None => unsupported("@ outside an EXCEPT"),
            },
            Ast::Label(x) => mk(ExprKind::Label(self.b(x))),
            Ast::Prime(x) => match &**x {
                Ast::Ident(n)
                    if self.lookup(n).is_none()
                        && !self.fresh.as_ref().is_some_and(|f| f.contains(n.as_str()))
                        && let Ok(Occurrence::Variable(i)) = self.g.references.occurrence(n) =>
                {
                    mk(ExprKind::Primed(i))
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
                        let e = self
                            .with_frame(vec![("@".to_string(), LocalEntry::Val)], |c| c.expr(e));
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
            Ast::Temporal(k, v, _) => {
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
        // An unknown operator must leave its operands unresolved.
        let binary: fn(Box<Expr>, Box<Expr>) -> ExprKind = match op {
            "=" => ExprKind::Eq,
            "#" => ExprKind::Neq,
            "=>" => ExprKind::Implies,
            "<=>" => ExprKind::Equiv,
            "\\cdot" => ExprKind::Compose,
            "\\in" | "\\notin" => {
                let (x, y) = (self.expr(x), self.expr(y));
                let positive = op == "\\in";
                return Some(if is_env_domain(&y) {
                    let has = mk(ExprKind::Builtin(
                        BuiltinId::Java(JavaNative::IoEnvHas),
                        vec![x],
                    ));
                    if positive {
                        has
                    } else {
                        mk(ExprKind::Not(Box::new(has)))
                    }
                } else {
                    let membership = if positive {
                        ExprKind::In
                    } else {
                        ExprKind::NotIn
                    };
                    mk(membership(Box::new(x), Box::new(y)))
                });
            }
            _ => {
                return Some(mk(ExprKind::Builtin(
                    BuiltinId::infix(op)?,
                    vec![self.expr(x), self.expr(y)],
                )));
            }
        };
        Some(mk(binary(self.b(x), self.b(y))))
    }
}

fn param_entry(arity: usize) -> LocalEntry {
    if arity == 0 {
        LocalEntry::Val
    } else {
        LocalEntry::OpParam
    }
}

/// The operator a qualified name names past its instance path, so `I! !!` is `!!`
pub fn unqualified(name: &str) -> &str {
    QualifiedName::parse(name).terminal()
}

#[cfg(test)]
mod tests;
