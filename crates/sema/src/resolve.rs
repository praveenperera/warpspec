//! Resolves the lowered tree's names into the [`crate::hir`] tree: locals to frame slots, state
//! variables, the cfg's constants and overrides, global operators and the standard modules'
//! operators
//!
//! A name nothing defines, a form no engine evaluates and an operator no engine knows resolve to
//! [`ExprKind::Unsupported`], which fails only when evaluated, so a spec whose unused
//! definitions hold such things still checks

use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use std::sync::Arc;

use warpspec_syntax::lower::{
    Ast, Bound, Def, InstanceRole, Name, Origin, PathEl as LPathEl, QualifiedName, SiteId,
};

use crate::binding::{Meaning, TableId};
use crate::hir::{
    Bind, BuiltinId, ConstId, Entry, Expr, ExprId, ExprKind, FreshVar, JavaNative, Lambda, LetDef,
    LetGroup, Literal, LocalSlot, NameTable, OpId, PathEl, Reference, Temporal, VarId,
};
use crate::order::Interner;
use crate::overrides::{
    BagCheck, ConfigBinding, JavaOverride as Id, OverrideEffect, OverrideResolution,
    StartupLiteral, resolve_declaration,
};

/// The executable target of a reference after its declaration and body have been bound
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// A definition, including a replacement's written body
    Operator(OpId),
    /// An installed cfg value
    Value(ConstId),
    /// A standard method with value arguments
    Native(BuiltinId, usize),
    /// A cfg operator table `F(a) = v`, held as the function `value` from argument tuples,
    /// which an application of `arity` arguments reads
    Table {
        table: TableId,
        value: ConstId,
        arity: usize,
    },
}

/// A value TLC's lookup of an occurrence finds in place of a definition it could evaluate,
/// which a SPECIFICATION conjunct naming it reports as the value it is
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeldValue {
    /// The method value of a Java method, which a `<-` installed or TLC binds to a standard
    /// module's operator body
    Java(Id),
    /// An operator table `F(a) = v` the cfg wrote, on the declaration or through a `<-`
    Table(TableId),
}

/// What the binding pass found for one occurrence: what the plan's lookup made it mean, the
/// loaded implementation that computes it, and whether the cfg put it in place of what the
/// declaration wrote. Every question about the occurrence reads this one record
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SiteBinding {
    /// What `InitialBindings::lookup` made the occurrence mean
    pub meaning: Meaning,
    /// The binding record, distinct for two bodies that use the same replacement
    pub source: crate::binding::Source,
    /// What computes it
    pub target: Target,
    /// Whether the cfg put a value, a table, a Java method or another definition in place of
    /// what the occurrence's declaration wrote, on the declaration or on the body it reads
    pub rebound: bool,
}

impl SiteBinding {
    /// The value TLC's lookup finds in place of a definition: a Java method's or a table
    pub fn held(&self) -> Option<HeldValue> {
        match self.meaning {
            Meaning::Native(java) => Some(HeldValue::Java(java)),
            Meaning::Table(t) => Some(HeldValue::Table(t)),
            Meaning::Own(_)
            | Meaning::Written(_)
            | Meaning::Value(_)
            | Meaning::Variable(_)
            | Meaning::Absent => None,
        }
    }

    /// The Java method a cfg binding put in the occurrence's place, which TLC applies to
    /// whatever number of arguments the occurrence passes
    pub fn java(&self) -> Option<Id> {
        match self.meaning {
            Meaning::Native(java) if self.rebound => Some(java),
            _ => None,
        }
    }
}

/// Single owner computing whether a reference crosses an `INSTANCE` `SubstInNode` boundary
pub const fn entry_for(target_wrapped: bool, rebound: bool, origin: Origin) -> Entry {
    if target_wrapped && (rebound || matches!(origin, Origin::Written)) {
        Entry::Substituted
    } else {
        Entry::Direct
    }
}

/// [`Reference`] metadata for a root-level (external, non-rebound, zero-synthetic-arg) reference
/// to a global operator whose definition has `target_wrapped`
pub const fn root_reference(target_wrapped: bool) -> Reference {
    Reference {
        entry: entry_for(target_wrapped, false, Origin::Written),
        synthetic_args: 0,
    }
}

/// What the binding pass recorded for one occurrence
#[derive(Clone, Debug, PartialEq, Eq)]
enum SiteRef {
    Bound(SiteBinding),
    LocalOnly(ReferenceError),
    Undefined,
    Written,
}

/// What one occurrence of the lowered trees reads, beneath the lexical frames around it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Occurrence {
    /// What the binding pass settled
    Bound(SiteBinding),
    /// A state variable of the root module
    Variable(VarId),
    /// A constant no cfg value reaches, whose every read is TLC's undefined identifier error,
    /// whatever else the loaded namespace names so
    Undefined,
    /// The declaration as its module wrote it, which the loaded namespace implements: no cfg
    /// binding or Java method changes it
    Global,
}

/// Why the resolver refuses a program whose references the binding pass did not settle
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReferenceError {
    /// A name the binding pass required its lexical frames to supply escaped them
    LocalEscaped { name: String, module: String },
    /// An occurrence the binding pass never saw of a name the cfg binds, whose global lookup
    /// could read the written definition in the cfg's place
    UnboundOverride { name: String },
    /// An occurrence the binding pass never saw of a name some module leaves undefined, whose
    /// global lookup could read another module's operator in its place
    UnseenUndefined { name: String },
    /// One occurrence the binding pass met twice, in places that give it different meanings
    Conflicting { name: String },
}

impl std::fmt::Display for ReferenceError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::LocalEscaped { name, module } => {
                write!(f, "unresolved reference to {name} in {module}")
            }
            Self::UnboundOverride { name } => write!(
                f,
                "a reference to {name}, which the cfg overrides, that the loader did not bind to its declaration"
            ),
            Self::UnseenUndefined { name } => write!(
                f,
                "a reference to {name}, a constant no cfg value reaches, that the loader did not bind to its declaration"
            ),
            Self::Conflicting { name } => write!(
                f,
                "an occurrence of {name} that two places of the loaded trees read differently"
            ),
        }
    }
}

/// The meaning of every name occurrence of the lowered trees, by its [`SiteId`]: the one
/// lookup the resolver, the level walker and the property splitter read
#[derive(Default)]
pub struct References {
    sites: HashMap<SiteId, SiteRef>,
    /// The names, by their unqualified spelling, the cfg binds, so that every occurrence must
    /// be one the binding pass saw
    required: HashSet<String>,
    /// The names, by their unqualified spelling, that some module declares a constant no cfg
    /// value reaches, so that every occurrence must be one the binding pass saw
    undefined: HashSet<String>,
    /// The root module's state variables, which an occurrence the binding pass did not settle
    /// reads before any definition
    vars: HashMap<String, VarId>,
}

impl References {
    /// The references of a program with these state variables, before the binding pass
    pub fn new(vars: HashMap<String, VarId>) -> Self {
        References {
            vars,
            ..Self::default()
        }
    }

    /// Require the resolver's lexical frames to supply the occurrence `name`
    pub fn require_local(&mut self, name: &Name, module: &str) -> Result<(), ReferenceError> {
        self.required.insert(unqualified(name).to_owned());
        self.record(
            name,
            SiteRef::LocalOnly(ReferenceError::LocalEscaped {
                name: name.to_string(),
                module: module.to_owned(),
            }),
        )
    }

    /// Require every occurrence of a name the cfg binds to be one the binding pass saw, so
    /// one in a tree it never saw refuses rather than read the written definition
    pub fn require_bound(&mut self, name: &str) {
        self.required.insert(unqualified(name).to_owned());
    }

    /// Whether all occurrences with this terminal name need an explicit binding
    pub fn requires_bound(&self, name: &str) -> bool {
        self.required.contains(unqualified(name))
    }

    /// Require every occurrence of `name`, which some module declares a constant no cfg value
    /// reaches, to be one the binding pass saw
    pub fn require_seen(&mut self, name: &str) {
        self.undefined.insert(unqualified(name).to_owned());
    }

    /// Whether some module leaves this terminal name undefined
    pub fn requires_seen(&self, name: &str) -> bool {
        self.undefined.contains(unqualified(name))
    }

    /// Record that the occurrence `name` reads a constant no cfg value reaches
    pub fn leave_undefined(&mut self, name: &Name) -> Result<(), ReferenceError> {
        self.record(name, SiteRef::Undefined)
    }

    /// Record that the occurrence `name`, of a spelling another module leaves undefined, reads
    /// its declaration as written
    pub fn read_as_written(&mut self, name: &Name) -> Result<(), ReferenceError> {
        self.record(name, SiteRef::Written)
    }

    /// Bind the occurrence `name`
    pub fn bind(&mut self, name: &Name, bound: SiteBinding) -> Result<(), ReferenceError> {
        self.record(name, SiteRef::Bound(bound))
    }

    /// Records what the occurrence `name` reads, refusing a second record that differs: a
    /// clone of a tree keeps its occurrences, so both places must read them alike
    fn record(&mut self, name: &Name, r: SiteRef) -> Result<(), ReferenceError> {
        match self.sites.get(&name.site()) {
            Some(was) if *was != r => Err(ReferenceError::Conflicting {
                name: name.to_string(),
            }),
            Some(_) => Ok(()),
            None => {
                self.sites.insert(name.site(), r);
                Ok(())
            }
        }
    }

    /// What the occurrence `name` of the lowered trees reads, beneath the lexical frames
    /// around it: the binding pass's record, else a state variable, else the refusal the
    /// binding pass recorded or, for a name the cfg binds, the refusal of an occurrence the
    /// pass never saw, else the declaration as written
    pub fn occurrence(&self, name: &Name) -> Result<Occurrence, ReferenceError> {
        self.find(name, Some(name.site()))
    }

    /// What the name `name`, which the loader made rather than any tree wrote, reads, as
    /// [`References::occurrence`] reads one the binding pass never saw
    pub fn made(&self, name: &str) -> Result<Occurrence, ReferenceError> {
        self.find(name, None)
    }

    fn find(&self, name: &str, site: Option<SiteId>) -> Result<Occurrence, ReferenceError> {
        let (local_only, seen) = match site.and_then(|s| self.sites.get(&s)) {
            Some(SiteRef::Bound(b)) => return Ok(Occurrence::Bound(*b)),
            Some(SiteRef::Undefined) => return Ok(Occurrence::Undefined),
            Some(SiteRef::LocalOnly(why)) => (Some(why), true),
            Some(SiteRef::Written) => (None, true),
            None => (None, false),
        };
        if let Some(&i) = self.vars.get(name) {
            return Ok(Occurrence::Variable(i));
        }
        if let Some(why) = local_only {
            return Err(why.clone());
        }
        if self.requires_bound(name) {
            return Err(ReferenceError::UnboundOverride {
                name: name.to_owned(),
            });
        }
        if !seen && self.requires_seen(name) {
            return Err(ReferenceError::UnseenUndefined {
                name: name.to_owned(),
            });
        }
        Ok(Occurrence::Global)
    }

    /// Whether an occurrence reads this exact binding
    pub fn reads(&self, source: crate::binding::Source) -> bool {
        self.sites
            .values()
            .any(|r| matches!(r, SiteRef::Bound(b) if b.rebound && b.source == source))
    }

    /// Whether `name` has the bare spelling of a root state variable (`opName.getVarLoc() >= 0`)
    pub fn is_root_var(&self, name: &str) -> bool {
        !name.contains('!') && self.vars.contains_key(name)
    }
}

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
    /// In two loaded modules that define it alike, inside different instances, or in two
    /// definitions that share its tree inside different instances, which one namespace cannot
    /// tell apart, so an ENABLED in it or reaching it is refused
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

/// The variables the instances' ENABLEDs prime apart (see [`Scope`]), and the operators that
/// read them so
#[derive(Debug, Default)]
pub struct FreshScopes {
    /// Each such variable's slot in an ENABLED's witness, past the state's variables
    pub slots: HashMap<String, u32>,
    /// Each global operator's [`DefScope`], by its id's index
    pub ops: Vec<DefScope>,
    /// The scope of each ENABLED, WF and SF a definition stated inside an instance holds, by
    /// the node's site; an ENABLED not listed is stated outside every instance
    at: HashMap<SiteId, DefScope>,
    /// The operator an operator `h` is read as under an ENABLED priming apart the variables
    /// `f` of those `h`'s scope holds: `h`'s copy that reads them as its own, or `h` itself
    /// where none of the operators it reaches reads one
    pub special: HashMap<(OpId, BTreeSet<String>), OpId>,
}

impl FreshScopes {
    /// Fresh scopes with the variables' slots, each operator's scope and the copies that
    /// read them apart, before any ENABLED is placed
    pub fn new(
        slots: HashMap<String, u32>,
        ops: Vec<DefScope>,
        special: HashMap<(OpId, BTreeSet<String>), OpId>,
    ) -> Self {
        FreshScopes {
            slots,
            ops,
            at: HashMap::new(),
            special,
        }
    }

    /// Places the ENABLED, WF or SF `a` in a definition stated in `scope`; one node two
    /// definitions state in different scopes, as a shared copy of a tree does, is refused
    /// wherever it primes apart
    pub fn place(&mut self, a: &Ast, scope: &DefScope) {
        let Ast::Temporal(_, _, site) = a else {
            return;
        };
        self.at
            .entry(site.id())
            .and_modify(|was| {
                if was != scope {
                    *was = DefScope::Ambiguous;
                }
            })
            .or_insert_with(|| scope.clone());
    }

    /// The scope of the definition that states the ENABLED, WF or SF `a`, where it is placed
    pub fn scope_at(&self, a: &Ast) -> Option<&DefScope> {
        match a {
            Ast::Temporal(_, _, site) => self.at.get(&site.id()),
            _ => None,
        }
    }

    /// Whether `a` is an ENABLED, or a WF or SF whose ENABLED it implies
    pub fn primes_apart(a: &Ast) -> bool {
        matches!(a, Ast::Temporal("ENABLED" | "WF" | "SF", _, _))
    }
}

#[derive(Clone)]
enum LocalEntry {
    /// A value: a bound name, a value parameter or `@`
    Val,
    /// An operator parameter
    OpParam,
    /// A LET definition with its parameter arities and whether TLC wraps its body in a
    /// `SubstInNode`
    LetDef { arities: Rc<[u32]>, wrapped: bool },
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
    names: Vec<(String, LocalEntry)>,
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
            .map(|idx| {
                Expr::with_reference(
                    ExprKind::Local(LocalSlot { depth: 0, idx }),
                    Reference::direct(),
                )
            })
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
            refused: None,
        }
    }

    /// A resolver of the code an ENABLED priming `fresh` apart reaches
    pub fn primed_apart(g: &'a Globals<'a>, fresh: Scope) -> Self {
        Resolver {
            fresh: Some(fresh),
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
        // the substitution is the instantiating module's, where no ENABLED primes apart; the
        // loader made its name
        let was = self.fresh.take();
        let sub = self.ident_read(name, Some(name), Origin::Written, 0, |r| r.made(name));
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
        self.with_frame(
            d.params
                .iter()
                .zip(&d.op_arity)
                .map(|(p, &a)| (p.clone(), param_entry(a)))
                .collect(),
            |c| c.expr(&d.body),
        )
    }

    /// A top-level expression, in no frame; a reference the binding pass refused refuses it
    pub fn top(&mut self, a: &Ast) -> Result<Expr, ReferenceError> {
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
        self.frames.push(Frame { names });
        let r = f(self);
        self.frames.pop();
        r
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
        read: impl FnOnce(&References) -> Result<Occurrence, ReferenceError>,
    ) -> Expr {
        let is_root_var = written.is_some_and(|w| self.g.references.is_root_var(w));
        let mark_var = |mut e: Expr| {
            if is_root_var {
                e.named_as_variable = true;
            }
            e
        };
        if let Some((slot, e)) = self.lookup(name) {
            return match e {
                LocalEntry::LetNative { refusal, .. } => mk(ExprKind::Unsupported(refusal)),
                LocalEntry::LetRefused(refusal) => mark_var(mk(ExprKind::Unsupported(refusal))),
                // an operator named without arguments is an OpArgNode, never an OpApplNode
                LocalEntry::OpParam => {
                    Expr::with_reference(ExprKind::Local(slot), Reference::direct())
                }
                LocalEntry::LetDef { arities, .. } if !arities.is_empty() => {
                    Expr::with_reference(ExprKind::Local(slot), Reference::direct())
                }
                LocalEntry::Val => mark_var(Expr::with_reference(
                    ExprKind::Local(slot),
                    Reference::direct(),
                )),
                LocalEntry::LetDef { wrapped, .. } => mark_var(Expr::with_reference(
                    ExprKind::Local(slot),
                    Reference {
                        entry: entry_for(wrapped, false, origin),
                        synthetic_args,
                    },
                )),
            };
        }
        if let Some(fresh) = self.fresh_var(name) {
            return fresh;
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

    /// An argument for a parameter of arity `arity`: an operator when it is positive
    fn arg(&mut self, a: &Ast, arity: u32) -> Expr {
        if arity == 0 {
            return self.expr(a);
        }
        match a {
            // a parameterized instance passes its own operator `n` as `LAMBDA a : n(x, a)`
            Ast::Lambda(ps, body)
                if let Ast::Apply(n, _) = &**body
                    && ps.iter().all(|p| {
                        p.strip_prefix(n.as_str())
                            .is_some_and(|p| p.starts_with("!/"))
                    })
                    && self.g.references.occurrence(n) == Ok(Occurrence::Undefined) =>
            {
                undefined(n)
            }
            Ast::Lambda(ps, body) => self.lambda(ps, body),
            Ast::Ident(n) => {
                if let Some((slot, e)) = self.lookup(n) {
                    if self.passes_undefined(n, &e) {
                        return undefined(n);
                    }
                    return match e {
                        LocalEntry::LetNative { refusal, .. } | LocalEntry::LetRefused(refusal) => {
                            mk(ExprKind::Unsupported(refusal))
                        }
                        _ => Expr::with_reference(ExprKind::Local(slot), Reference::direct()),
                    };
                }
                let body_expr = |body| {
                    mk(ExprKind::Lambda(Arc::new(Lambda {
                        params: arity,
                        literal_body: false,
                        body,
                    })))
                };
                let args = || {
                    (0..arity)
                        .map(|idx| {
                            Expr::with_reference(
                                ExprKind::Local(LocalSlot { depth: 0, idx }),
                                Reference::direct(),
                            )
                        })
                        .collect()
                };
                let found = match self.found(n) {
                    // an undefined operator fails where a callee applies it, not here
                    Ok(Occurrence::Undefined) => return undefined(n),
                    Ok(found) => found,
                    Err(refused) => return refused,
                };
                match self.target(n, found) {
                    Err(why) => return why,
                    Ok(Some(Target::Value(_))) => {
                        return unsupported(format!(
                            "the operator constant {n}, which the cfg gives a value"
                        ));
                    }
                    Ok(Some(Target::Operator(id))) => {
                        let here = match self.op_here(id, n) {
                            Ok(h) => h,
                            Err(refused) => return refused,
                        };
                        let rebound = matches!(found, Occurrence::Bound(b) if b.rebound);
                        if rebound && self.params_of(id).iter().all(|&a| a == 0) {
                            let call = Expr::with_reference(
                                ExprKind::Call(here, args()),
                                Reference {
                                    entry: entry_for(self.op_wrapped(id), true, n.origin()),
                                    synthetic_args: 0,
                                },
                            );
                            return body_expr(call);
                        }
                        return mk(ExprKind::OpRef(here));
                    }
                    Ok(Some(Target::Native(bi, k))) if k == arity as usize => {
                        return body_expr(mk(ExprKind::Builtin(bi, args())));
                    }
                    Ok(Some(Target::Table {
                        value, arity: k, ..
                    })) if k == arity as usize => {
                        return body_expr(mk(ExprKind::App(
                            Box::new(mk(ExprKind::Const(value))),
                            vec![mk(ExprKind::Tuple(args()))],
                        )));
                    }
                    _ => {}
                }
                unsupported(format!("the operator argument {n}"))
            }
            other => self.expr(other),
        }
    }

    fn lambda(&mut self, ps: &[String], body: &Ast) -> Expr {
        let literal_body = StartupLiteral::of(body).is_some();
        let body = self.with_frame(
            ps.iter().map(|p| (p.clone(), LocalEntry::Val)).collect(),
            |c| c.expr(body),
        );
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

    /// Where a cfg binding put a Java method that takes another number of arguments than
    /// `args`, the application TLC makes: the arguments evaluated in order as values, then
    /// the method handle's refusal
    fn java_mismatch(&mut self, name: &str, found: Occurrence, args: &[Ast]) -> Option<Expr> {
        let Occurrence::Bound(b) = found else {
            return None;
        };
        let java = b.java()?;
        let arity = java.operator().arity;
        if arity == args.len() {
            return None;
        }
        let Some(message) = java.arity_error(args.len()) else {
            return Some(unsupported(format!(
                "{name}, replaced by a Java method of {arity} arguments, applied to {}",
                args.len()
            )));
        };
        Some(self.fails_after(args, Arc::from(message.as_str())))
    }

    /// The arguments `args` evaluated in order as values, then the error `message`, as TLC
    /// applies a method or table value to the wrong number of arguments
    fn fails_after(&mut self, args: &[Ast], message: Arc<str>) -> Expr {
        let error = || mk(ExprKind::EvalError(message.clone()));
        if args.is_empty() {
            return error();
        }
        // every engine evaluates both sides of an equality before comparing, so the
        // arguments run, prints included, before the error whatever the comparison gives
        let values = args.iter().map(|a| self.expr(a)).collect();
        let evaluated = mk(ExprKind::Eq(
            Box::new(mk(ExprKind::Tuple(values))),
            Box::new(mk(ExprKind::Tuple(Vec::new()))),
        ));
        mk(ExprKind::If(
            Box::new(evaluated),
            Box::new(error()),
            Box::new(error()),
        ))
    }

    /// The cfg table `table`, held as the function `value` from argument tuples, applied to
    /// `args`: TLC's `OpRcdValue` reads the row of the arguments where they number its arity,
    /// and otherwise fails once they are evaluated, wherever its declaration takes another
    /// arity
    fn apply_table(&mut self, table: TableId, value: ConstId, arity: usize, args: &[Ast]) -> Expr {
        if args.len() == arity && arity > 0 {
            let tuple = mk(ExprKind::Tuple(self.all(args)));
            return mk(ExprKind::App(
                Box::new(mk(ExprKind::Const(value))),
                vec![tuple],
            ));
        }
        match self.g.table_arity_errors.get(&table) {
            Some(message) => self.fails_after(args, message.clone()),
            None => unsupported("a cfg table no engine holds"),
        }
    }

    /// Whether the occurrence `name`, which finds the local `e`, only passes on a constant no
    /// cfg value reaches, as a LET INSTANCE's substitution does
    fn passes_undefined(&self, name: &Name, e: &LocalEntry) -> bool {
        matches!(e, LocalEntry::LetDef { .. })
            && self.g.references.occurrence(name) == Ok(Occurrence::Undefined)
    }

    fn apply(&mut self, name: &Name, args: &[Ast]) -> Expr {
        let is_root_var = name
            .written()
            .is_some_and(|w| self.g.references.is_root_var(w));
        let mark_var = |mut e: Expr| {
            if is_root_var {
                e.named_as_variable = true;
            }
            e
        };
        if let Some((slot, e)) = self.lookup(name) {
            if self.passes_undefined(name, &e) {
                return mark_var(undefined(name));
            }
            match e {
                LocalEntry::LetNative {
                    bi,
                    arities,
                    refusal,
                } => {
                    if arities.len() == args.len() {
                        return mark_var(self.apply_native(bi, &arities, args));
                    }
                    return mark_var(mk(ExprKind::Unsupported(refusal)));
                }
                LocalEntry::LetRefused(refusal) => {
                    return mark_var(mk(ExprKind::Unsupported(refusal)));
                }
                LocalEntry::LetDef { arities, wrapped } => {
                    let args = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| self.arg(a, arities.get(i).copied().unwrap_or(0)))
                        .collect();
                    let reference = Reference {
                        entry: entry_for(wrapped, false, name.origin()),
                        synthetic_args: name.synthetic_args(),
                    };
                    return mark_var(Expr::with_reference(
                        ExprKind::CallLocal(slot, args),
                        reference,
                    ));
                }
                _ => {
                    let args = args.iter().map(|a| self.arg_guess(a)).collect();
                    let reference = Reference {
                        entry: Entry::Direct,
                        synthetic_args: name.synthetic_args(),
                    };
                    let applied = mark_var(Expr::with_reference(
                        ExprKind::CallLocal(slot, args),
                        reference,
                    ));
                    if matches!(e, LocalEntry::OpParam) {
                        self.g
                            .applied
                            .0
                            .borrow_mut()
                            .insert(applied.id(), Arc::from(name.as_str()));
                    }
                    return applied;
                }
            }
        }
        let found = match self.found(name) {
            Ok(Occurrence::Undefined) => {
                let mut out = mark_var(undefined(name));
                if !args.is_empty() {
                    let saved_hit = self.hit_replace.replace(false);
                    let saved_refused = self.refused.take();
                    let operands = args.iter().map(|a| self.arg_guess(a)).collect();
                    self.hit_replace.set(saved_hit);
                    self.refused = saved_refused;
                    out.level_body = Some(Box::new(mk(ExprKind::Tuple(operands))));
                }
                return out;
            }
            Ok(found) => found,
            Err(refused) => return refused,
        };
        let target = match self.target(name, found) {
            Ok(t) => t,
            Err(refused) => return refused,
        };
        if let Some(e) = self.java_mismatch(name, found, args) {
            return mark_var(e);
        }
        if let Some(Target::Value(c)) = target {
            // TLC's lookup finds a value, which replaces the whole application, including
            // arguments it never evaluates, while getLevelBound still walks those arguments
            let mut out = mark_var(mk(ExprKind::Const(c)));
            if !args.is_empty() {
                let saved_hit = self.hit_replace.replace(false);
                let saved_refused = self.refused.take();
                let operands = if let Some(&id) = self.g.ops.get(name.as_str())
                    && self.params_of(id).len() == args.len()
                {
                    args.iter()
                        .zip(self.params_of(id))
                        .map(|(a, &k)| self.arg(a, k))
                        .collect()
                } else {
                    args.iter().map(|a| self.arg_guess(a)).collect()
                };
                self.hit_replace.set(saved_hit);
                self.refused = saved_refused;
                out.level_body = Some(Box::new(mk(ExprKind::Tuple(operands))));
            }
            return out;
        }
        if let Some(Target::Table {
            table,
            value,
            arity,
        }) = target
        {
            return mark_var(self.apply_table(table, value, arity, args));
        }
        if let Some(Target::Native(bi, k)) = target {
            if k != args.len() {
                return mark_var(unsupported(format!(
                    "the native replacement of {name} expects {k} arguments"
                )));
            }
            return mark_var(mk(ExprKind::Builtin(bi, self.all(args))));
        }
        if let Some(Target::Operator(id)) = target {
            if let Some(&bi) = self.g.natives.get(&id)
                && self.params_of(id).len() == args.len()
            {
                return mark_var(self.apply_native(bi, self.params_of(id), args));
            }
            let here = match self.op_here(id, name) {
                Ok(h) => h,
                Err(refused) => return refused,
            };
            let arities = self.params_of(id);
            if arities.len() != args.len() {
                return mark_var(unsupported(format!(
                    "{name}, which takes {} arguments, applied to {}",
                    arities.len(),
                    args.len()
                )));
            }
            let args = args
                .iter()
                .zip(arities)
                .map(|(a, &k)| self.arg(a, k))
                .collect();
            let rebound = matches!(found, Occurrence::Bound(b) if b.rebound);
            let reference = Reference {
                entry: entry_for(self.op_wrapped(id), rebound, name.origin()),
                synthetic_args: name.synthetic_args(),
            };
            return mark_var(Expr::with_reference(ExprKind::Call(here, args), reference));
        }
        if name == warpspec_syntax::lower::DECIMAL {
            return unsupported("a decimal number");
        }
        if args.len() == 2
            && let Some(e) = self.bin_op(unqualified(name), &args[0], &args[1])
        {
            return e;
        }
        mark_var(unsupported(format!(
            "the operator {name}, which no loaded definition defines"
        )))
    }

    /// An argument of an operator parameter, whose own parameters' arities are not known: an
    /// operator when it names one or is a LAMBDA
    fn arg_guess(&mut self, a: &Ast) -> Expr {
        match a {
            Ast::Lambda(ps, body) => self.lambda(ps, body),
            Ast::Ident(n) => {
                match self.lookup(n) {
                    Some((_, e)) if self.passes_undefined(n, &e) => return undefined(n),
                    Some((slot, LocalEntry::OpParam)) => {
                        return Expr::with_reference(ExprKind::Local(slot), Reference::direct());
                    }
                    Some((slot, LocalEntry::LetDef { arities, .. })) if !arities.is_empty() => {
                        return Expr::with_reference(ExprKind::Local(slot), Reference::direct());
                    }
                    Some((
                        _,
                        LocalEntry::LetNative { refusal, .. } | LocalEntry::LetRefused(refusal),
                    )) => {
                        return mk(ExprKind::Unsupported(refusal));
                    }
                    _ => {}
                }
                if self.lookup(n).is_none() {
                    let found = match self.found(n) {
                        Ok(found) => found,
                        Err(refused) => return refused,
                    };
                    match self.target(n, found) {
                        Ok(Some(Target::Operator(id))) if !self.params_of(id).is_empty() => {
                            return self.arg(a, self.params_of(id).len() as u32);
                        }
                        Ok(Some(Target::Native(_, k))) if k > 0 => return self.arg(a, k as u32),
                        Ok(Some(Target::Table { arity, .. })) if arity > 0 => {
                            return self.arg(a, arity as u32);
                        }
                        Ok(Some(Target::Value(_))) => match self.global(n) {
                            Ok(Some(Target::Operator(id))) if !self.params_of(id).is_empty() => {
                                return self.arg(a, self.params_of(id).len() as u32);
                            }
                            Ok(Some(Target::Native(_, k))) if k > 0 => {
                                return self.arg(a, k as u32);
                            }
                            _ => {}
                        },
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
                names: b
                    .names
                    .iter()
                    .map(|x| (x.clone(), LocalEntry::Val))
                    .collect(),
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
        let scope = self.g.fresh.scope_at(a);
        if self.fresh.is_some() {
            return unsupported(
                "an ENABLED, WF or SF inside one that primes an instance's variables apart",
            );
        }
        match scope {
            None | Some(DefScope::Outside) => self.plain(a),
            Some(DefScope::Ambiguous) => unsupported(
                "an ENABLED, WF or SF stated alike inside different instances, which one \
                 namespace cannot tell apart",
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
                Some((slot, _)) => Expr::with_reference(ExprKind::Local(slot), Reference::direct()),
                None => unsupported("@ outside an EXCEPT"),
            },
            Ast::Label(x) => mk(ExprKind::Label(self.b(x))),
            Ast::Prime(x) => match &**x {
                Ast::Ident(n)
                    if self.lookup(n).is_none()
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
        let mut names: Vec<(String, LocalEntry)> = Vec::with_capacity(defs.len());
        let mut overrides: Vec<Option<Expr>> = Vec::with_capacity(defs.len());
        for d in defs {
            let arities: Rc<[u32]> = d.op_arity.iter().map(|&a| a as u32).collect();
            let wrapped = d.is_wrapped();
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
                    (LocalEntry::LetRefused(why), Some(Expr::bool(false)))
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
                    (LocalEntry::LetRefused(why), Some(Expr::bool(false)))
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
                                    LocalEntry::LetNative {
                                        bi: BuiltinId::Java(op),
                                        arities,
                                        refusal: why,
                                    },
                                    // every reference is inlined or refused by LocalEntry::LetNative
                                    Some(Expr::bool(false)),
                                )
                            } else {
                                // every reference is refused by LocalEntry::LetRefused so unused
                                // LET INSTANCE bindings do not trip startup reachability
                                (LocalEntry::LetRefused(why), Some(Expr::bool(false)))
                            }
                        }
                        Some(body) => (LocalEntry::LetDef { arities, wrapped }, Some(body)),
                        None => (LocalEntry::LetDef { arities, wrapped }, None),
                    }
                }
                _ => (LocalEntry::LetDef { arities, wrapped }, None),
            };
            names.push((d.name.clone(), entry));
            overrides.push(override_body);
        }
        self.frames.push(Frame { names });
        let group: Vec<LetDef> = defs
            .iter()
            .zip(overrides)
            .map(|(d, override_body)| {
                let let_private = matches!(
                    d.instance,
                    InstanceRole::Substitution
                        | InstanceRole::LetPrivate
                        | InstanceRole::LetPrivateSubstituted
                        | InstanceRole::LetPrivateLevelOnly
                );
                let level_only = matches!(
                    d.instance,
                    InstanceRole::LetLevelOnly | InstanceRole::LetPrivateLevelOnly
                );
                let hir_instance = match d.instance {
                    InstanceRole::LetPrivate
                    | InstanceRole::LetLevelOnly
                    | InstanceRole::LetPrivateLevelOnly => InstanceRole::Plain,
                    InstanceRole::LetPrivateSubstituted => InstanceRole::SubstitutedCopy,
                    other => other,
                };
                let params: Vec<u32> = d.op_arity.iter().map(|&a| a as u32).collect();
                let had_override = override_body.is_some();
                let (mut body, def_replaced) = if level_only {
                    (Expr::bool(false), false)
                } else {
                    let prev = self.hit_replace.replace(false);
                    let body = override_body.unwrap_or_else(|| self.body(d));
                    let def_replaced = self.hit_replace.get();
                    self.hit_replace.set(prev || def_replaced);
                    (body, def_replaced)
                };
                body.let_private = let_private;
                if level_only || (!let_private && had_override) {
                    let saved_hit = self.hit_replace.replace(false);
                    let saved_refused = self.refused.take();
                    let lvl = self.body(d);
                    self.hit_replace.set(saved_hit);
                    self.refused = saved_refused;
                    body.level_body = Some(Box::new(lvl));
                }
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
                    instance: hir_instance,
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

/// How many operands SANY gives the outer operator the definition `d` is written with, or none
/// where its body is no operator application: a LET, a labeled expression, or a body an INSTANCE
/// substitutes in. TLC sizes a SYMMETRY by these (`Tool.getSymmetryPerms`), casting the body to an
/// application. A cfg value replaces a whole application, so only the source tells `P(1)` from
/// `P` after resolution
pub fn written_operands(d: &Def) -> Option<usize> {
    if d.instance == InstanceRole::SubstitutedCopy {
        return None;
    }
    Some(match &d.body {
        Ast::Let(..) | Ast::LetInstance(..) | Ast::Label(_) | Ast::Lambda(..) => return None,
        Ast::Num(_) | Ast::Str(_) => return None,
        Ast::Ident(_) | Ast::Bool(_) | Ast::At => 0,
        Ast::Apply(_, xs)
        | Ast::Intrinsic(_, xs)
        | Ast::SetEnum(xs)
        | Ast::Tuple(xs)
        | Ast::Product(xs)
        | Ast::And(xs)
        | Ast::Or(xs)
        | Ast::Temporal(_, xs, _) => xs.len(),
        Ast::Record(fields) | Ast::RecordSet(fields) => fields.len(),
        Ast::Prime(_) | Ast::Unchanged(_) | Ast::Not(_) | Ast::Neg(_) | Ast::Prefix(..) => 1,
        // a bound is no operand of the constructor or quantifier it binds for
        Ast::Quant(..)
        | Ast::Choose(..)
        | Ast::SetFilter(..)
        | Ast::SetMap(..)
        | Ast::FuncCons(..) => 1,
        // an application's operands are the function and its argument, a field's the record
        // and the name
        Ast::Bin(..) | Ast::FuncSet(..) | Ast::App(..) | Ast::Field(..) | Ast::BoxAction(..) => 2,
        Ast::If(..) => 3,
        Ast::Case(arms, other) => arms.len() + usize::from(other.is_some()),
        Ast::Except(_, updates) => 1 + updates.len(),
    })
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
    use std::collections::{BTreeSet, HashMap, HashSet};
    use std::rc::Rc;
    use std::sync::Arc;

    use warpspec_syntax::lower::{Ast, Def, Name, children, parse_module};

    use super::{
        AppliedParameters, DefScope, FreshScopes, Globals, Occurrence, ReferenceError, References,
        Resolver, SiteBinding, Target,
    };
    use crate::binding::Meaning;
    use crate::hir::{ConstId, ExprKind, Literal, LocalSlot, NameTable, OpId, VarId};
    use crate::order::Interner;

    /// Only the source of an application keeps the operand a cfg value discards
    #[test]
    fn written_operands_are_those_of_the_outer_operator() {
        let m = parse_module(
            "M",
            "---- MODULE M ----\nEXTENDS Integers\nP(v) == {}\nQ == {}\nA == P(1)\nB == Q\nC == {1, 2}\n\
             D == Q \\cup Q\nE == IF TRUE THEN Q ELSE Q\nF == CASE TRUE -> Q [] OTHER -> Q\n\
             G == {v \\in Q : TRUE}\nH == {v + w : v \\in Q, w \\in Q}\nI == [f |-> Q].f\n\
             J == LET z == 1 IN P(z)\nK == l :: Q\n====\n",
        )
        .expect("a module");
        let written: Vec<_> = m
            .defs
            .iter()
            .map(|d| (d.name.as_str(), super::written_operands(d)))
            .collect();
        assert_eq!(
            written,
            [
                ("P", Some(0)),
                ("Q", Some(0)),
                ("A", Some(1)),
                ("B", Some(0)),
                ("C", Some(2)),
                ("D", Some(2)),
                ("E", Some(3)),
                ("F", Some(2)),
                ("G", Some(1)),
                ("H", Some(1)),
                ("I", Some(2)),
                ("J", None),
                ("K", None),
            ]
        );
    }

    /// Every occurrence of `name` in `a`
    fn occurrences<'a>(a: &'a Ast, name: &str, out: &mut Vec<&'a Name>) {
        if let Ast::Ident(n) | Ast::Apply(n, _) = a
            && n == name
        {
            out.push(n);
        }
        for c in children(a) {
            occurrences(c, name, out);
        }
    }

    /// Records every occurrence of `name` in `a` as the binding pass would
    fn bind_all(a: &Ast, refs: &mut References, name: &str, b: SiteBinding) {
        let mut found = Vec::new();
        occurrences(a, name, &mut found);
        for n in found {
            refs.bind(n, b).expect("one binding per occurrence");
        }
    }

    /// What a cfg value on a declaration makes an occurrence read
    fn valued(c: ConstId) -> SiteBinding {
        SiteBinding {
            meaning: Meaning::Absent,
            source: crate::binding::Source::Nothing,
            target: Target::Value(c),
            rebound: false,
        }
    }

    fn defined(module: &str, text: &str, name: &str) -> Arc<Def> {
        parse_module(module, text)
            .expect("the module parses")
            .defs
            .iter()
            .find(|d| d.name == name)
            .unwrap_or_else(|| panic!("{name} is defined"))
            .clone()
    }

    /// The namespace beside the references a test resolves against
    #[derive(Default)]
    struct Namespace {
        library: HashSet<String>,
        tables: HashMap<crate::binding::TableId, Arc<str>>,
        cfg_overrides: HashSet<(Option<String>, String)>,
        ops: HashMap<String, OpId>,
        op_params: Vec<Vec<u32>>,
        op_wrapped: Vec<bool>,
        ambiguous: HashMap<String, String>,
        natives: HashMap<OpId, crate::hir::BuiltinId>,
        skipped: HashSet<String>,
        interner: Interner,
        names: NameTable,
        fresh: FreshScopes,
        applied: AppliedParameters,
    }

    impl Namespace {
        fn globals<'a>(&'a self, references: &'a References) -> Globals<'a> {
            Globals {
                references,
                library: &self.library,
                table_arity_errors: &self.tables,
                cfg_overrides: &self.cfg_overrides,
                ops: &self.ops,
                op_params: &self.op_params,
                op_wrapped: &self.op_wrapped,
                ambiguous: &self.ambiguous,
                natives: &self.natives,
                skipped: &self.skipped,
                interner: &self.interner,
                names: &self.names,
                fresh: &self.fresh,
                applied: &self.applied,
            }
        }
    }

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
        let def = |name: &str| defined("M", SPEC, name);
        let (f_def, g_def) = (def("F"), def("G"));
        let mut refs = References::new(HashMap::from([("x".to_string(), VarId::from_index(0))]));
        bind_all(&g_def.body, &mut refs, "C", valued(ConstId::from_index(0)));
        let ns = Namespace {
            ops: HashMap::from([
                ("F".to_string(), OpId::from_index(0)),
                ("G".to_string(), OpId::from_index(1)),
            ]),
            op_params: vec![vec![0], vec![]],
            op_wrapped: vec![false, false],
            ..Namespace::default()
        };
        let g = ns.globals(&refs);

        let f = Resolver::new(&g).def(&f_def).expect("F resolves");
        let ExprKind::Eq(a, s) = &f.kind else {
            panic!("F is an equality: {f:?}");
        };
        assert!(
            matches!(a.kind, ExprKind::Local(LocalSlot { depth: 0, idx: 0 })),
            "{a:?}"
        );
        assert!(
            matches!(&s.kind, ExprKind::Lit(Literal::Str(s)) if *s == ns.names.name(&ns.interner, "s")),
            "{s:?}"
        );

        let body = Resolver::new(&g).def(&g_def).expect("G resolves");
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

    const USES: &str = "---- MODULE M ----
CONSTANT N
Written == 1
Other == 2
Uses == Written + N
====
";

    /// A tree the binding pass never saw refuses the definition at the first name the cfg
    /// changes rather than reading its written definition or value, even where the global
    /// lookup reaches the bound target, while a binder of the same name inside such a tree
    /// still reads its own
    #[test]
    fn unbound_occurrences_of_overridden_names_refuse() {
        let (uses, unseen) = (defined("M", USES, "Uses"), defined("M", USES, "Uses"));
        let mut refs = References::default();
        // the cfg's `Written <- Other` and a value of `N`
        bind_all(
            &uses.body,
            &mut refs,
            "Written",
            SiteBinding {
                meaning: Meaning::Absent,
                source: crate::binding::Source::Nothing,
                target: Target::Operator(OpId::from_index(1)),
                rebound: true,
            },
        );
        bind_all(&uses.body, &mut refs, "N", valued(ConstId::from_index(0)));
        refs.require_bound("Written");
        refs.require_bound("N");
        let ns = Namespace {
            ops: HashMap::from([
                ("Written".to_string(), OpId::from_index(0)),
                ("Other".to_string(), OpId::from_index(1)),
                ("Uses".to_string(), OpId::from_index(2)),
            ]),
            op_params: vec![vec![], vec![], vec![]],
            op_wrapped: vec![false, false, false],
            ..Namespace::default()
        };
        let g = ns.globals(&refs);

        // the bound tree reads the replacement
        let bound = Resolver::new(&g)
            .def(&uses)
            .expect("the bound tree resolves");
        let ExprKind::Builtin(_, args) = &bound.kind else {
            panic!("Uses adds: {bound:?}");
        };
        assert!(
            matches!(args[0].kind, ExprKind::Call(id, _) if id == OpId::from_index(1)),
            "{args:?}"
        );
        assert!(
            matches!(args[1].kind, ExprKind::Const(c) if c == ConstId::from_index(0)),
            "{args:?}"
        );

        // a tree parsed apart holds occurrences of its own, which the binding pass never saw
        assert_eq!(
            Resolver::new(&g).def(&unseen).map(|_| ()),
            Err(ReferenceError::UnboundOverride {
                name: "Written".to_string()
            })
        );
        // its N refuses too, though the global lookup reaches the bound value: only the
        // binding pass decides what an occurrence of a name the cfg changes reads
        let mut ns_unseen = Vec::new();
        occurrences(&unseen.body, "N", &mut ns_unseen);
        assert_eq!(
            refs.occurrence(ns_unseen[0]),
            Err(ReferenceError::UnboundOverride {
                name: "N".to_string()
            })
        );

        // a binder of the overridden name, in a tree the binding pass never saw, is lexical
        let mut lexical = References::default();
        lexical.require_bound("N");
        let shadow = defined(
            "M",
            "---- MODULE M ----\nCONSTANT N\nShadow == \\E N \\in {1} : N = 1\n====\n",
            "Shadow",
        );
        let shadowed = Resolver::new(&ns.globals(&lexical))
            .def(&shadow)
            .expect("the binder supplies N");
        assert!(
            !format!("{shadowed:?}").contains("Unsupported"),
            "{shadowed:?}"
        );
    }

    /// An occurrence the binding pass bound reads its binding though the root declares a
    /// variable of the same name, as SANY's scope of the module that wrote it selects the
    /// bound declaration, primed or not; an occurrence it left alone reads the variable
    #[test]
    fn a_bound_site_reads_its_binding_before_a_variable_of_its_name() {
        let def = defined(
            "M",
            "---- MODULE M ----\nCONSTANT N\nUses == <<N, N', N>>\n====\n",
            "Uses",
        );
        let Ast::Tuple(items) = &def.body else {
            panic!("Uses is a tuple: {:?}", def.body);
        };
        let Ast::Prime(primed) = &items[1] else {
            panic!("the second item is primed: {:?}", items[1]);
        };
        let (Ast::Ident(first), Ast::Ident(second), Ast::Ident(third)) =
            (&items[0], &**primed, &items[2])
        else {
            panic!("bare names: {items:?}");
        };
        let value = valued(ConstId::from_index(0));
        let var = VarId::from_index(0);
        let mut refs = References::new(HashMap::from([("N".to_string(), var)]));
        refs.bind(first, value).expect("one binding");
        refs.bind(second, value).expect("one binding");
        assert_eq!(refs.occurrence(first), Ok(Occurrence::Bound(value)));
        assert_eq!(refs.occurrence(second), Ok(Occurrence::Bound(value)));
        assert_eq!(refs.occurrence(third), Ok(Occurrence::Variable(var)));

        let ns = Namespace::default();
        let e = Resolver::new(&ns.globals(&refs))
            .def(&def)
            .expect("Uses resolves");
        let ExprKind::Tuple(items) = &e.kind else {
            panic!("Uses resolves to a tuple: {e:?}");
        };
        let c = ConstId::from_index(0);
        assert!(
            matches!(items[0].kind, ExprKind::Const(k) if k == c),
            "{items:?}"
        );
        assert!(
            matches!(&items[1].kind, ExprKind::Prime(x) if matches!(x.kind, ExprKind::Const(k) if k == c)),
            "{items:?}"
        );
        assert!(
            matches!(items[2].kind, ExprKind::Var(v) if v == var),
            "{items:?}"
        );
    }

    /// Whichever comes first, binding a site or requiring its name, only the bound site reads
    /// its target: another occurrence of the name, or a qualified one ending in it, refuses,
    /// and a name the cfg leaves alone takes the global lookup
    #[test]
    fn a_site_lookup_refuses_every_unbound_occurrence_of_a_required_name() {
        let value = valued(ConstId::from_index(0));
        let (bound, copy) = (Name::new("N"), Name::new("N"));
        let (qualified, other) = (Name::new("I!N"), Name::new("Other"));
        let unbound = |name: &str| {
            Err(ReferenceError::UnboundOverride {
                name: name.to_owned(),
            })
        };
        for bind_first in [true, false] {
            let mut refs = References::default();
            if bind_first {
                refs.bind(&bound, value).expect("one binding");
                refs.require_bound("N");
            } else {
                refs.require_bound("N");
                refs.bind(&bound, value).expect("one binding");
            }
            assert_eq!(refs.occurrence(&bound), Ok(Occurrence::Bound(value)));
            assert_eq!(refs.occurrence(&copy), unbound("N"));
            assert_eq!(refs.occurrence(&qualified), unbound("I!N"));
            assert_eq!(refs.occurrence(&other), Ok(Occurrence::Global));
            // a name the loader made reads as an occurrence the pass never saw
            assert_eq!(refs.made("N"), unbound("N"));
            // a symbol's instance path ends at its first `!` past an identifier
            refs.require_bound("!!");
            let (symbol, named) = (Name::new("!!"), Name::new("I!!!"));
            assert_eq!(refs.occurrence(&symbol), unbound("!!"));
            assert_eq!(refs.occurrence(&named), unbound("I!!!"));
            assert_eq!(refs.occurrence(&other), Ok(Occurrence::Global));
        }
    }

    /// A constant one module leaves undefined is no other module's: its own occurrence reads as
    /// undefined, another module's recorded one as written, and one no pass saw refuses
    #[test]
    fn an_undefined_constant_belongs_to_the_occurrences_that_read_it() {
        let [own, other, unseen] = std::array::from_fn(|_| Name::new("Cardinality"));
        let mut refs = References::default();
        refs.require_seen("Cardinality");
        refs.leave_undefined(&own).expect("one record");
        refs.read_as_written(&other).expect("one record");
        assert_eq!(refs.occurrence(&own), Ok(Occurrence::Undefined));
        assert_eq!(refs.occurrence(&other), Ok(Occurrence::Global));
        assert_eq!(
            refs.occurrence(&unseen),
            Err(ReferenceError::UnseenUndefined {
                name: "Cardinality".to_owned(),
            })
        );
        assert_eq!(
            refs.read_as_written(&own),
            Err(ReferenceError::Conflicting {
                name: "Cardinality".to_owned(),
            })
        );
    }

    /// A clone of a lowered tree keeps its occurrences: every name in the copy reads what the
    /// binding pass recorded for the original, its ENABLED keeps its placed scope, and the
    /// copy resolves as the original does; a second record that differs is refused
    #[test]
    fn a_cloned_tree_keeps_its_occurrence_bindings_and_fresh_scopes() {
        let text = "---- MODULE M ----
CONSTANT N
VARIABLE x
Uses == N /\\ ENABLED (x' = N)
====
";
        let module = parse_module("M", text).expect("the module parses");
        let original = module
            .defs
            .iter()
            .find(|d| d.name == "Uses")
            .expect("Uses is defined")
            .clone();
        let value = valued(ConstId::from_index(0));
        let var = VarId::from_index(0);
        let mut refs = References::new(HashMap::from([("x".to_string(), var)]));
        bind_all(&original.body, &mut refs, "N", value);
        refs.require_bound("N");
        let scope = DefScope::Inside(Rc::new(BTreeSet::from(["x".to_string()])));
        let mut fresh = FreshScopes::new(HashMap::new(), Vec::new(), HashMap::new());
        let enabled = |a: &Ast| -> Ast {
            let Ast::And(xs) = a else {
                panic!("Uses is a conjunction: {a:?}");
            };
            xs[1].clone()
        };
        fresh.place(&enabled(&original.body), &DefScope::Outside);

        // a deep copy of the module and of the definition, as the loader's copies make
        let cloned_module = module.clone();
        let copy = Def {
            name: original.name.clone(),
            params: original.params.clone(),
            op_arity: original.op_arity.clone(),
            body: original.body.clone(),
            in_recursive: original.in_recursive,
            instance: original.instance,
            origin: original.origin.clone(),
        };
        let module_copy = cloned_module
            .defs
            .iter()
            .find(|d| d.name == "Uses")
            .expect("the cloned module defines Uses");
        for body in [&copy.body, &module_copy.body] {
            let (mut was, mut now) = (Vec::new(), Vec::new());
            occurrences(&original.body, "N", &mut was);
            occurrences(body, "N", &mut now);
            assert_eq!(now.len(), 2);
            for (a, b) in was.iter().zip(&now) {
                assert_eq!(a.site(), b.site());
                assert_eq!(refs.occurrence(b), Ok(Occurrence::Bound(value)));
            }
            assert_eq!(
                fresh.scope_at(&enabled(body)),
                Some(&DefScope::Outside),
                "the copy's ENABLED keeps its placed scope"
            );
        }

        let ns = Namespace {
            fresh,
            ..Namespace::default()
        };
        // both read `N` as its value and prime `x` in the ENABLED as the variable
        for d in [&copy, &*original] {
            let e = Resolver::new(&ns.globals(&refs))
                .def(d)
                .expect("the tree resolves");
            let c = ConstId::from_index(0);
            let ExprKind::And(xs) = &e.kind else {
                panic!("a conjunction: {e:?}");
            };
            let [n, ExprKind::Enabled(inner)] = [&xs[0].kind, &xs[1].kind] else {
                panic!("N and an ENABLED: {e:?}");
            };
            assert!(matches!(n, ExprKind::Const(k) if *k == c), "{e:?}");
            assert!(
                matches!(&inner.kind, ExprKind::Eq(l, r)
                    if matches!(l.kind, ExprKind::Primed(v) if v == var)
                        && matches!(r.kind, ExprKind::Const(k) if k == c)),
                "{e:?}"
            );
        }

        // the copy is the same occurrence, so a binding that differs from the original's is
        // refused rather than replacing it
        let mut copied = Vec::new();
        occurrences(&copy.body, "N", &mut copied);
        assert_eq!(
            refs.bind(copied[0], valued(ConstId::from_index(1))),
            Err(ReferenceError::Conflicting {
                name: "N".to_string()
            })
        );
        // and one ENABLED placed in two scopes primes apart nowhere
        let mut fresh = FreshScopes::new(HashMap::new(), Vec::new(), HashMap::new());
        fresh.place(&enabled(&original.body), &DefScope::Outside);
        fresh.place(&enabled(&copy.body), &scope);
        assert_eq!(
            fresh.scope_at(&enabled(&original.body)),
            Some(&DefScope::Ambiguous)
        );
    }

    #[test]
    fn resolved_references_record_entry_and_synthetic_args() {
        use crate::hir::{Entry, Reference};
        use warpspec_syntax::lower::{InstanceRole, Origin};

        let mut refs = References::default();
        let written_wrapped = Name::synthetic("Wrapped", Origin::Written);
        let internal_wrapped = Name::synthetic("Wrapped", Origin::Internal);
        let rebound_internal = Name::synthetic("Wrapped", Origin::Internal);
        let synthetic_arg_name =
            Name::synthetic("WrappedArg", Origin::Written).add_synthetic_args(1);
        let written_plain = Name::synthetic("Plain", Origin::Written);
        let let_written = Name::synthetic("LWrapped", Origin::Written);
        let let_internal = Name::synthetic("LWrapped", Origin::Internal);
        let let_plain = Name::synthetic("LPlain", Origin::Written);

        refs.bind(
            &rebound_internal,
            SiteBinding {
                meaning: Meaning::Absent,
                source: crate::binding::Source::Nothing,
                target: Target::Operator(OpId::from_index(0)),
                rebound: true,
            },
        )
        .expect("bind rebound_internal");

        let let_defs = vec![
            Arc::new(Def {
                name: "LWrapped".to_string(),
                params: Vec::new(),
                op_arity: Vec::new(),
                body: Ast::Num(1),
                in_recursive: false,
                origin: None,
                instance: InstanceRole::SubstitutedCopy,
            }),
            Arc::new(Def {
                name: "LPlain".to_string(),
                params: Vec::new(),
                op_arity: Vec::new(),
                body: Ast::Num(2),
                in_recursive: false,
                origin: None,
                instance: InstanceRole::Plain,
            }),
        ];
        let body = Ast::Let(
            let_defs,
            Box::new(Ast::Tuple(vec![
                Ast::Ident(written_wrapped),
                Ast::Ident(internal_wrapped),
                Ast::Ident(rebound_internal),
                Ast::Apply(synthetic_arg_name, vec![Ast::Num(7)]),
                Ast::Ident(written_plain),
                Ast::Ident(let_written),
                Ast::Ident(let_internal),
                Ast::Ident(let_plain),
            ])),
        );
        let def = Def {
            name: "EntryCheck".to_string(),
            params: Vec::new(),
            op_arity: Vec::new(),
            body,
            in_recursive: false,
            origin: None,
            instance: InstanceRole::Plain,
        };
        let ns = Namespace {
            ops: HashMap::from([
                ("Wrapped".to_string(), OpId::from_index(0)),
                ("Plain".to_string(), OpId::from_index(1)),
                ("WrappedArg".to_string(), OpId::from_index(2)),
                ("EntryCheck".to_string(), OpId::from_index(3)),
            ]),
            op_params: vec![vec![], vec![], vec![0], vec![]],
            op_wrapped: vec![true, false, true, false],
            ..Namespace::default()
        };
        let e = Resolver::new(&ns.globals(&refs))
            .def(&def)
            .expect("EntryCheck resolves");
        let ExprKind::Let(_, inner) = &e.kind else {
            panic!("expected LET: {e:?}");
        };
        let ExprKind::Tuple(items) = &inner.kind else {
            panic!("expected tuple: {inner:?}");
        };
        assert_eq!(items.len(), 8);
        assert_eq!(
            items[0].reference(),
            Some(Reference {
                entry: Entry::Substituted,
                synthetic_args: 0,
            })
        );
        assert_eq!(
            items[1].reference(),
            Some(Reference {
                entry: Entry::Direct,
                synthetic_args: 0,
            })
        );
        assert_eq!(
            items[2].reference(),
            Some(Reference {
                entry: Entry::Substituted,
                synthetic_args: 0,
            })
        );
        assert_eq!(
            items[3].reference(),
            Some(Reference {
                entry: Entry::Substituted,
                synthetic_args: 1,
            })
        );
        assert_eq!(
            items[4].reference(),
            Some(Reference {
                entry: Entry::Direct,
                synthetic_args: 0,
            })
        );
        assert_eq!(
            items[5].reference(),
            Some(Reference {
                entry: Entry::Substituted,
                synthetic_args: 0,
            })
        );
        assert_eq!(
            items[6].reference(),
            Some(Reference {
                entry: Entry::Direct,
                synthetic_args: 0,
            })
        );
        assert_eq!(
            items[7].reference(),
            Some(Reference {
                entry: Entry::Direct,
                synthetic_args: 0,
            })
        );
    }
}
