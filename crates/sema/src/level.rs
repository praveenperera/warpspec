//! The level of a TLA+ expression, by one set of rules for every engine
//!
//! TLC asks two different questions about a formula's level, and each engine must ask the
//! one TLC asks where TLC asks it ([`LevelSemantics`]):
//!
//! - SANY's level of a syntax node (`SemanticNode.getLevel`), which TLC reads to split the
//!   SPECIFICATION and for `TLCCache`: a LET is the level of its body, and an operator's
//!   argument counts only where the operator's body uses it.
//! - TLC's bound on the level (`SymbolNodeValueLookupProvider.getLevelBound`), which decides
//!   what TLC evaluates once at startup, how `SpecProcessor.processConfigProps` sorts a
//!   PROPERTY's conjuncts and what `Liveness.astToLive` folds to a constant: every LET
//!   definition and every argument counts, a parameter bound in the context counts as its
//!   argument, and `ENABLED`, the action forms and the temporal operators are a fixed level
//!   whatever their operands.
//!
//! The rules live in [`LevelWalk`], once, over [`Form`]: what a node is to them. Each engine
//! only answers what a node is in its own representation ([`LevelHost`]); the lowered syntax
//! tree has one shared walker ([`AstHost`]), which asks its engine only what a name stands
//! for in its scope ([`AstLevelContext`]).

use std::collections::HashMap;
use std::hash::Hash;
use std::marker::PhantomData;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use warpspec_syntax::lower::{Ast, Def, Name};

pub use warpspec_syntax::resolved::Level;

/// Which of TLC's two level questions a walk answers
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LevelSemantics {
    /// SANY's level of a syntax node (`SemanticNode.getLevel`): a LET is its body, a called
    /// operator's parameters stand for the call's arguments, so an argument the body never
    /// reads adds nothing, and `ENABLED`, `[A]_v`, `<<A>>_v`, a prime, `UNCHANGED` and
    /// `\cdot` take the most of their own level and their operands'. A formal parameter of
    /// the scope the walk starts in is a constant, whatever argument a run binds it to
    SanyLexical,
    /// TLC's bound on the level (`getLevelBound`): every LET definition counts, used or not,
    /// and every argument of a call, while the called body reads its parameters as
    /// constants; a parameter the context binds to an argument counts as that argument
    /// (`LazyValue`); `ENABLED` is a state level, the action forms an action level and the
    /// temporal forms a temporal level, without reading their operands; an operator TLC
    /// implements in Java counts at least its declared `minLevel` ([`java_min_level`]),
    /// where SANY reads the operator's TLA+ definition ([`JavaOp`])
    TlcBound,
}

/// How many definitions, arguments and bindings deep a level walk, or the translation of a
/// PROPERTY into TLC's liveness checks, unfolds names before it gives up, shared by every
/// engine so none gives up where another does not
pub const MAX_UNFOLD_DEPTH: u32 = 256;

/// How many definitions deep the split of the SPECIFICATION or a PROPERTY into the parts TLC
/// checks follows names before it refuses: TLC overflows its own stack on a recursive
/// definition there
pub const MAX_SPLIT_DEPTH: u32 = 64;

/// The least level TLC gives the operator it implements in Java under `name`, its
/// `@TLAPlusOperator(minLevel = ...)`, where that is above constant: such an operator reads
/// the checker's state or the world, so TLC evaluates a definition calling it at each use
/// rather than once at startup. The caller makes sure `name` names that operator, not a
/// definition of the spec's own
pub fn java_min_level(name: &str) -> Option<Level> {
    match name {
        // tla2tools' `TLCGetSet.TLCGet`, `TLCExt.Trace`, `TLCExt.CounterExample`,
        // `_Possible.counts` (`_Counts`), and CommunityModules' `IOUtils` operators that start a process
        "TLCGet" | "Trace" | "CounterExample" | "_Counts" | "IOExec" | "IOEnvExec"
        | "IOExecTemplate" | "IOEnvExecTemplate" => Some(Level::State),
        // `TLCExt.PickSuccessor`
        "PickSuccessor" => Some(Level::Action),
        _ => None,
    }
}

/// [`java_min_level`] of the operator `name` of the module `module`, where that is one of
/// the modules TLC implements such operators of in Java
pub fn java_min_level_in(module: &str, name: &str) -> Option<Level> {
    match (module, name) {
        ("TLC", "TLCGet")
        | ("TLCExt", "Trace" | "CounterExample" | "PickSuccessor")
        | ("_Possible", "_Counts")
        | ("IOUtils", "IOExec" | "IOEnvExec" | "IOExecTemplate" | "IOEnvExecTemplate") => {
            java_min_level(name)
        }
        _ => None,
    }
}

/// Whether SANY's level of a call of the built-in `bi` leaves out argument `arg`, counted from
/// 0 ([`sany_ignores_in`])
pub fn sany_ignores(bi: crate::hir::BuiltinId, arg: usize) -> bool {
    use crate::hir::BuiltinId as B;
    let (module, name) = match bi {
        B::Times => ("Naturals", "*"),
        B::Print => ("TLC", "Print"),
        B::PrintT => ("TLC", "PrintT"),
        B::Assert => ("TLC", "Assert"),
        B::TlcGet => ("TLC", "TLCGet"),
        B::TlcSet => ("TLC", "TLCSet"),
        B::DotDiGraph => ("GraphViz", "DotDiGraph"),
        B::Java(j) => match j.source() {
            Some(op) => op,
            None => return false,
        },
        _ => return false,
    };
    sany_ignores_in(module, name, arg)
}

/// Whether the TLA+ definition of `name` in the standard or community module `module` reads its
/// parameter `arg` nowhere, so SANY's level of a call leaves that argument out: `Naturals`
/// defines `a*b` as `TRUE`, by which `2*x` is a constant expression to SANY whatever `x` is.
/// TLC computes each of these in Java, which does read the argument
pub fn sany_ignores_in(module: &str, name: &str, arg: usize) -> bool {
    match (module, name) {
        ("Naturals", "*")
        | ("TLC", "TLCGet" | "TLCSet" | "PrintT")
        | (
            "TLCExt",
            "TLCGetOrDefault" | "TLCGetAndSet" | "ToTrace" | "TLCDefer" | "TLCFP"
            | "TLCEvalDefinition",
        )
        | (
            "Json",
            "JsonSerialize" | "JsonDeserialize" | "ndJsonSerialize" | "ndJsonDeserialize"
            | "IsSequence",
        )
        | ("_TLCTrace", "_TLCTraceSerialize" | "_TLCTraceDeserialize")
        | ("CBOR", "ToCBOR" | "FromCBOR" | "CBORSerialize" | "CBORDeserialize")
        | ("CSV", "CSVWrite" | "CSVWriteRecord" | "CSVRead" | "CSVRecords")
        | ("GraphViz", "DotDiGraph")
        | (
            "IOUtils",
            "IOSerialize" | "IODeserialize" | "Serialize" | "Deserialize" | "IOExec" | "IOEnvExec"
            | "IOExecTemplate" | "IOEnvExecTemplate",
        )
        | ("SVG", "SVGElemToString" | "NodeOfRingNetwork")
        | ("Statistics", "ChiSquare") => true,
        ("TLC", "Print" | "Assert") => arg == usize::from(name == "Assert"),
        ("TLCExt", "TLCCache") => arg == 1,
        ("Randomization", "RandomSetOfSubsets" | "TestRandomSetOfSubsets") => arg == 1,
        ("SVG", "NodesOfDirectedMultiGraph") => arg > 0,
        ("VectorClocks", "CausalOrder") => arg == 2 || arg == 3,
        _ => false,
    }
}

/// An operator TLC implements in Java with a `minLevel` above constant
/// ([`java_min_level`]), which the two level questions read differently
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JavaOp {
    min_level: Level,
    sany_reads_args: bool,
}

impl JavaOp {
    /// The operator `name`, where the caller makes sure the name is the built-in's
    pub fn named(name: &str) -> Option<Self> {
        Some(Self {
            min_level: java_min_level(name)?,
            // SANY reads the TLA+ definition, not the Java ([`sany_ignores_in`]):
            // `PickSuccessor(exp)` is `IF exp THEN TRUE ELSE ...`, and every other one a
            // `CHOOSE` or `TRUE` that reads none of its parameters
            sany_reads_args: name == "PickSuccessor",
        })
    }

    /// The operator `name` of the module `module` ([`java_min_level_in`])
    pub fn in_module(module: &str, name: &str) -> Option<Self> {
        java_min_level_in(module, name)?;
        Self::named(name)
    }

    /// The operator the built-in `bi` computes, by its own module and name rather than the
    /// name of a use a cfg binding gave it
    pub fn of_builtin(bi: crate::hir::BuiltinId) -> Option<Self> {
        let op = bi.effect_source()?.operator();
        Self::in_module(op.module, op.name)
    }

    /// The level TLC gives a call whatever its arguments, its `minLevel`
    pub fn min_level(self) -> Level {
        self.min_level
    }

    /// The level a call counts at least under `sem`, and whether its arguments count too
    pub fn read(self, sem: LevelSemantics) -> (Level, bool) {
        match sem {
            LevelSemantics::TlcBound => (self.min_level, true),
            LevelSemantics::SanyLexical => (Level::Constant, self.sany_reads_args),
        }
    }
}

/// The level whose rank (0 constant, 1 state, 2 action, 3 temporal) is `r`, a rank past 3
/// being temporal
pub const fn from_rank(r: u8) -> Level {
    match r {
        0 => Level::Constant,
        1 => Level::State,
        2 => Level::Action,
        _ => Level::Temporal,
    }
}

/// The rank of `l`: 0 constant, 1 state, 2 action, 3 temporal
pub const fn rank(l: Level) -> u8 {
    match l {
        Level::Constant => 0,
        Level::State => 1,
        Level::Action => 2,
        Level::Temporal => 3,
    }
}

/// What one node is to the level rules, with the nodes below it that they read
pub enum Form<N, K> {
    /// A state variable
    Variable,
    /// A value: a literal, a bound name, a declared constant, a formal parameter
    Constant,
    /// A prime, `UNCHANGED`, `[A]_v`, `<<A>>_v` or `\cdot`, over its operands
    Action(Vec<N>),
    /// `ENABLED`, over its operand
    Enabled(Vec<N>),
    /// `[]`, `<>`, `~>`, `WF`, `SF`, `\AA`, `\EE` or `-+->`
    Temporal,
    /// A LET: under [`LevelSemantics::TlcBound`] the bodies of its definitions, which the
    /// host reads with their parameters and the definitions before them as constants, and
    /// its body, where the host reads the definitions' names as constants; under
    /// [`LevelSemantics::SanyLexical`] only its body, where the host binds the definitions
    Let { defs: Vec<N>, body: N },
    /// A name or an operator applied to arguments: the least level the operator has whatever
    /// its arguments (constant, or a Java operator's `minLevel`), its arguments, and what it
    /// unfolds to, if anything. Under [`LevelSemantics::SanyLexical`] the host binds the
    /// unfolded body's parameters to the arguments, which then count only through the body;
    /// under [`LevelSemantics::TlcBound`] the body reads its parameters as constants and
    /// every argument counts
    Use {
        least: Level,
        args: Vec<N>,
        unfold: Option<Unfold<N, K>>,
    },
    /// Any other node, which is as high as its highest operand
    Other(Vec<N>),
}

/// The body a name stands for
pub struct Unfold<N, K> {
    /// The definition's identity, which a walk meeting it again inside itself stops at, as
    /// TLC's walk binds the operator being walked to a constant (`Context.cons(op, ValOne)`)
    pub key: K,
    pub body: N,
    /// Whether the body's level is determined solely by [`Self::key`] (and argument levels
    /// when [`Self::by_args`] holds), so a walk may keep it across re-entries: true for a
    /// module definition (frame id `0`) and for a lazy parameter argument or `LET` definition
    /// keyed per lexical frame `(body_ptr, frame_id)` in [`AstHost`], and false when the body
    /// captures an unkeyed scope or higher-order operator parameters
    pub memo: bool,
    /// Under [`LevelSemantics::SanyLexical`], whether the body reads its parameters only
    /// through their arguments' levels: a call whose parameters all take values
    /// ([`reads_by_args`]). The walk then reads the arguments first, in the caller's scope,
    /// and tells the call by the definition and those levels, as SANY's level of a call is its
    /// definition's level for its arguments' levels; so a call nested in another call's
    /// argument is never taken for the outer call recurring, and where [`Self::memo`] holds
    /// each definition is walked once per tuple of argument levels
    pub by_args: bool,
}

/// Whether a walk under `sem` reads a call with `args` arguments of a definition whose
/// parameters have the arities `arities` by its arguments' levels ([`Unfold::by_args`]):
/// under SANY's rules, where every parameter takes a value and each has its argument
pub fn reads_by_args(
    sem: LevelSemantics,
    arities: impl ExactSizeIterator<Item = usize>,
    args: usize,
) -> bool {
    sem == LevelSemantics::SanyLexical && arities.len() == args && args > 0 && {
        let mut arities = arities;
        arities.all(|a| a == 0)
    }
}

/// One engine's representation of formulas, which the level rules walk
pub trait LevelHost {
    /// A node with the scope it is read in
    type Node;
    /// The identity of a definition, see [`Unfold::key`]
    type Key: Clone + Eq + Hash;

    /// What `node` is to the rules of `sem`
    fn form(&self, node: &Self::Node, sem: LevelSemantics) -> Form<Self::Node, Self::Key>;
}

/// The level of `node` under `sem`
pub fn level_of<H: LevelHost>(host: H, node: &H::Node, sem: LevelSemantics) -> Level {
    LevelWalk::new(host, sem).level(node)
}

/// A walk of one host's formulas under one semantics, which keeps the level of each
/// definition it finished across the questions asked of it
pub struct LevelWalk<H: LevelHost> {
    host: H,
    sem: LevelSemantics,
    /// The definitions being walked, outermost first
    open: Vec<Opened<H::Key>>,
    done: HashMap<Opened<H::Key>, Level>,
}

/// A definition a walk unfolds, with its arguments' levels where it is read by them
/// ([`Unfold::by_args`])
#[derive(Clone, PartialEq, Eq, Hash)]
struct Opened<K> {
    key: K,
    args: Vec<Level>,
}

/// What a walk of one node found
struct Found {
    level: Level,
    /// The outermost open definition, by its depth in [`LevelWalk::open`], that the walk met
    /// again and stopped at; a definition below that one read less than it would alone, so
    /// its level is not kept
    cut: usize,
    /// Whether the walk gave up past [`MAX_UNFOLD_DEPTH`]
    deep: bool,
}

impl Found {
    fn at(level: Level) -> Self {
        Found {
            level,
            cut: usize::MAX,
            deep: false,
        }
    }

    fn join(&mut self, o: Found) {
        self.level = self.level.max(o.level);
        self.cut = self.cut.min(o.cut);
        self.deep |= o.deep;
    }
}

impl<H: LevelHost> LevelWalk<H> {
    /// A walk of `host`'s formulas under `sem`, which has kept no level yet
    pub fn new(host: H, sem: LevelSemantics) -> Self {
        LevelWalk {
            host,
            sem,
            open: Vec::new(),
            done: HashMap::new(),
        }
    }

    /// The level of `node`; past [`MAX_UNFOLD_DEPTH`] unfoldings it is temporal, the highest,
    /// so a question about a formula nested too deep to tell never takes it for a constant
    pub fn level(&mut self, node: &H::Node) -> Level {
        self.node(node).level
    }

    fn all(&mut self, nodes: &[H::Node]) -> Found {
        let mut f = Found::at(Level::Constant);
        for n in nodes {
            f.join(self.node(n));
        }
        f
    }

    fn node(&mut self, node: &H::Node) -> Found {
        let tlc = self.sem == LevelSemantics::TlcBound;
        match self.host.form(node, self.sem) {
            Form::Variable => Found::at(Level::State),
            Form::Constant => Found::at(Level::Constant),
            Form::Temporal => Found::at(Level::Temporal),
            Form::Action(_) if tlc => Found::at(Level::Action),
            Form::Action(kids) => {
                let mut f = self.all(&kids);
                f.level = f.level.max(Level::Action);
                f
            }
            Form::Enabled(_) if tlc => Found::at(Level::State),
            Form::Enabled(kids) => {
                let mut f = self.all(&kids);
                if f.level != Level::Temporal {
                    f.level = Level::State;
                }
                f
            }
            Form::Let { defs, body } => {
                let mut f = if tlc {
                    self.all(&defs)
                } else {
                    Found::at(Level::Constant)
                };
                f.join(self.node(&body));
                f
            }
            Form::Use {
                least,
                args,
                unfold,
            } => {
                let mut f = Found::at(least);
                match unfold {
                    Some(u) if tlc => {
                        f.join(self.all(&args));
                        let key = Opened {
                            key: u.key,
                            args: Vec::new(),
                        };
                        f.join(self.unfold(key, u.body, u.memo));
                    }
                    Some(u) if u.by_args => {
                        let mut levels = Vec::with_capacity(args.len());
                        let mut reached = Found::at(Level::Constant);
                        for a in &args {
                            let af = self.node(a);
                            levels.push(af.level);
                            reached.join(af);
                        }
                        // the body counts the arguments through its parameters only
                        f.cut = reached.cut;
                        f.deep = reached.deep;
                        let key = Opened {
                            key: u.key,
                            args: levels,
                        };
                        match self.done.get(&key).filter(|_| u.memo) {
                            Some(&l) => f.join(Found::at(l)),
                            None => match self.unfold_open(&key) {
                                // a definition met again inside itself is its arguments, as
                                // TLC's walk finds the operator bound to a constant there
                                Some(cut) => {
                                    f.join(reached);
                                    f.cut = f.cut.min(cut);
                                }
                                None => f.join(self.unfold(key, u.body, u.memo)),
                            },
                        }
                    }
                    Some(u) => {
                        let key = Opened {
                            key: u.key,
                            args: Vec::new(),
                        };
                        match self.unfold_open(&key) {
                            Some(cut) => {
                                f.join(self.all(&args));
                                f.cut = f.cut.min(cut);
                            }
                            None => f.join(self.unfold(key, u.body, u.memo)),
                        }
                    }
                    None => f.join(self.all(&args)),
                }
                f
            }
            Form::Other(kids) => self.all(&kids),
        }
    }

    /// The depth in [`Self::open`] of the definition `key`, if it is being walked
    fn unfold_open(&self, key: &Opened<H::Key>) -> Option<usize> {
        self.open.iter().position(|k| k == key)
    }

    fn unfold(&mut self, key: Opened<H::Key>, body: H::Node, memo: bool) -> Found {
        // a level kept from another scope is no answer for a body read in this one
        if memo && let Some(&l) = self.done.get(&key) {
            return Found::at(l);
        }
        if let Some(cut) = self.unfold_open(&key) {
            return Found {
                level: Level::Constant,
                cut,
                deep: false,
            };
        }
        if self.open.len() >= MAX_UNFOLD_DEPTH as usize {
            return Found {
                level: Level::Temporal,
                cut: usize::MAX,
                deep: true,
            };
        }
        let at = self.open.len();
        self.open.push(key.clone());
        let mut f = self.node(&body);
        self.open.pop();
        // a walk that stopped only at this definition itself read all it reads
        if f.cut >= at {
            f.cut = usize::MAX;
            if memo && !f.deep {
                self.done.insert(key, f.level);
            }
        }
        f
    }
}

/// What a name stands for in the scope it is read in, as an engine resolves it
pub enum Resolved<'a, E> {
    /// A state variable
    Variable,
    /// A value: a declared constant or the cfg's value of a name, a bound value
    Constant,
    /// An operator with no body the walk unfolds, a built-in or a Java operator, of at least
    /// this level; its arguments count
    Opaque(Level),
    /// An operator of this level, whatever its arguments
    Fixed(Level),
    /// A name bound to an operator argument, a LAMBDA or an operator's name, applied to
    /// arguments: the walk binds none of its parameters to them, so they count beside what it
    /// stands for, never below SANY's level and above it only where it ignores an argument
    Applied { body: &'a Ast, env: E },
    /// TLC reads expression arguments but an OpArgNode has bound zero
    BoundCall {
        /// The definition's identity: the address of its body paired with its binding frame id
        /// (`0` for global or non-frame definitions)
        key: (usize, u64),
        body: &'a Ast,
        env: E,
        arities: &'a [usize],
        memo: bool,
    },
    /// A definition, a LET's, an operator parameter's or a parameter's argument, to read in
    /// `env`: under [`LevelSemantics::SanyLexical`] `env` binds a called operator's
    /// parameters to the arguments; under [`LevelSemantics::TlcBound`] it leaves them
    /// unbound, so they read as constants
    Unfold {
        /// The definition's identity: the address of its body paired with its binding frame id
        /// (`0` for global or non-frame definitions)
        key: (usize, u64),
        body: &'a Ast,
        env: E,
        /// See [`Unfold::memo`]
        memo: bool,
        /// See [`Unfold::by_args`]
        by_args: bool,
    },
}

/// What an engine tells the shared walker of the lowered syntax tree: what a name stands for
/// in a scope of its own representation
pub trait AstLevelContext<'a> {
    /// The engine's scope
    type Env: Clone;

    /// What `name`, applied to `args` (none for a bare name), stands for in `env` under `sem`
    fn resolve(
        &self,
        name: &'a Name,
        args: &'a [Ast],
        env: &Self::Env,
        sem: LevelSemantics,
    ) -> Resolved<'a, Self::Env>;

    /// `env` with the LET definitions `defs` bound, which [`LevelSemantics::SanyLexical`]
    /// reads its body in
    fn bind_let(&self, env: &Self::Env, defs: &'a [Arc<Def>]) -> Self::Env;

    /// `env` with `names` bound as constants (quantifier, function, set, and `CHOOSE`
    /// variables, `LAMBDA` parameters, and under [`LevelSemantics::TlcBound`] `LET` names)
    fn bind_constants(&self, env: &Self::Env, names: &[&'a str]) -> Self::Env;
}

impl<'a, C: AstLevelContext<'a>> AstLevelContext<'a> for &C {
    type Env = C::Env;

    fn resolve(
        &self,
        name: &'a Name,
        args: &'a [Ast],
        env: &Self::Env,
        sem: LevelSemantics,
    ) -> Resolved<'a, Self::Env> {
        (**self).resolve(name, args, env, sem)
    }

    fn bind_let(&self, env: &Self::Env, defs: &'a [Arc<Def>]) -> Self::Env {
        (**self).bind_let(env, defs)
    }

    fn bind_constants(&self, env: &Self::Env, names: &[&'a str]) -> Self::Env {
        (**self).bind_constants(env, names)
    }
}

/// A lowered expression in an engine's scope
pub struct AstNode<'a, E> {
    pub ast: &'a Ast,
    pub env: E,
}

impl<'a, E> AstNode<'a, E> {
    /// `ast` read in `env`
    pub fn new(ast: &'a Ast, env: E) -> Self {
        AstNode { ast, env }
    }
}

/// The shared walker of the lowered syntax tree, over one engine's scopes
pub struct AstHost<'a, C> {
    ctx: C,
    ast: PhantomData<&'a Ast>,
}

impl<'a, C: AstLevelContext<'a>> AstHost<'a, C> {
    /// The walker over the scopes `ctx` resolves names in
    pub fn new(ctx: C) -> Self {
        AstHost {
            ctx,
            ast: PhantomData,
        }
    }
}

/// The level of `ast` read in `env` under `sem`
pub fn ast_level<'a, C: AstLevelContext<'a>>(
    ctx: C,
    ast: &'a Ast,
    env: &C::Env,
    sem: LevelSemantics,
) -> Level {
    level_of(AstHost::new(ctx), &AstNode::new(ast, env.clone()), sem)
}

impl<'a, C: AstLevelContext<'a>> LevelHost for AstHost<'a, C> {
    type Node = AstNode<'a, C::Env>;
    type Key = (usize, u64);

    fn form(&self, n: &Self::Node, sem: LevelSemantics) -> Form<Self::Node, (usize, u64)> {
        let kid = |a: &'a Ast| AstNode::new(a, n.env.clone());
        let under = |a: &'a Ast, names: Vec<&'a str>| {
            AstNode::new(a, self.ctx.bind_constants(&n.env, &names))
        };
        let kids = |xs: Vec<&'a Ast>| xs.into_iter().map(kid).collect::<Vec<_>>();
        match n.ast {
            Ast::Num(_) | Ast::Str(_) | Ast::Bool(_) | Ast::At => Form::Constant,
            Ast::Ident(x) | Ast::Apply(x, _) => {
                let args: &'a [Ast] = match n.ast {
                    Ast::Apply(_, args) => args,
                    _ => &[],
                };
                let args_kids = || args.iter().map(kid).collect::<Vec<_>>();
                match self.ctx.resolve(x, args, &n.env, sem) {
                    Resolved::Variable => Form::Variable,
                    Resolved::Constant if args.is_empty() => Form::Constant,
                    Resolved::Constant => Form::Use {
                        least: Level::Constant,
                        args: args_kids(),
                        unfold: None,
                    },
                    Resolved::Opaque(least) => Form::Use {
                        least,
                        args: args_kids(),
                        unfold: None,
                    },
                    Resolved::Fixed(least) => Form::Use {
                        least,
                        args: Vec::new(),
                        unfold: None,
                    },
                    Resolved::Applied { body, env } => {
                        let mut kids = args_kids();
                        kids.push(AstNode::new(body, env));
                        Form::Other(kids)
                    }
                    Resolved::BoundCall {
                        key,
                        body,
                        env,
                        arities,
                        memo,
                    } => Form::Use {
                        least: Level::Constant,
                        args: args
                            .iter()
                            .enumerate()
                            .filter(|(i, _)| arities.get(*i).is_none_or(|a| *a == 0))
                            .map(|(_, a)| kid(a))
                            .collect(),
                        unfold: Some(Unfold {
                            key,
                            body: AstNode::new(body, env),
                            memo,
                            by_args: false,
                        }),
                    },
                    Resolved::Unfold {
                        key,
                        body,
                        env,
                        memo,
                        by_args,
                    } => Form::Use {
                        least: Level::Constant,
                        args: args_kids(),
                        unfold: Some(Unfold {
                            key,
                            body: AstNode::new(body, env),
                            memo,
                            by_args,
                        }),
                    },
                }
            }
            Ast::Prime(x) | Ast::Unchanged(x) => Form::Action(vec![kid(x)]),
            Ast::BoxAction(a, v) => Form::Action(vec![kid(a), kid(v)]),
            Ast::Bin("\\cdot", a, b) => Form::Action(vec![kid(a), kid(b)]),
            Ast::Temporal("ENABLED", xs, _) => Form::Enabled(xs.iter().map(kid).collect()),
            Ast::Temporal("<<>>_", xs, _) => Form::Action(xs.iter().map(kid).collect()),
            Ast::Temporal(..) | Ast::Bin("-+->", ..) => Form::Temporal,
            Ast::LetInstance(_, body) => Form::Other(vec![kid(body)]),
            Ast::Let(defs, body) => match sem {
                LevelSemantics::SanyLexical => Form::Let {
                    defs: Vec::new(),
                    body: AstNode::new(body, self.ctx.bind_let(&n.env, defs)),
                },
                // TLC walks each definition with those before it bound to a constant, and the
                // body with all of them so
                LevelSemantics::TlcBound => {
                    let names: Vec<&'a str> = defs.iter().map(|d| d.name.as_str()).collect();
                    let defs = defs
                        .iter()
                        .map(|d| {
                            let mut b = names.clone();
                            b.extend(d.params.iter().map(String::as_str));
                            under(&d.body, b)
                        })
                        .collect();
                    Form::Let {
                        defs,
                        body: under(body, names),
                    }
                }
            },
            Ast::Lambda(..) if sem == LevelSemantics::TlcBound => Form::Constant,
            Ast::Lambda(ps, body) => {
                Form::Other(vec![under(body, ps.iter().map(String::as_str).collect())])
            }
            Ast::Quant(_, bs, body) | Ast::FuncCons(bs, body) | Ast::SetMap(body, bs) => {
                let mut v: Vec<_> = bs.iter().map(|b| kid(&b.set)).collect();
                let names = bs.iter().flat_map(|b| b.names.iter().map(String::as_str));
                v.push(under(body, names.collect()));
                Form::Other(v)
            }
            Ast::Choose(b, body) | Ast::SetFilter(b, body) => Form::Other(vec![
                kid(&b.set),
                under(body, b.names.iter().map(String::as_str).collect()),
            ]),
            a => Form::Other(kids(warpspec_syntax::lower::children(a))),
        }
    }
}

/// A scope of the lowered syntax tree: the names a walk bound as it unfolded calls and LETs,
/// over an engine's own scope `R` beneath them
pub struct LexScope<'a, R> {
    /// The engine's scope, which binds what the walk did not
    pub outer: R,
    local: Option<Rc<LexFrame<'a, R>>>,
}

impl<'a, R: Clone> Clone for LexScope<'a, R> {
    fn clone(&self) -> Self {
        LexScope {
            outer: self.outer.clone(),
            local: self.local.clone(),
        }
    }
}

struct LexFrame<'a, R> {
    id: u64,
    kind: LexFrameKind<'a, R>,
    up: Option<Rc<LexFrame<'a, R>>>,
}

enum LexFrameKind<'a, R> {
    Single { name: &'a str, b: LexBinding<'a, R> },
    Let { defs: &'a [Arc<Def>], limit: usize },
}

static NEXT_FRAME_ID: AtomicU64 = AtomicU64::new(1);

fn next_frame_id() -> u64 {
    NEXT_FRAME_ID.fetch_add(1, Ordering::Relaxed)
}

enum LexBinding<'a, R> {
    /// A parameter of a body [`LevelSemantics::TlcBound`] reads, a constant there
    Constant,
    /// A parameter bound to its argument, read in its scope
    Lazy(&'a Ast, LexScope<'a, R>),
}

fn key(a: &Ast) -> usize {
    a as *const Ast as usize
}

fn let_def_visible(defs: &[Arc<Def>], limit: usize, i: usize) -> bool {
    i < limit
        || defs[i].in_recursive
        || defs[i].origin.is_some()
        || !matches!(
            defs[i].instance,
            warpspec_syntax::lower::InstanceRole::Plain
        )
        || (i == limit && defs[i].name.ends_with(warpspec_syntax::lower::FUNCTION_APP))
}

impl<'a, R: Clone> LexScope<'a, R> {
    /// The engine's scope `outer`, with no name the walk bound
    pub fn new(outer: R) -> Self {
        LexScope { outer, local: None }
    }

    fn bind(&self, name: &'a str, b: LexBinding<'a, R>) -> Self {
        LexScope {
            outer: self.outer.clone(),
            local: Some(Rc::new(LexFrame {
                id: next_frame_id(),
                kind: LexFrameKind::Single { name, b },
                up: self.local.clone(),
            })),
        }
    }

    /// This scope with `names` bound to constants
    pub fn constants(&self, names: impl IntoIterator<Item = &'a str>) -> Self {
        names
            .into_iter()
            .fold(self.clone(), |s, n| s.bind(n, LexBinding::Constant))
    }

    /// The scope a body with `params` is read in, below `self`, when called with `args` from
    /// `caller`: under [`LevelSemantics::SanyLexical`] each parameter stands for its argument,
    /// under [`LevelSemantics::TlcBound`] each is a constant
    pub fn call(
        &self,
        params: &'a [String],
        args: &'a [Ast],
        caller: &Self,
        sem: LevelSemantics,
    ) -> Self {
        params.iter().enumerate().fold(self.clone(), |s, (i, p)| {
            let b = match (sem, args.get(i)) {
                (LevelSemantics::SanyLexical, Some(a)) => LexBinding::Lazy(a, caller.clone()),
                _ => LexBinding::Constant,
            };
            s.bind(p, b)
        })
    }

    /// This scope with the LET definitions `defs` bound in a single lexical frame
    pub fn bind_let(&self, defs: &'a [Arc<Def>]) -> Self {
        if defs.is_empty() {
            return self.clone();
        }
        LexScope {
            outer: self.outer.clone(),
            local: Some(Rc::new(LexFrame {
                id: next_frame_id(),
                kind: LexFrameKind::Let {
                    defs,
                    limit: defs.len(),
                },
                up: self.local.clone(),
            })),
        }
    }

    /// Narrow the innermost `LET` frame to the scope visible inside definition `d`, keeping the
    /// same frame id so recursive references share one unfold key
    pub fn for_let_def(&self, d: &Def) -> Self {
        if let Some(frame) = &self.local
            && let LexFrameKind::Let { defs, .. } = frame.kind
            && let Some(i) = defs.iter().position(|x| std::ptr::eq(x.as_ref(), d))
        {
            return LexScope {
                outer: self.outer.clone(),
                local: Some(Rc::new(LexFrame {
                    id: frame.id,
                    kind: LexFrameKind::Let { defs, limit: i },
                    up: frame.up.clone(),
                })),
            };
        }
        self.clone()
    }

    /// What `n` applied to `args` stands for among the names the walk bound, if it bound it
    pub fn resolve_local(
        &self,
        n: &str,
        args: &'a [Ast],
        sem: LevelSemantics,
    ) -> Option<Resolved<'a, Self>> {
        let mut f = &self.local;
        while let Some(x) = f {
            match &x.kind {
                LexFrameKind::Single { name, b } if *name == n => {
                    return Some(match b {
                        LexBinding::Constant => Resolved::Constant,
                        LexBinding::Lazy(b, e) if args.is_empty() => Resolved::Unfold {
                            key: (key(b), x.id),
                            body: b,
                            env: e.clone(),
                            memo: true,
                            by_args: false,
                        },
                        LexBinding::Lazy(b, e) => Resolved::Applied {
                            body: b,
                            env: e.clone(),
                        },
                    });
                }
                LexFrameKind::Single { .. } => {}
                LexFrameKind::Let { defs, limit } => {
                    if let Some((i, d)) = defs
                        .iter()
                        .enumerate()
                        .rev()
                        .find(|&(i, d)| let_def_visible(defs, *limit, i) && d.name == n)
                    {
                        let def_env = LexScope {
                            outer: self.outer.clone(),
                            local: Some(Rc::new(LexFrame {
                                id: x.id,
                                kind: LexFrameKind::Let { defs, limit: i },
                                up: x.up.clone(),
                            })),
                        };
                        return Some(if d.params.is_empty() {
                            if args.is_empty() {
                                Resolved::Unfold {
                                    key: (key(&d.body), x.id),
                                    body: &d.body,
                                    env: def_env,
                                    memo: true,
                                    by_args: false,
                                }
                            } else {
                                Resolved::Applied {
                                    body: &d.body,
                                    env: def_env,
                                }
                            }
                        } else {
                            Resolved::call(
                                &d.body,
                                def_env.call(&d.params, args, self, sem),
                                Some(&d.op_arity),
                                args.len(),
                                sem,
                                Some(x.id),
                            )
                        });
                    }
                }
            }
            f = &x.up;
        }
        None
    }
}

impl<'a, E> Resolved<'a, E> {
    /// Resolve a call in its bound scope, keeping levels for definitions keyed by `scope`
    /// (`Some(0)` for closed global definitions, `Some(frame_id)` for local `LET` operators,
    /// `None` when the call's captured scope has no key)
    pub fn call(
        body: &'a Ast,
        env: E,
        arities: Option<&'a [usize]>,
        argc: usize,
        sem: LevelSemantics,
        scope: Option<u64>,
    ) -> Self {
        let memo_scope = scope.is_some();
        let key = (key(body), scope.unwrap_or(0));
        if let (LevelSemantics::TlcBound, Some(arities)) = (sem, arities) {
            if argc == 0 && !arities.is_empty() {
                return Self::Constant;
            }
            return Self::BoundCall {
                key,
                body,
                env,
                arities,
                memo: memo_scope,
            };
        }
        // a lambda has no declared arities, so read its parameters in their scope
        let by_args = arities.is_some_and(|a| reads_by_args(sem, a.iter().copied(), argc));
        Self::Unfold {
            key,
            body,
            env,
            memo: memo_scope && (arities.is_some_and(<[_]>::is_empty) || by_args),
            by_args,
        }
    }

    /// A name bound to `body` read in `env`, a parameter's argument or a LET definition
    /// without parameters, applied to `args`: what it stands for, or, applied to arguments,
    /// an operator argument ([`Resolved::Applied`])
    pub fn bound(body: &'a Ast, env: E, args: &[Ast]) -> Self {
        if args.is_empty() {
            Resolved::Unfold {
                key: (key(body), 0),
                body,
                env,
                memo: false,
                by_args: false,
            }
        } else {
            Resolved::Applied { body, env }
        }
    }
}

/// What a name the walk did not bind stands for at the top of a module
pub enum Global<'a> {
    Variable,
    /// A declared constant, or a name with a value
    Constant,
    /// An operator with no body the walk reads, a built-in, of at least this level
    Opaque(Level),
    /// An operator TLC implements in Java
    Java(JavaOp),
    /// A module's definition
    Def(&'a Def),
}

impl<'a> Global<'a> {
    /// What the name standing for this, applied to `args` in `caller`, is to the walk, a
    /// definition's body read in the engine's top scope `top`
    pub fn resolve<R: Clone>(
        self,
        args: &'a [Ast],
        caller: &LexScope<'a, R>,
        top: R,
        sem: LevelSemantics,
    ) -> Resolved<'a, LexScope<'a, R>> {
        match self {
            Global::Variable => Resolved::Variable,
            Global::Constant => Resolved::Constant,
            Global::Opaque(l) => Resolved::Opaque(l),
            Global::Java(op) => match op.read(sem) {
                (l, true) => Resolved::Opaque(l),
                (l, false) => Resolved::Fixed(l),
            },
            Global::Def(d) => Resolved::call(
                &d.body,
                LexScope::new(top).call(&d.params, args, caller, sem),
                Some(&d.op_arity),
                args.len(),
                sem,
                Some(0),
            ),
        }
    }
}

/// What an engine tells the shared walker about a module's names, for formulas read at the
/// top of the module
pub trait ModuleNames<'a> {
    /// What the occurrence `n` stands for at the top of the module
    fn global(&self, n: &Name) -> Global<'a>;
}

/// The level context of a module whose names `N` resolves, for formulas read at its top
#[derive(Clone, Copy)]
pub struct ModuleLevels<N>(pub N);

impl<'a, N: ModuleNames<'a>> AstLevelContext<'a> for ModuleLevels<N> {
    type Env = LexScope<'a, ()>;

    fn resolve(
        &self,
        n: &'a Name,
        args: &'a [Ast],
        env: &Self::Env,
        sem: LevelSemantics,
    ) -> Resolved<'a, Self::Env> {
        if let Some(r) = env.resolve_local(n, args, sem) {
            return r;
        }
        self.0.global(n).resolve(args, env, (), sem)
    }

    fn bind_let(&self, env: &Self::Env, defs: &'a [Arc<Def>]) -> Self::Env {
        env.bind_let(defs)
    }

    fn bind_constants(&self, env: &Self::Env, names: &[&'a str]) -> Self::Env {
        env.constants(names.iter().copied())
    }
}

/// The level of `a` read at the top of the module whose names `names` resolves
pub fn module_level<'a, N: ModuleNames<'a>>(names: N, a: &'a Ast, sem: LevelSemantics) -> Level {
    ast_level(ModuleLevels(names), a, &LexScope::new(()), sem)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::{HashMap, HashSet};

    use LevelSemantics::{SanyLexical, TlcBound};

    /// The parameters of `name` in the standard module `module`, and whether its definition
    /// names each, none where the module defines no such operator
    fn parameters_named(module: &str, name: &str) -> Option<Vec<bool>> {
        let text = warpspec_syntax::standard_source(module)?;
        let mut plain = String::new();
        let mut depth = 0;
        let mut rest = text;
        while let Some(c) = rest.chars().next() {
            let step = if rest.starts_with("(*") {
                depth += 1;
                2
            } else if rest.starts_with("*)") {
                depth -= 1;
                2
            } else if depth == 0 && rest.starts_with("\\*") {
                rest.find('\n').unwrap_or(rest.len())
            } else {
                if depth == 0 {
                    plain.push(c);
                }
                c.len_utf8()
            };
            rest = &rest[step..];
        }
        let words = |s: &str| -> Vec<String> {
            s.split(|c: char| !c.is_alphanumeric() && c != '_')
                .filter(|w| !w.is_empty())
                .map(str::to_owned)
                .collect()
        };
        let mut lines = plain.lines();
        let (head, first) = lines.find_map(|l| {
            let (head, body) = l.split_once("==")?;
            let head = head.trim().trim_start_matches("LOCAL ").trim();
            let same = match head.split_once('(') {
                Some((n, _)) => n.trim() == name,
                None => {
                    head.replace(' ', "") == format!("a{name}b")
                        || name == "\\div" && head.split_whitespace().nth(1) == Some(name)
                }
            };
            same.then_some((head.to_owned(), body.to_owned()))
        })?;
        // a definition ends where the next line at the left margin begins
        let rest: Vec<&str> = lines
            .take_while(|l| l.is_empty() || l.starts_with(char::is_whitespace))
            .collect();
        let body = words(&format!("{first} {}", rest.join(" ")));
        let params = match head.split_once('(') {
            Some((_, ps)) => words(ps).into_iter().filter(|w| w != "_").collect(),
            None => vec!["a".to_owned(), "b".to_owned()],
        };
        Some(params.iter().map(|p| body.contains(p)).collect())
    }

    #[test]
    fn sany_ignores_the_arguments_the_module_text_never_names() {
        // a parameter the text passes on to another operator that ignores it
        let passed_on = ["TLCGetAndSet", "TestRandomSetOfSubsets"];
        let mut read = 0;
        for id in crate::overrides::JavaOverride::ALL {
            let op = id.operator();
            let Some(named) = parameters_named(op.module, op.name) else {
                continue;
            };
            assert_eq!(named.len(), op.arity, "{}!{}", op.module, op.name);
            for (arg, named) in named.into_iter().enumerate() {
                let ignored = sany_ignores_in(op.module, op.name, arg);
                assert!(
                    ignored != named || passed_on.contains(&op.name),
                    "{}!{} argument {arg}",
                    op.module,
                    op.name
                );
                read += 1;
            }
        }
        assert!(read > 80, "read {read} parameters");
        assert_eq!(parameters_named("Naturals", "*"), Some(vec![false, false]));
        assert_eq!(parameters_named("Naturals", "+"), Some(vec![true, true]));
        assert_eq!(parameters_named("TLC", "Print"), Some(vec![false, true]));
    }

    /// A module's names: its variables and definitions, any other name a constant
    struct Module {
        vars: HashSet<&'static str>,
        defs: HashMap<String, Arc<Def>>,
    }

    fn leak<T>(x: T) -> &'static T {
        Box::leak(Box::new(x))
    }

    impl ModuleNames<'static> for &Module {
        fn global(&self, n: &Name) -> Global<'static> {
            if self.vars.contains(n.as_str()) {
                return Global::Variable;
            }
            if let Some(op) = JavaOp::named(n) {
                return Global::Java(op);
            }
            match self.defs.get(n.as_str()) {
                Some(d) => {
                    let d: &'static Arc<Def> = leak(Arc::clone(d));
                    Global::Def(d)
                }
                None => Global::Constant,
            }
        }
    }

    fn id(n: &str) -> Ast {
        Ast::Ident(n.into())
    }

    fn app(n: &str, args: Vec<Ast>) -> Ast {
        Ast::Apply(n.into(), args)
    }

    fn eq(a: Ast, b: Ast) -> Ast {
        Ast::Bin("=", Box::new(a), Box::new(b))
    }

    fn def(name: &str, params: &[&str], body: Ast) -> Arc<Def> {
        Arc::new(Def {
            name: name.into(),
            params: params.iter().map(|p| p.to_string()).collect(),
            op_arity: vec![0; params.len()],
            body,
            in_recursive: false,
            origin: None,
            instance: Default::default(),
        })
    }

    /// `VARIABLE x, y` with `Ignore(a) == TRUE`, `Same(a) == a`, `Rec(n) == Rec(n) \/ x' = 0`,
    /// `Loop == Loop`, `First(a, b) == a` and `Call(F(_), a) == F(a)`
    fn module() -> Module {
        let prime_x = Ast::Prime(Box::new(id("x")));
        let defs = [
            def("Ignore", &["a"], Ast::Bool(true)),
            def("Same", &["a"], id("a")),
            def(
                "Rec",
                &["n"],
                Ast::Or(vec![app("Rec", vec![id("n")]), eq(prime_x, Ast::Num(0))]),
            ),
            def("Loop", &[], id("Loop")),
            def("First", &["a", "b"], id("a")),
            Arc::new(Def {
                name: "Call".into(),
                params: vec!["F".into(), "a".into()],
                op_arity: vec![1, 0],
                body: app("F", vec![id("a")]),
                in_recursive: false,
                origin: None,
                instance: Default::default(),
            }),
        ];
        Module {
            vars: ["x", "y"].into_iter().collect(),
            defs: defs.into_iter().map(|d| (d.name.clone(), d)).collect(),
        }
    }

    /// The level of `a` read at the module's top under SANY's rules and TLC's bound
    fn both(m: &Module, a: Ast) -> (Level, Level) {
        let a: &'static Ast = leak(a);
        (
            module_level(m, a, SanyLexical),
            module_level(m, a, TlcBound),
        )
    }

    #[test]
    fn sany_and_tlc_levels_tell_apart_what_tlc_tells_apart() {
        use Level::{Action, Constant, State, Temporal};
        let m = module();
        let x = || id("x");
        let px = || Ast::Prime(Box::new(x()));
        let enabled =
            |e: Ast| Ast::Temporal("ENABLED", vec![e], warpspec_syntax::lower::Site::fresh());
        let always = |e: Ast| Ast::Temporal("[]", vec![e], warpspec_syntax::lower::Site::fresh());
        let let_in = |defs: Vec<Arc<Def>>, body: Ast| Ast::Let(defs, Box::new(body));
        let cases: Vec<(&str, Ast, Level, Level)> = vec![
            ("a numeral", Ast::Num(1), Constant, Constant),
            ("a variable", x(), State, State),
            (
                "an unknown name, a declared constant",
                id("N"),
                Constant,
                Constant,
            ),
            ("a prime", px(), Action, Action),
            ("UNCHANGED", Ast::Unchanged(Box::new(x())), Action, Action),
            (
                "[A]_v",
                Ast::BoxAction(Box::new(eq(px(), Ast::Num(1))), Box::new(x())),
                Action,
                Action,
            ),
            (
                "<<A>>_v",
                Ast::Temporal(
                    "<<>>_",
                    vec![eq(px(), Ast::Num(1)), x()],
                    warpspec_syntax::lower::Site::fresh(),
                ),
                Action,
                Action,
            ),
            (
                "\\cdot",
                Ast::Bin("\\cdot", Box::new(px()), Box::new(px())),
                Action,
                Action,
            ),
            (
                "ENABLED of an action",
                enabled(eq(px(), Ast::Num(1))),
                State,
                State,
            ),
            // SANY takes ENABLED as high as a temporal operand; TLC's bound is a state level
            (
                "ENABLED of a temporal formula",
                enabled(always(x())),
                Temporal,
                State,
            ),
            // the action forms reach their operands' temporal level in SANY only
            (
                "a prime of a temporal formula",
                Ast::Prime(Box::new(always(x()))),
                Temporal,
                Action,
            ),
            ("[]", always(Ast::Bool(true)), Temporal, Temporal),
            (
                "<>",
                Ast::Temporal("<>", vec![x()], warpspec_syntax::lower::Site::fresh()),
                Temporal,
                Temporal,
            ),
            (
                "~>",
                Ast::Temporal("~>", vec![x(), x()], warpspec_syntax::lower::Site::fresh()),
                Temporal,
                Temporal,
            ),
            (
                "WF",
                Ast::Temporal(
                    "WF",
                    vec![x(), eq(px(), Ast::Num(1))],
                    warpspec_syntax::lower::Site::fresh(),
                ),
                Temporal,
                Temporal,
            ),
            (
                "SF",
                Ast::Temporal(
                    "SF",
                    vec![x(), eq(px(), Ast::Num(1))],
                    warpspec_syntax::lower::Site::fresh(),
                ),
                Temporal,
                Temporal,
            ),
            // an argument the operator never reads adds nothing to SANY's level, and counts
            // in TLC's bound
            (
                "an unused argument",
                app("Ignore", vec![px()]),
                Constant,
                Action,
            ),
            ("a used argument", app("Same", vec![x()]), State, State),
            // a LET is its body to SANY, and TLC's bound counts every definition
            (
                "an unused LET definition",
                let_in(vec![def("u", &[], x())], Ast::Num(0)),
                Constant,
                State,
            ),
            (
                "a used LET definition",
                let_in(vec![def("u", &[], px())], id("u")),
                Action,
                Action,
            ),
            (
                "a LET operator applied to a variable",
                let_in(
                    vec![def(
                        "f",
                        &["p"],
                        Ast::Bin("+", Box::new(id("p")), Box::new(Ast::Num(1))),
                    )],
                    app("f", vec![x()]),
                ),
                State,
                State,
            ),
            (
                "a LAMBDA's parameter",
                Ast::Lambda(vec!["p".into()], Box::new(id("p"))),
                Constant,
                Constant,
            ),
            (
                "a quantifier over a constant set reading its bound name",
                Ast::Quant(
                    true,
                    vec![warpspec_syntax::lower::Bound {
                        names: vec!["i".into()],
                        tuple: false,
                        set: id("S"),
                        shares_set: false,
                    }],
                    Box::new(eq(id("i"), Ast::Num(1))),
                ),
                Constant,
                Constant,
            ),
            (
                "CHOOSE over a variable",
                Ast::Choose(
                    Box::new(warpspec_syntax::lower::Bound {
                        names: vec!["i".into()],
                        tuple: false,
                        set: x(),
                        shares_set: false,
                    }),
                    Box::new(Ast::Bool(true)),
                ),
                State,
                State,
            ),
            // SANY reads a Java operator's TLA+ definition, TLC's bound its `minLevel`
            (
                "TLCGet, a Java operator above constant",
                app("TLCGet", vec![Ast::Num(0)]),
                Constant,
                State,
            ),
            (
                "IOExec of a state, whose definition reads no parameter",
                app("IOExec", vec![id("x")]),
                Constant,
                State,
            ),
            (
                "PickSuccessor",
                app("PickSuccessor", vec![Ast::Bool(true)]),
                Constant,
                Action,
            ),
            (
                "PickSuccessor of a state, whose definition reads its parameter",
                app("PickSuccessor", vec![id("x")]),
                State,
                Action,
            ),
            // a recursive operator is what it reads besides itself
            (
                "a recursive operator",
                app("Rec", vec![Ast::Num(1)]),
                Action,
                Action,
            ),
            (
                "a definition that is only itself",
                id("Loop"),
                Constant,
                Constant,
            ),
            // a call in another call's argument is no recursion of the outer one
            (
                "a call nested in an argument of the same operator",
                app(
                    "First",
                    vec![app("First", vec![id("N"), px()]), Ast::Bool(true)],
                ),
                Constant,
                Action,
            ),
            (
                "a call nested in an argument of the same operator, reading its action",
                app(
                    "First",
                    vec![app("First", vec![px(), id("N")]), Ast::Bool(true)],
                ),
                Action,
                Action,
            ),
            (
                "-+->",
                Ast::Bin("-+->", Box::new(Ast::Bool(true)), Box::new(Ast::Bool(true))),
                Temporal,
                Temporal,
            ),
            (
                "a named operator an operator applies to an action",
                app("Call", vec![id("Same"), px()]),
                Action,
                Action,
            ),
            (
                "a LAMBDA an operator applies to an action",
                app(
                    "Call",
                    vec![Ast::Lambda(vec!["y".into()], Box::new(id("y"))), px()],
                ),
                Action,
                Action,
            ),
        ];
        for (what, a, sany, tlc) in cases {
            assert_eq!(both(&m, a), (sany, tlc), "{what}");
        }
    }

    #[test]
    fn a_level_kept_from_a_cut_walk_never_hides_what_the_definition_reads() {
        // A == B \/ x', B == A /\ C, C == 0: walking A meets A again inside B, so B's level
        // found there is short of B's own and must not be kept for a later question about B
        let prime_x = Ast::Prime(Box::new(id("x")));
        let defs = [
            def("A", &[], Ast::Or(vec![id("B"), prime_x])),
            def("B", &[], Ast::And(vec![id("A"), id("C")])),
            def("C", &[], Ast::Num(0)),
        ];
        let m = Module {
            vars: ["x"].into_iter().collect(),
            defs: defs.into_iter().map(|d| (d.name.clone(), d)).collect(),
        };
        for sem in [SanyLexical, TlcBound] {
            let mut w = LevelWalk::new(AstHost::new(ModuleLevels(&m)), sem);
            let a: &'static Ast = leak(id("A"));
            let b: &'static Ast = leak(id("B"));
            assert_eq!(w.level(&AstNode::new(a, LexScope::new(()))), Level::Action);
            assert_eq!(w.level(&AstNode::new(b, LexScope::new(()))), Level::Action);
        }
    }

    #[test]
    fn a_walk_nested_past_the_limit_is_temporal() {
        // D0 == D1, D1 == D2, ..., each a distinct definition, deeper than the limit
        let n = MAX_UNFOLD_DEPTH as usize + 2;
        let defs = (0..n).map(|i| {
            let body = if i + 1 == n {
                Ast::Num(0)
            } else {
                id(&format!("D{}", i + 1))
            };
            def(&format!("D{i}"), &[], body)
        });
        let m = Module {
            vars: HashSet::new(),
            defs: defs.map(|d| (d.name.clone(), d)).collect(),
        };
        assert_eq!(both(&m, id("D0")), (Level::Temporal, Level::Temporal));
        assert_eq!(both(&m, id("D5")), (Level::Constant, Level::Constant));
    }

    #[test]
    fn a_definition_calling_another_twice_is_walked_once_per_argument_level() {
        // D0(a) == a, D1(a) == D0(a) /\ D0(a), ...: walking each call's body again would take
        // 2^n steps
        let n = 64;
        let defs = (0..=n).map(|i| {
            let body = if i == 0 {
                id("a")
            } else {
                let call = || app(&format!("D{}", i - 1), vec![id("a")]);
                Ast::And(vec![call(), call()])
            };
            def(&format!("D{i}"), &["a"], body)
        });
        let m = Module {
            vars: ["x"].into_iter().collect(),
            defs: defs.map(|d| (d.name.clone(), d)).collect(),
        };
        let top = format!("D{n}");
        assert_eq!(
            both(&m, app(&top, vec![id("x")])),
            (Level::State, Level::State)
        );
        assert_eq!(
            both(&m, app(&top, vec![id("N")])),
            (Level::Constant, Level::Constant)
        );
    }

    #[test]
    fn chained_zero_arg_let_defs_are_memoized_per_frame() {
        // D0 == base, D1 == D0 + D0, ..., D30 == D29 + D29: without per-frame memoization
        // SanyLexical visits 2^31 nodes
        let chain = |base: Ast| {
            let mut defs = Vec::with_capacity(31);
            defs.push(def("D0", &[], base));
            for i in 1..=30 {
                let prev = format!("D{}", i - 1);
                defs.push(def(
                    &format!("D{i}"),
                    &[],
                    Ast::Bin("+", Box::new(id(&prev)), Box::new(id(&prev))),
                ));
            }
            Ast::Let(defs, Box::new(id("D30")))
        };
        let m = module();
        assert_eq!(
            both(&m, chain(Ast::Num(0))),
            (Level::Constant, Level::Constant)
        );
        assert_eq!(both(&m, chain(id("x"))), (Level::State, Level::State));
    }

    #[test]
    fn parameterized_operator_let_defs_keep_distinct_levels_per_call() {
        // F(p) == LET D == p IN D + D: F(0) and F(x) bind distinct LexFrame ids for D and p
        // and must never collide in LevelWalk::done
        let f_body = Ast::Let(
            vec![def("D", &[], id("p"))],
            Box::new(Ast::Bin("+", Box::new(id("D")), Box::new(id("D")))),
        );
        let m = Module {
            vars: ["x"].into_iter().collect(),
            defs: [(String::from("F"), def("F", &["p"], f_body))]
                .into_iter()
                .collect(),
        };
        let mut w = LevelWalk::new(AstHost::new(ModuleLevels(&m)), SanyLexical);
        let f0: &'static Ast = leak(app("F", vec![Ast::Num(0)]));
        let fx: &'static Ast = leak(app("F", vec![id("x")]));
        let both_sum: &'static Ast = leak(Ast::Bin(
            "+",
            Box::new(app("F", vec![Ast::Num(0)])),
            Box::new(app("F", vec![id("x")])),
        ));
        assert_eq!(
            w.level(&AstNode::new(f0, LexScope::new(()))),
            Level::Constant
        );
        assert_eq!(w.level(&AstNode::new(fx, LexScope::new(()))), Level::State);
        assert_eq!(
            w.level(&AstNode::new(both_sum, LexScope::new(()))),
            Level::State
        );
    }

    #[test]
    fn bound_names_survive_operator_and_let_unfolding() {
        let bound = |name: &str, set: Ast| warpspec_syntax::lower::Bound {
            names: vec![name.into()],
            tuple: false,
            set,
            shares_set: false,
        };
        let m = Module {
            vars: ["v", "s", "x"].into_iter().collect(),
            defs: [(String::from("Id"), def("Id", &["a"], id("a")))]
                .into_iter()
                .collect(),
        };
        // \E v \in S : Id(v) = v with state variable v: unfolding Id(v) must keep v constant
        let quant = Ast::Quant(
            false,
            vec![bound("v", id("S"))],
            Box::new(Ast::Bin(
                "=",
                Box::new(app("Id", vec![id("v")])),
                Box::new(id("v")),
            )),
        );
        assert_eq!(both(&m, quant), (Level::Constant, Level::Constant));

        // [s \in S |-> LET y == s IN y] with state variable s: unfolding y must keep s constant
        let func_let = Ast::FuncCons(
            vec![bound("s", id("S"))],
            Box::new(Ast::Let(vec![def("y", &[], id("s"))], Box::new(id("y")))),
        );
        assert_eq!(both(&m, func_let), (Level::Constant, Level::Constant));

        // inner LET shadowing an outer quantifier variable resolves to the LET's body
        let shadow = Ast::Quant(
            false,
            vec![bound("v", id("S"))],
            Box::new(Ast::Let(vec![def("v", &[], id("x"))], Box::new(id("v")))),
        );
        assert_eq!(both(&m, shadow), (Level::State, Level::State));
    }

    #[test]
    fn chained_parameterized_let_ops_are_memoized_per_frame() {
        // D0(a) == a, D1(a) == D0(a) + D0(a), ..., D30(a) == D29(a) + D29(a): without
        // per-frame memoization on LexBinding::Op, SanyLexical visits 2^31 nodes
        let chain = |arg: Ast| {
            let mut defs = Vec::with_capacity(31);
            defs.push(def("D0", &["a"], id("a")));
            for i in 1..=30 {
                let prev = format!("D{}", i - 1);
                defs.push(def(
                    &format!("D{i}"),
                    &["a"],
                    Ast::Bin(
                        "+",
                        Box::new(app(&prev, vec![id("a")])),
                        Box::new(app(&prev, vec![id("a")])),
                    ),
                ));
            }
            Ast::Let(defs, Box::new(app("D30", vec![arg])))
        };
        let m = module();
        assert_eq!(
            both(&m, chain(Ast::Num(0))),
            (Level::Constant, Level::Constant)
        );
        assert_eq!(both(&m, chain(id("x"))), (Level::State, Level::State));

        // F(p) == LET D(a) == p + a IN D(0) + D(1): F(0) and F(x) get distinct LexFrame ids
        // for D so F(0)'s constant memo never collides with F(x)'s state level
        let f_body = Ast::Let(
            vec![def(
                "D",
                &["a"],
                Ast::Bin("+", Box::new(id("p")), Box::new(id("a"))),
            )],
            Box::new(Ast::Bin(
                "+",
                Box::new(app("D", vec![Ast::Num(0)])),
                Box::new(app("D", vec![Ast::Num(1)])),
            )),
        );
        let m2 = Module {
            vars: ["x"].into_iter().collect(),
            defs: [(String::from("F"), def("F", &["p"], f_body))]
                .into_iter()
                .collect(),
        };
        let mut w = LevelWalk::new(AstHost::new(ModuleLevels(&m2)), SanyLexical);
        let f0: &'static Ast = leak(app("F", vec![Ast::Num(0)]));
        let fx: &'static Ast = leak(app("F", vec![id("x")]));
        let both_sum: &'static Ast = leak(Ast::Bin(
            "+",
            Box::new(app("F", vec![Ast::Num(0)])),
            Box::new(app("F", vec![id("x")])),
        ));
        assert_eq!(
            w.level(&AstNode::new(f0, LexScope::new(()))),
            Level::Constant
        );
        assert_eq!(w.level(&AstNode::new(fx, LexScope::new(()))), Level::State);
        assert_eq!(
            w.level(&AstNode::new(both_sum, LexScope::new(()))),
            Level::State
        );
    }

    #[test]
    fn let_frame_visibility_handles_recursion_function_app_and_shadowing() {
        let rec_def = |name: &str, params: &[&str], body: Ast| {
            Arc::new(Def {
                name: name.into(),
                params: params.iter().map(|s| (*s).into()).collect(),
                op_arity: vec![0; params.len()],
                body,
                in_recursive: true,
                origin: None,
                instance: Default::default(),
            })
        };

        // recursive LET RECURSIVE s(_) with root VARIABLE s: s(2) is Constant, s(v) is State
        let s_def = rec_def(
            "s",
            &["n"],
            Ast::If(
                Box::new(Ast::Bin("=", Box::new(id("n")), Box::new(Ast::Num(0)))),
                Box::new(Ast::Num(0)),
                Box::new(app(
                    "s",
                    vec![Ast::Bin("-", Box::new(id("n")), Box::new(Ast::Num(1)))],
                )),
            ),
        );
        let m_rec = Module {
            vars: ["v", "s"].into_iter().collect(),
            defs: HashMap::new(),
        };
        assert_eq!(
            both(
                &m_rec,
                Ast::Let(vec![s_def.clone()], Box::new(app("s", vec![Ast::Num(2)])))
            ),
            (Level::Constant, Level::Constant)
        );
        assert_eq!(
            both(
                &m_rec,
                Ast::Let(vec![s_def], Box::new(app("s", vec![id("v")])))
            ),
            (Level::State, Level::State)
        );

        // mutually recursive LET RECURSIVE f(_), g(_) with root VARIABLE f, g -> Constant
        let f_def = rec_def("f", &["n"], app("g", vec![id("n")]));
        let g_def = rec_def("g", &["n"], app("f", vec![id("n")]));
        let m_mutual = Module {
            vars: ["f", "g"].into_iter().collect(),
            defs: HashMap::new(),
        };
        assert_eq!(
            both(
                &m_mutual,
                Ast::Let(vec![f_def, g_def], Box::new(app("f", vec![Ast::Num(0)])))
            ),
            (Level::Constant, Level::Constant)
        );

        // recursive LET function (iter!app + iter) with root iter!app referencing VARIABLE v
        let iter_app = format!("iter{}", warpspec_syntax::lower::FUNCTION_APP);
        let let_iter_app = def(
            &iter_app,
            &["n"],
            Ast::If(
                Box::new(Ast::Bin("=", Box::new(id("n")), Box::new(Ast::Num(0)))),
                Box::new(Ast::Num(0)),
                Box::new(app(
                    &iter_app,
                    vec![Ast::Bin("-", Box::new(id("n")), Box::new(Ast::Num(1)))],
                )),
            ),
        );
        let let_iter = def("iter", &[], app(&iter_app, vec![Ast::Num(2)]));
        let root_iter_app = def(
            &iter_app,
            &["n"],
            Ast::Bin("+", Box::new(id("v")), Box::new(id("n"))),
        );
        let m_fn = Module {
            vars: ["v"].into_iter().collect(),
            defs: [(iter_app, root_iter_app)].into_iter().collect(),
        };
        assert_eq!(
            both(
                &m_fn,
                Ast::Let(vec![let_iter_app, let_iter], Box::new(id("iter")))
            ),
            (Level::Constant, Level::Constant)
        );

        // non-recursive LET x == x + 1 IN x with root VARIABLE x does not self-bind under
        // SanyLexical -> State (TlcBound binds all LET names as constants when walking defs)
        let m_x = module();
        assert_eq!(
            both(
                &m_x,
                Ast::Let(
                    vec![def(
                        "x",
                        &[],
                        Ast::Bin("+", Box::new(id("x")), Box::new(Ast::Num(1)))
                    )],
                    Box::new(id("x")),
                )
            ),
            (Level::State, Level::Constant)
        );

        // non-recursive LET A == B, B == x IN A with outer constant B and VARIABLE x -> Constant
        // under SanyLexical (TlcBound counts every LET definition, so B == x makes it State)
        let m_ab = Module {
            vars: ["x"].into_iter().collect(),
            defs: [(String::from("B"), def("B", &[], Ast::Num(0)))]
                .into_iter()
                .collect(),
        };
        assert_eq!(
            both(
                &m_ab,
                Ast::Let(
                    vec![def("A", &[], id("B")), def("B", &[], id("x"))],
                    Box::new(id("A")),
                )
            ),
            (Level::Constant, Level::State)
        );
        // expanded nested LET INSTANCE copies (with origin or non-Plain InstanceRole) are
        // appended after the enclosing module's definitions, so earlier defs must see them
        let inst_arg = Arc::new(Def {
            name: "I!Arg".into(),
            params: vec![],
            op_arity: vec![],
            body: Ast::If(
                Box::new(Ast::Bool(true)),
                Box::new(Ast::Num(0)),
                Box::new(id("I!J!Val")),
            ),
            in_recursive: false,
            origin: Some(("Mid".into(), "Arg".into())),
            instance: warpspec_syntax::lower::InstanceRole::Plain,
        });
        let nested_val_origin = Arc::new(Def {
            name: "I!J!Val".into(),
            params: vec![],
            op_arity: vec![],
            body: id("x"),
            in_recursive: false,
            origin: Some(("Leaf".into(), "Val".into())),
            instance: warpspec_syntax::lower::InstanceRole::Plain,
        });
        let nested_val_sub = Arc::new(Def {
            name: "I!J!Val".into(),
            params: vec![],
            op_arity: vec![],
            body: id("x"),
            in_recursive: false,
            origin: None,
            instance: warpspec_syntax::lower::InstanceRole::SubstitutedCopy,
        });
        assert_eq!(
            both(
                &m_x,
                Ast::Let(
                    vec![inst_arg.clone(), nested_val_origin],
                    Box::new(id("I!Arg"))
                )
            ),
            (Level::State, Level::State)
        );
        assert_eq!(
            both(
                &m_x,
                Ast::Let(vec![inst_arg, nested_val_sub], Box::new(id("I!Arg")))
            ),
            (Level::State, Level::State)
        );
    }

    #[test]
    fn ranks_round_trip() {
        for l in [
            Level::Constant,
            Level::State,
            Level::Action,
            Level::Temporal,
        ] {
            assert_eq!(from_rank(rank(l)), l);
        }
        assert_eq!(from_rank(9), Level::Temporal);
    }
}
