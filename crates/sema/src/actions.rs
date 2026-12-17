//! The actions TLC splits a next-state relation into (`Tool.getActions`), one walk every engine
//! shares
//!
//! TLC splits Next once, at startup, into the ordered list of actions it then asks for
//! successors one by one. The list sets how many states TLC generates (an action reached twice
//! generates its successors twice), which action a step is named by in a trace and in the
//! coverage report, and in which order successors are found. These are TLC's rules, read from
//! `tlc2.tool.impl.Tool.getActions` and `getActionsAppl` in `tla2tools.jar`:
//!
//! - A label `L :: A` and a LET are passed through: the split goes on in the body, under the
//!   same name. A disjunction is split into its disjuncts, left to right.
//! - `\E x \in S : A` with bounded domains: TLC evaluates the domains with no state. With an
//!   empty domain the `\E` is one action; otherwise the body is split once per binding, the
//!   first bound name varying fastest (`ContextEnumerator`). If anything throws, from the
//!   domains to the deepest split of the body, every action the `\E` added is dropped and the
//!   `\E` is one action.
//! - A name or a call of an operator TLC holds as a definition (`lookup` finds an `OpDefNode`)
//!   is unfolded when SANY levels every argument constant: the arguments are evaluated with no
//!   state, bound to the parameters, and the body is split under the operator's name. If an
//!   argument is not constant, or anything throws while the call is unfolded, the call is one
//!   action named by the operator as written. A throw does not drop what the unfolding already
//!   added, so those actions stay and the whole call is added after them.
//! - A body wrapped in an INSTANCE's substitutions (a `SubstInNode` with at least one
//!   substitution) is one action under the current name, possibly unnamed.
//! - A name TLC holds a value for (a constant definition it computed at startup, a cfg `=`
//!   value, an operator implemented in Java, or TRUE, FALSE, BOOLEAN or STRING) is one
//!   action named by the operator as written.
//!   If what is written is no definition at all (a variable, a declared constant, a parameter,
//!   a bound name), TLC's cast to `OpDefNode` throws a `ClassCastException`. An operator
//!   parameter is one of these: the argument it holds is an operator value, never unfolded.
//! - Any other form of the language (a conjunction, IF, CASE, `\A`, an unbounded `\E`, `=`,
//!   `[A]_v`, ...) is one action under the current name. A number or a string throws
//!   ("The next state relation is not a boolean expression").
//!
//! A throw no handler catches fails TLC at startup, which [`split`] reports as
//! [`SplitError::Throws`]. Warpspec refuses calls beyond its conservative recursion cap
//! ([`MAX_SPLIT_DEPTH`], [`Refusal::TooDeep`]). TLC catches a JVM stack overflow at a
//! machine-dependent depth and can retain a partial split.
//!
//! Each engine answers what the rules ask of its own representation through [`ActionHost`]:
//! what a name stands for, SANY's level of an argument, and the values TLC computes while it
//! splits.

use std::sync::Arc;

use warpspec_syntax::lower::{Ast, Bound, Def, UNBOUNDED};

use crate::level::{Level, MAX_SPLIT_DEPTH};
use crate::scopes::SymKind;
use crate::spec_processor::{OverrideKind, ResolvedOverride};

/// What an engine tells the shared split about its own scopes and values
pub trait ActionHost<'a> {
    /// The engine's scope: what each name in reach stands for, with the values the split bound
    /// (TLC's `Context`)
    type Env: Clone;
    /// A value TLC computes while it splits: an argument, or a member of a `\E` domain
    type Value: Clone;
    /// A definition's identity (TLC's `OpDefNode`), which names actions
    type Op: Clone;
    /// Why an evaluation failed
    type Fault;
    /// A resettable cursor over one bound's domain
    type Domain;

    /// Maximum actions plus copied path steps, including work later rolled back
    const MAX_SPLIT_WORK: usize = 1_000_000;

    /// What `name` stands for in `env`, as TLC's `Tool.lookup(opNode, con, false)` finds it
    /// after the cfg and Java overrides are installed
    fn lookup(
        &self,
        site: &'a Ast,
        name: &'a str,
        env: &Self::Env,
    ) -> Lookup<'a, Self::Env, Self::Op>;

    /// SANY's level of the argument `arg` read in `env` (`ExprOrOpArgNode.getLevel`, the
    /// [`crate::level::LevelSemantics::SanyLexical`] walk): a parameter or a bound name is
    /// constant whatever value it holds, a LET definition is the level of its body, and an
    /// operator passed as an argument is the level of its definition
    fn level(&self, arg: &'a Ast, env: &Self::Env) -> Level;

    /// The value of the argument `arg` in `env` with no state, as TLC evaluates it at startup
    /// (`Tool.eval(arg, con, TLCState.Empty)`). An argument naming an operator evaluates to an
    /// operator value, not a definition, so the parameter bound to it is [`Lookup::Opaque`]
    /// with [`Written::NotDefinition`]: TLC keeps a call of it whole and its cast throws
    fn eval(
        &mut self,
        arg: &'a Ast,
        env: &Self::Env,
    ) -> Result<Self::Value, HostError<Self::Fault>>;

    /// Evaluate sets without state in source order, once per shared set (`x, y \in S`),
    /// and return an independent cursor per bound without pulling members (`Tool.contexts`)
    fn domains(
        &mut self,
        bounds: &'a [Bound],
        env: &Self::Env,
    ) -> Result<Vec<Self::Domain>, HostError<Self::Fault>>;

    /// Pull the next member, including any filter effects, or None at exhaustion
    fn next_member(
        &mut self,
        domain: &mut Self::Domain,
    ) -> Result<Option<Self::Value>, HostError<Self::Fault>>;

    /// Rewind the cursor without evaluating the set expression again
    fn reset(&mut self, domain: &mut Self::Domain) -> Result<(), HostError<Self::Fault>>;

    /// `env` with the name or names of `bound` bound to `value`, a tuple `<<x, y>>` taking its
    /// components; a value of the wrong shape for a tuple throws, as TLC asserts it
    fn bind(
        &mut self,
        env: &Self::Env,
        bound: &'a Bound,
        value: Self::Value,
    ) -> Result<Self::Env, HostError<Self::Fault>>;

    /// `env` with the LET definitions `defs` in scope
    fn bind_let(&self, env: &Self::Env, defs: &'a [Arc<Def>]) -> Self::Env;

    /// The scope `callee`'s body is read in when called with `args`: the callee's own scope
    /// ([`Callee::env`]) with each parameter bound to its argument's value
    fn bind_args(
        &self,
        callee: &Callee<'a, Self::Env, Self::Op>,
        args: &[Self::Value],
    ) -> Self::Env;
}

/// An evaluation that failed while TLC splits
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum HostError<F> {
    /// TLC throws here too, so a `\E` or an unfolded call around it keeps its split whole
    Throws(F),
    /// The engine cannot compute what TLC would, so the split stops ([`SplitError::Refused`])
    Refuses(F),
}

/// What a name stands for to the split, as TLC's `lookup` finds it
#[derive(Clone, Debug)]
pub enum Lookup<'a, E, O> {
    /// A definition TLC may unfold: the module's, a LET's, or the one a cfg `<-` puts in the
    /// name's place
    Def(Callee<'a, E, O>),
    /// Anything else that is not a built-in: a definition TLC holds a value for (a constant
    /// definition it computed at startup, a cfg `=` value, an operator implemented in Java), a
    /// variable, a declared constant, or a parameter or bound name with a value, an operator
    /// parameter included. TRUE, FALSE, BOOLEAN and STRING are opaque definitions with
    /// their own names, not operators with built-in opcodes
    Opaque(Written<O>),
    /// An operator with a nonzero `BuiltInOPs.getOpCode`, such as `=` or `\in`.
    /// TLC keeps it whole under the current name, unlike a Java override such as `<`
    BuiltIn,
}

/// What the name a call is written with is to TLC, which casts it to an `OpDefNode` to name an
/// action that keeps the call whole
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Written<O> {
    /// A definition, which names the action
    Definition(O),
    /// A variable, a declared constant, a formal or operator parameter, or a bound name: the
    /// cast throws a `ClassCastException`
    NotDefinition,
}

impl<O> Written<O> {
    /// What a name of kind `kind` in a module's scope is to TLC, `op` its identity
    pub fn declared(kind: SymKind, op: O) -> Self {
        match kind {
            SymKind::Definition => Written::Definition(op),
            SymKind::Constant | SymKind::Variable => Written::NotDefinition,
        }
    }
}

/// A definition [`Lookup::Def`] found, which TLC unfolds where the call's arguments are constant
#[derive(Clone, Debug)]
pub struct Callee<'a, E, O> {
    /// The name as written in the call, which names the action when TLC keeps the call whole
    pub written: Written<O>,
    /// The definition `lookup` found, which names the actions split from its body: the
    /// written one, or the one a cfg `<-` puts in its place
    pub def: O,
    /// The definition's parameters
    pub params: &'a [String],
    /// The definition's body
    pub body: Body<'a>,
    /// The scope the body reads its free names in
    pub env: E,
}

/// A definition's body as SANY builds it
#[derive(Clone, Copy, Debug)]
pub enum Body<'a> {
    /// The body as written, or wrapped in substitutions of which there are none
    Plain(&'a Ast),
    /// The body an INSTANCE copied and wrapped in its substitutions (a `SubstInNode` or
    /// `APSubstInNode` with at least one), which TLC never splits. SANY substitutes every
    /// constant and variable of the instantiated module, so an INSTANCE of a module that
    /// declares any copies its definitions this way
    Substituted(&'a Ast),
}

/// What the cfg or a Java method makes a name to the split, where `SpecProcessor` resolved the
/// name to `r`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Overridden<D> {
    /// A value or a Java method: [`Lookup::Opaque`]
    Opaque,
    /// `X <- Y`: [`Lookup::Def`] of the root module's `Y`, with `X` as [`Callee::written`]
    Replaced(D),
    /// The declaration as the spec wrote it
    AsWritten,
}

impl<D> Overridden<D> {
    /// Resolve a replacement through TLC's installed root table. Return Some for a
    /// definition and None for a value or Java method
    pub fn of(r: &ResolvedOverride, definition: impl FnOnce(&str) -> Option<D>) -> Self {
        match r {
            ResolvedOverride::Cfg(e) => match &e.kind {
                OverrideKind::Value(_) => Overridden::Opaque,
                OverrideKind::Replace(y) => {
                    definition(y).map_or(Overridden::Opaque, Overridden::Replaced)
                }
            },
            ResolvedOverride::JavaStandard { .. } => Overridden::Opaque,
            ResolvedOverride::SpecBody => Overridden::AsWritten,
        }
    }
}

/// A step the split took on its way to an action, outermost first
#[derive(Clone, Debug)]
pub enum Step<'a, V, O> {
    /// Into the body of a label `L :: A`
    Label,
    /// Into the body of a LET with these definitions
    Let(&'a [Arc<Def>]),
    /// Into disjunct `index` of a disjunction of `of` disjuncts
    Disjunct { index: usize, of: usize },
    /// Into the body of a `\E`, under its `index`th binding: `values` holds one value per
    /// bound, in the order written
    Exists {
        bounds: &'a [Bound],
        index: usize,
        values: Vec<V>,
    },
    /// Into the body of the definition `op`, called with the values `args`
    Call { op: O, args: Vec<V> },
}

/// Why the split stopped at an action
#[derive(Clone, Debug)]
pub enum Stop<F> {
    /// A form of the language TLC never splits: a conjunction, IF, CASE, `\A`, an unbounded
    /// `\E`, `=`, a prime, `[A]_v`, and so on
    Form,
    /// A name TLC never unfolds ([`Lookup::Opaque`]): the call, named as written
    Opaque,
    /// A call whose argument `index` (the first) SANY levels above constant: the call, named as
    /// written
    StateArgument { index: usize },
    /// A call whose unfolding threw: the call, named as written
    CallThrew(CallThrew<F>),
    /// A body wrapped in an INSTANCE's substitutions ([`Body::Substituted`])
    Substituted,
    /// A `\E` with an empty domain
    EmptyDomain,
    /// A `\E` whose domains, bindings or split threw: every action its split added is dropped
    ExistsThrew(Thrown<F>),
}

impl<F> Stop<F> {
    /// Whether the action is a call kept whole, named by the operator as written rather than
    /// by the definition the split was in
    pub fn whole_call(&self) -> bool {
        matches!(
            self,
            Stop::Opaque | Stop::StateArgument { .. } | Stop::CallThrew(_)
        )
    }

    /// What TLC caught to keep this action whole, if it caught anything
    pub fn caught(&self) -> Option<&Thrown<F>> {
        match self {
            Stop::CallThrew(
                CallThrew::Argument { thrown, .. } | CallThrew::Body { thrown, .. },
            )
            | Stop::ExistsThrew(thrown) => Some(thrown),
            _ => None,
        }
    }
}

/// Where the unfolding of a call threw
#[derive(Clone, Debug)]
pub enum CallThrew<F> {
    /// Evaluating argument `index`, before the body was split
    Argument { index: usize, thrown: Thrown<F> },
    /// Splitting the body, after it added `kept` actions, which stay in the list before this
    /// one: their successors are generated again by the whole call
    Body { kept: usize, thrown: Thrown<F> },
}

/// What TLC throws while it splits
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Thrown<F> {
    /// An evaluation threw
    Eval(F),
    /// A name that is no definition was kept whole as an action: TLC's cast to `OpDefNode`
    /// throws a `ClassCastException`
    NotDefinition { name: String },
    /// A number, a string or `@` stands as an action: "The next state relation is not a
    /// boolean expression"
    NotBoolean,
}

impl<F> Thrown<F> {
    /// Diagnostic for an uncaught failure while TLC constructs the next-state actions
    pub fn message(&self, eval: impl FnOnce(&F) -> String) -> String {
        match self {
            Self::NotDefinition { name } => {
                format!("java.lang.ClassCastException: {name} is not an operator definition")
            }
            Self::NotBoolean => "The next state relation is not a boolean expression".into(),
            Self::Eval(f) => eval(f),
        }
    }
}

/// One action of the split (TLC's `Action`)
#[derive(Clone, Debug)]
pub struct Action<'a, E, V, O, F> {
    /// The expression the action evaluates (`Action.pred`): a disjunct, a call kept whole, an
    /// INSTANCE's body, a `\E` kept whole
    pub pred: &'a Ast,
    /// The scope it evaluates `pred` in (`Action.con`)
    pub env: E,
    /// The definition naming it (`Action.getOpDef`), absent for an unnamed SPECIFICATION action
    pub name: Option<O>,
    /// The steps taken to reach it, outermost first, which tell apart two actions of one name
    pub path: Vec<Step<'a, V, O>>,
    /// Why the split stopped here
    pub stop: Stop<F>,
}

impl<'a, E, V, O: PartialEq, F> Action<'a, E, V, O, F> {
    /// The nearest bindings of the naming definition's formals, by definition identity.
    /// A recursive call kept whole can still see an enclosing call's bindings
    pub fn name_args(&self) -> Option<&[V]> {
        let name = self.name.as_ref()?;
        self.path.iter().rev().find_map(|s| match s {
            Step::Call { op, args } if op == name => Some(args.as_slice()),
            _ => None,
        })
    }
}

/// An [`Action`] of the host `H`
pub type HostAction<'a, H> = Action<
    'a,
    <H as ActionHost<'a>>::Env,
    <H as ActionHost<'a>>::Value,
    <H as ActionHost<'a>>::Op,
    <H as ActionHost<'a>>::Fault,
>;

/// Why the split of a next-state relation failed
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SplitError<F> {
    /// TLC throws this with no handler around it and fails at startup
    Throws(Thrown<F>),
    /// The split cannot follow TLC
    Refused(Refusal<F>),
}

/// Why the split cannot follow TLC
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal<F> {
    /// The call exceeds warpspec's conservative depth limit, not the JVM stack limit
    TooDeep { name: String },
    /// Copying another action and its path would exceed the host's work limit
    WorkLimit { limit: usize },
    /// The host did not provide exactly one cursor per bound
    DomainCount { bounds: usize, domains: usize },
    /// A previously nonempty cursor had no first member after reset
    EmptyAfterReset { index: usize },
    /// A call with a number of arguments other than its definition's parameters
    Arity {
        name: String,
        params: usize,
        args: usize,
    },
    /// `LET I == INSTANCE M IN ...` not yet expanded into a LET of definitions
    UnexpandedInstance,
    /// The engine cannot compute what TLC would
    Host(F),
}

/// TLC's actions for the next-state relation `next` read in `env`, in TLC's order; an action no
/// definition inside `next` names inherits `name` (Some for NEXT, None for SPECIFICATION)
pub fn split<'a, H: ActionHost<'a>>(
    host: &mut H,
    next: Body<'a>,
    env: &H::Env,
    name: Option<H::Op>,
) -> Result<Vec<HostAction<'a, H>>, SplitError<H::Fault>> {
    let mut walk = Walk {
        host,
        remaining: H::MAX_SPLIT_WORK,
        out: Vec::new(),
        path: Vec::new(),
    };
    match walk.body(next, env, &name, 0) {
        Ok(()) => Ok(walk.out),
        Err(Abort::Throw(t)) => Err(SplitError::Throws(t)),
        Err(Abort::Refuse(r)) => Err(SplitError::Refused(r)),
    }
}

/// How a step of the split ended early: a throw, which TLC's handlers catch, or a refusal,
/// which none does
enum Abort<F> {
    Throw(Thrown<F>),
    Refuse(Refusal<F>),
}

/// How the unfolding of a call ended early: a throw its handler catches, or a refusal
enum Unfolding<F> {
    Threw(CallThrew<F>),
    Refused(Refusal<F>),
}

impl<F> From<HostError<F>> for Abort<F> {
    fn from(e: HostError<F>) -> Self {
        match e {
            HostError::Throws(f) => Abort::Throw(Thrown::Eval(f)),
            HostError::Refuses(f) => Abort::Refuse(Refusal::Host(f)),
        }
    }
}

struct Walk<'a, 'h, H: ActionHost<'a>> {
    host: &'h mut H,
    remaining: usize,
    out: Vec<HostAction<'a, H>>,
    path: Vec<Step<'a, H::Value, H::Op>>,
}

type Done<F> = Result<(), Abort<F>>;

impl<'a, H: ActionHost<'a>> Walk<'a, '_, H> {
    fn body(
        &mut self,
        body: Body<'a>,
        env: &H::Env,
        name: &Option<H::Op>,
        depth: u32,
    ) -> Done<H::Fault> {
        match body {
            Body::Plain(e) => self.actions(e, env, name, depth),
            Body::Substituted(e) => self.push(e, env, name.clone(), Stop::Substituted),
        }
    }

    /// `Tool.getActions`
    fn actions(
        &mut self,
        e: &'a Ast,
        env: &H::Env,
        name: &Option<H::Op>,
        depth: u32,
    ) -> Done<H::Fault> {
        match e {
            Ast::Label(body) => self.under(Step::Label, |w| w.actions(body, env, name, depth)),
            Ast::Let(defs, body) => {
                let env = self.host.bind_let(env, defs);
                self.under(Step::Let(defs), |w| w.actions(body, &env, name, depth))
            }
            Ast::LetInstance(..) => Err(Abort::Refuse(Refusal::UnexpandedInstance)),
            Ast::Or(xs) => {
                for (index, x) in xs.iter().enumerate() {
                    let step = Step::Disjunct {
                        index,
                        of: xs.len(),
                    };
                    self.under(step, |w| w.actions(x, env, name, depth))?;
                }
                Ok(())
            }
            Ast::Quant(false, bounds, body) if !bounds.iter().any(unbounded) => {
                self.exists(e, bounds, body, env, name, depth)
            }
            Ast::Bool(value) => {
                let n = if *value { "TRUE" } else { "FALSE" };
                self.call(e, n, std::iter::empty(), env, name, depth)
            }
            Ast::Ident(n) => self.call(e, n, std::iter::empty(), env, name, depth),
            Ast::Apply(n, args) => self.call(e, n, args.iter(), env, name, depth),
            Ast::Bin(op, l, r) => self.call(
                e,
                op,
                [l.as_ref(), r.as_ref()].into_iter(),
                env,
                name,
                depth,
            ),
            Ast::Neg(arg) => self.call(e, "-.", std::iter::once(arg.as_ref()), env, name, depth),
            Ast::Num(_) | Ast::Str(_) | Ast::At | Ast::Lambda(..) => {
                Err(Abort::Throw(Thrown::NotBoolean))
            }
            _ => self.push(e, env, name.clone(), Stop::Form),
        }
    }

    /// The `\E` arm of `Tool.getActionsAppl`, whose handler drops what the `\E` added and keeps
    /// it whole on any throw
    fn exists(
        &mut self,
        e: &'a Ast,
        bounds: &'a [Bound],
        body: &'a Ast,
        env: &H::Env,
        name: &Option<H::Op>,
        depth: u32,
    ) -> Done<H::Fault> {
        let mark = self.out.len();
        match self.exists_split(e, bounds, body, env, name, depth) {
            Err(Abort::Throw(t)) => {
                self.out.truncate(mark);
                self.push(e, env, name.clone(), Stop::ExistsThrew(t))
            }
            done => done,
        }
    }

    fn exists_split(
        &mut self,
        e: &'a Ast,
        bounds: &'a [Bound],
        body: &'a Ast,
        env: &H::Env,
        name: &Option<H::Op>,
        depth: u32,
    ) -> Done<H::Fault> {
        let mut domains = self.host.domains(bounds, env)?;
        if domains.len() != bounds.len() {
            return Err(Abort::Refuse(Refusal::DomainCount {
                bounds: bounds.len(),
                domains: domains.len(),
            }));
        }
        let mut current = Vec::with_capacity(bounds.len());
        for domain in &mut domains {
            let Some(value) = self.host.next_member(domain)? else {
                return self.push(e, env, name.clone(), Stop::EmptyDomain);
            };
            current.push(value);
        }
        let mut index = 0;
        loop {
            let mut inner = env.clone();
            for (bound, value) in bounds.iter().zip(&current) {
                inner = self.host.bind(&inner, bound, value.clone())?;
            }
            let step = Step::Exists {
                bounds,
                index,
                values: current.clone(),
            };
            // the ContextEnumerator advances before returning the binding to getActions
            let mut more = false;
            for (i, domain) in domains.iter_mut().enumerate() {
                if let Some(value) = self.host.next_member(domain)? {
                    current[i] = value;
                    more = true;
                    break;
                }
                if i + 1 < bounds.len() {
                    self.host.reset(domain)?;
                    current[i] = self
                        .host
                        .next_member(domain)?
                        .ok_or(Abort::Refuse(Refusal::EmptyAfterReset { index: i }))?;
                }
            }
            self.under(step, |w| w.actions(body, &inner, name, depth))?;
            if !more {
                return Ok(());
            }
            index += 1;
        }
    }

    /// The user-operator arm of `Tool.getActionsAppl`: `e` is a call of `n` with `args`
    fn call(
        &mut self,
        e: &'a Ast,
        n: &'a str,
        args: impl ExactSizeIterator<Item = &'a Ast> + Clone,
        env: &H::Env,
        name: &Option<H::Op>,
        depth: u32,
    ) -> Done<H::Fault> {
        let (written, stop) = match self.host.lookup(e, n, env) {
            Lookup::BuiltIn => {
                return self.push(e, env, name.clone(), Stop::Form);
            }
            Lookup::Opaque(written) => (written, Stop::Opaque),
            Lookup::Def(callee) => {
                if callee.params.len() != args.len() {
                    return Err(Abort::Refuse(Refusal::Arity {
                        name: n.to_string(),
                        params: callee.params.len(),
                        args: args.len(),
                    }));
                }
                let state = args
                    .clone()
                    .position(|a| self.host.level(a, env) != Level::Constant);
                let stop = match state {
                    Some(index) => Stop::StateArgument { index },
                    None => match self.unfold(n, args, env, &callee, depth) {
                        Ok(()) => return Ok(()),
                        Err(Unfolding::Refused(r)) => return Err(Abort::Refuse(r)),
                        Err(Unfolding::Threw(t)) => Stop::CallThrew(t),
                    },
                };
                (callee.written, stop)
            }
        };
        match written {
            Written::Definition(op) => self.push(e, env, Some(op), stop),
            Written::NotDefinition => Err(Abort::Throw(Thrown::NotDefinition {
                name: n.to_string(),
            })),
        }
    }

    /// The unfolding of a call to `callee`, inside TLC's handler: what it throws comes back as
    /// where it threw, with the actions it added left in place, as TLC leaves them
    fn unfold(
        &mut self,
        n: &'a str,
        args: impl ExactSizeIterator<Item = &'a Ast>,
        env: &H::Env,
        callee: &Callee<'a, H::Env, H::Op>,
        depth: u32,
    ) -> Result<(), Unfolding<H::Fault>> {
        let mut values = Vec::with_capacity(args.len());
        for (index, a) in args.enumerate() {
            match self.host.eval(a, env) {
                Ok(v) => values.push(v),
                Err(HostError::Refuses(f)) => return Err(Unfolding::Refused(Refusal::Host(f))),
                Err(HostError::Throws(f)) => {
                    return Err(Unfolding::Threw(CallThrew::Argument {
                        index,
                        thrown: Thrown::Eval(f),
                    }));
                }
            }
        }
        if depth > MAX_SPLIT_DEPTH {
            return Err(Unfolding::Refused(Refusal::TooDeep {
                name: n.to_string(),
            }));
        }
        let mark = self.out.len();
        let inner = self.host.bind_args(callee, &values);
        let step = Step::Call {
            op: callee.def.clone(),
            args: values,
        };
        let done = self.under(step, |w| {
            w.body(callee.body, &inner, &Some(callee.def.clone()), depth + 1)
        });
        done.map_err(|a| match a {
            Abort::Throw(thrown) => Unfolding::Threw(CallThrew::Body {
                kept: self.out.len() - mark,
                thrown,
            }),
            Abort::Refuse(r) => Unfolding::Refused(r),
        })
    }

    /// `f` with `step` on the path
    fn under(
        &mut self,
        step: Step<'a, H::Value, H::Op>,
        f: impl FnOnce(&mut Self) -> Done<H::Fault>,
    ) -> Done<H::Fault> {
        self.path.push(step);
        let done = f(self);
        self.path.pop();
        done
    }

    fn push(
        &mut self,
        pred: &'a Ast,
        env: &H::Env,
        name: Option<H::Op>,
        stop: Stop<H::Fault>,
    ) -> Done<H::Fault> {
        self.remaining = self
            .remaining
            .checked_sub(1 + self.path.len())
            .ok_or(Abort::Refuse(Refusal::WorkLimit {
                limit: H::MAX_SPLIT_WORK,
            }))?;
        self.out.push(Action {
            pred,
            env: env.clone(),
            name,
            path: self.path.clone(),
            stop,
        });
        Ok(())
    }
}

fn unbounded(b: &Bound) -> bool {
    matches!(&b.set, Ast::Ident(n) if n == UNBOUNDED)
}
