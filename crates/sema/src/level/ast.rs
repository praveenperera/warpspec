//! The level walk over the lowered syntax tree, in an engine's own scope

use super::walk::{Form, LevelHost, Unfold, level_of};
use super::{Level, LevelSemantics};
use std::marker::PhantomData;
use std::sync::Arc;
use warpspec_syntax::lower::{Ast, Def, Name};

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
