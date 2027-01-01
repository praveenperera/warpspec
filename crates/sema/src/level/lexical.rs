//! The names a walk binds as it unfolds calls and LETs, and the levels of one module's trees

use super::ast::{AstLevelContext, Resolved, ast_level};
use super::java::JavaOp;
use super::walk::reads_by_args;
use super::{Level, LevelSemantics};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use warpspec_syntax::lower::{Ast, Def, Name};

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

pub(super) struct LexFrame<'a, R> {
    id: u64,
    kind: LexFrameKind<'a, R>,
    up: Option<Rc<LexFrame<'a, R>>>,
}

pub(super) enum LexFrameKind<'a, R> {
    Single { name: &'a str, b: LexBinding<'a, R> },
    Let { defs: &'a [Arc<Def>], limit: usize },
}

static NEXT_FRAME_ID: AtomicU64 = AtomicU64::new(1);

fn next_frame_id() -> u64 {
    NEXT_FRAME_ID.fetch_add(1, Ordering::Relaxed)
}

pub(super) enum LexBinding<'a, R> {
    /// A parameter of a body [`LevelSemantics::TlcBound`] reads, a constant there
    Constant,
    /// A parameter bound to its argument, read in its scope
    Lazy(&'a Ast, LexScope<'a, R>),
}

pub(super) fn key(a: &Ast) -> usize {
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
