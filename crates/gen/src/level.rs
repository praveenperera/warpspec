//! What a name stands for, in the generator's scopes, to the level rules every engine shares
//! ([`warpspec_sema::level`])
//!
//! TLC asks SANY's level where it splits the SPECIFICATION and translates a PROPERTY
//! (`Specs.getLevel`), and its own bound on the level (`getLevelBound`) where it decides
//! what it evaluates once: at startup, as a constant part of a PROPERTY, or as an IF's guard
//! in one. [`Levels`] answers either for a formula read in a scope of the evaluator's

use std::rc::Rc;

use warpspec_sema::level::{
    AstHost, AstLevelContext, AstNode, Global, JavaOp, LevelWalk, LexScope, ModuleNames, Resolved,
    ast_level, reads_by_args,
};
use warpspec_syntax::lower::{Ast, Def};

pub use warpspec_sema::level::{Level, LevelSemantics};

use crate::stage::{Bind, Env, GenCore, STANDARD, lookup};

/// A scope the level rules read a formula in: the evaluator's own, beneath the parameters
/// and LET definitions the walk bound inside it
pub type Scope<'a> = LexScope<'a, Env<'a>>;

/// The generator's answer to what a name stands for
#[derive(Clone, Copy)]
pub struct Levels<'g, 'a>(pub &'g GenCore<'a>);

impl<'g, 'a> Levels<'g, 'a> {
    /// The level of `a` in the evaluator's scope `env` under `sem`
    pub fn of(self, a: &'a Ast, env: &Env<'a>, sem: LevelSemantics) -> Level {
        ast_level(self, a, &Scope::new(env.clone()), sem)
    }

    /// TLC's bound on the level of `a` in `env` (`getLevelBound`)
    pub fn bound(self, a: &'a Ast, env: &Env<'a>) -> Level {
        self.of(a, env, LevelSemantics::TlcBound)
    }

    /// SANY's level of `a` with the arguments `env` binds in place of their parameters
    /// (`Specs.getLevel`)
    pub fn sany(self, a: &'a Ast, env: &Env<'a>) -> Level {
        self.of(a, env, LevelSemantics::SanyLexical)
    }

    /// A walk under `sem` that keeps each definition's level across the questions asked of it
    pub fn walk(self, sem: LevelSemantics) -> DefLevels<'g, 'a> {
        DefLevels {
            levels: self,
            sem,
            walk: LevelWalk::new(AstHost::new(self), sem),
        }
    }

    /// TLC's bound on the level of the name `n` read at the top of the module, the cfg's value
    /// or substitution for it applied
    pub fn name_bound(self, n: &str) -> Level {
        self.walk(LevelSemantics::TlcBound).name(n)
    }

    /// The least level TLC gives `n` as an operator it implements in Java, where the spec
    /// does not define, declare or substitute the name itself
    pub fn java(self, n: &str) -> Option<Level> {
        self.java_op(n).map(JavaOp::min_level)
    }

    /// The operator TLC implements in Java that `n` names, where the spec does not define,
    /// declare or substitute the name itself
    fn java_op(self, n: &str) -> Option<JavaOp> {
        let g = self.0;
        if let Some(n) = n.strip_prefix(STANDARD) {
            return JavaOp::named(n);
        }
        let r = g.subst.get(n).map_or(n, String::as_str);
        if g.consts.contains_key(r) || g.vars.iter().any(|v| v == r) {
            return None;
        }
        // a definition TLC computes in Java keeps its name, or its last part through a named
        // INSTANCE; any other definition of the name is the spec's own
        if g.defs.contains_key(r) && !g.java_defs.contains(r) {
            return None;
        }
        JavaOp::named(r.rsplit('!').next().unwrap_or(r))
    }
}

/// A walk of the generator's formulas that keeps each definition's level it finished
pub struct DefLevels<'g, 'a> {
    levels: Levels<'g, 'a>,
    sem: LevelSemantics,
    walk: LevelWalk<AstHost<'a, Levels<'g, 'a>>>,
}

impl<'a> DefLevels<'_, 'a> {
    /// The level of the name `n` read at the top of the module, as a bare name: the cfg's
    /// value or substitution for it applied, and a definition's parameters read as constants
    pub fn name(&mut self, n: &str) -> Level {
        match self.levels.global(n) {
            Global::Variable => Level::State,
            Global::Constant => Level::Constant,
            Global::Opaque(l) => l,
            Global::Java(op) => op.read(self.sem).0,
            Global::Def(d) => {
                let scope = Scope::new(None).constants(d.params.iter().map(String::as_str));
                self.walk.level(&AstNode::new(&d.body, scope))
            }
        }
    }
}

impl<'a> ModuleNames<'a> for Levels<'_, 'a> {
    fn global(&self, n: &str) -> Global<'a> {
        let g = self.0;
        if let Some(op) = self.java_op(n) {
            return Global::Java(op);
        }
        if n.starts_with(STANDARD) {
            return Global::Opaque(Level::Constant);
        }
        let named = |x: &str| g.vars.iter().any(|v| v == x);
        if named(n) {
            return Global::Variable;
        }
        // TLC holds the value the cfg gives a name, and reads the replacement it names
        if g.consts.contains_key(n) {
            return Global::Constant;
        }
        let r = g.subst.get(n).map_or(n, String::as_str);
        if named(r) {
            return Global::Variable;
        }
        if g.consts.contains_key(r) {
            return Global::Constant;
        }
        match g.defs.get(r) {
            Some(d) => Global::Def(d),
            // a built-in operator, its arguments counted
            None => Global::Opaque(Level::Constant),
        }
    }
}

fn key(a: &Ast) -> usize {
    a as *const Ast as usize
}

impl<'a> AstLevelContext<'a> for Levels<'_, 'a> {
    type Env = Scope<'a>;

    fn resolve(
        &self,
        n: &'a str,
        args: &'a [Ast],
        env: &Scope<'a>,
        sem: LevelSemantics,
    ) -> Resolved<'a, Scope<'a>> {
        if let Some(r) = env.resolve_local(n, args, sem) {
            return r;
        }
        match lookup(&env.outer, n) {
            Some(Bind::Val(_) | Bind::At(_)) => return Resolved::Constant,
            Some(Bind::Lazy(b, e, _)) => {
                return Resolved::Unfold {
                    key: key(b),
                    body: b,
                    env: Scope::new(e.clone()),
                    memo: false,
                    by_args: false,
                };
            }
            Some(Bind::Op(ps, arities, b, e)) => {
                // a LAMBDA's arities are unknown, so it is read through its parameters
                let by_args =
                    arities.is_some_and(|a| reads_by_args(sem, a.iter().copied(), args.len()));
                return Resolved::Unfold {
                    key: key(b),
                    body: b,
                    env: Scope::new(e.clone()).call(ps, args, env, sem),
                    memo: false,
                    by_args,
                };
            }
            None => {}
        }
        self.global(n).resolve(args, env, None, sem)
    }

    fn bind_let(&self, env: &Scope<'a>, defs: &'a [Rc<Def>]) -> Scope<'a> {
        env.bind_let(defs)
    }
}
