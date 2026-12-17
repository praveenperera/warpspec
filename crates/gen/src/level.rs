//! What a name stands for, in the generator's scopes, to the level rules every engine shares
//! ([`warpspec_sema::level`])
//!
//! TLC asks SANY's level where it splits the SPECIFICATION and translates a PROPERTY
//! (`Specs.getLevel`), and its own bound on the level (`getLevelBound`) where it decides
//! what it evaluates once: at startup, as a constant part of a PROPERTY, or as an IF's guard
//! in one. [`Levels`] answers either for a formula read in a scope of the evaluator's

use std::sync::Arc;

use warpspec_sema::level::{
    AstHost, AstLevelContext, AstNode, Global, JavaOp, LevelWalk, LexScope, Resolved, ast_level,
    reads_by_args,
};
use warpspec_syntax::lower::{Ast, Def};

pub use warpspec_sema::level::{Level, LevelSemantics};

use crate::cfg::is_def_value_name;
use crate::stage::{Bind, Env, GenCore, STANDARD, lookup};

/// A scope the level rules read a formula in: the evaluator's own, beneath the parameters
/// and LET definitions the walk bound inside it
pub type Scope<'a> = LexScope<'a, Env<'a>>;

/// The generator's answer to what a name stands for
#[derive(Clone, Copy)]
pub struct Levels<'g, 'a>(pub &'g GenCore<'a>);

/// Which name a level walk reads where the cfg replaces a CONSTANT or a definition with `<-`
#[derive(Clone, Copy, PartialEq, Eq)]
enum Names {
    /// The replacement, which TLC evaluates in the name's place
    Replaced,
    /// The name the module declares or defines: SANY levels the module before TLC reads the
    /// cfg, so `getLevel` never sees a replacement
    Declared,
}

/// SANY's levels of the module as it is written, for the questions TLC asks of the
/// semantic tree before it applies the cfg's `<-` (`Tool.getActionsAppl`)
#[derive(Clone, Copy)]
pub struct DeclaredLevels<'g, 'a>(pub &'g GenCore<'a>);

impl<'a> DeclaredLevels<'_, 'a> {
    /// SANY's level of `a` with the arguments `env` binds in place of their parameters, each
    /// name the cfg replaces read as the module declares or defines it
    pub fn sany(self, a: &'a Ast, env: &Env<'a>) -> Level {
        ast_level(
            self,
            a,
            &Scope::new(env.clone()),
            LevelSemantics::SanyLexical,
        )
    }
}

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
        self.java_op(n, Names::Replaced).map(JavaOp::min_level)
    }

    /// The name a walk under `names` reads for `n`
    fn named(self, n: &'g str, names: Names) -> &'g str {
        match names {
            Names::Declared => n,
            Names::Replaced => self.0.subst.get(n).map_or(n, String::as_str),
        }
    }

    /// Whether `n` is a CONSTANT the cfg gives no value, only a replacement, which SANY levels
    /// constant as it levels any declared CONSTANT
    fn replaced_constant(self, n: &str) -> bool {
        self.0.subst.contains_key(n) && !self.0.defs.contains_key(n)
    }

    /// Whether `n` is a definition the cfg gives a value, whose body now reads that value: SANY
    /// levels the body the module wrote, which the model no longer holds
    fn valued_definition(self, n: &str) -> bool {
        let reads_value = |d: &&Def| matches!(&d.body, Ast::Ident(v) if is_def_value_name(v));
        self.0.defs.get(n).is_some_and(reads_value)
    }

    /// The operator TLC implements in Java that `n` names under `names`, where the spec does
    /// not define, declare or substitute the name itself
    fn java_op(self, n: &'g str, names: Names) -> Option<JavaOp> {
        let g = self.0;
        if let Some(n) = n.strip_prefix(STANDARD) {
            return JavaOp::named(n);
        }
        let r = self.named(n, names);
        if g.consts.contains_key(r)
            || g.vars.iter().any(|v| v == r)
            || (names == Names::Declared && self.replaced_constant(r))
        {
            return None;
        }
        // a definition TLC computes in Java keeps its name, or its last part through a named
        // INSTANCE; any other definition of the name is the spec's own
        if g.defs.contains_key(r) && !g.java_defs.contains(r) {
            return None;
        }
        JavaOp::named(r.rsplit('!').next().unwrap_or(r))
    }

    /// What the name `n` stands for at the top of the module under `names`
    fn global(self, n: &'g str, names: Names) -> Global<'a> {
        let g = self.0;
        // the walk takes a body it cannot read for one that reads a variable, so a call given
        // it as an argument stays whole, as TLC keeps one SANY levels above constant
        if names == Names::Declared && self.valued_definition(n) {
            return Global::Opaque(Level::State);
        }
        if let Some(op) = self.java_op(n, names) {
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
        let r = self.named(n, names);
        if named(r) {
            return Global::Variable;
        }
        if g.consts.contains_key(r) || (names == Names::Declared && self.replaced_constant(r)) {
            return Global::Constant;
        }
        match g.defs.get(r) {
            Some(d) => Global::Def(d),
            // a built-in operator, its arguments counted
            None => Global::Opaque(Level::Constant),
        }
    }

    /// What `n` applied to `args` in `env` is to a walk under `sem` reading names as `names`
    fn resolve_in(
        self,
        n: &'a str,
        args: &'a [Ast],
        env: &Scope<'a>,
        sem: LevelSemantics,
        names: Names,
    ) -> Resolved<'a, Scope<'a>> {
        if let Some(r) = env.resolve_local(n, args, sem) {
            return r;
        }
        match lookup(&env.outer, n) {
            Some(Bind::Val(_) | Bind::At(_)) => return Resolved::Constant,
            Some(Bind::Lazy(b, e, _)) => return Resolved::bound(b, Scope::new(e.clone()), args),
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
        self.global(n, names).resolve(args, env, None, sem)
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
        match self.levels.global(n, Names::Replaced) {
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
        self.resolve_in(n, args, env, sem, Names::Replaced)
    }

    fn bind_let(&self, env: &Scope<'a>, defs: &'a [Arc<Def>]) -> Scope<'a> {
        env.bind_let(defs)
    }
}

impl<'a> AstLevelContext<'a> for DeclaredLevels<'_, 'a> {
    type Env = Scope<'a>;

    fn resolve(
        &self,
        n: &'a str,
        args: &'a [Ast],
        env: &Scope<'a>,
        sem: LevelSemantics,
    ) -> Resolved<'a, Scope<'a>> {
        Levels(self.0).resolve_in(n, args, env, sem, Names::Declared)
    }

    fn bind_let(&self, env: &Scope<'a>, defs: &'a [Arc<Def>]) -> Scope<'a> {
        env.bind_let(defs)
    }
}
