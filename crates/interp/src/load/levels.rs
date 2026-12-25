//! Level resolution for loaded definitions and `SPECIFICATION` conjuncts

use std::sync::Arc;

use warpspec_sema::binding::{LookupSite, Meaning};
use warpspec_sema::hir::OpId;
use warpspec_sema::level::{
    self, AstLevelContext, Global, JavaOp, Level, LevelSemantics, LexScope, ModuleNames, Resolved,
};
use warpspec_sema::resolve::{Occurrence, Target};
use warpspec_syntax::lower::{self, Ast, Def};

use super::Loader;
use super::spec_scope::{SpecBound, SpecScope, spec_lookup};

impl Loader<'_> {
    /// Whether TLC bounds the level of `a` above constant (`getLevelBound`), through the
    /// definitions it names and every argument of its calls
    pub(super) fn above_constant(&self, a: &Ast) -> bool {
        level::module_level(self, a, LevelSemantics::TlcBound) > Level::Constant
    }

    /// SANY's level of the zero-argument definition `id` in the module it is in, the least
    /// its compiled body may have; 0 where SANY gives none, as for a copy a cfg substitution
    /// makes
    pub(super) fn sany_level(&self, id: usize) -> u8 {
        let d = &self.defs[id];
        let Some(home) = self.homes[id].filter(|_| d.params.is_empty()) else {
            return 0;
        };
        let module = &self.modules[home].name;
        let name = match self.renamed.get(&d.name) {
            Some((_, x)) => x,
            None => &d.name,
        };
        self.sany_levels
            .get(&(module.clone(), name.clone()))
            .copied()
            .unwrap_or(0)
    }

    pub(super) fn original_level(&self, name: &str, id: OpId) -> Level {
        match self.plan.lookup(LookupSite::Root(name)).meaning {
            Meaning::Own(key) => self.plan.declaration(key).level(),
            Meaning::Written(w) => self.plan.written().get(w).level(),
            _ => None,
        }
        .unwrap_or_else(|| level::from_rank(self.sany_level(id.index())))
    }

    /// SANY's level of `a` read in `scope`, a parameter at its argument's, which
    /// `SpecProcessor.processConfigSpec` sorts a SPECIFICATION's conjuncts by
    pub(super) fn spec_level<'b>(&'b self, a: &'b Ast, scope: &SpecScope<'b>) -> Level {
        level::ast_level(
            SpecLevels(self),
            a,
            &LexScope::new(scope.clone()),
            LevelSemantics::SanyLexical,
        )
    }
}

impl<'b> ModuleNames<'b> for &'b Loader<'_> {
    fn global(&self, n: &lower::Name) -> Global<'b> {
        match self.references.occurrence(n) {
            Ok(Occurrence::Variable(_)) => return Global::Variable,
            Ok(Occurrence::Bound(b)) => match b.target {
                // the method the cfg bound, which a `Foo <- TLCGet` names `Foo` at the use
                Target::Native(bi, _) => {
                    return JavaOp::of_builtin(bi)
                        .map_or(Global::Opaque(Level::Constant), Global::Java);
                }
                Target::Value(_) | Target::Table { .. } => return Global::Constant,
                Target::Operator(_) => {}
            },
            // every walked tree is a definition's or an ASSUME's, whose compilation refuses
            // the occurrence and stops loading
            Err(_) | Ok(Occurrence::Undefined) => return Global::Opaque(Level::Constant),
            Ok(Occurrence::Global) => {}
        }
        match self.site_def(n).ok().flatten() {
            Some((id, d)) => {
                let (m, on) = &self.origins[id.index()];
                if self.standard.library.contains(m)
                    && let Some(op) = JavaOp::in_module(m, on)
                {
                    Global::Java(op)
                } else {
                    Global::Def(d)
                }
            }
            // a built-in operator, its arguments counted
            None => JavaOp::named(n).map_or(Global::Opaque(Level::Constant), Global::Java),
        }
    }
}

/// The loader's names in a SPECIFICATION conjunct, beneath the parameters and LET definitions
/// around it ([`SpecScope`])
#[derive(Clone, Copy)]
struct SpecLevels<'l, 'a>(&'l Loader<'a>);

impl<'b> AstLevelContext<'b> for SpecLevels<'b, '_> {
    type Env = LexScope<'b, SpecScope<'b>>;

    fn resolve(
        &self,
        n: &'b lower::Name,
        args: &'b [Ast],
        env: &Self::Env,
        sem: LevelSemantics,
    ) -> Resolved<'b, Self::Env> {
        if let Some(r) = env.resolve_local(n, args, sem) {
            return r;
        }
        match spec_lookup(&env.outer, n) {
            Some(SpecBound::Param(_, arg, s) | SpecBound::Operator(_, arg, s)) => {
                Resolved::bound(arg, LexScope::new(s.clone()), args)
            }
            // a LET operator's body closes over its scope, so its level is not kept
            Some(SpecBound::Let(d, s)) => Resolved::Unfold {
                key: (&d.body as *const Ast as usize, 0),
                body: &d.body,
                env: LexScope::new(s.clone()).call(&d.params, args, env, sem),
                memo: false,
                by_args: level::reads_by_args(sem, d.op_arity.iter().copied(), args.len()),
            },
            None => self.0.global(n).resolve(args, env, None, sem),
        }
    }

    fn bind_let(&self, env: &Self::Env, defs: &'b [Arc<Def>]) -> Self::Env {
        // a round binds each definition to read the ones before it and those of the round before.
        // only one a RECURSIVE declares is named by an earlier one, and a path of names meets
        // each once, so it goes back at most that many rounds
        let rounds = 1 + defs.iter().filter(|d| d.in_recursive).count();
        (0..rounds).fold(env.clone(), |env, _| env.bind_let(defs))
    }

    fn bind_constants(&self, env: &Self::Env, names: &[&'b str]) -> Self::Env {
        env.constants(names.iter().copied())
    }
}
