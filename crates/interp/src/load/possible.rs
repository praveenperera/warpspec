//! `_POSSIBLE` predicate lowering and command-line check resolution (`-postCondition`, trace dumps)

use warpspec_sema::binding::{LookupSite, Meaning, Source};
use warpspec_sema::hir::{ConstId, Expr, ExprKind, Literal, OpDef, OpId};
use warpspec_sema::level::Level;
use warpspec_sema::plan::ConfigReference;
use warpspec_sema::resolve::Target;
use warpspec_syntax::lower;

use super::{L, Loader, bindings, unsupported};
use crate::check::{SpecError, Stop};
use crate::constraints::WrittenConstraints;

/// TLC's module of the `_POSSIBLE` operators, which it loads beside the root module when the
/// cfg names a predicate
pub(super) use warpspec_sema::shadow::POSSIBLE_MODULE;

/// The operator of [`POSSIBLE_MODULE`] that counts where a predicate held
const POSSIBLE_TRACK: &str = "_Track";

/// The names [`POSSIBLE_TRACK`] reads, itself among them, which a cfg can bind to something else
const POSSIBLE_TRACK_READS: [&str; 7] = [
    POSSIBLE_TRACK,
    "_Update",
    "TLCSet",
    "TLCGetOrDefault",
    "@@",
    ":>",
    "+",
];

/// The operator of [`POSSIBLE_MODULE`] that checks a predicate held somewhere
const POSSIBLE_CHECK: &str = "_CheckName";

/// Non-LOCAL operators exported by [`POSSIBLE_MODULE`], which clash in TLC's synthetic module
/// extending both the root module and `_Possible`
const POSSIBLE_EXPORTS: [&str; 4] = [POSSIBLE_TRACK, "_Counts", POSSIBLE_CHECK, "_PrintCounts"];

/// The cfg's `_POSSIBLE` predicates as TLC checks them once its search ended
#[derive(Debug)]
pub(crate) struct PossibleChecks {
    /// `_Possible!_CheckName`
    pub(crate) check: OpId,
    /// Each predicate, in the cfg's order
    pub(crate) preds: Vec<PossibleCheck>,
}

/// One `_POSSIBLE` predicate
#[derive(Debug)]
pub(crate) struct PossibleCheck {
    /// Its name as the cfg gives it
    pub(crate) name: String,
    /// The string literal of its name that `_Track` and `_CheckName` read
    pub(crate) literal: Expr,
    /// Where its definition is written, as TLC names it in its error
    pub(crate) at: Option<String>,
}

/// A check the command line adds, as the loaded program makes it
#[derive(Debug)]
pub(crate) enum ProgramCheck {
    TraceDump(crate::diag::TraceDump),
    Postcondition(NamedCheck),
}

impl ProgramCheck {
    /// The definition it evaluates
    pub(crate) fn op(&self) -> Option<OpId> {
        match self {
            ProgramCheck::TraceDump(_) => None,
            ProgramCheck::Postcondition(check) => Some(check.op),
        }
    }
}

/// The operator a `-postCondition` names
#[derive(Debug)]
pub(crate) struct NamedCheck {
    /// Its name as the command gives it
    pub(crate) name: String,
    pub(crate) op: OpId,
    /// What stands for each parameter, which TLC leaves unbound: a refusal where it is read
    pub(crate) args: Vec<Expr>,
    /// Where its definition is written, as TLC names it in its error
    pub(crate) at: String,
}

impl Loader<'_> {
    /// The check `check` of the command line, whose operator TLC finds as its own module sees
    /// it (`ModuleNode.getOpDef`): the definition that module or one it extends wrote, past
    /// whatever the cfg puts in its place
    pub(super) fn command_check(
        &self,
        check: &crate::diag::CommandCheck,
        ops: &[OpDef],
        location: impl Fn(OpId) -> Option<String>,
    ) -> L<ProgramCheck> {
        let (module, operator) = match check {
            crate::diag::CommandCheck::TraceDump(dump) => {
                return Ok(ProgramCheck::TraceDump(dump.clone()));
            }
            crate::diag::CommandCheck::Postcondition { module, operator } => (module, operator),
        };
        let missing = || {
            unsupported(format!(
                "Could not find operator: {operator} in module: {module}"
            ))
        };
        let written = self
            .plan
            .symbol(module, operator)
            .and_then(|s| self.plan.declaration(s.key()).written())
            .ok_or_else(missing)?;
        let unread = || {
            unsupported(format!(
                "-postCondition {module}!{operator}, which no definition the check loads computes"
            ))
        };
        // an INSTANCE in the module copies the definition with what it substitutes, so the
        // module's own copy comes before the one it was made from
        let id = [module.as_str(), written.0]
            .into_iter()
            .find_map(|m| {
                let home = self.modules.iter().position(|x| x.name == *m)?;
                let id = (0..self.origins.len()).find(|&i| {
                    self.homes[i] == Some(home)
                        && self.origins[i].0 == written.0
                        && self.origins[i].1 == written.1
                });
                let name = bindings::lowered(operator);
                let hidden = self.ambiguous.contains_key(name)
                    && (self.dropped.iter()).any(|d| d.home == home && d.def.name == name);
                match (id, hidden) {
                    (Some(id), false) => Some(Ok(OpId::from_index(id))),
                    (_, true) => Some(Err(unread())),
                    (None, false) => None,
                }
            })
            .ok_or_else(unread)??;
        let params = &ops[id.index()].params;
        let args = params
            .iter()
            .map(|_| {
                Expr::unsupported(format!(
                    "the postcondition {operator} reads its parameter, which TLC evaluates unbound"
                ))
            })
            .collect();
        if params.iter().any(|&arity| arity > 0) {
            return Err(unsupported(format!(
                "the postcondition {operator}, whose parameter is an operator, which TLC evaluates unbound"
            )));
        }
        let at = location(id).ok_or_else(|| {
            unsupported(format!(
                "a -postCondition {module}!{operator} whose definition has no source location"
            ))
        })?;
        Ok(ProgramCheck::Postcondition(NamedCheck {
            name: operator.clone(),
            op: id,
            args,
            at,
        }))
    }

    /// Lower only validated names into the generated module's exported scope
    pub(super) fn possible(
        &self,
        possible: &[ConfigReference],
        constraints: &mut WrittenConstraints,
    ) -> L<PossibleChecks> {
        // the loader loads `_Possible` beside the root module whenever the cfg names a
        // predicate, so its exported operators must belong to `_Possible` alone; otherwise
        // TLC's generated module extending both fails semantic analysis
        // the generated module extends `_Possible`, whose operators the loaded namespace holds
        let possible_op = |name: &str| {
            self.index
                .get(name)
                .copied()
                .filter(|id| self.origins[id.index()].0 == POSSIBLE_MODULE)
        };
        for name in POSSIBLE_EXPORTS {
            match possible_op(name) {
                Some(_) => {}
                _ => {
                    return Err(unsupported(format!(
                        "the cfg's _POSSIBLE beside a definition of {name} in the spec"
                    )));
                }
            }
        }
        let track = possible_op(POSSIBLE_TRACK).expect("checked in POSSIBLE_EXPORTS");
        let check = possible_op(POSSIBLE_CHECK).expect("checked in POSSIBLE_EXPORTS");
        let own = POSSIBLE_TRACK_READS.iter().all(|name| {
            let site = LookupSite::Occurrence {
                module: POSSIBLE_MODULE,
                name,
            };
            let r = self.plan.lookup(site);
            matches!(
                (r.source, r.meaning),
                (Source::Written, _) | (Source::Body(_), Meaning::Native(_))
            )
        });
        let mut preds = Vec::with_capacity(possible.len());
        for (i, entry) in possible.iter().enumerate() {
            let n = &entry.name;
            let id = entry.op;
            if possible[..i].iter().any(|p| p.name == *n)
                || self.plan.lookup(LookupSite::Generated(n)).meaning == Meaning::Absent
            {
                return Err(Stop::Spec(SpecError::Generated(
                    warpspec_syntax::cfg::POSSIBLE_ANALYSIS_FAILED.into(),
                )));
            }
            let pred = self.generated(n, id)?;
            let literal = self.names.name(&self.interner, n);
            let name = || Expr::new(ExprKind::Lit(Literal::Str(literal)));
            let tracked = Expr::with_reference(
                ExprKind::Call(track, vec![pred, name()]),
                warpspec_sema::hir::Reference::direct(),
            );
            let place = own.then(|| u32::try_from(i).ok()).flatten();
            match entry.level {
                Level::Constant | Level::State => constraints.state.tracking(n, place, tracked),
                Level::Action => constraints.action.tracking(n, place, tracked),
                Level::Temporal => unreachable!("temporal name rejected during validation"),
            }
            let at = self
                .origins
                .get(id.index())
                .and_then(|(m, d)| lower::body_location(self.parsed.get(m)?, d));
            preds.push(PossibleCheck {
                name: n.as_str().to_string(),
                literal: name(),
                at,
            });
        }
        Ok(PossibleChecks { check, preds })
    }

    /// What the reference TLC's generated `_POSSIBLE` module makes to the root's `n`, whose
    /// root table entry is the definition `id`, evaluates
    fn generated(&self, n: &str, id: OpId) -> L<Expr> {
        let r = self.plan.lookup(LookupSite::Generated(n));
        let call = |id: OpId| {
            Expr::with_reference(
                ExprKind::Call(id, Vec::new()),
                warpspec_sema::resolve::root_reference(self.defs[id.index()].is_wrapped()),
            )
        };
        Ok(match (r.source, r.meaning) {
            (Source::Body(_), Meaning::Value(c)) => {
                Expr::new(ExprKind::Const(ConstId::from_index(c.index())))
            }
            (Source::Body(_), Meaning::Written(w)) => {
                call(self.invocation(w).ok_or_else(|| {
                    unsupported(format!(
                        "the replacement of {n}, which no loaded definition computes"
                    ))
                })?)
            }
            (Source::Body(_), Meaning::Native(java)) => match self.native_target(java, n) {
                Some(Target::Native(bi, 0)) => Expr::new(ExprKind::Builtin(bi, Vec::new())),
                Some(Target::Operator(id)) if self.defs[id.index()].params.is_empty() => call(id),
                _ => {
                    return Err(unsupported(format!(
                        "the _POSSIBLE {n}, whose body the cfg binds to a Java method of arguments"
                    )));
                }
            },
            (Source::Body(_), Meaning::Table(_)) => {
                return Err(unsupported(format!(
                    "the _POSSIBLE {n}, whose body the cfg binds to a table"
                )));
            }
            _ => call(id),
        })
    }
}
