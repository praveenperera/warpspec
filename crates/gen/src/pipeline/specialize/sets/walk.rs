//! Walks TLC makes over a set in an order the model does not tell, settled where every order
//! gives one result

use warpspec_abi::{FaultCause, TrapReason};
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind};
use warpspec_value::canon::{CanonValue, ops};

use super::super::env::Env;
use super::super::value::Demand;
use super::super::{Fails, Halt, MAX_UNROLL, R, Spec, St, Trial, members};
use crate::pipeline::core_ir::{CoreVal, FaultSite, SiteCause, stmts_need_runtime};

/// What one member's test does on every path
enum Tested {
    /// It gives a value, and can neither fail nor stop the run
    Gives,
    /// It raises this error
    Raises(FaultCause),
    /// What it does depends on the state
    Open,
}

/// The one cause of every error among `sites`, or none where they have several or a stop
/// that waits for an order is among them
fn one_cause(sites: &[FaultSite]) -> Result<Option<FaultCause>, ()> {
    let mut cause = None;
    for site in sites {
        match &site.cause {
            SiteCause::Trap {
                reason: TrapReason::SetOrder,
                ..
            }
            | SiteCause::ComposedModule => return Err(()),
            SiteCause::Trap { .. } => {}
            SiteCause::Fault(fault) => {
                if cause.is_some_and(|c| c != fault.cause()) {
                    return Err(());
                }
                cause = Some(fault.cause());
            }
        }
    }
    Ok(cause)
}

impl<'a> Spec<'a> {
    /// Runs `f`, a walk that errors leave as [`Spec::order_free`] says. One that tests `every`
    /// member whatever the others give fails in every order once one of them does, so its
    /// errors are TLC's where they all have one cause
    pub(in crate::pipeline::specialize) fn walked<T>(
        &mut self,
        known: bool,
        every: bool,
        id: Option<ExprId>,
        f: impl Fn(&mut Self) -> R<T>,
    ) -> R<T> {
        if !known && every {
            let settled = self.probe(|s| {
                let first = s.b.sites().len();
                let r = f(s);
                if matches!(r, Err(Halt::Decline(_) | Halt::Halted(_)))
                    || one_cause(&s.b.sites()[first..]).is_err()
                    || stmts_need_runtime(s.b.top_stmts())
                {
                    return Ok(Trial::Proof(None));
                }
                Ok(Trial::Kept(Some(r)))
            })?;
            if let Some(r) = settled {
                return r;
            }
        }
        self.order_free(known, id, f)
    }

    /// Tests `n` members in an order TLC alone knows, up to the first whose test gives `ends`:
    /// whether one did. An error is TLC's only where no member can end the walk before it, and
    /// stops the run elsewhere
    pub(in crate::pipeline::specialize) fn scanned(
        &mut self,
        n: usize,
        ends: bool,
        id: Option<ExprId>,
        test: impl Fn(&mut Self, usize) -> R<CoreVal>,
    ) -> R<CoreVal> {
        // a member TLC may test before the one that ends the walk has to be tested too
        let unordered = |s: &mut Self| {
            s.order_free(false, id, |s| {
                let mut acc = s.bool(!ends);
                for i in 0..n {
                    let given = test(s, i)?;
                    acc = s.connect(!ends, acc, given);
                }
                Ok(acc)
            })
        };
        let quiet = self.probe(|s| {
            let first = s.b.sites().len();
            Ok(match unordered(s) {
                Ok(v) if one_cause(&s.b.sites()[first..]).is_ok() => Trial::Kept(Some(v)),
                Ok(_) | Err(Halt::Fails(_) | Halt::Decline(_)) => Trial::Proof(None),
                Err(h @ Halt::Halted(_)) => return Err(h),
            })
        })?;
        if let Some(v) = quiet {
            return Ok(v);
        }
        let mut open = Vec::new();
        let mut raises = Vec::new();
        let mut acc = self.bool(!ends);
        for i in 0..n {
            match self.tested_alone(|s| test(s, i))? {
                Tested::Gives => {
                    let given = test(self, i)?;
                    acc = self.connect(!ends, acc, given);
                }
                Tested::Raises(cause) => raises.push(cause),
                Tested::Open => open.push(i),
            }
        }
        if let ([], &[last]) = (&raises[..], &open[..]) {
            // every other member is known to end the walk or to let it go on. Where one ends
            // it, TLC may still have tested this one first
            let arm = |s: &mut Self, acc: bool| match acc == ends {
                true => {
                    s.order_free(false, id, |s| test(s, last))?;
                    Ok(s.bool(ends))
                }
                false => test(s, last),
            };
            return self.cond(acc, |s| arm(s, true), |s| arm(s, false));
        }
        for i in open {
            let given = self.order_free(false, id, |s| test(s, i))?;
            acc = self.connect(!ends, acc, given);
        }
        let Some((&cause, rest)) = raises.split_first() else {
            return Ok(acc);
        };
        let one = rest.iter().all(|c| *c == cause);
        let arm = |s: &mut Self, acc: bool| match acc != ends && one {
            true => s.fail(
                cause,
                "no member ends the walk before one that fails".into(),
                id,
            ),
            false => {
                let label = "a member that fails and one that ends the walk".into();
                let site = s.trap(TrapReason::SetOrder, label, id);
                Err(Halt::Fails(Fails::Raise(site)))
            }
        };
        self.cond(acc, |s| arm(s, true), |s| arm(s, false))
    }

    /// Whether the test of each of `n` members raises one error, as the first TLC makes does
    pub(in crate::pipeline::specialize) fn each_raises(
        &mut self,
        n: usize,
        test: impl Fn(&mut Self, usize) -> R<CoreVal>,
    ) -> R<bool> {
        let mut first = None;
        for i in 0..n {
            match self.tested_alone(|s| test(s, i))? {
                Tested::Raises(cause) if *first.get_or_insert(cause) == cause => {}
                Tested::Raises(_) | Tested::Gives | Tested::Open => return Ok(false),
            }
        }
        Ok(n > 0)
    }

    /// The members of `e`, a set literal or a union whose members the model tells but no one value
    /// holds together, in no order TLC gives them
    pub(in crate::pipeline::specialize) fn loose_members(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<Vec<CanonValue>>> {
        if self.facts.effects.at(e.id()).any() {
            return Ok(None);
        }
        let Some((e, env)) = self.unwrap_set_tracked(st, e, env) else {
            return Ok(None);
        };
        if let ExprKind::SetEnum(xs) = &e.kind {
            return self.probe(|s| {
                let mut all: Vec<CanonValue> = Vec::with_capacity(xs.len());
                for x in xs {
                    match s.value(x, &env, st) {
                        Ok(CoreVal::Static(v)) if all.contains(&v) => {}
                        Ok(CoreVal::Static(v)) => all.push(v),
                        Ok(CoreVal::Dynamic(..)) | Err(Halt::Fails(_) | Halt::Decline(_)) => {
                            return Ok(Trial::Proof(None));
                        }
                        Err(h @ Halt::Halted(_)) => return Err(h),
                    }
                }
                Ok(Trial::Proof(Some(all)))
            });
        }
        if let ExprKind::Product(factors) = &e.kind {
            return self.loose_product(factors, &env, st);
        }
        let ExprKind::Builtin(op @ (BuiltinId::Union | BuiltinId::BigUnion), args) = &e.kind else {
            return Ok(None);
        };
        let parts = if *op == BuiltinId::BigUnion {
            let [sets] = args.as_slice() else {
                return Ok(None);
            };
            let ExprKind::SetEnum(xs) = &sets.kind else {
                return Ok(None);
            };
            xs
        } else {
            args
        };
        let read = |s: &mut Self| -> R<Option<Vec<CanonValue>>> {
            let mut all: Vec<CanonValue> = Vec::new();
            let mut values = Vec::with_capacity(parts.len());
            for part in parts {
                let xs = match s.trial(|s| s.value_by(part, &env, st, Demand::Listed)) {
                    Ok(CoreVal::Static(v)) => match members(&v) {
                        Some(xs) => {
                            let xs = xs.to_vec();
                            values.push(v);
                            xs
                        }
                        None => return Ok(None),
                    },
                    Ok(CoreVal::Dynamic(..)) | Err(Halt::Fails(_)) => return Ok(None),
                    Err(Halt::Decline(_)) => match s.loose_members(part, &env, st)? {
                        Some(xs) => xs,
                        None => return Ok(None),
                    },
                    Err(h @ Halt::Halted(_)) => return Err(h),
                };
                for x in xs {
                    if !all.contains(&x) {
                        all.push(x);
                    }
                }
            }
            // TLC sorts the sets of a UNION, which may fail before it takes any member
            let sorts = *op == BuiltinId::BigUnion
                && (values.len() != parts.len() || s.set_order(&values, None)?.is_none());
            Ok((!sorts).then_some(all))
        };
        self.probe(|s| match read(s) {
            Ok(all) => Ok(Trial::Proof(all)),
            Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(Trial::Proof(None)),
            Err(h @ Halt::Halted(_)) => Err(h),
        })
    }

    /// The tuples of a product with a factor whose members no one value holds
    fn loose_product(
        &mut self,
        factors: &'a [Expr],
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<Vec<CanonValue>>> {
        let mut told = Vec::with_capacity(factors.len());
        for x in factors {
            let listed = self.probe(|s| {
                Ok(Trial::Proof(match s.listed(x, env, st) {
                    Ok(CoreVal::Static(set)) => members(&set).map(|xs| xs.to_vec()),
                    Ok(CoreVal::Dynamic(..)) | Err(Halt::Fails(_) | Halt::Decline(_)) => None,
                    Err(h @ Halt::Halted(_)) => return Err(h),
                }))
            })?;
            let listed = match listed {
                Some(xs) => Some(xs),
                None => self.loose_members(x, env, st)?,
            };
            match listed {
                Some(xs) => told.push(xs),
                None => return Ok(None),
            }
        }
        let factors = told.iter().map(Vec::as_slice).collect();
        let Ok(rows) = ops::product_rows(factors, MAX_UNROLL, "a product of sets") else {
            return Ok(None);
        };
        let rows = rows.into_iter().map(|row| self.tree.seq(row));
        Ok(rows.collect::<Result<_, _>>().ok())
    }

    /// What `test` does by itself, its code thrown away
    fn tested_alone(&mut self, test: impl FnOnce(&mut Self) -> R<CoreVal>) -> R<Tested> {
        self.probe(|s| {
            let first = s.b.sites().len();
            let r = test(s);
            let sites = &s.b.sites()[first..];
            let quiet = !stmts_need_runtime(s.b.top_stmts());
            Ok(Trial::Proof(match r {
                Ok(_) if sites.is_empty() && quiet => Tested::Gives,
                Err(Halt::Fails(Fails::Raise(_)))
                    if let [site] = sites
                        && quiet =>
                {
                    match &site.cause {
                        SiteCause::Fault(fault) => Tested::Raises(fault.cause()),
                        SiteCause::Trap { .. } | SiteCause::ComposedModule => Tested::Open,
                    }
                }
                Ok(_) | Err(Halt::Fails(_) | Halt::Decline(_)) => Tested::Open,
                Err(h @ Halt::Halted(_)) => return Err(h),
            }))
        })
    }
}
