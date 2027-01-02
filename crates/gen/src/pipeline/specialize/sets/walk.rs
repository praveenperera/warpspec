//! Walks TLC makes over a set in an order the model does not tell, settled where every order
//! gives one result

use warpspec_abi::{FaultCause, TrapReason};
use warpspec_sema::hir::ExprId;

use super::super::{Fails, Halt, R, Spec, Trial};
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
    pub(super) fn scanned(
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
