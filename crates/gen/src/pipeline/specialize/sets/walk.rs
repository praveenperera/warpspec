//! Walks TLC makes over a set in an order the model does not tell, settled where every order
//! gives one result

use warpspec_abi::{FaultCause, TrapReason};
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind};
use warpspec_value::canon::{self, CanonValue, CheckError, ops};

use super::super::entries::CardinalityCharge;
use super::super::env::Env;
use super::super::{Fails, Halt, MAX_UNROLL, R, Spec, St, Trial, members, sorts};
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

/// What a search for a value in a set it is not in does
enum Joins {
    /// Each comparison tells the two apart
    Compared,
    /// It fails on a member such as this one, whichever it compares first
    Clashes(CanonValue),
    /// It may fail, as it goes
    Untold,
}

/// Members no one value holds together, with those TLC sorts together
pub(in crate::pipeline::specialize) struct Loose {
    members: Vec<CanonValue>,
    sorts: Vec<(Sorts, Vec<CanonValue>)>,
    /// What one walk of the set costs, none past 64 bits
    charge: Option<CardinalityCharge>,
    /// Whether TLC appends what it lists one entry at a time, which a literal does not
    grows: bool,
}

/// When TLC sorts the members of an enumerated set that is the set itself or a part of it
#[derive(Clone, Copy)]
enum Sorts {
    /// Once it lists the set. It tells whether the set is empty by its size
    Listed,
    /// Once it asks for a first member
    Opened,
    /// Once its walk reaches the part
    Reached,
    /// As it makes the set, whose members it compares
    Made,
}

/// What TLC asks a set it keeps for
#[derive(Clone, Copy)]
pub(in crate::pipeline::specialize) enum Asked {
    /// Nothing but its value
    Nothing,
    /// Whether it has a member
    Empty,
    /// Its members, as long as none ends the walk
    First,
    /// Each of its members, before anything that can fail in another way
    Each,
}

impl Loose {
    /// The literal of `entries` that enumerates `members`
    fn enumerated(members: Vec<CanonValue>, entries: usize) -> Self {
        Loose {
            sorts: vec![(Sorts::Listed, members.clone())],
            charge: Some(CardinalityCharge::listed(members.len(), entries)),
            members,
            grows: false,
        }
    }

    pub(in crate::pipeline::specialize) fn is_empty(&self) -> bool {
        self.members.is_empty()
    }

    /// What TLC sorts where a larger set opens this one at `when`
    fn sorted_by(&self, when: Sorts) -> Vec<(Sorts, Vec<CanonValue>)> {
        let opened = |own: Sorts| match (own, when) {
            (Sorts::Made, _) => Sorts::Made,
            (Sorts::Reached, _) => Sorts::Reached,
            (Sorts::Listed | Sorts::Opened, _) => when,
        };
        (self.sorts.iter())
            .map(|(own, members)| (opened(*own), members.clone()))
            .collect()
    }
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

    /// The members of `e`, a set literal, a union or a product whose members the model tells but
    /// no one value holds together
    pub(in crate::pipeline::specialize) fn loose_members(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<Loose>> {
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
                Ok(Trial::Proof(Some(Loose::enumerated(all, xs.len()))))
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
        let eager = self.value_class(st, e, &env).class.reduces();
        let read = |s: &mut Self| -> R<Option<Loose>> {
            let mut all: Vec<CanonValue> = Vec::new();
            let mut sorts = Vec::new();
            let mut values = Vec::with_capacity(parts.len());
            let mut charge = Some(CardinalityCharge::EMPTY_UNION);
            for (i, part) in parts.iter().enumerate() {
                let (xs, listing) = match s.trial(|s| s.charged_members(part, &env, st)) {
                    Ok(Some((v, xs, listing))) => {
                        values.push(v);
                        (xs, Some(listing))
                    }
                    Ok(None) | Err(Halt::Fails(_) | Halt::Decline(_)) => match s
                        .loose_members(part, &env, st)?
                    {
                        Some(part) => {
                            let sorted = match (*op, eager) {
                                // a union made at once lists its right operand alone
                                (BuiltinId::BigUnion, Some(true)) => None,
                                (_, Some(true)) => {
                                    (i > 0 && !all.is_empty()).then_some(Sorts::Opened)
                                }
                                (BuiltinId::BigUnion, _) if parts.len() > 1 => Some(Sorts::Reached),
                                _ => Some(Sorts::Opened),
                            };
                            sorts.extend(sorted.into_iter().flat_map(|when| part.sorted_by(when)));
                            (part.members, part.charge)
                        }
                        None => return Ok(None),
                    },
                    Err(h @ Halt::Halted(_)) => return Err(h),
                };
                charge = charge.zip(listing).and_then(|(all, part)| all.sum(part));
                let before = all.len();
                for x in xs {
                    if all.contains(&x) {
                        continue;
                    }
                    if eager == Some(true) {
                        // a UNION tests a member against those of its own set before it too
                        let tested = match *op == BuiltinId::BigUnion {
                            true => all.len(),
                            false => before,
                        };
                        match s.joins(&x, &all[..tested]) {
                            Joins::Compared => {}
                            Joins::Clashes(y) => sorts.push((Sorts::Made, vec![y, x.clone()])),
                            Joins::Untold => return Ok(None),
                        }
                    }
                    all.push(x);
                }
            }
            // TLC sorts the sets of a UNION it keeps, which may fail before it takes any member
            let sorts_sets = *op == BuiltinId::BigUnion
                && eager != Some(true)
                && (values.len() != parts.len() || s.set_order(&values, None)?.is_none());
            if sorts_sets {
                return Ok(None);
            }
            match eager {
                Some(true) => sorts.push((Sorts::Listed, all.clone())),
                Some(false) => {}
                None if s.tree.set(all.clone()).is_ok() => {}
                None => return Ok(None),
            }
            Ok(Some(Loose {
                members: all,
                sorts,
                charge,
                grows: true,
            }))
        };
        self.probe(|s| match read(s) {
            Ok(all) => Ok(Trial::Proof(all)),
            Err(Halt::Fails(_) | Halt::Decline(_)) => Ok(Trial::Proof(None)),
            Err(h @ Halt::Halted(_)) => Err(h),
        })
    }

    /// The value and the members of the set `e`, which the model tells, with what walking it costs
    fn charged_members(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<Option<(CanonValue, Vec<CanonValue>, CardinalityCharge)>> {
        let CoreVal::Static(set) = self.listed(e, env, st)? else {
            return Ok(None);
        };
        let Some(xs) = members(&set).map(|xs| xs.to_vec()) else {
            return Ok(None);
        };
        let charge = self.factor((), e, env, st).charge(xs.len() as u64);
        Ok(Some((set, xs, charge)))
    }

    /// What TLC does looking for `x`, which is no member of `all`, in the set of those
    fn joins(&self, x: &CanonValue, all: &[CanonValue]) -> Joins {
        let mut clash = None;
        let mut compared = false;
        for y in all {
            match canon::eq(self.tree, x, y) {
                // a model value compares with every kind, and sorting puts it before them
                Ok(_) => compared |= sorts::kind_of_value(y).is_some(),
                Err(CheckError::Tlc(_)) => clash = Some(y.clone()),
                Err(CheckError::Decline(_)) => return Joins::Untold,
            }
        }
        match clash {
            None => Joins::Compared,
            Some(y) if !compared => Joins::Clashes(y),
            Some(_) => Joins::Untold,
        }
    }

    /// The tuples of a product with a factor whose members no one value holds
    fn loose_product(&mut self, factors: &'a [Expr], env: &Env<'a>, st: &St) -> R<Option<Loose>> {
        let mut told = Vec::with_capacity(factors.len());
        let mut sorts = Vec::new();
        let mut charge = Some(CardinalityCharge::EMPTY_PRODUCT);
        for x in factors {
            let listed = self.probe(|s| {
                Ok(Trial::Proof(match s.charged_members(x, env, st) {
                    Ok(listed) => listed.map(|(_, xs, charge)| (xs, Some(charge))),
                    Err(Halt::Fails(_) | Halt::Decline(_)) => None,
                    Err(h @ Halt::Halted(_)) => return Err(h),
                }))
            })?;
            let listed = match listed {
                Some(listed) => Some(listed),
                None => self.loose_members(x, env, st)?.map(|factor| {
                    sorts.extend(factor.sorts);
                    (factor.members, factor.charge)
                }),
            };
            let Some((xs, listing)) = listed else {
                return Ok(None);
            };
            told.push(xs);
            charge = charge
                .zip(listing)
                .and_then(|(all, factor)| all.product(factor));
        }
        let factors = told.iter().map(Vec::as_slice).collect();
        let Ok(rows) = ops::product_rows(factors, MAX_UNROLL, "a product of sets") else {
            return Ok(None);
        };
        // an empty factor ends the walk before TLC opens those after it
        if told.iter().any(Vec::is_empty) {
            sorts
                .iter_mut()
                .filter(|(when, _)| !matches!(when, Sorts::Made))
                .for_each(|(when, _)| *when = Sorts::Reached);
        }
        let rows = rows.into_iter().map(|row| self.tree.seq(row));
        let members: Option<_> = rows.collect::<Result<_, _>>().ok();
        Ok(members.map(|members| Loose {
            members,
            sorts,
            charge,
            grows: true,
        }))
    }

    /// The members of `set` in no order TLC gives them, once `asked` has TLC sort those it sorts
    /// together, none where it may end the walk before it sorts some it cannot. Declines where
    /// that walk may pass what TLC lists, as the walk of a set one value holds does
    pub(in crate::pipeline::specialize) fn listed_loosely(
        &mut self,
        set: Loose,
        asked: Asked,
        id: Option<ExprId>,
    ) -> R<Option<Vec<CanonValue>>> {
        match asked {
            Asked::Nothing | Asked::First | Asked::Each if set.grows => {
                self.charge_walk(set.charge, id)?;
            }
            Asked::Nothing | Asked::Empty | Asked::First | Asked::Each => {}
        }
        for (when, members) in &set.sorts {
            match (when, asked) {
                (Sorts::Made, _)
                | (Sorts::Opened, Asked::Empty | Asked::First | Asked::Each)
                | (Sorts::Listed, Asked::First | Asked::Each)
                | (Sorts::Reached, Asked::Each) => self.sorted_together(members, id)?,
                (Sorts::Listed, Asked::Empty | Asked::Nothing)
                | (Sorts::Opened | Sorts::Reached, Asked::Nothing) => {}
                (Sorts::Reached, Asked::Empty | Asked::First) => {
                    if self.tree.set(members.clone()).is_err() {
                        return Ok(None);
                    }
                }
            }
        }
        Ok(Some(set.members))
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
