//! `IsInjective`, over the form of the function

use crate::pipeline::DeclineRule;
use warpspec_abi::FaultCause;
use warpspec_sema::hir::{Expr, ExprId};

use super::super::env::Env;
use super::super::{R, Spec, St, members, sorts};
use super::{comparison_is_total, unsupported_builtin};
use crate::pipeline::core_ir::{CoreBinOp, CoreVal, Domain, Sort};

impl<'a> Spec<'a> {
    /// The Java override compares each field set as an image in its own right.
    pub(in crate::pipeline::specialize) fn record_set_injective(
        &mut self,
        fields: &'a [(warpspec_sema::hir::Name, Expr)],
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let mut images = Vec::with_capacity(fields.len());
        for (_, value) in fields {
            if self.form(st, value, env).reduces() != Some(true) {
                return unsupported_builtin(
                    DeclineRule::LazyValue,
                    "IsInjective on a record set with lazy fields",
                    id,
                );
            }
            images.push(self.value(value, env, st)?);
        }
        let sort = sorts::join_all(images.iter().map(sorts::of));
        if !comparison_is_total(&sort, self.types) {
            return unsupported_builtin(
                DeclineRule::IncomparableOperands,
                "IsInjective may compare incompatible record-set fields",
                id,
            );
        }
        self.pairwise_injective(&images, id)
    }

    pub(in crate::pipeline::specialize) fn pairwise_injective(
        &mut self,
        images: &[CoreVal],
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.charge(images.len().saturating_mul(images.len()))?;
        let mut ok = self.bool(true);
        for (i, a) in images.iter().enumerate() {
            for b in &images[i + 1..] {
                ok = self.short(true, ok, |s| {
                    let equal = s.eq(a.clone(), b.clone(), id)?;
                    Ok(s.not(equal))
                })?;
            }
        }
        Ok(ok)
    }

    /// A canonical function loses the original order of a merge and the
    /// distinction between tuple, interval and listed domains. TLC can sort
    /// the images or stop at the first repeated image, depending on that
    /// representation. Compile only when comparing images cannot fail.
    pub(in crate::pipeline::specialize) fn is_injective(
        &mut self,
        f: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let sort = sorts::of(&f);
        // An empty set may have lost the element sort of a record set.
        let possible_record_set = matches!(&sort, Sort::Set(elem)
            if matches!(**elem, Sort::Bottom | Sort::Dynamic | Sort::Record(_) | Sort::Variants(_)));
        if sort == Sort::Dynamic || possible_record_set {
            return unsupported_builtin(
                DeclineRule::RuntimeOperand,
                "IsInjective needs a known function or record set",
                id,
            );
        }
        if !sort.is_function() {
            return self.fail(
                FaultCause::ModuleError,
                "IsInjective expected a function".into(),
                id,
            );
        }
        let image = sorts::apply(&sort);
        if !comparison_is_total(&image, self.types) {
            return unsupported_builtin(
                DeclineRule::IncomparableOperands,
                "IsInjective may compare incompatible function images",
                id,
            );
        }
        let different = |s: &mut Self, i, j| {
            let a = s.apply(f.clone(), i, id)?;
            let b = s.apply(f.clone(), j, id)?;
            let equal = s.eq(a, b, id)?;
            Ok(s.not(equal))
        };
        // Visit each pair once in position order for a variable-length sequence.
        if let CoreVal::Dynamic(_, Sort::Seq(_)) = &f {
            let n = self.length(&f, id)?;
            let one = self.int(1)?;
            let shape = self.shape(&f);
            if self.shapes.run(shape).1.is_some_and(|max| max <= 2) {
                if self.range_of(&n).hi.is_some_and(|max| max < 2) {
                    return Ok(self.bool(true));
                }
                let short = self.compare(CoreBinOp::Lt, n, self.int(2)?, id)?;
                return self.short(false, short, |s| different(s, one, s.int(2)?));
            }
            let last = self.arith(CoreBinOp::Sub, n.clone(), one.clone(), id)?;
            return self.test_members(
                true,
                Domain::Interval {
                    lo: one.clone(),
                    hi: last,
                },
                |s, i| {
                    let lo = s.arith(CoreBinOp::Add, i.clone(), one, id)?;
                    s.test_members(true, Domain::Interval { lo, hi: n }, |s, j| {
                        different(s, i, j)
                    })
                },
            );
        }
        let keys = self.domain(f.clone(), id)?;
        if let CoreVal::Static(d) = &keys
            && let Some(xs) = members(d)
            && xs.len() <= 16
        {
            let mut ok = self.bool(true);
            for (i, x) in xs.iter().enumerate() {
                for y in &xs[i + 1..] {
                    ok = self.short(true, ok, |s| {
                        different(s, CoreVal::Static(x.clone()), CoreVal::Static(y.clone()))
                    })?;
                }
            }
            return Ok(ok);
        }
        self.test_members(true, Domain::Set(keys.clone()), |s, i| {
            s.test_members(true, Domain::Set(keys), |s, j| {
                let same_key = s.eq(i.clone(), j.clone(), id)?;
                s.short(false, same_key, |s| different(s, i, j))
            })
        })
    }
}
