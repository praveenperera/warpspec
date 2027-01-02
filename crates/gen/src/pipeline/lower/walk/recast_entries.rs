//! A map from one register form to another on the same keys, with no arena in between

use warpspec_lir::build::{BlockBuilder, StagedVal};

use super::varying::At;
use super::{Ctx, LR, carry, u64v};
use crate::pipeline::lower::rep::{Keys, Rep};

impl Ctx<'_> {
    /// The map `x` on `keys`, whose values have the form `from`, with each in the form `to`.
    /// A key the map lacks stays absent
    pub(super) fn recast_entries(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: &StagedVal,
        keys: Keys,
        (from, to): (&Rep, &Rep),
        site: At,
    ) -> LR<StagedVal> {
        let u = self.u();
        let form = Rep::Fun(keys, Box::new(to.clone()));
        let out = b.let_val("fun", form.zero(u)?)?;
        let present = b.share("keys", x.clone().field(0)?)?;
        b.assign(out.place().field(0)?, present.clone())?;
        carry(|held| {
            b.for_range_val("i", u64v(0), u64v(u.keys(keys).len() as u64), |b, i| {
                let has = present.shift_right(i.clone())?.bit_and(u64v(1))?;
                b.if_then(has.ne(u64v(0))?, |b| {
                    let part = x.clone().field(1)?.index(i.clone())?;
                    let part = held.hold(self.recast(b, from, part, to, site))?;
                    b.assign(out.place().field(1)?.index(i)?, part)
                })
            })
        })?;
        Ok(out.get())
    }
}
