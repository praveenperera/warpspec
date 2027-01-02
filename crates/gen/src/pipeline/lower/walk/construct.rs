//! Building a sequence, a record or one more entry of a function, and the first member of a set

use crate::pipeline::DeclineRule;
use warpspec_lir::build::{BlockBuilder, StagedLocal, StagedVal};

use super::super::mask::Bits;

use super::super::rep::{Keys, Rep};
use super::super::stop::{LR, bug};
use super::graph::Graph;
use super::{Ctx, u64v};
use crate::pipeline::core_ir::CoreVal;

impl Ctx<'_> {
    /// The member CHOOSE takes of `domain`, which a check before it proved not empty
    pub(super) fn first_member(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        domain: &CoreVal,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let u = self.u();
        let r = self.rep_of(domain)?;
        if let Rep::Set(k) = r {
            let x = b.share("set", self.operand(domain, &r)?)?;
            let Some(bits) = Bits::of(&r, &x, u)? else {
                return bug("a set of bits without words");
            };
            let at = b.share("at", bits.first()?)?;
            return Ok(self.member(k, &at)?);
        }
        if let Rep::Mask(id) = r {
            let x = b.share("set", self.operand(domain, &r)?)?;
            let Some(bits) = Bits::of(&r, &x, u)? else {
                return bug("a set of bits without words");
            };
            let at = b.share("at", bits.first()?)?;
            let listed = u.universe(id);
            if listed.rep() != rep {
                return self.l.no(
                    DeclineRule::IncompatibleRegisterForm,
                    "CHOOSE member in another form than its universe",
                );
            }
            return Ok(listed.member(b, &at, u)?);
        }
        let Rep::Members(e, _) = &r else {
            return self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "CHOOSE over an unplaced set",
            );
        };
        if **e != *rep {
            return self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "CHOOSE member in another form than its set",
            );
        }
        // the check before it rules out the empty set
        Ok(self.operand(domain, &r)?.field(1)?.index(u64v(0))?)
    }

    pub(super) fn make_seq(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        vs: &[CoreVal],
        rep: &Rep,
    ) -> LR<StagedVal> {
        let u = self.u();
        match rep {
            Rep::Tuple(rs) if rs.len() == vs.len() => Ok(StagedVal::tuple(
                vs.iter()
                    .zip(rs)
                    .map(|(v, r)| self.operand_in(b, v, r))
                    .collect::<LR<_>>()?,
            )),
            Rep::Seq(e, spec) if vs.len() <= spec.cap as usize => {
                let parts: Vec<_> = vs
                    .iter()
                    .map(|v| self.operand_in(b, v, e))
                    .collect::<LR<_>>()?;
                match spec.pack {
                    Some(id) => u
                        .seq_pack(id)
                        .pack_elems(b, &parts, &|b, ok| self.guard_fail(b, ok, None)),
                    None => Ok(Rep::seq(e, spec.cap, parts, u)?),
                }
            }
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Members(..)
            | Rep::Tuple(_)
            | Rep::Record(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Graph(..)
            | Rep::Seq(..) => self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "a tuple built in another form",
            ),
        }
    }

    pub(super) fn make_record(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        fs: &[(String, CoreVal)],
        rep: &Rep,
    ) -> LR<StagedVal> {
        match rep {
            Rep::Record(rs) if rs.len() == fs.len() => {
                let mut parts = Vec::with_capacity(rs.len());
                for (n, r) in rs {
                    let Some((_, v)) = fs.iter().find(|(m, _)| m == n) else {
                        return self.l.no(
                            DeclineRule::IncompatibleRegisterForm,
                            "a record built with other fields",
                        );
                    };
                    parts.push(self.operand_in(b, v, r)?);
                }
                Ok(StagedVal::tuple(parts))
            }
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Members(..)
            | Rep::Tuple(_)
            | Rep::Record(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Graph(..)
            | Rep::Seq(..) => self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "a record built in another form",
            ),
        }
    }

    /// `base` with `value` at `key`, whether or not it has the key
    pub(super) fn put(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        base: &CoreVal,
        key: &CoreVal,
        value: &CoreVal,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let base = self.operand_in(b, base, rep)?;
        let f = b.let_val("put", base)?;
        self.put_into(b, &f, key, value, rep)?;
        Ok(f.get())
    }

    /// Gives the function `f` of form `rep` the `value` at `key`, whether or not it has the key
    pub(super) fn put_into(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        f: &StagedLocal,
        key: &CoreVal,
        value: &CoreVal,
        rep: &Rep,
    ) -> LR<()> {
        let u = self.u();
        if let Some(graph) = Graph::of(rep) {
            let key = self.operand_in(b, key, graph.key)?;
            let value = self.operand_in(b, value, graph.range)?;
            return self.enter(b, graph, f, key, value);
        }
        let Rep::Fun(k, r) = rep else {
            return bug("a key put into a value that is no represented function");
        };
        let at = match key {
            CoreVal::Static(key) => match u.key_index(*k, key) {
                Some(at) => u64v(at as u64),
                None => {
                    return bug("a key put into a function whose registers have no slot for it");
                }
            },
            CoreVal::Dynamic(..) => {
                let (found, at) = self.key_position(b, key, *k)?;
                self.guard_fail(b, found, None)?;
                b.share("at", at)?
            }
        };
        let val = self.operand_in(b, value, r)?;
        self.put_at(b, f, *k, &at, val)
    }

    /// Gives the function `f` over `keys` the value `val` at the key in the register slot `slot`
    pub(super) fn put_at(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        f: &StagedLocal,
        keys: Keys,
        slot: &StagedVal,
        val: StagedVal,
    ) -> LR<()> {
        b.assign(f.place().field(1)?.index(slot.clone())?, val)?;
        (self.u().present(keys)).add(b, f.place().field(0)?, f.get().field(0)?, slot)?;
        Ok(())
    }
}
