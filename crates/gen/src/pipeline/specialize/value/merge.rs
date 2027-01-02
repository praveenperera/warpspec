//! `k :> v` and `f @@ g` in packed registers, an entry for each key a stored form lists

use std::rc::Rc;

use warpspec_sema::hir::ExprId;
use warpspec_value::canon::CanonValue;

use super::super::{MAX_UNROLL, R, Spec, sorts};
use super::comparable;
use crate::pipeline::core_ir::{CoreVal, PutKeys, SLOTS, Sort};

impl Spec<'_> {
    /// `k :> v`, none where no packed register holds a function of one of the keys `k` may be
    pub(in crate::pipeline::specialize) fn packed_single(
        &mut self,
        k: &CoreVal,
        v: &CoreVal,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let dom = sorts::of(k);
        let sort = sorts::function(dom.clone(), sorts::of(v));
        if sorts::has_dynamic(&sort) || !comparable(&dom, &dom, self.types) {
            return Ok(None);
        }
        let empty = self.make_seq(Vec::new(), id)?;
        let key = match k {
            CoreVal::Static(key) => {
                return self.insert(empty, key.clone(), v.clone(), &dom).map(Some);
            }
            key @ CoreVal::Dynamic(..) => key.clone(),
        };
        let shape = self.shape(&key);
        let Some(listed) = self
            .shapes
            .list(shape, MAX_UNROLL)
            .filter(|ks| !ks.is_empty())
        else {
            return Ok(None);
        };
        let listed = self.op(self.tree.set(listed), id)?;
        let listed: Rc<[CanonValue]> = self.set_members(&listed, id)?.into();
        let keys = PutKeys { listed, most: 1 };
        self.put(empty, key, v.clone(), (&dom, &keys)).map(Some)
    }

    /// `f @@ g`, none where no packed register holds the keys and values of both
    pub(in crate::pipeline::specialize) fn packed_merge(
        &mut self,
        [f, g]: [&CoreVal; 2],
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let (fs, gs) = (sorts::of(f), sorts::of(g));
        if !fs.is_function() || !gs.is_function() {
            return Ok(None);
        }
        let dom = sorts::join(&sorts::domain(&fs), &sorts::domain(&gs));
        let range = sorts::join(&sorts::apply(&fs), &sorts::apply(&gs));
        let sort = sorts::function(dom.clone(), range);
        if sorts::has_dynamic(&sort) || !comparable(&dom, &dom, self.types) {
            return Ok(None);
        }
        let (Some(left), Some(right)) = (self.entries_of(f, id)?, self.entries_of(g, id)?) else {
            return Ok(None);
        };
        let taken = self.domain(f.clone(), id)?;
        let mut all = match fs == sort {
            true => f.clone(),
            false => {
                let empty = self.make_seq(Vec::new(), id)?;
                self.added(empty, f, (left, None), &dom, id)?
            }
        };
        all = self.added(all, g, (right, Some(taken)), &dom, id)?;
        Ok(Some(all))
    }

    /// `to` with the entries of `from` at each of `keys` it has and the set `but` lacks
    fn added(
        &mut self,
        mut to: CoreVal,
        from: &CoreVal,
        (keys, but): (Vec<CanonValue>, Option<CoreVal>),
        dom: &Sort,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let held = self.domain(from.clone(), id)?;
        for key in keys {
            let k = CoreVal::Static(key.clone());
            let has = self.contains(k.clone(), held.clone(), id)?;
            let adds = match &but {
                None => has,
                Some(taken) => {
                    let taken = self.contains(k.clone(), taken.clone(), id)?;
                    let free = self.not(taken);
                    self.short(true, has, |_| Ok(free))?
                }
            };
            let keep = to.clone();
            to = self.cond(
                adds,
                |s| {
                    let v = s.apply(from.clone(), k, id)?;
                    s.insert(to, key, v, dom)
                },
                |_| Ok(keep),
            )?;
        }
        Ok(to)
    }

    /// Every key the function `f` may have in TLC's order, none where a register has no slot
    /// for each
    fn entries_of(&mut self, f: &CoreVal, id: Option<ExprId>) -> R<Option<Vec<CanonValue>>> {
        let keys = self.domain(f.clone(), id)?;
        let shape = self.shape(&keys);
        let elem = self.shapes.elem(shape);
        let Some(keys) = self.shapes.list(elem, SLOTS) else {
            return Ok(None);
        };
        let keys = self.op(self.tree.set(keys), id)?;
        self.set_members(&keys, id).map(|ks| Some(ks.to_vec()))
    }
}
