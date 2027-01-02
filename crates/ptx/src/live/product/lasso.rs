//! The lasso a counterexample shows, sought inside the component that was found

use warpspec_abi::kernel::{
    HERE, NEED_ACCEPT, NEED_ANY_EDGE, NEED_CELL, NEED_DISABLED, NEED_TAKEN, P_CUR, P_HIT, P_HIT_U,
    P_HIT_V, P_ROOT, P_START,
};

use crate::isa::{Atom, Body, Class, It, Op2, Reg, Src};
use crate::kernels::mov;
use crate::live::product::{Edge, Pp, Prod, Row};
use crate::live::words::{and, atom, bit, cas32, eq32, ld32, or, st32, when, words_at};

impl Prod<'_> {
    /// The lasso's component root + 1
    fn root1(b: &mut Body, p: &Pp) -> Reg {
        let r = ld32(b, p.pctl, 4 * P_ROOT as u64);
        b.op2(Op2::Add, It::U32, r, 1)
    }

    pub(super) fn start(&self, b: &mut Body, p: &Pp, row: &Row) {
        let r = Self::root1(b, p);
        let comp = Self::at(b, p.comp, row);
        for q in 0..self.k {
            let c = ld32(b, comp, 4 * u64::from(q));
            let inside = eq32(b, c, r);
            when(b, inside, |b| {
                let v = Self::cell(b, row, q);
                atom(b, Atom::Min, Class::B32, p.pctl, 4 * P_START as u64, v);
            });
        }
    }

    /// Whether cell `v` = (s, q), with `sb` the atom bits of s, meets the seek's need
    fn meets(&self, b: &mut Body, p: &Pp, v: Reg, sb: &[Reg], q: u32) -> Reg {
        let need = b.cvt(It::U32, It::U64, p.need);
        let x = b.cvt(It::U32, It::U64, p.need_x);
        let as_cell = eq32(b, need, u64::from(NEED_CELL));
        let is_v = eq32(b, x, v);
        let mut met = and(b, as_cell, is_v);
        if !self.acc[q as usize].is_empty() {
            let as_accept = eq32(b, need, u64::from(NEED_ACCEPT));
            for &i in &self.acc[q as usize] {
                let is_i = eq32(b, x, u64::from(i));
                let y = and(b, as_accept, is_i);
                met = or(b, met, y);
            }
        }
        if !self.live.fair.is_empty() {
            let as_disabled = eq32(b, need, u64::from(NEED_DISABLED));
            for (j, fair) in self.live.fair.iter().enumerate() {
                let is_j = eq32(b, x, j as u64);
                let en = bit(b, sb, fair.enabled);
                let off = b.pnot(en);
                let y = and(b, as_disabled, is_j);
                let y = and(b, y, off);
                met = or(b, met, y);
            }
        }
        met
    }

    /// Reports `v`, reached from `u`, as the seek's hit unless another thread already did
    fn hit(b: &mut Body, p: &Pp, v: Reg, u: impl Into<Src> + Copy) {
        let h = ld32(b, p.pctl, 4 * P_HIT as u64);
        let free = eq32(b, h, 0);
        when(b, free, |b| {
            let old = cas32(b, p.pctl, 4 * P_HIT as u64, 0u64, 1u64);
            let won = eq32(b, old, 0);
            when(b, won, |b| {
                st32(b, p.pctl, 4 * P_HIT_V as u64, v);
                st32(b, p.pctl, 4 * P_HIT_U as u64, u);
            });
        });
    }

    pub(super) fn seek_init(&self, b: &mut Body, p: &Pp, row: &Row) {
        let r = Self::root1(b, p);
        let cur = ld32(b, p.pctl, 4 * P_CUR as u64);
        let sb = words_at(b, p.sbits, row.s, self.sw);
        let (comp, mark) = (Self::at(b, p.comp, row), Self::at(b, p.mark, row));
        for q in 0..self.k {
            let off = 4 * u64::from(q);
            let c = ld32(b, comp, off);
            let inside = eq32(b, c, r);
            when(b, inside, |b| {
                let v = Self::cell(b, row, q);
                let here = eq32(b, v, cur);
                let m = b.selp(It::U32, 1u64, 0u64, here);
                st32(b, mark, off, m);
                when(b, here, |b| {
                    let met = self.meets(b, p, v, &sb, q);
                    when(b, met, |b| Self::hit(b, p, v, u64::from(HERE)));
                });
            });
        }
    }

    /// A seek parent goes in `col`, free once the components are settled
    pub(super) fn seek_step(&self, b: &mut Body, p: &Pp, e: &Edge) {
        let r = Self::root1(b, p);
        let depth = b.cvt(It::U32, It::U64, p.round);
        let deeper = b.op2(Op2::Add, It::U32, depth, 1);
        let need = b.cvt(It::U32, It::U64, p.need);
        let x = b.cvt(It::U32, It::U64, p.need_x);
        let mut edge_ok = eq32(b, need, u64::from(NEED_ANY_EDGE));
        if !self.live.fair.is_empty() {
            let as_taken = eq32(b, need, u64::from(NEED_TAKEN));
            for (j, fair) in self.live.fair.iter().enumerate() {
                let is_j = eq32(b, x, j as u64);
                let taken = bit(b, &e.eb, fair.step);
                let y = and(b, as_taken, is_j);
                let y = and(b, y, taken);
                edge_ok = or(b, edge_ok, y);
            }
        }
        let (cs, ct) = (Self::at(b, p.comp, &e.s), Self::at(b, p.comp, &e.t));
        let (ms, mt) = (Self::at(b, p.mark, &e.s), Self::at(b, p.mark, &e.t));
        let ct_col = Self::at(b, p.col, &e.t);
        let changed = b.imm(Class::B32, 0);
        for q in 0..self.k {
            let off = 4 * u64::from(q);
            let c = ld32(b, cs, off);
            let m = ld32(b, ms, off);
            let inside = eq32(b, c, r);
            let at_depth = eq32(b, m, depth);
            let go = and(b, inside, at_depth);
            when(b, go, |b| {
                let u = Self::cell(b, &e.s, q);
                self.each_succ(b, e, q, &mut |b, q2| {
                    let o2 = 4 * u64::from(q2);
                    let cv = ld32(b, ct, o2);
                    let inside = eq32(b, cv, r);
                    when(b, inside, |b| {
                        let v = Self::cell(b, &e.t, q2);
                        when(b, edge_ok, |b| Self::hit(b, p, v, u));
                        let old = cas32(b, mt, o2, 0u64, deeper);
                        let won = eq32(b, old, 0);
                        when(b, won, |b| {
                            st32(b, ct_col, o2, u);
                            mov(b, changed, 1u64);
                            let met = self.meets(b, p, v, &e.tb, q2);
                            when(b, met, |b| Self::hit(b, p, v, u));
                        });
                    });
                });
            });
        }
        Self::report_changed(b, p, changed);
    }
}
