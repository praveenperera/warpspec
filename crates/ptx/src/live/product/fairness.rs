//! Which components a fair accepting behavior can stay in

use warpspec_abi::kernel::{F_ACCEPT, F_CYCLIC, F_DISCARD, P_ACTIVE, P_AGAIN, P_FOUND};

use crate::isa::{Atom, Body, Class, It, Op2, Reg};
use crate::kernels::mov;
use crate::live::product::{Edge, Pp, Prod, Row};
use crate::live::words::{
    and, atom, bit, eq32, flag, if_else, ld32, ne32, or, set_flag, st32, unless, when, words_at,
};

impl Prod<'_> {
    pub(super) fn flags_cell(&self, b: &mut Body, p: &Pp, row: &Row) {
        let sb = words_at(b, p.sbits, row.s, self.sw);
        let comp = Self::at(b, p.comp, row);
        for q in 0..self.k {
            let r = ld32(b, comp, 4 * u64::from(q));
            let settled = ne32(b, r, 0);
            when(b, settled, |b| {
                let f = self.flags_of(b, p.flags, r);
                for &i in &self.acc[q as usize] {
                    set_flag(b, f, F_ACCEPT + i);
                }
                for (j, fair) in self.live.fair.iter().enumerate() {
                    let en = bit(b, &sb, fair.enabled);
                    let (on, off) = (self.fb(j, 0), self.fb(j, 1));
                    if_else(b, en, |b| set_flag(b, f, on), |b| set_flag(b, f, off));
                }
            });
        }
    }

    pub(super) fn flags_edge(&self, b: &mut Body, p: &Pp, e: &Edge) {
        let (cs, ct) = (Self::at(b, p.comp, &e.s), Self::at(b, p.comp, &e.t));
        for q in 0..self.k {
            let r = ld32(b, cs, 4 * u64::from(q));
            let settled = ne32(b, r, 0);
            when(b, settled, |b| {
                let inside = b.imm(Class::B32, 0);
                self.each_succ(b, e, q, &mut |b, q2| {
                    let rv = ld32(b, ct, 4 * u64::from(q2));
                    let same = eq32(b, rv, r);
                    when(b, same, |b| mov(b, inside, 1u64));
                });
                let any = ne32(b, inside, 0);
                when(b, any, |b| {
                    let f = self.flags_of(b, p.flags, r);
                    set_flag(b, f, F_CYCLIC);
                    for (j, fair) in self.live.fair.iter().enumerate() {
                        let taken = bit(b, &e.eb, fair.step);
                        let fb = self.fb(j, 2);
                        when(b, taken, |b| set_flag(b, f, fb));
                    }
                });
            });
        }
    }

    fn fairness(&self, b: &mut Body, f: Reg, disc: Reg, prune: Reg) {
        for (j, fair) in self.live.fair.iter().enumerate() {
            let open = eq32(b, disc, 0);
            when(b, open, |b| {
                let taken = flag(b, f, self.fb(j, 2));
                unless(b, taken, |b| {
                    if fair.strong {
                        let enabled = flag(b, f, self.fb(j, 0));
                        let fb = self.fb(j, 3);
                        when(b, enabled, |b| {
                            set_flag(b, f, fb);
                            mov(b, prune, 1u64);
                        });
                    } else {
                        // A is enabled throughout and never taken: no cycle here is fair
                        let disabled = flag(b, f, self.fb(j, 1));
                        unless(b, disabled, |b| mov(b, disc, 1u64));
                    }
                });
            });
        }
    }

    pub(super) fn verdict(&self, b: &mut Body, p: &Pp, row: &Row) {
        let comp = Self::at(b, p.comp, row);
        for q in 0..self.k {
            let v = Self::cell(b, row, q);
            let v1 = b.op2(Op2::Add, It::U32, v, 1);
            let r = ld32(b, comp, 4 * u64::from(q));
            let root = eq32(b, r, v1);
            when(b, root, |b| {
                let f = self.flags_of(b, p.flags, v1);
                let cyclic = flag(b, f, F_CYCLIC);
                let mut discard = b.pnot(cyclic);
                for i in 0..self.n_acc {
                    let met = flag(b, f, F_ACCEPT + i);
                    let missed = b.pnot(met);
                    discard = or(b, discard, missed);
                }
                let disc = b.selp(It::U32, 1u64, 0u64, discard);
                let prune = b.imm(Class::B32, 0);
                self.fairness(b, f, disc, prune);
                let discarded = ne32(b, disc, 0);
                if_else(
                    b,
                    discarded,
                    |b| set_flag(b, f, F_DISCARD),
                    |b| {
                        let pruned = ne32(b, prune, 0);
                        if_else(
                            b,
                            pruned,
                            |b| st32(b, p.pctl, 4 * P_AGAIN as u64, 1u64),
                            |b| {
                                atom(b, Atom::Min, Class::B32, p.pctl, 4 * P_FOUND as u64, v);
                            },
                        );
                    },
                );
            });
        }
    }

    pub(super) fn prune(&self, b: &mut Body, p: &Pp, row: &Row) {
        let sb = words_at(b, p.sbits, row.s, self.sw);
        let (comp, lab) = (Self::at(b, p.comp, row), Self::at(b, p.lab, row));
        let active = b.imm(Class::B32, 0);
        for q in 0..self.k {
            let off = 4 * u64::from(q);
            let r = ld32(b, comp, off);
            let settled = ne32(b, r, 0);
            when(b, settled, |b| {
                let f = self.flags_of(b, p.flags, r);
                let dropped = flag(b, f, F_DISCARD);
                let keep = b.selp(It::U32, 0u64, 1u64, dropped);
                let pruned = b.imm(Class::B32, 0);
                for (j, fair) in self.live.fair.iter().enumerate() {
                    let kept = ne32(b, keep, 0);
                    when(b, kept, |b| {
                        let cut = flag(b, f, self.fb(j, 3));
                        when(b, cut, |b| {
                            mov(b, pruned, 1u64);
                            let en = bit(b, &sb, fair.enabled);
                            when(b, en, |b| mov(b, keep, 0u64));
                        });
                    });
                }
                st32(b, comp, off, 0u64);
                let k1 = ne32(b, keep, 0);
                let p1 = ne32(b, pruned, 0);
                let rejoin = and(b, k1, p1);
                when(b, rejoin, |b| {
                    st32(b, lab, off, r);
                    mov(b, active, 1u64);
                });
            });
        }
        let any = ne32(b, active, 0);
        when(b, any, |b| st32(b, p.pctl, 4 * P_ACTIVE as u64, 1u64));
    }
}
