//! Strongly connected components by coloring, with trimming of the cells no cycle passes

use warpspec_abi::kernel::{P_ACTIVE, P_NODES};

use crate::isa::{Atom, Body, Class, Cmp, Inst, It, Op2, Src};
use crate::kernels::{mov, update};
use crate::live::product::{Edge, Pp, Prod, Row};
use crate::live::words::{and, atom, eq32, if_else, ld32, ne32, or, st32, when};

impl Prod<'_> {
    pub(super) fn lab_init(&self, b: &mut Body, p: &Pp, row: &Row) {
        let (reach, lab) = (Self::at(b, p.reach, row), Self::at(b, p.lab, row));
        let cnt = b.imm(Class::B32, 0);
        for q in 0..self.k {
            let off = 4 * u64::from(q);
            let r = ld32(b, reach, off);
            let reached = ne32(b, r, 0);
            when(b, reached, |b| {
                st32(b, lab, off, 1u64);
                update(b, Op2::Add, It::U32, cnt, 1);
            });
        }
        let any = ne32(b, cnt, 0);
        when(b, any, |b| {
            atom(b, Atom::Add, Class::B32, p.pctl, 4 * P_NODES as u64, cnt);
        });
    }

    pub(super) fn col_init(&self, b: &mut Body, p: &Pp, row: &Row) {
        let (lab, col) = (Self::at(b, p.lab, row), Self::at(b, p.col, row));
        for q in 0..self.k {
            let off = 4 * u64::from(q);
            let l = ld32(b, lab, off);
            let active = ne32(b, l, 0);
            when(b, active, |b| {
                let v = Self::cell(b, row, q);
                st32(b, col, off, v);
            });
        }
    }

    pub(super) fn col_step(&self, b: &mut Body, p: &Pp, e: &Edge) {
        let (ls, lt) = (Self::at(b, p.lab, &e.s), Self::at(b, p.lab, &e.t));
        let (cs, ct) = (Self::at(b, p.col, &e.s), Self::at(b, p.col, &e.t));
        Self::settle_loop(b, p, |b, changed, again| {
            for q in 0..self.k {
                let l = ld32(b, ls, 4 * u64::from(q));
                let active = ne32(b, l, 0);
                when(b, active, |b| {
                    let c = ld32(b, cs, 4 * u64::from(q));
                    self.each_succ(b, e, q, &mut |b, q2| {
                        let off = 4 * u64::from(q2);
                        let lv = ld32(b, lt, off);
                        let cv = ld32(b, ct, off);
                        let same = eq32(b, lv, l);
                        let less = b.setp(Cmp::Lt, It::U32, cv, c);
                        let go = and(b, same, less);
                        when(b, go, |b| {
                            atom(b, Atom::Max, Class::B32, ct, off, c);
                            Self::changed(b, e, changed, again);
                        });
                    });
                });
            }
        });
    }

    pub(super) fn mark_init(&self, b: &mut Body, p: &Pp, row: &Row) {
        let (lab, col, mark) = (
            Self::at(b, p.lab, row),
            Self::at(b, p.col, row),
            Self::at(b, p.mark, row),
        );
        for q in 0..self.k {
            let off = 4 * u64::from(q);
            let l = ld32(b, lab, off);
            let active = ne32(b, l, 0);
            when(b, active, |b| {
                let v = Self::cell(b, row, q);
                let c = ld32(b, col, off);
                let root = eq32(b, c, v);
                let m = b.selp(It::U32, 1u64, 0u64, root);
                st32(b, mark, off, m);
            });
        }
    }

    pub(super) fn mark_step(&self, b: &mut Body, p: &Pp, e: &Edge) {
        let (ls, lt) = (Self::at(b, p.lab, &e.s), Self::at(b, p.lab, &e.t));
        let (cs, ct) = (Self::at(b, p.col, &e.s), Self::at(b, p.col, &e.t));
        let (ms, mt) = (Self::at(b, p.mark, &e.s), Self::at(b, p.mark, &e.t));
        Self::settle_loop(b, p, |b, changed, again| {
            for q in 0..self.k {
                let off = 4 * u64::from(q);
                let l = ld32(b, ls, off);
                let m = ld32(b, ms, off);
                let active = ne32(b, l, 0);
                let unmarked = eq32(b, m, 0);
                let go = and(b, active, unmarked);
                when(b, go, |b| {
                    let c = ld32(b, cs, off);
                    let hit = b.imm(Class::B32, 0);
                    self.each_succ(b, e, q, &mut |b, q2| {
                        let o2 = 4 * u64::from(q2);
                        let lv = ld32(b, lt, o2);
                        let cv = ld32(b, ct, o2);
                        let mv = ld32(b, mt, o2);
                        let same_l = eq32(b, lv, l);
                        let same_c = eq32(b, cv, c);
                        let marked = ne32(b, mv, 0);
                        let x = and(b, same_l, same_c);
                        let x = and(b, x, marked);
                        b.push(Inst::Selp {
                            t: It::U32,
                            d: hit,
                            a: Src::Imm(1),
                            b: Src::Reg(hit),
                            p: x,
                        });
                    });
                    let any = ne32(b, hit, 0);
                    when(b, any, |b| {
                        st32(b, ms, off, 1u64);
                        // a marked cell of this state may mark another along the stuttering step
                        Self::changed(b, e, changed, again);
                    });
                });
            }
        });
    }

    pub(super) fn settle(&self, b: &mut Body, p: &Pp, row: &Row) {
        let (lab, col, mark, comp) = (
            Self::at(b, p.lab, row),
            Self::at(b, p.col, row),
            Self::at(b, p.mark, row),
            Self::at(b, p.comp, row),
        );
        let active = b.imm(Class::B32, 0);
        for q in 0..self.k {
            let off = 4 * u64::from(q);
            let l = ld32(b, lab, off);
            let live = ne32(b, l, 0);
            when(b, live, |b| {
                let c = ld32(b, col, off);
                let c1 = b.op2(Op2::Add, It::U32, c, 1);
                let m = ld32(b, mark, off);
                let marked = ne32(b, m, 0);
                if_else(
                    b,
                    marked,
                    |b| {
                        st32(b, comp, off, c1);
                        st32(b, lab, off, 0u64);
                    },
                    |b| {
                        st32(b, lab, off, c1);
                        mov(b, active, 1u64);
                    },
                );
            });
        }
        let any = ne32(b, active, 0);
        when(b, any, |b| st32(b, p.pctl, 4 * P_ACTIVE as u64, 1u64));
    }

    pub(super) fn trim_init(&self, b: &mut Body, p: &Pp, row: &Row) {
        let (lab, col, mark) = (
            Self::at(b, p.lab, row),
            Self::at(b, p.col, row),
            Self::at(b, p.mark, row),
        );
        for q in 0..self.k {
            let off = 4 * u64::from(q);
            let l = ld32(b, lab, off);
            let active = ne32(b, l, 0);
            when(b, active, |b| {
                st32(b, col, off, 0u64);
                st32(b, mark, off, 0u64);
            });
        }
    }

    pub(super) fn trim_edge(&self, b: &mut Body, p: &Pp, e: &Edge) {
        let (ls, lt) = (Self::at(b, p.lab, &e.s), Self::at(b, p.lab, &e.t));
        let ct = Self::at(b, p.col, &e.t);
        let ms = Self::at(b, p.mark, &e.s);
        let moves = b.pnot(e.self_loop);
        for q in 0..self.k {
            let off = 4 * u64::from(q);
            let l = ld32(b, ls, off);
            let active = ne32(b, l, 0);
            when(b, active, |b| {
                let out = b.imm(Class::B32, 0);
                self.each_succ(b, e, q, &mut |b, q2| {
                    let o2 = 4 * u64::from(q2);
                    let lv = ld32(b, lt, o2);
                    let same = eq32(b, lv, l);
                    // a cell other than itself: another node, or another state
                    let other = if q2 == q { and(b, same, moves) } else { same };
                    when(b, other, |b| {
                        mov(b, out, 1u64);
                        let c = ld32(b, ct, o2);
                        let none = eq32(b, c, 0);
                        when(b, none, |b| st32(b, ct, o2, 1u64));
                    });
                });
                let has_out = ne32(b, out, 0);
                when(b, has_out, |b| {
                    let m = ld32(b, ms, off);
                    let none = eq32(b, m, 0);
                    when(b, none, |b| st32(b, ms, off, 1u64));
                });
            });
        }
    }

    pub(super) fn trim_cell(&self, b: &mut Body, p: &Pp, row: &Row) {
        let (lab, col, mark, comp) = (
            Self::at(b, p.lab, row),
            Self::at(b, p.col, row),
            Self::at(b, p.mark, row),
            Self::at(b, p.comp, row),
        );
        let changed = b.imm(Class::B32, 0);
        let active = b.imm(Class::B32, 0);
        for q in 0..self.k {
            let off = 4 * u64::from(q);
            let l = ld32(b, lab, off);
            let live = ne32(b, l, 0);
            when(b, live, |b| {
                let c = ld32(b, col, off);
                let m = ld32(b, mark, off);
                let no_in = eq32(b, c, 0);
                let no_out = eq32(b, m, 0);
                let alone = or(b, no_in, no_out);
                if_else(
                    b,
                    alone,
                    |b| {
                        let v = Self::cell(b, row, q);
                        let v1 = b.op2(Op2::Add, It::U32, v, 1);
                        st32(b, comp, off, v1);
                        st32(b, lab, off, 0u64);
                        mov(b, changed, 1u64);
                    },
                    |b| mov(b, active, 1u64),
                );
            });
        }
        Self::report_changed(b, p, changed);
        let any = ne32(b, active, 0);
        when(b, any, |b| st32(b, p.pctl, 4 * P_ACTIVE as u64, 1u64));
    }
}
