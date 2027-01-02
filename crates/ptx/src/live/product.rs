//! The product of the recorded graph with one check's tableau: the rows and edges its sweeps
//! walk, and which cells are reachable

mod components;
mod fairness;
mod lasso;

use warpspec_abi::kernel::{P_CHANGED, fair_bit, flag_words};
use warpspec_lir::meta::{Check, LiveMeta};

use crate::isa::{Body, Class, Cmp, Function, Inst, It, Mt, Op2, Reg, Space, Src};
use crate::kernels::{entry, mov, params, tid};
use crate::live::words::{at32, cas32, eq32, ld32, lits_ok, ne32, st32, when, when_opt, words_at};
use crate::live::{PROD_PARAMS, PROD_PTRS, Sweep};
use crate::lower::R;

/// One liveness check's sweeps: its tableau and the model's fairness, unrolled
pub(super) struct Prod<'a> {
    c: usize,
    chk: &'a Check,
    live: &'a LiveMeta,
    k: u32,
    n_acc: u32,
    fw: u32,
    sw: u64,
    ew: u64,
    /// The acceptance sets each node is in
    acc: Vec<Vec<u32>>,
}

/// A sweep's parameters
struct Pp {
    src: Reg,
    dst: Reg,
    sbits: Reg,
    ebits: Reg,
    pctl: Reg,
    reach: Reg,
    par: Reg,
    lab: Reg,
    col: Reg,
    mark: Reg,
    comp: Reg,
    flags: Reg,
    round: Reg,
    need: Reg,
    need_x: Reg,
}

/// A thread's state: its id, its cells' first id, and the byte offset of its row of cells
struct Row {
    s: Reg,
    sk: Reg,
    off: Reg,
}

/// An edge sweep's thread: its edge, source and target rows, the step and state literals of
/// every tableau node over its atoms, and whether it is a self-loop
struct Edge {
    eb: Vec<Reg>,
    tb: Vec<Reg>,
    s: Row,
    t: Row,
    sok: Vec<Option<Reg>>,
    tok: Vec<Option<Reg>>,
    self_loop: Reg,
}

/// What one thread of a sweep does: a sweep runs a thread per edge or per state
enum SweepBody<'a> {
    Edge(fn(&Prod<'a>, &mut Body, &Pp, &Edge)),
    State(fn(&Prod<'a>, &mut Body, &Pp, &Row)),
}

impl SweepBody<'_> {
    fn of(sweep: Sweep) -> Self {
        match sweep {
            Sweep::ReachInit => SweepBody::State(Prod::reach_init),
            Sweep::ReachStep => SweepBody::Edge(Prod::reach_step),
            Sweep::LabInit => SweepBody::State(Prod::lab_init),
            Sweep::ColInit => SweepBody::State(Prod::col_init),
            Sweep::ColStep => SweepBody::Edge(Prod::col_step),
            Sweep::MarkInit => SweepBody::State(Prod::mark_init),
            Sweep::MarkStep => SweepBody::Edge(Prod::mark_step),
            Sweep::Settle => SweepBody::State(Prod::settle),
            Sweep::FlagsCell => SweepBody::State(Prod::flags_cell),
            Sweep::FlagsEdge => SweepBody::Edge(Prod::flags_edge),
            Sweep::Verdict => SweepBody::State(Prod::verdict),
            Sweep::Prune => SweepBody::State(Prod::prune),
            Sweep::Start => SweepBody::State(Prod::start),
            Sweep::SeekInit => SweepBody::State(Prod::seek_init),
            Sweep::SeekStep => SweepBody::Edge(Prod::seek_step),
            Sweep::TrimInit => SweepBody::State(Prod::trim_init),
            Sweep::TrimEdge => SweepBody::Edge(Prod::trim_edge),
            Sweep::TrimCell => SweepBody::State(Prod::trim_cell),
        }
    }
}

impl<'a> Prod<'a> {
    pub(super) fn new(c: usize, chk: &'a Check, live: &'a LiveMeta) -> R<Self> {
        let k = chk.nodes.len() as u32;
        let n_acc = chk.accept.len() as u32;
        let mut acc = vec![Vec::new(); k as usize];
        for (i, set) in chk.accept.iter().enumerate() {
            for &q in set {
                acc[q as usize].push(i as u32);
            }
        }
        let fw = flag_words(chk.accept.len(), live.fair.len()).ok_or_else(|| {
            format!(
                "{} has more component flags than a kernel numbers",
                chk.property
            )
        })?;
        Ok(Prod {
            c,
            chk,
            live,
            k,
            n_acc,
            fw,
            sw: live.state_words() as u64,
            ew: live.step_words() as u64,
            acc,
        })
    }

    fn lits(&self, q: u32) -> &[u32] {
        &self.chk.nodes[q as usize].lits
    }

    pub(super) fn succ(&self, q: u32) -> &[u32] {
        &self.chk.nodes[q as usize].succ
    }

    fn fb(&self, j: usize, which: u32) -> u32 {
        fair_bit(self.n_acc, j as u32, which)
    }

    /// The row of state `s`, a u32
    fn row(&self, b: &mut Body, s: Reg) -> Row {
        let sk = b.op2(Op2::Mul, It::U32, s, u64::from(self.k));
        let s64 = b.cvt(It::U64, It::U32, s);
        let off = b.op2(Op2::Mul, It::U64, s64, u64::from(self.k) * 4);
        Row { s, sk, off }
    }

    /// The address of `base`'s cells of `row`; cell q is 4q bytes past it
    fn at(b: &mut Body, base: Reg, row: &Row) -> Reg {
        b.op2(Op2::Add, It::U64, base, row.off)
    }

    /// Cell q of `row`'s id
    fn cell(b: &mut Body, row: &Row, q: u32) -> Reg {
        b.op2(Op2::Add, It::U32, row.sk, u64::from(q))
    }

    /// The flags of the component whose root + 1 is `r`
    fn flags_of(&self, b: &mut Body, flags: Reg, r1: Reg) -> Reg {
        let r = b.op2(Op2::Sub, It::U32, r1, 1);
        let r64 = b.cvt(It::U64, It::U32, r);
        let off = b.op2(Op2::Mul, It::U64, r64, u64::from(self.fw) * 4);
        b.op2(Op2::Add, It::U64, flags, off)
    }

    /// The sweep's kernel
    pub(super) fn sweep(&self, sweep: Sweep) -> Function {
        let mut b = Body::default();
        let ptrs: Vec<bool> = (0..PROD_PARAMS.len()).map(|i| i < PROD_PTRS).collect();
        let r = params(&mut b, &PROD_PARAMS, &ptrs);
        let p = Pp {
            src: r[0],
            dst: r[1],
            sbits: r[2],
            ebits: r[3],
            pctl: r[4],
            reach: r[5],
            par: r[6],
            lab: r[7],
            col: r[8],
            mark: r[9],
            comp: r[10],
            flags: r[11],
            round: r[14],
            need: r[15],
            need_x: r[16],
        };
        let (lo, n) = (r[12], r[13]);
        let t = tid(&mut b);
        let done = b.label();
        let out = b.setp(Cmp::Ge, It::U64, t, n);
        b.branch(out, true, done);
        let i = b.op2(Op2::Add, It::U64, lo, t);
        match SweepBody::of(sweep) {
            SweepBody::Edge(run) => {
                let e = self.edge(&mut b, &p, i);
                run(self, &mut b, &p, &e);
            }
            SweepBody::State(run) => {
                let s = b.cvt(It::U32, It::U64, i);
                let row = self.row(&mut b, s);
                run(self, &mut b, &p, &row);
            }
        }
        b.place(done);
        b.push(Inst::Ret);
        entry(&sweep.kernel(self.c), &PROD_PARAMS, b)
    }

    /// Edge `e`'s thread: its rows and its literals over every node
    fn edge(&self, b: &mut Body, p: &Pp, e: Reg) -> Edge {
        let sa = at32(b, p.src, e);
        let s = b.ld(Space::GlobalNc, Mt::U32, sa, 0);
        let da = at32(b, p.dst, e);
        let t = b.ld(Space::GlobalNc, Mt::U32, da, 0);
        let eb = words_at(b, p.ebits, e, self.ew);
        let tb = words_at(b, p.sbits, t, self.sw);
        let sok = (0..self.k)
            .map(|q| lits_ok(b, &eb, self.lits(q), true))
            .collect();
        let mut tok = vec![None; self.k as usize];
        let mut seen = vec![false; self.k as usize];
        for q in 0..self.k {
            for &q2 in self.succ(q) {
                if !seen[q2 as usize] {
                    seen[q2 as usize] = true;
                    tok[q2 as usize] = lits_ok(b, &tb, self.lits(q2), false);
                }
            }
        }
        let self_loop = eq32(b, s, t);
        let s = self.row(b, s);
        let t = self.row(b, t);
        Edge {
            eb,
            tb,
            s,
            t,
            sok,
            tok,
            self_loop,
        }
    }

    /// Calls `f(b, q2)` for each product successor (t, q2) of cell (s, q) along the edge
    fn each_succ(&self, b: &mut Body, e: &Edge, q: u32, f: &mut dyn FnMut(&mut Body, u32)) {
        when_opt(b, e.sok[q as usize], |b| {
            for &q2 in self.succ(q) {
                when_opt(b, e.tok[q2 as usize], |b| f(b, q2));
            }
        });
    }

    /// Repeats `body` while it asks to: a stuttering edge stays on one state, so its thread
    /// goes round until that state's cells settle. `body` gets `changed` and `again` flags
    /// (u32s), and sets `again` with [`Prod::changed`]
    fn settle_loop(b: &mut Body, p: &Pp, body: impl Fn(&mut Body, Reg, Reg)) {
        let changed = b.imm(Class::B32, 0);
        let again = b.imm(Class::B32, 0);
        let top = b.label();
        b.place(top);
        mov(b, again, 0u64);
        body(b, changed, again);
        let more = ne32(b, again, 0);
        b.branch(more, true, top);
        Self::report_changed(b, p, changed);
    }

    /// Records a change, and that the thread goes round again when its edge is a self-loop
    fn changed(b: &mut Body, e: &Edge, changed: Reg, again: Reg) {
        mov(b, changed, 1u64);
        b.push(Inst::Selp {
            t: It::U32,
            d: again,
            a: Src::Imm(1),
            b: Src::Reg(again),
            p: e.self_loop,
        });
    }

    fn report_changed(b: &mut Body, p: &Pp, changed: Reg) {
        let any = ne32(b, changed, 0);
        when(b, any, |b| st32(b, p.pctl, 4 * P_CHANGED as u64, 1u64));
    }

    fn reach_init(&self, b: &mut Body, p: &Pp, row: &Row) {
        let sb = words_at(b, p.sbits, row.s, self.sw);
        let reach = Self::at(b, p.reach, row);
        for q in 0..self.k {
            if !self.chk.nodes[q as usize].init {
                continue;
            }
            let ok = lits_ok(b, &sb, self.lits(q), false);
            when_opt(b, ok, |b| st32(b, reach, 4 * u64::from(q), 1u64));
        }
    }

    fn reach_step(&self, b: &mut Body, p: &Pp, e: &Edge) {
        let (rs, rt) = (Self::at(b, p.reach, &e.s), Self::at(b, p.reach, &e.t));
        let pt = Self::at(b, p.par, &e.t);
        Self::settle_loop(b, p, |b, changed, again| {
            for q in 0..self.k {
                let r = ld32(b, rs, 4 * u64::from(q));
                let reached = ne32(b, r, 0);
                when(b, reached, |b| {
                    let u = Self::cell(b, &e.s, q);
                    self.each_succ(b, e, q, &mut |b, q2| {
                        let off = 4 * u64::from(q2);
                        let rv = ld32(b, rt, off);
                        let fresh = eq32(b, rv, 0);
                        when(b, fresh, |b| {
                            let old = cas32(b, rt, off, 0u64, 2u64);
                            let won = eq32(b, old, 0);
                            when(b, won, |b| {
                                st32(b, pt, off, u);
                                Self::changed(b, e, changed, again);
                            });
                        });
                    });
                });
            }
        });
    }
}
