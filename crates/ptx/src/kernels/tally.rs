//! What a launch's threads count and which failures they met, until a kernel flushes them into
//! the stats words

use crate::isa::{Body, Class, Cmp, It, Op2, PLogic, Reg};
use crate::kernels::frame::{flush, flush_inv, mov, update};
use crate::kernels::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT};
use crate::lower::{PrunedCodes, fold_first_failure};

/// The failures a thread met: the error bits, 64 bits, and the lowest nonzero invariant code
#[derive(Clone, Copy)]
pub(crate) struct Failures {
    err: Reg,
    inv: Reg,
}

impl Failures {
    pub(super) fn new(b: &mut Body) -> Self {
        Failures {
            err: b.imm(Class::B64, 0),
            inv: b.imm(Class::B32, 0),
        }
    }

    /// Sets the error bits `bits`, an immediate
    pub(crate) fn add(&self, b: &mut Body, bits: u64) {
        update(b, Op2::Or, It::U64, self.err, bits);
    }

    /// Sets the error bits in the register `bits`
    pub(super) fn add_reg(&self, b: &mut Body, bits: Reg) {
        update(b, Op2::Or, It::U64, self.err, bits);
    }

    /// Takes a state's invariant code, 0 when its invariants hold
    pub(super) fn invariant(&self, b: &mut Body, code: Reg) {
        let failed = b.setp(Cmp::Ne, It::U32, code, 0);
        let e = b.selp(It::U64, ERR_INVARIANT, 0, failed);
        self.add_reg(b, e);
        fold_first_failure(b, self.inv, code);
    }

    /// Takes the invariant code of the only state the thread checks, its error bit added apart
    pub(crate) fn only_code(&self, b: &mut Body, code: Reg) {
        mov(b, self.inv, code);
    }

    /// Takes the failed check of a pruned successor, which is never inserted or appended: a
    /// sequence cut short is an encoding error, a failed invariant counts as a kept state's
    /// does, and a PROPERTY conjunct is the liveness pass's
    pub(super) fn pruned(&self, b: &mut Body, codes: PrunedCodes, code: Reg) {
        let (truncated, inv) = codes.classify(b, code);
        let e = b.selp(It::U64, ERR_ENCODING, 0, truncated);
        self.add_reg(b, e);
        let e = b.selp(It::U64, ERR_INVARIANT, 0, inv);
        self.add_reg(b, e);
        let c = b.selp(It::U32, code, 0, inv);
        fold_first_failure(b, self.inv, c);
    }

    /// Takes a state's successor `count`: none is a deadlock where `check` holds
    pub(crate) fn deadlock(&self, b: &mut Body, count: Reg, check: Reg) {
        let none = b.setp(Cmp::Eq, It::U32, count, 0);
        let dead = b.plogic(PLogic::And, none, check);
        let e = b.selp(It::U64, ERR_DEADLOCK, 0, dead);
        self.add_reg(b, e);
    }

    /// Takes a failed invariant's code, its error bit added apart; 0 is none
    pub(super) fn code(&self, b: &mut Body, code: Reg) {
        fold_first_failure(b, self.inv, code);
    }

    /// Whether the thread met one of the errors `bits`, a predicate
    pub(super) fn has(&self, b: &mut Body, bits: u64) -> Reg {
        let set = b.op2(Op2::And, It::U64, self.err, bits);
        b.setp(Cmp::Ne, It::U64, set, 0)
    }

    /// Adds `counts` (generated, generated in the model, added) and the failures into `stats`
    pub(super) fn flush(&self, b: &mut Body, stats: Reg, counts: [Reg; 3]) {
        let [all, in_model, added] = counts;
        flush(b, stats, [all, in_model, added, self.err]);
        flush_inv(b, stats, self.inv);
    }
}

/// A search kernel's counters, 64 bits each, and its failures
#[derive(Clone, Copy)]
pub(crate) struct Tally {
    pub(super) gen_all: Reg,
    pub(super) gen_in: Reg,
    pub(super) added: Reg,
    pub(crate) fail: Failures,
}

impl Tally {
    pub(crate) fn new(b: &mut Body) -> Self {
        Tally {
            gen_all: b.imm(Class::B64, 0),
            gen_in: b.imm(Class::B64, 0),
            added: b.imm(Class::B64, 0),
            fail: Failures::new(b),
        }
    }

    pub(crate) fn flush(&self, b: &mut Body, stats: Reg) {
        self.fail
            .flush(b, stats, [self.gen_all, self.gen_in, self.added]);
    }
}
