//! What a kernel plugs into the model function it inlines: [`Sink`] takes the calls of
//! `successors`, [`TraceSink`] the events of a trace walk, and [`PrunedCodes`] reads the code
//! of a failed check on a pruned successor

use warpspec_lir::ir::Meta;

use crate::isa::{Body, Class, Cmp, Inst, It, Op2, PLogic, Reg, Src};
use crate::lower::R;

/// What a kernel does with the sink calls of the `successors` inlined into it: each method
/// writes the call's effect into the body at the call site. The search's level kernels
/// insert and count (`kernels`), a simulation step checks and picks (`sim`)
pub(crate) trait Sink {
    /// One successor Next generated, before the CONSTRAINT
    fn generated(&self, b: &mut Body);
    /// A value left the range its encoding holds
    fn overflow(&self, b: &mut Body);
    /// A successor the CONSTRAINT keeps, the model's words of it
    fn emit(&self, b: &mut Body, state: Vec<Reg>);
    /// A successor the CONSTRAINT or ACTION_CONSTRAINT pruned failed a check TLC still makes,
    /// with this nonzero u32 code ([`PrunedCodes`] reads it); once per generated copy
    fn pruned(&self, b: &mut Body, code: Reg);
}

/// A walk and its consumer agree on which events can occur.
pub(crate) trait TraceSink {
    fn walk(&self) -> warpspec_lir::traced::TraceWalk;
    fn trace(&self, b: &mut Body, ev: TraceArgs) -> R<Reg>;
}

pub(crate) enum Output<'a> {
    Successors(&'a dyn Sink),
    Trace(&'a dyn TraceSink),
}

/// A trace event's operands, as [`TraceSink::trace`] takes them
#[derive(Debug)]
pub(crate) enum TraceArgs {
    /// A kept successor `state` slot `slot` built, with the u32 count of its copies
    Kept {
        slot: Reg,
        copies: Reg,
        state: Vec<Reg>,
    },
    /// A build that stops the search, at the u64 `site`; which check failed there is the
    /// host's to find, on the CPU
    Overflow { slot: Reg, site: Reg },
    /// A pruned successor that fails a check with the u32 `code`
    Pruned {
        slot: Reg,
        code: Reg,
        cursor: Vec<Reg>,
    },
    /// An enabled build as the ordered walk reports it: the u32 copies, the u32
    /// `warpspec_abi::TracedBuild` outcome the walk decided, its u32 code and u64 site, the
    /// cursor before the build and the successor
    Build {
        slot: Reg,
        copies: Reg,
        outcome: Reg,
        code: Reg,
        site: Reg,
        cursor: Vec<Reg>,
        state: Vec<Reg>,
    },
}

/// The codes that tell apart the failures of the checks on a pruned successor, as the
/// lowering that kept those checks records them ([`warpspec_lir::PrunedCodes`]): a sequence its slot cut short, a PROPERTY conjunct, else an
/// invariant code as `invariants_hold` gives it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct PrunedCodes {
    /// The code of a truncated successor, 0 for a model that has none
    pub truncated: u32,
    /// The flag of a PROPERTY conjunct's code
    pub property: u32,
}

impl PrunedCodes {
    pub fn of(meta: &Meta) -> Self {
        let (truncated, property) =
            (meta.checks.pruned_codes()).map_or((0, 0), |codes| (codes.truncated, codes.property));
        PrunedCodes {
            truncated,
            property,
        }
    }

    /// Predicates of whether the u32 `code` is a truncated successor's, and whether it is a
    /// failed invariant's; zero is neither, and what is neither else is a PROPERTY's
    pub fn classify(self, b: &mut Body, code: Reg) -> (Reg, Reg) {
        let truncated = if self.truncated != 0 {
            b.setp(Cmp::Eq, It::U32, code, u64::from(self.truncated))
        } else {
            b.imm(Class::Pred, 0)
        };
        let prop = b.op2(Op2::And, It::U32, code, u64::from(self.property));
        let no_prop = b.setp(Cmp::Eq, It::U32, prop, 0);
        let nonzero = b.setp(Cmp::Ne, It::U32, code, 0);
        let not_truncated = b.pnot(truncated);
        let inv = b.plogic(PLogic::And, no_prop, nonzero);
        let inv = b.plogic(PLogic::And, inv, not_truncated);
        (truncated, inv)
    }
}

/// `acc = first_failure(acc, c)` of u32 invariant codes: the lowest nonzero one, 0 for none,
/// so a zero `c` leaves `acc`
pub(crate) fn fold_first_failure(b: &mut Body, acc: Reg, c: Reg) {
    let m = b.op2(Op2::Min, It::U32, acc, c);
    let none = b.setp(Cmp::Eq, It::U32, acc, 0);
    let first = b.selp(It::U32, c, m, none);
    let zero = b.setp(Cmp::Eq, It::U32, c, 0);
    b.push(Inst::Selp {
        t: It::U32,
        d: acc,
        a: Src::Reg(acc),
        b: Src::Reg(first),
        p: zero,
    });
}
