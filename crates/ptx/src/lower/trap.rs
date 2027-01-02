//! What a trap does to the code around it. PTX can end a thread or jump out of the walk, but
//! either costs every state: a branch out of nested code moves the point where the threads of a
//! warp join again to the end of the walk. So a trap only marks the walk, as the C backends'
//! `ws_trap` does, and the code goes on, on values nothing reads: a checked index or divisor has
//! a harmless one in its place, a loop takes no other turn, and the sink hears nothing more

use crate::isa::{Body, Class, Inst, PLogic, Reg, Src};

/// Whether the walk translated into a body has trapped
pub(crate) struct Trap {
    flag: Reg,
    /// Whether the code written so far can trap. What comes later in a loop's body cannot have
    /// run before what comes earlier, as no turn follows a trap
    reached: bool,
}

impl Trap {
    pub fn new(b: &mut Body) -> Self {
        Self {
            flag: b.imm(Class::Pred, 0),
            reached: false,
        }
    }

    /// Traps when `p` holds
    pub fn when(&mut self, b: &mut Body, p: Reg) {
        b.push(Inst::PLogic {
            op: PLogic::Or,
            d: self.flag,
            a: self.flag,
            b: p,
        });
        self.reached = true;
    }

    /// Traps whenever the code gets here
    pub fn always(&mut self, b: &mut Body) {
        if b.live() {
            b.push(Inst::Mov {
                d: self.flag,
                a: Src::Imm(1),
            });
            self.reached = true;
        }
    }

    /// Goes to `exit` after a trap, whose values cannot be trusted to end a loop or a recursion
    pub fn leave(&self, b: &mut Body, exit: u32) {
        if self.reached {
            b.branch(self.flag, true, exit);
        }
    }

    /// Writes what `effect` does, which a trap before it suppresses
    pub fn guard<T>(&self, b: &mut Body, effect: impl FnOnce(&mut Body) -> T) -> T {
        let skip = b.label();
        self.leave(b, skip);
        let out = effect(b);
        if self.reached {
            b.place(skip);
        }
        out
    }

    /// Ends the walk: a copy of each register of `regs`, which after a trap holds the value
    /// beside it instead, once `handle` ran. Code that cannot trap costs nothing
    pub fn settle(
        self,
        b: &mut Body,
        regs: &[(Reg, u64)],
        handle: impl FnOnce(&mut Body),
    ) -> Vec<Reg> {
        if !self.reached {
            return regs.iter().map(|&(r, _)| r).collect();
        }
        let out: Vec<Reg> = regs.iter().map(|&(r, _)| b.copy(r)).collect();
        let done = b.label();
        b.branch(self.flag, false, done);
        handle(b);
        for (&d, &(_, v)) in out.iter().zip(regs) {
            b.push(Inst::Mov { d, a: Src::Imm(v) });
        }
        b.place(done);
        out
    }
}
