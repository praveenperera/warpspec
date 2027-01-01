//! What encloses the statements being built: which locals they see and which jumps they may make
//!
//! Every block a builder opens is one [`Frame`] on one stack, so a scope, a loop, a switch arm
//! and a labeled block begin and end together. [`super::function::FnState::nested`] is the only
//! place that enters and leaves one

use super::error::{BuildError, BuildResult};
use crate::ir::Label;

/// What a block is the body of, which decides the jumps that may leave it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Frame {
    /// A plain block or an `if` branch, which every jump may leave
    Plain,
    /// A loop body, where `break` and `continue` end
    Loop,
    /// A switch arm, which a `break` may not leave: C would end the switch instead
    SwitchArm,
    /// A labeled block, which only an exit to its own label may leave
    Labeled(Label),
}

/// The blocks around the statement being built, innermost last, each with the ID of its scope
pub(super) struct Enclosing {
    frames: Vec<(u64, Frame)>,
    next_scope: u64,
}

impl Enclosing {
    /// The scope of the parameters and the function's own body, which is never left
    const FUNCTION: u64 = 0;

    pub(super) fn new() -> Self {
        Self {
            frames: Vec::new(),
            next_scope: Self::FUNCTION + 1,
        }
    }

    pub(super) fn enter(&mut self, frame: Frame) -> BuildResult<()> {
        let scope = self.next_scope;
        self.next_scope = scope
            .checked_add(1)
            .ok_or(BuildError::CapacityOverflow("lexical scope IDs exhausted"))?;
        self.frames.push((scope, frame));
        Ok(())
    }

    pub(super) fn leave(&mut self) {
        self.frames.pop();
    }

    /// The scope a local declared here belongs to
    pub(super) fn scope(&self) -> u64 {
        self.frames
            .last()
            .map_or(Self::FUNCTION, |&(scope, _)| scope)
    }

    /// Whether a local declared in `scope` is visible here
    pub(super) fn sees(&self, scope: u64) -> bool {
        scope == Self::FUNCTION || self.frames.iter().any(|&(open, _)| open == scope)
    }

    fn outward(&self) -> impl Iterator<Item = Frame> {
        self.frames.iter().rev().map(|&(_, frame)| frame)
    }

    pub(super) fn check_break(&self) -> BuildResult<()> {
        match self.outward().find(|&f| f != Frame::Plain) {
            Some(Frame::Loop) => Ok(()),
            Some(Frame::Plain | Frame::SwitchArm | Frame::Labeled(_)) | None => {
                Err(BuildError::ControlFlowCrossing(
                    "break outside a loop, leaving a switch arm, or crossing a labeled block",
                ))
            }
        }
    }

    pub(super) fn check_continue(&self) -> BuildResult<()> {
        match self
            .outward()
            .find(|f| !matches!(f, Frame::Plain | Frame::SwitchArm))
        {
            Some(Frame::Loop) => Ok(()),
            Some(Frame::Plain | Frame::SwitchArm | Frame::Labeled(_)) | None => {
                Err(BuildError::ControlFlowCrossing(
                    "continue outside a loop or crossing a labeled block",
                ))
            }
        }
    }

    pub(super) fn check_return(&self) -> BuildResult<()> {
        match self.innermost_label() {
            None => Ok(()),
            Some(_) => Err(BuildError::ControlFlowCrossing(
                "return cannot cross a labeled block",
            )),
        }
    }

    /// The one label an exit may name here
    pub(super) fn innermost_label(&self) -> Option<Label> {
        self.outward().find_map(|f| match f {
            Frame::Labeled(label) => Some(label),
            Frame::Plain | Frame::Loop | Frame::SwitchArm => None,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Whether `break`, `continue` and `return` are allowed inside `frames`, outermost first
    fn jumps(frames: &[Frame]) -> [bool; 3] {
        let mut e = Enclosing::new();
        for &frame in frames {
            e.enter(frame).expect("a scope ID");
        }
        [e.check_break(), e.check_continue(), e.check_return()].map(|r| r.is_ok())
    }

    #[test]
    fn a_jump_leaves_only_what_every_backend_can_leave() {
        use Frame::{Labeled, Loop, Plain, SwitchArm};
        let label = Labeled(Label(0));
        for (frames, want) in [
            (&[][..], [false, false, true]),
            (&[Plain], [false, false, true]),
            (&[Loop, Plain], [true, true, true]),
            (&[Loop, SwitchArm], [false, true, true]),
            (&[Loop, SwitchArm, Plain], [false, true, true]),
            (&[SwitchArm, Loop], [true, true, true]),
            (&[Loop, label], [false, false, false]),
            (&[Loop, label, SwitchArm], [false, false, false]),
            (&[label, Loop, Plain], [true, true, false]),
        ] {
            assert_eq!(jumps(frames), want, "{frames:?}");
        }
    }

    #[test]
    fn leaving_a_block_hides_its_locals_and_its_label() {
        let mut e = Enclosing::new();
        e.enter(Frame::Labeled(Label(3))).expect("a scope ID");
        let outer = e.scope();
        e.enter(Frame::Labeled(Label(4))).expect("a scope ID");
        let inner = e.scope();
        assert!(e.sees(Enclosing::FUNCTION) && e.sees(outer) && e.sees(inner));
        assert_eq!(e.innermost_label(), Some(Label(4)));
        e.leave();
        assert!(e.sees(outer) && !e.sees(inner));
        assert_eq!(e.innermost_label(), Some(Label(3)));
        e.enter(Frame::Plain).expect("a scope ID");
        assert!(!e.sees(inner), "a scope ID is used once");
    }
}
