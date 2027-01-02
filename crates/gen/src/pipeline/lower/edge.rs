//! State parameters of a shared statement, in declaration and call order.

use warpspec_lir::build::{BuildResult, FnBuilder, StagedArg, StagedLocal};
use warpspec_lir::ir::Pass;

use super::stop::{LR, bug};
use super::words_ty;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Side {
    Current,
    Next,
}

#[derive(Clone, Copy, Default)]
pub struct Sides {
    current: bool,
    next: bool,
}

impl FromIterator<Side> for Sides {
    fn from_iter<I: IntoIterator<Item = Side>>(iter: I) -> Self {
        let mut sides = Self::default();
        for side in iter {
            match side {
                Side::Current => sides.current = true,
                Side::Next => sides.next = true,
            }
            if sides.current && sides.next {
                break;
            }
        }
        sides
    }
}

impl Sides {
    fn params(self) -> impl Iterator<Item = Side> {
        [
            self.current.then_some(Side::Current),
            self.next.then_some(Side::Next),
        ]
        .into_iter()
        .flatten()
    }

    pub fn declare(self, f: &mut FnBuilder<'_>, words: u64) -> BuildResult<EdgeStates> {
        let mut states = EdgeStates::default();
        for side in self.params() {
            let (slot, name) = match side {
                Side::Current => (&mut states.current, "s"),
                Side::Next => (&mut states.next, "t"),
            };
            *slot = Some(f.param(name, words_ty(words), Pass::Value)?);
        }
        Ok(states)
    }

    pub fn args(self, states: &EdgeStates) -> Option<Vec<StagedArg>> {
        self.params()
            .map(|side| states.at(side).map(StagedArg::local_ref))
            .collect()
    }
}

/// Shared statements can read either state alone, both, or neither.
#[derive(Clone, Default)]
pub struct EdgeStates {
    current: Option<StagedLocal>,
    next: Option<StagedLocal>,
}

impl EdgeStates {
    pub fn new(current: StagedLocal, next: Option<StagedLocal>) -> Self {
        Self {
            current: Some(current),
            next,
        }
    }

    /// The one state a walk of Init writes, which follows none
    pub fn initial(next: StagedLocal) -> Self {
        Self {
            current: None,
            next: Some(next),
        }
    }

    pub fn set_current(&mut self, current: StagedLocal) {
        self.current = Some(current);
    }

    pub fn at(&self, side: Side) -> Option<&StagedLocal> {
        match side {
            Side::Current => self.current.as_ref(),
            Side::Next => self.next.as_ref(),
        }
    }

    pub fn read(&self, side: Side) -> LR<&StagedLocal> {
        match self.at(side) {
            Some(state) => Ok(state),
            None => bug(format!("missing state for {side:?} read")),
        }
    }
}
