//! Search visitors receive replay cursors only. The backend adapter keeps
//! ownership of the raw Init, display and physical build buffers.

use super::{Batch, OrderedRow, Root, States, ordered_rows};
use crate::search::{Candidate, Error, Expand, Seen};

pub(crate) struct Replay<'a, X>(&'a mut X);

pub(crate) struct Seed<'a, X> {
    states: States,
    backend: &'a X,
}

impl<X: Expand> Seed<'_, X> {
    pub(crate) fn roots(
        &self,
        width: usize,
    ) -> Result<impl Iterator<Item = Root<'_>>, Error<X::Error>> {
        self.states
            .roots(width, self.backend.init_at(), self.backend.init_pruned())
            .map_err(Error::Evidence)
    }

    pub(crate) fn failures(&self, index: usize) -> Option<&[u32]> {
        self.backend.init_failures(index)
    }
}

impl<'a, X: Expand> Replay<'a, X> {
    pub(crate) fn new(x: &'a mut X) -> Self {
        Self(x)
    }

    pub(crate) fn drop_paths(&mut self) {
        self.0.drop_paths();
    }

    pub(crate) fn seed(self) -> Result<Seed<'a, X>, Error<X::Error>> {
        Ok(Seed {
            states: self.0.init().map_err(Error::Expand)?,
            backend: self.0,
        })
    }

    pub(crate) fn ordered_init(self) -> Result<impl Iterator<Item = Candidate>, Error<X::Error>> {
        let roots = self
            .0
            .ordered_init()
            .map_err(Error::Expand)?
            .ok_or(Error::Evidence("missing ordered Init"))?;
        Ok(roots.into_iter().map(Candidate::checked))
    }

    pub(crate) fn action_ids(&self) -> &[u32] {
        self.0.action_ids()
    }

    pub(crate) fn ordered(
        &mut self,
        states: &[u64],
        len: usize,
    ) -> Result<impl Iterator<Item = OrderedRow> + use<X>, Error<X::Error>> {
        let rows = self
            .0
            .ordered_expand(states)
            .map_err(Error::Expand)?
            .ok_or(Error::Evidence("missing ordered builds"))?;
        if rows.len() > len {
            return Err(Error::Evidence("extra expansion rows"));
        }
        Ok(ordered_rows(rows, self.0.check_deadlock()))
    }

    pub(crate) fn display(
        self,
        states: &[u64],
        seen: &(dyn Seen + Sync),
    ) -> Result<Batch, Error<X::Error>> {
        let width = self.0.words().max(1);
        self.0
            .expand_unseen(states, seen)
            .map_err(Error::Expand)?
            .rows(width, states.len() / width)
            .map_err(Error::Evidence)
    }

    pub(crate) fn labels(&mut self, states: &[u64]) -> Result<Batch, Error<X::Error>> {
        let width = self.0.words().max(1);
        self.0
            .expand(states)
            .map_err(Error::Expand)?
            .rows(width, states.len() / width)
            .map_err(Error::Evidence)
    }
}
