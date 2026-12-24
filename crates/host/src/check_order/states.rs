//! The discoveries of an ordered search, numbered in the order it made them

use std::cell::RefCell;
use std::marker::PhantomData;

use color_eyre::eyre::Result;
use warpspec_store::spill::Pages;

use crate::generated::Spec;
use crate::spill::Config;

/// Discovered states, in a model's own words. With a spill directory only the newest stay in
/// memory
pub(crate) struct States<P: Spec> {
    pages: Pages,
    /// A state with the padding a driver's wider state holds
    padded: RefCell<Vec<u64>>,
    model: PhantomData<fn() -> P>,
}

impl<P: Spec> States<P> {
    pub(crate) fn new(spill: Option<&Config>) -> Result<Self> {
        Ok(Self {
            pages: Pages::new(P::words(), spill)?,
            padded: RefCell::new(vec![0; P::W]),
            model: PhantomData,
        })
    }

    pub(crate) fn len(&self) -> usize {
        self.pages.len() as usize
    }

    pub(crate) fn push(&mut self, state: &P::St) -> Result<()> {
        self.pages.push(&state.as_ref()[..P::words()])
    }

    pub(crate) fn get(&self, id: usize) -> Result<P::St> {
        self.pages.with(id as u64, |words| {
            if words.len() == P::W {
                return P::load(words);
            }
            let mut padded = self.padded.borrow_mut();
            padded[..words.len()].copy_from_slice(words);
            P::load(&padded)
        })
    }

    pub(crate) fn words(&self, id: usize) -> Result<Vec<u64>> {
        self.pages.with(id as u64, <[u64]>::to_vec)
    }

    /// Discoveries `ids` in order
    pub(crate) fn range(&self, ids: std::ops::Range<usize>) -> impl Iterator<Item = Result<P::St>> + '_ {
        ids.map(|id| self.get(id))
    }
}
