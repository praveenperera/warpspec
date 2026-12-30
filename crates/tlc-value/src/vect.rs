//! The two Java vectors TLC's operators append to, which differ in whether `-maxSetSize`
//! bounds them. An operator names the one its Java method allocates, so the bound follows
//! from the type
use crate::Budget;
use warpspec_value::R;

/// `tlc2.util.Vect`, which grows without reading `-maxSetSize`
pub(crate) struct Vect<T>(Vec<T>);

impl<T> Vect<T> {
    /// A vector holding `entries`, already admitted by the budget that built them
    pub(crate) fn from_entries(entries: Vec<T>) -> Self {
        Self(entries)
    }

    pub(crate) fn push(&mut self, x: T, b: Budget<'_>) -> R<()> {
        b.push(&mut self.0, x)
    }

    pub(crate) fn entries_mut(&mut self) -> &mut [T] {
        &mut self.0
    }

    pub(crate) fn into_entries(self) -> Vec<T> {
        self.0
    }
}

/// `tlc2.value.impl.ValueVec` as `new ValueVec()` makes it, whose growth `-maxSetSize` bounds
pub(crate) struct ValueVec<T>(Vec<T>);

impl<T> ValueVec<T> {
    pub(crate) fn new() -> Self {
        Self(Vec::new())
    }

    /// The vector after `entries` are appended one by one to an empty one
    pub(crate) fn from_entries(entries: Vec<T>, b: Budget<'_>) -> R<Self> {
        b.check_set_size(entries.len() as u64)?;
        Ok(Self(entries))
    }

    pub(crate) fn push(&mut self, x: T, b: Budget<'_>) -> R<()> {
        b.check_set_size(self.0.len() as u64 + 1)?;
        b.push(&mut self.0, x)
    }

    pub(crate) fn entries(&self) -> &[T] {
        &self.0
    }

    pub(crate) fn entries_mut(&mut self) -> &mut [T] {
        &mut self.0
    }

    pub(crate) fn into_entries(self) -> Vec<T> {
        self.0
    }
}
