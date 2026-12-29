//! TLC charges raw entries when the backing vector must grow.

use crate::VALUE_VEC_INITIAL;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Allocation {
    Preallocated(u64),
    Growing,
}

impl Allocation {
    pub fn start(self) -> ValueVec {
        ValueVec {
            count: 0,
            capacity: match self {
                Self::Preallocated(n) => n,
                Self::Growing => VALUE_VEC_INITIAL,
            },
        }
    }
}

/// Logical occupancy, independent of the host allocator's spare capacity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ValueVec {
    count: u64,
    capacity: u64,
}

impl ValueVec {
    pub fn count(self) -> u64 {
        self.count
    }

    pub(crate) fn limit(self, bound: u64) -> u64 {
        self.capacity.max(bound)
    }

    /// A full vector grows up to TLC's preferred array length, or by one
    /// when the required length is already larger.
    pub fn append(self, bound: u64) -> Option<Self> {
        let count = self.count.checked_add(1)?;
        if count > self.limit(bound) {
            return None;
        }
        let capacity = if count <= self.capacity {
            self.capacity
        } else {
            const SOFT_MAX: u64 = i32::MAX as u64 - 8;
            self.capacity
                .saturating_mul(2)
                .min(SOFT_MAX)
                .max(count)
                .min(bound)
        };
        Some(Self { count, capacity })
    }
}

pub fn map<'a, T, U, E>(
    mut inputs: &'a [T],
    mut body: impl FnMut(&'a T) -> Result<U, E>,
    mut append: impl FnMut(U) -> Result<(), E>,
) -> Result<(), E> {
    while let [input, rest @ ..] = inputs {
        inputs = rest;
        append(body(input)?)?;
    }
    Ok(())
}

pub fn filter<'a, T, E>(
    mut inputs: &'a [T],
    mut predicate: impl FnMut(&'a T) -> Result<bool, E>,
    mut append: impl FnMut(&'a T) -> Result<(), E>,
) -> Result<(), E> {
    while let [input, rest @ ..] = inputs {
        inputs = rest;
        if predicate(input)? {
            append(input)?;
        }
    }
    Ok(())
}

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod tests;
