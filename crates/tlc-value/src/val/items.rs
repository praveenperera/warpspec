//! The shared entries of listed sets, sequences, records and functions

use crate::list::List;
use crate::list::Part;
use crate::memory::ADMIT_FROM;
use std::cmp::Ordering;
use std::fmt;
use std::hash::Hash;
use std::hash::Hasher;
use warpspec_value::error::R;

use super::Value;
use super::budget::Budget;

/// The entries of a listed set, a sequence, a record or a function, shared by the values that
/// hold them, with their structural hash and model flag kept once computed (see
/// [`crate::list`]). Made only empty or by a [`Budget`] (`items`, `items_of`, `items_from`),
/// which admits them against the memory the check may hold, so no value's entries are
/// allocated past the memory gate
pub struct Items<T>(pub(crate) List<T>);

impl<T: fmt::Debug> fmt::Debug for Items<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let compact = f.sign_minus();
        let mut items = f.debug_tuple("Items");
        if compact {
            // staged recursion keys must distinguish two visits to the same graph
            items.field(&self.domain_order()).field(self.order());
        }
        items.field(&self.0).finish()
    }
}

impl<T> Items<T> {
    /// How many entries there are, which no order changes
    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether there are none
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Copy entries with an unchanged domain, in the order these are held in with a
    /// normalization state of their own (see [`Order::copied`])
    pub fn updated<U: Part>(&self, entries: Vec<U>, b: Budget<'_>) -> R<Items<U>> {
        assert_eq!(self.len(), entries.len());
        Ok(b.entries(entries, self.order().copied())?.noting_misread())
    }

    /// [`Self::updated`] where only the entry at storage position `slot` has a new value
    pub fn updated_at(&self, slot: usize, entries: Vec<T>, b: Budget<'_>) -> R<Self>
    where
        T: Part,
    {
        assert_eq!(self.len(), entries.len());
        Ok(b.entries(entries, self.order().copied_replacing(slot))?
            .noting_misread())
    }

    /// No entries
    pub fn empty() -> Self {
        Items(List::from(Vec::new()))
    }

    /// A few entries, which a fixed bound or the spec's text caps far below what the memory
    /// gate admits, such as the members of `BOOLEAN` or a state's variables
    pub fn small(xs: Vec<T>) -> Self {
        Self::small_shared(List::from(xs))
    }

    /// [`Items::small`] of entries already shared, such as a state's variables
    pub fn small_shared(xs: List<T>) -> Self {
        assert!(
            (xs.len() as u64).saturating_mul(size_of::<T>() as u64) < ADMIT_FROM,
            "{} entries are too many to skip the memory gate",
            xs.len()
        );
        Items(xs)
    }

    /// Whether `a` and `b` share their entries
    pub fn ptr_eq(a: &Self, b: &Self) -> bool {
        List::ptr_eq(&a.0, &b.0)
    }

    /// Whether `a` and `b` may hold equal entries: false only when both kept hashes differ
    pub fn may_equal(&self, other: &Self) -> bool {
        self.0.may_equal(&other.0)
    }
}

impl<T: Part> Items<T> {
    /// These entries of a new sequence, record or function, each [`Value::Misread`] among them
    /// noted, so that only what looks into the entries stops on it
    pub(crate) fn noting_misread(self) -> Self {
        if self.0.iter().any(Part::part_misread) {
            self.0.mark_misread();
        } else if self.0.iter().any(Part::holds_part_misread) {
            self.0.mark_misread_within();
        }
        self
    }

    /// The entries' structural hash, kept once computed
    pub fn content_hash(&self) -> u64 {
        self.0.content_hash()
    }

    /// Whether a model value is among the entries, at any depth, kept once computed
    pub fn has_model(&self) -> bool {
        self.0.has_model()
    }

    /// Whether any entry holds an unlisted lazy set or lazy function, kept once computed
    pub fn needs_fingerprint_norm(&self) -> bool {
        self.0.needs_fingerprint_norm()
    }
}

impl<T> Clone for Items<T> {
    fn clone(&self) -> Self {
        Items(self.0.clone())
    }
}

impl<T: Part + PartialEq> PartialEq for Items<T> {
    fn eq(&self, other: &Self) -> bool {
        Items::ptr_eq(self, other) || (self.may_equal(other) && self[..] == other[..])
    }
}

impl<T: Part + Eq> Eq for Items<T> {}
impl<'a, T: Part> IntoIterator for &'a Items<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<T: Part + Ord> PartialOrd for Items<T> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<T: Part + Ord> Ord for Items<T> {
    fn cmp(&self, other: &Self) -> Ordering {
        self[..].cmp(&other[..])
    }
}

impl<T: Part + Hash> Hash for Items<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self[..].hash(state);
    }
}

impl<T: Part> std::ops::Deref for Items<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        T::look_into(&self.0);
        &self.0
    }
}

thread_local! {
    /// The empty entries, which every empty set and sequence shares
    static NO_VALUES: Items<Value> = Items::empty();
}

/// The empty entries of a value, shared
pub(super) fn no_values() -> Items<Value> {
    NO_VALUES.with(Items::clone)
}
