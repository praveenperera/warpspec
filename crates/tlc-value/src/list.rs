//! The shared parts of a compound value, with what the search asks of them often kept once
//! computed: their structural hash, and whether a model value is among them.
//!
//! A [`List`] is one thin pointer to one allocation, so a [`crate::Value`] is two words. Its
//! parts are immutable once built, so a hash or flag computed from them stays true for as long
//! as the list lives, whichever value holds it. The hash kept is the parts' own, without the
//! kind of value holding them, as one list may be held as a set and as a sequence.

use std::alloc::{Layout, alloc, dealloc, handle_alloc_error};
use std::cell::{Cell, OnceCell};
use std::fmt;
use std::hash::Hasher;
use std::marker::PhantomData;
use std::ops::Deref;
use std::ptr::NonNull;

/// Canonical slots indexed by insertion position
pub(crate) struct InsertionOrder(Vec<usize>);

impl InsertionOrder {
    pub(crate) fn invert(indices: &[usize], b: crate::Budget<'_>) -> warpspec_value::R<Self> {
        let mut slots = b.vec(indices.len())?;
        slots.resize(indices.len(), usize::MAX);
        for (slot, &index) in indices.iter().enumerate() {
            let Some(target) = slots.get_mut(index).filter(|p| **p == usize::MAX) else {
                return Err(warpspec_value::Fault::unsupported(
                    "invalid insertion order",
                ));
            };
            *target = slot;
        }
        Ok(Self(slots))
    }

    pub(crate) fn is_identity(&self) -> bool {
        self.0.iter().enumerate().all(|(i, &slot)| i == slot)
    }
}

/// What a part of a list contributes to the list's hash, model flag, and fingerprint flag.
pub trait Part {
    /// The part's structural hash, equal for equal parts.
    fn part_hash(&self) -> u64;
    /// Whether a model value is in the part, at any depth.
    fn part_model(&self) -> bool;
    /// Whether the part holds an unlisted lazy value or lazy function that must be normalized
    /// at fingerprint time.
    fn part_needs_fp(&self) -> bool {
        false
    }
}

/// A shared, immutable list of parts: one allocation holding a header and the parts after
/// it, behind one pointer, as `Rc<[T]>` holds them behind two words.
pub struct List<T> {
    ptr: NonNull<Header>,
    _parts: PhantomData<T>,
}

/// Outcome when [`List::try_from_exact_len`] does not finish with an exact match.
pub enum ExactErr<T, E> {
    /// Allocation failed.
    Alloc,
    /// Caller's admission check rejected the fallback buffer before allocating it.
    Admit(E),
    /// The iterator yielded fewer or more than the promised length; holds items pulled so far.
    Mismatch(Vec<T>),
}

/// What a list's allocation starts with; the parts follow at [`List::layout`]'s offset.
#[repr(C)]
struct Header {
    // only unnormalized functions need a permutation of their canonical slots
    order: OnceCell<Box<EntryOrder>>,
    /// The parts' hash, [`UNKNOWN`] until computed.
    hash: Cell<u64>,
    len: usize,
    // at most u32::MAX live handles fit beside the flags. A further clone aborts
    // before the count can wrap and free a list still in use
    strong: Cell<u32>,
    /// Whether a model value is among the parts, once computed.
    model: Cell<Flag>,
    /// Whether any part holds an unlisted lazy value or lazy function, once computed.
    needs_fp: Cell<Flag>,
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(size_of::<Header>() == 32);

/// A hash no list keeps, standing for one not yet computed.
const UNKNOWN: u64 = 0;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Flag {
    Unknown,
    No,
    Yes,
}

impl<T> List<T> {
    /// The total bytes allocated for a `List<T>` of `len` parts (header + padded parts), or
    /// `None` if the layout overflows `isize::MAX`.
    #[inline]
    pub fn allocation_bytes(len: usize) -> Option<u64> {
        let parts = Layout::array::<T>(len).ok()?;
        let (whole, _) = Layout::new::<Header>().extend(parts).ok()?;
        Some(whole.pad_to_align().size() as u64)
    }

    /// The allocation of a list of `len` parts, and where its parts start in it.
    fn layout(len: usize) -> (Layout, usize) {
        let parts = Layout::array::<T>(len).expect("a list's parts fit in memory");
        let (whole, offset) = Layout::new::<Header>()
            .extend(parts)
            .expect("a list fits in memory");
        (whole.pad_to_align(), offset)
    }

    fn header(&self) -> &Header {
        // SAFETY: `ptr` points at a live header for as long as a list points at it.
        unsafe { self.ptr.as_ref() }
    }

    fn parts_ptr(&self) -> *mut T {
        let (_, offset) = Self::layout(self.header().len);
        // SAFETY: the parts start `offset` bytes into the allocation `ptr` starts.
        unsafe { self.ptr.as_ptr().cast::<u8>().add(offset).cast::<T>() }
    }

    /// Fallible allocation for a list of `len` parts, returning `None` on layout overflow or
    /// allocation failure rather than aborting.
    fn try_alloc_for(len: usize) -> Option<NonNull<Header>> {
        let parts = Layout::array::<T>(len).ok()?;
        let (whole, _) = Layout::new::<Header>().extend(parts).ok()?;
        let layout = whole.pad_to_align();
        // SAFETY: the layout is nonzero in size, as it holds the header.
        let raw = unsafe { alloc(layout) };
        let ptr = NonNull::new(raw.cast::<Header>())?;
        // SAFETY: `raw` is a fresh allocation of `layout`, which holds a header at 0.
        unsafe {
            ptr.as_ptr().write(Header {
                order: OnceCell::new(),
                strong: Cell::new(1),
                hash: Cell::new(UNKNOWN),
                len,
                model: Cell::new(Flag::Unknown),
                needs_fp: Cell::new(Flag::Unknown),
            });
        }
        Some(ptr)
    }

    /// An allocation for a list of `len` parts, its header written and its parts not.
    fn alloc_for(len: usize) -> NonNull<Header> {
        let (layout, _) = Self::layout(len);
        Self::try_alloc_for(len).unwrap_or_else(|| handle_alloc_error(layout))
    }

    /// Fallibly moves the parts of `v` into one allocation, returning `None` on OOM.
    pub fn try_from_vec(mut v: Vec<T>) -> Option<Self> {
        let len = v.len();
        let ptr = Self::try_alloc_for(len)?;
        let (_, offset) = Self::layout(len);
        // SAFETY: the allocation holds `len` parts at `offset`; the parts are moved out of
        // `v`, which then forgets them.
        unsafe {
            let parts = ptr.as_ptr().cast::<u8>().add(offset).cast::<T>();
            std::ptr::copy_nonoverlapping(v.as_ptr(), parts, len);
            v.set_len(0);
        }
        Some(List {
            ptr,
            _parts: PhantomData,
        })
    }

    /// Fallibly clones `xs` into one allocation, returning `None` on OOM.
    pub fn try_from_slice(xs: &[T]) -> Option<Self>
    where
        T: Clone,
    {
        Self::try_from_exact_len(xs.len(), xs.iter().cloned(), |_| Ok::<(), ()>(())).ok()
    }

    /// Fallibly writes up to `len` items from `it` into one allocation. Returns `Ok(list)` if
    /// `it` yielded exactly `len` items, `Err(ExactErr::Alloc)` on OOM, `Err(ExactErr::Admit(e))`
    /// if `admit_fallback` rejects the fallback buffer before allocating it, or
    /// `Err(ExactErr::Mismatch(partial_vec))` if `it` yielded fewer or more than `len` items.
    pub fn try_from_exact_len<E>(
        len: usize,
        it: impl Iterator<Item = T>,
        admit_fallback: impl FnOnce(usize) -> Result<(), E>,
    ) -> Result<Self, ExactErr<T, E>> {
        let mut it = it;
        struct Partial<T> {
            ptr: NonNull<Header>,
            parts: *mut T,
            written: usize,
            _parts: PhantomData<T>,
        }
        impl<T> Drop for Partial<T> {
            fn drop(&mut self) {
                // SAFETY: `written` parts were written at `parts`, and the allocation was
                // made by `try_alloc_for` with the length its header holds.
                unsafe {
                    std::ptr::drop_in_place(std::ptr::slice_from_raw_parts_mut(
                        self.parts,
                        self.written,
                    ));
                    let (layout, _) = List::<T>::layout(self.ptr.as_ref().len);
                    std::ptr::drop_in_place(self.ptr.as_ptr());
                    dealloc(self.ptr.as_ptr().cast::<u8>(), layout);
                }
            }
        }
        let Some(ptr) = Self::try_alloc_for(len) else {
            return Err(ExactErr::Alloc);
        };
        let (_, offset) = Self::layout(len);
        let mut partial = Partial {
            ptr,
            // SAFETY: the parts start `offset` bytes into the allocation.
            parts: unsafe { ptr.as_ptr().cast::<u8>().add(offset).cast::<T>() },
            written: 0,
            _parts: PhantomData::<T>,
        };
        while partial.written < len {
            let Some(x) = it.next() else { break };
            // SAFETY: slot `written` is below `len`, so inside the allocation, and unwritten.
            unsafe { partial.parts.add(partial.written).write(x) };
            partial.written += 1;
        }
        let extra = it.next();
        if partial.written == len && extra.is_none() {
            std::mem::forget(partial);
            return Ok(List {
                ptr,
                _parts: PhantomData,
            });
        }
        let need = partial.written + usize::from(extra.is_some());
        if let Err(e) = admit_fallback(need) {
            return Err(ExactErr::Admit(e));
        }
        let mut v = Vec::new();
        if v.try_reserve_exact(need).is_err() {
            return Err(ExactErr::Alloc);
        }
        // SAFETY: the `written` parts are moved out, and `written` is reset so the guard
        // frees the allocation without dropping them again.
        unsafe {
            v.extend((0..partial.written).map(|i| partial.parts.add(i).read()));
        }
        partial.written = 0;
        drop(partial);
        if let Some(x) = extra {
            v.push(x);
        }
        Err(ExactErr::Mismatch(v))
    }

    /// A list of the parts of `v`, moved into one allocation.
    fn from_vec(v: Vec<T>) -> Self {
        let len = v.len();
        let (layout, _) = Self::layout(len);
        Self::try_from_vec(v).unwrap_or_else(|| handle_alloc_error(layout))
    }

    /// A list of the `len` parts `it` yields, written straight into one allocation, as
    /// `Rc<[T]>` collects an iterator of known length, so a large list is never held twice
    /// while it is built. An iterator that breaks its length is collected through a vector.
    fn from_exact(len: usize, mut it: impl Iterator<Item = T>) -> Self {
        /// Drops the parts written so far and frees the allocation, unless forgotten.
        struct Partial<T> {
            ptr: NonNull<Header>,
            parts: *mut T,
            written: usize,
            _parts: PhantomData<T>,
        }
        impl<T> Drop for Partial<T> {
            fn drop(&mut self) {
                // SAFETY: `written` parts were written at `parts`, and the allocation was
                // made by `alloc_for` with the length its header holds.
                unsafe {
                    std::ptr::drop_in_place(std::ptr::slice_from_raw_parts_mut(
                        self.parts,
                        self.written,
                    ));
                    let (layout, _) = List::<T>::layout(self.ptr.as_ref().len);
                    std::ptr::drop_in_place(self.ptr.as_ptr());
                    dealloc(self.ptr.as_ptr().cast::<u8>(), layout);
                }
            }
        }
        let ptr = Self::alloc_for(len);
        let (_, offset) = Self::layout(len);
        let mut partial = Partial {
            ptr,
            // SAFETY: the parts start `offset` bytes into the allocation.
            parts: unsafe { ptr.as_ptr().cast::<u8>().add(offset).cast::<T>() },
            written: 0,
            _parts: PhantomData::<T>,
        };
        while partial.written < len {
            let Some(x) = it.next() else { break };
            // SAFETY: slot `written` is below `len`, so inside the allocation, and unwritten.
            unsafe { partial.parts.add(partial.written).write(x) };
            partial.written += 1;
        }
        let extra = it.next();
        if partial.written == len && extra.is_none() {
            std::mem::forget(partial);
            return List {
                ptr,
                _parts: PhantomData,
            };
        }
        // the iterator gave another length than it promised: move what it gave to a vector
        let mut v = Vec::with_capacity(partial.written + 1);
        // SAFETY: the `written` parts are moved out, and `written` is reset so the guard
        // frees the allocation without dropping them again.
        unsafe {
            v.extend((0..partial.written).map(|i| partial.parts.add(i).read()));
        }
        partial.written = 0;
        drop(partial);
        v.extend(extra);
        v.extend(it);
        List::from_vec(v)
    }

    /// Whether two lists are one.
    #[inline]
    pub fn ptr_eq(a: &Self, b: &Self) -> bool {
        a.ptr == b.ptr
    }

    /// Whether the lists may hold equal parts: false only when both kept hashes differ.
    #[inline]
    pub fn may_equal(&self, other: &Self) -> bool {
        let (a, b) = (self.header().hash.get(), other.header().hash.get());
        a == UNKNOWN || b == UNKNOWN || a == b
    }
}

impl<T> Drop for List<T> {
    fn drop(&mut self) {
        let h = self.header();
        let n = h.strong.get() - 1;
        h.strong.set(n);
        if n > 0 {
            return;
        }
        let len = h.len;
        let parts = self.parts_ptr();
        let (layout, _) = Self::layout(len);
        // SAFETY: this was the last list pointing here, so the parts and the allocation are
        // dropped and freed once, with the layout they were made with.
        unsafe {
            std::ptr::drop_in_place(std::ptr::slice_from_raw_parts_mut(parts, len));
            std::ptr::drop_in_place(self.ptr.as_ptr());
            dealloc(self.ptr.as_ptr().cast::<u8>(), layout);
        }
    }
}

impl<T: Part> List<T> {
    /// The parts' structural hash: the same for lists of equal parts in the same order.
    #[inline]
    pub fn content_hash(&self) -> u64 {
        let h = self.header().hash.get();
        if h != UNKNOWN {
            return h;
        }
        let h = hash_parts(self.iter());
        self.header().hash.set(h);
        h
    }

    /// Whether a model value is among the parts, at any depth.
    #[inline]
    pub fn has_model(&self) -> bool {
        match self.header().model.get() {
            Flag::Yes => true,
            Flag::No => false,
            Flag::Unknown => {
                let any = self.iter().any(Part::part_model);
                self.header()
                    .model
                    .set(if any { Flag::Yes } else { Flag::No });
                any
            }
        }
    }

    /// Whether any part holds an unlisted lazy value or lazy function that requires
    /// fingerprint-time normalization, at any depth.
    #[inline]
    pub fn needs_fingerprint_norm(&self) -> bool {
        match self.header().needs_fp.get() {
            Flag::Yes => true,
            Flag::No => false,
            Flag::Unknown => {
                let any = self.iter().any(Part::part_needs_fp);
                self.header()
                    .needs_fp
                    .set(if any { Flag::Yes } else { Flag::No });
                any
            }
        }
    }
}

const SEED: u64 = 0x243f_6a88_85a3_08d3;

/// The hash [`List::content_hash`] gives a list of `parts`, computed without one.
pub fn hash_parts<'a, T: Part + 'a>(parts: impl ExactSizeIterator<Item = &'a T>) -> u64 {
    hash_part_hashes(parts.len() as u64, parts.map(Part::part_hash))
}

/// The hash [`List::content_hash`] gives a list of `len` parts whose [`Part::part_hash`]es
/// `hashes` yields, computed without the parts.
pub fn hash_part_hashes(len: u64, hashes: impl Iterator<Item = u64>) -> u64 {
    let mut h = mix(SEED ^ len);
    for x in hashes {
        h = mix(h ^ x);
    }
    // a computed hash is never the marker of one not computed
    if h == UNKNOWN { 1 } else { h }
}

/// Mixes a word into a well-spread hash: splitmix64's finalizer.
#[inline]
pub fn mix(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

impl<T> Clone for List<T> {
    #[inline]
    fn clone(&self) -> Self {
        let h = self.header();
        // as `Rc`, a count that would wrap aborts rather than free a list still in use
        let n = h
            .strong
            .get()
            .checked_add(1)
            .unwrap_or_else(|| std::process::abort());
        h.strong.set(n);
        List {
            ptr: self.ptr,
            _parts: PhantomData,
        }
    }
}

impl<T> Deref for List<T> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        // SAFETY: the allocation holds `len` initialized parts at `parts_ptr`, alive and
        // unchanged while this list points at it.
        unsafe { std::slice::from_raw_parts(self.parts_ptr(), self.header().len) }
    }
}

impl<T> From<Vec<T>> for List<T> {
    fn from(v: Vec<T>) -> Self {
        List::from_vec(v)
    }
}

impl<T: Clone> From<&[T]> for List<T> {
    fn from(v: &[T]) -> Self {
        List::from_exact(v.len(), v.iter().cloned())
    }
}

impl<T> FromIterator<T> for List<T> {
    fn from_iter<I: IntoIterator<Item = T>>(it: I) -> Self {
        let it = it.into_iter();
        match it.size_hint() {
            (lo, Some(hi)) if lo == hi => List::from_exact(lo, it),
            _ => List::from_vec(it.collect()),
        }
    }
}

impl<T: PartialEq> PartialEq for List<T> {
    fn eq(&self, other: &Self) -> bool {
        List::ptr_eq(self, other) || self[..] == other[..]
    }
}

impl<T: fmt::Debug> fmt::Debug for List<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

/// A hasher for keys that hash themselves well already, as a value's [`Part::part_hash`]
/// does: it keeps the last word written, mixed with any before it.
#[derive(Default, Clone, Copy)]
pub struct Prehashed(u64);

impl Hasher for Prehashed {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut w = [0u8; 8];
            w[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(w));
        }
    }

    #[inline]
    fn write_u64(&mut self, n: u64) {
        self.0 = mix(self.0 ^ n);
    }

    #[inline]
    fn write_u8(&mut self, n: u8) {
        self.write_u64(u64::from(n));
    }

    #[inline]
    fn write_u32(&mut self, n: u32) {
        self.write_u64(u64::from(n));
    }

    #[inline]
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
}
/// The insertion orders modified by nested probes in one evaluation
#[derive(Debug, Default)]
pub(crate) struct OrderLog(std::cell::RefCell<Vec<Vec<std::rc::Weak<Cell<bool>>>>>);
impl OrderLog {
    /// Isolate normalization of shared insertion orders in a speculative evaluation
    pub(crate) fn isolated<T>(&self, evaluate: impl FnOnce() -> T) -> T {
        let Err(value) = self.try_order(|| Err::<std::convert::Infallible, T>(evaluate()));
        value
    }

    /// Commit normalization only if the operation succeeds, including in an enclosing probe
    pub(crate) fn try_order<T, E>(&self, evaluate: impl FnOnce() -> Result<T, E>) -> Result<T, E> {
        struct Restore<'a> {
            owner: &'a OrderLog,
            committed: bool,
        }
        impl Drop for Restore<'_> {
            fn drop(&mut self) {
                {
                    let mut scopes = self.owner.0.borrow_mut();
                    let log = scopes.pop().expect("active normalization");
                    if self.committed {
                        if let Some(parent) = scopes.last_mut() {
                            parent.extend(log);
                        }
                    } else {
                        for flag in log {
                            if let Some(flag) = flag.upgrade() {
                                flag.set(false);
                            }
                        }
                    }
                }
            }
        }
        self.0.borrow_mut().push(Vec::new());
        let mut restore = Restore {
            owner: self,
            committed: false,
        };
        let result = evaluate();
        restore.committed = result.is_ok();
        result
    }
}

enum EntryOrder {
    Unbuilt,
    Normalized,
    // the trace supplies TLC's normalized order when storage only knows text order
    Observed(Vec<usize>),
    Unsortable(warpspec_value::TlcError),
    Insertion {
        slots: Vec<usize>,
        normalized: std::rc::Rc<Cell<bool>>,
    },
}

impl<T> List<T> {
    pub(crate) fn copy_order_to<U>(
        &self,
        target: &List<U>,
        b: crate::Budget<'_>,
    ) -> warpspec_value::R<()> {
        match self.header().order.get().map(Box::as_ref) {
            Some(EntryOrder::Insertion { slots, normalized }) => {
                target.retain_order(InsertionOrder(b.vec_of(slots)?));
                if normalized.get() {
                    target.mark_normalized_unchecked();
                }
            }
            Some(EntryOrder::Observed(slots)) => {
                target.retain_observed(InsertionOrder(b.vec_of(slots)?))
            }
            Some(EntryOrder::Unsortable(f)) => target.defer_sort(f.clone()),
            Some(EntryOrder::Normalized) => target.retain_normalized_order(),
            Some(EntryOrder::Unbuilt) => target.retain_unbuilt(),
            None => {}
        }
        Ok(())
    }

    pub(crate) fn defer_sort(&self, fault: warpspec_value::TlcError) {
        assert_eq!(self.header().strong.get(), 1);
        assert!(
            self.header()
                .order
                .set(Box::new(EntryOrder::Unsortable(fault)))
                .is_ok()
        );
    }

    pub(crate) fn sort_fault(&self) -> Option<&warpspec_value::TlcError> {
        match self.header().order.get()?.as_ref() {
            EntryOrder::Unsortable(fault) => Some(fault),
            _ => None,
        }
    }

    pub(crate) fn retain_unbuilt(&self) {
        assert_eq!(self.header().strong.get(), 1);
        assert!(
            self.header()
                .order
                .set(Box::new(EntryOrder::Unbuilt))
                .is_ok()
        );
    }

    pub(crate) fn unbuilt(&self) -> bool {
        matches!(
            self.header().order.get().map(Box::as_ref),
            Some(EntryOrder::Unbuilt)
        )
    }

    pub(crate) fn retain_order(&self, InsertionOrder(slots): InsertionOrder) {
        assert_eq!(self.header().strong.get(), 1);
        assert_eq!(self.len(), slots.len());
        assert!(
            self.header()
                .order
                .set(Box::new(EntryOrder::Insertion {
                    slots,
                    normalized: std::rc::Rc::new(Cell::new(false))
                }))
                .is_ok()
        );
    }

    pub(crate) fn retain_observed(&self, InsertionOrder(slots): InsertionOrder) {
        assert_eq!(self.header().strong.get(), 1);
        assert_eq!(self.len(), slots.len());
        assert!(
            self.header()
                .order
                .set(Box::new(EntryOrder::Observed(slots)))
                .is_ok()
        );
    }

    pub(crate) fn has_observed_order(&self) -> bool {
        matches!(
            self.header().order.get().map(Box::as_ref),
            Some(EntryOrder::Observed(_))
        )
    }

    // normalization hides the original slots but preserves the evidence of field order
    pub(crate) fn tracks_order(&self) -> bool {
        matches!(
            self.header().order.get().map(Box::as_ref),
            Some(EntryOrder::Insertion { .. } | EntryOrder::Normalized | EntryOrder::Observed(_))
        )
    }

    /// Keeps `source`'s evidence of a known order on this freshly built list once TLC has
    /// normalized it for good
    pub(crate) fn settle_from<U>(&self, source: &List<U>) {
        if source.tracks_order()
            && self.header().strong.get() == 1
            && self.header().order.get().is_none()
        {
            self.retain_normalized_order();
        }
    }

    pub(crate) fn retain_normalized_order(&self) {
        assert_eq!(self.header().strong.get(), 1);
        assert!(
            self.header()
                .order
                .set(Box::new(EntryOrder::Normalized))
                .is_ok()
        );
    }

    // even a normalized insertion can revert at the end of a speculative comparison
    pub(crate) fn has_mutable_order(&self) -> bool {
        matches!(
            self.header().order.get().map(Box::as_ref),
            Some(EntryOrder::Insertion { .. })
        )
    }

    pub(crate) fn insertion_order(&self) -> Option<&[usize]> {
        match self.header().order.get()?.as_ref() {
            EntryOrder::Observed(slots) => Some(slots),
            EntryOrder::Insertion { slots, normalized } if !normalized.get() => Some(slots),
            _ => None,
        }
    }

    fn mark_normalized_unchecked(&self) {
        if let Some(EntryOrder::Insertion { normalized, .. }) =
            self.header().order.get().map(Box::as_ref)
        {
            normalized.set(true);
        }
    }

    pub(crate) fn mark_normalized(&self, b: crate::Budget<'_>) -> warpspec_value::R<()> {
        if let Some(EntryOrder::Insertion { normalized, .. }) =
            self.header().order.get().map(Box::as_ref)
            && !normalized.get()
        {
            if b.immutable_order {
                return Err(warpspec_value::Fault::unsupported(
                    "function or record normalization depends on evaluation order",
                ));
            }
            normalized.set(true);
            if let Some(log) = b.order_log
                && let Some(scope) = log.0.borrow_mut().last_mut()
            {
                scope.push(std::rc::Rc::downgrade(normalized));
            }
        }
        Ok(())
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn speculative_normalization_preserves_observable_order() {
        let journal = OrderLog::default();
        let b = crate::Budget::OUTSIDE_EVAL.with_order_log(&journal);
        let names = crate::Interner::default();
        let a = names.atom("a");
        let z = names.atom("z");
        let value = crate::Value::insertion_record(
            vec![(z, crate::Value::Int(1)), (a, crate::Value::Int(2))],
            b,
        )
        .unwrap();
        let alias = value.clone();
        journal.isolated(|| {
            alias.deep_normalize(b).unwrap();
            assert_eq!(
                crate::formats::to_json(&value, b).unwrap(),
                r#"{"a":2,"z":1}"#
            );
        });
        assert_eq!(
            crate::formats::to_json(&value, b).unwrap(),
            r#"{"z":1,"a":2}"#
        );
    }

    #[test]
    fn insertion_slots_must_be_a_permutation() {
        let b = crate::Budget::OUTSIDE_EVAL;
        assert_eq!(InsertionOrder::invert(&[2, 0, 1], b).unwrap().0, [1, 2, 0]);
        assert!(InsertionOrder::invert(&[1, 1], b).is_err());
        assert!(InsertionOrder::invert(&[0, 2], b).is_err());
    }

    struct P(u64, bool);

    impl Part for P {
        fn part_hash(&self) -> u64 {
            self.0
        }

        fn part_model(&self) -> bool {
            self.1
        }
    }

    #[test]
    fn a_lists_hash_and_flag_follow_its_parts() {
        let a: List<P> = vec![P(1, false), P(2, false)].into();
        let b: List<P> = vec![P(1, false), P(2, false)].into();
        let c: List<P> = vec![P(2, false), P(1, false)].into();
        assert_eq!(a.content_hash(), b.content_hash());
        assert_ne!(a.content_hash(), c.content_hash());
        assert_eq!(a.content_hash(), a.content_hash());
        assert!(!a.has_model());
        let m: List<P> = vec![P(1, false), P(3, true)].into();
        assert!(m.has_model());
        let empty: List<P> = Vec::new().into();
        assert!(!empty.has_model());
        assert_ne!(empty.content_hash(), UNKNOWN);
    }

    #[test]
    fn a_list_drops_its_parts_once_its_last_clone_goes() {
        use std::rc::Rc;
        let probe = Rc::new(());
        let a: List<Rc<()>> = vec![probe.clone(), probe.clone(), probe.clone()].into();
        let b = a.clone();
        let c: List<Rc<()>> = b[1..].into();
        assert_eq!(Rc::strong_count(&probe), 6);
        drop(a);
        assert_eq!(Rc::strong_count(&probe), 6);
        assert!(List::ptr_eq(&b, &b.clone()));
        drop(b);
        assert_eq!(Rc::strong_count(&probe), 3);
        assert_eq!(c.len(), 2);
        drop(c);
        assert_eq!(Rc::strong_count(&probe), 1);
        let wide: List<(u8, u64)> = (0..100u64).map(|i| (i as u8, i * 3)).collect();
        assert_eq!(wide[99], (99, 297));
        let none: List<String> = Vec::new().into();
        assert!(none.is_empty());
    }

    struct Lying(usize, usize);

    impl Iterator for Lying {
        type Item = String;

        fn next(&mut self) -> Option<String> {
            (self.1 > 0).then(|| {
                self.1 -= 1;
                format!("p{}", self.1)
            })
        }

        fn size_hint(&self) -> (usize, Option<usize>) {
            (self.0, Some(self.0))
        }
    }

    #[test]
    fn a_list_collects_every_part_whatever_length_its_iterator_promised() {
        let exact: List<String> = (0..3).map(|i| format!("p{i}")).collect();
        assert_eq!(&exact[..], ["p0", "p1", "p2"]);
        let short: List<String> = Lying(4, 2).collect();
        assert_eq!(&short[..], ["p1", "p0"]);
        let long: List<String> = Lying(1, 3).collect();
        assert_eq!(&long[..], ["p2", "p1", "p0"]);
        let copied: List<String> = List::from(&exact[1..]);
        assert_eq!(&copied[..], ["p1", "p2"]);
    }
}
