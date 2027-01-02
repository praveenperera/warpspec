//! Handles, interned values and owned values

use std::fmt;

/// A canonical interned value: within one arena, two handles are equal exactly when their
/// values are equal TLA+ values
///
/// The id packs the value's shard (the low `shard_bits` bits, chosen by its content hash)
/// and its index in that shard (the order values reached the shard), so it is canonical
/// within a run but may differ between runs with more than one thread. A handle fits a
/// state word: `u64::from(h.raw())`, or two to a `u64`
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(transparent)]
pub struct Handle(pub(crate) u32);

impl Handle {
    /// What an arena operation that failed gives in place of a value: an id no table hands
    /// out (a shard holds one entry fewer than its ids can name), so a failed result is never
    /// mistaken for FALSE or any other value, and an operation given it fails in turn
    pub const FAILED: Handle = Handle(u32::MAX);

    /// The handle's id, to pack into a state word
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Whether this is [`Handle::FAILED`] rather than an interned value
    pub const fn is_failed(self) -> bool {
        self.0 == Handle::FAILED.0
    }

    /// The unchecked id read from a state word. For an unknown id,
    /// [`crate::InternArena::resolve`] returns [`crate::RtError::InvalidHandle`]
    /// and [`crate::InternArena::get`] panics
    pub fn from_raw(raw: u32) -> Handle {
        Handle(raw)
    }
}

impl fmt::Display for Handle {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "#{}", self.0)
    }
}

/// An interned string, the content of a `Str` value or a record field's name
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(transparent)]
pub struct StrId(pub(crate) u32);

impl StrId {
    pub fn raw(self) -> u32 {
        self.0
    }

    pub fn from_raw(raw: u32) -> StrId {
        StrId(raw)
    }
}

/// A model value, numbered densely in the order the arena first met it, so a symmetry
/// permutation is a table indexed by it
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
#[repr(transparent)]
pub struct ModelId(pub(crate) u32);

impl ModelId {
    pub fn raw(self) -> u32 {
        self.0
    }

    pub fn from_raw(raw: u32) -> ModelId {
        ModelId(raw)
    }
}

/// An interned value, in its one canonical form
///
/// Sets are sorted in TLC's order and hold no duplicates; a function on `1..n` (or on the
/// empty set) is a `Seq`, one on a nonempty set of strings a `Record` sorted by field
/// name, and any other a `Func` sorted by key in TLC's order. Tuples are sequences
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ArenaVal {
    Bool(bool),
    Int(i32),
    Str(StrId),
    Model(ModelId),
    Set(Box<[Handle]>),
    /// A set TLC fails to sort, its members as written
    Unsorted(Box<[Handle]>),
    Seq(Box<[Handle]>),
    Record(Box<[(StrId, Handle)]>),
    Func(Box<[(Handle, Handle)]>),
}

/// A borrowed view of an [`ArenaVal`], used to look one up before it is allocated
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Key<'a> {
    Bool(bool),
    Int(i32),
    Str(StrId),
    Model(ModelId),
    Set(&'a [Handle]),
    Unsorted(&'a [Handle]),
    Seq(&'a [Handle]),
    Record(&'a [(StrId, Handle)]),
    Func(&'a [(Handle, Handle)]),
}

impl ArenaVal {
    pub(crate) fn key(&self) -> Key<'_> {
        match self {
            ArenaVal::Bool(b) => Key::Bool(*b),
            ArenaVal::Int(i) => Key::Int(*i),
            ArenaVal::Str(s) => Key::Str(*s),
            ArenaVal::Model(m) => Key::Model(*m),
            ArenaVal::Set(xs) => Key::Set(xs),
            ArenaVal::Unsorted(xs) => Key::Unsorted(xs),
            ArenaVal::Seq(xs) => Key::Seq(xs),
            ArenaVal::Record(fs) => Key::Record(fs),
            ArenaVal::Func(kv) => Key::Func(kv),
        }
    }

    /// The name of the value's kind, for error messages
    pub fn kind_name(&self) -> &'static str {
        match self {
            ArenaVal::Bool(_) => "a Boolean",
            ArenaVal::Int(_) => "an integer",
            ArenaVal::Str(_) => "a string",
            ArenaVal::Model(_) => "a model value",
            ArenaVal::Set(_) | ArenaVal::Unsorted(_) => "a set",
            ArenaVal::Seq(_) => "a sequence",
            ArenaVal::Record(_) => "a record",
            ArenaVal::Func(_) => "a function",
        }
    }

    /// Whether the value is a function: a sequence, record or other function
    pub fn is_fcn(&self) -> bool {
        matches!(
            self,
            ArenaVal::Seq(_) | ArenaVal::Record(_) | ArenaVal::Func(_)
        )
    }
}

impl Key<'_> {
    pub(crate) fn to_val(self) -> ArenaVal {
        match self {
            Key::Bool(b) => ArenaVal::Bool(b),
            Key::Int(i) => ArenaVal::Int(i),
            Key::Str(s) => ArenaVal::Str(s),
            Key::Model(m) => ArenaVal::Model(m),
            Key::Set(xs) => ArenaVal::Set(xs.into()),
            Key::Unsorted(xs) => ArenaVal::Unsorted(xs.into()),
            Key::Seq(xs) => ArenaVal::Seq(xs.into()),
            Key::Record(fs) => ArenaVal::Record(fs.into()),
            Key::Func(kv) => ArenaVal::Func(kv.into()),
        }
    }
}

/// An owned TLA+ value of any shape, to intern or to read an interned value back into
///
/// Interning puts it in canonical form, so [`crate::InternArena::decode`] gives back the
/// canonical form: a sorted, deduplicated set, a function on `1..n` as a `Seq`, and so on
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum DynVal {
    Bool(bool),
    Int(i32),
    Str(String),
    Model(String),
    Set(Vec<DynVal>),
    Seq(Vec<DynVal>),
    Record(Vec<(String, DynVal)>),
    Func(Vec<(DynVal, DynVal)>),
}
