//! The identities the resolved program is keyed by: nodes, names, operators, variables, cfg
//! constants and local slots

use crate::order::Interner;
use std::cell::RefCell;
use std::collections::HashMap;
use std::fmt;
use std::num::NonZeroU64;
use std::sync::atomic::{AtomicU64, Ordering};

thread_local! {
    static ID_SPACE: std::cell::Cell<IdSpace> = const { std::cell::Cell::new(IdSpace::Check) };
}

/// The identity of one resolved expression node, unique in the process for as long as it runs
///
/// It names a node, not a value: two nodes stated alike have different ids, and a node keeps its
/// id however often it is evaluated, so a side table keyed by it never confuses two
/// occurrences of the same text
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ExprId(NonZeroU64);

impl ExprId {
    /// A new id no node has had, from the [`IdSpace`] this thread numbers its nodes in
    pub(super) fn fresh() -> Self {
        static CHECK: AtomicU64 = AtomicU64::new(1);
        static SPECULATIVE: AtomicU64 = AtomicU64::new(1);
        let n = match IdSpace::current() {
            IdSpace::Check => CHECK.fetch_add(1, Ordering::Relaxed),
            IdSpace::Speculative => SPECULATIVE.fetch_add(1, Ordering::Relaxed),
        };
        // a 63-bit counter cannot fill in any process's lifetime; the check keeps the spaces
        // apart and the id a sentinel-free nonzero value even so
        assert!(n < IdSpace::SPECULATIVE_BIT, "expression ids exhausted");
        let n = match IdSpace::current() {
            IdSpace::Check => n,
            IdSpace::Speculative => n | IdSpace::SPECULATIVE_BIT,
        };
        ExprId(NonZeroU64::new(n).expect("expression ids exhausted"))
    }

    /// The id as a number, for display and stable sorting
    pub fn get(self) -> u64 {
        self.0.get()
    }
}

/// Which numbering a thread's new [`ExprId`]s come from. The two never share an id, so ids stay
/// unique in the process. A check's own programs number their nodes in [`IdSpace::Check`] in
/// the order the process loads and compiles them, and the compiled model and the code cache
/// key it carries read those numbers, so a speculative run loading the same spec beside the
/// check numbers its nodes apart and never shifts the check's
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum IdSpace {
    /// The check's own programs
    #[default]
    Check,
    /// A speculative run's, beside the check's
    Speculative,
}

impl IdSpace {
    /// The bit every speculative id holds and no check's id does
    pub(super) const SPECULATIVE_BIT: u64 = 1 << 63;

    /// The numbering this thread's new nodes take
    pub fn current() -> Self {
        ID_SPACE.with(std::cell::Cell::get)
    }

    /// Runs `f` with this thread's new nodes numbered in `self`, as a thread a run spawns
    /// takes the numbering of the thread that spawned it
    pub fn enter<T>(self, f: impl FnOnce() -> T) -> T {
        struct Restore(IdSpace);
        impl Drop for Restore {
            fn drop(&mut self) {
                ID_SPACE.with(|space| space.set(self.0));
            }
        }
        let _restore = Restore(ID_SPACE.with(|space| space.replace(self)));
        f()
    }
}

/// A string the spec states, a literal or a record field, by its place in the program's
/// [`Names`]
///
/// The tree holds no interner's atom, so it belongs to no one machine and moves between
/// threads: an engine maps each name to its own interner's atom once, where it starts
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Name(u32);

impl Name {
    /// The name's position in its table
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// The strings a resolved program states, each once, by [`Name`]
#[derive(Clone, Debug, Default)]
pub struct Names {
    texts: Vec<Box<str>>,
    ids: HashMap<Box<str>, Name>,
}

impl Names {
    /// The text of `name`
    pub fn text(&self, name: Name) -> &str {
        &self.texts[name.index()]
    }

    /// Every name's text, by [`Name`]
    pub fn texts(&self) -> impl ExactSizeIterator<Item = &str> {
        self.texts.iter().map(|t| &**t)
    }

    /// How many names the program states
    pub fn len(&self) -> usize {
        self.texts.len()
    }

    /// Whether the program states no string
    pub fn is_empty(&self) -> bool {
        self.texts.is_empty()
    }

    /// The name of `text`, if the program states it
    pub fn get(&self, text: &str) -> Option<Name> {
        self.ids.get(text).copied()
    }

    fn name(&mut self, text: &str) -> Name {
        if let Some(&n) = self.ids.get(text) {
            return n;
        }
        let n = Name(u32::try_from(self.texts.len()).expect("more than u32::MAX names"));
        self.texts.push(text.into());
        self.ids.insert(text.into(), n);
        n
    }
}

/// The [`Names`] a load records as it resolves, through a shared reference
#[derive(Debug, Default)]
pub struct NameTable(RefCell<Names>);

impl NameTable {
    /// The name of `text`, interned in `interner` as TLC interns the string where the parser
    /// meets it, so the interner's order is the one TLC's would have
    pub fn name(&self, interner: &Interner, text: &str) -> Name {
        interner.atom(text);
        self.0.borrow_mut().name(text)
    }

    /// The names recorded so far, for the resolved program to keep
    pub fn recorded(&self) -> Names {
        self.0.borrow().clone()
    }
}

/// A global operator: its index in [`Ops`](super::Ops)
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct OpId(u32);

impl OpId {
    /// The operator at position `index` of an operator table
    ///
    /// # Panics
    ///
    /// Panics when `index` does not fit 32 bits, which no table the loader builds reaches
    pub fn from_index(index: usize) -> Self {
        OpId(u32::try_from(index).expect("more than u32::MAX operators"))
    }

    /// The operator's position in its table
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

impl fmt::Display for OpId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "op{}", self.0)
    }
}

/// A state variable: its position in the program's variables, in declaration order
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct VarId(u32);

impl VarId {
    /// The variable at position `index`
    ///
    /// # Panics
    ///
    /// Panics when `index` does not fit 32 bits
    pub fn from_index(index: usize) -> Self {
        VarId(u32::try_from(index).expect("more than u32::MAX variables"))
    }

    /// The variable's position in the state
    pub fn index(self) -> usize {
        self.0 as usize
    }

    /// The variable's slot in a state, below the slots an ENABLED's witness gives the variables
    /// it primes apart ([`FreshVar::slot`](super::FreshVar::slot))
    pub fn slot(self) -> u32 {
        self.0
    }
}

/// A value the cfg gives a constant (`X = v`, or `X <- c` for a literal or a constant `c`):
/// its index in the program's constant table
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ConstId(u32);

impl ConstId {
    /// The constant at position `index` of the constant table
    ///
    /// # Panics
    ///
    /// Panics when `index` does not fit 32 bits
    pub fn from_index(index: usize) -> Self {
        ConstId(u32::try_from(index).expect("more than u32::MAX cfg constants"))
    }

    /// The constant's position in its table
    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// A local name: the frame `depth` frames out from the innermost, and the slot in it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct LocalSlot {
    pub depth: u32,
    pub idx: u32,
}
