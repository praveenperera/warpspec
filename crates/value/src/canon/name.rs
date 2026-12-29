//! Immutable ranked names: the strings and model values of owned canonical values
//!
//! TLC orders strings and model values by when it first interned each name (`UniqueString`).
//! A [`NameTable`] gives each name it holds a rank once, in the order names reach it, and
//! never changes it: a name known before checking keeps its place, and a name made later
//! takes the next one, as TLC ranks a string it builds while checking. A [`Name`] carries its
//! table's identity, so names of two tables are never compared as if one order ranked them

use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::rc::{Rc, Weak};
use std::sync::atomic::{AtomicU64, Ordering};

use super::Decline;

/// Whether compilation or the runner interned a name outside the startup order.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum MadeStrings {
    None,
    Some,
}

impl MadeStrings {
    pub fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::None, Self::None) => Self::None,
            (Self::Some, _) | (_, Self::Some) => Self::Some,
        }
    }
}

/// The highest rank [`NameTable::ranked`] takes: TLC's `UniqueString` table numbers its
/// strings with Java `int`s, so none passes `i32::MAX`, and the ranks above it stay free for
/// the names a table makes itself
const GIVEN_RANKS: u32 = i32::MAX as u32;

/// Which table a name belongs to
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TableId(u64);

impl TableId {
    /// A table identity no other table in this process has
    pub(crate) fn fresh() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        TableId(NEXT.fetch_add(1, Ordering::Relaxed))
    }
}

/// A string or model value name with its rank in TLC's order, fixed when its table first held
/// it. Two names are equal when they are one name of one table
#[derive(Clone)]
pub struct Name(Rc<Entry>);

struct Entry {
    uncertain: Option<Weak<Cell<bool>>>,
    table: TableId,
    rank: u32,
    text: Box<str>,
    model_type: Option<char>,
}

impl Name {
    pub(super) fn made(&self) -> bool {
        self.0.uncertain.is_some()
    }

    pub(super) fn note_order(&self) {
        if let Some(flag) = self.0.uncertain.as_ref().and_then(Weak::upgrade) {
            flag.set(true);
        }
    }

    /// The text
    pub fn as_str(&self) -> &str {
        &self.0.text
    }

    /// The place of the name in TLC's order, which no later name changes
    pub fn rank(&self) -> u32 {
        self.0.rank
    }

    /// The table the name belongs to
    pub fn table(&self) -> TableId {
        self.0.table
    }

    /// The type TLC gives a model value of this name ([`super::model_type`])
    pub fn model_type(&self) -> Option<char> {
        self.0.model_type
    }
}

impl PartialEq for Name {
    fn eq(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
            || (self.0.table == other.0.table && self.0.rank == other.0.rank)
    }
}

impl Eq for Name {}

impl Hash for Name {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.table.hash(state);
        self.0.rank.hash(state);
    }
}

impl fmt::Debug for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}", self.as_str())
    }
}

impl fmt::Display for Name {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// An append-only table of ranked names, the order owned canonical values compare strings and
/// model values by
pub struct NameTable {
    id: TableId,
    names: RefCell<Names>,
    compared: Rc<Cell<bool>>,
}

#[derive(Default)]
struct Names {
    by_text: HashMap<Box<str>, Name>,
    by_rank: HashMap<u32, Name>,
    /// The rank the next name made at run time takes
    next: u32,
    /// The rank of the first name made at run time, past which no name of another order may
    /// still be placed: that order ranks every name it held before this one was made, so
    /// below it
    made_from: Option<u32>,
}

impl NameTable {
    /// A table of `names`, each ranked by its first occurrence
    pub fn new<'a>(names: impl IntoIterator<Item = &'a str>) -> Self {
        let table = NameTable {
            id: TableId::fresh(),
            names: RefCell::default(),
            compared: Rc::default(),
        };
        {
            let mut held = table.names.borrow_mut();
            for n in names {
                if !held.by_text.contains_key(n) {
                    let rank = held.next;
                    table.append(&mut held, n, rank);
                }
            }
        }
        table
    }

    /// Evidence is usable only if no comparison relied on provisional ranks.
    pub fn made_strings(&self) -> Result<MadeStrings, Decline> {
        if self.compared.get() {
            return Err(Decline::NameOrder(
                "compared strings first made during search".into(),
            ));
        }
        Ok(match self.names.borrow().made_from {
            None => MadeStrings::None,
            Some(_) => MadeStrings::Some,
        })
    }

    /// This table's identity, which every name it ranks carries
    pub fn id(&self) -> TableId {
        self.id
    }

    /// The name with this text, ranked after every name the table holds when it is new, as
    /// TLC ranks a string it makes while checking
    pub fn name(&self, text: &str) -> Name {
        let mut names = self.names.borrow_mut();
        if let Some(n) = names.by_text.get(text) {
            return n.clone();
        }
        let rank = names.next;
        names.made_from.get_or_insert(rank);
        self.append(&mut names, text, rank)
    }

    /// The name with this text at the rank another order already gave it, such as the
    /// `UniqueString` table of the evaluator a value was read from. A text the table holds
    /// keeps its rank, which must be this one, no two texts share a rank, and no name takes a
    /// rank past one the table made itself ([`NameTable::name`]), which that order would rank
    /// after it
    pub fn ranked(&self, text: &str, rank: u32) -> Result<Name, Decline> {
        let mut names = self.names.borrow_mut();
        if let Some(n) = names.by_text.get(text) {
            return match n.rank() == rank {
                true => Ok(n.clone()),
                false => Err(Decline::NameOrder(format!(
                    "{text:?} ranks {rank}, but this table ranks it {}",
                    n.rank()
                ))),
            };
        }
        if let Some(other) = names.by_rank.get(&rank) {
            return Err(Decline::NameOrder(format!(
                "{text:?} and {:?} both rank {rank}",
                other.as_str()
            )));
        }
        if let Some(made) = names.made_from
            && rank >= made
        {
            return Err(Decline::NameOrder(format!(
                "{text:?} ranks {rank}, past a name this table made at rank {made}"
            )));
        }
        if rank > GIVEN_RANKS {
            return Err(Decline::NameOrder(format!(
                "{text:?} ranks {rank}, past every rank TLC gives a name"
            )));
        }
        Ok(self.append(&mut names, text, rank))
    }

    /// The name this table holds with this text, if any
    pub fn get(&self, text: &str) -> Option<Name> {
        self.names.borrow().by_text.get(text).cloned()
    }

    /// Holds a new name at `rank`, which no name holds, and moves the next free rank past it
    fn append(&self, names: &mut Names, text: &str, rank: u32) -> Name {
        let n = Name(Rc::new(Entry {
            uncertain: names
                .made_from
                .filter(|&first| rank >= first)
                .map(|_| Rc::downgrade(&self.compared)),
            table: self.id,
            rank,
            text: text.into(),
            model_type: super::model_type(text),
        }));
        names.next = names.next.max(
            rank.checked_add(1)
                .expect("a table holds fewer than u32::MAX names"),
        );
        names.by_text.insert(text.into(), n.clone());
        names.by_rank.insert(rank, n.clone());
        n
    }
}

impl fmt::Debug for NameTable {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("NameTable")
            .field("id", &self.id)
            .field("names", &self.names.borrow().by_text.len())
            .finish()
    }
}
