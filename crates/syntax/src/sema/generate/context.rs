//! SANY's `Context`: a scope's symbols by name, with their insertion order and the order
//! of the `java.util.Hashtable` SANY stores them in

use std::collections::HashMap;
use std::rc::Rc;

use crate::sema::graph::NodeId;

/// A [`Context`] in the [`super::ModuleTable`]'s arena
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) struct CtxId(pub(super) usize);

/// Whether a context entry is an ordinary symbol or a module, which SANY keys apart
/// (`SymbolTable.ModuleName`) so a module and an operator may share a name
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Space {
    Symbol,
    Module,
}

/// One scope: SANY keeps a hash table plus a linked list of every pair added, newest first
///
/// The list order is what `getOpDefs`, `mergeExtendContext` and friends walk. Other views
/// (`getByClass`, `getConstantDecls`) enumerate the hash table, so [`Context::current`]
/// reproduces `java.util.Hashtable`'s bucket layout: the keys hash as Java strings (both
/// `UniqueString` and `ModuleName` hash as their text), which makes the order deterministic
#[derive(Debug)]
pub(super) struct Context {
    /// Every pair added, oldest first
    pairs: Vec<(Space, Rc<str>, NodeId)>,
    /// The table's entries; an entry's value is replaced in place when its key is put again
    entries: Vec<Entry>,
    symbols: HashMap<Rc<str>, usize>,
    modules: HashMap<Rc<str>, usize>,
    /// The table's buckets of entry indices, each chain stored tail first so the head is last
    buckets: Vec<Vec<usize>>,
    /// The entry count at which the next new key rehashes first
    threshold: usize,
}

#[derive(Debug)]
struct Entry {
    space: Space,
    name: Rc<str>,
    hash: i32,
    node: NodeId,
}

/// `java.util.Hashtable`'s default capacity
const INITIAL_CAPACITY: usize = 11;

/// `java.util.Hashtable`'s threshold for a capacity at the default load factor 0.75
fn threshold_for(capacity: usize) -> usize {
    capacity * 3 / 4
}

/// `String.hashCode`: the UTF-16 code units folded with multiplier 31
fn java_hash(text: &str) -> i32 {
    text.encode_utf16().fold(0i32, |h, unit| {
        h.wrapping_mul(31).wrapping_add(i32::from(unit))
    })
}

/// The bucket `Hashtable` puts `hash` in among `capacity`
fn bucket_of(hash: i32, capacity: usize) -> usize {
    (hash & 0x7FFF_FFFF) as usize % capacity
}

impl Default for Context {
    fn default() -> Self {
        Context {
            pairs: Vec::new(),
            entries: Vec::new(),
            symbols: HashMap::new(),
            modules: HashMap::new(),
            buckets: vec![Vec::new(); INITIAL_CAPACITY],
            threshold: threshold_for(INITIAL_CAPACITY),
        }
    }
}

impl Context {
    /// `getSymbol` for an ordinary name
    pub(super) fn symbol(&self, name: &str) -> Option<NodeId> {
        self.symbols.get(name).map(|&e| self.entries[e].node)
    }

    /// `getSymbol` for a `ModuleName`
    pub(super) fn module(&self, name: &str) -> Option<NodeId> {
        self.modules.get(name).map(|&e| self.entries[e].node)
    }

    /// `Context.duplicate()` of the global context, whose pairs are the built-ins in
    /// `global`'s order
    ///
    /// The copy walks the global list newest first, so its hash table gets the built-ins in
    /// reverse while its own list keeps their order
    pub(super) fn with_builtins(global: &[(Rc<str>, NodeId)]) -> Self {
        let mut ctx = Context::default();
        for (name, node) in global.iter().rev() {
            ctx.put(Space::Symbol, name.clone(), *node);
        }
        ctx.pairs = global
            .iter()
            .map(|(name, node)| (Space::Symbol, name.clone(), *node))
            .collect();
        ctx
    }

    /// `addSymbolToContext`: `Hashtable.put` plus the new pair at the head of the list
    pub(super) fn add(&mut self, space: Space, name: Rc<str>, node: NodeId) {
        self.pairs.push((space, name.clone(), node));
        self.put(space, name, node);
    }

    /// `Hashtable.put`
    fn put(&mut self, space: Space, name: Rc<str>, node: NodeId) {
        let index = match space {
            Space::Symbol => &mut self.symbols,
            Space::Module => &mut self.modules,
        };
        if let Some(&existing) = index.get(&name) {
            self.entries[existing].node = node;
            return;
        }
        let entry = self.entries.len();
        index.insert(name.clone(), entry);
        let hash = java_hash(&name);
        self.entries.push(Entry {
            space,
            name,
            hash,
            node,
        });
        // `Hashtable.addEntry` rehashes before adding once the count reaches the threshold
        if entry >= self.threshold {
            self.rehash();
        }
        let bucket = bucket_of(hash, self.buckets.len());
        self.buckets[bucket].push(entry);
    }

    /// `Hashtable.rehash`: the capacity grows to `2n + 1` and the old buckets move from the
    /// last down, each chain from its head, every entry landing at its new chain's head
    fn rehash(&mut self) {
        let capacity = self.buckets.len() * 2 + 1;
        let mut buckets = vec![Vec::new(); capacity];
        for chain in self.buckets.iter().rev() {
            for &entry in chain.iter().rev() {
                buckets[bucket_of(self.entries[entry].hash, capacity)].push(entry);
            }
        }
        self.buckets = buckets;
        self.threshold = threshold_for(capacity);
    }

    /// Every pair, oldest first
    pub(super) fn pairs(&self) -> &[(Space, Rc<str>, NodeId)] {
        &self.pairs
    }

    /// The table's current symbols in `Hashtable.elements()` order: buckets from the last
    /// down, each chain from its head
    pub(super) fn current(&self) -> impl Iterator<Item = (Space, &Rc<str>, NodeId)> + '_ {
        self.buckets.iter().rev().flat_map(move |chain| {
            chain.iter().rev().map(move |&e| {
                let entry = &self.entries[e];
                (entry.space, &entry.name, entry.node)
            })
        })
    }
}
