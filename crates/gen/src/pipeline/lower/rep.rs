//! Register forms shared by state, operations and trace visitors
//!
//! A bounded set holds its count and ordered members, not positions in a global
//! integer universe. Only small closed scalar domains can use a mask. Temporary
//! capacity comes from the producers and operands, independently of packed room

#![deny(clippy::wildcard_enum_match_arm)]

use std::cmp::Ordering;
use std::collections::{BTreeMap, HashMap, HashSet};

use warpspec_lir::budget::NodeBudget;
use warpspec_lir::build::{BuildError, BuildResult, StagedVal};
use warpspec_lir::ir::{Int, Ty};
use warpspec_value::canon::{CanonValue, Node, Tree};

use crate::pipeline::core_ir::{
    Action, Block, CoreBinOp, CoreExpr, CoreProgram, CoreUnOp, CoreVal, Def, Effect, End, FoldPlan,
    FoldSource, Generated, IterPlan, Judge, SetSource, Sort, Stmt, TempId,
};
use crate::pipeline::specialize::sorts;
use crate::pipeline::symmetry::Group;
use crate::pipeline::types::{DeclineReason, LayoutPlan, VarRepr};

/// The most members a represented set or function domain may have: one mask word
pub const MAX_UNIVERSE: usize = 64;

fn check_universe(len: usize) -> Result<(), DeclineReason> {
    if len <= MAX_UNIVERSE {
        Ok(())
    } else {
        Err(unsupported(format!(
            "a set or function over more than {MAX_UNIVERSE} values of one kind"
        )))
    }
}

/// The kind of a scalar a set or function domain holds
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Kind {
    Bool,
    Int,
    Str,
    Model,
}

impl Kind {
    /// The kind of a scalar sort
    pub fn of(sort: &Sort) -> Option<Kind> {
        match sort {
            Sort::Bool => Some(Kind::Bool),
            Sort::Int => Some(Kind::Int),
            Sort::Str => Some(Kind::Str),
            Sort::Model => Some(Kind::Model),
            Sort::Bottom
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Variants(_)
            | Sort::Record(_)
            | Sort::Function { .. }
            | Sort::Dynamic => None,
        }
    }

    /// The kind of a scalar value
    pub fn of_value(v: &CanonValue) -> Option<Kind> {
        match v.node() {
            Node::Bool(_) => Some(Kind::Bool),
            Node::Int(_) => Some(Kind::Int),
            Node::Str(_) => Some(Kind::Str),
            Node::Model(_) => Some(Kind::Model),
            Node::Set(_) | Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => None,
        }
    }
}

/// The universe the keys of a function register index
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Keys {
    /// Every scalar of one kind the model names, or for integers only those some function has
    /// for a key: a set of integers lists its members, so no mask of one spans the kind
    Scalar(Kind),
    /// The compound values of one sort some function has for a key, by their place among
    /// [`Universes`]' lists
    Compound(usize),
}

/// The compound values of one sort that a layout, a constant or a constructor gives some
/// function for a key, in TLC's order. No register holds a function on any other key of the
/// sort, so a value that is none of them is in no function's domain
struct Compounds {
    sort: Sort,
    keys: Vec<CanonValue>,
}

/// Whether a register may hold a function on tuples, records, sets or functions
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CompoundKeys {
    /// By their place among the ones the model gives some function
    Indexed,
    /// On a GPU, where no test runs a search over them
    Refused,
}

/// The values of each scalar kind the model names, in TLC's order, and the longest sequence
/// a register holds
pub struct Universes {
    pub(super) seed: Option<std::cell::RefCell<super::arena::Seed>>,
    rooms: SetRooms,
    bools: Vec<CanonValue>,
    ints: Vec<CanonValue>,
    int_keys: Vec<CanonValue>,
    strs: Vec<CanonValue>,
    models: Vec<CanonValue>,
    compounds: Vec<Compounds>,
    /// The longest sequence the layout or the model names; a longer one computed at run time
    /// stops the search with an encoding error
    pub seq_cap: u32,
}

impl Universes {
    /// The scalars a represented set or function can hold: every string, model value and
    /// part of a compound constant in `model`, every integer in a key position (a set member,
    /// a membership test, a function key), and a layout's finite domains; with the positions
    /// `1..cap` of a sequence whose domain the model takes
    pub fn collect(
        program: &CoreProgram,
        layout: &LayoutPlan,
        tree: &Tree,
        sequence_room: u32,
        names: &[String],
        compound: CompoundKeys,
        symmetry: Option<&Group>,
    ) -> Result<Self, DeclineReason> {
        let mut seen: Vec<CanonValue> = Vec::new();
        // a permutation may move a value the layout holds to one the model never names
        seen.extend(symmetry.into_iter().flat_map(Group::atoms).cloned());
        let mut fields = std::collections::BTreeSet::new();
        let mut cap = sequence_room;
        let mut rooms = SetRooms::default();
        let mut fun_keys = Vec::new();
        for var in layout
            .schema
            .vars
            .iter()
            .chain(layout.view.iter().flat_map(|v| &v.vars))
        {
            // a value a layout lists (an enumeration's members, a bitset's universe, a
            // function's keys) may hold sequences and sets the runtime must also represent
            repr_values(&var.repr, &mut |v| {
                scalars(v, &mut seen, &mut fields);
                cap = cap.max(value_seq_cap(v));
                rooms.constant(v);
                function_keys(v, &mut fun_keys);
            });
            repr_keys(&var.repr, &mut fun_keys);
            cap = cap.max(repr_seq_cap(&var.repr));
            rooms.layout(&var.sort, &var.repr);
        }
        let mut seq_domains = false;
        let mut static_sorts = Vec::new();
        let mut constant_functions = Vec::new();
        visit_program(program, &mut |seen_now| match seen_now {
            Seen::Val(v, keyish) => {
                if let CoreVal::Static(c) = v {
                    let sort = sorts::of_value(c);
                    if !variant_names(&sort).is_empty() {
                        static_sorts.push(sort.clone());
                    }
                    constant_functions.push(sort);
                    cap = cap.max(value_seq_cap(c));
                    rooms.constant(c);
                    function_keys(c, &mut fun_keys);
                    // a bare integer elsewhere (a bound, an addend) is no member of any set
                    if keyish || !matches!(c.node(), Node::Int(_)) {
                        scalars(c, &mut seen, &mut fields);
                    }
                }
            }
            Seen::Key(c) => {
                cap = cap.max(value_seq_cap(c));
                rooms.constant(c);
                scalars(c, &mut seen, &mut fields);
                function_keys(c, &mut fun_keys);
                fun_keys.push(c.clone());
            }
            Seen::Producer(sort, n) => rooms.reserve(sort, n),
            Seen::Let(_, CoreExpr::First(v)) => rooms.reserve(&sorts::of(v), 1),
            Seen::Let(_, CoreExpr::Set(s)) => match &s.source {
                SetSource::Power(v) => rooms.reserve(&sorts::of(v), 1),
                SetSource::Flatten(v) => rooms.reserve(&sorts::elem(&sorts::of(v)), 1),
                SetSource::Comprehension { .. } | SetSource::Listed(_) | SetSource::Combine(..) => {
                }
            },
            Seen::Let(_, CoreExpr::MakeSeq(vs)) => {
                cap = cap.max(u32::try_from(vs.len()).unwrap_or(u32::MAX));
            }
            Seen::Let(_, CoreExpr::Unary(CoreUnOp::Domain, CoreVal::Dynamic(_, Sort::Seq(_)))) => {
                seq_domains = true;
            }
            Seen::Let(..) | Seen::Stored(_) => {}
        });
        if seq_domains {
            check_universe(cap as usize)?;
            seen.extend((1..=cap).map(|i| tree.int(i32::try_from(i).unwrap_or(i32::MAX))));
        }
        for name in program
            .temps
            .iter()
            .chain(
                layout
                    .schema
                    .vars
                    .iter()
                    .chain(layout.view.iter().flat_map(|v| &v.vars))
                    .map(|v| &v.sort),
            )
            .chain(&static_sorts)
            .flat_map(variant_names)
        {
            if let Some(n) = tree.names().get(name) {
                seen.push(
                    tree.str(n)
                        .map_err(|_| unsupported("unranked record key".into()))?,
                );
            }
        }
        let needs_arena = layout.schema.uses_intern
            || layout.view.as_ref().is_some_and(|v| v.uses_intern)
            || program.temps.iter().any(sorts::has_dynamic);
        // resolved records can be compared as functions, whose keys use startup order
        if needs_arena {
            for key in fields {
                if let Some(n) = tree.names().get(&key) {
                    seen.push(
                        tree.str(n)
                            .map_err(|_| unsupported("unranked record key".into()))?,
                    );
                }
            }
        }
        let mut u = Universes {
            seed: needs_arena.then(|| std::cell::RefCell::new(super::arena::Seed::new(names))),
            bools: vec![tree.bool(false), tree.bool(true)],
            ints: Vec::new(),
            int_keys: canonical(
                fun_keys
                    .iter()
                    .filter(|v| Kind::of_value(v) == Some(Kind::Int))
                    .cloned()
                    .collect(),
                tree,
            )?,
            strs: Vec::new(),
            models: Vec::new(),
            compounds: Vec::new(),
            rooms,
            seq_cap: cap,
        };
        // each kind sorts apart, where TLC's order is total
        for k in [Kind::Int, Kind::Str, Kind::Model] {
            let xs = seen
                .iter()
                .filter(|v| Kind::of_value(v) == Some(k))
                .cloned()
                .collect();
            *u.values_mut(k) = canonical(xs, tree)?;
        }
        let mut domains = Vec::new();
        for sort in program
            .temps
            .iter()
            .chain(
                layout
                    .schema
                    .vars
                    .iter()
                    .chain(layout.view.iter().flat_map(|v| &v.vars))
                    .map(|v| &v.sort),
            )
            .chain(&constant_functions)
        {
            compound_domains(sort, &mut domains);
        }
        match compound {
            CompoundKeys::Indexed => {}
            CompoundKeys::Refused => domains.clear(),
        }
        for sort in domains {
            if sorts::has_dynamic(&sort) {
                return Err(DeclineReason::IdentitySensitive {
                    op: None,
                    expr: None,
                    why: "a function on compound keys TLC may compare by receiver".into(),
                });
            }
            let keys = fun_keys
                .iter()
                .filter(|v| sorts::join(&sort, &sorts::of_value(v)) == sort)
                .cloned()
                .collect();
            let keys = canonical(keys, tree)?;
            u.compounds.push(Compounds { sort, keys });
        }
        // DOMAIN of a function or a variant record yields its whole domain, which a temporary of
        // the domain's set sort must hold even where a smaller listed set placed that sort
        for sort in &program.temps {
            match sort {
                Sort::Function { dom, .. } => {
                    if let Some(k) = u.keys_of(dom)
                        && u.keys(k).len() <= MAX_UNIVERSE
                    {
                        let n = u.keys(k).len() as u32;
                        u.rooms.reserve(&Sort::Set(dom.clone()), n);
                    }
                }
                Sort::Variants(rows) => {
                    let widest = rows.iter().map(|fields| fields.len()).max().unwrap_or(0);
                    let n = u32::try_from(widest).unwrap_or(u32::MAX);
                    u.rooms.reserve(&Sort::Set(Box::new(Sort::Str)), n);
                }
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Dynamic => {}
            }
        }
        Ok(u)
    }

    pub(super) fn handle(&self, value: &CanonValue) -> BuildResult<u32> {
        self.seed
            .as_ref()
            .ok_or_else(|| BuildError::InvalidLayout("handle without arena".into()))?
            .borrow_mut()
            .value(value)
            .map_err(|e| BuildError::InvalidLayout(e.to_string()))
    }

    fn values_mut(&mut self, k: Kind) -> &mut Vec<CanonValue> {
        match k {
            Kind::Bool => &mut self.bools,
            Kind::Int => &mut self.ints,
            Kind::Str => &mut self.strs,
            Kind::Model => &mut self.models,
        }
    }

    /// The universe of kind `k`
    pub fn values(&self, k: Kind) -> &[CanonValue] {
        match k {
            Kind::Bool => &self.bools,
            Kind::Int => &self.ints,
            Kind::Str => &self.strs,
            Kind::Model => &self.models,
        }
    }

    /// The universe a function on keys of sort `dom` takes them from
    fn keys_of(&self, dom: &Sort) -> Option<Keys> {
        match Kind::of(dom) {
            Some(k) => Some(Keys::Scalar(k)),
            None => self
                .compounds
                .iter()
                .position(|c| c.sort == *dom)
                .map(Keys::Compound),
        }
    }

    /// The keys a function register over `k` has a slot for, in TLC's order
    pub fn keys(&self, k: Keys) -> &[CanonValue] {
        match k {
            Keys::Scalar(Kind::Int) => &self.int_keys,
            Keys::Scalar(k @ (Kind::Bool | Kind::Str | Kind::Model)) => self.values(k),
            Keys::Compound(i) => &self.compounds[i].keys,
        }
    }

    /// The position of `v` among the keys of `k`, none for a value no function over them has
    /// in its domain
    pub fn key_index(&self, k: Keys, v: &CanonValue) -> Option<usize> {
        self.keys(k).iter().position(|x| x == v)
    }

    /// The compound keys of every function sort the model has
    pub fn compound_keys(&self) -> impl Iterator<Item = &CanonValue> {
        self.compounds.iter().flat_map(|c| &c.keys)
    }

    /// Whether TLC compares a value of sort `key` with the keys of `k`
    pub fn comparable_key(&self, k: Keys, key: &Sort) -> bool {
        match k {
            Keys::Scalar(k) => Kind::of(key) == Some(k),
            Keys::Compound(i) => !sorts::has_dynamic(&sorts::join(&self.compounds[i].sort, key)),
        }
    }

    /// The position of the scalar `v` in its kind's universe
    pub fn index(&self, v: &CanonValue) -> Option<usize> {
        let k = Kind::of_value(v)?;
        self.values(k).iter().position(|x| x == v)
    }
}

/// The integers among `xs`, in order
pub fn ints(xs: &[CanonValue]) -> Vec<i64> {
    xs.iter()
        .filter_map(|v| match v.node() {
            Node::Int(i) => Some(i64::from(i)),
            Node::Bool(_)
            | Node::Str(_)
            | Node::Model(_)
            | Node::Set(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => None,
        })
        .collect()
}

/// Every compound sort a function of `sort`, or inside it, has keys of
fn compound_domains(sort: &Sort, out: &mut Vec<Sort>) {
    match sort {
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Model | Sort::Dynamic => {}
        Sort::Set(e) | Sort::Seq(e) => compound_domains(e, out),
        Sort::Tuple(xs) => xs.iter().for_each(|x| compound_domains(x, out)),
        Sort::Record(fs) => fs.values().for_each(|x| compound_domains(x, out)),
        Sort::Variants(rows) => rows
            .iter()
            .flat_map(|fs| fs.values())
            .for_each(|x| compound_domains(x, out)),
        Sort::Function { dom, range } => {
            // a key's own functions come first, since its form names their universe
            compound_domains(dom, out);
            compound_domains(range, out);
            if Kind::of(dom).is_none() && !matches!(**dom, Sort::Dynamic) && !out.contains(dom) {
                out.push((**dom).clone());
            }
        }
    }
}

/// Every key of a function inside the constant `v`
fn function_keys(v: &CanonValue, out: &mut Vec<CanonValue>) {
    match v.node() {
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => {}
        Node::Set(xs) | Node::Seq(xs) => xs.iter().for_each(|x| function_keys(x, out)),
        Node::Rec(fs) => fs.iter().for_each(|(_, x)| function_keys(x, out)),
        Node::Fun(kv) => {
            for (k, x) in kv {
                function_keys(k, out);
                function_keys(x, out);
                out.push(k.clone());
            }
        }
    }
}

/// Every key a layout's functions may have
fn repr_keys(r: &VarRepr, out: &mut Vec<CanonValue>) {
    match r {
        VarRepr::Function { keys, range }
        | VarRepr::Map {
            universe: keys,
            range,
        } => {
            out.extend(keys.iter().cloned());
            repr_keys(range, out);
        }
        VarRepr::Tuple(xs) => xs.iter().for_each(|x| repr_keys(x, out)),
        VarRepr::Record(fs) => fs.iter().for_each(|(_, x)| repr_keys(x, out)),
        VarRepr::SparseSet { elem, .. } | VarRepr::Seq { elem, .. } => repr_keys(elem, out),
        VarRepr::Bool
        | VarRepr::Int { .. }
        | VarRepr::Enum { .. }
        | VarRepr::BitSet { .. }
        | VarRepr::Interned => {}
    }
}

/// Distinct values of one sort in TLC's order, strictly increasing so a position names one
/// value and a mask walk meets each member once; values TLC cannot order decline
fn canonical(mut xs: Vec<CanonValue>, tree: &Tree) -> Result<Vec<CanonValue>, DeclineReason> {
    let unordered = || DeclineReason::IdentitySensitive {
        op: None,
        expr: None,
        why: "values TLC cannot order against each other".into(),
    };
    // TLC orders model values of two types through no third value, so an untyped one between
    // them would leave the sort without a total order
    let types: std::collections::BTreeSet<char> = xs
        .iter()
        .filter_map(|v| match v.node() {
            Node::Model(m) => m.model_type(),
            Node::Bool(_)
            | Node::Int(_)
            | Node::Str(_)
            | Node::Set(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => None,
        })
        .collect();
    if types.len() > 1 {
        return Err(unordered());
    }
    let mut bad = false;
    xs.sort_by(|a, b| {
        tree.cmp(a, b).unwrap_or_else(|_| {
            bad = true;
            Ordering::Equal
        })
    });
    if bad {
        return Err(unordered());
    }
    xs.dedup();
    for w in xs.windows(2) {
        if tree.cmp(&w[0], &w[1]).map_err(|_| unordered())? != Ordering::Less {
            return Err(unordered());
        }
    }
    Ok(xs)
}

/// All values of one set sort share a register form, including conditional arms
#[derive(Default)]
struct SetRooms {
    rooms: Vec<(Sort, u32)>,
    /// The sorts a state stores as a list of members
    listed: Vec<Sort>,
}

impl SetRooms {
    fn get(&self, sort: &Sort) -> u32 {
        self.rooms
            .iter()
            .find(|(s, _)| s == sort)
            .map_or(0, |(_, n)| *n)
    }

    fn listed(&self, sort: &Sort) -> bool {
        self.listed.contains(sort)
    }

    fn reserve(&mut self, sort: &Sort, cap: u32) {
        if let Some((_, n)) = self.rooms.iter_mut().find(|(s, _)| s == sort) {
            *n = (*n).max(cap);
        } else {
            self.rooms.push((sort.clone(), cap));
        }
    }

    fn constant(&mut self, c: &CanonValue) {
        match c.node() {
            Node::Set(xs) => {
                self.reserve(
                    &sorts::of_value(c),
                    u32::try_from(xs.len()).unwrap_or(u32::MAX),
                );
                xs.iter().for_each(|v| self.constant(v));
            }
            Node::Seq(xs) => xs.iter().for_each(|v| self.constant(v)),
            Node::Rec(fs) => fs.iter().for_each(|(_, v)| self.constant(v)),
            Node::Fun(kvs) => kvs.iter().for_each(|(k, v)| {
                self.constant(k);
                self.constant(v);
            }),
            Node::Int(_) | Node::Bool(_) | Node::Model(_) | Node::Str(_) => {}
        }
    }

    fn layout(&mut self, s: &Sort, r: &VarRepr) {
        match (s, r) {
            (Sort::Set(e), VarRepr::SparseSet { cap, elem }) => {
                self.reserve(s, *cap);
                self.listed.push(s.clone());
                self.layout(e, elem);
            }
            (Sort::Set(_), VarRepr::BitSet { universe, .. }) => {
                self.reserve(s, universe.len().try_into().unwrap_or(u32::MAX))
            }
            (Sort::Seq(e), VarRepr::Seq { elem, .. })
            | (
                Sort::Function { range: e, .. },
                VarRepr::Function { range: elem, .. } | VarRepr::Map { range: elem, .. },
            ) => self.layout(e, elem),
            (Sort::Tuple(xs), VarRepr::Tuple(rs)) => {
                xs.iter().zip(rs).for_each(|(s, r)| self.layout(s, r))
            }
            (Sort::Record(fs), VarRepr::Record(rs)) => {
                for (n, r) in rs {
                    if let Some(s) = fs.get(n) {
                        self.layout(s, r);
                    }
                }
            }
            (_, VarRepr::Enum { values, .. }) => values.iter().for_each(|v| self.constant(v)),
            _ => {}
        }
    }
}

fn variant_names(sort: &Sort) -> Vec<&String> {
    match sort {
        Sort::Variants(rows) => rows
            .iter()
            .flat_map(|row| row.keys().chain(row.values().flat_map(variant_names)))
            .collect(),
        Sort::Set(s) | Sort::Seq(s) => variant_names(s),
        Sort::Tuple(xs) => xs.iter().flat_map(variant_names).collect(),
        Sort::Record(fs) => fs.values().flat_map(variant_names).collect(),
        Sort::Function { dom, range } => {
            let mut names = variant_names(dom);
            names.extend(variant_names(range));
            names
        }
        Sort::Bottom | Sort::Int | Sort::Bool | Sort::Str | Sort::Model | Sort::Dynamic => {
            Vec::new()
        }
    }
}

/// The longest sequence a layout representation holds
fn repr_seq_cap(r: &VarRepr) -> u32 {
    match r {
        VarRepr::Seq { max_len, elem, .. } => (*max_len).max(repr_seq_cap(elem)),
        VarRepr::SparseSet { elem, .. } => repr_seq_cap(elem),
        VarRepr::Function { range, .. } | VarRepr::Map { range, .. } => repr_seq_cap(range),
        VarRepr::Tuple(xs) => xs.iter().map(repr_seq_cap).max().unwrap_or(0),
        VarRepr::Record(fs) => fs.iter().map(|(_, x)| repr_seq_cap(x)).max().unwrap_or(0),
        VarRepr::Bool
        | VarRepr::Int { .. }
        | VarRepr::Enum { .. }
        | VarRepr::BitSet { .. }
        | VarRepr::Interned => 0,
    }
}

/// The longest sequence inside the constant `v`
fn value_seq_cap(v: &CanonValue) -> u32 {
    let len = |n: usize| u32::try_from(n).unwrap_or(u32::MAX);
    match v.node() {
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => 0,
        Node::Seq(xs) => xs.iter().map(value_seq_cap).fold(len(xs.len()), u32::max),
        Node::Set(xs) => xs.iter().map(value_seq_cap).max().unwrap_or(0),
        Node::Rec(fs) => fs.iter().map(|(_, x)| value_seq_cap(x)).max().unwrap_or(0),
        Node::Fun(kv) => kv
            .iter()
            .map(|(k, x)| value_seq_cap(k).max(value_seq_cap(x)))
            .max()
            .unwrap_or(0),
    }
}

/// Every scalar inside `v` and the field names needed to compare records
fn scalars(
    v: &CanonValue,
    out: &mut Vec<CanonValue>,
    fields: &mut std::collections::BTreeSet<String>,
) {
    match v.node() {
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => out.push(v.clone()),
        Node::Set(xs) | Node::Seq(xs) => xs.iter().for_each(|x| scalars(x, out, fields)),
        Node::Rec(fs) => fs.iter().for_each(|(key, x)| {
            fields.insert(key.as_str().to_owned());
            scalars(x, out, fields)
        }),
        Node::Fun(kv) => kv.iter().for_each(|(k, x)| {
            scalars(k, out, fields);
            scalars(x, out, fields);
        }),
    }
}

/// Every value a layout representation names
fn repr_values(r: &VarRepr, add: &mut impl FnMut(&CanonValue)) {
    match r {
        VarRepr::Enum { values, .. } => values.iter().for_each(add),
        VarRepr::BitSet { universe, .. } => universe.iter().for_each(add),
        VarRepr::Function { keys, range }
        | VarRepr::Map {
            universe: keys,
            range,
        } => {
            keys.iter().for_each(&mut *add);
            repr_values(range, add);
        }
        VarRepr::Tuple(xs) => xs.iter().for_each(|x| repr_values(x, add)),
        VarRepr::Record(fs) => fs.iter().for_each(|(_, x)| repr_values(x, add)),
        VarRepr::SparseSet { elem, .. } | VarRepr::Seq { elem, .. } => repr_values(elem, add),
        VarRepr::Bool | VarRepr::Int { .. } | VarRepr::Interned => {}
    }
}

/// What a walk over a model's statements meets: a bound expression, or an operand with whether
/// it stands where a set member or function key does
pub enum Seen<'a> {
    Let(TempId, &'a CoreExpr),
    /// The value a successor gives a variable, which is an operand too
    Stored(&'a CoreVal),
    Producer(&'a Sort, u32),
    /// A constant key put into a function
    Key(&'a CanonValue),
    Val(&'a CoreVal, bool),
}

/// Calls `f` on every bound expression and every operand of `p`, with whether an operand
/// stands where a set member or function key does
pub fn visit_program<'a>(p: &'a CoreProgram, f: &mut impl FnMut(Seen<'a>)) {
    visit_action(&p.init, f);
    for s in &p.next {
        visit_action(&s.body, f);
    }
    for inv in &p.invariants {
        visit_block(&inv.body, f);
    }
    // a VIEW value is stored, so a constant one needs its atoms
    if let Some(v) = &p.view {
        visit_block(v, f);
    }
    if let Some(live) = &p.live {
        for body in live.blocks() {
            visit_block(body, f);
        }
    }
}

/// The temporaries of `p` read only as the set of a membership test
pub fn tested_sets(p: &CoreProgram) -> HashSet<TempId> {
    let mut tests: HashMap<TempId, usize> = HashMap::new();
    let mut reads: HashMap<TempId, usize> = HashMap::new();
    visit_program(p, &mut |seen| match seen {
        Seen::Let(_, CoreExpr::Binary(CoreBinOp::In, _, CoreVal::Dynamic(set, _))) => {
            *tests.entry(*set).or_default() += 1;
        }
        Seen::Val(CoreVal::Dynamic(t, _), _) => *reads.entry(*t).or_default() += 1,
        Seen::Let(..)
        | Seen::Stored(_)
        | Seen::Producer(..)
        | Seen::Key(_)
        | Seen::Val(CoreVal::Static(_), _) => {}
    });
    // a test's set is one of the operands read
    tests.retain(|t, n| reads.get(t) == Some(n));
    tests.into_keys().collect()
}

fn visit_plan<'a>(plan: &'a IterPlan, f: &mut impl FnMut(Seen<'a>)) {
    (plan.bounds.iter().flat_map(|b| b.domain.operands())).for_each(|v| f(Seen::Val(v, false)));
}

fn visit_action<'a>(a: &'a Action, f: &mut impl FnMut(Seen<'a>)) {
    match a {
        Action::Disabled | Action::Raise(_) | Action::Found => {}
        Action::Do(stmts, rest) => {
            visit_stmts(stmts, f);
            visit_action(rest, f);
        }
        Action::Choose(xs) => xs.iter().for_each(|x| visit_action(x, f)),
        Action::If { cond, then, els } => {
            f(Seen::Val(cond, false));
            visit_action(then, f);
            visit_action(els, f);
        }
        Action::ForEach { plan, body } => {
            visit_plan(plan, f);
            visit_action(body, f);
        }
        Action::Generate(Generated::Incomplete { assigned, .. }) => assigned
            .iter()
            .flatten()
            .for_each(|v| f(Seen::Val(v, false))),
        Action::Generate(Generated::Complete { state, judge }) => {
            for v in state {
                f(Seen::Stored(v));
                f(Seen::Val(v, false));
            }
            visit_judge(judge, f);
        }
    }
}

fn visit_judge<'a>(j: &'a Judge, f: &mut impl FnMut(Seen<'a>)) {
    match j {
        Judge::Keep | Judge::Prune | Judge::Raise(_) => {}
        Judge::Do(stmts, rest) => {
            visit_stmts(stmts, f);
            visit_judge(rest, f);
        }
        Judge::If { cond, then, els } => {
            f(Seen::Val(cond, false));
            visit_judge(then, f);
            visit_judge(els, f);
        }
    }
}

fn visit_block<'a>(b: &'a Block, f: &mut impl FnMut(Seen<'a>)) {
    visit_stmts(&b.stmts, f);
    match &b.end {
        End::Yield(v) => f(Seen::Val(v, false)),
        End::Raise(_) => {}
        End::If { cond, then, els } => {
            f(Seen::Val(cond, false));
            visit_block(then, f);
            visit_block(els, f);
        }
    }
}

fn visit_stmts<'a>(stmts: &'a [Stmt], f: &mut impl FnMut(Seen<'a>)) {
    for s in stmts {
        match s {
            Stmt::Let { dst, sort, def } => match def {
                Def::Expr(expr) => {
                    f(Seen::Let(*dst, expr));
                    if let CoreExpr::Set(set) = expr {
                        f(Seen::Producer(sort, set.capacity));
                    }
                    visit_expr(expr, f);
                }
                Def::ReadRegister { .. } => {}
            },
            Stmt::Check { cond, .. } => f(Seen::Val(cond, false)),
            Stmt::Effect { effect, .. } => match effect {
                Effect::Print { value, label } => {
                    f(Seen::Val(value, false));
                    f(Seen::Val(label, false));
                }
                Effect::PrintT { value } | Effect::WriteRegister { value, .. } => {
                    f(Seen::Val(value, false));
                }
            },
            Stmt::If {
                cond, then, els, ..
            } => {
                f(Seen::Val(cond, false));
                visit_block(then, f);
                visit_block(els, f);
            }
            Stmt::Fold { plan, body, .. } => {
                match plan {
                    FoldPlan::Quantifier { plan, .. } => visit_plan(plan, f),
                    FoldPlan::Value { seed, source, .. } => {
                        f(Seen::Val(seed, false));
                        match source {
                            FoldSource::Members(plan) => visit_plan(plan, f),
                            FoldSource::Copies { count, .. } => f(Seen::Val(count, false)),
                        }
                    }
                }
                visit_block(body, f);
            }
            Stmt::Enabled { search, .. } => visit_action(search, f),
        }
    }
}

fn visit_expr<'a>(e: &'a CoreExpr, f: &mut impl FnMut(Seen<'a>)) {
    match e {
        CoreExpr::Val(v) | CoreExpr::Unary(_, v) => f(Seen::Val(v, false)),
        CoreExpr::ReadVar(_) | CoreExpr::ReadPrime(_) => {}
        CoreExpr::Binary(op, a, b) => {
            f(Seen::Val(a, *op == CoreBinOp::In));
            f(Seen::Val(b, *op == CoreBinOp::Apply));
        }
        CoreExpr::Select {
            cond,
            then_val,
            else_val,
        } => {
            f(Seen::Val(cond, false));
            f(Seen::Val(then_val, false));
            f(Seen::Val(else_val, false));
        }
        CoreExpr::First(x) => f(Seen::Val(x, false)),
        CoreExpr::Set(set) => {
            super::super::core_ir::each_operand(e, &mut |x| f(Seen::Val(x, false)));
            if let SetSource::Comprehension { body, .. } = &set.source {
                visit_block(body, f);
            }
        }
        CoreExpr::MakeSeq(vs) => vs.iter().for_each(|v| f(Seen::Val(v, false))),
        CoreExpr::MakeRecord(fs) => fs.iter().for_each(|(_, v)| f(Seen::Val(v, false))),
        CoreExpr::Except { base, key, value } => {
            f(Seen::Val(base, false));
            f(Seen::Val(key, true));
            f(Seen::Val(value, false));
        }
        CoreExpr::Insert { base, key, value } => {
            f(Seen::Val(base, false));
            f(Seen::Key(key));
            f(Seen::Val(value, false));
        }
        CoreExpr::InternOp { args, .. } => args.iter().for_each(|v| f(Seen::Val(v, false))),
    }
}

/// A register field or universe index must fit the LIR operand
pub(super) fn index(i: usize) -> BuildResult<u32> {
    u32::try_from(i).map_err(|_| BuildError::InvalidLayout("register index exceeds u32".into()))
}

/// How a value of one sort lives in a register
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Rep {
    Handle,
    Bool,
    Int,
    /// An index into the string or model value universe
    Atom(Kind),
    /// A mask over the element kind's universe
    Set(Kind),
    /// Live count and sorted unique elements, with a zero suffix
    Members(Box<Rep>, u32),
    Tuple(Vec<Rep>),
    /// Fields in name order
    Record(Vec<(String, Rep)>),
    /// Record alternatives ordered by their TLC domains, with one live payload
    Variants(Vec<Rep>),
    /// The mask of the keys present over their universe and the value at each, zero where the
    /// key is absent
    Fun(Keys, Box<Rep>),
    /// A sequence of at most `cap` elements: its length and its elements, every position past
    /// the length holding the element form's zero, so plain equality is the value's
    Seq(Box<Rep>, u32),
}

impl Rep {
    /// The representation of sort `sort`, or why it has none
    pub fn of(sort: &Sort, u: &Universes) -> Result<Rep, DeclineReason> {
        // preflight the full array product before constructing padding or unrolling equality
        Self::shape(sort, u, 1, &mut NodeBudget::default())
    }

    fn shape(
        sort: &Sort,
        u: &Universes,
        copies: u64,
        width: &mut NodeBudget,
    ) -> Result<Rep, DeclineReason> {
        width.charge(copies)?;
        Ok(match sort {
            Sort::Dynamic => Rep::Handle,
            Sort::Bool => Rep::Bool,
            Sort::Int => Rep::Int,
            Sort::Str => Rep::Atom(Kind::Str),
            Sort::Model => Rep::Atom(Kind::Model),
            Sort::Set(e) => {
                let mut cap = u.rooms.get(sort);
                if let Some(k) = Kind::of(e) {
                    // every string and model value the search meets is in its universe, which
                    // arithmetic takes an integer out of
                    if k != Kind::Int && !u.rooms.listed(sort) && u.values(k).len() <= MAX_UNIVERSE
                    {
                        return Ok(Rep::Set(k));
                    }
                    if k == Kind::Int {
                        cap = cap.max(u.seq_cap);
                    }
                }
                if cap > 4096 {
                    return Err(unsupported(format!("a set temporary of {cap} members")));
                }
                let count = copies.saturating_mul(u64::from(cap.max(1)));
                let elem = if **e == Sort::Bottom {
                    width.charge(count)?;
                    Rep::Bool
                } else {
                    Self::shape(e, u, count, width)?
                };
                Rep::Members(Box::new(elem), cap.max(1))
            }
            Sort::Tuple(xs) if !xs.is_empty() => Rep::Tuple(
                xs.iter()
                    .map(|x| Self::shape(x, u, copies, width))
                    .collect::<Result<_, _>>()?,
            ),
            Sort::Variants(rows) => {
                let mut cases = Vec::new();
                for fields in rows {
                    let mut domain = Vec::new();
                    for name in fields.keys() {
                        let Some(i) = u
                            .strs
                            .iter()
                            .position(|v| matches!(v.node(), Node::Str(s) if s.as_str() == name))
                        else {
                            return Err(unsupported("missing variant field rank".into()));
                        };
                        domain.push(i);
                    }
                    domain.sort_unstable();
                    cases.push((
                        (domain.len(), domain),
                        Self::shape(&Sort::Record(fields.clone()), u, copies, width)?,
                    ));
                }
                cases.sort_by(|a, b| a.0.cmp(&b.0));
                Rep::Variants(cases.into_iter().map(|(_, r)| r).collect())
            }
            Sort::Record(fs) if !fs.is_empty() => Rep::Record(
                fs.iter()
                    .map(|(n, x)| Ok((n.clone(), Self::shape(x, u, copies, width)?)))
                    .collect::<Result<_, DeclineReason>>()?,
            ),
            Sort::Function { dom, range } => {
                let k = u
                    .keys_of(dom)
                    .ok_or_else(|| unsupported(format!("a function on values of sort {dom:?}")))?;
                check_universe(u.keys(k).len())?;
                match k {
                    Keys::Scalar(_) => {}
                    // a key met at run time is compared with each of them in its own form
                    Keys::Compound(_) => {
                        Self::shape(dom, u, 1, width)?;
                    }
                }
                Rep::Fun(
                    k,
                    Box::new(Self::shape(
                        range,
                        u,
                        copies.saturating_mul(u.keys(k).len() as u64),
                        width,
                    )?),
                )
            }
            Sort::Seq(e) => Rep::Seq(
                Box::new(Self::shape(
                    e,
                    u,
                    copies.saturating_mul(u64::from(u.seq_cap)),
                    width,
                )?),
                u.seq_cap,
            ),
            other @ Sort::Bottom | other @ Sort::Tuple(_) | other @ Sort::Record(_) => {
                return Err(unsupported(format!("a value of sort {other:?}")));
            }
        })
    }

    /// The LIR type of the representation
    pub fn ty(&self, u: &Universes) -> Ty {
        match self {
            Rep::Bool => Ty::Bool,
            Rep::Int => Ty::Int(Int::I64),
            Rep::Handle | Rep::Atom(_) => Ty::Int(Int::U32),
            Rep::Set(_) => Ty::Int(Int::U64),
            Rep::Tuple(xs) => Ty::Tuple(xs.iter().map(|x| x.ty(u)).collect()),
            Rep::Variants(rows) => Ty::Tuple(
                std::iter::once(Ty::Int(Int::U32))
                    .chain(rows.iter().map(|r| r.ty(u)))
                    .collect(),
            ),
            Rep::Record(fs) => Ty::Tuple(fs.iter().map(|(_, x)| x.ty(u)).collect()),
            Rep::Fun(k, r) => Ty::Tuple(vec![
                Ty::Int(Int::U64),
                Ty::Array(Box::new(r.ty(u)), u.keys(*k).len() as u64),
            ]),
            Rep::Members(e, cap) | Rep::Seq(e, cap) => Ty::Tuple(vec![
                Ty::Int(Int::U64),
                Ty::Array(Box::new(e.ty(u)), u64::from(*cap)),
            ]),
        }
    }

    /// The zero value, which every absent function entry holds
    pub fn zero(&self, u: &Universes) -> BuildResult<StagedVal> {
        Ok(match self {
            Rep::Bool => StagedVal::bool(false),
            Rep::Int => StagedVal::i64(0),
            Rep::Handle | Rep::Atom(_) => StagedVal::u32(0),
            Rep::Set(_) => StagedVal::u64(0),
            Rep::Tuple(xs) => {
                StagedVal::tuple(xs.iter().map(|x| x.zero(u)).collect::<BuildResult<_>>()?)
            }
            Rep::Variants(rows) => StagedVal::tuple(
                std::iter::once(Ok(StagedVal::u32(0)))
                    .chain(rows.iter().map(|r| r.zero(u)))
                    .collect::<BuildResult<_>>()?,
            ),
            Rep::Record(fs) => StagedVal::tuple(
                fs.iter()
                    .map(|(_, x)| x.zero(u))
                    .collect::<BuildResult<_>>()?,
            ),
            Rep::Fun(k, r) => StagedVal::tuple(vec![
                StagedVal::u64(0),
                StagedVal::fill(r.zero(u)?, u.keys(*k).len() as u64),
            ]),
            Rep::Members(e, cap) | Rep::Seq(e, cap) => StagedVal::tuple(vec![
                StagedVal::u64(0),
                StagedVal::fill(e.zero(u)?, u64::from(*cap)),
            ]),
        })
    }

    /// A sequence of the register values `elems`, padded with the element form's zero
    pub fn seq(e: &Rep, cap: u32, elems: Vec<StagedVal>, u: &Universes) -> BuildResult<StagedVal> {
        let n = elems.len() as u64;
        let mut all = elems;
        while (all.len() as u64) < u64::from(cap) {
            all.push(e.zero(u)?);
        }
        Ok(StagedVal::tuple(vec![
            StagedVal::u64(n),
            StagedVal::array(e.ty(u), all)?,
        ]))
    }

    /// Choose one record domain and zero every inactive payload
    pub fn variant(
        rows: &[Rep],
        tag: usize,
        value: StagedVal,
        u: &Universes,
    ) -> BuildResult<StagedVal> {
        let mut parts = vec![StagedVal::u32(index(tag)?)];
        for (j, r) in rows.iter().enumerate() {
            parts.push(if j == tag { value.clone() } else { r.zero(u)? });
        }
        Ok(StagedVal::tuple(parts))
    }

    /// The constant in this representation, or none for an incompatible shape
    pub fn konst(&self, v: &CanonValue, u: &Universes) -> BuildResult<Option<StagedVal>> {
        Ok(match (self, v.node()) {
            (Rep::Handle, _) => Some(StagedVal::u32(u.handle(v)?)),
            (Rep::Bool, Node::Bool(b)) => Some(StagedVal::bool(b)),
            (Rep::Int, Node::Int(i)) => Some(StagedVal::i64(i64::from(i))),
            (Rep::Atom(k), _) if Kind::of_value(v) == Some(*k) => {
                u.index(v).map(index).transpose()?.map(StagedVal::u32)
            }
            (Rep::Set(k), Node::Set(xs)) => {
                let mut mask = 0u64;
                for x in xs {
                    if Kind::of_value(x) != Some(*k) {
                        return Ok(None);
                    }
                    let Some(i) = u.index(x) else { return Ok(None) };
                    mask |= 1 << i;
                }
                Some(StagedVal::u64(mask))
            }
            (Rep::Tuple(rs), Node::Seq(xs)) if rs.len() == xs.len() => {
                let mut parts = Vec::with_capacity(xs.len());
                for (r, x) in rs.iter().zip(xs) {
                    let Some(p) = r.konst(x, u)? else {
                        return Ok(None);
                    };
                    parts.push(p);
                }
                Some(StagedVal::tuple(parts))
            }
            (Rep::Members(e, cap), Node::Set(xs)) | (Rep::Seq(e, cap), Node::Seq(xs)) => {
                if xs.len() > *cap as usize {
                    return Ok(None);
                }
                let mut parts = Vec::with_capacity(xs.len());
                for x in xs {
                    let Some(p) = e.konst(x, u)? else {
                        return Ok(None);
                    };
                    parts.push(p);
                }
                Some(Rep::seq(e, *cap, parts, u)?)
            }
            (Rep::Variants(rows), Node::Rec(_)) => {
                for (i, r) in rows.iter().enumerate() {
                    if let Some(x) = r.konst(v, u)? {
                        return Self::variant(rows, i, x, u).map(Some);
                    }
                }
                None
            }
            (Rep::Record(fs), Node::Rec(xs)) if fs.len() == xs.len() => {
                let by: BTreeMap<&str, &CanonValue> =
                    xs.iter().map(|(n, x)| (n.as_str(), x)).collect();
                let mut parts = Vec::with_capacity(fs.len());
                for (n, r) in fs {
                    let Some(x) = by.get(n.as_str()) else {
                        return Ok(None);
                    };
                    let Some(p) = r.konst(x, u)? else {
                        return Ok(None);
                    };
                    parts.push(p);
                }
                Some(StagedVal::tuple(parts))
            }
            (Rep::Fun(k, r), _) => {
                let Some(graph) = graph(v, u) else {
                    return Ok(None);
                };
                let n = u.keys(*k).len();
                let mut mask = 0u64;
                let mut vals: Vec<Option<StagedVal>> = vec![None; n];
                for (key, x) in graph {
                    let Some(i) = u.key_index(*k, &key) else {
                        return Ok(None);
                    };
                    let Some(p) = r.konst(&x, u)? else {
                        return Ok(None);
                    };
                    mask |= 1 << i;
                    vals[i] = Some(p);
                }
                let elems = vals
                    .into_iter()
                    .map(|x| x.map_or_else(|| r.zero(u), Ok))
                    .collect::<BuildResult<Vec<_>>>()?;
                Some(StagedVal::tuple(vec![
                    StagedVal::u64(mask),
                    StagedVal::array(r.ty(u), elems)?,
                ]))
            }
            _ => None,
        })
    }
}

/// A function value's graph, a sequence's and a record's included
pub fn graph(v: &CanonValue, u: &Universes) -> Option<Vec<(CanonValue, CanonValue)>> {
    match v.node() {
        Node::Fun(kv) => Some(kv.to_vec()),
        Node::Seq(xs) => {
            // a sequence is the function on 1..n, whose keys the function keys must name
            let ints = u.keys(Keys::Scalar(Kind::Int));
            xs.iter()
                .enumerate()
                .map(|(i, x)| {
                    let key = ints
                        .iter()
                        .find(|k| matches!(k.node(), Node::Int(j) if j as usize == i + 1))?;
                    Some((key.clone(), x.clone()))
                })
                .collect()
        }
        Node::Rec(fs) => {
            let strs = u.values(Kind::Str);
            fs.iter()
                .map(|(n, x)| {
                    let key = strs
                        .iter()
                        .find(|k| matches!(k.node(), Node::Str(s) if s.as_str() == n.as_str()))?;
                    Some((key.clone(), x.clone()))
                })
                .collect()
        }
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) | Node::Set(_) => None,
    }
}

fn unsupported(why: String) -> DeclineReason {
    DeclineReason::UnsupportedFeature { why }
}
