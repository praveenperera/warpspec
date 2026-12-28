//! Register forms shared by state, operations and trace visitors
//!
//! A bounded set holds its count and ordered members, not positions in a global
//! integer universe. Only small closed scalar domains can use a mask. Temporary
//! capacity comes from the producers and operands, independently of packed room

#![deny(clippy::wildcard_enum_match_arm)]

use std::cmp::Ordering;
use std::collections::{BTreeSet, HashMap, HashSet};

use warpspec_lir::budget::NodeBudget;
use warpspec_lir::build::{BuildError, BuildResult, StagedVal};
use warpspec_lir::ir::{ConstVal, Int, Ty};
use warpspec_value::canon::{CanonValue, Node, Tree};

use super::compare::Compared;
use super::mask::{Universe, UniverseId, words};
use crate::pipeline::analysis::MAX_SET_BITS;
use crate::pipeline::core_ir::{
    Action, Block, Collect, CoreBinOp, CoreExpr, CoreProgram, CoreUnOp, CoreVal, Def, Domain,
    Effect, End, FoldPlan, FoldSource, Generated, IterPlan, Judge, SetSource, Sort, Stmt, TempId,
};
use crate::pipeline::specialize::{Registers, sorts};
use crate::pipeline::symmetry::Group;
use crate::pipeline::types::{DeclineReason, LayoutPlan, VarRepr};

/// The most keys a represented function may have, or atoms a one-word set: one mask word
pub const MAX_UNIVERSE: usize = 64;

fn check_universe(len: usize) -> Result<(), DeclineReason> {
    if len <= MAX_UNIVERSE {
        Ok(())
    } else {
        Err(unsupported(format!(
            "a function over more than {MAX_UNIVERSE} values of one kind"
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
    Symbol,
}

impl Kind {
    /// The kind of a scalar sort
    pub fn of(sort: &Sort) -> Option<Kind> {
        match sort {
            Sort::Bool => Some(Kind::Bool),
            Sort::Int => Some(Kind::Int),
            Sort::Str => Some(Kind::Str),
            Sort::Model => Some(Kind::Model),
            Sort::Symbol
            | Sort::Bottom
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
    symbols: Vec<CanonValue>,
    compounds: Vec<Compounds>,
    /// The universes sets are held as bits over, each after those its members' forms name
    listed: Vec<Universe>,
    /// The longest sequence the layout or the model names; a longer one computed at run time
    /// stops the search with an encoding error
    pub seq_cap: u32,
    /// The forms compared by functions of their own
    pub(super) compared: Compared,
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
        names: &[String],
        compound: CompoundKeys,
        symmetry: Option<&Group>,
        registers: &Registers,
    ) -> Result<Self, DeclineReason> {
        let mut seen: Vec<CanonValue> = Vec::new();
        // a permutation may move a value the layout holds to one the model never names
        seen.extend(symmetry.into_iter().flat_map(Group::atoms).cloned());
        let mut fields = std::collections::BTreeSet::new();
        let mut cap = registers.joined;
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
        let mut constants = Vec::new();
        visit_program(program, &mut |seen_now| match seen_now {
            Seen::Val(v, keyish) => {
                if let CoreVal::Static(c) = v {
                    let sort = sorts::of_value(c);
                    if !variant_names(&sort).is_empty() {
                        static_sorts.push(sort.clone());
                    }
                    constant_functions.push(sort);
                    constants.push(c.clone());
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
            Seen::Coerce(v, target) => rooms.flow(&sorts::of(v), target),
            Seen::Let(_, sort, expr) => match expr {
                CoreExpr::Val(v) | CoreExpr::Convert { value: v, .. } => {
                    rooms.flow(&sorts::of(v), sort);
                }
                CoreExpr::Select {
                    then_val, else_val, ..
                } => {
                    rooms.flow(&sorts::of(then_val), sort);
                    rooms.flow(&sorts::of(else_val), sort);
                }
                CoreExpr::First(v) => rooms.reserve(&sorts::of(v), 1),
                CoreExpr::Set(s) => match &s.source {
                    SetSource::Power(v) => rooms.reserve(&sorts::of(v), 1),
                    SetSource::Flatten(v) => {
                        let elem = sorts::elem(&sorts::of(v));
                        rooms.reserve(&elem, 1);
                        rooms.flow(&elem, sort);
                    }
                    SetSource::Combine(_, x, y) => {
                        rooms.flow(&sorts::of(x), sort);
                        rooms.flow(&sorts::of(y), sort);
                    }
                    SetSource::Listed(xs) => {
                        if let Sort::Set(elem) = sort {
                            for x in xs {
                                rooms.flow(&sorts::of(x), elem);
                            }
                        }
                    }
                    SetSource::Comprehension { kind, plan, .. } => {
                        if let Sort::Set(elem) = sort
                            && *kind == Collect::Filter
                            && let [b] = plan.bounds.as_slice()
                            && let Domain::Set(s) = &b.domain
                        {
                            rooms.flow(&sorts::elem(&sorts::of(s)), elem);
                        }
                    }
                },
                CoreExpr::MakeSeq(vs) => {
                    cap = cap.max(u32::try_from(vs.len()).unwrap_or(u32::MAX));
                    if let Sort::Tuple(ts) = sort {
                        vs.iter()
                            .zip(ts)
                            .for_each(|(v, t)| rooms.flow(&sorts::of(v), t));
                    } else if let Sort::Seq(elem) = sort {
                        vs.iter().for_each(|v| rooms.flow(&sorts::of(v), elem));
                    }
                }
                CoreExpr::MakeRecord(fs) => {
                    if let Sort::Record(gs) = sort {
                        for (n, v) in fs {
                            if let Some(t) = gs.get(n) {
                                rooms.flow(&sorts::of(v), t);
                            }
                        }
                    }
                }
                CoreExpr::Except { base, key, value } => {
                    rooms.flow(&sorts::of(base), sort);
                    if let Sort::Function { range, .. } | Sort::Seq(range) = sort {
                        rooms.flow(&sorts::of(value), range);
                    } else if let Sort::Record(gs) = sort
                        && let CoreVal::Static(k) = key
                        && let Node::Str(n) = k.node()
                        && let Some(t) = gs.get(n.as_str())
                    {
                        rooms.flow(&sorts::of(value), t);
                    }
                }
                CoreExpr::Insert { base, value, .. } => {
                    rooms.flow(&sorts::of(base), sort);
                    if let Sort::Function { range, .. } = sort {
                        rooms.flow(&sorts::of(value), range);
                    }
                }
                CoreExpr::Binary(CoreBinOp::Append, x, y) => {
                    rooms.flow(&sorts::of(x), sort);
                    if let Sort::Seq(elem) = sort {
                        rooms.flow(&sorts::of(y), elem);
                    }
                }
                CoreExpr::Binary(CoreBinOp::Concat, x, y) => {
                    rooms.flow(&sorts::of(x), sort);
                    rooms.flow(&sorts::of(y), sort);
                }
                CoreExpr::Unary(CoreUnOp::Domain, CoreVal::Dynamic(_, Sort::Seq(_))) => {
                    seq_domains = true;
                }
                CoreExpr::ReadVar(_)
                | CoreExpr::ReadPrime(_)
                | CoreExpr::Unary(..)
                | CoreExpr::Binary(..)
                | CoreExpr::Arena { .. } => {}
            },
            Seen::State(..) => {}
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
        let needs_arena = layout
            .schema
            .vars
            .iter()
            .any(|v| sorts::has_dynamic(&v.sort))
            || layout.schema.uses_intern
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
            compared: Compared::default(),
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
            symbols: Vec::new(),
            compounds: Vec::new(),
            listed: Vec::new(),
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
        if layout
            .schema
            .vars
            .iter()
            .any(|v| sorts::contains(&v.sort, &Sort::Symbol))
        {
            // the register conversion keeps model ranks and offsets string ranks
            let symbols: Vec<_> = u.models.iter().chain(&u.strs).cloned().collect();
            if canonical(symbols.clone(), tree)? != symbols {
                return Err(unsupported("mixed symbols without a common order".into()));
            }
            index(symbols.len()).map_err(|_| unsupported("too many scalar symbols".into()))?;
            u.symbols = symbols;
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
                | Sort::Symbol
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Record(_)
                | Sort::Dynamic => {}
            }
        }
        if u.seq_cap > 0 {
            u.rooms.reserve(&Sort::Set(Box::new(Sort::Int)), u.seq_cap);
        }
        u.rooms.propagate();
        // set membership tables do not require compound function keys
        constants.append(&mut fun_keys);
        u.list_sets(layout, constants, registers.set_integers.as_ref(), tree)?;
        Ok(u)
    }

    /// Lists the members of every sort some stored set of `layout` holds as bits: those the
    /// layout gives it, and every value of the sort among `constants` or inside them
    fn list_sets(
        &mut self,
        layout: &LayoutPlan,
        constants: Vec<CanonValue>,
        integers: Option<&BTreeSet<i32>>,
        tree: &Tree,
    ) -> Result<(), DeclineReason> {
        let mut stored: Vec<(Sort, Vec<CanonValue>)> = Vec::new();
        layout.for_each_stored_bitset(&mut |elem, universe| {
            let atoms = Kind::of(elem).map(|k| k != Kind::Int && self.values(k).len() > 64);
            if !atoms.unwrap_or(true) || sorts::has_dynamic(elem) {
                return;
            }
            match stored.iter_mut().find(|(s, _)| s == elem) {
                Some((_, held)) => held.extend_from_slice(universe),
                None => stored.push((elem.clone(), universe.to_vec())),
            }
        });
        // sets of integers are lists unless every integer any of them may hold is known
        let listed_ints = layout.lists_integers();
        if let Some(ints) = integers.filter(|_| !listed_ints && layout.view.is_none()) {
            let ints = ints.iter().map(|i| tree.int(*i));
            let ints: Vec<_> = ints.chain(self.ints.iter().cloned()).collect();
            stored.push((Sort::Int, ints));
        }
        if stored.is_empty() {
            return Ok(());
        }
        // a member's own sets are held over a universe of its form, so that one comes first
        stored.sort_by_key(|(s, _)| depth(s));
        let mut parts = Vec::new();
        if stored.iter().any(|(s, _)| Kind::of(s).is_none()) {
            constants.iter().for_each(|c| nested(c, &mut parts));
        }
        parts.sort_by_cached_key(|v| format!("{v:?}"));
        parts.dedup();
        let parts: Vec<_> = parts.into_iter().map(|v| (sorts::of_value(v), v)).collect();
        for (sort, mut values) in stored {
            match Kind::of(&sort) {
                Some(Kind::Int) => {}
                Some(k) => values = self.values(k).to_vec(),
                None => values.extend(
                    (parts.iter())
                        .filter(|(s, _)| sorts::join(&sort, s) == sort)
                        .map(|(_, v)| (*v).clone()),
                ),
            }
            let values = canonical(values, tree)?;
            if values.is_empty() || values.len() > MAX_SET_BITS {
                continue;
            }
            let rep = Rep::of(&sort, self)?;
            let id = UniverseId(u32::try_from(self.listed.len()).unwrap_or(u32::MAX));
            let universe = Universe::new(id, sort, rep, values, self)
                .map_err(|e| unsupported(format!("a listed universe: {e}")))?;
            self.listed.extend(universe);
        }
        Ok(())
    }

    /// The universe `id` names
    pub fn universe(&self, id: UniverseId) -> &Universe {
        &self.listed[id.0 as usize]
    }

    /// Adds the tables of every listed universe to the module that reads them, and the handles
    /// of every atom and key where the module has an arena
    pub fn declare(&self, out: &mut warpspec_lir::build::ModuleBuilder) -> BuildResult<()> {
        self.listed.iter().try_for_each(|u| u.declare(out))?;
        let Some(seed) = &self.seed else {
            return Ok(());
        };
        seed.borrow().declare_enums(out)?;
        let scalars =
            [Kind::Bool, Kind::Int, Kind::Str, Kind::Model, Kind::Symbol].map(Keys::Scalar);
        for keys in (scalars.into_iter()).chain((0..self.compounds.len()).map(Keys::Compound)) {
            let Some(name) = self.handles(keys) else {
                continue;
            };
            let values = self.keys(keys);
            let ty = Ty::Array(Box::new(Ty::Int(Int::U32)), values.len() as u64);
            let handles = (values.iter())
                .map(|v| Ok(ConstVal::Int(self.handle(v)?.into())))
                .collect::<BuildResult<_>>()?;
            out.add_const(name, ty, ConstVal::Array(handles))?;
        }
        Ok(())
    }

    /// Whether this lowering has an arena and emits handle tables
    pub(super) fn has_arena(&self) -> bool {
        self.seed.is_some()
    }

    /// The table of the handles of the keys `keys`, or `None` where no arena or keys exist
    pub(super) fn handles(&self, keys: Keys) -> Option<String> {
        if self.seed.is_none() || self.keys(keys).is_empty() {
            return None;
        }
        Some(match keys {
            Keys::Scalar(k) => format!("whole_{k:?}").to_lowercase(),
            Keys::Compound(i) => format!("whole_{i}"),
        })
    }

    /// The id the arena knows the record field `name` by
    pub(super) fn field(&self, name: &str) -> BuildResult<u32> {
        self.seeded(|seed| seed.field(name))
    }

    /// Every member of every listed universe
    pub fn listed_values(&self) -> impl Iterator<Item = &CanonValue> {
        self.listed.iter().flat_map(Universe::values)
    }

    pub(super) fn handle(&self, value: &CanonValue) -> BuildResult<u32> {
        self.seeded(|seed| seed.value(value))
    }

    fn seeded(
        &self,
        id: impl FnOnce(&mut super::arena::Seed) -> warpspec_intern::Rt<u32>,
    ) -> BuildResult<u32> {
        let seed = (self.seed.as_ref())
            .ok_or_else(|| BuildError::InvalidLayout("handle without arena".into()))?;
        id(&mut seed.borrow_mut()).map_err(|e| BuildError::InvalidLayout(e.to_string()))
    }

    fn values_mut(&mut self, k: Kind) -> &mut Vec<CanonValue> {
        match k {
            Kind::Bool => &mut self.bools,
            Kind::Int => &mut self.ints,
            Kind::Str => &mut self.strs,
            Kind::Model => &mut self.models,
            Kind::Symbol => &mut self.symbols,
        }
    }

    /// The universe of kind `k`
    pub fn values(&self, k: Kind) -> &[CanonValue] {
        match k {
            Kind::Bool => &self.bools,
            Kind::Int => &self.ints,
            Kind::Str => &self.strs,
            Kind::Model => &self.models,
            Kind::Symbol => &self.symbols,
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
            Keys::Scalar(k @ (Kind::Bool | Kind::Str | Kind::Model | Kind::Symbol)) => {
                self.values(k)
            }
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
            Keys::Scalar(Kind::Str | Kind::Model) if *key == Sort::Symbol => true,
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
        Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Dynamic => {}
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

/// Every value inside the constant `v`, itself included
fn nested<'v>(v: &'v CanonValue, out: &mut Vec<&'v CanonValue>) {
    out.push(v);
    match v.node() {
        Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => {}
        Node::Set(xs) | Node::Seq(xs) => xs.iter().for_each(|x| nested(x, out)),
        Node::Rec(fs) => fs.iter().for_each(|(_, x)| nested(x, out)),
        Node::Fun(kv) => kv.iter().for_each(|(k, x)| {
            nested(k, out);
            nested(x, out);
        }),
    }
}

/// How many sorts nest in `sort`
fn depth(sort: &Sort) -> usize {
    let below = match sort {
        Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Dynamic => {
            return 0;
        }
        Sort::Set(e) | Sort::Seq(e) => depth(e),
        Sort::Tuple(xs) => xs.iter().map(depth).max().unwrap_or(0),
        Sort::Record(fs) => fs.values().map(depth).max().unwrap_or(0),
        Sort::Variants(rows) => (rows.iter())
            .flat_map(|fs| fs.values().map(depth))
            .max()
            .unwrap_or(0),
        Sort::Function { dom, range } => depth(dom).max(depth(range)),
    };
    below + 1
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

/// The most members a register set listing them holds, by sort. All values of one sort share
/// a register form, including conditional arms and converted set-combine operands
#[derive(Default)]
struct SetRooms {
    caps: Vec<(Sort, u32)>,
    flows: Vec<(Sort, Sort)>,
}

impl SetRooms {
    fn get(&self, sort: &Sort) -> u32 {
        (self.caps.iter())
            .find(|(s, _)| s == sort)
            .map_or(0, |(_, n)| *n)
    }

    fn reserve(&mut self, sort: &Sort, cap: u32) {
        match self.caps.iter_mut().find(|(s, _)| s == sort) {
            Some((_, n)) => *n = (*n).max(cap),
            None => self.caps.push((sort.clone(), cap)),
        }
    }

    /// Records that a value of sort `from` is coerced into sort `to`, so any set sort inside
    /// `to` must reserve at least as much room as the corresponding set sort inside `from`
    fn flow(&mut self, from: &Sort, to: &Sort) {
        if from == to || matches!(from, Sort::Bottom) || matches!(to, Sort::Dynamic) {
            return;
        }
        match (from, to) {
            (Sort::Set(fe), Sort::Set(te)) => {
                let edge = (from.clone(), to.clone());
                if !self.flows.contains(&edge) {
                    self.flows.push(edge);
                }
                self.flow(fe, te);
            }
            (Sort::Seq(fe), Sort::Seq(te)) => self.flow(fe, te),
            (Sort::Tuple(xs), Sort::Tuple(ys)) if xs.len() == ys.len() => {
                xs.iter().zip(ys).for_each(|(x, y)| self.flow(x, y));
            }
            (Sort::Tuple(xs), Sort::Seq(te)) => {
                xs.iter().for_each(|x| self.flow(x, te));
            }
            (Sort::Seq(fe), Sort::Tuple(ys)) => {
                ys.iter().for_each(|y| self.flow(fe, y));
            }
            (Sort::Record(fs), Sort::Record(gs))
                if fs.len() == gs.len() && fs.keys().eq(gs.keys()) =>
            {
                fs.values()
                    .zip(gs.values())
                    .for_each(|(x, y)| self.flow(x, y));
            }
            (Sort::Record(fs), Sort::Variants(rows)) => {
                if let Some(gs) = rows
                    .iter()
                    .find(|gs| gs.len() == fs.len() && gs.keys().eq(fs.keys()))
                {
                    fs.values()
                        .zip(gs.values())
                        .for_each(|(x, y)| self.flow(x, y));
                }
            }
            (Sort::Variants(frows), Sort::Variants(trows)) => {
                for fs in frows {
                    if let Some(gs) = trows
                        .iter()
                        .find(|gs| gs.len() == fs.len() && gs.keys().eq(fs.keys()))
                    {
                        fs.values()
                            .zip(gs.values())
                            .for_each(|(x, y)| self.flow(x, y));
                    }
                }
            }
            (Sort::Tuple(xs), Sort::Function { range, .. }) => {
                xs.iter().for_each(|x| self.flow(x, range));
            }
            (Sort::Record(fs), Sort::Function { range, .. }) => {
                fs.values().for_each(|x| self.flow(x, range));
            }
            (Sort::Function { range: fr, .. }, Sort::Function { range: tr, .. }) => {
                self.flow(fr, tr);
            }
            _ => {}
        }
    }

    /// Propagates capacities along every recorded coercion edge to a fixpoint
    fn propagate(&mut self) {
        let flows = self.flows.clone();
        loop {
            let mut changed = false;
            for (from, to) in &flows {
                let cap = self.get(from);
                if cap > self.get(to) {
                    self.reserve(to, cap);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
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
        Sort::Bottom
        | Sort::Int
        | Sort::Bool
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Dynamic => Vec::new(),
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
    /// The temporary a node is bound to, its sort and the node
    Let(TempId, &'a Sort, &'a CoreExpr),
    /// The value a successor gives a variable, which [`Seen::Val`] also visits
    State(usize, &'a CoreVal),
    Producer(&'a Sort, u32),
    /// A value coerced into a target sort (e.g., an `If` arm or `Fold` accumulator)
    Coerce(&'a CoreVal, &'a Sort),
    /// A constant key put into a function
    Key(&'a CanonValue),
    Val(&'a CoreVal, bool),
}

/// Calls `f` on every bound expression and every operand a run evaluates, with whether an
/// operand stands where a set member or function key does. Init's states are packed as the
/// module is built, so no register holds a value of its walk
pub fn visit_program(p: &CoreProgram, f: &mut impl FnMut(Seen<'_>)) {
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

/// Widest common register form of `ra` and `rb` so neither operand narrows. `allow_handle` is
/// true only when both operands are dynamic, so a static mixed-type constant does not promote
/// to `Rep::Handle` without an arena
pub(super) fn meet_rep(ra: Rep, rb: Rep, allow_handle: bool) -> Rep {
    if ra == rb {
        return ra;
    }
    match (ra, rb) {
        (Rep::Atom(Kind::Symbol), Rep::Atom(_)) | (Rep::Atom(_), Rep::Atom(Kind::Symbol)) => {
            Rep::Atom(Kind::Symbol)
        }
        (Rep::Handle, _) => Rep::Handle,
        (_, Rep::Handle) if allow_handle => Rep::Handle,
        // `Sort::Bottom` elements of empty sets and sequences pad as `Rep::Bool`, so a
        // non-Bool sibling supplies the real element form
        (Rep::Bool, other) if !matches!(other, Rep::Handle) => other,
        (Rep::Record(_), rb @ Rep::Variants(_)) | (rb @ Rep::Variants(_), Rep::Record(_)) => rb,
        (Rep::Members(..), rb @ Rep::Mask(_)) | (rb @ Rep::Mask(_), Rep::Members(..)) => rb,
        (Rep::Tuple(ts), Rep::Seq(e, cap)) | (Rep::Seq(e, cap), Rep::Tuple(ts)) => {
            let cap = cap.max(u32::try_from(ts.len()).unwrap_or(u32::MAX));
            let elem = ts
                .into_iter()
                .fold(*e, |acc, r| meet_rep(acc, r, allow_handle));
            Rep::Seq(Box::new(elem), cap)
        }
        (Rep::Seq(ae, ac), Rep::Seq(be, bc)) => {
            Rep::Seq(Box::new(meet_rep(*ae, *be, allow_handle)), ac.max(bc))
        }
        (Rep::Members(ae, ac), Rep::Members(be, bc)) => {
            Rep::Members(Box::new(meet_rep(*ae, *be, allow_handle)), ac.max(bc))
        }
        (Rep::Tuple(xs), Rep::Tuple(ys)) if xs.len() == ys.len() => Rep::Tuple(
            xs.into_iter()
                .zip(ys)
                .map(|(x, y)| meet_rep(x, y, allow_handle))
                .collect(),
        ),
        (Rep::Record(xs), Rep::Record(ys))
            if xs.len() == ys.len() && xs.iter().zip(&ys).all(|((a, _), (b, _))| a == b) =>
        {
            Rep::Record(
                xs.into_iter()
                    .zip(ys)
                    .map(|((n, x), (_, y))| (n, meet_rep(x, y, allow_handle)))
                    .collect(),
            )
        }
        (ra, _) => ra,
    }
}

/// The temporaries of `p` read only as the set of a membership test
pub fn tested_sets(p: &CoreProgram) -> HashSet<TempId> {
    let mut tests: HashMap<TempId, usize> = HashMap::new();
    let mut reads: HashMap<TempId, usize> = HashMap::new();
    visit_program(p, &mut |seen| match seen {
        Seen::Let(_, _, CoreExpr::Binary(CoreBinOp::In, _, CoreVal::Dynamic(set, _))) => {
            *tests.entry(*set).or_default() += 1;
        }
        Seen::Val(CoreVal::Dynamic(t, _), _) => *reads.entry(*t).or_default() += 1,
        Seen::Let(..)
        | Seen::State(..)
        | Seen::Producer(..)
        | Seen::Coerce(..)
        | Seen::Key(_)
        | Seen::Val(CoreVal::Static(_), _) => {}
    });
    // a test's set is one of the operands read
    tests.retain(|t, n| reads.get(t) == Some(n));
    tests.into_keys().collect()
}

fn visit_plan(plan: &IterPlan, f: &mut impl FnMut(Seen<'_>)) {
    (plan.bounds.iter().flat_map(|b| b.domain.operands())).for_each(|v| f(Seen::Val(v, false)));
}

fn visit_action(a: &Action, f: &mut impl FnMut(Seen<'_>)) {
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
            for (i, v) in state.iter().enumerate() {
                f(Seen::Val(v, false));
                f(Seen::State(i, v));
            }
            visit_judge(judge, f);
        }
    }
}

fn visit_judge(j: &Judge, f: &mut impl FnMut(Seen<'_>)) {
    match j {
        Judge::Constraint { check, .. } => visit_judge(check, f),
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

fn visit_block(b: &Block, f: &mut impl FnMut(Seen<'_>)) {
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

fn visit_yields(b: &Block, target: &Sort, f: &mut impl FnMut(Seen<'_>)) {
    match &b.end {
        End::Yield(v) => f(Seen::Coerce(v, target)),
        End::Raise(_) => {}
        End::If { then, els, .. } => {
            visit_yields(then, target, f);
            visit_yields(els, target, f);
        }
    }
}

fn visit_stmts(stmts: &[Stmt], f: &mut impl FnMut(Seen<'_>)) {
    for s in stmts {
        match s {
            Stmt::Let { dst, sort, def } => match def {
                Def::Expr(expr) => {
                    f(Seen::Let(*dst, sort, expr));
                    if let CoreExpr::Set(set) = expr {
                        f(Seen::Producer(sort, set.capacity));
                        if let Sort::Set(elem) = sort
                            && let SetSource::Comprehension {
                                kind: Collect::Map,
                                body,
                                ..
                            } = &set.source
                        {
                            visit_yields(body, elem, f);
                        }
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
                cond,
                sort,
                then,
                els,
                ..
            } => {
                f(Seen::Val(cond, false));
                visit_yields(then, sort, f);
                visit_yields(els, sort, f);
                visit_block(then, f);
                visit_block(els, f);
            }
            Stmt::Fold { plan, body, .. } => {
                match plan {
                    FoldPlan::Quantifier { plan, .. } => visit_plan(plan, f),
                    FoldPlan::Value {
                        seed, sort, source, ..
                    } => {
                        f(Seen::Val(seed, false));
                        f(Seen::Coerce(seed, sort));
                        visit_yields(body, sort, f);
                        match source {
                            FoldSource::Members(plan) => visit_plan(plan, f),
                            FoldSource::Copies { count, .. } => f(Seen::Val(count, false)),
                        }
                    }
                }
                visit_block(body, f);
            }
            Stmt::Witness { search, .. } => visit_action(&search.body, f),
        }
    }
}

fn visit_expr(e: &CoreExpr, f: &mut impl FnMut(Seen<'_>)) {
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
        CoreExpr::Convert { value, .. } => f(Seen::Val(value, false)),
        CoreExpr::Arena { args, .. } => args.iter().for_each(|v| f(Seen::Val(v, false))),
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
    /// The words of a mask over a listed universe
    Mask(UniverseId),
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

/// A set's form and what its members are
#[derive(Clone, Copy)]
pub enum SetRep<'r> {
    Bits(Kind),
    Mask(UniverseId),
    Members(&'r Rep),
}

impl Rep {
    /// The form of a set, none for any other value
    pub fn as_set(&self) -> Option<SetRep<'_>> {
        match self {
            Rep::Set(k) => Some(SetRep::Bits(*k)),
            Rep::Mask(id) => Some(SetRep::Mask(*id)),
            Rep::Members(e, _) => Some(SetRep::Members(e)),
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Tuple(_)
            | Rep::Record(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Seq(..) => None,
        }
    }

    /// The representation of sort `sort`, or why it has none
    pub fn of(sort: &Sort, u: &Universes) -> Result<Rep, DeclineReason> {
        // preflight the full array product before constructing padding or unrolling equality
        Self::shape(sort, u, 1, &mut NodeBudget::default())
    }

    /// The form of the parts of a collection. One whose parts have no sort holds none, so any
    /// form pads it
    fn part(
        sort: &Sort,
        u: &Universes,
        copies: u64,
        width: &mut NodeBudget,
    ) -> Result<Rep, DeclineReason> {
        if *sort == Sort::Bottom {
            width.charge(copies)?;
            Ok(Rep::Bool)
        } else {
            Self::shape(sort, u, copies, width)
        }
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
            Sort::Symbol => Rep::Atom(Kind::Symbol),
            Sort::Set(e) => {
                let mut cap = u.rooms.get(sort);
                match Kind::of(e) {
                    Some(Kind::Int) => cap = cap.max(u.seq_cap),
                    Some(k) if u.values(k).len() <= MAX_UNIVERSE => return Ok(Rep::Set(k)),
                    Some(_) | None => {}
                }
                if let Some(at) = u.listed.iter().position(|x| x.sort() == &**e) {
                    let n = words(u.listed[at].len()) as u64;
                    width.charge(copies.saturating_mul(n))?;
                    return Ok(Rep::Mask(UniverseId(at as u32)));
                }
                if cap > 4096 {
                    return Err(unsupported(format!("a set temporary of {cap} members")));
                }
                let count = copies.saturating_mul(u64::from(cap.max(1)));
                Rep::Members(Box::new(Self::part(e, u, count, width)?), cap.max(1))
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
                    Box::new(Self::part(
                        range,
                        u,
                        copies.saturating_mul(u.keys(k).len() as u64),
                        width,
                    )?),
                )
            }
            Sort::Seq(e) => Rep::Seq(
                Box::new(Self::part(
                    e,
                    u,
                    copies.saturating_mul(u64::from(u.seq_cap)),
                    width,
                )?),
                u.seq_cap,
            ),
            Sort::Bottom => Rep::Bool,
            other @ Sort::Tuple(_) | other @ Sort::Record(_) => {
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
            Rep::Mask(id) => Ty::Array(
                Box::new(Ty::Int(Int::U64)),
                words(u.universe(*id).len()) as u64,
            ),
            Rep::Tuple(xs) => Ty::Tuple(xs.iter().map(|x| x.ty(u)).collect()),
            Rep::Variants(rows) => Ty::Tuple(
                std::iter::once(Ty::Int(Int::U32))
                    .chain(rows.iter().map(|r| r.ty(u)))
                    .collect(),
            ),
            Rep::Record(fs) => Ty::Tuple(fs.iter().map(|(_, x)| x.ty(u)).collect()),
            Rep::Fun(k, r) => Ty::Tuple(vec![
                Ty::Int(Int::U64),
                Ty::Array(Box::new(r.ty(u)), (u.keys(*k).len() as u64).max(1)),
            ]),
            Rep::Members(e, cap) | Rep::Seq(e, cap) => Ty::Tuple(vec![
                Ty::Int(Int::U64),
                Ty::Array(Box::new(e.ty(u)), u64::from(*cap).max(1)),
            ]),
        }
    }

    /// Whether a test of a function of this form for a key needs no list of its keys
    pub(super) fn tests_keys(&self) -> bool {
        match self {
            Rep::Fun(Keys::Scalar(_), _) | Rep::Seq(..) | Rep::Variants(_) => true,
            Rep::Fun(Keys::Compound(_), _)
            | Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Set(_)
            | Rep::Mask(_)
            | Rep::Members(..)
            | Rep::Tuple(_)
            | Rep::Record(_) => false,
        }
    }

    /// The zero value, which every absent function entry holds
    pub fn zero(&self, u: &Universes) -> BuildResult<StagedVal> {
        Ok(match self {
            Rep::Bool => StagedVal::bool(false),
            Rep::Int => StagedVal::i64(0),
            Rep::Handle | Rep::Atom(_) => StagedVal::u32(0),
            Rep::Set(_) => StagedVal::u64(0),
            Rep::Mask(id) => {
                StagedVal::fill(StagedVal::u64(0), words(u.universe(*id).len()) as u64)
            }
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
                StagedVal::fill(r.zero(u)?, (u.keys(*k).len() as u64).max(1)),
            ]),
            Rep::Members(e, cap) | Rep::Seq(e, cap) => StagedVal::tuple(vec![
                StagedVal::u64(0),
                StagedVal::fill(e.zero(u)?, u64::from(*cap).max(1)),
            ]),
        })
    }

    /// A sequence of the register values `elems`, padded with the element form's zero
    pub fn seq(e: &Rep, cap: u32, elems: Vec<StagedVal>, u: &Universes) -> BuildResult<StagedVal> {
        let n = elems.len() as u64;
        let mut all = elems;
        while (all.len() as u64) < u64::from(cap).max(1) {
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

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_value::canon::{NameTable, Tree};

    fn empty_universes(seeded: bool) -> Universes {
        let tree = Tree::new(NameTable::new([]));
        Universes {
            compared: Compared::default(),
            seed: seeded.then(|| std::cell::RefCell::new(super::super::arena::Seed::new(&[]))),
            bools: vec![tree.bool(false), tree.bool(true)],
            ints: Vec::new(),
            int_keys: Vec::new(),
            strs: Vec::new(),
            models: Vec::new(),
            symbols: Vec::new(),
            compounds: vec![Compounds {
                sort: Sort::Tuple(vec![Sort::Int]),
                keys: Vec::new(),
            }],
            listed: Vec::new(),
            rooms: SetRooms::default(),
            seq_cap: 0,
        }
    }

    #[test]
    fn handles_returns_none_without_arena_or_for_empty_key_tables() {
        let no_arena = empty_universes(false);
        assert!(!no_arena.has_arena());
        assert_eq!(no_arena.handles(Keys::Scalar(Kind::Bool)), None);
        assert_eq!(no_arena.handles(Keys::Compound(0)), None);

        let seeded = empty_universes(true);
        assert!(seeded.has_arena());
        assert_eq!(
            seeded.handles(Keys::Scalar(Kind::Bool)).as_deref(),
            Some("whole_bool")
        );
        assert_eq!(seeded.handles(Keys::Scalar(Kind::Str)), None);
        assert_eq!(seeded.handles(Keys::Compound(0)), None);
    }

    #[test]
    fn set_rooms_propagates_across_converted_target_sorts() {
        use std::collections::BTreeMap;

        let rec_a = BTreeMap::from([("a".to_owned(), Sort::Int)]);
        let rec_b = BTreeMap::from([("b".to_owned(), Sort::Int)]);
        let set_a = Sort::Set(Box::new(Sort::Record(rec_a.clone())));
        let set_b = Sort::Set(Box::new(Sort::Record(rec_b.clone())));
        let set_variants = Sort::Set(Box::new(Sort::Variants(vec![rec_a, rec_b])));
        let set_pair = Sort::Set(Box::new(Sort::Tuple(vec![Sort::Int, Sort::Int])));
        let set_seq = Sort::Set(Box::new(Sort::Seq(Box::new(Sort::Int))));
        let set_dyn = Sort::Set(Box::new(Sort::Dynamic));
        let unrelated = Sort::Set(Box::new(Sort::Str));

        let mut rooms = SetRooms::default();
        rooms.reserve(&set_a, 5);
        rooms.reserve(&set_b, 2);
        rooms.reserve(&set_pair, 7);

        // direct IF / set-combine conversion from record set to variant-record set
        rooms.flow(&set_a, &set_variants);
        rooms.flow(&set_b, &set_variants);
        // chained conversion from tuple set -> seq set -> dynamic set
        rooms.flow(&set_pair, &set_seq);
        rooms.flow(&set_seq, &set_dyn);
        // nested conversion inside a tuple
        let nested_src = Sort::Tuple(vec![set_a.clone(), Sort::Int]);
        let nested_dst = Sort::Tuple(vec![set_dyn.clone(), Sort::Int]);
        rooms.flow(&nested_src, &nested_dst);

        rooms.propagate();

        assert_eq!(rooms.get(&set_variants), 5);
        assert_eq!(rooms.get(&set_seq), 7);
        assert_eq!(rooms.get(&set_dyn), 7);
        assert_eq!(rooms.get(&unrelated), 0);
    }
}
