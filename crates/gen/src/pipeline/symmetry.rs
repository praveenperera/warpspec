//! The cfg's SYMMETRY as the compiler reads it: the group `warpspec-sema::symmetry` closed at
//! startup, and how each pass takes its images
//!
//! [`Group::parse`] checks the one thing a compiled state needs beside it, that each member keeps
//! the TLC types of the model values. The analysis closes the covers it gives the layout over
//! the group's images, [`Group::canon_mode`] asks whether the layout lets the factors be taken
//! one after another, and the lowering reads each member's images from the table
//! [`Group::table`] gives, so no pass restates which values move or where to

use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};

use warpspec_sema::startup::CompilerInput;
use warpspec_sema::symmetry::{FactorSupport, PermTable, SymmetryGroup};
use warpspec_value::canon::{CanonValue, Node, OpError, Tree};

use crate::pipeline::schema::StateSchema;
use crate::pipeline::types::{DeclineReason, VarRepr};

/// The most entries the image table of a compiled model holds where the whole group is walked,
/// past which the interpreter checks it
const MAX_TABLE: usize = 1 << 20;

/// The same where the factors are walked one after another, whose sum grows slower than their
/// product. Twelve sets of eight model values stay below it
const MAX_FACTOR_TABLE: usize = 1 << 22;

/// The permutations `canon` walks
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CanonMode {
    /// Every one of the group
    Whole,
    /// Those of each factor in turn, from the least image the factors before it left
    Factored {
        /// For each state variable, the one factor whose members move it, or none where more
        /// than one may or none does
        mover: Vec<Option<usize>>,
        /// The state variables whose layout may hold a value that relates two factors. A state
        /// that does is not taken by factors, and stops the check
        checked: Vec<usize>,
    },
}

impl CanonMode {
    /// Whether each kept state is judged, as the layout does not show that its factors may be
    /// taken apart
    pub fn judges(&self) -> bool {
        match self {
            Self::Whole => false,
            Self::Factored { checked, .. } => !checked.is_empty(),
        }
    }
}

/// A SYMMETRY's group of permutations of model values: at least one member moves some value, so
/// holding a group means TLC reduces by it
#[derive(Debug)]
pub struct Group {
    group: SymmetryGroup<CanonValue>,
    /// Every model value a member moves, each once, one factor's after another's
    atoms: Vec<CanonValue>,
    /// By the position of a model value in `atoms`, the factor that moves it
    factor: Vec<usize>,
    /// Where each factor's model values start in `atoms`
    starts: Vec<usize>,
    at: HashMap<CanonValue, usize>,
    whole: OnceCell<Option<PermTable<CanonValue>>>,
}

/// The members an image table has a row for
pub enum Walked<'a> {
    /// Every one of the whole group
    Whole,
    /// Those of some factors, one factor's after another's
    Factors(&'a [usize]),
}

/// A member of the whole group or of one factor
#[derive(Clone, Copy)]
struct Member<'a> {
    /// The position of the first model value it may move
    start: usize,
    /// For each model value from there on, the position from there it goes to
    images: &'a [u32],
}

/// Where each member of a walk sends the values of a universe
pub struct ImageTable {
    /// A row of `stride` entries for each member
    pub images: Vec<u32>,
    pub stride: usize,
    /// None where a row holds the position each value of the universe goes to. Otherwise, for
    /// each factor walked and then each value of the universe, the entry of a row of that factor's
    /// members that holds how far the value goes, modulo 2^32. The first entry is 0, for the
    /// values no member of the factor moves, so a row is no longer than what a factor moves
    pub slots: Option<Vec<u32>>,
}

fn unsupported(why: impl Into<String>) -> DeclineReason {
    DeclineReason::UnsupportedFeature { why: why.into() }
}

fn identity(why: String) -> DeclineReason {
    DeclineReason::IdentitySensitive {
        op: None,
        expr: None,
        why,
    }
}

fn unbuilt(e: OpError) -> DeclineReason {
    match e {
        OpError::Tlc(f) => identity(format!("a SYMMETRY image TLC does not build: {f}")),
        OpError::Decline(d) => unsupported(format!("a SYMMETRY image: {d}")),
        OpError::Stop(stop) => DeclineReason::ResourceLimit { expr: None, stop },
    }
}

impl Group {
    /// The group of `input`'s SYMMETRY, none where the cfg names none or its set resolves to no
    /// permutation besides the identity, under which TLC checks every state as it stands
    pub fn parse(input: &CompilerInput<'_>) -> Result<Option<Group>, DeclineReason> {
        let group = &input.symmetry;
        if group.is_empty() {
            return Ok(None);
        }
        let (mut atoms, mut factor, mut starts) = (Vec::new(), Vec::new(), Vec::new());
        for (f, table) in group.factors().iter().enumerate() {
            starts.push(atoms.len());
            atoms.extend(table.atoms().iter().cloned());
            factor.resize(atoms.len(), f);
            // TLC fails comparing model values of two types, which an orbit that mixes them
            // does. Members keep the types where those that generate them do
            for g in table.generators() {
                for (from, &to) in table.atoms().iter().zip(g) {
                    let image = &table.atoms()[to as usize];
                    let (Node::Model(a), Node::Model(b)) = (from.node(), image.node()) else {
                        return Err(unsupported(
                            "a SYMMETRY that permutes values other than model values",
                        ));
                    };
                    if a.model_type() != b.model_type() {
                        return Err(identity(format!(
                            "a SYMMETRY that maps {from} to {image}, a model value of another type"
                        )));
                    }
                }
            }
        }
        let at = atoms.iter().cloned().zip(0..).collect();
        Ok(Some(Group {
            group: group.clone(),
            atoms,
            factor,
            starts,
            at,
            whole: OnceCell::new(),
        }))
    }

    /// The model values a member moves
    pub fn atoms(&self) -> &[CanonValue] {
        &self.atoms
    }

    /// The members of the whole group besides the identity, in the order that numbers them in
    /// [`Self::table`] and in the interned-value arena, or none where the group is too large
    pub fn whole(&self) -> Option<&PermTable<CanonValue>> {
        self.whole.get_or_init(|| self.group.whole()).as_ref()
    }

    /// How many members [`Self::whole`] lists, without listing them
    pub fn whole_len(&self) -> Option<usize> {
        let order = self.group.order().as_usize();
        order.filter(|_| self.group.fits_whole()).map(|n| n - 1)
    }

    /// How many independent factors the group has
    pub fn factors(&self) -> usize {
        self.group.factors().len()
    }

    /// The model values a member of factor `f` moves
    pub fn factor_atoms(&self, f: usize) -> &[CanonValue] {
        self.group.factors()[f].atoms()
    }

    /// Whether the members of factor `f` are all the permutations of the model values they move
    pub fn is_symmetric(&self, f: usize) -> bool {
        let t = &self.group.factors()[f];
        let all = (1..=t.atoms().len()).try_fold(1usize, usize::checked_mul);
        all == Some(t.members().len() + 1)
    }

    /// The number of the first member of each of `factors` where the members of one follow
    /// another's, and then how many there are
    pub fn factor_bounds(&self, factors: &[usize]) -> Vec<u32> {
        let mut bounds = vec![0];
        for &f in factors {
            let members = self.group.factors()[f].members().len() as u32;
            bounds.push(bounds[bounds.len() - 1] + members);
        }
        bounds
    }

    /// For each model value of factor `f`, the positions in `values` of those that hold it, none
    /// where one holds two of them. Giving the values at one value's positions to the same
    /// places of another's exchanges the two. `f` has every permutation of its model values, and
    /// `values` holds every image of each of its own
    pub fn owned(
        &self,
        f: usize,
        values: &[CanonValue],
        tree: &Tree,
    ) -> Result<Option<Vec<Vec<usize>>>, DeclineReason> {
        let count = self.factor_atoms(f).len();
        let start = self.starts[f];
        let mut first = Vec::new();
        for (i, v) in values.iter().enumerate() {
            let mut held = HashSet::new();
            self.held(v, &mut |at| {
                if self.factor[at] == f {
                    held.insert(at - start);
                }
            });
            if held.len() > 1 {
                return Ok(None);
            }
            if held.contains(&0) {
                first.push(i);
            }
        }
        let at: HashMap<&CanonValue, usize> = values.iter().zip(0..).collect();
        let mut owned = Vec::with_capacity(count);
        for a in 0..count as u32 {
            let mut images: Vec<u32> = (0..count as u32).collect();
            images.swap(0, a as usize);
            let swap = Member {
                start,
                images: &images,
            };
            let mut positions = Vec::with_capacity(first.len());
            for &i in &first {
                match at.get(&self.image(swap, &values[i], tree)?) {
                    Some(&j) => positions.push(j),
                    None => return Ok(None),
                }
            }
            owned.push(positions);
        }
        Ok(Some(owned))
    }

    /// A bit for each factor that moves a model value in `v`, of a group of at most 64
    pub fn moved_by(&self, v: &CanonValue) -> u64 {
        let mut moved = 0;
        self.held(v, &mut |at| moved |= 1 << self.factor[at]);
        moved
    }

    /// Declines a state of `values` whose factors may not be taken one after another
    pub fn judge(&self, values: &[CanonValue]) -> Result<(), DeclineReason> {
        let factor = |atom: &CanonValue| self.at.get(atom).map(|&i| self.factor[i]);
        let of = |v: &CanonValue| FactorSupport::of(v, &factor);
        match FactorSupport::product(values.iter().map(of)).is_separable() {
            true => Ok(()),
            false => Err(unsupported(self.group.coupled().to_string())),
        }
    }

    /// Calls `f` with the position in `atoms` of each model value in `v` that a member moves
    fn held(&self, v: &CanonValue, f: &mut impl FnMut(usize)) {
        match v.node() {
            Node::Bool(_) | Node::Int(_) | Node::Str(_) => {}
            Node::Model(_) => {
                if let Some(&i) = self.at.get(v) {
                    f(i);
                }
            }
            Node::Set(xs) | Node::Seq(xs) => xs.iter().for_each(|x| self.held(x, f)),
            Node::Rec(fs) => fs.iter().for_each(|(_, x)| self.held(x, f)),
            Node::Fun(kv) => {
                for (k, x) in kv.iter() {
                    self.held(k, f);
                    self.held(x, f);
                }
            }
        }
    }

    /// The permutations `canon` walks over states of `schema`: each factor in turn where no
    /// value of the layout relates two of them, or else every member. Only the whole group's
    /// members permute a handle, which a state holds where `handles` is set
    pub fn canon_mode(
        &self,
        schema: &StateSchema,
        handles: bool,
    ) -> Result<CanonMode, DeclineReason> {
        if self.group.factors().len() < 2 {
            return Ok(CanonMode::Whole);
        }
        let vars: Vec<_> = schema.vars.iter().map(|v| self.support(&v.repr)).collect();
        let checked: Vec<usize> = (0..vars.len())
            .filter(|&i| !vars[i].is_separable())
            .collect();
        // a small group is walked whole for a state its factors may not be taken apart for
        let judged = !self.group.fits_whole() && self.factors() <= u64::BITS as usize;
        if !handles && (checked.is_empty() || judged) {
            let mover = |s: &FactorSupport| match *s {
                FactorSupport::Single(f) => Some(f),
                FactorSupport::None | FactorSupport::Separable | FactorSupport::Coupled => None,
            };
            Ok(CanonMode::Factored {
                mover: vars.iter().map(mover).collect(),
                checked,
            })
        } else if self.group.fits_whole() {
            Ok(CanonMode::Whole)
        } else if handles {
            Err(unsupported(format!(
                "a SYMMETRY whose group has {} permutations, too many for a state that holds a \
                 value of no packed form",
                self.group.order()
            )))
        } else {
            Err(unsupported(self.group.coupled().to_string()))
        }
    }

    /// How the images of the values `repr` holds depend on the factors
    pub fn support(&self, repr: &VarRepr) -> FactorSupport {
        let of = |v: &CanonValue| {
            FactorSupport::of(v, &|atom| self.at.get(atom).map(|&i| self.factor[i]))
        };
        let function = |keys: &[CanonValue], range: &VarRepr| {
            let range = self.support(range);
            FactorSupport::function(keys.iter().map(|k| (of(k), range)))
        };
        match repr {
            VarRepr::Bool | VarRepr::Int { .. } => FactorSupport::None,
            // a handle may be any value
            VarRepr::Interned => FactorSupport::Coupled,
            VarRepr::Enum { values, .. } => FactorSupport::product(values.iter().map(of)),
            VarRepr::BitSet { universe, .. } => FactorSupport::set(universe.iter().map(of)),
            VarRepr::SparseSet { elem, .. } => match &**elem {
                // each member is one of the values, whose supports may differ
                VarRepr::Enum { values, .. } => FactorSupport::set(values.iter().map(of)),
                elem => FactorSupport::set([self.support(elem)]),
            },
            VarRepr::Seq { elem, .. } => self.support(elem),
            VarRepr::Tuple(parts) => FactorSupport::product(parts.iter().map(|p| self.support(p))),
            VarRepr::Record(fields) => {
                FactorSupport::product(fields.iter().map(|(_, f)| self.support(f)))
            }
            VarRepr::Function { keys, range } => function(keys, range),
            VarRepr::Map { universe, range } => function(universe, range),
        }
    }

    /// Members that generate the group
    fn generators(&self) -> impl Iterator<Item = Member<'_>> {
        let factors = self.group.factors().iter().zip(&self.starts);
        factors.flat_map(|(t, &start)| t.generators().map(move |images| Member { start, images }))
    }

    /// Whether `v` holds a model value some member moves, of factor `f` where one is given
    pub fn touches(&self, v: &CanonValue, f: Option<usize>) -> bool {
        let in_any = |xs: &[CanonValue]| xs.iter().any(|x| self.touches(x, f));
        match v.node() {
            Node::Bool(_) | Node::Int(_) | Node::Str(_) => false,
            Node::Model(_) => {
                let at = self.at.get(v);
                at.is_some_and(|&i| f.is_none_or(|f| self.factor[i] == f))
            }
            Node::Set(xs) | Node::Seq(xs) => in_any(xs),
            Node::Rec(fs) => fs.iter().any(|(_, x)| self.touches(x, f)),
            Node::Fun(kv) => {
                let in_entry = |(k, x): &(_, _)| self.touches(k, f) || self.touches(x, f);
                kv.iter().any(in_entry)
            }
        }
    }

    /// The image of the model value `v` under `m`
    fn atom(&self, m: Member<'_>, v: &CanonValue) -> CanonValue {
        let at = self.at.get(v).and_then(|&i| i.checked_sub(m.start));
        match at.and_then(|i| m.images.get(i)) {
            Some(&to) => self.atoms[m.start + to as usize].clone(),
            None => v.clone(),
        }
    }

    /// The image of `v` under `m`, as TLC's `permute` gives it
    fn image(
        &self,
        m: Member<'_>,
        v: &CanonValue,
        tree: &Tree,
    ) -> Result<CanonValue, DeclineReason> {
        if !self.touches(v, None) {
            return Ok(v.clone());
        }
        let all = |xs: &[CanonValue]| {
            xs.iter()
                .map(|x| self.image(m, x, tree))
                .collect::<Result<Vec<_>, _>>()
        };
        match v.node() {
            Node::Bool(_) | Node::Int(_) | Node::Str(_) => Ok(v.clone()),
            Node::Model(_) => Ok(self.atom(m, v)),
            Node::Set(xs) => tree.set(all(xs)?).map_err(unbuilt),
            Node::Seq(xs) => tree.seq(all(xs)?).map_err(unbuilt),
            Node::Rec(fs) => {
                let fields = fs
                    .iter()
                    .map(|(n, x)| Ok((n.clone(), self.image(m, x, tree)?)))
                    .collect::<Result<_, DeclineReason>>()?;
                tree.record(fields).map_err(unbuilt)
            }
            Node::Fun(kv) => {
                let graph = kv
                    .iter()
                    .map(|(a, x)| Ok((self.image(m, a, tree)?, self.image(m, x, tree)?)))
                    .collect::<Result<_, DeclineReason>>()?;
                tree.function(graph).map_err(unbuilt)
            }
        }
    }

    /// `values` with every image of each, in the order they are met, none past `limit` of them
    pub fn close(
        &self,
        values: Vec<CanonValue>,
        limit: usize,
        tree: &Tree,
    ) -> Result<Option<Vec<CanonValue>>, DeclineReason> {
        let mut seen: HashSet<CanonValue> = values.iter().cloned().collect();
        let mut out = values;
        let mut next = 0;
        while next < out.len() {
            if out.len() > limit {
                return Ok(None);
            }
            for m in self.generators() {
                let image = self.image(m, &out[next], tree)?;
                if seen.insert(image.clone()) {
                    out.push(image);
                }
            }
            next += 1;
        }
        Ok(Some(out))
    }

    /// Whether some member gives a value of `values` another value
    pub fn moves(&self, values: &[CanonValue]) -> bool {
        values.iter().any(|v| self.touches(v, None))
    }

    /// Whether `values` holds every image of each of its values
    pub fn preserves(&self, values: &[CanonValue], tree: &Tree) -> Result<bool, DeclineReason> {
        let held: HashSet<&CanonValue> = values.iter().collect();
        for v in values {
            for m in self.generators() {
                if !held.contains(&self.image(m, v, tree)?) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Where each member `walked` sends the values of `universe`, member by member
    pub fn table(
        &self,
        walked: &Walked<'_>,
        universe: &[CanonValue],
        tree: &Tree,
    ) -> Result<ImageTable, DeclineReason> {
        let too_large = || {
            unsupported(format!(
                "a SYMMETRY of {} permutations of {} values, too large a table to compile",
                self.group.order(),
                universe.len()
            ))
        };
        let at: HashMap<&CanonValue, u32> = universe.iter().zip(0..).collect();
        let image = |m, v: &CanonValue| {
            let image = self.image(m, v, tree)?;
            at.get(&image).copied().ok_or_else(|| {
                unsupported(format!(
                    "a SYMMETRY that maps {v} outside the values the state holds"
                ))
            })
        };
        match walked {
            Walked::Whole => {
                let whole = self
                    .whole()
                    .ok_or_else(|| unsupported(self.group.coupled().to_string()))?;
                let members = whole.members();
                if members.len().saturating_mul(universe.len()) > MAX_TABLE {
                    return Err(too_large());
                }
                let mut images = Vec::with_capacity(members.len() * universe.len());
                for m in members {
                    let m = Member {
                        start: 0,
                        images: m,
                    };
                    for v in universe {
                        images.push(image(m, v)?);
                    }
                }
                Ok(ImageTable {
                    images,
                    stride: universe.len(),
                    slots: None,
                })
            }
            Walked::Factors(factors) => {
                let moved: Vec<Vec<usize>> = factors
                    .iter()
                    .map(|&f| {
                        let moved = |&i: &usize| self.touches(&universe[i], Some(f));
                        (0..universe.len()).filter(moved).collect()
                    })
                    .collect();
                let stride = 1 + moved.iter().map(Vec::len).max().unwrap_or(0);
                let tables = factors.iter().map(|&f| (f, &self.group.factors()[f]));
                let members: usize = tables.clone().map(|(_, t)| t.members().len()).sum();
                if members.saturating_mul(stride) > MAX_FACTOR_TABLE {
                    return Err(too_large());
                }
                let mut images = Vec::with_capacity(members * stride);
                let mut slots = vec![0; factors.len() * universe.len()];
                for (n, (f, t)) in tables.enumerate() {
                    for (&i, slot) in moved[n].iter().zip(1..) {
                        slots[n * universe.len() + i] = slot;
                    }
                    for m in t.members() {
                        let m = Member {
                            start: self.starts[f],
                            images: m,
                        };
                        let end = images.len() + stride;
                        images.push(0);
                        for &i in &moved[n] {
                            images.push(image(m, &universe[i])?.wrapping_sub(i as u32));
                        }
                        images.resize(end, 0);
                    }
                }
                Ok(ImageTable {
                    images,
                    stride,
                    slots: Some(slots),
                })
            }
        }
    }

    /// The position each member of the whole group sends the values of `universe` to
    pub fn whole_table(
        &self,
        universe: &[CanonValue],
        tree: &Tree,
    ) -> Result<Vec<u32>, DeclineReason> {
        Ok(self.table(&Walked::Whole, universe, tree)?.images)
    }

    /// The table of each member's inverse: which value of the universe it sends to each
    /// position. `table` is [`Self::table`]'s for `walked`
    pub fn inverse(&self, walked: &Walked<'_>, table: &ImageTable) -> ImageTable {
        let mut images = vec![0; table.images.len()];
        let stride = table.stride.max(1);
        let rows = table.images.chunks_exact(stride);
        let rows = rows.zip(images.chunks_exact_mut(stride));
        match (walked, &table.slots) {
            (Walked::Whole, _) | (_, None) => {
                for (row, inverse) in rows {
                    for (&to, from) in row.iter().zip(0..) {
                        inverse[to as usize] = from;
                    }
                }
            }
            (Walked::Factors(factors), Some(slots)) => {
                let bounds = self.factor_bounds(factors);
                let universe = slots.len() / factors.len().max(1);
                let mut f = 0;
                for (k, (row, inverse)) in rows.enumerate() {
                    while k >= bounds[f + 1] as usize {
                        f += 1;
                    }
                    let slots = &slots[f * universe..][..universe];
                    for (&slot, from) in slots.iter().zip(0u32..) {
                        if slot != 0 {
                            let by = row[slot as usize];
                            let to = from.wrapping_add(by);
                            inverse[slots[to as usize] as usize] = by.wrapping_neg();
                        }
                    }
                }
            }
        }
        ImageTable {
            images,
            stride: table.stride,
            slots: table.slots.clone(),
        }
    }
}
