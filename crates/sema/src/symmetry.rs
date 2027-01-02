//! The group a cfg's `SYMMETRY` generates, its independent factors, and which values let a
//! state's least image be found one factor after another
//!
//! Every engine takes the group from [`SymmetryGroup`] and asks [`FactorSupport`] whether the
//! factors may be taken apart; none decides either for itself.
//!
//! # Factors
//!
//! Generators that move a common model value belong to one factor. Generators of two factors
//! move disjoint sets of model values `A_i` and `A_j`, so they commute, and the group `G` is the
//! direct product of the groups `G_1 .. G_n` the factors generate. A factor may still be a
//! product itself (one generator that moves two sets together never is taken apart); it is
//! listed whole.
//!
//! # When the factors may be taken one after another
//!
//! The key of a state is the least of its images under `G`, which is one value for the whole
//! orbit and lies in it, so two states have one key exactly when they share an orbit. The least
//! image factor by factor is `s_0 = v`, `s_i = min { g(s_(i-1)) : g in G_i }`. It is the least
//! image under `G` when `v` is *separable*: for every factor `i`, every `g`, `g'` in `G_i` and
//! every `h`, `h'` in the product of the other factors,
//!
//! ```text
//! g h v <= g' h v   exactly when   g h' v <= g' h' v
//! ```
//!
//! so how two images under one factor compare does not depend on what the other factors did.
//! Proof: let `m_i` in `G_i` give `s_i`, so `m_i h v <= g_i h v` for `h = m_1 .. m_(i-1)` and any
//! `g_i` in `G_i`. Take any `g = g_1 .. g_n`. By separability that inequality holds for
//! `h' = g_1 .. g_(i-1) m_(i+1) .. m_n` as well, hence
//! `g_1 .. g_(i-1) m_i .. m_n v <= g_1 .. g_i m_(i+1) .. m_n v`. Chained over `i` this is
//! `s_n = m_1 .. m_n v <= g v`, and `s_n` is an image of `v`.
//!
//! Without separability the result can be wrong, not just another member of the orbit. Under every
//! permutation of `a1, a2` and every one of `b1, b2, b3`, the relation
//! `{<<a1, b1>>, <<a1, b2>>, <<a2, b3>>}` is its own result, while its image
//! `{<<a1, b2>>, <<a1, b3>>, <<a2, b1>>}` gives `{<<a1, b1>>, <<a2, b2>>, <<a2, b3>>}`: one orbit
//! would have two keys and be counted twice.
//!
//! [`FactorSupport`] holds the condition for values. A value that is [`FactorSupport::Coupled`]
//! takes the whole group, up to [`MAX_GROUP`] permutations, or the check stops and names the
//! group's order.

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::Hash;
use std::sync::Arc;

use warpspec_value::canon::{CanonValue, Node};

/// The most permutations listed for one factor, and for the whole group where a state couples
/// its factors. Each state is taken through every one listed
pub const MAX_GROUP: usize = 40_320;

/// The most images (one model value under one permutation) the factors of a group past
/// [`MAX_GROUP`] list between them, so memory stays bounded whatever the number of factors.
/// It is 52 sets of eight interchangeable model values
pub const MAX_FACTOR_IMAGES: usize = 1 << 24;

/// The exact order of a group, which may pass 64 bits
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GroupOrder {
    /// Base 10^9 digits, least first, with no leading zero
    digits: Vec<u32>,
}

impl GroupOrder {
    const BASE: u64 = 1_000_000_000;

    /// The product of `factors`, 1 for none
    pub fn product(factors: impl IntoIterator<Item = u32>) -> Self {
        let mut digits = vec![1u32];
        for f in factors {
            let mut carry = 0u64;
            for d in &mut digits {
                // below 10^9 * 2^32 + 2^33, so it fits
                let n = u64::from(*d) * u64::from(f) + carry;
                *d = (n % Self::BASE) as u32;
                carry = n / Self::BASE;
            }
            while carry > 0 {
                digits.push((carry % Self::BASE) as u32);
                carry /= Self::BASE;
            }
        }
        Self { digits }
    }

    /// The order where a `usize` holds it
    pub fn as_usize(&self) -> Option<usize> {
        self.digits.iter().rev().try_fold(0usize, |n, &d| {
            n.checked_mul(Self::BASE as usize)?.checked_add(d as usize)
        })
    }

    /// Whether [`MAX_GROUP`] permutations or fewer make up the group
    fn listable(&self) -> Option<usize> {
        self.as_usize().filter(|&n| n <= MAX_GROUP)
    }
}

impl fmt::Display for GroupOrder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (first, rest) = self.digits.split_last().expect("an order has a digit");
        write!(f, "{first}")?;
        rest.iter().rev().try_for_each(|d| write!(f, "{d:09}"))
    }
}

/// Why no engine checks under a SYMMETRY
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SymmetryError {
    /// A member is not a bijection of its domain onto itself
    NotPermutation,
    /// One factor has more than [`MAX_GROUP`] permutations
    FactorTooLarge { order: GroupOrder },
    /// The factors list more than [`MAX_FACTOR_IMAGES`] images between them
    TooManyImages { order: GroupOrder },
    /// A state couples factors of a group of more than [`MAX_GROUP`] permutations
    Coupled { order: GroupOrder },
    /// Closing the group passed the run's time limit
    TimedOut,
}

impl fmt::Display for SymmetryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotPermutation => {
                f.write_str("a SYMMETRY member that is not a permutation of its domain")
            }
            Self::FactorTooLarge { order } => write!(
                f,
                "a SYMMETRY whose group has {order} permutations, where no set of model values \
                 that move together may have more than {MAX_GROUP}"
            ),
            Self::TooManyImages { order } => write!(
                f,
                "a SYMMETRY whose group has {order} permutations, too many to list even one \
                 independent set of model values at a time"
            ),
            Self::Coupled { order } => write!(
                f,
                "a SYMMETRY whose group has {order} permutations, more than the {MAX_GROUP} \
                 supported where a value relates model values of two independent sets"
            ),
            Self::TimedOut => f.write_str("closing the SYMMETRY passed the time limit"),
        }
    }
}

impl std::error::Error for SymmetryError {}

/// The permutations of a closed group over its moved atoms, less the identity: a factor's, or
/// the whole group's. Copies share the images
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PermTable<T> {
    atoms: Vec<T>,
    /// A permutation after another, each the position in `atoms` every atom goes to
    images: Arc<[u32]>,
    /// The positions of permutations that generate the others
    generators: Arc<[u32]>,
}

impl<T> PermTable<T> {
    /// The atoms the permutations move
    pub fn atoms(&self) -> &[T] {
        &self.atoms
    }

    /// The permutations, each the position in [`Self::atoms`] every atom goes to
    pub fn members(&self) -> std::slice::ChunksExact<'_, u32> {
        // a table that moves nothing has no members, so no chunk is empty
        self.images.chunks_exact(self.atoms.len().max(1))
    }

    /// Permutations that generate the others
    pub fn generators(&self) -> impl Iterator<Item = &[u32]> {
        let width = self.atoms.len();
        self.generators
            .iter()
            .map(move |&g| &self.images[g as usize * width..][..width])
    }

    /// The atoms each permutation moves, with their images
    pub fn moves(&self) -> impl Iterator<Item = Vec<(&T, &T)>> {
        self.members().map(|m| {
            let at = m.iter().enumerate();
            at.filter(|&(i, &j)| i != j as usize)
                .map(|(i, &j)| (&self.atoms[i], &self.atoms[j as usize]))
                .collect()
        })
    }

    fn try_map<U, E>(&self, f: &mut impl FnMut(&T) -> Result<U, E>) -> Result<PermTable<U>, E> {
        Ok(PermTable {
            atoms: self.atoms.iter().map(f).collect::<Result<_, _>>()?,
            images: self.images.clone(),
            generators: self.generators.clone(),
        })
    }
}

/// The closed group of a cfg's `SYMMETRY` as the direct product of its factors, over atoms of an
/// engine's own form
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymmetryGroup<T> {
    factors: Vec<PermTable<T>>,
    /// The members the cfg's set lists, in its order, each a factor and one of its permutations
    listed: Arc<[(u32, u32)]>,
    order: GroupOrder,
}

impl<T> Default for SymmetryGroup<T> {
    /// The group of a check without symmetry
    fn default() -> Self {
        Self {
            factors: Vec::new(),
            listed: Arc::new([]),
            order: GroupOrder::product([]),
        }
    }
}

impl<T> SymmetryGroup<T> {
    /// Whether the group moves nothing
    pub fn is_empty(&self) -> bool {
        self.factors.is_empty()
    }

    /// The factors, which move disjoint sets of atoms
    pub fn factors(&self) -> &[PermTable<T>] {
        &self.factors
    }

    /// How many permutations the group has, the identity included
    pub fn order(&self) -> &GroupOrder {
        &self.order
    }

    /// The members the cfg's set lists, less the identity and repeats, in its order: each a
    /// factor and one of its permutations. With the atoms they give the group
    pub fn listed(&self) -> impl Iterator<Item = (usize, &[u32])> {
        self.listed.iter().map(|&(f, m)| {
            let t = &self.factors[f as usize];
            let width = t.atoms.len();
            (f as usize, &t.images[m as usize * width..][..width])
        })
    }

    /// Whether [`Self::whole`] lists the group
    pub fn fits_whole(&self) -> bool {
        self.order.listable().is_some()
    }

    /// The refusal of a state that couples the factors of a group [`Self::whole`] does not list
    pub fn coupled(&self) -> SymmetryError {
        SymmetryError::Coupled {
            order: self.order.clone(),
        }
    }

    /// The group over other atoms
    pub fn try_map_atoms<U, E>(
        &self,
        mut f: impl FnMut(&T) -> Result<U, E>,
    ) -> Result<SymmetryGroup<U>, E> {
        Ok(SymmetryGroup {
            factors: self
                .factors
                .iter()
                .map(|t| t.try_map(&mut f))
                .collect::<Result<_, _>>()?,
            listed: self.listed.clone(),
            order: self.order.clone(),
        })
    }
}

impl<T: Clone> SymmetryGroup<T> {
    /// Every permutation of the group over the atoms of all factors, one factor's after
    /// another's, or none past [`MAX_GROUP`] permutations. They come in the order closing the
    /// listed members finds them, as an image TLC cannot compare can decide the answer there
    pub fn whole(&self) -> Option<PermTable<T>> {
        let order = self.order.listable()?;
        if let [only] = &self.factors[..] {
            return Some(only.clone());
        }
        let atoms: Vec<T> = self
            .factors
            .iter()
            .flat_map(|t| &t.atoms)
            .cloned()
            .collect();
        let width = atoms.len();
        let mut spans = Vec::with_capacity(self.factors.len());
        let mut at = 0;
        for t in &self.factors {
            spans.push(at..at + t.atoms.len());
            at += t.atoms.len();
        }
        let mut in_list = vec![0; self.factors.len()];
        let mut gens = Vec::with_capacity(self.listed.len());
        for &(f, m) in self.listed.iter() {
            let (t, span) = (&self.factors[f as usize], &spans[f as usize]);
            in_list[f as usize] += 1;
            let mut p = identity(width);
            let images = &t.images[m as usize * span.len()..][..span.len()];
            for (to, &j) in p[span.clone()].iter_mut().zip(images) {
                *to = span.start as u32 + j;
            }
            gens.push((f, p));
        }
        // The closure meets permutations by how many listed members make them up. Where the set
        // lists all of a factor, a permutation that moves the factor's atoms is met together
        // with those that move them otherwise, so a member of the factor adds none to it
        let adds = |p: &[u32], f: usize| {
            in_list[f] < self.factors[f].members().len()
                || spans[f].clone().all(|i| p[i] as usize == i)
        };
        let all = close(&gens, order, adds);
        let mut generators = Vec::new();
        for (f, t) in self.factors.iter().enumerate() {
            let chosen = t.generators.iter().map(|&m| (f as u32, m));
            generators.extend(chosen.map(|g| {
                let at = self.listed.iter().position(|&l| l == g);
                at.expect("a factor's generators are listed members") as u32
            }));
        }
        Some(PermTable {
            atoms,
            images: all.concat().into(),
            generators: generators.into(),
        })
    }
}

impl<T: Eq + Hash + Clone> SymmetryGroup<T> {
    /// The group the members of a cfg's set generate, as TLC closes it
    /// (`MVPerms.permutationSubgroup`). Each of `members` lists the atoms of its domain with
    /// their images. `rank` orders the atoms, as comparing two of unknown order would spoil a
    /// run's answer
    pub fn generated(
        members: impl IntoIterator<Item = Vec<(T, T)>>,
        rank: impl Fn(&T) -> usize,
        past_deadline: impl Fn() -> bool,
    ) -> Result<Self, SymmetryError> {
        let mut moving: Vec<Vec<(T, T)>> = Vec::new();
        for mut pairs in members {
            if !is_permutation(&pairs) {
                return Err(SymmetryError::NotPermutation);
            }
            // only the atoms it moves, so ones written over different domains compare
            pairs.retain(|(a, b)| a != b);
            if !pairs.is_empty() {
                moving.push(pairs);
            }
        }
        let held: HashSet<&T> = moving.iter().flatten().map(|(a, _)| a).collect();
        let mut atoms: Vec<&T> = held.into_iter().collect();
        atoms.sort_by_key(|a| rank(a));
        let at: HashMap<&T, usize> = atoms.iter().enumerate().map(|(i, &a)| (a, i)).collect();

        let mut joined = Joined::new(atoms.len());
        for pairs in &moving {
            let first = at[&pairs[0].0];
            pairs.iter().for_each(|(a, _)| joined.join(first, at[a]));
        }
        // the factors in the order of their first atoms, and each atom's place in its own
        let mut factor_of = vec![usize::MAX; atoms.len()];
        let mut place = vec![0u32; atoms.len()];
        let mut sets: Vec<Vec<T>> = Vec::new();
        for (i, &a) in atoms.iter().enumerate() {
            let root = joined.root(i);
            if factor_of[root] == usize::MAX {
                factor_of[root] = sets.len();
                sets.push(Vec::new());
            }
            factor_of[i] = factor_of[root];
            place[i] = sets[factor_of[i]].len() as u32;
            sets[factor_of[i]].push(a.clone());
        }

        let mut gens: Vec<Vec<Perm>> = vec![Vec::new(); sets.len()];
        let mut seen: Vec<HashSet<Perm>> = vec![HashSet::new(); sets.len()];
        let mut listed = Vec::new();
        for pairs in &moving {
            let f = factor_of[at[&pairs[0].0]];
            let mut p = identity(sets[f].len());
            for (a, b) in pairs {
                p[place[at[a]] as usize] = place[at[b]];
            }
            if seen[f].insert(p.clone()) {
                listed.push((f as u32, gens[f].len() as u32));
                gens[f].push(p);
            }
        }
        drop(seen);

        let mut sizes = Vec::with_capacity(sets.len());
        for (set, gens) in sets.iter().zip(&gens) {
            sizes.push(Size::of(set.len(), gens, &past_deadline)?);
        }
        let order = GroupOrder::product(sizes.iter().flat_map(|s| &s.orbits).copied());
        let orders: Option<Vec<usize>> = sizes
            .iter()
            .map(|s| GroupOrder::product(s.orbits.iter().copied()).listable())
            .collect();
        let Some(orders) = orders else {
            return Err(SymmetryError::FactorTooLarge { order });
        };
        let images = orders.iter().zip(&sets).map(|(n, set)| n * set.len());
        // a group listed whole today stays so, however wide
        if order.listable().is_none() && images.sum::<usize>() > MAX_FACTOR_IMAGES {
            return Err(SymmetryError::TooManyImages { order });
        }
        let mut factors = Vec::with_capacity(sets.len());
        for (((atoms, gens), size), order) in sets.into_iter().zip(gens).zip(sizes).zip(orders) {
            if past_deadline() {
                return Err(SymmetryError::TimedOut);
            }
            let gens: Vec<(u32, Perm)> = gens.into_iter().map(|p| (0, p)).collect();
            factors.push(PermTable {
                atoms,
                images: close(&gens, order, |_, _| true).concat().into(),
                generators: size.generators.into(),
            });
        }
        Ok(Self {
            factors,
            listed: listed.into(),
            order,
        })
    }
}

/// Whether `pairs`, a function's graph, maps its domain onto itself one to one
pub fn is_permutation<T: Eq + Hash>(pairs: &[(T, T)]) -> bool {
    let domain: HashSet<&T> = pairs.iter().map(|(a, _)| a).collect();
    let image: HashSet<&T> = pairs.iter().map(|(_, b)| b).collect();
    domain.len() == pairs.len() && image == domain
}

/// The position each position goes to
type Perm = Box<[u32]>;

fn identity(width: usize) -> Perm {
    (0..width as u32).collect()
}

fn is_identity(p: &[u32]) -> bool {
    p.iter().zip(0..).all(|(&to, i)| to == i)
}

/// `p` after `q`
fn after(p: &[u32], q: &[u32]) -> Perm {
    q.iter().map(|&i| p[i as usize]).collect()
}

/// The `order` permutations the distinct `gens` generate, less the identity: `gens` first, then
/// each new composition of one met with them in turn, and no more once all are met. `adds` is
/// whether the generators of a factor may give a permutation another that is new
fn close(gens: &[(u32, Perm)], order: usize, adds: impl Fn(&[u32], usize) -> bool) -> Vec<Perm> {
    let mut all: Vec<Perm> = Vec::with_capacity(order - 1);
    all.extend(gens.iter().map(|(_, p)| p.clone()));
    if all.len() + 1 == order {
        return all;
    }
    let mut seen: HashSet<Perm> = all.iter().cloned().collect();
    let mut met = 0;
    while all.len() + 1 < order {
        let p = all[met].clone();
        met += 1;
        let mut tried = None;
        for (f, g) in gens {
            // the members of one factor mostly follow each other
            let new = match tried {
                Some((last, new)) if last == *f => new,
                _ => adds(&p, *f as usize),
            };
            tried = Some((*f, new));
            if !new {
                continue;
            }
            let pg = after(g, &p);
            if !is_identity(&pg) && seen.insert(pg.clone()) {
                all.push(pg);
            }
        }
    }
    all
}

/// Positions joined into sets
struct Joined(Vec<usize>);

impl Joined {
    fn new(n: usize) -> Self {
        Self((0..n).collect())
    }

    fn root(&mut self, mut i: usize) -> usize {
        while self.0[i] != i {
            self.0[i] = self.0[self.0[i]];
            i = self.0[i];
        }
        i
    }

    fn join(&mut self, a: usize, b: usize) {
        let (a, b) = (self.root(a), self.root(b));
        self.0[b] = a;
    }
}

/// The order of the group some permutations generate, found without listing it
struct Size {
    /// The lengths whose product is the order
    orbits: Vec<u32>,
    /// The positions of permutations that generate the group
    generators: Vec<u32>,
}

impl Size {
    fn of(
        width: usize,
        gens: &[Perm],
        past_deadline: &impl Fn() -> bool,
    ) -> Result<Self, SymmetryError> {
        // swaps that join every position generate every permutation, as those of
        // `Permutations(S)` do
        let mut joined = Joined::new(width);
        let mut swaps = Vec::new();
        for (i, g) in gens.iter().enumerate() {
            let mut moved = (0..).zip(g.iter()).filter(|&(i, &to)| i != to);
            let (Some((_, &a)), Some((_, &b)), None) = (moved.next(), moved.next(), moved.next())
            else {
                continue;
            };
            if joined.root(a as usize) != joined.root(b as usize) {
                joined.join(a as usize, b as usize);
                swaps.push(i as u32);
            }
        }
        if swaps.len() + 1 == width {
            return Ok(Self {
                orbits: (2..=width as u32).collect(),
                generators: swaps,
            });
        }
        let mut chain = Chain {
            width,
            levels: Vec::new(),
        };
        let mut generators = Vec::new();
        for (i, g) in gens.iter().enumerate() {
            if let Some(rest) = chain.sift(0, g.clone()) {
                chain.add(0, rest, past_deadline)?;
                generators.push(i as u32);
            }
        }
        Ok(Self {
            orbits: chain.levels.iter().map(|l| l.orbit.len() as u32).collect(),
            generators,
        })
    }
}

/// A group's chain of stabilizers (the Schreier-Sims method): level `i` has the permutations
/// that keep the points of the levels before it, and its orbit is where they send its own point.
/// The order is the product of the lengths of the orbits
struct Chain {
    width: usize,
    levels: Vec<Level>,
}

struct Level {
    point: u32,
    gens: Vec<Perm>,
    orbit: Vec<u32>,
    /// For a point of the orbit other than the level's own, the generator that reached it, as
    /// its inverse. Following them leads back to the level's point
    back: HashMap<u32, Arc<Perm>>,
}

impl Level {
    /// `p` followed by the way back of the point it sends the level's to, or none where that is
    /// outside the orbit
    fn strip(&self, p: &mut [u32]) -> bool {
        loop {
            let to = p[self.point as usize];
            if to == self.point {
                return true;
            }
            let Some(back) = self.back.get(&to) else {
                return false;
            };
            p.iter_mut().for_each(|x| *x = back[*x as usize]);
        }
    }
}

impl Chain {
    /// What is left of `p`, which keeps the points of the levels before `from`, or none where
    /// the levels from there on hold it
    fn sift(&self, from: usize, mut p: Perm) -> Option<Perm> {
        for level in &self.levels[from..] {
            if !level.strip(&mut p) {
                return Some(p);
            }
        }
        (!is_identity(&p)).then_some(p)
    }

    /// Adds `p`, which keeps the points of the levels before `at` and which the chain does not
    /// hold, to level `at`, and then to the levels after it every permutation that level now
    /// gives which keeps its point (Schreier's generators)
    fn add(
        &mut self,
        at: usize,
        p: Perm,
        past_deadline: &impl Fn() -> bool,
    ) -> Result<(), SymmetryError> {
        if past_deadline() {
            return Err(SymmetryError::TimedOut);
        }
        if at == self.levels.len() {
            let moved = (0..).zip(p.iter()).find(|(i, to)| i != *to);
            let (point, _) = moved.expect("the chain holds the identity");
            self.levels.push(Level {
                point,
                gens: Vec::new(),
                orbit: vec![point],
                back: HashMap::new(),
            });
        }
        let level = &mut self.levels[at];
        let before = level.orbit.len();
        level.gens.push(p);
        let newest = level.gens.len() - 1;
        let mut inverses: Vec<Option<Arc<Perm>>> = vec![None; level.gens.len()];
        let mut i = 0;
        while i < level.orbit.len() {
            let x = level.orbit[i];
            for (g, inverse) in level.gens.iter().zip(&mut inverses) {
                let y = g[x as usize];
                if y == level.point || level.back.contains_key(&y) {
                    continue;
                }
                let inverse = inverse.get_or_insert_with(|| Arc::new(inverted(g)));
                level.back.insert(y, inverse.clone());
                level.orbit.push(y);
            }
            i += 1;
        }
        for i in 0..self.levels[at].orbit.len() {
            // the points met before were tried with every generator but the newest
            let first = if i < before { newest } else { 0 };
            for g in first..self.levels[at].gens.len() {
                let level = &self.levels[at];
                let mut p = after(&level.gens[g], &self.path(at, level.orbit[i]));
                assert!(level.strip(&mut p), "a generator keeps the orbit");
                if let Some(rest) = self.sift(at + 1, p) {
                    self.add(at + 1, rest, past_deadline)?;
                }
            }
        }
        Ok(())
    }

    /// A permutation of level `at` that sends its point to `to`
    fn path(&self, at: usize, to: u32) -> Perm {
        // the way back from `to`, inverted
        let level = &self.levels[at];
        let mut way = identity(self.width);
        let mut x = to;
        while x != level.point {
            let back = &level.back[&x];
            way.iter_mut().for_each(|y| *y = back[*y as usize]);
            x = back[x as usize];
        }
        inverted(&way)
    }
}

fn inverted(p: &[u32]) -> Perm {
    let mut out = identity(p.len());
    for (&to, i) in p.iter().zip(0..) {
        out[to as usize] = i;
    }
    out
}

/// How a value's least image depends on the factors of a [`SymmetryGroup`]: every form but
/// [`Self::Coupled`] is separable (see the module's documentation), in TLC's order of values and
/// in any other that compares products part by part, sets by their least differing member and
/// functions by their domains and then, key after key, their values, or both at once
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FactorSupport {
    /// Holds no atom the group moves
    None,
    /// Holds moved atoms of this factor alone, so no other factor changes it
    Single(usize),
    /// Holds moved atoms of more than one factor, and is separable
    Separable,
    /// May relate atoms of two factors, or cannot be read
    Coupled,
}

impl FactorSupport {
    /// The support of an atom of `factor`, if one moves it
    pub const fn atom(factor: Option<usize>) -> Self {
        match factor {
            Some(f) => Self::Single(f),
            None => Self::None,
        }
    }

    /// Whether the least image may be found one factor after another
    pub const fn is_separable(self) -> bool {
        match self {
            Self::None | Self::Single(_) | Self::Separable => true,
            Self::Coupled => false,
        }
    }

    /// The support of two parts compared one after the other. Whether the first differs, and
    /// how, does not depend on the other factors, and neither does how the second then compares
    fn then(self, other: Self) -> Self {
        match (self, other) {
            (Self::Coupled, _) | (_, Self::Coupled) => Self::Coupled,
            (Self::None, x) | (x, Self::None) => x,
            (Self::Single(a), Self::Single(b)) if a == b => self,
            (Self::Single(_) | Self::Separable, Self::Single(_) | Self::Separable) => {
                Self::Separable
            }
        }
    }

    /// The support of a state, tuple, sequence or record of `parts`, which compare in an order
    /// of their own, or of a slot that holds one of them, as a permutation never turns one
    /// alternative into another
    pub fn product(parts: impl IntoIterator<Item = Self>) -> Self {
        parts.into_iter().fold(Self::None, Self::then)
    }

    /// The support of a set of `members`.
    ///
    /// Two sets of one size compare as the least member only one of them holds decides. Take
    /// two images under factor `i`. Where every member has moved atoms of at most one factor,
    /// those without any of factor `i` are in both, so that least member is one of factor `i`,
    /// which the other factors do not change. A member of two factors breaks this: which pair
    /// `<<a, b>>` is least depends on where both went
    pub fn set(members: impl IntoIterator<Item = Self>) -> Self {
        members.into_iter().fold(Self::None, |all, x| match x {
            Self::None | Self::Single(_) => all.then(x),
            Self::Separable | Self::Coupled => Self::Coupled,
        })
    }

    /// The support of a function of `entries`, each a key's and its value's.
    ///
    /// Two images under factor `i` have domains that are separable as sets. Up to the first key
    /// that only one domain holds, the keys are the same, in an order only factor `i` changes.
    /// A key that stays may have any separable value. A key of factor `i` has another key's
    /// value, so its value may have atoms of factor `i` alone: with atoms of factor `j` in
    /// it, how the two values compare would depend on where factor `j` sent them. Values under
    /// keys of other factors are in both images
    pub fn function(entries: impl IntoIterator<Item = (Self, Self)>) -> Self {
        entries.into_iter().fold(Self::None, |all, (key, value)| {
            let entry = match (key, value) {
                (Self::None, _) => value,
                (Self::Single(_), Self::None) => key,
                (Self::Single(a), Self::Single(b)) if a == b => key,
                (Self::Single(_), _) | (Self::Separable | Self::Coupled, _) => Self::Coupled,
            };
            all.then(entry)
        })
    }

    /// The support of `v`, where `factor` gives the factor that moves a model value
    pub fn of(v: &CanonValue, factor: &impl Fn(&CanonValue) -> Option<usize>) -> Self {
        let of = |x: &CanonValue| Self::of(x, factor);
        match v.node() {
            Node::Bool(_) | Node::Int(_) | Node::Str(_) => Self::None,
            Node::Model(_) => Self::atom(factor(v)),
            Node::Set(xs) | Node::Unsorted(xs) => Self::set(xs.iter().map(of)),
            Node::Seq(xs) => Self::product(xs.iter().map(of)),
            Node::Rec(fields) => Self::product(fields.iter().map(|(_, x)| of(x))),
            Node::Fun(graph) => Self::function(graph.iter().map(|(k, x)| (of(k), of(x)))),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    type Moves = Vec<(usize, usize)>;

    fn swap(a: usize, b: usize) -> Moves {
        vec![(a, b), (b, a)]
    }

    fn cycle(xs: &[usize]) -> Moves {
        let next = xs.iter().cycle().skip(1);
        xs.iter().copied().zip(next.copied()).collect()
    }

    /// Neighbours of `atoms` swapped, which generate every permutation of them
    fn swaps(atoms: std::ops::Range<usize>) -> Vec<Moves> {
        atoms
            .clone()
            .zip(atoms.skip(1))
            .map(|(a, b)| swap(a, b))
            .collect()
    }

    /// Every permutation of `atoms`, as `Permutations(S)` lists them
    fn every(atoms: &[usize]) -> Vec<Moves> {
        fn rest(left: &[usize]) -> Vec<Vec<usize>> {
            if left.is_empty() {
                return vec![vec![]];
            }
            let mut out = Vec::new();
            for (i, &x) in left.iter().enumerate() {
                let others = [&left[..i], &left[i + 1..]].concat();
                out.extend(rest(&others).into_iter().map(|mut p| {
                    p.insert(0, x);
                    p
                }));
            }
            out
        }
        let images = rest(atoms).into_iter();
        images
            .map(|p| atoms.iter().copied().zip(p).collect())
            .collect()
    }

    fn group(members: Vec<Moves>) -> Result<SymmetryGroup<usize>, SymmetryError> {
        SymmetryGroup::generated(members, |&a| a, || false)
    }

    /// The group as the interpreter closed it before it had factors: each new composition of
    /// one met with every listed member
    fn closed_plainly(members: &[Moves], width: usize) -> Vec<Perm> {
        let gens = members.iter().map(|m| {
            let mut p = identity(width);
            m.iter().for_each(|&(a, b)| p[a] = b as u32);
            p
        });
        let mut all: Vec<Perm> = Vec::new();
        for p in gens {
            if !is_identity(&p) && !all.contains(&p) {
                all.push(p);
            }
        }
        let gens = all.clone();
        let mut seen: HashSet<Perm> = all.iter().cloned().collect();
        let mut met = 0;
        while met < all.len() {
            for g in &gens {
                let p = after(g, &all[met]);
                if !is_identity(&p) && seen.insert(p.clone()) {
                    all.push(p);
                }
            }
            met += 1;
        }
        all
    }

    #[test]
    fn an_order_is_exact_past_64_bits() {
        assert_eq!(GroupOrder::product([]).to_string(), "1");
        let pairs = GroupOrder::product([2; 64]);
        assert_eq!(pairs.to_string(), "18446744073709551616");
        assert_eq!(pairs.as_usize(), None);
        assert_eq!(GroupOrder::product([2; 63]).as_usize(), Some(1 << 63));
        assert_eq!(
            GroupOrder::product(1..=25).to_string(),
            "15511210043330985984000000"
        );
        assert_eq!(
            GroupOrder::product([1_000_000_000]).to_string(),
            "1000000000"
        );
        assert_eq!(
            GroupOrder::product([u32::MAX, u32::MAX, u32::MAX]).to_string(),
            "79228162458924105385300197375"
        );
    }

    /// The factors, the order and the permutations, in the order met, of sets that list whole
    /// factors, sets that list generators, factors whose members interleave, overlapping sets and
    /// members that move two sets together
    #[test]
    fn a_group_is_its_closure_however_it_factors() {
        let both = |mut a: Moves, b: Moves| {
            a.extend(b);
            a
        };
        let cases: Vec<(Vec<Moves>, &[usize])> = vec![
            (every(&[0, 1, 2]), &[6]),
            ([every(&[0, 1, 2]), every(&[3, 4])].concat(), &[6, 2]),
            ([every(&[3, 4]), every(&[0, 1, 2])].concat(), &[6, 2]),
            ([every(&[0, 1, 2, 3]), every(&[4, 5, 6])].concat(), &[24, 6]),
            (
                [every(&[0, 2, 4]), every(&[1, 3]), every(&[5, 6, 7])].concat(),
                &[6, 2, 6],
            ),
            // some members of one factor between those of another, none of them all
            (
                vec![
                    cycle(&[0, 1, 2]),
                    swap(5, 6),
                    swap(0, 1),
                    cycle(&[5, 6, 7, 8]),
                ],
                &[6, 24],
            ),
            (
                [vec![cycle(&[0, 1, 2, 3, 4])], every(&[5, 6, 7])].concat(),
                &[5, 6],
            ),
            // two sets that share a member
            ([every(&[0, 1, 2]), every(&[2, 3, 4])].concat(), &[120]),
            // one member moves two sets together, alone and beside one that moves a part
            (vec![both(swap(0, 1), swap(2, 3))], &[2]),
            (vec![both(swap(0, 1), swap(2, 3)), swap(0, 1)], &[4]),
            (
                vec![both(cycle(&[0, 1, 2]), cycle(&[3, 4, 5])), swap(6, 7)],
                &[3, 2],
            ),
            // groups no swap is a member of
            (vec![cycle(&[0, 1, 2]), cycle(&[1, 2, 3])], &[12]),
            (vec![cycle(&[0, 1, 2, 3, 4]), cycle(&[0, 1, 2])], &[60]),
            (vec![cycle(&[0, 1, 2, 3, 4, 5, 6])], &[7]),
            (
                vec![cycle(&[0, 1, 2, 3, 4, 5, 6]), both(swap(1, 2), swap(3, 6))],
                &[168],
            ),
        ];
        for (members, orders) in cases {
            let g = group(members.clone()).unwrap();
            let got: Vec<usize> = g.factors().iter().map(|t| t.members().len() + 1).collect();
            assert_eq!(got, orders, "{members:?}");
            assert_eq!(
                g.order().as_usize(),
                Some(orders.iter().product()),
                "{members:?}"
            );

            let whole = g.whole().unwrap();
            let width = whole.atoms().len();
            let over_atoms: Vec<Perm> = whole
                .members()
                .map(|m| {
                    let mut p = identity(9);
                    for (&a, &j) in whole.atoms().iter().zip(m) {
                        p[a] = whole.atoms()[j as usize] as u32;
                    }
                    p
                })
                .collect();
            assert_eq!(over_atoms, closed_plainly(&members, 9), "{members:?}");

            for t in g.factors().iter().chain([&whole]) {
                let gens: Vec<Moves> = t
                    .generators()
                    .map(|p| {
                        p.iter()
                            .enumerate()
                            .map(|(i, &j)| (i, j as usize))
                            .collect()
                    })
                    .collect();
                assert_eq!(
                    closed_plainly(&gens, t.atoms().len()).len(),
                    t.members().len(),
                    "{members:?}"
                );
            }
            assert!(width <= 9);
        }
    }

    #[test]
    fn a_member_is_a_bijection_of_its_domain() {
        for bad in [
            vec![(0, 0), (1, 0)],
            vec![(0, 1)],
            vec![(0, 1), (1, 0), (2, 1)],
        ] {
            assert!(!is_permutation(&bad));
            assert_eq!(
                group(vec![swap(0, 1), bad]),
                Err(SymmetryError::NotPermutation)
            );
        }
        // the identity, over any domain, moves nothing
        let none = group(vec![vec![(0, 0), (1, 1)], vec![]]).unwrap();
        assert!(none.is_empty());
        assert_eq!(none, SymmetryGroup::default());
    }

    /// 64 independent pairs are 64 factors of one permutation each, though the whole group is
    /// past 64 bits
    #[test]
    fn independent_pairs_factor_past_64_bits() {
        let g = group((0..64).map(|i| swap(2 * i, 2 * i + 1)).collect()).unwrap();
        assert_eq!(g.factors().len(), 64);
        assert!(g.factors().iter().all(|t| t.members().len() == 1));
        assert!(!g.fits_whole());
        assert_eq!(g.whole(), None);
        assert_eq!(
            g.coupled().to_string(),
            "a SYMMETRY whose group has 18446744073709551616 permutations, more than the 40320 \
             supported where a value relates model values of two independent sets"
        );
    }

    /// The limit is a factor's, so eight values beside eight others are listed, and a refusal
    /// gives the order of the whole group
    #[test]
    fn the_limit_is_on_each_factor() {
        for sizes in [&[8usize][..], &[8, 2], &[8, 3], &[8, 8, 8]] {
            let mut members = Vec::new();
            let mut at = 0;
            for n in sizes {
                members.extend(swaps(at..at + n));
                at += n;
            }
            let g = group(members).unwrap();
            let orders: Vec<usize> = g.factors().iter().map(|t| t.members().len() + 1).collect();
            let want: Vec<usize> = sizes.iter().map(|&n| (1..=n).product()).collect();
            assert_eq!(orders, want);
        }
        let too_large = |members: Vec<Moves>, order: &str| {
            let refused = group(members).unwrap_err();
            assert!(
                matches!(refused, SymmetryError::FactorTooLarge { .. }),
                "{refused}"
            );
            let text = refused.to_string();
            assert!(
                text.contains(&format!("has {order} permutations,")),
                "{text}"
            );
        };
        too_large(swaps(0..9), "362880");
        too_large([swaps(0..9), swaps(9..12)].concat(), "2177280");
        too_large(swaps(0..25), "15511210043330985984000000");
        // one member that joins two sets of five
        too_large(
            [swaps(0..5), swaps(5..10), vec![swap(0, 5)]].concat(),
            "3628800",
        );
        // the even permutations of nine, which no swap is one of
        let threes = |n: usize| (0..n - 2).map(|i| cycle(&[i, i + 1, i + 2])).collect();
        too_large(threes(9), "181440");
        too_large(threes(25), "7755605021665492992000000");
        // nine values of two sets, each moved with its partner
        let pairs = (0..8).map(|i| [swap(i, i + 1), swap(i + 9, i + 10)].concat());
        too_large(pairs.collect(), "362880");
    }

    /// Past the images memory allows, a group that is not listed whole is refused
    #[test]
    fn the_factors_together_have_a_limit() {
        let eights = |n: usize| (0..n).flat_map(|i| swaps(8 * i..8 * i + 8)).collect();
        assert_eq!(MAX_FACTOR_IMAGES / (MAX_GROUP * 8), 52);
        let refused = group(eights(53)).unwrap_err();
        let order = GroupOrder::product(std::iter::repeat_n(40_320, 53));
        assert_eq!(refused, SymmetryError::TooManyImages { order });
    }

    #[test]
    fn a_closure_keeps_the_deadline() {
        let late = SymmetryGroup::generated([swap(0, 1)], |&a| a, || true);
        assert_eq!(late, Err(SymmetryError::TimedOut));
    }

    #[test]
    fn support_follows_the_shape_of_a_value() {
        use FactorSupport::{Coupled, None as Fixed, Separable, Single};

        let [a, b] = [0, 1].map(Single);
        assert_eq!(FactorSupport::product([Fixed, a, a]), a);
        assert_eq!(FactorSupport::product([a, b]), Separable);
        assert_eq!(FactorSupport::product([a, Coupled]), Coupled);

        assert_eq!(FactorSupport::set([Fixed, a, a]), a);
        assert_eq!(FactorSupport::set([a, b, Fixed]), Separable);
        // a set of pairs `<<a, b>>`
        assert_eq!(FactorSupport::set([Separable]), Coupled);

        assert_eq!(FactorSupport::function([(a, Fixed), (b, Fixed)]), Separable);
        assert_eq!(FactorSupport::function([(a, a)]), a);
        // a function from one set to the other
        assert_eq!(FactorSupport::function([(a, b)]), Coupled);
        assert_eq!(FactorSupport::function([(a, Separable)]), Coupled);
        // a key that stays holds anything that may be taken apart
        assert_eq!(
            FactorSupport::function([(Fixed, Separable), (a, a)]),
            Separable
        );
        assert_eq!(FactorSupport::function([(Fixed, Coupled)]), Coupled);
        // a key of two factors, such as `f[<<a, b>>]`
        assert_eq!(FactorSupport::function([(Separable, Fixed)]), Coupled);
    }
}
