//! Single owner of `SYMMETRY` group decomposition, exact group order, and factor-separability.
//!
//! A `SYMMETRY` specification defines a set of bijections over model values. [`SymmetryGroup`]
//! partitions the moved atoms into connected components of generators: because generators in
//! distinct components have disjoint supports, they commute and the generated group is the exact
//! internal direct product $G = G_1 \times \dots \times G_k$.
//!
//! # Soundness invariant (Independence of Other Factors — IOF)
//!
//! Let $G = G_1 \times \dots \times G_k$ act on pairwise disjoint atom sets $A_1, \dots, A_k$.
//! On any state or value $v$ whose orbit $G \cdot v$ is totally ordered by TLC's `compareTo`
//! ($\le$), sequential factor-by-factor minimization
//!
//! $$s_0 = v, \qquad s_i = \min_{g_i \in G_i} g_i(s_{i-1})$$
//!
//! equals the unique global minimum $\min_{g \in G} g(v)$ whenever **IOF** holds: for every
//! factor $i$, every $g_i, g_i' \in G_i$, and every $h, h' \in \prod_{j \ne i} G_j$,
//!
//! $$(g_i h)(v) \le (g_i' h)(v) \iff (g_i h')(v) \le (g_i' h')(v).$$
//!
//! Proof: let $g_i^* \in G_i$ achieve $s_i = g_i^*(s_{i-1})$, so $s_k = (g_1^* \cdots g_k^*)(v)$.
//! For any $g = g_1 \cdots g_k \in G$, step $i$ chose $g_i^*$ with
//! $(g_i^* h_i)(v) \le (g_i h_i)(v)$ for $h_i = g_1^* \cdots g_{i-1}^*$. By IOF, replacing $h_i$
//! with $h_i' = g_1 \cdots g_{i-1} g_{i+1}^* \cdots g_k^*$ yields
//! $(g_1 \cdots g_{i-1} g_i^* g_{i+1}^* \cdots g_k^*)(v) \le (g_1 \cdots g_i g_{i+1}^* \cdots g_k^*)(v)$.
//! Chaining $i = 1 \dots k$ by transitivity gives $s_k \le g(v)$ for every $g \in G$.
//!
//! [`FactorSupport`] is the single decision lattice certifying IOF for both runtime values in
//! `warpspec-interp` and static state layouts in `warpspec-gen`. Any variant other than
//! [`FactorSupport::Coupled`] proves IOF; [`FactorSupport::Coupled`] requires whole-group
//! canonicalization (when the exact order is at most [`MAX_GROUP`]) or a typed refusal naming
//! the exact [`GroupOrder`].

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::hash::Hash;

use warpspec_value::canon::{CanonValue, Node};

/// Maximum whole-group order, single-factor order, and sum of non-identity factor permutations
/// enumerated by WarpSpec.
pub const MAX_GROUP: usize = 40_320;

/// Base for arbitrary-precision decimal [`GroupOrder`] limbs.
const ORDER_BASE: u64 = 1_000_000_000;

/// Exact non-negative integer order of a finite permutation group, stored in little-endian
/// base-$10^9$ limbs so orders past 64 bits format accurately without overflow.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GroupOrder {
    limbs: Vec<u32>,
}

impl GroupOrder {
    /// Order 1 (the trivial group).
    pub fn one() -> Self {
        Self { limbs: vec![1] }
    }

    /// Exact order from a `usize`.
    pub fn from_usize(mut n: usize) -> Self {
        if n == 0 {
            return Self { limbs: vec![0] };
        }
        let mut limbs = Vec::new();
        while n > 0 {
            limbs.push((n % ORDER_BASE as usize) as u32);
            n /= ORDER_BASE as usize;
        }
        Self { limbs }
    }

    /// Multiplies `self` in place by `rhs`.
    pub fn mul_assign_usize(&mut self, rhs: usize) {
        self.mul_assign_order(&Self::from_usize(rhs));
    }

    /// Multiplies `self` in place by `rhs`.
    pub fn mul_assign_order(&mut self, rhs: &Self) {
        if (self.limbs.len() == 1 && self.limbs[0] == 0)
            || (rhs.limbs.len() == 1 && rhs.limbs[0] == 0)
        {
            self.limbs.clear();
            self.limbs.push(0);
            return;
        }
        let mut out = vec![0u64; self.limbs.len() + rhs.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &b) in rhs.limbs.iter().enumerate() {
                let prod = u64::from(a) * u64::from(b) + out[i + j] + carry;
                out[i + j] = prod % ORDER_BASE;
                carry = prod / ORDER_BASE;
            }
            let mut k = i + rhs.limbs.len();
            while carry > 0 {
                let sum = out[k] + carry;
                out[k] = sum % ORDER_BASE;
                carry = sum / ORDER_BASE;
                k += 1;
            }
        }
        while out.len() > 1 && out.last() == Some(&0) {
            out.pop();
        }
        self.limbs = out.into_iter().map(|v| v as u32).collect();
    }

    /// Exact value if it fits in `usize`.
    pub fn as_usize(&self) -> Option<usize> {
        let mut acc = 0usize;
        for &limb in self.limbs.iter().rev() {
            acc = acc
                .checked_mul(ORDER_BASE as usize)?
                .checked_add(limb as usize)?;
        }
        Some(acc)
    }

    /// Whether this order is at most `limit`.
    pub fn fits_within(&self, limit: usize) -> bool {
        self.as_usize().is_some_and(|n| n <= limit)
    }
}

impl Ord for GroupOrder {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.limbs.len().cmp(&other.limbs.len()).then_with(|| {
            for (&a, &b) in self.limbs.iter().rev().zip(other.limbs.iter().rev()) {
                match a.cmp(&b) {
                    std::cmp::Ordering::Equal => {}
                    ord => return ord,
                }
            }
            std::cmp::Ordering::Equal
        })
    }
}

impl PartialOrd for GroupOrder {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for GroupOrder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some((&msb, rest)) = self.limbs.split_last() else {
            return f.write_str("0");
        };
        write!(f, "{msb}")?;
        for &limb in rest.iter().rev() {
            write!(f, "{limb:09}")?;
        }
        Ok(())
    }
}

/// Typed refusal reasons for `SYMMETRY` groups.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SymmetryError {
    /// A member is not a bijection of its domain onto itself.
    NotPermutation,
    /// More moved atoms than the `u16` index representation holds.
    TooManyAtoms { count: usize, limit: usize },
    /// A single indecomposable component has more than `limit` permutations.
    GroupTooLarge { order: GroupOrder, limit: usize },
    /// The sum of non-identity permutations across factors exceeds `limit`.
    FactorSumTooLarge {
        order: GroupOrder,
        factor_members: usize,
        limit: usize,
    },
    /// A state or layout couples independent factors and the whole group exceeds `limit`.
    CoupledGroupTooLarge { order: GroupOrder, limit: usize },
    /// Closing or sizing the group passed the deadline.
    TimedOut,
}

impl fmt::Display for SymmetryError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NotPermutation => {
                f.write_str("a SYMMETRY member that is not a permutation of its domain")
            }
            Self::TooManyAtoms { count, limit } => {
                write!(f, "a SYMMETRY over {count} model values, past the {limit} limit")
            }
            Self::GroupTooLarge { order, limit } => write!(
                f,
                "a SYMMETRY whose group has {order} permutations, exceeding the limit of {limit}"
            ),
            Self::FactorSumTooLarge {
                order,
                factor_members,
                limit,
            } => write!(
                f,
                "a SYMMETRY whose group has {order} permutations ({factor_members} factor \
                 permutations, exceeding the limit of {limit})"
            ),
            Self::CoupledGroupTooLarge { order, limit } => write!(
                f,
                "a SYMMETRY whose group has {order} permutations couples independent factors \
                 and exceeds the whole-group limit of {limit}"
            ),
            Self::TimedOut => f.write_str("closing the SYMMETRY passed the time limit"),
        }
    }
}

impl std::error::Error for SymmetryError {}

/// One independent factor of a direct-product symmetry group.
///
/// Every non-identity member `m` in `members` is a bijection on `0..atoms.len()` where
/// `m[i] = j` means `atoms[i] -> atoms[j]`. Together with the identity, `members` is closed
/// under composition, and `generators` indexes a generating subset of `members`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Factor<T> {
    atoms: Vec<T>,
    members: Vec<Box<[u16]>>,
    generators: Vec<usize>,
}

impl<T> Factor<T> {
    /// Moved atoms of this factor, in canonical rank order.
    pub fn atoms(&self) -> &[T] {
        &self.atoms
    }

    /// Non-identity permutations of `0..self.atoms().len()`.
    pub fn members(&self) -> &[Box<[u16]>] {
        &self.members
    }

    /// Indices into [`Self::members`] that generate this factor.
    pub fn generators(&self) -> &[usize] {
        &self.generators
    }

    /// Exact order of this factor (including the identity).
    pub fn order(&self) -> usize {
        self.members.len() + 1
    }

    /// Maps each moved atom, preserving the closed permutation tables and generator indices.
    pub fn try_map_atoms<U, E>(
        &self,
        mut f: impl FnMut(&T) -> Result<U, E>,
    ) -> Result<Factor<U>, E> {
        let atoms = self.atoms.iter().map(&mut f).collect::<Result<Vec<_>, _>>()?;
        Ok(Factor {
            atoms,
            members: self.members.clone(),
            generators: self.generators.clone(),
        })
    }
}

/// A finite symmetry group decomposed into its independent direct-product factors.
///
/// Invariants:
/// - Factors have pairwise disjoint moved atom sets, each with at least 2 atoms.
/// - Each factor has at most [`MAX_GROUP`] permutations (including the identity).
/// - The sum of non-identity permutations across all factors is at most [`MAX_GROUP`].
/// - `order` is the exact product of `factor.order()` across all factors.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymmetryGroup<T> {
    factors: Vec<Factor<T>>,
    order: GroupOrder,
}

impl<T> Default for SymmetryGroup<T> {
    fn default() -> Self {
        Self::empty()
    }
}

impl<T> SymmetryGroup<T> {
    /// The trivial group (no active symmetry).
    pub fn empty() -> Self {
        Self {
            factors: Vec::new(),
            order: GroupOrder::one(),
        }
    }

    /// Whether the group moves no atoms.
    pub fn is_empty(&self) -> bool {
        self.factors.is_empty()
    }

    /// Whether the group splits into two or more independent factors.
    pub fn is_factored(&self) -> bool {
        self.factors.len() > 1
    }

    /// The independent direct-product factors.
    pub fn factors(&self) -> &[Factor<T>] {
        &self.factors
    }

    /// Exact total order of the group (including the identity), valid even past 64 bits.
    pub fn order(&self) -> &GroupOrder {
        &self.order
    }

    /// Whether the whole Cartesian product fits within [`MAX_GROUP`].
    pub fn fits_whole(&self) -> bool {
        self.order.fits_within(MAX_GROUP)
    }

    /// Exact count of non-identity whole-group members when [`Self::fits_whole`] is true.
    pub fn whole_non_identity_len(&self) -> Option<usize> {
        self.fits_whole()
            .then(|| self.order.as_usize().map(|n| n.saturating_sub(1)))
            .flatten()
    }

    /// Sum of non-identity permutations across all factors.
    pub fn total_factor_members(&self) -> usize {
        self.factors.iter().map(|f| f.members.len()).sum()
    }

    /// Total number of moved atoms across all factors.
    pub fn total_atoms(&self) -> usize {
        self.factors.iter().map(|f| f.atoms.len()).sum()
    }

    /// Maps every moved atom across all factors without re-closing the group.
    pub fn try_map_atoms<U, E>(
        &self,
        mut f: impl FnMut(&T) -> Result<U, E>,
    ) -> Result<SymmetryGroup<U>, E> {
        let factors = self
            .factors
            .iter()
            .map(|factor| factor.try_map_atoms(&mut f))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(SymmetryGroup {
            factors,
            order: self.order.clone(),
        })
    }

    /// Infallible variant of [`Self::try_map_atoms`].
    pub fn map_atoms<U>(&self, mut f: impl FnMut(&T) -> U) -> SymmetryGroup<U> {
        let Ok(mapped) = self.try_map_atoms::<U, std::convert::Infallible>(|a| Ok(f(a)));
        mapped
    }
}

impl<T: Clone> SymmetryGroup<T> {
    /// Expands the whole Cartesian product when [`Self::fits_whole`] holds, returning all
    /// moved atoms (in factor order) and all non-identity whole-group permutations.
    pub fn expand_whole(&self) -> Option<(Vec<T>, Vec<Box<[u16]>>)> {
        if !self.fits_whole() {
            return None;
        }
        if self.factors.is_empty() {
            return Some((Vec::new(), Vec::new()));
        }
        if self.factors.len() == 1 {
            let f = &self.factors[0];
            return Some((f.atoms.clone(), f.members.clone()));
        }
        let total = self.total_atoms();
        if total > usize::from(u16::MAX) {
            return None;
        }
        let mut all_atoms = Vec::with_capacity(total);
        let mut offsets = Vec::with_capacity(self.factors.len());
        for f in &self.factors {
            offsets.push(all_atoms.len());
            all_atoms.extend(f.atoms.iter().cloned());
        }
        let order = self.order.as_usize()?;
        let mut all: Vec<Box<[u16]>> = Vec::with_capacity(order);
        all.push((0..total as u16).collect());
        for (factor, off) in self.factors.iter().zip(offsets) {
            let prev_len = all.len();
            let off_u16 = off as u16;
            for m in &factor.members {
                for idx in 0..prev_len {
                    let mut next = all[idx].clone();
                    for (local, &img) in m.iter().enumerate() {
                        next[off + local] = off_u16 + img;
                    }
                    all.push(next);
                }
            }
        }
        all.remove(0);
        Some((all_atoms, all))
    }

    /// Expands the whole group into moved-pair lists when [`Self::fits_whole`] holds.
    pub fn whole_moves(&self) -> Option<Vec<Vec<(T, T)>>> {
        let (atoms, members) = self.expand_whole()?;
        Some(
            members
                .into_iter()
                .map(|m| {
                    m.iter()
                        .enumerate()
                        .filter_map(|(i, &j)| {
                            (i != usize::from(j))
                                .then(|| (atoms[i].clone(), atoms[usize::from(j)].clone()))
                        })
                        .collect()
                })
                .collect(),
        )
    }
}

impl<T: Eq + Hash + Clone> SymmetryGroup<T> {
    /// Builds the factored symmetry group generated by `generators`.
    ///
    /// Each entry in `generators` is the graph `(from, to)` of a bijection on its domain.
    /// `rank` provides a deterministic total key without triggering TLC's uncertain-order flag.
    pub fn from_generators(
        generators: impl IntoIterator<Item = Vec<(T, T)>>,
        rank: impl Fn(&T) -> usize,
        past_deadline: impl Fn() -> bool,
    ) -> Result<Self, SymmetryError> {
        let mut cleaned: Vec<Vec<(T, T)>> = Vec::new();
        let mut atom_set: HashSet<T> = HashSet::new();
        for raw in generators {
            if !is_bijection(&raw) {
                return Err(SymmetryError::NotPermutation);
            }
            let moved: Vec<(T, T)> = raw.into_iter().filter(|(a, b)| a != b).collect();
            if moved.is_empty() {
                continue;
            }
            for (a, _) in &moved {
                atom_set.insert(a.clone());
            }
            cleaned.push(moved);
        }
        if cleaned.is_empty() {
            return Ok(Self::empty());
        }
        let mut all_atoms: Vec<T> = atom_set.into_iter().collect();
        all_atoms.sort_by_key(&rank);
        if all_atoms.len() > usize::from(u16::MAX) {
            return Err(SymmetryError::TooManyAtoms {
                count: all_atoms.len(),
                limit: usize::from(u16::MAX),
            });
        }
        let atom_idx: HashMap<T, usize> = all_atoms
            .iter()
            .enumerate()
            .map(|(i, a)| (a.clone(), i))
            .collect();

        // Connected components over moved atoms: generators sharing any moved atom belong to
        // the same component; disjoint components commute and form a direct product.
        let mut dsu = DisjointSet::new(all_atoms.len());
        let mut indexed_gens: Vec<Vec<(usize, usize)>> = Vec::with_capacity(cleaned.len());
        for moved in &cleaned {
            let mut pairs = Vec::with_capacity(moved.len());
            let first = atom_idx[&moved[0].0];
            for (a, b) in moved {
                let ia = atom_idx[a];
                let ib = atom_idx[b];
                dsu.union(first, ia);
                dsu.union(first, ib);
                pairs.push((ia, ib));
            }
            indexed_gens.push(pairs);
        }

        // Group atoms and generators by component root, ordered by smallest atom index.
        let mut comp_atoms: HashMap<usize, Vec<usize>> = HashMap::new();
        for i in 0..all_atoms.len() {
            comp_atoms.entry(dsu.find(i)).or_default().push(i);
        }
        let mut comp_roots: Vec<usize> = comp_atoms.keys().copied().collect();
        comp_roots.sort_by_key(|r| comp_atoms[r][0]);
        let root_to_comp: HashMap<usize, usize> = comp_roots
            .iter()
            .enumerate()
            .map(|(ci, &r)| (r, ci))
            .collect();

        let mut comp_gens: Vec<Vec<Box<[u16]>>> = vec![Vec::new(); comp_roots.len()];
        let mut local_of = vec![0u16; all_atoms.len()];
        let mut factor_atoms_lists: Vec<Vec<T>> = Vec::with_capacity(comp_roots.len());
        for &r in &comp_roots {
            let globals = &comp_atoms[&r];
            let mut local_atoms = Vec::with_capacity(globals.len());
            for (loc, &g) in globals.iter().enumerate() {
                local_of[g] = loc as u16;
                local_atoms.push(all_atoms[g].clone());
            }
            factor_atoms_lists.push(local_atoms);
        }
        for pairs in indexed_gens {
            let ci = root_to_comp[&dsu.find(pairs[0].0)];
            let deg = factor_atoms_lists[ci].len();
            let mut perm: Vec<u16> = (0..deg as u16).collect();
            for (ia, ib) in pairs {
                perm[usize::from(local_of[ia])] = local_of[ib];
            }
            comp_gens[ci].push(perm.into_boxed_slice());
        }

        let mut factors: Vec<Factor<T>> = Vec::with_capacity(comp_roots.len());
        let mut total_order = GroupOrder::one();
        let mut total_factor_members = 0usize;
        let mut overflow_single = false;
        let mut overflow_sum = false;

        for (ci, (local_atoms, gens)) in factor_atoms_lists.into_iter().zip(comp_gens).enumerate() {
            let deg = local_atoms.len();
            if overflow_single || overflow_sum {
                let order = exact_component_order(deg, &gens, &past_deadline)?;
                total_order.mul_assign_order(&order);
                if !order.fits_within(MAX_GROUP) {
                    overflow_single = true;
                }
                if let Some(n) = order.as_usize() {
                    total_factor_members = total_factor_members.saturating_add(n.saturating_sub(1));
                } else {
                    total_factor_members = usize::MAX;
                }
                continue;
            }
            match close_component(deg, &gens, MAX_GROUP, &past_deadline)? {
                ComponentClosure::Closed {
                    members,
                    generators,
                } => {
                    let order_usize = members.len() + 1;
                    total_order.mul_assign_usize(order_usize);
                    total_factor_members = total_factor_members.saturating_add(members.len());
                    if total_factor_members > MAX_GROUP {
                        overflow_sum = true;
                        let _ = ci;
                    } else {
                        factors.push(Factor {
                            atoms: local_atoms,
                            members,
                            generators,
                        });
                    }
                }
                ComponentClosure::ExceedsLimit => {
                    let order = exact_component_order(deg, &gens, &past_deadline)?;
                    total_order.mul_assign_order(&order);
                    overflow_single = true;
                }
            }
        }

        if overflow_single {
            return Err(SymmetryError::GroupTooLarge {
                order: total_order,
                limit: MAX_GROUP,
            });
        }
        if overflow_sum {
            return Err(SymmetryError::FactorSumTooLarge {
                order: total_order,
                factor_members: total_factor_members,
                limit: MAX_GROUP,
            });
        }
        Ok(Self {
            factors,
            order: total_order,
        })
    }
}

/// How a TLA+ value or static variable representation depends on the factors of a
/// [`SymmetryGroup`] under TLC's `compareTo` order.
///
/// Every variant except [`Self::Coupled`] certifies Independence of Other Factors (IOF), under
/// which sequential factor-by-factor minimization produces the exact whole-group TLC minimum.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FactorSupport {
    /// Touches no atom moved by any factor.
    None,
    /// Touches atoms of exactly one factor `i`.
    Single(usize),
    /// Touches atoms of two or more factors while satisfying IOF.
    Separable,
    /// May couple two or more factors across a set or function, violating IOF (or is opaque).
    Coupled,
}

impl FactorSupport {
    /// Support of a single scalar/model atom given its factor index, if moved.
    pub const fn atom(factor: Option<usize>) -> Self {
        match factor {
            None => Self::None,
            Some(i) => Self::Single(i),
        }
    }

    /// Whether sequential factor-by-factor canonicalization is sound for this support.
    pub const fn is_separable(self) -> bool {
        !matches!(self, Self::Coupled)
    }

    /// Combines ordered parts compared lexicographically (state vectors, tuples, sequences,
    /// records): lexicographic order preserves IOF unconditionally.
    pub fn product(parts: impl IntoIterator<Item = Self>) -> Self {
        let mut acc = Self::None;
        for part in parts {
            acc = match (acc, part) {
                (Self::Coupled, _) | (_, Self::Coupled) => return Self::Coupled,
                (Self::None, x) | (x, Self::None) => x,
                (Self::Single(a), Self::Single(b)) if a == b => Self::Single(a),
                (Self::Single(_), Self::Single(_))
                | (Self::Separable, _)
                | (_, Self::Separable) => Self::Separable,
            };
        }
        acc
    }

    /// Joins possible runtime alternatives of one scalar/variant slot (e.g. `VarRepr::Enum`).
    pub fn union_of_alternatives(alts: impl IntoIterator<Item = Self>) -> Self {
        Self::product(alts)
    }

    /// Support of a set whose elements have supports `elems`.
    ///
    /// By the Symmetric-Difference Lemma, a set satisfies IOF when every element depends on at
    /// most one factor (`None` or `Single(i)`), because elements of factor `i` stay disjoint from
    /// elements of other factors under every permutation. Any element with support across two or
    /// more factors (e.g. `<<a, b>>` or `{a, b}`) can couple factors in sorted set comparison.
    pub fn set(elems: impl IntoIterator<Item = Self>) -> Self {
        let mut acc = Self::None;
        for elem in elems {
            match elem {
                Self::None => {}
                Self::Single(i) => {
                    acc = match acc {
                        Self::None => Self::Single(i),
                        Self::Single(j) if j == i => Self::Single(i),
                        Self::Single(_) | Self::Separable => Self::Separable,
                        Self::Coupled => return Self::Coupled,
                    };
                }
                Self::Separable | Self::Coupled => return Self::Coupled,
            }
        }
        acc
    }

    /// Support of a function given `(key_support, value_support)` for each entry (or domain
    /// member and static range).
    ///
    /// TLC compares domains as sets, then values in ascending domain order:
    /// - Every key must have support of size at most 1 (`None` or `Single(i)`).
    /// - A fixed key (`None`) may map to any IOF value (`None`, `Single(_)`, `Separable`).
    /// - A moving key (`Single(i)`) may only map to `None` or `Single(i)`: mapping a factor-`i`
    ///   key to a value touching another factor couples the factors.
    pub fn function(entries: impl IntoIterator<Item = (Self, Self)>) -> Self {
        let mut acc = Self::None;
        for (k, v) in entries {
            let entry = match (k, v) {
                (Self::Coupled | Self::Separable, _) | (_, Self::Coupled) => return Self::Coupled,
                (Self::None, val) => val,
                (Self::Single(i), Self::None) => Self::Single(i),
                (Self::Single(i), Self::Single(j)) if i == j => Self::Single(i),
                (Self::Single(_), Self::Single(_) | Self::Separable) => return Self::Coupled,
            };
            acc = Self::product([acc, entry]);
        }
        acc
    }

    /// Computes the exact [`FactorSupport`] of a canonical value given a lookup from model-value
    /// [`CanonValue`] to its factor index.
    pub fn of_canon(v: &CanonValue, factor_of: &impl Fn(&CanonValue) -> Option<usize>) -> Self {
        match v.node() {
            Node::Bool(_) | Node::Int(_) | Node::Str(_) => Self::None,
            Node::Model(_) => Self::atom(factor_of(v)),
            Node::Set(xs) => Self::set(xs.iter().map(|x| Self::of_canon(x, factor_of))),
            Node::Seq(xs) => Self::product(xs.iter().map(|x| Self::of_canon(x, factor_of))),
            Node::Rec(fs) => Self::product(fs.iter().map(|(_, x)| Self::of_canon(x, factor_of))),
            Node::Fun(kv) => Self::function(
                kv.iter()
                    .map(|(k, x)| (Self::of_canon(k, factor_of), Self::of_canon(x, factor_of))),
            ),
        }
    }
}

fn is_bijection<T: Eq + Hash>(pairs: &[(T, T)]) -> bool {
    let mut keys: HashSet<&T> = HashSet::with_capacity(pairs.len());
    for (k, _) in pairs {
        if !keys.insert(k) {
            return false;
        }
    }
    let mut vals: HashSet<&T> = HashSet::with_capacity(pairs.len());
    for (_, v) in pairs {
        if !keys.contains(v) || !vals.insert(v) {
            return false;
        }
    }
    vals.len() == keys.len()
}

struct DisjointSet {
    parent: Vec<usize>,
}

impl DisjointSet {
    fn new(n: usize) -> Self {
        Self {
            parent: (0..n).collect(),
        }
    }

    fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            self.parent[x] = self.parent[self.parent[x]];
            x = self.parent[x];
        }
        x
    }

    fn union(&mut self, a: usize, b: usize) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra != rb {
            self.parent[rb] = ra;
        }
    }
}

fn is_identity(p: &[u16]) -> bool {
    p.iter().enumerate().all(|(i, &v)| usize::from(v) == i)
}

/// `p` after `q`: `(p ∘ q)[x] = p[q[x]]`.
fn compose(p: &[u16], q: &[u16]) -> Box<[u16]> {
    q.iter().map(|&i| p[usize::from(i)]).collect()
}

fn invert(p: &[u16]) -> Box<[u16]> {
    let mut inv = vec![0u16; p.len()];
    for (i, &v) in p.iter().enumerate() {
        inv[usize::from(v)] = i as u16;
    }
    inv.into_boxed_slice()
}

enum ComponentClosure {
    Closed {
        members: Vec<Box<[u16]>>,
        generators: Vec<usize>,
    },
    ExceedsLimit,
}

fn close_component(
    deg: usize,
    raw_gens: &[Box<[u16]>],
    limit: usize,
    past_deadline: &impl Fn() -> bool,
) -> Result<ComponentClosure, SymmetryError> {
    let mut seen: HashSet<Box<[u16]>> = HashSet::with_capacity(raw_gens.len());
    let mut all: Vec<Box<[u16]>> = Vec::with_capacity(raw_gens.len());
    for g in raw_gens {
        if is_identity(g) {
            continue;
        }
        if seen.insert(g.clone()) {
            if all.len() + 2 > limit {
                return Ok(ComponentClosure::ExceedsLimit);
            }
            all.push(g.clone());
        }
    }
    let full = (1..=deg).try_fold(1usize, usize::checked_mul);
    if full == Some(all.len() + 1) {
        let generators = extract_symmetric_generators(deg, &all);
        return Ok(ComponentClosure::Closed {
            members: all,
            generators,
        });
    }

    let gens = all.clone();
    let mut frontier = all.clone();
    while !frontier.is_empty() {
        let mut next = Vec::new();
        for p in &frontier {
            if past_deadline() {
                return Err(SymmetryError::TimedOut);
            }
            for g in &gens {
                let pg = compose(g, p);
                if !is_identity(&pg) && seen.insert(pg.clone()) {
                    if all.len() + 2 > limit {
                        return Ok(ComponentClosure::ExceedsLimit);
                    }
                    all.push(pg.clone());
                    next.push(pg);
                }
            }
        }
        frontier = next;
    }
    let generators = extract_generators(deg, &all);
    Ok(ComponentClosure::Closed {
        members: all,
        generators,
    })
}

/// Extracts the `deg - 1` adjacent transpositions from a full symmetric group $S_{\text{deg}}$.
fn extract_symmetric_generators(deg: usize, members: &[Box<[u16]>]) -> Vec<usize> {
    let mut out = Vec::with_capacity(deg.saturating_sub(1));
    let mut target: Vec<u16> = (0..deg as u16).collect();
    for i in 0..deg.saturating_sub(1) {
        target.swap(i, i + 1);
        if let Some(pos) = members.iter().position(|m| &**m == target.as_slice()) {
            out.push(pos);
        }
        target.swap(i, i + 1);
    }
    if out.len() == deg.saturating_sub(1) {
        out
    } else {
        extract_generators(deg, members)
    }
}

/// Extracts a compact generating subset of a closed non-identity member list.
fn extract_generators(deg: usize, members: &[Box<[u16]>]) -> Vec<usize> {
    let id: Box<[u16]> = (0..deg as u16).collect();
    let mut made: HashSet<Box<[u16]>> = HashSet::from([id]);
    let mut out = Vec::new();
    for (k, m) in members.iter().enumerate() {
        if made.contains(m) {
            continue;
        }
        out.push(k);
        let mut frontier: Vec<Box<[u16]>> = made.iter().cloned().collect();
        while let Some(p) = frontier.pop() {
            for &g in &out {
                let q = compose(&members[g], &p);
                if made.insert(q.clone()) {
                    frontier.push(q);
                }
            }
        }
        if made.len() == members.len() + 1 {
            break;
        }
    }
    out
}

/// One level of a deterministic Schreier-Sims stabilizer chain.
struct BsgsLevel {
    base: u16,
    gens: Vec<Box<[u16]>>,
    inv_gens: Vec<Box<[u16]>>,
    /// Number of leading entries of `orbit` already paired with each generator in `gens`.
    tested_up_to: Vec<usize>,
    orbit: Vec<u16>,
    /// Schreier tree: for each point `pt` in `orbit`, `Some((parent, gen_idx))` where
    /// `gens[gen_idx][parent] == pt`, or `Some((base, usize::MAX))` for `base`.
    tree: Vec<Option<(u16, usize)>>,
}

impl BsgsLevel {
    fn new(deg: usize, base: u16) -> Self {
        let mut tree = vec![None; deg];
        tree[usize::from(base)] = Some((base, usize::MAX));
        Self {
            base,
            gens: Vec::new(),
            inv_gens: Vec::new(),
            tested_up_to: Vec::new(),
            orbit: vec![base],
            tree,
        }
    }

    fn add_gen(&mut self, g: Box<[u16]>) {
        if self.gens.iter().any(|existing| existing == &g) {
            return;
        }
        let inv = invert(&g);
        self.gens.push(g);
        self.inv_gens.push(inv);
        self.tested_up_to.push(0);
        self.extend_orbit();
    }

    fn extend_orbit(&mut self) {
        let mut idx = 0;
        while idx < self.orbit.len() {
            let pt = self.orbit[idx];
            for (gi, g) in self.gens.iter().enumerate() {
                let img = g[usize::from(pt)];
                if self.tree[usize::from(img)].is_none() {
                    self.tree[usize::from(img)] = Some((pt, gi));
                    self.orbit.push(img);
                }
            }
            idx += 1;
        }
    }

    /// Reconstructs coset representative `u_pt` with `u_pt[base] == pt`.
    fn coset_rep(&self, deg: usize, pt: u16) -> Vec<u16> {
        let mut steps = Vec::new();
        let mut cur = pt;
        while cur != self.base {
            let (prev, gi) = self.tree[usize::from(cur)].expect("point in orbit");
            steps.push(gi);
            cur = prev;
        }
        let mut h: Vec<u16> = (0..deg as u16).collect();
        for &gi in steps.iter().rev() {
            let g = &self.gens[gi];
            for x in &mut h {
                *x = g[usize::from(*x)];
            }
        }
        h
    }

    /// Left-composes `h` in place with `u_img^{-1}` where `img = h[base]`, returning `false`
    /// if `img` is not yet in `self.orbit`.
    fn strip_in_place(&self, h: &mut [u16]) -> bool {
        let mut cur = h[usize::from(self.base)];
        if self.tree[usize::from(cur)].is_none() {
            return false;
        }
        while cur != self.base {
            let (prev, gi) = self.tree[usize::from(cur)].expect("point in orbit");
            let inv = &self.inv_gens[gi];
            for x in h.iter_mut() {
                *x = inv[usize::from(*x)];
            }
            cur = prev;
        }
        true
    }
}

/// Computes the exact order of `⟨gens⟩` on `0..deg` via deterministic Schreier-Sims.
fn exact_component_order(
    deg: usize,
    gens: &[Box<[u16]>],
    past_deadline: &impl Fn() -> bool,
) -> Result<GroupOrder, SymmetryError> {
    let mut levels: Vec<BsgsLevel> = Vec::new();

    let sift = |levels: &[BsgsLevel], mut h: Vec<u16>, start: usize| -> Option<(usize, Box<[u16]>)> {
        for (idx, level) in levels.iter().enumerate().skip(start) {
            if !level.strip_in_place(&mut h) {
                return Some((idx, h.into_boxed_slice()));
            }
        }
        if is_identity(&h) {
            None
        } else {
            Some((levels.len(), h.into_boxed_slice()))
        }
    };

    let add_strong = |levels: &mut Vec<BsgsLevel>, j: usize, g: Box<[u16]>| {
        if j == levels.len() {
            let base = g
                .iter()
                .enumerate()
                .find_map(|(x, &img)| (usize::from(img) != x).then_some(x as u16))
                .expect("non-identity residue moves a point");
            levels.push(BsgsLevel::new(deg, base));
        }
        for level in levels.iter_mut().take(j + 1) {
            level.add_gen(g.clone());
        }
    };

    for g in gens {
        if past_deadline() {
            return Err(SymmetryError::TimedOut);
        }
        if is_identity(g) {
            continue;
        }
        if let Some((j, residue)) = sift(&levels, g.to_vec(), 0) {
            add_strong(&mut levels, j, residue);
            let mut i = j;
            loop {
                if past_deadline() {
                    return Err(SymmetryError::TimedOut);
                }
                let mut found = None;
                let orbit_len = levels[i].orbit.len();
                let gen_count = levels[i].gens.len();
                'scan: for gi in 0..gen_count {
                    let start_pt = levels[i].tested_up_to[gi];
                    for oi in start_pt..orbit_len {
                        let pt = levels[i].orbit[oi];
                        let img = levels[i].gens[gi][usize::from(pt)];
                        if levels[i].tree[usize::from(img)] == Some((pt, gi)) {
                            continue;
                        }
                        let mut h = levels[i].coset_rep(deg, pt);
                        let g_ref = &levels[i].gens[gi];
                        for x in &mut h {
                            *x = g_ref[usize::from(*x)];
                        }
                        if let Some(res) = sift(&levels, h, i) {
                            levels[i].tested_up_to[gi] = oi + 1;
                            found = Some(res);
                            break 'scan;
                        }
                    }
                    levels[i].tested_up_to[gi] = orbit_len;
                }
                if let Some((next_j, next_res)) = found {
                    add_strong(&mut levels, next_j, next_res);
                    i = next_j;
                } else if i == 0 {
                    break;
                } else {
                    i -= 1;
                }
            }
        }
    }

    let mut order = GroupOrder::one();
    for level in &levels {
        order.mul_assign_usize(level.orbit.len());
    }
    Ok(order)
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_value::canon::{NameTable, Tree};

    fn swap(a: usize, b: usize) -> Vec<(usize, usize)> {
        vec![(a, b), (b, a)]
    }

    fn cycle(xs: &[usize]) -> Vec<(usize, usize)> {
        xs.iter()
            .enumerate()
            .map(|(i, &a)| (a, xs[(i + 1) % xs.len()]))
            .collect()
    }

    #[test]
    fn group_order_handles_values_past_64_bits() {
        let mut two_64 = GroupOrder::one();
        for _ in 0..64 {
            two_64.mul_assign_usize(2);
        }
        assert_eq!(two_64.to_string(), "18446744073709551616");
        assert_eq!(two_64.as_usize(), None);
        assert!(!two_64.fits_within(MAX_GROUP));

        let mut fact_21 = GroupOrder::one();
        for k in 1..=21 {
            fact_21.mul_assign_usize(k);
        }
        assert_eq!(fact_21.to_string(), "51090942171709440000");
        assert!(fact_21 > two_64);
    }

    #[test]
    fn factors_disjoint_components_and_reports_exact_order_past_64_bits() {
        // 64 independent swapped pairs: order 2^64, 64 factors, 64 non-identity factor members
        let gens: Vec<_> = (0..64).map(|i| swap(2 * i, 2 * i + 1)).collect();
        let group = SymmetryGroup::from_generators(gens, |&a| a, || false).unwrap();
        assert_eq!(group.factors().len(), 64);
        assert_eq!(group.total_factor_members(), 64);
        assert_eq!(group.order().to_string(), "18446744073709551616");
        assert!(!group.fits_whole());
        assert_eq!(group.expand_whole(), None);
    }

    #[test]
    fn overlapping_sets_and_coupled_generators_stay_one_component() {
        // S3({0,1,2}) U S3({2,3,4}) -> S5 (order 120, single factor)
        let gens = vec![swap(0, 1), swap(1, 2), swap(2, 3), swap(3, 4)];
        let group = SymmetryGroup::from_generators(gens, |&a| a, || false).unwrap();
        assert_eq!(group.factors().len(), 1);
        assert_eq!(group.order().to_string(), "120");
        assert!(group.fits_whole());

        // Single generator moving two pairs together: (0 1)(2 3), order 2, single factor
        let coupled = vec![vec![(0, 1), (1, 0), (2, 3), (3, 2)]];
        let group = SymmetryGroup::from_generators(coupled, |&a| a, || false).unwrap();
        assert_eq!(group.factors().len(), 1);
        assert_eq!(group.order().to_string(), "2");
        assert_eq!(group.factors()[0].atoms(), &[0, 1, 2, 3]);
    }

    #[test]
    fn oversize_single_component_reports_exact_order_via_schreier_sims() {
        // S9 -> 362880
        let s9: Vec<_> = (0..8).map(|i| swap(i, i + 1)).collect();
        let err = SymmetryGroup::from_generators(s9, |&a| a, || false).unwrap_err();
        assert_eq!(
            err,
            SymmetryError::GroupTooLarge {
                order: GroupOrder::from_usize(362_880),
                limit: MAX_GROUP,
            }
        );

        // S21 -> 51090942171709440000 (> 2^64)
        let s21: Vec<_> = (0..20).map(|i| swap(i, i + 1)).collect();
        let err = SymmetryGroup::from_generators(s21, |&a| a, || false).unwrap_err();
        assert_eq!(
            err.to_string(),
            "a SYMMETRY whose group has 51090942171709440000 permutations, exceeding the limit of 40320"
        );

        // Alternating group A9 -> 9!/2 = 181440
        let a9: Vec<_> = (0..7).map(|i| cycle(&[i, i + 1, i + 2])).collect();
        let err = SymmetryGroup::from_generators(a9, |&a| a, || false).unwrap_err();
        assert_eq!(
            err,
            SymmetryError::GroupTooLarge {
                order: GroupOrder::from_usize(181_440),
                limit: MAX_GROUP,
            }
        );
    }

    #[test]
    fn factor_sum_limit_and_largest_product_orders() {
        // S8 x S2: 40319 + 1 = 40320 factor members (accepted), total order 80640
        let mut gens: Vec<_> = (0..7).map(|i| swap(i, i + 1)).collect();
        gens.push(swap(8, 9));
        let group = SymmetryGroup::from_generators(gens, |&a| a, || false).unwrap();
        assert_eq!(group.factors().len(), 2);
        assert_eq!(group.total_factor_members(), 40_320);
        assert_eq!(group.order().to_string(), "80640");

        // S8 x S3: 40319 + 5 = 40324 > 40320 (refused with exact order 241920)
        let mut gens: Vec<_> = (0..7).map(|i| swap(i, i + 1)).collect();
        gens.push(swap(8, 9));
        gens.push(swap(9, 10));
        let err = SymmetryGroup::from_generators(gens, |&a| a, || false).unwrap_err();
        assert_eq!(
            err,
            SymmetryError::FactorSumTooLarge {
                order: GroupOrder::from_usize(241_920),
                factor_members: 40_324,
                limit: MAX_GROUP,
            }
        );
    }

    #[test]
    fn expand_whole_matches_cartesian_product_order() {
        // S3 x S2 = 12 (11 non-identity)
        let gens = vec![swap(0, 1), swap(1, 2), swap(3, 4)];
        let group = SymmetryGroup::from_generators(gens, |&a| a, || false).unwrap();
        assert_eq!(group.factors().len(), 2);
        assert_eq!(group.order().as_usize(), Some(12));
        let (atoms, whole) = group.expand_whole().unwrap();
        assert_eq!(atoms, [0, 1, 2, 3, 4]);
        assert_eq!(whole.len(), 11);
        let uniq: HashSet<_> = whole.iter().collect();
        assert_eq!(uniq.len(), 11);
    }

    #[test]
    fn factor_support_classifies_separable_and_coupled_values() {
        let names = NameTable::new(["a1", "a2", "b1", "b2", "k"]);
        let tree = Tree::new(names);
        let m = |n: &str| tree.model(tree.names().get(n).unwrap()).unwrap();
        let (a1, a2, b1, b2) = (m("a1"), m("a2"), m("b1"), m("b2"));
        let factor_of = |v: &CanonValue| -> Option<usize> {
            if *v == a1 || *v == a2 {
                Some(0)
            } else if *v == b1 || *v == b2 {
                Some(1)
            } else {
                None
            }
        };

        // Set of single-factor atoms is separable
        let set_atoms = tree.set(vec![a1.clone(), b1.clone()]).unwrap();
        assert_eq!(
            FactorSupport::of_canon(&set_atoms, &factor_of),
            FactorSupport::Separable
        );

        // Tuple of two factors is separable
        let pair = tree.seq(vec![a1.clone(), b1.clone()]).unwrap();
        assert_eq!(
            FactorSupport::of_canon(&pair, &factor_of),
            FactorSupport::Separable
        );

        // Set of cross-factor pairs is coupled
        let rel = tree.set(vec![pair]).unwrap();
        assert_eq!(
            FactorSupport::of_canon(&rel, &factor_of),
            FactorSupport::Coupled
        );

        // Function A -> B is coupled
        let f_ab = tree
            .function(vec![(a1.clone(), b1.clone()), (a2.clone(), b2.clone())])
            .unwrap();
        assert_eq!(
            FactorSupport::of_canon(&f_ab, &factor_of),
            FactorSupport::Coupled
        );

        // Function (A U B) -> Bool is separable
        let f_bool = tree
            .function(vec![
                (a1.clone(), tree.bool(true)),
                (b1.clone(), tree.bool(false)),
            ])
            .unwrap();
        assert_eq!(
            FactorSupport::of_canon(&f_bool, &factor_of),
            FactorSupport::Separable
        );

        // Function (1..2) -> (A U B) is separable
        let f_int = tree
            .function(vec![
                (tree.int(1), a1.clone()),
                (tree.int(2), b1.clone()),
            ])
            .unwrap();
        assert_eq!(
            FactorSupport::of_canon(&f_int, &factor_of),
            FactorSupport::Separable
        );
    }

    #[test]
    fn non_bijection_is_rejected() {
        let bad = vec![vec![(0usize, 0usize), (1, 0)]];
        assert_eq!(
            SymmetryGroup::from_generators(bad, |&a| a, || false),
            Err(SymmetryError::NotPermutation)
        );
    }
}
