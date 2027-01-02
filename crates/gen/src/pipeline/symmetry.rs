//! The compiler's view of the cfg's `SYMMETRY` group, backed by the single owner
//! [`warpspec_sema::symmetry::SymmetryGroup`].
//!
//! Startup builds and decomposes the group once in `warpspec-sema::symmetry`. [`Group::parse`]
//! checks the compiled-backend requirement that every member preserves model-value types, and
//! delegates closure, factor decomposition, exact order, and [`FactorSupport`] separability to
//! `warpspec-sema::symmetry`.

use std::cell::OnceCell;
use std::collections::{HashMap, HashSet};

use warpspec_sema::startup::CompilerInput;
use warpspec_sema::symmetry::{FactorSupport, GroupOrder, MAX_GROUP, SymmetryError, SymmetryGroup};
use warpspec_value::canon::{CanonValue, Node, OpError, Tree};

use crate::pipeline::schema::StateSchema;
use crate::pipeline::types::{DeclineReason, VarRepr};

/// The most entries the image table of a compiled model holds, past which the interpreter
/// checks it
const MAX_TABLE: usize = 1 << 20;

/// How `canon` canonicalizes states for a given [`Group`] and [`StateSchema`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CanonMode {
    /// Whole-group canonicalization (single factor, or coupled state whose whole group fits
    /// within [`MAX_GROUP`]).
    Whole,
    /// Sequential factor-by-factor canonicalization certified by [`FactorSupport`].
    Factored,
}

/// A compiled symmetry group wrapping the single-owner [`SymmetryGroup<CanonValue>`].
#[derive(Debug)]
pub(crate) struct Group {
    inner: SymmetryGroup<CanonValue>,
    /// All moved model values across all factors, in factor order
    atoms: Vec<CanonValue>,
    /// Lookup from moved atom to `(factor_idx, local_idx)`
    at: HashMap<CanonValue, (usize, usize)>,
    /// Flattened factor-member rows (each a global index permutation over `0..atoms.len()`),
    /// paired with cumulative factor boundaries `factor_at` (`len == factors.len() + 1`).
    factor_rows: Vec<Box<[u16]>>,
    factor_at: Vec<u32>,
    /// Generator indices into `factor_rows` (for `close` and `preserves`)
    generators: Vec<usize>,
    /// Whole-group rows expanded lazily only when `Whole` mode needs them
    whole_rows: OnceCell<Vec<Box<[u16]>>>,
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
    /// Wraps `input.symmetry`, returning `None` when no symmetry is active.
    pub fn parse(input: &CompilerInput<'_>) -> Result<Option<Group>, DeclineReason> {
        if input.symmetry.is_empty() {
            return Ok(None);
        }
        let total_atoms = input.symmetry.total_atoms();
        if total_atoms > usize::from(u16::MAX) {
            return Err(unsupported("a SYMMETRY over more than 65535 model values"));
        }
        let mut atoms = Vec::with_capacity(total_atoms);
        let mut at = HashMap::with_capacity(total_atoms);
        let mut factor_offsets = Vec::with_capacity(input.symmetry.factors().len());
        for (fi, factor) in input.symmetry.factors().iter().enumerate() {
            let off = atoms.len();
            factor_offsets.push(off);
            for (li, atom) in factor.atoms().iter().enumerate() {
                if !matches!(atom.node(), Node::Model(_)) {
                    return Err(unsupported(
                        "a SYMMETRY that permutes values other than model values",
                    ));
                }
                at.insert(atom.clone(), (fi, li));
                atoms.push(atom.clone());
            }
            // TLC fails comparing model values of two types, which an orbit that mixes them does
            for member in factor.members() {
                for (i, &j) in member.iter().enumerate() {
                    let j = usize::from(j);
                    if i == j {
                        continue;
                    }
                    let (from, image) = (&factor.atoms()[i], &factor.atoms()[j]);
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

        let mut factor_rows = Vec::with_capacity(input.symmetry.total_factor_members());
        let mut factor_at = Vec::with_capacity(input.symmetry.factors().len() + 1);
        let mut generators = Vec::new();
        factor_at.push(0u32);
        for (factor, off) in input.symmetry.factors().iter().zip(factor_offsets) {
            let base_row = factor_rows.len();
            let off_u16 = off as u16;
            for member in factor.members() {
                let mut global: Vec<u16> = (0..total_atoms as u16).collect();
                for (li, &img) in member.iter().enumerate() {
                    global[off + li] = off_u16 + img;
                }
                factor_rows.push(global.into_boxed_slice());
            }
            for &g in factor.generators() {
                generators.push(base_row + g);
            }
            factor_at.push(factor_rows.len() as u32);
        }

        Ok(Some(Group {
            inner: input.symmetry.clone(),
            atoms,
            at,
            factor_rows,
            factor_at,
            generators,
            whole_rows: OnceCell::new(),
        }))
    }

    /// Exact total order of the symmetry group.
    pub fn order(&self) -> &GroupOrder {
        self.inner.order()
    }

    /// Whether the whole Cartesian product fits within [`MAX_GROUP`].
    pub fn fits_whole(&self) -> bool {
        self.inner.fits_whole()
    }

    /// Number of non-identity whole-group members when [`Self::fits_whole`] is true.
    pub fn whole_len(&self) -> Option<usize> {
        self.inner.whole_non_identity_len()
    }

    /// Number of independent factors.
    pub fn factor_count(&self) -> usize {
        self.inner.factors().len()
    }

    /// Cumulative factor boundaries into [`Self::factor_rows`] (`len == factor_count() + 1`).
    pub fn factor_at(&self) -> &[u32] {
        &self.factor_at
    }

    /// Whole-group moved-pair lists for arena initialization when [`Self::fits_whole`] is true.
    pub fn whole_moves(&self) -> Option<Vec<Vec<(CanonValue, CanonValue)>>> {
        self.inner.whole_moves()
    }

    /// The model values a member moves
    pub fn atoms(&self) -> &[CanonValue] {
        &self.atoms
    }

    /// Factor index owning `v`, if `v` is a moved model value.
    fn factor_of(&self, v: &CanonValue) -> Option<usize> {
        self.at.get(v).map(|&(fi, _)| fi)
    }

    /// Exact [`FactorSupport`] of a canonical value under this group.
    pub fn support_of_canon(&self, v: &CanonValue) -> FactorSupport {
        FactorSupport::of_canon(v, &|atom| self.factor_of(atom))
    }

    /// Exact [`FactorSupport`] of a variable's static representation under this group.
    pub fn support_of_repr(&self, repr: &VarRepr) -> FactorSupport {
        match repr {
            VarRepr::Bool | VarRepr::Int { .. } => FactorSupport::None,
            VarRepr::Interned => FactorSupport::Coupled,
            VarRepr::Enum { values, .. } => {
                FactorSupport::union_of_alternatives(values.iter().map(|v| self.support_of_canon(v)))
            }
            VarRepr::BitSet { universe, .. } => {
                FactorSupport::set(universe.iter().map(|v| self.support_of_canon(v)))
            }
            VarRepr::SparseSet { elem, .. } => match &**elem {
                VarRepr::Enum { values, .. } => {
                    FactorSupport::set(values.iter().map(|v| self.support_of_canon(v)))
                }
                other => FactorSupport::set([self.support_of_repr(other)]),
            },
            VarRepr::Seq { elem, .. } => self.support_of_repr(elem),
            VarRepr::Tuple(parts) => {
                FactorSupport::product(parts.iter().map(|p| self.support_of_repr(p)))
            }
            VarRepr::Record(fields) => {
                FactorSupport::product(fields.iter().map(|(_, f)| self.support_of_repr(f)))
            }
            VarRepr::Function { keys, range } => {
                let range_sup = self.support_of_repr(range);
                FactorSupport::function(
                    keys.iter().map(|k| (self.support_of_canon(k), range_sup)),
                )
            }
            VarRepr::Map { universe, range } => {
                let range_sup = self.support_of_repr(range);
                FactorSupport::function(
                    universe
                        .iter()
                        .map(|k| (self.support_of_canon(k), range_sup)),
                )
            }
        }
    }

    /// Decides whether `schema` can be canonicalized factor-by-factor, uses whole-group
    /// canonicalization, or must be declined with [`SymmetryError::CoupledGroupTooLarge`].
    pub fn canon_mode(&self, schema: &StateSchema) -> Result<CanonMode, DeclineReason> {
        if !self.inner.is_factored() {
            return Ok(CanonMode::Whole);
        }
        let state_support =
            FactorSupport::product(schema.vars.iter().map(|v| self.support_of_repr(&v.repr)));
        if state_support.is_separable() {
            Ok(CanonMode::Factored)
        } else if self.inner.fits_whole() {
            Ok(CanonMode::Whole)
        } else {
            Err(unsupported(
                SymmetryError::CoupledGroupTooLarge {
                    order: self.inner.order().clone(),
                    limit: MAX_GROUP,
                }
                .to_string(),
            ))
        }
    }

    fn whole_rows(&self) -> Result<&[Box<[u16]>], DeclineReason> {
        if self.inner.factors().len() == 1 {
            return Ok(&self.factor_rows);
        }
        if !self.inner.fits_whole() {
            return Err(unsupported(
                SymmetryError::CoupledGroupTooLarge {
                    order: self.inner.order().clone(),
                    limit: MAX_GROUP,
                }
                .to_string(),
            ));
        }
        Ok(self.whole_rows.get_or_init(|| {
            self.inner
                .expand_whole()
                .expect("whole_rows called when fits_whole")
                .1
        }))
    }

    /// Whether `v` holds a model value some member moves
    fn touches(&self, v: &CanonValue) -> bool {
        match v.node() {
            Node::Bool(_) | Node::Int(_) | Node::Str(_) => false,
            Node::Model(_) => self.at.contains_key(v),
            Node::Set(xs) | Node::Seq(xs) => xs.iter().any(|x| self.touches(x)),
            Node::Rec(fs) => fs.iter().any(|(_, x)| self.touches(x)),
            Node::Fun(kv) => kv.iter().any(|(k, x)| self.touches(k) || self.touches(x)),
        }
    }

    /// The image of `v` under global index permutation `row`, as TLC's `permute` gives it
    fn image_row(
        &self,
        row: &[u16],
        v: &CanonValue,
        tree: &Tree,
    ) -> Result<CanonValue, DeclineReason> {
        if !self.touches(v) {
            return Ok(v.clone());
        }
        let all = |xs: &[CanonValue]| {
            xs.iter()
                .map(|x| self.image_row(row, x, tree))
                .collect::<Result<Vec<_>, _>>()
        };
        match v.node() {
            Node::Bool(_) | Node::Int(_) | Node::Str(_) => Ok(v.clone()),
            Node::Model(_) => {
                if let Some(&(fi, li)) = self.at.get(v) {
                    let off: usize = self.inner.factors()[..fi]
                        .iter()
                        .map(|f| f.atoms().len())
                        .sum();
                    Ok(self.atoms[usize::from(row[off + li])].clone())
                } else {
                    Ok(v.clone())
                }
            }
            Node::Set(xs) => tree.set(all(xs)?).map_err(unbuilt),
            Node::Seq(xs) => tree.seq(all(xs)?).map_err(unbuilt),
            Node::Rec(fs) => {
                let fields = fs
                    .iter()
                    .map(|(n, x)| Ok((n.clone(), self.image_row(row, x, tree)?)))
                    .collect::<Result<_, DeclineReason>>()?;
                tree.record(fields).map_err(unbuilt)
            }
            Node::Fun(kv) => {
                let graph = kv
                    .iter()
                    .map(|(a, x)| Ok((self.image_row(row, a, tree)?, self.image_row(row, x, tree)?)))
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
            for &g in &self.generators {
                let image = self.image_row(&self.factor_rows[g], &out[next], tree)?;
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
        values.iter().any(|v| self.touches(v))
    }

    /// Whether `values` holds every image of each of its values
    pub fn preserves(&self, values: &[CanonValue], tree: &Tree) -> Result<bool, DeclineReason> {
        let held: HashSet<&CanonValue> = values.iter().collect();
        for v in values {
            for &g in &self.generators {
                if !held.contains(&self.image_row(&self.factor_rows[g], v, tree)?) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// The position in `universe` each of its values goes to, member by member, for `mode`.
    pub fn table_for(
        &self,
        mode: CanonMode,
        universe: &[CanonValue],
        tree: &Tree,
    ) -> Result<Vec<u32>, DeclineReason> {
        let rows: &[Box<[u16]>] = match mode {
            CanonMode::Whole => self.whole_rows()?,
            CanonMode::Factored => &self.factor_rows,
        };
        let n = rows.len().saturating_mul(universe.len());
        if n > MAX_TABLE {
            return Err(unsupported(format!(
                "a SYMMETRY of {} permutations of {} values, too large a table to compile",
                self.order(),
                universe.len()
            )));
        }
        let at: HashMap<&CanonValue, usize> =
            universe.iter().enumerate().map(|(i, v)| (v, i)).collect();
        let mut out = Vec::with_capacity(n);
        for row in rows {
            for v in universe {
                let Some(&j) = at.get(&self.image_row(row, v, tree)?) else {
                    return Err(unsupported(format!(
                        "a SYMMETRY that maps {v} outside the values the state holds"
                    )));
                };
                out.push(j as u32);
            }
        }
        Ok(out)
    }

    /// Whole-group position table for `packed::emit` (when [`Self::fits_whole`] is true).
    pub fn whole_table(
        &self,
        universe: &[CanonValue],
        tree: &Tree,
    ) -> Result<Vec<u32>, DeclineReason> {
        self.table_for(CanonMode::Whole, universe, tree)
    }
}
