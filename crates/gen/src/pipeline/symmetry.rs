//! The permutations of the cfg's SYMMETRY, parsed once from the closure startup froze
//!
//! TLC reduces by the group a SYMMETRY set generates, and startup hands that group over less
//! its identity. [`Group::parse`] checks what every later pass rests on: each member is a
//! bijection of model values that keeps their TLC types, and the members with the identity are
//! closed under composition. The analysis closes the covers it gives the layout over the
//! group's images, and the lowering reads each member's images from the table
//! [`Group::table`] gives, so no pass restates which values move or where to

use std::cmp::Ordering;
use std::collections::{HashMap, HashSet};

use warpspec_sema::startup::CompilerInput;
use warpspec_value::canon::{CanonValue, CheckError, Node, OpError, Tree};

use crate::pipeline::types::DeclineReason;

/// The most entries the image table of a compiled model holds, past which the interpreter
/// checks it
const MAX_TABLE: usize = 1 << 20;

/// A member as the position each moved atom goes to
type Member = Box<[u16]>;

/// A SYMMETRY's group of permutations of model values, its identity left out: at least one
/// member that moves some value, so holding a group means TLC reduces by it
#[derive(Debug)]
pub(crate) struct Group {
    /// Every model value a member moves, each once
    atoms: Vec<CanonValue>,
    at: HashMap<CanonValue, usize>,
    /// The members in startup's order, which numbers them in the interned-value arena too
    members: Vec<Member>,
    /// Members that generate the rest
    generators: Vec<usize>,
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

/// What TLC's order on two images of one state says of a check that needs it
fn incomparable(e: CheckError) -> DeclineReason {
    identity(format!("a SYMMETRY whose images TLC compares: {e}"))
}

fn unbuilt(e: OpError) -> DeclineReason {
    match e {
        OpError::Tlc(f) => identity(format!("a SYMMETRY image TLC does not build: {f}")),
        OpError::Decline(d) => unsupported(format!("a SYMMETRY image: {d}")),
        OpError::Stop(stop) => DeclineReason::ResourceLimit { expr: None, stop },
    }
}

/// `p` after `q`
fn after(p: &Member, q: &Member) -> Member {
    q.iter().map(|&i| p[usize::from(i)]).collect()
}

impl Group {
    /// The group of `input`'s SYMMETRY, none where the cfg names none or its set resolves to no
    /// permutation besides the identity, under which TLC checks every state as it stands
    pub fn parse(input: &CompilerInput<'_>) -> Result<Option<Group>, DeclineReason> {
        if input.permutations.is_empty() {
            return Ok(None);
        }
        let mut atoms = Vec::new();
        let mut at = HashMap::new();
        for p in &input.permutations {
            for (from, _) in &p.moves {
                if !at.contains_key(from) {
                    at.insert(from.clone(), atoms.len());
                    atoms.push(from.clone());
                }
            }
        }
        if atoms.len() > usize::from(u16::MAX) {
            return Err(unsupported("a SYMMETRY over more than 65535 model values"));
        }
        let mut members = Vec::with_capacity(input.permutations.len());
        for p in &input.permutations {
            let mut to: Vec<u16> = (0..atoms.len() as u16).collect();
            for (from, image) in &p.moves {
                let (Node::Model(a), Node::Model(b)) = (from.node(), image.node()) else {
                    return Err(unsupported(
                        "a SYMMETRY that permutes values other than model values",
                    ));
                };
                // TLC fails comparing model values of two types, which an orbit that mixes
                // them does
                if a.model_type() != b.model_type() {
                    return Err(identity(format!(
                        "a SYMMETRY that maps {from} to {image}, a model value of another type"
                    )));
                }
                let Some(&j) = at.get(image) else {
                    return Err(unsupported(format!(
                        "a SYMMETRY member that maps {from} outside its domain"
                    )));
                };
                to[at[from]] = j as u16;
            }
            let images: HashSet<u16> = to.iter().copied().collect();
            if images.len() != atoms.len() {
                return Err(unsupported("a SYMMETRY member that is not a permutation"));
            }
            members.push(to.into_boxed_slice());
        }
        let generators = generators(&members, atoms.len())?;
        Ok(Some(Group {
            atoms,
            at,
            members,
            generators,
        }))
    }

    /// Members besides the identity
    pub fn len(&self) -> usize {
        self.members.len()
    }

    /// The model values a member moves
    pub fn atoms(&self) -> &[CanonValue] {
        &self.atoms
    }

    /// The image of the model value `v` under member `k`
    fn atom(&self, k: usize, v: &CanonValue) -> CanonValue {
        self.at.get(v).map_or_else(
            || v.clone(),
            |&i| self.atoms[usize::from(self.members[k][i])].clone(),
        )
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

    /// The image of `v` under member `k`, as TLC's `permute` gives it
    fn image(&self, k: usize, v: &CanonValue, tree: &Tree) -> Result<CanonValue, DeclineReason> {
        if !self.touches(v) {
            return Ok(v.clone());
        }
        let all = |xs: &[CanonValue]| {
            xs.iter()
                .map(|x| self.image(k, x, tree))
                .collect::<Result<Vec<_>, _>>()
        };
        match v.node() {
            Node::Bool(_) | Node::Int(_) | Node::Str(_) => Ok(v.clone()),
            Node::Model(_) => Ok(self.atom(k, v)),
            Node::Set(xs) => tree.set(all(xs)?).map_err(unbuilt),
            Node::Seq(xs) => tree.seq(all(xs)?).map_err(unbuilt),
            Node::Rec(fs) => {
                let fields = fs
                    .iter()
                    .map(|(n, x)| Ok((n.clone(), self.image(k, x, tree)?)))
                    .collect::<Result<_, DeclineReason>>()?;
                tree.record(fields).map_err(unbuilt)
            }
            Node::Fun(kv) => {
                let graph = kv
                    .iter()
                    .map(|(a, x)| Ok((self.image(k, a, tree)?, self.image(k, x, tree)?)))
                    .collect::<Result<_, DeclineReason>>()?;
                tree.function(graph).map_err(unbuilt)
            }
        }
    }

    /// Whether some member gives `v` another value
    pub fn moves(&self, v: &CanonValue, tree: &Tree) -> Result<bool, DeclineReason> {
        if !self.touches(v) {
            return Ok(false);
        }
        for &k in &self.generators {
            if self.image(k, v, tree)? != *v {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `values` with every image of each, in the order they are met, stopping once there are
    /// more than `limit`
    pub fn close(
        &self,
        values: Vec<CanonValue>,
        limit: usize,
        tree: &Tree,
    ) -> Result<Vec<CanonValue>, DeclineReason> {
        let mut seen: HashSet<CanonValue> = values.iter().cloned().collect();
        let mut out = values;
        let mut next = 0;
        while next < out.len() && out.len() <= limit {
            for &k in &self.generators {
                let image = self.image(k, &out[next], tree)?;
                if seen.insert(image.clone()) {
                    out.push(image);
                }
            }
            next += 1;
        }
        Ok(out)
    }

    /// The least image of the state `values` in TLC's order, its first variable deciding
    /// first (`TLCStateMut.fingerPrint`); declined where TLC does not order two images
    pub fn least(
        &self,
        values: &[CanonValue],
        tree: &Tree,
    ) -> Result<Vec<CanonValue>, DeclineReason> {
        let mut least = values.to_vec();
        for k in 0..self.members.len() {
            let image = values
                .iter()
                .map(|v| self.image(k, v, tree))
                .collect::<Result<Vec<_>, _>>()?;
            for (x, y) in image.iter().zip(&least) {
                match tree.cmp(x, y).map_err(incomparable)? {
                    Ordering::Equal => {}
                    Ordering::Greater => break,
                    Ordering::Less => {
                        least = image;
                        break;
                    }
                }
            }
        }
        Ok(least)
    }

    /// Whether TLC orders every two images of each of `values`, whichever variable or member
    /// it compares first
    pub fn orders(&self, values: &[CanonValue], tree: &Tree) -> Result<bool, DeclineReason> {
        let mut seen: HashSet<CanonValue> = HashSet::new();
        for v in values {
            if seen.contains(v) {
                continue;
            }
            let orbit = self.close(vec![v.clone()], usize::MAX, tree)?;
            for (i, x) in orbit.iter().enumerate() {
                if orbit[..i].iter().any(|y| tree.cmp(x, y).is_err()) {
                    return Ok(false);
                }
            }
            seen.extend(orbit);
        }
        Ok(true)
    }

    /// Whether `values` holds every image of each of its values
    pub fn preserves(&self, values: &[CanonValue], tree: &Tree) -> Result<bool, DeclineReason> {
        let held: HashSet<&CanonValue> = values.iter().collect();
        for v in values {
            for &k in &self.generators {
                if !held.contains(&self.image(k, v, tree)?) {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// The position in `universe` each of its model values goes to, member by member
    pub fn table(&self, universe: &[CanonValue]) -> Result<Vec<u32>, DeclineReason> {
        let n = self.members.len().saturating_mul(universe.len());
        if n > MAX_TABLE {
            return Err(unsupported(format!(
                "a SYMMETRY of {} permutations of {} model values, too large a table to compile",
                self.members.len() + 1,
                universe.len()
            )));
        }
        let at: HashMap<&CanonValue, usize> =
            universe.iter().enumerate().map(|(i, v)| (v, i)).collect();
        let mut out = Vec::with_capacity(n);
        for k in 0..self.members.len() {
            for v in universe {
                let Some(&j) = at.get(&self.atom(k, v)) else {
                    return Err(unsupported(format!(
                        "a SYMMETRY that maps {v} outside the model values the state holds"
                    )));
                };
                out.push(j as u32);
            }
        }
        Ok(out)
    }
}

/// Members that generate all of `members`, which with the identity must be closed under
/// composition: over anything less, two states of an orbit could have two least images
fn generators(members: &[Member], atoms: usize) -> Result<Vec<usize>, DeclineReason> {
    let not_closed = || unsupported("a SYMMETRY whose permutations are not closed");
    let identity: Member = (0..atoms as u16).collect();
    let all: HashSet<&Member> = members.iter().collect();
    if all.len() != members.len() || all.contains(&identity) {
        return Err(not_closed());
    }
    let mut made: HashSet<Member> = HashSet::from([identity]);
    let mut out = Vec::new();
    for (k, m) in members.iter().enumerate() {
        if made.contains(m) {
            continue;
        }
        out.push(k);
        // the subgroup is finite, so products by its generators reach every member's inverse
        let mut frontier: Vec<Member> = made.iter().cloned().collect();
        while let Some(p) = frontier.pop() {
            for &g in &out {
                let q = after(&members[g], &p);
                if made.contains(&q) {
                    continue;
                }
                if !all.contains(&q) {
                    return Err(not_closed());
                }
                made.insert(q.clone());
                frontier.push(q);
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
pub(crate) mod test_support {
    use super::{Group, HashMap};
    use warpspec_value::canon::CanonValue;

    /// The group that swaps the model values `a` and `b`
    pub(crate) fn swap(a: &CanonValue, b: &CanonValue) -> Group {
        Group {
            atoms: vec![a.clone(), b.clone()],
            at: HashMap::from([(a.clone(), 0), (b.clone(), 1)]),
            members: vec![[1, 0].into()],
            generators: vec![0],
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Member, generators};

    fn member(to: &[u16]) -> Member {
        to.into()
    }

    #[test]
    fn a_closed_set_gives_its_generators() {
        let swap = member(&[1, 0, 2]);
        let turn = member(&[1, 2, 0]);
        let all = [
            swap.clone(),
            turn.clone(),
            member(&[2, 0, 1]),
            member(&[0, 2, 1]),
            member(&[2, 1, 0]),
        ];
        assert_eq!(generators(&all, 3).expect("a group"), [0, 1]);
        assert!(generators(&[], 0).expect("no permutation").is_empty());
    }

    #[test]
    fn a_set_missing_a_product_is_refused() {
        // the turn's square is missing, so an orbit of three has no one least image
        assert!(generators(&[member(&[1, 2, 0])], 3).is_err());
        assert!(generators(&[member(&[0, 1])], 2).is_err());
        let swap = member(&[1, 0]);
        assert!(generators(&[swap.clone(), swap], 2).is_err());
    }
}
