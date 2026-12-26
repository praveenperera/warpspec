//! State reads and updates that need no register: a comparison with a constant tests the
//! packed bits, an entry at a constant key reads that entry alone, and a successor that
//! changes one entry of a variable copies the rest as it is packed
//!
//! A temporary that is only used in these ways is never decoded whole

use std::collections::{HashMap, HashSet};

use warpspec_lir::build::state::{Leaf, read, write};
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedLocal, StagedVal};
use warpspec_sema::hir::VarId;
use warpspec_value::canon::CanonValue;

use super::rep::{Rep, Seen, Universes, visit_program};
use super::state::{Entry, Field};
use super::walk::u64v;
use crate::pipeline::core_ir::{CoreBinOp, CoreExpr, CoreProgram, CoreVal, TempId};

/// What a temporary is of a state variable
#[derive(Debug)]
pub enum Part {
    /// The variable in the current state, or in the next one of an edge
    Read { var: VarId, next: bool },
    /// The variable of the current state with the value at `key` replaced
    Update {
        var: VarId,
        base: TempId,
        key: CanonValue,
        value: CoreVal,
    },
}

impl Part {
    fn var(&self) -> VarId {
        match self {
            Part::Read { var, .. } | Part::Update { var, .. } => *var,
        }
    }
}

/// The temporaries that are a variable or an update of one
#[derive(Default)]
pub struct Parts {
    defs: HashMap<TempId, Part>,
    /// Those some use needs in a register
    whole: HashSet<TempId>,
}

/// The bits of one state word a value of a variable is packed in
pub struct PackedWord {
    word: u64,
    mask: u64,
    bits: u64,
}

impl PackedWord {
    /// Writes the bits into the state `t` of `words` words
    pub fn store(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        t: &StagedLocal,
        words: u64,
    ) -> BuildResult<()> {
        let whole = Leaf::new(words, self.word, 0, 64)?;
        let kept = read(t.get(), whole)?.bit_and(u64v(!self.mask))?;
        write(b, t.place(), whole, kept.bit_or(u64v(self.bits))?)
    }
}

/// How each state variable is packed and read
#[derive(Clone, Copy)]
pub struct Vars<'m> {
    pub fields: &'m [Field],
    pub reps: &'m [Rep],
    pub u: &'m Universes,
    pub words: usize,
}

impl<'m> Vars<'m> {
    /// The packed entry of `var` at the constant `key` with its register form
    pub fn entry(&self, var: VarId, key: &CanonValue) -> Option<Entry<'m>> {
        self.fields
            .get(var.index())?
            .entry(self.reps.get(var.index())?, key)
    }

    /// The bits `v` has as the value of `var`, none for a value the layout cannot hold
    pub fn packed(&self, var: VarId, v: &CanonValue) -> Option<Vec<PackedWord>> {
        let field = self.fields.get(var.index())?;
        let mut words = vec![0u64; self.words];
        field.pack(v, self.u, &mut words).ok()?;
        let masks = field.masks().ok()?;
        Some(
            (masks.into_iter())
                .map(|(word, mask)| PackedWord {
                    word,
                    mask,
                    bits: words[word as usize],
                })
                .collect(),
        )
    }
}

impl Parts {
    /// The variable reads and updates of `p`, and which of them a register has to hold
    pub fn of(p: &CoreProgram, vars: Vars<'_>) -> Self {
        let mut defs: HashMap<TempId, Part> = HashMap::new();
        let mut updates: Vec<TempId> = Vec::new();
        visit_program(p, &mut |seen| {
            let Seen::Let(dst, _, e) = seen else { return };
            match e {
                CoreExpr::ReadVar(var) | CoreExpr::ReadPrime(var) => {
                    let next = matches!(e, CoreExpr::ReadPrime(_));
                    defs.insert(dst, Part::Read { var: *var, next });
                }
                CoreExpr::Except {
                    base: CoreVal::Dynamic(base, _),
                    key: CoreVal::Static(key),
                    value,
                } => {
                    let var = match defs.get(base) {
                        Some(Part::Read { next: true, .. }) | None => return,
                        Some(part) => part.var(),
                    };
                    if vars.entry(var, key).is_some() {
                        let part = Part::Update {
                            var,
                            base: *base,
                            key: key.clone(),
                            value: value.clone(),
                        };
                        defs.insert(dst, part);
                        updates.push(dst);
                    }
                }
                _ => {}
            }
        });
        // the uses of each that need its register, counted from all its uses
        let mut uses: HashMap<TempId, i64> = HashMap::new();
        visit_program(p, &mut |seen| {
            let direct: [Option<&CoreVal>; 2] = match seen {
                Seen::Val(v, _) => {
                    if let CoreVal::Dynamic(t, _) = v
                        && defs.contains_key(t)
                    {
                        *uses.entry(*t).or_default() += 1;
                    }
                    return;
                }
                Seen::State(i, v) => {
                    let same = matches!(v, CoreVal::Dynamic(t, _)
                        if defs.get(t).is_some_and(|d| d.var().index() == i && !d.is_next()));
                    [same.then_some(v), None]
                }
                Seen::Let(_, sort, CoreExpr::Binary(CoreBinOp::Apply, f, CoreVal::Static(k))) => {
                    let fits = |t: &TempId| match defs.get(t) {
                        Some(Part::Read { var, .. }) => vars.entry(*var, k).is_some_and(|entry| {
                            Rep::of(sort, vars.u).is_ok_and(|want| want == *entry.rep)
                        }),
                        Some(Part::Update { .. }) | None => false,
                    };
                    let direct = matches!(f, CoreVal::Dynamic(t, _) if fits(t));
                    [direct.then_some(f), None]
                }
                Seen::Let(_, _, CoreExpr::Binary(CoreBinOp::Eq | CoreBinOp::Ne, x, y)) => {
                    match compared(&defs, vars, x, y) {
                        Some(Compared::Constant(..)) => match x {
                            CoreVal::Dynamic(..) => [Some(x), None],
                            CoreVal::Static(_) => [Some(y), None],
                        },
                        Some(Compared::Edge(_)) => [Some(x), Some(y)],
                        None => [None, None],
                    }
                }
                Seen::Let(..) | Seen::Producer(..) | Seen::Coerce(..) | Seen::Key(_) => return,
            };
            for v in direct.into_iter().flatten() {
                if let CoreVal::Dynamic(t, _) = v {
                    *uses.entry(*t).or_default() -= 1;
                }
            }
        });
        // an update no register holds reads its base as it is packed
        for t in updates.iter().rev() {
            if uses.get(t).copied().unwrap_or(0) == 0
                && let Some(Part::Update { base, .. }) = defs.get(t)
            {
                *uses.entry(*base).or_default() -= 1;
            }
        }
        let whole = (defs.keys().copied())
            .filter(|t| uses.get(t).is_some_and(|n| *n != 0))
            .collect();
        Parts { defs, whole }
    }

    /// Whether the temporary `t` stays packed in its state, so nothing reads a register of it
    pub fn stays_packed(&self, t: TempId) -> bool {
        self.defs.contains_key(&t) && !self.whole.contains(&t)
    }

    /// What the operand `v` is of a variable
    pub fn part(&self, v: &CoreVal) -> Option<&Part> {
        match v {
            CoreVal::Dynamic(t, _) => self.defs.get(t),
            CoreVal::Static(_) => None,
        }
    }

    /// The part the temporary `t` is
    pub fn def(&self, t: TempId) -> Option<&Part> {
        self.defs.get(&t)
    }

    /// How `x = y` compares packed bits, where it may
    pub fn compared(&self, vars: Vars<'_>, x: &CoreVal, y: &CoreVal) -> Option<Compared> {
        compared(&self.defs, vars, x, y)
    }
}

impl Part {
    fn is_next(&self) -> bool {
        matches!(self, Part::Read { next: true, .. })
    }
}

/// Two values compared by their packed bits
pub enum Compared {
    /// A variable, of the next state where `.0` says so, with a constant
    Constant(bool, Vec<PackedWord>),
    /// A variable of the current state with the same one of the next
    Edge(Vec<(u64, u64)>),
}

fn compared(
    defs: &HashMap<TempId, Part>,
    vars: Vars<'_>,
    x: &CoreVal,
    y: &CoreVal,
) -> Option<Compared> {
    let read = |t: &TempId| match defs.get(t)? {
        Part::Read { var, next } => Some((*var, *next)),
        Part::Update { .. } => None,
    };
    match (x, y) {
        (CoreVal::Dynamic(t, _), CoreVal::Static(c))
        | (CoreVal::Static(c), CoreVal::Dynamic(t, _)) => {
            let (var, next) = read(t)?;
            Some(Compared::Constant(next, vars.packed(var, c)?))
        }
        (CoreVal::Dynamic(a, _), CoreVal::Dynamic(b, _)) => {
            let ((v, i), (w, j)) = (read(a)?, read(b)?);
            (v == w && i != j).then_some(())?;
            Some(Compared::Edge(vars.fields.get(v.index())?.masks().ok()?))
        }
        (CoreVal::Static(_), CoreVal::Static(_)) => None,
    }
}

impl Compared {
    /// Whether the two are equal in the edge from `s` to `t`
    pub fn emit(
        self,
        b: &mut BlockBuilder<'_, '_>,
        s: &StagedVal,
        t: Option<&StagedVal>,
        words: u64,
    ) -> BuildResult<Option<StagedVal>> {
        let whole = |state: &StagedVal, w: u64| read(state.clone(), Leaf::new(words, w, 0, 64)?);
        let mut all: Option<StagedVal> = None;
        let mut and = |b: &mut BlockBuilder<'_, '_>, x: StagedVal| {
            all = Some(match all.take() {
                Some(a) => b.share("equal", a.and(x)?)?,
                None => x,
            });
            BuildResult::Ok(())
        };
        match self {
            Compared::Constant(next, packed) => {
                let state = match (next, t) {
                    (false, _) => s,
                    (true, Some(t)) => t,
                    (true, None) => return Ok(None),
                };
                for p in packed {
                    let held = whole(state, p.word)?.bit_and(u64v(p.mask))?;
                    and(b, held.eq(u64v(p.bits))?)?;
                }
            }
            Compared::Edge(masks) => {
                let Some(t) = t else { return Ok(None) };
                for (w, mask) in masks {
                    let moved = whole(s, w)?.bit_xor(whole(t, w)?)?.bit_and(u64v(mask))?;
                    and(b, moved.eq(u64v(0))?)?;
                }
            }
        }
        // a variable of one possible value takes no bits
        Ok(Some(all.unwrap_or_else(|| StagedVal::bool(true))))
    }
}
