//! State reads and updates that need no register: a comparison with a constant tests the
//! packed bits, an entry at a known key reads that entry alone, and a successor that
//! changes one entry of a variable copies the rest as it is packed
//!
//! A temporary that is only used in these ways is never decoded whole

use std::collections::{BTreeMap, HashMap, HashSet};

use warpspec_lir::build::state::{Leaf, read, write};
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedLocal, StagedVal};
use warpspec_sema::hir::VarId;
use warpspec_value::canon::{CanonValue, Node};

use super::edge::{EdgeStates, Side};
use super::live::{self, Edit};
use super::rep::{Keys, Kind, Rep, Seen, Universes, visit_program};
use super::state::{Entry, Field, Length};
use super::stop::LR;
use super::walk::u64v;
use crate::pipeline::core_ir::{
    Block, CoreBinOp, CoreExpr, CoreProgram, CoreUnOp, CoreVal, Def, End, Sort, Stmt, TempId,
};

/// A state variable, or the entry inside it that constant keys lead to
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Place {
    var: VarId,
    keys: Vec<CanonValue>,
}

impl From<VarId> for Place {
    fn from(var: VarId) -> Self {
        Self {
            var,
            keys: Vec::new(),
        }
    }
}

impl Place {
    /// The entry of this part at `key`
    pub fn at(&self, key: &CanonValue) -> Self {
        let keys = self.keys.iter().chain([key]).cloned().collect();
        Self {
            var: self.var,
            keys,
        }
    }

    pub fn var(&self) -> VarId {
        self.var
    }

    /// The variable, where this is all of it
    pub fn whole_var(&self) -> Option<VarId> {
        self.keys.is_empty().then_some(self.var)
    }
}

/// What a temporary is of a state variable
#[derive(Debug)]
pub enum Part {
    /// The part in the current state, or in the next one of an edge
    Read { place: Place, side: Side },
    /// The part of the current state with the value at `key` replaced
    Update {
        place: Place,
        base: TempId,
        key: CoreVal,
        value: CoreVal,
    },
}

impl Part {
    pub fn read(&self) -> Option<(&Place, Side)> {
        match self {
            Self::Read { place, side } => Some((place, *side)),
            Self::Update { .. } => None,
        }
    }

    pub fn place(&self) -> &Place {
        match self {
            Part::Read { place, .. } | Part::Update { place, .. } => place,
        }
    }
}

/// The temporaries that are a part of a state or an update of one
#[derive(Default)]
pub struct Parts {
    defs: HashMap<TempId, Part>,
    /// Those some use needs in a register
    whole: HashSet<TempId>,
    pub(super) edits: HashMap<TempId, Edit>,
    /// Rows whose uses all select or replace the very same column
    columns: HashMap<TempId, CanonValue>,
}

#[derive(Clone, Copy)]
struct Row {
    root: TempId,
    base: TempId,
    index: TempId,
}

/// A family starts at a packed row read and follows writes back to the same address.
/// Count every use against the ones that can work on the single cell instead. Any other
/// use, including another column or a write to another address, keeps the whole family
fn columns(p: &CoreProgram, vars: Vars<'_>, parts: &Parts) -> HashMap<TempId, CanonValue> {
    let mut rows = HashMap::<TempId, Row>::new();
    let mut writes = HashMap::<TempId, Row>::new();
    let mut forwarded = HashMap::<TempId, Row>::new();
    let mut keys = HashMap::new();
    let mut needed = HashMap::<_, i64>::new();
    visit_program(p, &mut |seen| match seen {
        Seen::Val(CoreVal::Dynamic(t, _), _) => {
            if let Some(row) = rows.get(t).or_else(|| writes.get(t)) {
                *needed.entry(row.root).or_default() += 1;
            }
        }
        Seen::Let(
            dst,
            sort,
            CoreExpr::Binary(
                CoreBinOp::Apply,
                CoreVal::Dynamic(base, _),
                k @ CoreVal::Dynamic(index, _),
            ),
        ) => {
            let Some(part) = parts.def(*base) else { return };
            let Some((_, range @ Rep::Fun(..))) = vars.fixed(part.place(), k) else {
                return;
            };
            if !Rep::of(sort, vars.u).is_ok_and(|r| r == *range) {
                return;
            }
            if matches!(part, Part::Read { .. }) {
                rows.insert(
                    dst,
                    Row {
                        root: dst,
                        base: *base,
                        index: *index,
                    },
                );
            } else if let Some(row) = forwarded.get(base)
                && row.index == *index
            {
                rows.insert(
                    dst,
                    Row {
                        base: *base,
                        ..*row
                    },
                );
            }
        }
        Seen::Let(
            dst,
            sort,
            e @ (CoreExpr::Binary(
                CoreBinOp::Apply,
                CoreVal::Dynamic(r, row_sort),
                CoreVal::Static(col),
            )
            | CoreExpr::Except {
                base: CoreVal::Dynamic(r, row_sort),
                key: CoreVal::Static(col),
                ..
            }),
        ) => {
            let Some(row) = rows.get(r) else { return };
            if keys.entry(row.root).or_insert_with(|| col.clone()) != col {
                return;
            }
            let Sort::Function { range, .. } = row_sort else {
                return;
            };
            if matches!(e, CoreExpr::Except { .. }) {
                if sort != row_sort {
                    return;
                }
                writes.insert(dst, *row);
            } else if sort != range.as_ref() {
                return;
            }
            *needed.entry(row.root).or_default() -= 1;
        }
        Seen::Let(
            dst,
            _,
            CoreExpr::Except {
                base: CoreVal::Dynamic(base, _),
                key: CoreVal::Dynamic(index, _),
                value: CoreVal::Dynamic(v, _),
            },
        ) => {
            if let Some(row) = writes.get(v)
                && row.base == *base
                && row.index == *index
                && parts.stays_packed(dst)
            {
                forwarded.insert(dst, *row);
                *needed.entry(row.root).or_default() -= 1;
            }
        }
        _ => {}
    });
    keys.retain(|root, col| {
        let row = rows[root];
        let Some((Some(var), _)) = (parts.def(row.base).and_then(Part::read))
            .map(|(place, side)| (place.whole_var(), side))
        else {
            return false;
        };
        let (Field::Fun { range, .. }, Rep::Fun(_, rep)) =
            (&vars.fields[var.index()], &vars.reps[var.index()])
        else {
            return false;
        };
        needed.get(root) == Some(&0)
            && range
                .iter()
                .all(|f| matches!(f, Field::Fun { .. }) && f.entry(rep, col).is_some())
    });
    rows.into_iter()
        .chain(writes)
        .filter_map(|(id, row)| Some((id, keys.get(&row.root)?.clone())))
        .collect()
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
    /// The bits of each state word that a variable has. The others are zero in every state
    pub used: &'m [u64],
}

impl<'m> Vars<'m> {
    /// A small fixed domain whose scalar keys can be selected without a function register
    pub fn fixed(&self, place: &Place, key: &CoreVal) -> Option<(&'m [CanonValue], &'m Rep)> {
        let var = place.whole_var()?;
        let CoreVal::Dynamic(_, sort) = key else {
            return None;
        };
        let field = self.fields.get(var.index())?;
        let Field::Fun { keys, .. } = field else {
            return None;
        };
        let Rep::Fun(Keys::Scalar(kind), range) = self.reps.get(var.index())? else {
            return None;
        };
        // dispatch pays for itself on widened rows and bit masks, not on scalar arrays.
        // bound the work duplicated at each use instead of in a shared reader
        (Kind::of(sort) == Some(*kind)
            && !keys.is_empty()
            && keys.len() < self.u.keys(Keys::Scalar(*kind)).len()
            && matches!(**range, Rep::Fun(..) | Rep::Set(_))
            && keys.len() <= 8
            && field.leaves() <= 24)
            .then_some((keys, range))
    }

    /// Whether the walk can replace the entry of `place` at `key` without a register of it
    fn replaces(&self, place: &Place, key: &CoreVal) -> bool {
        match key {
            CoreVal::Static(k) => self.entry(&place.at(k)).is_some(),
            CoreVal::Dynamic(..) => self.fixed(place, key).is_some(),
        }
    }

    /// The packed form of the part at `place` with its register form, and when a state that
    /// holds what it is an entry of holds the entry
    pub fn entry(&self, place: &Place) -> Option<Entry<'m>> {
        let var = place.var.index();
        let whole = Entry::always(self.fields.get(var)?, self.reps.get(var)?);
        (place.keys.iter()).try_fold(whole, |e, key| e.field.entry(e.rep, key))
    }

    /// The bits `v` has as the value at `place`, none for a value the layout cannot hold
    pub fn packed(&self, place: &Place, v: &CanonValue) -> Option<Vec<PackedWord>> {
        let field = self.entry(place)?.field;
        let mut words = vec![0u64; self.used.len()];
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
    /// Collapse the short-circuit chain of an UNCHANGED tuple to one mask per word.
    /// No check, effect or other statement may intervene in the chain
    pub fn unchanged<'a>(
        &self,
        vars: Vars<'_>,
        block: &'a Block,
    ) -> Option<(Option<&'a CoreVal>, Compared)> {
        let mut first = None;
        let mut last = None;
        let mut words = BTreeMap::new();
        for stmt in &block.stmts {
            match stmt {
                Stmt::Let {
                    dst,
                    def: Def::Expr(CoreExpr::Binary(CoreBinOp::Eq, x, y)),
                    ..
                } if last.is_none() => {
                    let Compared::Edge(bits) = self.compared(vars, x, y)? else {
                        return None;
                    };
                    words.extend(bits);
                    last = Some(*dst);
                }
                Stmt::If {
                    cond,
                    join,
                    then,
                    els,
                    ..
                } if is_false(els) => {
                    let [
                        Stmt::Let {
                            dst,
                            def: Def::Expr(CoreExpr::Binary(CoreBinOp::Eq, x, y)),
                            ..
                        },
                    ] = then.stmts.as_slice()
                    else {
                        return None;
                    };
                    if !yields(then, *dst) {
                        return None;
                    }
                    let Compared::Edge(bits) = self.compared(vars, x, y)? else {
                        return None;
                    };
                    for (w, mask) in bits {
                        *words.entry(w).or_insert(0u64) |= mask;
                    }
                    if let Some(previous) = last {
                        if !matches!(cond, CoreVal::Dynamic(t, Sort::Bool) if *t == previous) {
                            return None;
                        }
                    } else {
                        first = Some(cond);
                    }
                    last = Some(*join);
                }
                Stmt::Let {
                    dst,
                    def:
                        Def::Expr(CoreExpr::Select {
                            cond: CoreVal::Dynamic(t, Sort::Bool),
                            then_val: CoreVal::Static(yes),
                            else_val: CoreVal::Static(no),
                        }),
                    ..
                } if last == Some(*t)
                    && matches!(yes.node(), Node::Bool(true))
                    && matches!(no.node(), Node::Bool(false)) =>
                {
                    last = Some(*dst);
                }
                _ => return None,
            }
        }
        yields(block, last?).then_some((first, Compared::Edge(words.into_iter().collect())))
    }

    /// The variable reads and updates of `p`, and which of them a register has to hold
    pub fn of(p: &CoreProgram, vars: Vars<'_>) -> Self {
        let mut defs: HashMap<TempId, Part> = HashMap::new();
        let mut updates: Vec<TempId> = Vec::new();
        visit_program(p, &mut |seen| {
            let Seen::Let(dst, sort, e) = seen else {
                return;
            };
            let reads = |place: Place, side| Part::Read { place, side };
            match e {
                CoreExpr::ReadVar(var) => {
                    defs.insert(dst, reads((*var).into(), Side::Current));
                }
                CoreExpr::ReadPrime(var) => {
                    defs.insert(dst, reads((*var).into(), Side::Next));
                }
                // a part of one leaf is as cheap in a register
                CoreExpr::Binary(
                    CoreBinOp::Apply,
                    CoreVal::Dynamic(f, _),
                    CoreVal::Static(key),
                ) => {
                    if let Ok(rep) = Rep::of(sort, vars.u)
                        && let Some((place, side)) = entry_read(&defs, vars, *f, key, &rep)
                        && vars.entry(&place).is_some_and(|e| e.field.leaves() > 1)
                    {
                        defs.insert(dst, reads(place, side));
                    }
                }
                CoreExpr::Except {
                    base: CoreVal::Dynamic(base, base_sort),
                    key,
                    value,
                } => {
                    if matches!(key, CoreVal::Dynamic(..)) && sort != base_sort {
                        return;
                    }
                    let place = match defs.get(base) {
                        Some(Part::Read {
                            side: Side::Next, ..
                        })
                        | None => return,
                        Some(Part::Update { key: previous, .. })
                            if key != previous
                                && (matches!(key, CoreVal::Dynamic(..))
                                    || matches!(previous, CoreVal::Dynamic(..))) =>
                        {
                            return;
                        }
                        Some(part) => part.place().clone(),
                    };
                    if vars.replaces(&place, key) {
                        let part = Part::Update {
                            place,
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
                        if defs.get(t).is_some_and(|d|
                            d.place().whole_var().is_some_and(|var| var.index() == i)
                            && !matches!(d.read(), Some((_, Side::Next)))));
                    [same.then_some(v), None]
                }
                Seen::Let(_, _, CoreExpr::Unary(CoreUnOp::Domain | CoreUnOp::Len, f)) => {
                    let direct = matches!(f, CoreVal::Dynamic(t, _)
                        if defs.get(t).and_then(Part::read)
                            .and_then(|(place, _)| vars.entry(place))
                            .is_some_and(|e| matches!((e.field, e.rep),
                                (Field::Seq { .. }, Rep::Seq(..)))));
                    [direct.then_some(f), None]
                }
                Seen::Let(_, sort, CoreExpr::Binary(CoreBinOp::Apply, f, k)) => {
                    let fits = |t: &TempId| match k {
                        CoreVal::Static(key) => Rep::of(sort, vars.u)
                            .is_ok_and(|rep| entry_read(&defs, vars, *t, key, &rep).is_some()),
                        CoreVal::Dynamic(..) => {
                            let place = match defs.get(t) {
                                Some(Part::Read { place, .. }) => place,
                                Some(Part::Update { place, key, .. }) if key == k => place,
                                Some(Part::Update { .. }) | None => return false,
                            };
                            vars.fixed(place, k).is_some_and(|(_, r)| {
                                Rep::of(sort, vars.u).is_ok_and(|want| want == *r)
                            })
                        }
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
        let edits = live::edits(p, &defs, vars);
        for (id, edit) in &edits {
            *uses.entry(edit.read).or_default() -= 1;
            *uses.entry(edit.update).or_default() -= 1;
            if *id != edit.update {
                // the other arm yields the unchanged sequence
                *uses.entry(edit.base).or_default() -= 1;
            }
        }
        // an update no register holds reads its base as it is packed, and so the value it
        // writes where that value is an update of the very entry it replaces
        for t in updates.iter().rev() {
            if uses.get(t).copied().unwrap_or(0) == 0
                && let Some(Part::Update {
                    place,
                    base,
                    key,
                    value,
                }) = defs.get(t)
            {
                *uses.entry(*base).or_default() -= 1;
                if let Some((_, v)) = replaced_within(&defs, place, *base, key, value) {
                    *uses.entry(v).or_default() -= 1;
                }
            }
        }
        let whole = (defs.keys().copied())
            .filter(|t| uses.get(t).is_some_and(|n| *n != 0))
            .collect();
        let mut parts = Parts {
            defs,
            whole,
            edits,
            ..Self::default()
        };
        if parts.defs.values().any(|d| {
            matches!(
                d,
                Part::Update {
                    key: CoreVal::Dynamic(..),
                    ..
                }
            )
        }) {
            parts.columns = columns(p, vars, &parts);
        }
        parts
    }

    /// Whether the complete successor `state` leaves some variable as it was, whole or but for
    /// the entries it replaces, or unbuilt
    pub fn keeps_any<'v>(&self, state: impl Iterator<Item = Option<&'v CoreVal>>) -> bool {
        state.enumerate().any(|(i, v)| match v {
            None => true,
            Some(CoreVal::Dynamic(t, _)) => match self.defs.get(t) {
                Some(
                    Part::Read {
                        place,
                        side: Side::Current,
                    }
                    | Part::Update { place, .. },
                ) => place.whole_var().is_some_and(|var| var.index() == i),
                Some(Part::Read {
                    side: Side::Next, ..
                })
                | None => false,
            },
            Some(CoreVal::Static(_)) => false,
        })
    }

    /// Whether the temporary `t` stays packed in its state, so nothing reads a register of it
    pub fn stays_packed(&self, t: TempId) -> bool {
        self.columns.contains_key(&t)
            || self.edits.contains_key(&t)
            || self.defs.contains_key(&t) && !self.whole.contains(&t)
    }

    /// The column that replaces a whole row in the walk
    pub fn column(&self, id: TempId) -> Option<&CanonValue> {
        self.columns.get(&id)
    }

    /// Whether a register holds the entry of a variable that `v` is
    pub fn in_register(&self, v: &CoreVal) -> bool {
        matches!(v, CoreVal::Dynamic(t, _)
            if self.whole.contains(t)
                && self.defs.get(t).is_some_and(|p| p.place().whole_var().is_none()))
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

    /// The entry of `f` at the constant `key`, where a state holds it as `f` has it and a
    /// register has it in the form `rep`
    pub fn entry_read(
        &self,
        vars: Vars<'_>,
        f: &CoreVal,
        key: &CanonValue,
        rep: &Rep,
    ) -> Option<(Place, Side)> {
        let CoreVal::Dynamic(f, _) = f else {
            return None;
        };
        entry_read(&self.defs, vars, *f, key, rep)
    }

    /// [`replaced_within`] of the update `t`
    pub fn replaced_within(&self, t: TempId) -> Option<(Place, TempId)> {
        let Part::Update {
            place,
            base,
            key,
            value,
        } = self.defs.get(&t)?
        else {
            return None;
        };
        replaced_within(&self.defs, place, *base, key, value)
    }

    /// How `x = y` compares packed bits, where it may
    pub fn compared(&self, vars: Vars<'_>, x: &CoreVal, y: &CoreVal) -> Option<Compared> {
        compared(&self.defs, vars, x, y)
    }
}

fn yields(block: &Block, id: TempId) -> bool {
    matches!(&block.end, End::Yield(CoreVal::Dynamic(t, Sort::Bool)) if *t == id)
}

pub(super) fn is_false(block: &Block) -> bool {
    block.stmts.is_empty()
        && matches!(&block.end, End::Yield(CoreVal::Static(v)) if matches!(v.node(), Node::Bool(false)))
}

/// The fewest whole words a loop compares
const WORDS_TO_LOOP: usize = 4;

/// How many words in a row at the start of `masks` have every used bit compared, so the words
/// themselves are compared
fn whole_words(masks: &[(u64, u64)], used: &[u64]) -> usize {
    let mut next = masks.first().map_or(0, |(w, _)| *w);
    masks
        .iter()
        .take_while(|(w, mask)| {
            let whole = *w == next && used.get(*w as usize) == Some(mask);
            next += 1;
            whole
        })
        .count()
}

/// The entry of `f` at the constant `key` in the state `f` is of. An update of another entry
/// leaves this one as it was
fn entry_read(
    defs: &HashMap<TempId, Part>,
    vars: Vars<'_>,
    mut f: TempId,
    key: &CanonValue,
    rep: &Rep,
) -> Option<(Place, Side)> {
    let (place, side) = loop {
        match defs.get(&f)? {
            Part::Read { place, side } => break (place.at(key), *side),
            Part::Update {
                key: CoreVal::Static(k),
                base,
                ..
            } if k != key => f = *base,
            Part::Update { .. } => return None,
        }
    };
    (vars.entry(&place)?.rep == rep).then_some((place, side))
}

/// The entry an update replaces and the temporary it writes there, where that is the entry of
/// the current state, as it is or with entries of its own replaced, and no earlier update of
/// the chain replaced it. The rest of the entry then stays as the state packs it
fn replaced_within(
    defs: &HashMap<TempId, Part>,
    place: &Place,
    mut base: TempId,
    key: &CoreVal,
    value: &CoreVal,
) -> Option<(Place, TempId)> {
    let (CoreVal::Static(key), CoreVal::Dynamic(value, _)) = (key, value) else {
        return None;
    };
    let entry = place.at(key);
    let kept = match defs.get(value)? {
        Part::Read { place, side } => *place == entry && *side == Side::Current,
        Part::Update { place, .. } => *place == entry,
    };
    while let Part::Update {
        base: before,
        key: earlier,
        ..
    } = defs.get(&base)?
    {
        if !matches!(earlier, CoreVal::Static(k) if k != key) {
            return None;
        }
        base = *before;
    }
    kept.then_some((entry, *value))
}

/// Two values compared by their packed bits
pub enum Compared {
    /// A part of one state with a constant
    Constant(Side, Vec<PackedWord>),
    /// A part of the current state with the same one of the next
    Edge(Vec<(u64, u64)>),
}

fn compared(
    defs: &HashMap<TempId, Part>,
    vars: Vars<'_>,
    x: &CoreVal,
    y: &CoreVal,
) -> Option<Compared> {
    let read = |t: &TempId| defs.get(t)?.read();
    match (x, y) {
        (CoreVal::Dynamic(t, _), CoreVal::Static(c))
        | (CoreVal::Static(c), CoreVal::Dynamic(t, _)) => {
            let (place, side) = read(t)?;
            let mut packed = vars.packed(place, c)?;
            // only the empty sequence has the length 0
            if let Field::Seq {
                len: Length::Stored(len),
                ..
            } = vars.entry(place)?.field
                && matches!(c.node(), Node::Seq(xs) if xs.is_empty())
            {
                packed.retain(|w| w.word == len.word());
                packed.iter_mut().for_each(|w| w.mask = len.bits());
            }
            Some(Compared::Constant(side, packed))
        }
        (CoreVal::Dynamic(a, _), CoreVal::Dynamic(b, _)) => {
            let ((v, i), (w, j)) = (read(a)?, read(b)?);
            (v == w && (i, j) != (Side::Next, Side::Next)).then_some(())?;
            if i == j {
                return Some(Compared::Edge(Vec::new()));
            }
            Some(Compared::Edge(vars.entry(v)?.field.masks().ok()?))
        }
        (CoreVal::Static(_), CoreVal::Static(_)) => None,
    }
}

impl Compared {
    /// Compare only the state words selected by the operands.
    pub fn emit(
        self,
        b: &mut BlockBuilder<'_, '_>,
        states: &EdgeStates,
        used: &[u64],
    ) -> LR<StagedVal> {
        let words = used.len() as u64;
        let whole =
            |side, w| -> LR<_> { Ok(read(states.read(side)?.get(), Leaf::new(words, w, 0, 64)?)?) };
        let mut all: Option<StagedVal> = None;
        let mut and = |b: &mut BlockBuilder<'_, '_>, x: StagedVal| {
            all = Some(match all.take() {
                Some(a) => b.share("equal", a.and(x)?)?,
                None => x,
            });
            BuildResult::Ok(())
        };
        match self {
            Compared::Constant(side, packed) => {
                for p in packed {
                    let held = whole(side, p.word)?.bit_and(u64v(p.mask))?;
                    and(b, held.eq(u64v(p.bits))?)?;
                }
            }
            Compared::Edge(masks) => {
                let mut rest = masks.as_slice();
                while let [(w, mask), after @ ..] = rest {
                    let n = whole_words(rest, used);
                    if n >= WORDS_TO_LOOP {
                        let moved = b.let_val("moved", u64v(0))?;
                        let (s, t) = (states.read(Side::Current)?, states.read(Side::Next)?);
                        b.for_range_val("w", u64v(*w), u64v(w + n as u64), |b, w| {
                            let change = s.get().index(w.clone())?.bit_xor(t.get().index(w)?)?;
                            b.assign_local(&moved, moved.get().bit_or(change)?)
                        })?;
                        and(b, moved.get().eq(u64v(0))?)?;
                        rest = &rest[n..];
                        continue;
                    }
                    let moved = whole(Side::Current, *w)?
                        .bit_xor(whole(Side::Next, *w)?)?
                        .bit_and(u64v(*mask))?;
                    and(b, moved.eq(u64v(0))?)?;
                    rest = after;
                }
            }
        }
        // a variable of one possible value takes no bits
        Ok(all.unwrap_or_else(|| StagedVal::bool(true)))
    }
}
