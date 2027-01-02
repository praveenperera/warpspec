//! What makes each temporary and where its value goes, which names a value that does not fit

use std::collections::HashMap;

use warpspec_sema::hir::VarId;
use warpspec_value::canon::{CanonValue, Node};

use crate::pipeline::core_ir::visit::{Seen, Visit};
use crate::pipeline::core_ir::{
    Block, Collect, CoreBinOp, CoreExpr, CoreProgram, CoreUnOp, CoreVal, End, SetOp, SetSource,
    TempId,
};
use crate::pipeline::lower::state::Field;

/// An operator whose result is a longer sequence than an operand
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lengthens {
    Append,
    Concat,
}

/// What a walk is making
#[derive(Clone, Copy, Debug)]
pub enum Making {
    /// A value `operator` gives, in TLA+ or in words
    Value {
        operator: &'static str,
        /// The operator that lengthened the value or a part of it, where it is one
        lengthens: Option<Lengthens>,
        /// Where the next state holds it, where that is one place
        home: Option<Home>,
    },
    /// The next value of a state variable, or a part of it, as the state stores it
    Stored {
        variable: VarId,
        lengthens: Option<Lengthens>,
    },
    /// The value of the cfg's VIEW
    View,
}

/// The variable whose next value a value is or is part of
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Home {
    pub variable: VarId,
    /// Whether it is a sequence there and the words that hold it are full
    pub full: bool,
}

/// A temporary whose value another holds, and where
struct Part {
    id: TempId,
    step: Step,
}

/// The way from a value to a part of it
enum Step {
    /// To the value itself
    Same,
    /// To the component at this place of a tuple, counted from 0
    Place(usize),
    /// To this field of a record
    Named(String),
    /// To an entry no step tells from the others: one of a function or a sequence, which have one
    /// form for all, or one only a run knows
    Entry,
}

impl Step {
    /// To the entry at `key`, whatever holds it
    fn to(key: &CanonValue) -> Self {
        match key.node() {
            Node::Int(i) => (usize::try_from(i).ok())
                .and_then(|i| i.checked_sub(1))
                .map_or(Self::Entry, Self::Place),
            Node::Str(name) => Self::Named(name.as_str().into()),
            Node::Bool(_)
            | Node::Model(_)
            | Node::Set(_)
            | Node::Seq(_)
            | Node::Rec(_)
            | Node::Fun(_) => Self::Entry,
        }
    }

    /// The stored part of `field` this leads to
    fn from<'f>(&self, field: &'f Field) -> Option<&'f Field> {
        match (self, field) {
            (Self::Same, _) => Some(field),
            (Self::Named(name), Field::Record(fs)) => {
                fs.iter().find(|(n, _)| n == name).map(|(_, f)| f)
            }
            (Self::Place(i), Field::Tuple(fs)) => fs.get(*i),
            (Self::Place(_) | Self::Entry, Field::Record(_))
            | (Self::Named(_) | Self::Entry, Field::Tuple(_)) => None,
            (
                Self::Place(_) | Self::Named(_) | Self::Entry,
                Field::Fun { range: fs, .. }
                | Field::Map { range: fs, .. }
                | Field::Seq { elems: fs, .. },
            ) => fs.first(),
            (
                Self::Place(_) | Self::Named(_) | Self::Entry,
                Field::Handle(_)
                | Field::Bool(_)
                | Field::Int { .. }
                | Field::Enum { .. }
                | Field::BitSet { .. }
                | Field::Sparse { .. },
            ) => None,
        }
    }
}

impl Making {
    pub fn of(operator: &'static str) -> Self {
        Self::Value {
            operator,
            lengthens: None,
            home: None,
        }
    }
}

/// What a program says of the value of each temporary
#[derive(Debug, Default)]
pub struct Made(HashMap<TempId, Making>);

/// The walk of a program [`Made::by`] takes
#[derive(Default)]
struct Values {
    made: HashMap<TempId, Making>,
    parts: HashMap<TempId, Vec<Part>>,
    /// The value each successor gives a variable
    next: Vec<(TempId, usize)>,
}

impl Values {
    /// Binds `dst` to what `operator` makes of the values it holds
    fn bind(
        &mut self,
        dst: TempId,
        operator: &'static str,
        lengthens: Option<Lengthens>,
        held: Vec<Part>,
    ) {
        let lengthens = lengthens.or_else(|| {
            one(held
                .iter()
                .filter_map(|part| match self.made.get(&part.id) {
                    Some(Making::Value { lengthens, .. }) => *lengthens,
                    Some(Making::Stored { .. } | Making::View) | None => None,
                }))
        });
        let value = Making::Value {
            operator,
            lengthens,
            home: None,
        };
        self.made.insert(dst, value);
        self.parts.insert(dst, held);
    }
}

impl Visit<'_> for Values {
    fn seen(&mut self, event: Seen<'_>) {
        match event {
            Seen::Let(dst, _, e) => {
                let lengthens = match e {
                    CoreExpr::Binary(CoreBinOp::Append, ..) => Some(Lengthens::Append),
                    CoreExpr::Binary(CoreBinOp::Concat, ..) => Some(Lengthens::Concat),
                    CoreExpr::Val(_)
                    | CoreExpr::ReadVar(_)
                    | CoreExpr::ReadPrime(_)
                    | CoreExpr::Unary(..)
                    | CoreExpr::Binary(..)
                    | CoreExpr::Select { .. }
                    | CoreExpr::Set(_)
                    | CoreExpr::First(_)
                    | CoreExpr::MakeSeq(_)
                    | CoreExpr::MakeRecord(_)
                    | CoreExpr::Except { .. }
                    | CoreExpr::Insert { .. }
                    | CoreExpr::Convert { .. }
                    | CoreExpr::Arena { .. } => None,
                };
                self.bind(dst, operator(e), lengthens, held(e));
            }
            Seen::State(i, CoreVal::Dynamic(id, _)) => self.next.push((*id, i)),
            Seen::State(_, CoreVal::Static(_))
            | Seen::Producer(..)
            | Seen::Coerce(..)
            | Seen::Key(_)
            | Seen::Val(..) => {}
        }
    }

    fn joined(&mut self, dst: TempId, arms: [&Block; 2]) {
        let mut held = Vec::new();
        for arm in arms {
            yielded(arm, &mut held);
        }
        self.bind(dst, UNNAMED, None, held);
    }
}

impl Made {
    /// What `p` says, whose variables are stored as `fields`
    pub fn by(p: &CoreProgram, fields: &[Field]) -> Self {
        let mut values = Values::default();
        values.search(p);
        let Values {
            mut made,
            parts,
            next,
        } = values;
        let mut stored: Vec<_> = (next.into_iter())
            .map(|(id, i)| (id, VarId::from_index(i), fields.get(i)))
            .collect();
        let mut homes: HashMap<TempId, Option<Home>> = HashMap::new();
        while let Some((id, variable, field)) = stored.pop() {
            let home = Home {
                variable,
                full: field.is_some_and(Field::is_full),
            };
            let known = homes.get(&id).copied();
            let to = known.map_or(Some(home), |held| held.filter(|h| *h == home));
            if known == Some(to) {
                continue;
            }
            homes.insert(id, to);
            for part in parts.get(&id).into_iter().flatten() {
                let at = field.and_then(|f| part.step.from(f));
                stored.push((part.id, variable, at));
            }
        }
        for (id, to) in homes {
            if let Some(Making::Value { home, .. }) = made.get_mut(&id) {
                *home = to;
            }
        }
        Self(made)
    }

    pub fn value(&self, id: TempId) -> Option<Making> {
        self.0.get(&id).copied()
    }

    /// `v` as the state stores it in `variable`
    pub fn stored(&self, variable: VarId, v: &CoreVal) -> Making {
        let lengthens = match v {
            CoreVal::Dynamic(id, _) => match self.0.get(id) {
                Some(Making::Value { lengthens, .. }) => *lengthens,
                Some(Making::Stored { .. } | Making::View) | None => None,
            },
            CoreVal::Static(_) => None,
        };
        Making::Stored {
            variable,
            lengthens,
        }
    }
}

/// Adds the temporaries `b` can yield
fn yielded(b: &Block, out: &mut Vec<Part>) {
    match &b.end {
        End::Yield(CoreVal::Dynamic(id, _)) => out.push(Part {
            id: *id,
            step: Step::Same,
        }),
        End::Yield(CoreVal::Static(_)) | End::Raise(_) => {}
        End::If { then, els, .. } => {
            yielded(then, out);
            yielded(els, out);
        }
    }
}

/// The temporaries whose values the value of `e` holds as they are
fn held(e: &CoreExpr) -> Vec<Part> {
    let part = |v: &CoreVal, step: Step| match v {
        CoreVal::Dynamic(id, _) => Some(Part { id: *id, step }),
        CoreVal::Static(_) => None,
    };
    match e {
        CoreExpr::Val(v) | CoreExpr::Convert { value: v, .. } => {
            part(v, Step::Same).into_iter().collect()
        }
        CoreExpr::Select {
            then_val, else_val, ..
        } => ([then_val, else_val].into_iter())
            .filter_map(|v| part(v, Step::Same))
            .collect(),
        CoreExpr::MakeSeq(vs) => (vs.iter().enumerate())
            .filter_map(|(i, v)| part(v, Step::Place(i)))
            .collect(),
        CoreExpr::MakeRecord(fs) => (fs.iter())
            .filter_map(|(name, v)| part(v, Step::Named(name.to_string())))
            .collect(),
        CoreExpr::Except { base, key, value } => {
            let step = match key {
                CoreVal::Static(key) => Step::to(key),
                CoreVal::Dynamic(..) => Step::Entry,
            };
            (part(base, Step::Same).into_iter())
                .chain(part(value, step))
                .collect()
        }
        CoreExpr::Insert { base, key, value } => (part(base, Step::Same).into_iter())
            .chain(part(value, Step::to(key)))
            .collect(),
        CoreExpr::ReadVar(_)
        | CoreExpr::ReadPrime(_)
        | CoreExpr::Unary(..)
        | CoreExpr::Binary(..)
        | CoreExpr::Set(_)
        | CoreExpr::First(_)
        | CoreExpr::Arena { .. } => vec![],
    }
}

/// What is said of a value whose operator has no name
const UNNAMED: &str = "an expression";

/// The operator of `e` as TLA+ writes it, in words where it has no name
fn operator(e: &CoreExpr) -> &'static str {
    match e {
        CoreExpr::Binary(CoreBinOp::Append, ..) => "Append",
        CoreExpr::Binary(CoreBinOp::Concat, ..) => r"\o",
        CoreExpr::Unary(CoreUnOp::Tail, _) => "Tail",
        CoreExpr::Except { .. } => "EXCEPT",
        CoreExpr::MakeSeq(_) => "a tuple",
        CoreExpr::MakeRecord(_) => "a record",
        CoreExpr::Insert { .. } => "a function",
        CoreExpr::Set(set) => match &set.source {
            SetSource::Listed(_) => "a listed set",
            SetSource::Combine(SetOp::Union, ..) => r"\cup",
            SetSource::Combine(SetOp::Intersect, ..) => r"\cap",
            SetSource::Combine(SetOp::Difference, ..) => r"\",
            SetSource::Flatten(_) => "UNION",
            SetSource::Power(_) => "SUBSET",
            SetSource::Image { .. } => "a set map",
            SetSource::Comprehension { kind, .. } => match kind {
                Collect::Filter => "a set filter",
                Collect::Map => "a set map",
            },
        },
        CoreExpr::Val(_)
        | CoreExpr::ReadVar(_)
        | CoreExpr::ReadPrime(_)
        | CoreExpr::Unary(..)
        | CoreExpr::Binary(..)
        | CoreExpr::Select { .. }
        | CoreExpr::First(_)
        | CoreExpr::Convert { .. }
        | CoreExpr::Arena { .. } => UNNAMED,
    }
}

/// The one value `all` are, none where they differ or there are none
fn one<T: PartialEq>(mut all: impl Iterator<Item = T>) -> Option<T> {
    let first = all.next()?;
    all.all(|x| x == first).then_some(first)
}
