//! Which functions the expressions of a check hand whole to an operation that may read them
//!
//! TLC keeps a function it does not list unbuilt until an operation reads all of it, and from
//! then on every holder of the function reads its graph. A function no expression reads whole
//! therefore stays unbuilt for the whole check, in whatever order TLC evaluates it. A value is
//! followed from the expression that gives it through names, arguments, tuples and records to
//! the operation that takes it

use std::collections::{HashMap, HashSet};

use crate::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, Literal, Name, OpId, Ops, PathEl};
use crate::names::{Named, Names, Scope};
use crate::plan::CheckPlan;
use crate::resolve::names_old_value;

/// How much of a value the operations that take it read
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Reading {
    /// An application enters one entry of it
    Applied,
    /// Its value is taken but not read, which builds a function over sets TLC lists
    Evaluated,
    /// An operation may read all of it
    Whole,
}

/// A value more than one expression can take
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Place {
    /// The function a definition owns
    Definition(OpId),
    /// The function the constructor gives
    Constructor(ExprId),
    /// The value of a local name or the result of an operator
    Named(Named),
    /// What the tuple or record of a name holds
    Within(Named),
}

/// Who takes a value
#[derive(Clone, Copy)]
enum Taker {
    Operation(Reading),
    /// Whoever takes the value of this place
    Place(Place),
}

/// Who takes the value of an expression, and who takes what a tuple or record of it holds.
/// Nothing reads more of the value than of what it holds
#[derive(Clone, Copy)]
struct Reader {
    value: Taker,
    within: Taker,
}

impl Reader {
    const WHOLE: Self = Self::operation(Reading::Whole);
    const EVALUATED: Self = Self::operation(Reading::Evaluated);
    const APPLIED: Self = Self::operation(Reading::Applied);

    const fn operation(reading: Reading) -> Self {
        Self {
            value: Taker::Operation(reading),
            within: Taker::Operation(reading),
        }
    }

    fn name(name: Named) -> Self {
        Self {
            value: Taker::Place(Place::Named(name)),
            within: Taker::Place(Place::Within(name)),
        }
    }

    /// The reader of a part of the tuple or record this reads
    fn part(self) -> Self {
        Self {
            value: self.within,
            within: self.within,
        }
    }

    /// The reader of a value this reads one part of
    fn selecting(self, reading: Reading) -> Self {
        Self {
            value: Taker::Operation(reading),
            within: self.within,
        }
    }
}

/// How much of each function the expressions of a check may read
#[derive(Debug, Default)]
pub struct WholeReads {
    definitions: HashSet<OpId>,
    constructors: HashMap<ExprId, Reading>,
}

impl WholeReads {
    /// Reads every expression of `ops` and `plan`. `owner` gives the definition that owns the
    /// function a definition holds, none where it holds none
    pub fn of(ops: &Ops, plan: &CheckPlan, owner: impl Fn(OpId) -> Option<OpId>) -> Self {
        let mut walk = Walk {
            ops,
            owner,
            readings: HashMap::new(),
            takes: HashMap::new(),
        };
        for (id, op) in ops.iter() {
            // what reads the value of a definition reads it where the definition is named
            if (walk.owner)(id).is_some() && walk.holder(&op.body).is_some() {
                continue;
            }
            let (scope, reader) = match op.params.is_empty() {
                true => (Scope::default(), Reader::WHOLE),
                false => (
                    Scope::default().push(Names::Parameters(&op.body, &op.params)),
                    Reader::name(Named::result(&op.body)),
                ),
            };
            walk.read(&op.body, reader, &scope);
        }
        for e in plan
            .checked_exprs()
            .chain(plan.assumes.iter().map(|(_, e)| e))
        {
            walk.read(e, Reader::WHOLE, &Scope::default());
        }
        for named in plan.alias.iter().chain(&plan.postconditions) {
            if let Some(op) = named.op() {
                walk.operator(op);
            }
        }
        walk.settle()
    }

    /// Whether an expression may read the whole function `owner` owns
    pub fn contains(&self, owner: OpId) -> bool {
        self.definitions.contains(&owner)
    }

    /// How much of a function the constructor `id` gives some expression may read, all of it for a
    /// constructor no expression read here holds
    pub fn constructor(&self, id: ExprId) -> Reading {
        (self.constructors.get(&id).copied()).unwrap_or(Reading::Whole)
    }
}

struct Walk<'a, F> {
    ops: &'a Ops,
    owner: F,
    /// What operations read of each place
    readings: HashMap<Place, Reading>,
    /// The places whose value the taker of each place takes
    takes: HashMap<Place, Vec<Place>>,
}

impl<'a, F: Fn(OpId) -> Option<OpId>> Walk<'a, F> {
    /// The owner of the function `e` names
    fn holder(&self, e: &Expr) -> Option<OpId> {
        match &e.kind {
            ExprKind::Label(x) => self.holder(x),
            ExprKind::Call(op, args) if args.is_empty() => (self.owner)(*op),
            _ => None,
        }
    }

    fn taken(&mut self, taker: Taker, place: Place) {
        match taker {
            Taker::Operation(reading) => {
                let seen = self.readings.entry(place).or_insert(reading);
                *seen = reading.max(*seen);
            }
            Taker::Place(from) => self.takes.entry(from).or_default().push(place),
        }
    }

    fn named(&mut self, name: Named, reader: Reader) {
        self.taken(reader.value, Place::Named(name));
        self.taken(reader.within, Place::Within(name));
    }

    /// Notes that `op` is called from where the syntax does not tell who takes its result
    fn operator(&mut self, op: OpId) {
        match (self.owner)(op) {
            Some(owner) => {
                self.taken(Taker::Operation(Reading::Whole), Place::Definition(owner));
            }
            None => self.named(Named::result(&self.ops[op].body), Reader::WHOLE),
        }
    }

    /// Hands each of `args` to the parameter it is for, where the body `of` reads it
    fn arguments(&mut self, of: &Expr, params: &[u32], args: &'a [Expr], scope: &Scope<'a>) {
        for (i, x) in args.iter().enumerate() {
            let reader = match params.get(i) {
                Some(0) => Reader::name(Named::parameter(of, i)),
                Some(_) | None => Reader::WHOLE,
            };
            self.read(x, reader, scope);
        }
    }

    fn whole(&mut self, e: &'a Expr, scope: &Scope<'a>) {
        self.read(e, Reader::WHOLE, scope);
    }

    /// Adds what evaluating `e`, whose value `reader` takes, may read
    fn read(&mut self, e: &'a Expr, reader: Reader, scope: &Scope<'a>) {
        if let Some(owner) = self.holder(e) {
            return self.taken(reader.value, Place::Definition(owner));
        }
        match &e.kind {
            ExprKind::OpRef(op) => self.operator(*op),
            ExprKind::Label(x) => self.read(x, reader, scope),
            ExprKind::Local(slot) => match scope.definition(*slot) {
                Some((def, _)) if !def.params.is_empty() => {
                    self.named(Named::result(&def.body), Reader::WHOLE);
                }
                Some(_) | None => {
                    if let Some(name) = scope.named(*slot) {
                        self.named(name, reader);
                    }
                }
            },
            ExprKind::Call(op, args) if !args.is_empty() => {
                let ops = self.ops;
                let def = &ops[*op];
                self.named(Named::result(&def.body), reader);
                // TLC may compute an operator of a library in Java
                match def.library {
                    true => args.iter().for_each(|x| self.whole(x, scope)),
                    false => self.arguments(&def.body, &def.params, args, scope),
                }
            }
            ExprKind::CallLocal(slot, args) => match scope.definition(*slot) {
                Some((def, _)) => {
                    self.named(Named::result(&def.body), reader);
                    self.arguments(&def.body, &def.params, args, scope);
                }
                None => args.iter().for_each(|x| self.whole(x, scope)),
            },
            ExprKind::Let(group, body) => {
                let scope = scope.push(Names::Definitions(group));
                for def in &group.defs {
                    let reader = Reader::name(Named::result(&def.body));
                    match def.params.is_empty() {
                        true => self.read(&def.body, reader, &scope),
                        false => {
                            let names = Names::Parameters(&def.body, &def.params);
                            self.read(&def.body, reader, &scope.push(names));
                        }
                    }
                }
                self.read(body, reader, &scope);
            }
            ExprKind::If(cond, yes, no) => {
                self.whole(cond, scope);
                self.read(yes, reader, scope);
                self.read(no, reader, scope);
            }
            ExprKind::Tuple(parts) => {
                (parts.iter()).for_each(|x| self.read(x, reader.part(), scope));
            }
            ExprKind::Record(fields) => {
                (fields.iter()).for_each(|(_, x)| self.read(x, reader.part(), scope));
            }
            // TLC lists a set of one member without reading the member
            ExprKind::SetEnum(members) if let [only] = members.as_slice() => {
                self.read(only, reader.part(), scope);
            }
            ExprKind::Builtin(BuiltinId::Len | BuiltinId::Cardinality, args)
                if let [listed] = args.as_slice()
                    && matches!(listed.kind, ExprKind::Tuple(_) | ExprKind::SetEnum(_)) =>
            {
                self.read(listed, Reader::EVALUATED, scope);
            }
            ExprKind::Builtin(BuiltinId::Domain, args) => {
                for x in args {
                    self.read(x, Reader::EVALUATED, scope);
                }
            }
            ExprKind::FuncCons(..) => {
                let place = Place::Constructor(e.id());
                self.taken(Taker::Operation(Reading::Applied), place);
                self.taken(reader.value, place);
                self.children(e, scope);
            }
            ExprKind::App(f, args) => {
                args.iter().for_each(|x| self.whole(x, scope));
                self.read_applied(f, args, reader, scope);
            }
            ExprKind::Field(r, name) => self.read_field(r, name, reader, scope),
            ExprKind::Except(f, updates) => self.read_updated(f, updates, reader, scope),
            ExprKind::Quant(_, binds, body) | ExprKind::SetMap(body, binds) => {
                let mut inner = scope.clone();
                for bind in binds {
                    self.read_bound(binds, bind, scope);
                    inner = inner.push(Names::Members(bind));
                }
                self.whole(body, &inner);
            }
            _ => self.children(e, scope),
        }
    }

    fn children(&mut self, e: &'a Expr, scope: &Scope<'a>) {
        e.kind.scoped_children(|x, at| {
            self.read(x, Reader::WHOLE, &scope.values(at.frames()));
        });
    }

    fn read_applied(&mut self, f: &'a Expr, args: &[Expr], reader: Reader, scope: &Scope<'a>) {
        let ExprKind::Tuple(parts) = &f.kind else {
            return self.read(f, reader.selecting(Reading::Applied), scope);
        };
        let selected = match args {
            [arg] => match arg.kind {
                ExprKind::Lit(Literal::Int(i)) => usize::try_from(i).ok(),
                _ => None,
            },
            _ => None,
        };
        for (i, part) in parts.iter().enumerate() {
            let reader = match selected {
                Some(at) if at != i + 1 => Reader::APPLIED,
                Some(_) | None => reader,
            };
            self.read(part, reader, scope);
        }
    }

    fn read_field(&mut self, r: &'a Expr, name: &Name, reader: Reader, scope: &Scope<'a>) {
        let ExprKind::Record(fields) = &r.kind else {
            return self.read(r, reader.selecting(Reading::Evaluated), scope);
        };
        for (field, x) in fields {
            let reader = match field == name {
                true => reader,
                false => Reader::EVALUATED,
            };
            self.read(x, reader, scope);
        }
    }

    /// An EXCEPT copies a function it does not build, and drops a field it replaces
    fn read_updated(
        &mut self,
        f: &'a Expr,
        updates: &'a [(Vec<PathEl>, Expr)],
        reader: Reader,
        scope: &Scope<'a>,
    ) {
        for (path, new) in updates {
            for el in path {
                if let PathEl::Idx(keys) = el {
                    keys.iter().for_each(|k| self.whole(k, scope));
                }
            }
            self.whole(new, &scope.values(1));
        }
        let ExprKind::Record(fields) = &f.kind else {
            let reader = match updates.iter().any(|(_, new)| names_old_value(new)) {
                true => Reader::WHOLE,
                false => reader,
            };
            return self.read(f, reader.selecting(Reading::Evaluated), scope);
        };
        for (field, x) in fields {
            let mut at = (updates.iter())
                .filter(
                    |(path, _)| matches!(path.first(), Some(PathEl::Field(name)) if name == field),
                )
                .peekable();
            let kept = at.peek().is_none();
            let reader = if at.clone().any(|(_, new)| names_old_value(new)) {
                Reader::WHOLE
            } else if !kept && at.any(|(path, _)| path.len() == 1) {
                Reader::EVALUATED
            } else {
                reader.part()
            };
            self.read(x, reader, scope);
        }
    }

    /// The set `bind` ranges over. TLC lists a set of one member without reading the member, so
    /// the names of the bound alone tell what takes it
    fn read_bound(&mut self, binds: &[Bind], bind: &'a Bind, scope: &Scope<'a>) {
        let ExprKind::SetEnum(members) = &bind.set.kind else {
            return self.whole(&bind.set, scope);
        };
        let ([only], true) = (members.as_slice(), binds.iter().all(|b| !b.shares_set)) else {
            return self.whole(&bind.set, scope);
        };
        self.read(only, Reader::EVALUATED, scope);
        match &only.kind {
            ExprKind::Tuple(parts) if bind.tuple && parts.len() == bind.n as usize => {
                for (i, part) in parts.iter().enumerate() {
                    self.read(part, Reader::name(Named::member(bind, i)), scope);
                }
            }
            _ if bind.tuple => self.whole(only, scope),
            _ => self.read(only, Reader::name(Named::member(bind, 0)), scope),
        }
    }

    /// Follows what each place is read for to every value it takes
    fn settle(mut self) -> WholeReads {
        let mut changed: Vec<Place> = self.readings.keys().copied().collect();
        while let Some(from) = changed.pop() {
            let reading = self.readings[&from];
            let held = match from {
                Place::Named(name) => Some(Place::Within(name)),
                Place::Within(_) | Place::Definition(_) | Place::Constructor(_) => None,
            };
            for &to in self.takes.get(&from).into_iter().flatten().chain(&held) {
                let seen = self.readings.get(&to);
                if seen.is_none_or(|seen| *seen < reading) {
                    self.readings.insert(to, reading);
                    changed.push(to);
                }
            }
        }
        let mut found = WholeReads::default();
        for (place, reading) in self.readings {
            match place {
                Place::Definition(op) if reading == Reading::Whole => {
                    found.definitions.insert(op);
                }
                Place::Constructor(id) => {
                    found.constructors.insert(id, reading);
                }
                Place::Definition(_) | Place::Named(_) | Place::Within(_) => {}
            }
        }
        found
    }
}
