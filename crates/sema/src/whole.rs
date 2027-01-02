//! Which functions the expressions of a check hand whole to an operation that may read them
//!
//! TLC keeps a function it does not list unbuilt until an operation reads all of it, and from
//! then on every holder of the function reads its graph. A definition no expression reads whole
//! therefore stays unbuilt for the whole check, in whatever order TLC evaluates it

use std::collections::HashSet;

use crate::hir::{Bind, BuiltinId, Expr, ExprKind, Literal, Name, OpId, Ops, PathEl};
use crate::plan::CheckPlan;
use crate::resolve::frame_reads;

/// Who takes the value of an expression
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reader {
    /// An operation that may read all of it
    Whole,
    None,
}

/// The functions some expression of a check may read whole, by the definition that owns each
#[derive(Debug, Default)]
pub struct WholeReads(HashSet<OpId>);

impl WholeReads {
    /// Reads every expression of `ops` and `plan`. `owner` gives the definition that owns the
    /// function a definition holds, none where it holds none
    pub fn of(ops: &Ops, plan: &CheckPlan, owner: impl Fn(OpId) -> Option<OpId>) -> Self {
        let mut walk = Walk {
            owner,
            found: HashSet::new(),
        };
        for (id, op) in ops.iter() {
            // what reads the value of a definition reads it where the definition is named
            let result = match (walk.owner)(id) {
                Some(_) => Reader::None,
                None => Reader::Whole,
            };
            walk.read(&op.body, result);
        }
        for e in plan
            .checked_exprs()
            .chain(plan.assumes.iter().map(|(_, e)| e))
        {
            walk.read(e, Reader::Whole);
        }
        for named in plan.alias.iter().chain(&plan.postconditions) {
            let owner = named.op().and_then(&walk.owner);
            walk.found.extend(owner);
        }
        Self(walk.found)
    }

    /// Whether an expression may read the whole function `owner` owns
    pub fn contains(&self, owner: OpId) -> bool {
        self.0.contains(&owner)
    }
}

struct Walk<F> {
    owner: F,
    found: HashSet<OpId>,
}

impl<F: Fn(OpId) -> Option<OpId>> Walk<F> {
    /// The owner of the function `e` names
    fn holder(&self, e: &Expr) -> Option<OpId> {
        match &e.kind {
            ExprKind::Label(x) => self.holder(x),
            ExprKind::Call(op, args) if args.is_empty() => (self.owner)(*op),
            _ => None,
        }
    }

    /// Adds the functions that evaluating `e`, whose value `reader` takes, may build
    fn read(&mut self, e: &Expr, reader: Reader) {
        if let Some(owner) = self.holder(e) {
            if reader == Reader::Whole {
                self.found.insert(owner);
            }
            return;
        }
        match &e.kind {
            ExprKind::OpRef(op) => {
                if let Some(owner) = (self.owner)(*op) {
                    self.found.insert(owner);
                }
            }
            ExprKind::Label(x) => self.read(x, reader),
            ExprKind::Let(group, body) => {
                for def in &group.defs {
                    self.read(&def.body, Reader::Whole);
                }
                self.read(body, reader);
            }
            ExprKind::If(cond, yes, no) => {
                self.read(cond, Reader::Whole);
                self.read(yes, reader);
                self.read(no, reader);
            }
            ExprKind::Tuple(parts) => parts.iter().for_each(|x| self.read(x, reader)),
            ExprKind::Record(fields) => fields.iter().for_each(|(_, x)| self.read(x, reader)),
            ExprKind::Builtin(BuiltinId::Domain, args) => {
                for x in args {
                    if self.holder(x).is_none() {
                        self.read(x, Reader::Whole);
                    }
                }
            }
            ExprKind::App(f, args) => {
                args.iter().for_each(|x| self.read(x, Reader::Whole));
                self.read_applied(f, args, reader);
            }
            ExprKind::Field(r, name) => self.read_field(r, name, reader),
            ExprKind::Except(f, updates) => self.read_updated(f, updates, reader),
            ExprKind::Quant(_, binds, body) | ExprKind::SetMap(body, binds) => {
                self.read_bound(binds, body);
                self.read(body, Reader::Whole);
            }
            _ => e.each_child(&mut |x| self.read(x, Reader::Whole)),
        }
    }

    fn read_applied(&mut self, f: &Expr, args: &[Expr], reader: Reader) {
        if self.holder(f).is_some() {
            return;
        }
        let ExprKind::Tuple(parts) = &f.kind else {
            return self.read(f, Reader::Whole);
        };
        let selected = match args {
            [arg] => match arg.kind {
                ExprKind::Lit(Literal::Int(i)) => usize::try_from(i).ok(),
                _ => None,
            },
            _ => None,
        };
        for (i, part) in parts.iter().enumerate() {
            self.read(
                part,
                match selected {
                    Some(at) if at != i + 1 => Reader::None,
                    Some(_) | None => reader,
                },
            );
        }
    }

    fn read_field(&mut self, r: &Expr, name: &Name, reader: Reader) {
        let ExprKind::Record(fields) = &r.kind else {
            return self.read(r, Reader::Whole);
        };
        for (field, x) in fields {
            self.read(
                x,
                match field == name {
                    true => reader,
                    false => Reader::None,
                },
            );
        }
    }

    /// An EXCEPT copies a function it does not build, and drops a field it replaces
    fn read_updated(&mut self, f: &Expr, updates: &[(Vec<PathEl>, Expr)], reader: Reader) {
        for (path, new) in updates {
            for el in path {
                if let PathEl::Idx(keys) = el {
                    keys.iter().for_each(|k| self.read(k, Reader::Whole));
                }
            }
            self.read(new, Reader::Whole);
        }
        if self.holder(f).is_some() {
            return;
        }
        let ExprKind::Record(fields) = &f.kind else {
            return self.read(f, Reader::Whole);
        };
        for (field, x) in fields {
            let replaced = updates.iter().any(|(path, new)| {
                matches!(path.as_slice(), [PathEl::Field(name)] if name == field)
                    && frame_reads(new, 0, 1) == [false]
            });
            self.read(
                x,
                match replaced {
                    true => Reader::None,
                    false => reader,
                },
            );
        }
    }

    /// The sets `binds` range over. TLC lists a set of one member without reading the member,
    /// so a name `body` leaves out reads nothing
    fn read_bound(&mut self, binds: &[Bind], body: &Expr) {
        for (i, bind) in binds.iter().enumerate() {
            let only = match &bind.set.kind {
                ExprKind::SetEnum(members) if binds.iter().all(|b| !b.shares_set) => {
                    match members.as_slice() {
                        [only] => Some(only),
                        _ => None,
                    }
                }
                _ => None,
            };
            let Some(only) = only else {
                self.read(&bind.set, Reader::Whole);
                continue;
            };
            let frame = (binds.len() - 1 - i) as u32;
            let reads = frame_reads(body, frame, bind.n as usize);
            let reader = |read: bool| match read {
                true => Reader::Whole,
                false => Reader::None,
            };
            match &only.kind {
                ExprKind::Tuple(parts) if bind.tuple && parts.len() == reads.len() => {
                    for (part, read) in parts.iter().zip(reads) {
                        self.read(part, reader(read));
                    }
                }
                _ => self.read(only, reader(bind.tuple || reads != [false])),
            }
        }
    }
}
