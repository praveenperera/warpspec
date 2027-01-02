//! What TLC holds of a function it computes at startup, at each operation that can tell
//!
//! TLC keeps `[x \in S |-> e]` unbuilt over a set it does not list, until an operation reads
//! the whole function. From then on every holder of it reads its graph. Three operations tell
//! the forms apart: a lookup at a key longer than the function's bounds, an `EXCEPT` at a key
//! whose test against the domain fails, and `DOMAIN`, which gives the set as written or the
//! listed keys of the graph. Every other operation gives the same answer, so none asks here.
//!
//! The syntax settles the form in two cases. Where no expression of the check hands the whole
//! function to an operation that reads it, TLC never builds it: [`KeptFunctions`] tells that of
//! a definition. Where TLC evaluates such an operation on every path to this one, it has:
//! [`HeldFunctions`] tells that of an operation. Anything else is [`Held::Either`], never a
//! guess

use std::collections::{BTreeSet, HashMap, HashSet};

use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, Literal, Name, OpId, PathEl};
use warpspec_sema::resolve::frame_reads;
use warpspec_sema::startup::CompilerInput;
use warpspec_value::canon::{AdmissionError, Decline, LazyState};

use super::callgraph::{CallGraph, kept};
use super::forms::{FormScope, SetClass, constructed_unbuilt};

/// The form in which an operation finds a function
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Held {
    /// No operation has built it
    Unbuilt,
    /// An operation TLC evaluated before this one built it
    Built,
    /// The order in which TLC evaluates the check's operations decides
    Either,
}

/// The function a definition holds. Definitions that hold the same one name the same owner
#[derive(Clone, Copy)]
struct Function {
    owner: OpId,
    bounds: usize,
    made: Made,
}

/// When TLC constructs the function of a definition
#[derive(Clone, Copy)]
enum Made {
    /// Startup computed it, and left it in this form
    Startup(LazyState),
    /// Startup leaves it to the first use, as nothing before the search reads it
    FirstUse,
}

type Owners = BTreeSet<OpId>;

/// The functions the check's definitions hold that startup did not list, with those some
/// operation may build. The syntax alone tells, whatever form a bound has
pub(crate) struct KeptFunctions {
    functions: HashMap<OpId, Function>,
    read_whole: HashSet<OpId>,
}

/// What TLC holds of each kept function at each operation of the search
pub(crate) struct HeldFunctions {
    kept: KeptFunctions,
    points: Points,
}

/// What the forms of the bounds and the order of evaluation tell of the kept functions
#[derive(Default)]
pub(super) struct Points {
    /// Those left to their first use that TLC then constructs without computing an entry
    unbuilt: HashSet<OpId>,
    /// Those TLC has built wherever it evaluates the application, `EXCEPT` or `DOMAIN`
    built_before: HashMap<ExprId, Owners>,
}

impl HeldFunctions {
    pub(super) fn new(kept: KeptFunctions, points: Points) -> Self {
        Self { kept, points }
    }

    pub(crate) fn kept(&self) -> &KeptFunctions {
        &self.kept
    }

    /// What TLC holds of the function of the definition `op` at the operation `at`
    pub(crate) fn at(&self, op: OpId, at: Option<ExprId>) -> Held {
        let Some(f) = self.kept.functions.get(&op) else {
            return Held::Either;
        };
        let built = || {
            at.and_then(|at| self.points.built_before.get(&at))
                .is_some_and(|owners| owners.contains(&f.owner))
        };
        match self.kept.throughout(f) {
            Throughout::Built => Held::Built,
            Throughout::Unbuilt => Held::Unbuilt,
            Throughout::Unread if self.points.unbuilt.contains(&f.owner) => Held::Unbuilt,
            Throughout::Unread | Throughout::Read if built() => Held::Built,
            Throughout::Unread | Throughout::Read => Held::Either,
        }
    }
}

/// What the syntax tells of a kept function for the whole search
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Throughout {
    Built,
    Unbuilt,
    /// No operation builds it, so it stays as its first use constructs it
    Unread,
    /// Some operation may build it
    Read,
}

impl KeptFunctions {
    pub(super) fn of(input: &CompilerInput<'_>) -> Self {
        let mut kept = Self {
            functions: functions(input),
            read_whole: HashSet::new(),
        };
        if !kept.functions.is_empty() {
            kept.find_readers(input);
        }
        kept
    }

    pub(super) fn points(
        &self,
        input: &CompilerInput<'_>,
        steps: &[&Expr],
        graph: &CallGraph<'_>,
        constants: FormScope<'_>,
    ) -> Points {
        if self.functions.is_empty() {
            return Points::default();
        }
        let unbuilt = (self.functions.values())
            .filter(|f| matches!(f.made, Made::FirstUse))
            .map(|f| f.owner)
            .filter(|op| constructed_unbuilt(input, constants, &input.program.ops[*op].body))
            .collect();
        Points {
            unbuilt,
            built_before: self.order(input, steps, graph),
        }
    }

    fn throughout(&self, f: &Function) -> Throughout {
        match f.made {
            Made::Startup(LazyState::Built) => Throughout::Built,
            _ if self.read_whole.contains(&f.owner) => Throughout::Read,
            Made::Startup(LazyState::Unbuilt) => Throughout::Unbuilt,
            Made::Startup(LazyState::Unsettled) => Throughout::Read,
            Made::FirstUse => Throughout::Unread,
        }
    }

    /// The definition `e` names, where startup did not list its function
    pub(super) fn definition(&self, e: &Expr) -> Option<OpId> {
        match &e.kind {
            ExprKind::Label(x) => self.definition(x),
            ExprKind::Call(op, args) if args.is_empty() => {
                self.functions.contains_key(op).then_some(*op)
            }
            _ => None,
        }
    }

    /// The class of `DOMAIN f`, whose function constructs its domain in the class `written`
    pub(super) fn domain_class(&self, f: &Expr, written: SetClass) -> SetClass {
        let Some(f) = self.named(f) else {
            return written;
        };
        match (self.throughout(&f), written.reduces()) {
            (Throughout::Built, _) => written.listed(),
            (Throughout::Read, Some(false) | None) => SetClass::Unknown,
            (Throughout::Read, Some(true)) | (Throughout::Unbuilt | Throughout::Unread, _) => {
                written
            }
        }
    }

    /// The function `e` names
    fn named(&self, e: &Expr) -> Option<Function> {
        self.functions.get(&self.definition(e)?).copied()
    }

    fn find_readers(&mut self, input: &CompilerInput<'_>) {
        for (id, op) in input.program.ops.iter() {
            // what reads the value of a definition reads it where the definition is named
            let result = match self.functions.contains_key(&id) {
                true => Reader::None,
                false => Reader::Whole,
            };
            self.read(&op.body, result);
        }
        let plan = input.plan;
        for e in plan
            .checked_exprs()
            .chain(plan.assumes.iter().map(|(_, e)| e))
        {
            self.read(e, Reader::Whole);
        }
    }

    /// Adds the functions that evaluating `e`, whose value `reader` takes, may build
    fn read(&mut self, e: &Expr, reader: Reader) {
        if let Some(f) = self.named(e) {
            if reader == Reader::Whole {
                self.read_whole.insert(f.owner);
            }
            return;
        }
        match &e.kind {
            ExprKind::OpRef(op) => {
                if let Some(f) = self.functions.get(op).copied() {
                    self.read_whole.insert(f.owner);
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
                    if self.named(x).is_none() {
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
        if self.named(f).is_some() {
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
        if self.named(f).is_some() {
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

    /// Finds what TLC has built before each operation, from the roots down
    fn order(
        &self,
        input: &CompilerInput<'_>,
        steps: &[&Expr],
        graph: &CallGraph<'_>,
    ) -> HashMap<ExprId, Owners> {
        let initial = self.built_by_init(input);
        let after_init: HashSet<ExprId> = (steps.iter().map(|e| e.id()))
            .chain(input.checks.invariants.iter().map(|c| c.expr.id()))
            .collect();
        let mut called = HashMap::new();
        loop {
            let mut walk = Order {
                kept: self,
                input,
                called: HashMap::new(),
                before: HashMap::new(),
            };
            for root in &graph.written {
                match after_init.contains(&root.id()) {
                    true => walk.walk(root, &initial),
                    false => walk.walk(root, &Owners::new()),
                };
            }
            for (op, before) in &called {
                walk.walk(&input.program.ops[*op].body, before);
            }
            let Order {
                called: next,
                before,
                ..
            } = walk;
            if next == called {
                return before;
            }
            called = next;
        }
    }

    /// The functions TLC builds as it fingerprints the first initial state, which it does
    /// before any action or invariant where no constraint can leave the state out
    fn built_by_init(&self, input: &CompilerInput<'_>) -> Owners {
        let plan = input.plan;
        if !input.checks.constraints.is_empty() || plan.symmetry.is_some() {
            return Owners::new();
        }
        match (&plan.view, &plan.init) {
            (Some(view), _) => self.parts(input, view),
            (None, Some(init)) => self.stored(input, init),
            (None, None) => Owners::new(),
        }
    }

    /// The functions in the values the initial predicate `e` gives the variables of every
    /// state it holds in
    fn stored(&self, input: &CompilerInput<'_>, e: &Expr) -> Owners {
        match &e.kind {
            ExprKind::Label(x) => self.stored(input, x),
            ExprKind::Call(op, args) if args.is_empty() && !kept(input, *op) => {
                self.stored(input, &input.program.ops[*op].body)
            }
            ExprKind::And(parts) => parts.iter().flat_map(|x| self.stored(input, x)).collect(),
            ExprKind::Or(arms) => arms
                .iter()
                .map(|x| self.stored(input, x))
                .reduce(|a, b| &a & &b)
                .unwrap_or_default(),
            ExprKind::Eq(var, value) if matches!(var.kind, ExprKind::Var(_)) => {
                self.parts(input, value)
            }
            ExprKind::In(var, set) if matches!(var.kind, ExprKind::Var(_)) => match &set.kind {
                ExprKind::SetEnum(members) => {
                    let mut each = members
                        .iter()
                        .map(|x| self.parts(input, x))
                        .reduce(|a, b| &a & &b)
                        .unwrap_or_default();
                    each.append(&mut self.sorted(members));
                    each
                }
                _ => Owners::new(),
            },
            _ => Owners::new(),
        }
    }

    /// The functions TLC builds as it sorts a set of two or more `members`. A function compared
    /// with a tuple or a record stays unbuilt only where it can be read as a tuple
    fn sorted(&self, members: &[Expr]) -> Owners {
        let compares = |x: &Expr| {
            matches!(x.kind, ExprKind::Tuple(_) | ExprKind::Record(_)) || self.named(x).is_some()
        };
        match members.len() > 1 && members.iter().all(compares) {
            true => (members.iter().filter_map(|x| self.named(x)))
                .filter(|f| f.bounds > 1)
                .map(|f| f.owner)
                .collect(),
            false => Owners::new(),
        }
    }

    /// The functions that reading the whole value of `e` builds
    fn parts(&self, input: &CompilerInput<'_>, e: &Expr) -> Owners {
        if let Some(f) = self.named(e) {
            return Owners::from([f.owner]);
        }
        let all = |xs: &mut dyn Iterator<Item = &Expr>| {
            xs.fold(Owners::new(), |mut all, x| {
                all.append(&mut self.parts(input, x));
                all
            })
        };
        match &e.kind {
            ExprKind::Label(x) => self.parts(input, x),
            ExprKind::Call(op, args) if args.is_empty() && !input.program.ops[*op].constant => {
                self.parts(input, &input.program.ops[*op].body)
            }
            ExprKind::Tuple(xs) | ExprKind::SetEnum(xs) => all(&mut xs.iter()),
            ExprKind::Record(fields) => all(&mut fields.iter().map(|(_, x)| x)),
            _ => Owners::new(),
        }
    }
}

/// Who takes the value of an expression
#[derive(Clone, Copy, PartialEq, Eq)]
enum Reader {
    /// An operation that may read all of it
    Whole,
    None,
}

/// What startup tells of the value it kept for the definition `op`, where that is a function or
/// filter TLC does not list
fn lazy_state(input: &CompilerInput<'_>, op: OpId) -> Option<LazyState> {
    match input.startup.memos.get(op.index()) {
        Some(Some(Err(AdmissionError::Decline(Decline::Lazy(state))))) => Some(*state),
        _ => None,
    }
}

/// Every function TLC keeps as the value of a definition it computes at startup
fn functions(input: &CompilerInput<'_>) -> HashMap<OpId, Function> {
    let storage = &input.plan.startup.storage;
    let mut functions = HashMap::new();
    // a definition finds the value of an earlier one, and evaluates a later one itself
    for op in storage.in_order() {
        let def = &input.program.ops[op];
        if def.recursive || def.rec_fn || !def.startup.keeps_value() {
            continue;
        }
        let Some((owner, bounds)) = constructed(&def.body, op, &functions) else {
            continue;
        };
        let made = match input.startup.memos.get(op.index()) {
            Some(Some(_)) => lazy_state(input, op).map(Made::Startup),
            _ => (!storage.is_eager(op) && !def.startup_reads_state).then_some(Made::FirstUse),
        };
        if let Some(made) = made {
            functions.insert(
                op,
                Function {
                    owner,
                    bounds,
                    made,
                },
            );
        }
    }
    functions
}

/// The owner of the function that `body`, which defines `op`, gives, and the number of its bounds
fn constructed(body: &Expr, op: OpId, earlier: &HashMap<OpId, Function>) -> Option<(OpId, usize)> {
    match &body.kind {
        ExprKind::Label(x) => constructed(x, op, earlier),
        ExprKind::FuncCons(binds, _) => Some((op, binds.len())),
        ExprKind::Call(other, args) if args.is_empty() => {
            earlier.get(other).map(|f| (f.owner, f.bounds))
        }
        _ => None,
    }
}

/// What holds once TLC has evaluated an expression
struct After {
    /// Built whatever its value
    always: Owners,
    /// Built where its value is TRUE
    held: Owners,
}

/// One walk over the search in the order TLC evaluates it. A built function stays built, so
/// what held before an expression holds in every part of it
struct Order<'a> {
    kept: &'a KeptFunctions,
    input: &'a CompilerInput<'a>,
    /// What is built before every call of a definition
    called: HashMap<OpId, Owners>,
    /// What is built before every visit of an application, `EXCEPT` or `DOMAIN`
    before: HashMap<ExprId, Owners>,
}

fn meet<K: std::hash::Hash + Eq>(at: &mut HashMap<K, Owners>, key: K, before: &Owners) {
    at.entry(key)
        .and_modify(|seen| *seen = &*seen & before)
        .or_insert_with(|| before.clone());
}

impl Order<'_> {
    fn walk(&mut self, e: &Expr, before: &Owners) -> After {
        match &e.kind {
            ExprKind::Label(x) => return self.walk(x, before),
            ExprKind::And(parts) => {
                let mut held = before.clone();
                let mut always = None;
                for x in parts {
                    let after = self.walk(x, &held);
                    always.get_or_insert(after.always);
                    held = after.held;
                }
                return After {
                    always: always.unwrap_or_else(|| before.clone()),
                    held,
                };
            }
            ExprKind::If(cond, yes, no) => {
                let after = self.walk(cond, before);
                self.walk(yes, &after.held);
                self.walk(no, &after.always);
                return After {
                    held: after.always.clone(),
                    always: after.always,
                };
            }
            ExprKind::Implies(cond, then) => {
                let after = self.walk(cond, before);
                self.walk(then, &after.held);
                return After {
                    held: after.always.clone(),
                    always: after.always,
                };
            }
            ExprKind::Call(op, _) | ExprKind::OpRef(op) if !kept(self.input, *op) => {
                meet(&mut self.called, *op, before);
            }
            ExprKind::App(..) | ExprKind::Except(..) | ExprKind::Builtin(BuiltinId::Domain, _) => {
                meet(&mut self.before, e.id(), before);
            }
            _ => {}
        }
        e.each_child(&mut |x| {
            self.walk(x, before);
        });
        let mut after = After {
            always: before.clone(),
            held: before.clone(),
        };
        self.compared(e, &mut after);
        after
    }

    /// Adds what the comparison `e` builds. TLC turns the left side of an equality and the
    /// member tested against a set of functions into a graph before anything else. An equality
    /// that holds has read both sides whole, and only a function of one bound can be read as a
    /// tuple
    fn compared(&self, e: &Expr, after: &mut After) {
        let (ExprKind::Eq(a, b) | ExprKind::Neq(a, b) | ExprKind::In(a, b)) = &e.kind else {
            return;
        };
        let left = self.kept.named(a);
        match &e.kind {
            ExprKind::In(..) => {
                if let (Some(f), ExprKind::FuncSet(..)) = (left, &b.kind) {
                    after.always.insert(f.owner);
                }
            }
            _ => {
                if let Some(f) = left {
                    after.always.insert(f.owner);
                    after.always.extend(self.kept.named(b).map(|f| f.owner));
                }
            }
        }
        after.held.extend(&after.always);
        if matches!(e.kind, ExprKind::Eq(..)) {
            after.held.append(&mut self.kept.parts(self.input, a));
            after
                .held
                .extend(self.kept.named(b).filter(|f| f.bounds > 1).map(|f| f.owner));
        }
    }
}
