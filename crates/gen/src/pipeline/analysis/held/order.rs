//! The order in which TLC evaluates what may build a function, and what it has built before each
//! operation that can tell
//!
//! The walk goes through the search from its roots down. It follows the functions startup kept,
//! which one search shares, and those a LET gives a name, each evaluation of which has its own

use std::collections::{BTreeSet, HashMap, HashSet};

use warpspec_sema::evaluation::Constructor;
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprId, ExprKind, LetDef, LetGroup, OpId};
use warpspec_sema::names::{Named, Names, Scope};
use warpspec_sema::startup::CompilerInput;

use super::KeptFunctions;
use crate::pipeline::analysis::callgraph::{CallGraph, kept};
use crate::pipeline::analysis::recursion::RecursionPlans;

/// Who holds a function for all of its uses
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Owner {
    Definition(OpId),
    /// A LET definition, each evaluation of which has a function of its own
    Local(Named),
}

type Owners = BTreeSet<Owner>;

/// What the order of evaluation tells of the functions at each operation
pub(super) struct Built {
    /// Those TLC has built wherever it evaluates the application, `EXCEPT` or `DOMAIN`
    before: HashMap<ExprId, Owners>,
    /// The LET function an application applies that no operation before it can have read whole
    unread: HashMap<ExprId, Option<Named>>,
}

impl Built {
    /// Whether TLC has built the function of `owner` wherever it evaluates the operation `at`
    pub(super) fn before(&self, at: ExprId, owner: Owner) -> bool {
        (self.before.get(&at)).is_some_and(|owners| owners.contains(&owner))
    }

    /// Whether nothing before the application `at` can have read the function of the LET
    /// definition `name` whole
    pub(super) fn unread(&self, at: ExprId, name: Named) -> bool {
        self.unread.get(&at) == Some(&Some(name))
    }

    /// Walks the search of `graph`, whose `steps` TLC takes from an initial state
    pub(super) fn of<'a>(
        kept: &'a KeptFunctions,
        input: &'a CompilerInput<'a>,
        recursion: &'a RecursionPlans,
        steps: &[&Expr],
        graph: &CallGraph<'a>,
    ) -> Self {
        let mut walk = Order {
            kept,
            input,
            recursion,
            called: HashMap::new(),
            before: HashMap::new(),
            unread: HashMap::new(),
            defined: HashMap::new(),
        };
        let initial = walk.built_by_init();
        let after_init: HashSet<ExprId> = (steps.iter().map(|e| e.id()))
            .chain(input.checks.invariants.iter().map(|c| c.expr.id()))
            .collect();
        let mut called = HashMap::new();
        loop {
            for &root in &graph.roots {
                let before = match after_init.contains(&root.id()) {
                    true => Before::built(&initial),
                    false => Before::built(&Owners::new()),
                };
                walk.walk(root, &before, &Scope::default());
            }
            for (op, before) in &called {
                walk.enter(*op, before);
            }
            if walk.called == called {
                return Self {
                    before: walk.before,
                    unread: walk.unread,
                };
            }
            called = std::mem::take(&mut walk.called);
            walk.before.clear();
            walk.unread.clear();
        }
    }
}

/// A function a name holds
#[derive(Clone, Copy)]
struct Holding {
    owner: Owner,
    bounds: usize,
    /// Whether TLC builds it where it first takes the value outside an application
    listed: bool,
}

/// The constructor `e` is, which TLC evaluates for the name it defines
fn constructor(e: &Expr) -> Option<(ExprId, &[Bind])> {
    match &e.kind {
        ExprKind::Label(x) => constructor(x),
        ExprKind::FuncCons(binds, _) => Some((e.id(), binds)),
        _ => None,
    }
}

/// What TLC has evaluated before it evaluates an expression
#[derive(Clone, Debug, PartialEq, Eq)]
struct Before {
    built: Owners,
    /// The LET functions an operation may have read whole
    read: BTreeSet<Named>,
    /// The LET functions TLC may have evaluated
    used: BTreeSet<Named>,
    /// Whether TLC keeps the functions it evaluates here unbuilt, or may
    lazy: bool,
}

impl Before {
    fn built(built: &Owners) -> Self {
        Self {
            built: built.clone(),
            read: BTreeSet::new(),
            used: BTreeSet::new(),
            lazy: false,
        }
    }

    /// Before an expression TLC evaluates after the one that left `after`, and where `held`
    /// only where that one holds
    fn then(&self, after: &After, held: bool) -> Self {
        Self {
            built: match held {
                true => after.held.clone(),
                false => after.always.clone(),
            },
            read: &self.read | &after.read,
            used: &self.used | &after.used,
            lazy: self.lazy,
        }
    }

    fn strict(self) -> Self {
        Self {
            lazy: false,
            ..self
        }
    }

    /// Before an expression in `scope` TLC evaluates at no time the syntax tells
    fn at_any_time(&self, scope: &Scope<'_>) -> Self {
        let mut any = self.clone();
        for def in scope.definitions() {
            let name = Named::result(&def.body);
            any.read.insert(name);
            any.used.insert(name);
        }
        any.lazy = true;
        any
    }

    /// Before an expression that finds no value a LET kept, as it reads another state
    fn apart(mut self) -> Self {
        self.built
            .retain(|owner| matches!(owner, Owner::Definition(_)));
        self
    }

    /// Before the body of a LET whose definitions TLC has not evaluated
    fn entering(&self, group: &LetGroup) -> Self {
        let mut entered = self.clone();
        for def in &group.defs {
            let name = Named::result(&def.body);
            entered.built.remove(&Owner::Local(name));
            entered.read.remove(&name);
            entered.used.remove(&name);
        }
        entered
    }
}

/// What holds once TLC has evaluated an expression
struct After {
    /// Built whatever its value
    always: Owners,
    /// Built where its value is TRUE
    held: Owners,
    /// The LET functions it may have read whole
    read: BTreeSet<Named>,
    /// The LET functions it may have evaluated
    used: BTreeSet<Named>,
}

impl After {
    fn nothing(before: &Before) -> Self {
        Self {
            always: before.built.clone(),
            held: before.built.clone(),
            read: BTreeSet::new(),
            used: BTreeSet::new(),
        }
    }

    /// Adds what an expression evaluated with this one may have done
    fn with(&mut self, other: Self) {
        self.read.extend(other.read);
        self.used.extend(other.used);
    }
}

/// One walk over the search in the order TLC evaluates it. A built function stays built, so
/// what held before an expression holds in every part of it
struct Order<'a> {
    kept: &'a KeptFunctions,
    input: &'a CompilerInput<'a>,
    recursion: &'a RecursionPlans,
    /// What is before every call of a definition
    called: HashMap<OpId, Before>,
    /// What is built before every visit of an application, `EXCEPT` or `DOMAIN`
    before: HashMap<ExprId, Owners>,
    /// The LET function an application applies that nothing before any visit of it has read
    unread: HashMap<ExprId, Option<Named>>,
    /// What the definitions of the LET groups in scope may read and evaluate
    defined: HashMap<Named, (BTreeSet<Named>, BTreeSet<Named>)>,
}

fn meet<K: std::hash::Hash + Eq>(at: &mut HashMap<K, Owners>, key: K, before: &Owners) {
    at.entry(key)
        .and_modify(|seen| *seen = &*seen & before)
        .or_insert_with(|| before.clone());
}

impl<'a> Order<'a> {
    /// The function `e` names
    fn named(&self, e: &Expr, scope: &Scope<'a>) -> Option<Holding> {
        match &e.kind {
            ExprKind::Label(x) => self.named(x, scope),
            ExprKind::Call(..) => self.kept.named(e).map(|f| Holding {
                owner: Owner::Definition(f.owner),
                bounds: f.bounds,
                listed: false,
            }),
            ExprKind::Local(slot) => {
                let (def, scope) = scope.definition(*slot)?;
                if !def.params.is_empty() {
                    return None;
                }
                let made = match &def.body.kind {
                    ExprKind::Call(op, _) if !kept(self.input, *op) => {
                        constructor(&self.input.program.ops[*op].body)
                    }
                    _ => constructor(&def.body),
                };
                let Some((id, binds)) = made else {
                    return self.named(&def.body, &scope);
                };
                Some(Holding {
                    owner: Owner::Local(Named::result(&def.body)),
                    bounds: binds.len(),
                    listed: !self.recursion.recursive_function(id)
                        && binds.iter().all(|b| Constructor::listed_bound(&b.set)),
                })
            }
            _ => None,
        }
    }

    /// Walks the body of `op`, called after `before`
    fn enter(&mut self, op: OpId, before: &Before) {
        let def = &self.input.program.ops[op];
        let scope = match def.params.is_empty() {
            true => Scope::default(),
            false => Scope::default().push(Names::Parameters(&def.body, &def.params)),
        };
        self.walk(&def.body, before, &scope);
    }

    fn call(&mut self, op: OpId, before: &Before) {
        let before = before.clone().apart();
        self.called
            .entry(op)
            .and_modify(|seen| {
                seen.built = &seen.built & &before.built;
                seen.lazy |= before.lazy;
            })
            .or_insert(Before {
                read: BTreeSet::new(),
                used: BTreeSet::new(),
                ..before
            });
    }

    fn walk(&mut self, e: &'a Expr, before: &Before, scope: &Scope<'a>) -> After {
        if let Some(f) = self.named(e, scope) {
            return Self::taken(&f, before);
        }
        match &e.kind {
            ExprKind::Label(x) => self.walk(x, before, scope),
            ExprKind::Local(slot) => {
                let mut after = After::nothing(before);
                if let Some((def, _)) = scope.definition(*slot) {
                    self.defined(def, &mut after);
                }
                after
            }
            ExprKind::And(parts) => {
                let mut held = before.clone().strict();
                let mut always = None;
                let mut all = After::nothing(before);
                for x in parts {
                    let after = self.walk(x, &held, scope);
                    held = held.then(&after, true);
                    always.get_or_insert(after.always.clone());
                    all.with(after);
                }
                After {
                    always: always.unwrap_or_else(|| before.built.clone()),
                    held: held.built,
                    ..all
                }
            }
            ExprKind::Or(arms) => {
                let mut at = before.clone().strict();
                let mut always = None;
                let mut all = After::nothing(before);
                for x in arms {
                    let after = self.walk(x, &at, scope);
                    at = at.then(&after, false);
                    always.get_or_insert(after.always.clone());
                    all.with(after);
                }
                let always = always.unwrap_or_else(|| before.built.clone());
                After {
                    held: always.clone(),
                    always,
                    ..all
                }
            }
            ExprKind::If(cond, yes, no) => {
                let after = self.walk(cond, &before.clone().strict(), scope);
                let at = |held| Before {
                    lazy: before.lazy,
                    ..before.then(&after, held)
                };
                let yes = self.walk(yes, &at(true), scope);
                let no = self.walk(no, &at(false), scope);
                let mut after = After {
                    held: after.always.clone(),
                    ..after
                };
                after.with(yes);
                after.with(no);
                after
            }
            ExprKind::Implies(cond, then) => {
                let strict = before.clone().strict();
                let after = self.walk(cond, &strict, scope);
                let then = self.walk(then, &strict.then(&after, true), scope);
                let mut after = After {
                    held: after.always.clone(),
                    ..after
                };
                after.with(then);
                after
            }
            ExprKind::Let(group, body) => {
                let scope = scope.push(Names::Definitions(group));
                let before = before.entering(group);
                let unknown = before.at_any_time(&scope);
                for def in &group.defs {
                    let inner = match def.params.is_empty() {
                        true => scope.clone(),
                        false => scope.push(Names::Parameters(&def.body, &def.params)),
                    };
                    let after = self.walk(&def.body, &unknown, &inner);
                    self.defined
                        .insert(Named::result(&def.body), (after.read, after.used));
                }
                self.walk(body, &before, &scope)
            }
            ExprKind::App(f, args) => {
                meet(&mut self.before, e.id(), &before.built);
                let mut after = After::nothing(before);
                match self.named(f, scope).map(|f| f.owner) {
                    Some(Owner::Local(name)) => {
                        let unread = (!before.read.contains(&name)).then_some(name);
                        self.unread
                            .entry(e.id())
                            .and_modify(|seen| *seen = seen.filter(|s| Some(*s) == unread))
                            .or_insert(unread);
                        after.used.insert(name);
                    }
                    Some(Owner::Definition(_)) => {}
                    None => after.with(self.walk(f, &before.at_any_time(scope), scope)),
                }
                for x in args {
                    after.with(self.walk(x, &before.at_any_time(scope), scope));
                }
                after
            }
            ExprKind::Eq(a, b)
            | ExprKind::Neq(a, b)
            | ExprKind::In(a, b)
            | ExprKind::NotIn(a, b) => {
                let mut after = self.in_order([&**a, &**b], before, scope);
                self.compared(e, scope, &mut after);
                after
            }
            ExprKind::Tuple(parts) | ExprKind::SetEnum(parts) => {
                self.in_order(parts, before, scope)
            }
            ExprKind::Record(fields) => self.in_order(fields.iter().map(|(_, x)| x), before, scope),
            ExprKind::Builtin(BuiltinId::Len | BuiltinId::Cardinality, args) => {
                let mut after = self.in_order(args, before, scope);
                if let [listed] = args.as_slice()
                    && let ExprKind::SetEnum(members) = &listed.kind
                {
                    let sorted = self.sorted(members, scope);
                    after.held.extend(&sorted);
                    after.always.extend(sorted);
                }
                after
            }
            kind => {
                match kind {
                    ExprKind::Call(op, _) | ExprKind::OpRef(op) if !kept(self.input, *op) => {
                        self.call(*op, before);
                    }
                    ExprKind::Except(..) | ExprKind::Builtin(BuiltinId::Domain, _) => {
                        meet(&mut self.before, e.id(), &before.built);
                    }
                    _ => {}
                }
                let mut after = After::nothing(before);
                if let ExprKind::CallLocal(slot, _) = kind
                    && let Some((def, _)) = scope.definition(*slot)
                {
                    self.defined(def, &mut after);
                }
                let at = match keeps_lets(kind) {
                    true => before.at_any_time(scope),
                    false => before.at_any_time(scope).apart(),
                };
                e.kind.scoped_children(|x, frames| {
                    after.with(self.walk(x, &at, &scope.values(frames.frames())));
                });
                after
            }
        }
    }

    /// Adds what evaluating the definition `def` may read and evaluate
    fn defined(&self, def: &LetDef, after: &mut After) {
        if let Some((read, used)) = self.defined.get(&Named::result(&def.body)) {
            after.read.extend(read);
            after.used.extend(used);
        }
    }

    /// What holds once an expression takes the value of the function `f`
    fn taken(f: &Holding, before: &Before) -> After {
        let mut after = After::nothing(before);
        if let Owner::Local(name) = f.owner {
            after.read.insert(name);
            after.used.insert(name);
            if f.listed && !before.lazy && !before.used.contains(&name) {
                after.always.insert(f.owner);
                after.held.insert(f.owner);
            }
        }
        after
    }

    /// Walks operands TLC evaluates once each, one after another
    fn in_order(
        &mut self,
        operands: impl IntoIterator<Item = &'a Expr>,
        before: &Before,
        scope: &Scope<'a>,
    ) -> After {
        let mut all = After::nothing(before);
        let mut at = before.clone();
        for x in operands {
            let after = self.walk(x, &at, scope);
            at = at.then(&after, false);
            all.with(after);
        }
        After {
            always: at.built.clone(),
            held: at.built,
            ..all
        }
    }

    /// Adds what the comparison `e` builds. TLC turns the left side of an equality and the
    /// member tested against a set of functions into a graph before anything else. An equality
    /// that holds has read both sides whole, and only a function of one bound can be read as a
    /// tuple
    fn compared(&self, e: &Expr, scope: &Scope<'a>, after: &mut After) {
        let (ExprKind::Eq(a, b) | ExprKind::Neq(a, b) | ExprKind::In(a, b)) = &e.kind else {
            return;
        };
        let left = self.named(a, scope);
        match &e.kind {
            ExprKind::In(..) => {
                if let (Some(f), ExprKind::FuncSet(..)) = (left, &b.kind) {
                    after.always.insert(f.owner);
                }
            }
            _ => {
                if let Some(f) = left {
                    after.always.insert(f.owner);
                    after.always.extend(self.named(b, scope).map(|f| f.owner));
                }
            }
        }
        after.held.extend(&after.always);
        if matches!(e.kind, ExprKind::Eq(..)) {
            after.held.append(&mut self.parts(a, scope));
            after.held.extend(
                (self.named(b, scope))
                    .filter(|f| f.bounds > 1)
                    .map(|f| f.owner),
            );
        }
    }

    /// The functions TLC builds as it fingerprints the first initial state, which it does
    /// before any action or invariant where no constraint can leave the state out
    fn built_by_init(&self) -> Owners {
        let plan = self.input.plan;
        if !self.input.checks.constraints.is_empty() || plan.symmetry.is_some() {
            return Owners::new();
        }
        match (&plan.view, &plan.init) {
            (Some(view), _) => self.parts(view, &Scope::default()),
            (None, Some(init)) => self.stored(init),
            (None, None) => Owners::new(),
        }
    }

    /// The functions in the values the initial predicate `e` gives the variables of every
    /// state it holds in
    fn stored(&self, e: &'a Expr) -> Owners {
        let global = Scope::default();
        match &e.kind {
            ExprKind::Label(x) => self.stored(x),
            ExprKind::Call(op, args) if args.is_empty() && !kept(self.input, *op) => {
                self.stored(&self.input.program.ops[*op].body)
            }
            ExprKind::And(parts) => parts.iter().flat_map(|x| self.stored(x)).collect(),
            ExprKind::Or(arms) => arms
                .iter()
                .map(|x| self.stored(x))
                .reduce(|a, b| &a & &b)
                .unwrap_or_default(),
            ExprKind::Eq(var, value) if matches!(var.kind, ExprKind::Var(_)) => {
                self.parts(value, &global)
            }
            ExprKind::In(var, set) if matches!(var.kind, ExprKind::Var(_)) => match &set.kind {
                ExprKind::SetEnum(members) => {
                    let mut each = members
                        .iter()
                        .map(|x| self.parts(x, &global))
                        .reduce(|a, b| &a & &b)
                        .unwrap_or_default();
                    each.append(&mut self.sorted(members, &global));
                    each
                }
                _ => Owners::new(),
            },
            _ => Owners::new(),
        }
    }

    /// The functions TLC builds as it sorts a set of two or more `members`. A function compared
    /// with a tuple or a record stays unbuilt only where it can be read as a tuple
    fn sorted(&self, members: &[Expr], scope: &Scope<'a>) -> Owners {
        let compares = |x: &Expr| {
            matches!(x.kind, ExprKind::Tuple(_) | ExprKind::Record(_))
                || self.named(x, scope).is_some()
        };
        match members.len() > 1 && members.iter().all(compares) {
            true => (members.iter().filter_map(|x| self.named(x, scope)))
                .filter(|f| f.bounds > 1)
                .map(|f| f.owner)
                .collect(),
            false => Owners::new(),
        }
    }

    /// The functions that reading the whole value of `e` builds
    fn parts(&self, e: &Expr, scope: &Scope<'a>) -> Owners {
        if let Some(f) = self.named(e, scope) {
            return Owners::from([f.owner]);
        }
        let all = |xs: &mut dyn Iterator<Item = &Expr>| {
            xs.fold(Owners::new(), |mut all, x| {
                all.append(&mut self.parts(x, scope));
                all
            })
        };
        match &e.kind {
            ExprKind::Label(x) => self.parts(x, scope),
            ExprKind::Local(slot) => match scope.definition(*slot) {
                Some((def, scope)) if def.params.is_empty() => self.parts(&def.body, &scope),
                Some(_) | None => Owners::new(),
            },
            ExprKind::Call(op, args)
                if args.is_empty() && !self.input.program.ops[*op].constant =>
            {
                self.parts(&self.input.program.ops[*op].body, &Scope::default())
            }
            ExprKind::Tuple(xs) | ExprKind::SetEnum(xs) => all(&mut xs.iter()),
            ExprKind::Record(fields) => all(&mut fields.iter().map(|(_, x)| x)),
            _ => Owners::new(),
        }
    }
}

/// Whether the parts of an expression find the values a LET around it kept. TLC evaluates a
/// primed expression with no next state, and a witness search with states of its own
fn keeps_lets(kind: &ExprKind) -> bool {
    !matches!(
        kind,
        ExprKind::Prime(_)
            | ExprKind::Fresh(_)
            | ExprKind::Unchanged(_)
            | ExprKind::Enabled(_)
            | ExprKind::SquareAct(..)
            | ExprKind::AngleAct(..)
            | ExprKind::Compose(..)
            | ExprKind::Temporal(..)
    )
}
