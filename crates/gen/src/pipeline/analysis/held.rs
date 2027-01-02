//! What TLC holds of a function that startup or a LET keeps, at each operation that can tell
//!
//! TLC keeps `[x \in S |-> e]` unbuilt over a set it does not list, until an operation reads
//! the whole function. From then on every holder of it reads its graph. Three operations tell
//! the forms apart: a lookup at a key longer than the function's bounds, an `EXCEPT` at a key
//! whose test against the domain fails, and `DOMAIN`, which gives the set as written or the
//! listed keys of the graph. Every other operation gives the same answer, so none asks here.
//!
//! The syntax settles the form in two cases. Where no expression of the check hands the whole
//! function to an operation that reads it, TLC never builds it. Where TLC evaluates such an
//! operation on every path to this one, it has, and where it evaluates none before this one in
//! a LET, it has not: [`order`] tells that of an operation. Anything else is [`Held::Either`],
//! never a guess

mod order;

use std::collections::{HashMap, HashSet};

use warpspec_sema::hir::{Expr, ExprId, ExprKind, OpId};
use warpspec_sema::names::Named;
use warpspec_sema::startup::CompilerInput;
use warpspec_sema::whole::{Reading, WholeReads};
use warpspec_value::canon::{AdmissionError, Decline, LazyState};

use self::order::{Built, Owner};
use super::callgraph::CallGraph;
use super::forms::{FormScope, SetClass, constructed_unbuilt};
use super::recursion::RecursionPlans;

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

/// The functions the check's definitions hold that startup did not list, with those some
/// operation may build. The syntax alone tells, whatever form a bound has
pub(crate) struct KeptFunctions {
    functions: HashMap<OpId, Function>,
    /// The recursive functions startup computes the domain of and no operation builds
    recursive: HashSet<OpId>,
    read_whole: WholeReads,
}

/// What TLC holds of each kept function at each operation of the search
pub(crate) struct HeldFunctions {
    kept: KeptFunctions,
    points: Points,
}

/// What the forms of the bounds and the order of evaluation tell of the kept functions
pub(super) struct Points {
    /// Those left to their first use that TLC then constructs without computing an entry
    unbuilt: HashSet<OpId>,
    built: Built,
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
            return match self.kept.recursive.contains(&op) {
                true => Held::Unbuilt,
                false => Held::Either,
            };
        };
        let built =
            || at.is_some_and(|at| self.points.built.before(at, Owner::Definition(f.owner)));
        match self.kept.throughout(f) {
            Throughout::Built => Held::Built,
            Throughout::Unbuilt => Held::Unbuilt,
            Throughout::Unread if self.points.unbuilt.contains(&f.owner) => Held::Unbuilt,
            Throughout::Unread | Throughout::Read if built() => Held::Built,
            Throughout::Unread | Throughout::Read => Held::Either,
        }
    }

    /// What TLC holds of the function of the LET definition `name` at the operation `at`, where
    /// it keeps the definition's value for every use
    pub(crate) fn local(&self, name: Named, at: ExprId) -> Held {
        if self.points.built.before(at, Owner::Local(name)) {
            Held::Built
        } else if self.points.built.unread(at, name) {
            Held::Unbuilt
        } else {
            Held::Either
        }
    }

    /// How much of a function the constructor `id` gives some operation of the check may read
    pub(crate) fn reading(&self, id: ExprId) -> Reading {
        self.kept.read_whole.constructor(id)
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
        let functions = functions(input);
        let ops = &input.program.ops;
        let mut recursive: HashSet<OpId> = (ops.iter())
            .filter(|(_, op)| op.startup.keeps_domain())
            .map(|(id, _)| id)
            .collect();
        let read_whole = WholeReads::of(ops, input.plan, |op| match functions.get(&op) {
            Some(f) => Some(f.owner),
            None => recursive.contains(&op).then_some(op),
        });
        recursive.retain(|op| !read_whole.contains(*op));
        Self {
            functions,
            recursive,
            read_whole,
        }
    }

    pub(super) fn points(
        &self,
        input: &CompilerInput<'_>,
        steps: &[&Expr],
        graph: &CallGraph<'_>,
        constants: FormScope<'_>,
        recursion: &RecursionPlans,
    ) -> Points {
        let unbuilt = (self.functions.values())
            .filter(|f| matches!(f.made, Made::FirstUse))
            .map(|f| f.owner)
            .filter(|op| constructed_unbuilt(input, constants, &input.program.ops[*op].body))
            .collect();
        Points {
            unbuilt,
            built: Built::of(self, input, recursion, steps, graph),
        }
    }

    fn throughout(&self, f: &Function) -> Throughout {
        match f.made {
            Made::Startup(LazyState::Built) => Throughout::Built,
            _ if self.read_whole.contains(f.owner) => Throughout::Read,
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
