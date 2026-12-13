//! The generated model file
//!
//! Its API matches `host/src/shared/lamport.rs` so the drivers stay the same: `State`, `Sink`,
//! `enabled`, `successors` (the enabled-mask loop with one emit site, the shape the GPU
//! needs), `successors_inline` (emit code at every slot, the ablation, with `--inline`; else
//! `successors` again), `invariants_hold` and `fingerprint`. Constants are baked in, so `Params` is empty, and Init is a table

use crate::cv::{CV, Sym, Univ};
use crate::stage::temp::{self, Temp};
use crate::stage::{
    CheckStage, Cond, Kind, Raise, Root, SparseHelpers, StageExpr, Stmt, TlcOrder, V,
};
use crate::text;
use crate::ty::{Lay, Pos, Ty};
use crate::{InitFail, InitStop, Model, Pruned, Report, Slot};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write;
use std::rc::Rc;

/// The indices in `stmts` of the statements `roots` depend on, in order: those whose temps
/// the roots read, and those the read statements' own expressions read
fn needed_ix(stmts: &[Stmt], roots: impl IntoIterator<Item = Temp>) -> Vec<usize> {
    let def = defs(stmts);
    let mut idx: Vec<usize> = walk(stmts, |t| def.get(&t).copied(), roots)
        .into_iter()
        .collect();
    idx.sort();
    idx
}

/// The first statement of `stmts` defining each temp
fn defs(stmts: &[Stmt]) -> HashMap<Temp, usize> {
    let mut def: HashMap<Temp, usize> = HashMap::new();
    for (i, s) in stmts.iter().enumerate() {
        def.entry(s.name()).or_insert(i);
    }
    def
}

/// The indices in `stmts` of the statements `roots` depend on, finding the statement that
/// defines a temp by `def`
fn walk(
    stmts: &[Stmt],
    def: impl Fn(Temp) -> Option<usize>,
    roots: impl IntoIterator<Item = Temp>,
) -> HashSet<usize> {
    let mut want: HashSet<usize> = HashSet::new();
    let mut stack: Vec<Temp> = roots.into_iter().collect();
    while let Some(t) = stack.pop() {
        if let Some(i) = def(t)
            && want.insert(i)
        {
            stack.extend(stmts[i].deps().iter().copied());
        }
    }
    want
}

/// The statements of `stmts` that `roots` depend on, in order: those whose temps the roots
/// read, and those the read statements' own expressions read, by the temps staged into them
pub fn needed(stmts: &[Stmt], roots: &[&str]) -> Vec<Stmt> {
    let roots = roots.iter().flat_map(|r| temp::refs(r).map(|(_, t)| t));
    needed_ix(stmts, roots)
        .into_iter()
        .map(|i| stmts[i].clone())
        .collect()
}

/// The lets one scope of `enabled` holds before the next slot opens a new one
pub(crate) const ENABLED_LETS: usize = 512;

/// Straight-line statements written into one block, each temp defined once: a statement
/// another list already wrote is skipped, as a temp's name is its definition, and a reusable
/// binding whose type and value repeat an earlier one's is dropped for the earlier temp, which
/// the statements and roots after it read instead. The atoms of a liveness pass and the guards
/// of the slots each restage what they read from a fresh staging, so most of their statements
/// repeat
#[derive(Clone, Default)]
pub struct Block {
    /// each dropped temp, and the temp that holds its value
    ren: HashMap<Temp, Temp>,
    defined: HashSet<Temp>,
    /// each `(type, value)` written, and its temp
    values: HashMap<(Rc<str>, StageExpr), Temp>,
}

impl Block {
    /// `stmt` with the dropped temps it reads renamed, or None where it is not written
    pub fn push(&mut self, stmt: &Stmt) -> Option<String> {
        self.bind(stmt)
            .map(|expr| format!("let {}: {} = {expr};", stmt.name(), stmt.ty()))
    }

    pub(crate) fn alias(&self, t: Temp) -> Option<Temp> {
        self.ren.get(&t).copied()
    }

    pub(crate) fn bind(&mut self, stmt: &Stmt) -> Option<StageExpr> {
        let name = stmt.name();
        if !self.defined.insert(name) {
            return None;
        }
        let expr = stmt.expr().renamed(|t| self.ren.get(&t).copied());
        // runtime effects and local loops are marked non-reusable when staged (`Stmt::impure`)
        if !stmt.reusable() {
            return Some(expr);
        }
        let key = (Rc::from(stmt.ty()), expr);
        match self.values.get(&key) {
            Some(&t) => {
                self.ren.insert(name, t);
                None
            }
            None => {
                let rendered = key.1.clone();
                self.values.insert(key, name);
                Some(rendered)
            }
        }
    }

    /// `code` reading the temps that hold the dropped temps' values
    pub fn rename(&self, code: &str) -> String {
        if self.ren.is_empty() {
            return code.to_string();
        }
        temp::rename(code, |t| self.ren.get(&t).copied())
    }
}

/// The temps some staged code reads, directly or through the statements of one list that
/// define them
///
/// Built in one walk over what the code reads, so a caller that tests many temps against the
/// same code, such as each cut against a guard, walks it once rather than once per temp.
/// `stage::Stmts::reads` builds one from a context's statements and the index it keeps of them
#[derive(Debug, Default)]
pub struct Reads(HashSet<Temp>);

impl Reads {
    /// What the code of `roots` reads, through the statements of `stmts` that define its temps,
    /// with `def` naming the first statement that defines a temp
    pub(crate) fn through<'c>(
        stmts: &[Stmt],
        def: impl Fn(Temp) -> Option<usize>,
        roots: impl IntoIterator<Item = &'c str>,
    ) -> Self {
        let roots = roots
            .into_iter()
            .flat_map(|r| temp::refs(r).map(|(_, t)| t));
        Self(reached_by(stmts, def, roots))
    }

    /// Whether the code reads `t`, which only a temp's token can name
    pub fn temp(&self, t: &str) -> bool {
        Temp::of(t).is_some_and(|t| self.0.contains(&t))
    }
}

fn conj(xs: &[impl AsRef<str>]) -> String {
    if xs.is_empty() {
        "true".into()
    } else {
        xs.iter()
            .map(AsRef::as_ref)
            .collect::<Vec<_>>()
            .join(" && ")
    }
}

/// What a slot body yields
#[derive(Clone, Copy, PartialEq, Eq)]
enum Body {
    /// DISABLED, or the branch count shifted left 2 over BUILT, CONSTRAINED or OVERFLOW
    Build,
    /// The `FAULT_*` code of the first check that stops the run, the cold path a trace takes
    /// to name the error an OVERFLOW stands for; 0 when none does
    Fault,
}

/// The fault a stopping check records in either backend
pub(crate) fn fault_cause(kind: Kind) -> warpspec_abi::FaultCause {
    use warpspec_abi::FaultCause;
    match kind.stopping() {
        Kind::Assert => FaultCause::AssertFalse,
        Kind::Error(Raise::Core) => FaultCause::EvalError,
        Kind::Error(Raise::Module) => FaultCause::ModuleError,
        Kind::Error(Raise::Undefined) => FaultCause::UndefinedIdent,
        Kind::Error(Raise::Unknown) => FaultCause::UnknownError,
        Kind::Overflow(_) | Kind::Incomplete | Kind::Truncated | Kind::Constrained => {
            FaultCause::EncodingLimit
        }
    }
}

fn fault_code(kind: Kind) -> &'static str {
    use warpspec_abi::FaultCause;
    match fault_cause(kind) {
        FaultCause::AssertFalse => "FAULT_ASSERT",
        FaultCause::EvalError => "FAULT_EVAL",
        FaultCause::ModuleError => "FAULT_EVAL | FAULT_MODULE",
        FaultCause::UndefinedIdent => "FAULT_EVAL | FAULT_UNDEFINED",
        FaultCause::UnknownError => "FAULT_EVAL | FAULT_UNKNOWN",
        FaultCause::EncodingLimit => "FAULT_OVERFLOW",
    }
}

/// The site a failed check `i` of kind `k` in slot `sl` leaves in `t[0]`: an error TLC raises
/// inside an action composition, a module's included, is its general error, which no other
/// error of Next is, and one it raises past building the successor is on a successor it
/// counted
pub(crate) fn check_site(sl: &crate::Slot, i: usize, k: Kind) -> u64 {
    match k.stopping() {
        Kind::Error(_)
            if sl.cx.composed_from.is_some_and(|c| c <= i)
                && sl.cx.stages.of(i) == CheckStage::Next =>
        {
            crate::stage::COMPOSED_SITE
        }
        // TLC counts the successor before it checks the ACTION_CONSTRAINTs and fingerprints it
        k if sl.cx.stages.of(i) != CheckStage::Next => crate::stage::generated_site_of(k),
        k => crate::stage::site_of(k),
    }
}

/// The checks of the values a slot staged past their encoding (its overflow cuts, see
/// `stage::Cut`) that no other rule places, each with the temps holding such a value, so
/// `slot_body` can run each right before the first check or pruning that reads one
struct Lossy<'s> {
    stmts: &'s [Stmt],
    left: BTreeMap<usize, Vec<Temp>>,
    taken: Vec<usize>,
}

impl<'s> Lossy<'s> {
    /// The overflow cuts of slot `sl` whose checks `free` says no other rule places
    fn of(sl: &'s Slot, free: &dyn Fn(usize) -> bool) -> Self {
        let mut left: BTreeMap<usize, Vec<Temp>> = BTreeMap::new();
        for c in &sl.cx.cut {
            let overflows = sl.cx.checks.get(c.ix).is_some_and(|(_, k)| k.overflows());
            if !c.kind.overflows() || !overflows || !free(c.ix) {
                continue;
            }
            if let Some(t) = Temp::of(&c.value) {
                let ts = left.entry(c.ix).or_default();
                if !ts.contains(&t) {
                    ts.push(t);
                }
            }
        }
        Self {
            stmts: &sl.cx.stmts,
            left,
            taken: Vec::new(),
        }
    }

    /// Every temp `roots` read, directly or through the statements that define them; none
    /// once no check is left to place
    fn reach(&self, roots: &[&str]) -> HashSet<Temp> {
        if self.left.is_empty() {
            return HashSet::new();
        }
        reached(
            self.stmts,
            roots.iter().flat_map(|r| temp::refs(r).map(|(_, t)| t)),
        )
    }

    /// The temps the checks TLC makes on slot `sl`'s pruned successor, and the trace that
    /// prints that successor, read
    fn pruned_reach(&self, sl: &Slot) -> HashSet<Temp> {
        let mut out = HashSet::new();
        if self.left.is_empty() {
            return out;
        }
        if let Some(p) = &sl.pruned {
            let mut roots: Vec<&str> = Vec::new();
            for i in &p.invs {
                roots.push(i.holds.code());
                roots.extend(i.errors.iter().map(Root::as_str));
                roots.extend(i.overflows.iter().map(Root::as_str));
            }
            for (h, oks) in &p.actions {
                roots.push(h.code());
                roots.extend(oks.iter().map(|(c, _)| c.code()));
            }
            let refs = roots.iter().flat_map(|r| temp::refs(r).map(|(_, t)| t));
            out.extend(reached(&p.stmts, refs));
        }
        out.extend(self.shown_reach(sl));
        out
    }

    /// The temps the trace that prints slot `sl`'s successor, unpacked, reads: TLC prints it
    /// where a constraint prunes it with a check that fails or raises an error on it
    fn shown_reach(&self, sl: &Slot) -> HashSet<Temp> {
        let Some(sh) = sl.shown.as_ref().filter(|_| !self.left.is_empty()) else {
            return HashSet::new();
        };
        let mut temps = Vec::new();
        for v in sh.vars.values().flatten() {
            crate::stage::v_temps(&v.value, &mut temps);
        }
        reached(&sh.stmts, temps)
    }

    /// Takes the checks with an index in `range` that hold a value `reads` holds, in order
    fn take(&mut self, range: std::ops::Range<usize>, reads: &HashSet<Temp>) -> Vec<usize> {
        if reads.is_empty() {
            return Vec::new();
        }
        let hit: Vec<usize> = self
            .left
            .range(range)
            .filter(|(_, ts)| ts.iter().any(|t| reads.contains(t)))
            .map(|(&i, _)| i)
            .collect();
        for i in &hit {
            self.left.remove(i);
        }
        self.taken.extend(hit.iter().copied());
        hit
    }

    /// The checks taken so far
    fn taken(&self) -> impl Iterator<Item = usize> + '_ {
        self.taken.iter().copied()
    }
}

/// Every temp `roots` read, directly or through the statements of `stmts` that define them
fn reached(stmts: &[Stmt], roots: impl IntoIterator<Item = Temp>) -> HashSet<Temp> {
    let def = defs(stmts);
    reached_by(stmts, |t| def.get(&t).copied(), roots)
}

/// Every temp `roots` read, directly or through the statements of `stmts` that define them,
/// which `def` finds
fn reached_by(
    stmts: &[Stmt],
    def: impl Fn(Temp) -> Option<usize>,
    roots: impl IntoIterator<Item = Temp>,
) -> HashSet<Temp> {
    let roots: Vec<Temp> = roots.into_iter().collect();
    let mut out: HashSet<Temp> = roots.iter().copied().collect();
    out.extend(walk(stmts, def, roots).into_iter().map(|i| stmts[i].name()));
    out
}

/// Where a check that stops the run runs: Next before building the successor, state
/// CONSTRAINT on the successor Next built, or ACTION_CONSTRAINT on `(source, successor)`;
/// fingerprinting's checks are Next's, as TLC fingerprints a successor again rebuilding a
/// trace, where it evaluates neither constraint
pub(crate) use warpspec_abi::FaultStage;

/// A check that stops the run where it fails: its condition, kind, the site it leaves in
/// `t[0]`, and where it runs
pub(crate) type Stop = (Cond, Kind, u64, FaultStage);

/// Checks in TLC evaluation order, shared by both model backends
pub(crate) struct SlotChecks {
    pub stops_next: Vec<Stop>,
    pub cons: Vec<Cond>,
    pub pre_constraint: Vec<Stop>,
    pub stops_action: Vec<Stop>,
    pub action_cons: Vec<Cond>,
    pub stops_fp: Vec<Stop>,
    pub fp_cons: Vec<Cond>,
    pub ovf: Vec<Stop>,
    pub rt_constraint: bool,
}
pub(crate) fn slot_checks(m: &Model, sl: &Slot) -> SlotChecks {
    // Next's checks, then the ACTION_CONSTRAINT's, which TLC evaluates only on a successor the
    // CONSTRAINT keeps, then fingerprinting's, which TLC evaluates only on one both keep, then
    // packing checks
    let n_checks = sl.cx.checks.len();
    let next = sl.cx.stages.range(CheckStage::Next, n_checks);
    let action = sl.cx.stages.range(CheckStage::ActionConstraint, n_checks);
    let fp = sl.cx.stages.range(CheckStage::Fingerprint, n_checks);
    // the checks a pruning of Next or the ACTION_CONSTRAINT can read the values of
    let to_action = 0..action.end;
    let err_at_ix: BTreeSet<usize> = sl
        .cx
        .err_at
        .iter()
        .map(|e| e.6)
        .filter(|&i| {
            sl.cx
                .checks
                .get(i)
                .is_some_and(|(_, k)| k.overflows() || *k == Kind::Truncated)
        })
        .collect();
    // each error check, each successor left incomplete, each check a guard raised, and each
    // early-stop overflow, in the order the conjunction evaluates them, so the first that
    // fails names both the fault and the site, and a later error or pruning cannot precede a
    // value warpspec could not represent
    let stops_at = |i: usize| {
        let k = sl.cx.checks[i].1;
        k.raises() || k == Kind::Incomplete || k.early_overflow() || err_at_ix.contains(&i)
    };
    let early_ix: BTreeSet<usize> = sl
        .early_probes
        .iter()
        .flat_map(|ep| ep.checks.iter().map(|(_, _, ix)| *ix))
        .collect();
    // a check of Next, fingerprinting's among them, or of the ACTION_CONSTRAINT, by its index
    let stop_of = |i: usize| -> Stop {
        let (c, k) = &sl.cx.checks[i];
        let stage = match sl.cx.stages.of(i) {
            CheckStage::ActionConstraint => FaultStage::ActionConstraint,
            CheckStage::Next | CheckStage::Fingerprint | CheckStage::Packing => FaultStage::Next,
        };
        (c.clone(), *k, check_site(sl, i, *k), stage)
    };
    let pick_stops = |range: std::ops::Range<usize>| -> Vec<usize> {
        range
            .filter(|&i| stops_at(i) && !early_ix.contains(&i))
            .collect()
    };
    // a value staged past its encoding holds another value, so each check that says so stops
    // the run right before the first check or pruning that reads the value, including the
    // checks TLC makes on a pruned successor and the trace that prints it; one only the
    // packing reads is checked with the rest of the packing
    let mut lossy = Lossy::of(sl, &|i| {
        !stops_at(i) && !early_ix.contains(&i) && !fp.contains(&i)
    });
    let pruned_roots: HashSet<Temp> = lossy.pruned_reach(sl);
    let shown_roots: HashSet<Temp> = lossy.shown_reach(sl);
    // TLC evaluates the guards and errors of Next in order, so a value a check reads is
    // checked right before it; with `shown`, an error the check raises ends the trace at the
    // successor, which prints the values `shown` holds
    let in_order = |lossy: &mut Lossy,
                    from: std::ops::Range<usize>,
                    stops: Vec<usize>,
                    shown: Option<&HashSet<Temp>>| {
        let mut out = Vec::new();
        for i in stops {
            let mut reads = lossy.reach(&[stop_of(i).0.code()]);
            if let Some(shown) = shown.filter(|_| sl.cx.checks[i].1.raises()) {
                reads.extend(shown.iter().copied());
            }
            out.extend(lossy.take(from.clone(), &reads).into_iter().map(stop_of));
            out.push(stop_of(i));
        }
        out
    };
    // an error Next raises ends the trace at the state it was built from
    let mut stops_next = in_order(&mut lossy, next.clone(), pick_stops(next.clone()), None);
    // fingerprint checks include overflow stops (such as an unevaluated lazy set under a VIEW)
    // so they run after every constraint, including runtime `constraint_status(t)`
    let stops_fp: Vec<Stop> = fp
        .clone()
        .filter(|&i| sl.cx.checks[i].1.raises() || sl.cx.checks[i].1.overflows())
        .map(stop_of)
        .collect();
    let pick_prunes = |range: std::ops::Range<usize>| -> Vec<Cond> {
        range
            .filter(|&i| sl.cx.checks[i].1.prunes() && !err_at_ix.contains(&i))
            .map(|i| sl.cx.checks[i].0.clone())
            .collect()
    };
    let cons = pick_prunes(next.clone());
    let action_cons = pick_prunes(action.clone());
    let fp_cons = pick_prunes(fp.clone());
    // the values a pruning reads, on the first that may prune those the checks on the pruned
    // successor read, and where it may raise an error, which ends the trace at the successor,
    // those the trace prints
    let mut pruning_pending = true;
    let mut before_prune = |lossy: &mut Lossy,
                            from: std::ops::Range<usize>,
                            roots: &[&str],
                            prunes: bool,
                            raises: bool| {
        let mut reads = lossy.reach(roots);
        if prunes && std::mem::take(&mut pruning_pending) {
            reads.extend(pruned_roots.iter().copied());
        }
        if raises {
            reads.extend(shown_roots.iter().copied());
        }
        lossy.take(from, &reads)
    };
    let cons_refs: Vec<&str> = cons.iter().map(Cond::code).collect();
    let pre_cons = before_prune(
        &mut lossy,
        next.clone(),
        &cons_refs,
        !cons.is_empty(),
        false,
    );
    stops_next.extend(pre_cons.into_iter().map(stop_of));
    let pre_constraint: Vec<Stop> = match &sl.constraint {
        Some(c) => {
            let mut roots: Vec<&str> = c.checks.iter().map(|(s, _)| s.code()).collect();
            roots.push(c.holds.code());
            let raises = c.checks.iter().any(|(_, k)| k.raises());
            before_prune(&mut lossy, next.clone(), &roots, !c.holds.is_true(), raises)
                .into_iter()
                .map(stop_of)
                .collect()
        }
        None => Vec::new(),
    };
    let mut stops_action = in_order(
        &mut lossy,
        to_action.clone(),
        pick_stops(action),
        Some(&shown_roots),
    );
    let action_refs: Vec<&str> = action_cons.iter().map(Cond::code).collect();
    let pre_action = before_prune(
        &mut lossy,
        to_action.clone(),
        &action_refs,
        !action_cons.is_empty(),
        false,
    );
    stops_action.extend(pre_action.into_iter().map(stop_of));
    // a runtime CONSTRAINT reads the packed successor before fingerprinting does, so the
    // encoding checks all run before it, with the packing
    let rt_constraint = m.rt.as_ref().is_some_and(|r| r.constraint.is_some());
    let pre_fp: Vec<usize> = if rt_constraint {
        Vec::new()
    } else {
        let fp_refs: Vec<&str> = fp_cons.iter().map(Cond::code).collect();
        let raises = fp.clone().any(|i| sl.cx.checks[i].1.raises());
        before_prune(&mut lossy, to_action, &fp_refs, !fp_cons.is_empty(), raises)
    };
    let stops_fp: Vec<Stop> = pre_fp.into_iter().map(stop_of).chain(stops_fp).collect();
    let placed: BTreeSet<usize> = lossy.taken().collect();
    // any other encoding check only fails to pack a successor, which a pruned one never needs
    let ovf: Vec<Stop> = sl
        .cx
        .checks
        .iter()
        .enumerate()
        .filter(|&(i, (_, k))| {
            k.overflows() && !stops_at(i) && !placed.contains(&i) && !fp.contains(&i)
        })
        .map(|(i, _)| stop_of(i))
        .collect();
    SlotChecks {
        stops_next,
        cons,
        pre_constraint,
        stops_action,
        action_cons,
        stops_fp,
        fp_cons,
        ovf,
        rt_constraint,
    }
}

impl SlotChecks {
    /// Bind exactly the operands the slot evaluates, in staging order
    pub(crate) fn statements(&self, m: &Model, sl: &Slot, k: &crate::stage::Mult) -> Vec<Stmt> {
        let SlotChecks {
            stops_next,
            cons,
            pre_constraint,
            stops_action,
            action_cons,
            stops_fp,
            fp_cons,
            ovf,
            ..
        } = self;
        let post: Vec<String> = sl.cx.post.iter().map(|c| format!("({c})")).collect();
        let mut roots: Vec<&str> = Vec::new();
        roots.extend(post.iter().map(|s| s.as_str()));
        roots.extend(stops_next.iter().map(|(s, _, _, _)| s.code()));
        roots.extend(cons.iter().map(Cond::code));
        roots.extend(stops_action.iter().map(|(s, _, _, _)| s.code()));
        roots.extend(action_cons.iter().map(Cond::code));
        roots.extend(stops_fp.iter().map(|(s, _, _, _)| s.code()));
        roots.extend(fp_cons.iter().map(Cond::code));
        roots.extend(ovf.iter().map(|(s, _, _, _)| s.code()));
        roots.extend(pre_constraint.iter().map(|(s, _, _, _)| s.code()));
        if let Some(c) = &sl.constraint {
            roots.extend(c.checks.iter().map(|(s, _)| s.code()));
            roots.push(c.holds.code());
        }
        roots.extend(sl.writes.iter().map(|w| w.3.as_str()));
        // the result is (branch count << 2) | outcome; the count is how many times TLC
        // generates this successor, 0 for one past MULT_MAX
        roots.extend(k.roots().iter().map(|s| s.as_str()));
        // a model that runs TLC's runtime operators builds every slot, so the slot checks its own
        // guards, after the effects TLC evaluates before them
        let rt = m.rt.is_some();
        let pre: Vec<String> = if rt {
            sl.cx.pre.iter().map(|c| format!("({c})")).collect()
        } else {
            Vec::new()
        };
        roots.extend(pre.iter().map(|s| s.as_str()));
        roots.extend(sl.cx.effects.run().iter().map(|s| s.as_str()));
        let fam: Vec<String> = sl
            .cx
            .family
            .iter()
            .map(|l| format!("{} {} {}", l.cur, l.has, l.next))
            .collect();
        roots.extend(fam.iter().map(|s| s.as_str()));
        for ep in &sl.early_probes {
            roots.extend(ep.guards.iter().map(|s| s.as_str()));
            roots.extend(ep.checks.iter().map(|(c, _, _)| c.code()));
        }
        needed(&sl.cx.stmts, &roots)
    }
}

/// The body of one slot's builder, a labeled block yielding what `body` says; `t` starts as a
/// copy of `s`
fn slot_body(m: &Model, k: usize, ind: &str, body: Body) -> String {
    let sl = &m.slots[k];
    let plan = slot_checks(m, sl);
    let k = &sl.copies;
    let stmts = plan.statements(m, sl, k);
    let SlotChecks {
        stops_next,
        cons,
        pre_constraint,
        stops_action,
        action_cons,
        stops_fp,
        fp_cons,
        ovf,
        rt_constraint,
    } = plan;
    let post: Vec<String> = sl.cx.post.iter().map(|c| format!("({c})")).collect();
    let kc = if sl.cx.mult.is_empty() { "1" } else { "k" };
    let pre: Vec<String> = if m.rt.is_some() {
        sl.cx.pre.iter().map(|c| format!("({c})")).collect()
    } else {
        Vec::new()
    };
    let fault = body == Body::Fault;
    // what a block that builds no successor and stops no run yields
    let none = if fault { "0" } else { "DISABLED" };
    let mut o = String::new();
    writeln!(o, "'b: {{").unwrap();
    for s in stmts {
        writeln!(o, "{ind}    {s}").unwrap();
    }
    if !pre.is_empty() {
        writeln!(o, "{ind}    if !({}) {{ break 'b {none}; }}", conj(&pre)).unwrap();
    }
    // a family slot steps its cursor like an odometer before anything can end the block:
    // the innermost level with a value after its current one advances, the levels inside it
    // restart; a level whose domain is empty has no values, nor do the levels inside it
    let lv = &sl.cx.family;
    if !lv.is_empty() {
        for (j, l) in lv.iter().enumerate() {
            let outer = if j == 0 {
                String::new()
            } else {
                format!("fok{} && ", j - 1)
            };
            writeln!(o, "{ind}    let fok{j}: bool = {outer}{};", l.has).unwrap();
        }
        let m = if lv.len() > 1 { "mut " } else { "" };
        writeln!(o, "{ind}    let {m}adv = false;").unwrap();
        for (j, l) in lv.iter().enumerate().rev() {
            // the outermost level is the last to step, so nothing reads adv after it
            let set = if j == 0 { "" } else { " adv = nx != 0;" };
            writeln!(
                o,
                "{ind}    if !adv {{ let nx: u64 = if fok{j} {{ {} }} else {{ 0 }}; it[{j}] = nx;{set} }}",
                l.next
            )
            .unwrap();
        }
        // inline errors inside the loop that precede a later guard or inner level run on this
        // iteration before the later guard or empty inner level can exit the block
        let shift = warpspec_abi::COUNT_SHIFT;
        for ep in &sl.early_probes {
            let mut conds = vec![format!("fok{}", ep.family_len - 1)];
            conds.extend(ep.guards.iter().map(|g| format!("({g})")));
            let reach = conj(&conds);
            for (c, k, ix) in &ep.checks {
                if fault {
                    writeln!(
                        o,
                        "{ind}    if ({reach}) && !({c}) {{ break 'b {}; }}",
                        fault_code(*k)
                    )
                    .unwrap();
                } else {
                    writeln!(
                        o,
                        "{ind}    if ({reach}) && !({c}) {{ t[0] = {}; break 'b (1 << {shift}) | OVERFLOW; }}",
                        check_site(sl, *ix, *k)
                    )
                    .unwrap();
                }
            }
        }
        writeln!(o, "{ind}    if !fok{} {{ break 'b {none}; }}", lv.len() - 1).unwrap();
    }
    if !post.is_empty() {
        writeln!(o, "{ind}    if !({}) {{ break 'b {none}; }}", conj(&post)).unwrap();
    }
    // each check on its own, in the order the conjunction evaluates them, so the first that
    // fails names the fault
    let faults = |o: &mut String, xs: &[(String, &str)]| {
        for (c, f) in xs {
            writeln!(o, "{ind}    if !{c} {{ break 'b {f}; }}").unwrap();
        }
    };
    // a probe holds only the checks that stop the run, a value cut short among them
    let stops: Vec<(String, &str)> = sl
        .cx
        .checks
        .iter()
        .map(|(c, k)| (format!("({c})"), fault_code(*k)))
        .collect();
    if sl.cx.probe && fault {
        faults(&mut o, &stops);
        write!(o, "{ind}    0\n{ind}}}").unwrap();
        return o;
    }
    // a failed check leaves its overflow site in t[0], which is otherwise unused when the
    // slot stops the run, and 0 for an error TLC raises, so a replay can name the cause
    if sl.cx.probe {
        // an error TLC raises, or a value cut short that TLC reads, before evaluating the
        // branch's later guards, which may be false; each check leaves its own site
        let shift = warpspec_abi::COUNT_SHIFT;
        for (i, (c, k)) in sl.cx.checks.iter().enumerate() {
            writeln!(
                o,
                "{ind}    if !({c}) {{ t[0] = {}; break 'b (1 << {shift}) | OVERFLOW; }}",
                check_site(sl, i, *k)
            )
            .unwrap();
        }
        write!(o, "{ind}    DISABLED\n{ind}}}").unwrap();
        return o;
    }
    if !sl.cx.mult.is_empty() && !fault {
        o.push_str(&k.define(&format!("{ind}    ")));
    }
    // TLC's errors building the successor come before any pruning; then its CONSTRAINT, the
    // bounds and the conjuncts left over, an error evaluating which stops the run; then its
    // ACTION_CONSTRAINT, evaluated only on a successor the CONSTRAINT keeps; then the errors
    // of fingerprinting a successor both keep, such as a lazy \cap's. A value an Append
    // cut short stops the run before anything reads it. The rest of the encoding is checked
    // last, as TLC has none and a pruned successor is never packed
    // the checks in order, so the first that fails names the fault and leaves its site; the
    // hot path tells errors TLC raises apart only by their site, 0, COMPOSED_SITE or
    // GENERATED_SITE, so a run of them with one site is one branch, and each encoding check is
    // one of its own
    let stop = |o: &mut String, xs: &[Stop]| {
        if fault {
            for (c, k, _, stage) in xs {
                let flag = match stage {
                    FaultStage::Next => "",
                    FaultStage::Constraint => " | FAULT_CONSTRAINT",
                    FaultStage::ActionConstraint => " | FAULT_ACTION_CONSTRAINT",
                };
                writeln!(
                    o,
                    "{ind}    if !({c}) {{ break 'b {}{flag}; }}",
                    fault_code(*k)
                )
                .unwrap();
            }
            return;
        }
        let raised = |k: Kind| k.stopping().raises();
        for run in xs.chunk_by(|(_, a, sa, _), (_, b, sb, _)| sa == sb && raised(*a) && raised(*b))
        {
            let site = run[0].2;
            let c = if raised(run[0].1) {
                format!(
                    "({})",
                    conj(
                        &run.iter()
                            .map(|(c, _, _, _)| format!("({c})"))
                            .collect::<Vec<_>>()
                    )
                )
            } else {
                format!("({})", run[0].0)
            };
            let shift = warpspec_abi::COUNT_SHIFT;
            writeln!(
                o,
                "{ind}    if !{c} {{ t[0] = {site}; break 'b ({kc} << {shift}) | OVERFLOW; }}"
            )
            .unwrap();
        }
    };
    let prune = |o: &mut String, xs: &[Cond]| {
        let xs: Vec<_> = xs.iter().map(|c| format!("({c})")).collect();
        if !xs.is_empty() {
            let shift = warpspec_abi::COUNT_SHIFT;
            let r = if fault {
                "0".to_string()
            } else {
                format!("({kc} << {shift}) | CONSTRAINED")
            };
            writeln!(o, "{ind}    if !({}) {{ break 'b {r}; }}", conj(&xs)).unwrap();
        }
    };
    stop(&mut o, &stops_next);
    prune(&mut o, &cons);
    // a value Next staged past its encoding that the CONSTRAINT reads
    stop(&mut o, &pre_constraint);
    if let Some(c) = &sl.constraint {
        // an error evaluating the CONSTRAINT, which TLC raises too: the first check that fails
        // names it
        let checks: Vec<_> = c
            .checks
            .iter()
            .map(|(c, k)| {
                let site = crate::stage::generated_site_of(k.stopping());
                (c.clone(), *k, site, FaultStage::Constraint)
            })
            .collect();
        stop(&mut o, &checks);
        if !c.holds.is_true() {
            prune(&mut o, std::slice::from_ref(&c.holds));
        }
    }
    stop(&mut o, &stops_action);
    prune(&mut o, &action_cons);
    if !rt_constraint {
        stop(&mut o, &stops_fp);
        prune(&mut o, &fp_cons);
    }
    let check_orbit = m.canon.is_some() && !m.interned.is_empty();
    stop(&mut o, &ovf);
    if !fault || rt_constraint || check_orbit {
        for (w, off, width, raw) in &sl.writes {
            let mask = crate::stage::mask(*width) << off;
            writeln!(
                o,
                "{ind}    t[{w}] = (t[{w}] & !{mask:#x}) | ({raw} << {off});"
            )
            .unwrap();
        }
    }
    if fault {
        // the CONSTRAINT's runtime checks and the VIEW read the packed successor, which an
        // encoding check that passed lets them; deferred fingerprint checks run only after the
        // runtime CONSTRAINT keeps the successor
        if rt_constraint {
            writeln!(
                o,
                "{ind}    let cf: u32 = constraint_fault(t);\n{ind}    if cf != 0 {{ break 'b cf | FAULT_CONSTRAINT; }}"
            )
            .unwrap();
            stop(&mut o, &stops_fp);
            prune(&mut o, &fp_cons);
        }
        if check_orbit {
            writeln!(
                o,
                "{ind}    let sf = sym_fault(t); if sf != 0 {{ break 'b sf; }}"
            )
            .unwrap();
        }
        // an error the VIEW raises is told apart from an overflow only by the run that stops
        // on it, so it stays an overflow, as does a CONSTRAINT check that holds again here
        if rt_constraint || m.view.as_ref().is_some_and(|v| !v.ok.is_true()) {
            write!(o, "{ind}    FAULT_OVERFLOW\n{ind}}}").unwrap();
        } else {
            write!(o, "{ind}    0\n{ind}}}").unwrap();
        }
        return o;
    }
    if let Some(r) = &m.rt
        && r.constraint.is_some()
    {
        // the CONSTRAINT's effects, reads and checks run in the order TLC evaluates them, so
        // a read sees the write before it; an error it raises comes before the pruning
        let pruned = if r.invariants.iter().any(|e| !e.is_empty()) {
            "let _ = invariants_hold(t, &Params); "
        } else {
            ""
        };
        let shift = warpspec_abi::COUNT_SHIFT;
        writeln!(
            o,
            "{ind}    let cs: u64 = constraint_status(t);\n{ind}    if cs >= 2 {{ t[0] = cs - 2; break 'b ({kc} << {shift}) | OVERFLOW; }}\n{ind}    if cs == 1 {{ {pruned}break 'b ({kc} << {shift}) | CONSTRAINED; }}"
        )
        .unwrap();
        // TLC fingerprints a successor only after the runtime CONSTRAINT keeps it
        stop(&mut o, &stops_fp);
        prune(&mut o, &fp_cons);
    }
    // TLC evaluates the VIEW only on a successor the constraints keep, and stops on its error;
    // the view's checks name no site
    let shift = warpspec_abi::COUNT_SHIFT;
    if check_orbit {
        let site = warpspec_abi::GENERATED_SITE;
        writeln!(o, "{ind}    let sf = sym_fault(t); if sf != 0 {{ t[0] = if sf == FAULT_OVERFLOW {{ NO_SITE }} else {{ {site} }}; break 'b ({kc} << {shift}) | OVERFLOW; }}").unwrap();
    }
    if m.view.as_ref().is_some_and(|v| !v.ok.is_true()) {
        writeln!(
            o,
            "{ind}    if !view_ok(t) {{ t[0] = NO_SITE; break 'b ({kc} << {shift}) | OVERFLOW; }}"
        )
        .unwrap();
    }
    writeln!(o, "{ind}    ({kc} << {shift}) | BUILT").unwrap();
    write!(o, "{ind}}}").unwrap();
    o
}

/// `pruned_<k>`: the checks TLC still makes on the successor slot `k` builds from `s`, with
/// its cursor at `it`, when CONSTRAINT or ACTION_CONSTRAINT prunes it. They run on the values
/// the slot computes rather than on a packed state, since a value past a CONSTRAINT bound
/// need not fit the layout, and apart from `build` so its hot path stays as it was. The
/// kernels inline it, as the PTX build refuses calls
fn pruned_fn(k: usize, sl: &Slot, p: &Pruned) -> String {
    let trunc: Vec<String> = sl
        .cx
        .checks
        .iter()
        .filter(|(_, c)| *c == Kind::Truncated)
        .map(|(c, _)| format!("({c})"))
        .collect();
    let mut roots: Vec<String> = trunc.clone();
    for i in &p.invs {
        roots.push(i.holds.to_string());
        roots.extend(i.errors.iter().map(ToString::to_string));
        roots.extend(i.overflows.iter().map(ToString::to_string));
    }
    for (h, oks) in &p.actions {
        roots.push(h.to_string());
        roots.extend(oks.iter().map(|(c, _)| c.to_string()));
    }
    let roots: Vec<&str> = roots.iter().map(|s| s.as_str()).collect();
    let mut o = String::new();
    writeln!(
        o,
        "#[cfg_attr(warpspec_gpu_pruned_checks, inline(always))]\n#[cfg_attr(not(warpspec_gpu_pruned_checks), cold, inline(never))]\nfn pruned_{k}(s: &State, it: &[u64]) -> u32 {{"
    )
    .unwrap();
    if sl.cx.family.is_empty() {
        o.push_str("    let _ = it;\n");
    }
    for st in needed(&p.stmts, &roots) {
        writeln!(o, "    {st}").unwrap();
    }
    // a sequence the slot cut short holds no value to check, so the run stops
    if !trunc.is_empty() {
        writeln!(
            o,
            "    if !({}) {{\n        return PRUNED_TRUNCATED;\n    }}",
            conj(&trunc)
        )
        .unwrap();
    }
    // the order `invariants_hold` checks them in, then the `[][A]_v` conjuncts in order
    for (i, inv) in p.invs.iter().enumerate() {
        let i = i + 1;
        if !inv.overflows.is_empty() {
            writeln!(
                o,
                "    if !({}) {{\n        return INV_OVERFLOW | {i};\n    }}",
                conj(&inv.overflows)
            )
            .unwrap();
        }
        if !inv.errors.is_empty() {
            writeln!(
                o,
                "    if !({}) {{\n        return INV_EVAL_ERROR | {i};\n    }}",
                conj(&inv.errors)
            )
            .unwrap();
        }
        if !inv.holds.is_true() {
            writeln!(o, "    if !({}) {{\n        return {i};\n    }}", inv.holds).unwrap();
        }
    }
    for (a, (h, oks)) in p.actions.iter().enumerate() {
        let a = a + 1;
        // the first check that fails decides how the conjunct failed: INV_EVAL_ERROR marks an
        // error TLC raises, a false Assert with INV_OVERFLOW too, and INV_OVERFLOW alone a
        // value outside the encoding
        for (c, k) in oks {
            let bits = match k.stopping() {
                Kind::Assert => "INV_EVAL_ERROR | INV_OVERFLOW",
                Kind::Overflow(_) | Kind::Incomplete => "INV_OVERFLOW",
                _ => "INV_EVAL_ERROR",
            };
            writeln!(
                o,
                "    if !({c}) {{\n        return PRUNED_PROPERTY | {bits} | {a};\n    }}"
            )
            .unwrap();
        }
        if !h.is_true() {
            writeln!(
                o,
                "    if !({h}) {{\n        return PRUNED_PROPERTY | {a};\n    }}"
            )
            .unwrap();
        }
    }
    o.push_str("    0\n}\n");
    o
}

/// What `successors` does with the result `r` of building slot `k` into `t`, at indent `ind`:
/// one emit site, where a successor TLC generates j times emits j times. A count past
/// `MULT_MAX`, which `build` packs as 0, emits one copy, enough to check its invariants, and
/// stops the run as an overflow rather than miscounting it. `pruned`, the call checking a
/// pruned successor, runs once per copy, as TLC checks and reports each. With `forks`, a
/// model with a slot whose count can pass `MULT_MAX`, such a copy that fails a check raises
/// no overflow: TLC meets that failure in the successor whatever its count, and an overflow
/// beside it would stop the level as one that can hide another failure
fn copies(ind: &str, t: &str, pruned: Option<&str>, forks: bool) -> String {
    let mask = warpspec_abi::OUTCOME_MASK;
    let shift = warpspec_abi::COUNT_SHIFT;
    let fails = if forks { "fork = false;\n" } else { "" };
    let pruned = pruned.map_or(String::new(), |call| {
        let fails = if forks {
            format!("{ind}        if code != 0 {{\n{ind}            {fails}{ind}        }}\n")
        } else {
            String::new()
        };
        format!(
            "{ind}    if S::PRUNED && c == CONSTRAINED {{\n{ind}        let code = {call};\n{fails}{ind}        let mut j = if wide {{ 1 }} else {{ r >> {shift} }};\n{ind}        while code != 0 && j > 0 {{\n{ind}            j -= 1;\n{ind}            sink.pruned(code);\n{ind}        }}\n{ind}    }}\n"
        )
    });
    let tail = if forks {
        format!(
            "{ind}    let mut fork = wide && c != OVERFLOW;\n{ind}    if wide && c == BUILT && invariants_hold({t}, p) != 0 {{\n{ind}        {fails}{ind}    }}\n{pruned}{ind}    if fork {{\n{ind}        sink.overflow();\n{ind}    }}\n"
        )
    } else {
        format!(
            "{ind}    if wide && c != OVERFLOW {{\n{ind}        sink.overflow();\n{ind}    }}\n{pruned}"
        )
    };
    format!(
        "let c = r & {mask};\n{ind}if c != DISABLED {{\n{ind}    let wide = r >> {shift} == 0;\n{ind}    let mut j = if wide {{ 1 }} else {{ r >> {shift} }};\n{ind}    // saturating, as slots that together count past a u32 must not wrap to a deadlock's 0\n{ind}    n = if n > 0xffff_ffffu32 - j {{ 0xffff_ffffu32 }} else {{ n + j }};\n{ind}    while j > 0 {{\n{ind}        j -= 1;\n{ind}        sink.generated();\n{ind}        if c == BUILT {{\n{ind}            sink.emit({t});\n{ind}        }} else if c == OVERFLOW {{\n{ind}            sink.overflow();\n{ind}        }}\n{ind}    }}\n{tail}{ind}}}"
    )
}

/// `successors`: the enabled-mask loop with one emit site
const SUCCESSORS: &str = r#"/// Every successor of `s`, one per enabled slot, all emitted from one call site;
/// returns how many were generated (0 is a deadlock)
#[inline(always)]
pub fn successors<S: Sink>(s: &State, p: &Params, sink: &mut S) -> u32 {
    let m = enabled(s);
    let mut n = 0u32;
    let mut w = 0;
    while w < MASK_WORDS {
        let mut b = m[w];
        while b != 0 {
            let k = (w as u32) * 64 + b.trailing_zeros();
            b &= b - 1;
            let mut t = *s;
            let r = build(s, &mut t, k);
            @COPIES@
        }
        w += 1;
    }
    n
}

"#;

/// `successors` for a model with family slots, which `build` revisits until their cursor
/// is done; the emit site stays one
const SUCCESSORS_FAMILY: &str = r#"/// Every successor of `s`, one per enabled slot or per value a family slot walks, all
/// emitted from one call site; returns how many were generated (0 is a deadlock)
#[inline(always)]
pub fn successors<S: Sink>(s: &State, p: &Params, sink: &mut S) -> u32 {
    let m = enabled(s);
    let mut n = 0u32;
    let mut w = 0;
    while w < MASK_WORDS {
        let mut b = m[w];
        while b != 0 {
            let k = (w as u32) * 64 + b.trailing_zeros();
            b &= b - 1;
            let mut it = [0u64; FAM];
            loop {
                let from = it;
                let mut t = *s;
                let r = build(s, &mut t, k, &mut it);
                @COPIES_FROM@
                if cursor_done(&it) {
                    break;
                }
            }
        }
        w += 1;
    }
    n
}

"#;

/// `successors` for a model that runs TLC's runtime operators: every slot is built in order,
/// each checking its own guards, so the effects TLC evaluates before a false guard still
/// happen, once per state however many slots share them. `pruned` recomputes a slot's values
/// in the same expansion, where the runtime already did each of their effects once and
/// repeats none
const SUCCESSORS_RT: &str = r#"/// Every successor of `s`, from every slot in order, all emitted from one call site;
/// returns how many were generated (0 is a deadlock)
#[inline(always)]
pub fn successors<S: Sink>(s: &State, p: &Params, sink: &mut S) -> u32 {
    let x: u64 = rt::expand_begin();
    let mut n = 0u32;
    let mut k = 0u32;
    while k < SLOTS as u32 {
        let mut t = *s;
        let r = build(s, &mut t, k);
        @COPIES@
        k += 1;
    }
    n
}

"#;

/// `SUCCESSORS_RT` for a model with family slots
const SUCCESSORS_RT_FAMILY: &str = r#"/// Every successor of `s`, from every slot in order or per value a family slot walks, all
/// emitted from one call site; returns how many were generated (0 is a deadlock)
#[inline(always)]
pub fn successors<S: Sink>(s: &State, p: &Params, sink: &mut S) -> u32 {
    let x: u64 = rt::expand_begin();
    let mut n = 0u32;
    let mut k = 0u32;
    while k < SLOTS as u32 {
        let mut it = [0u64; FAM];
        loop {
            let from = it;
            let mut t = *s;
            let r = build(s, &mut t, k, &mut it);
            @COPIES_FROM@
            if cursor_done(&it) {
                break;
            }
        }
        k += 1;
    }
    n
}

"#;

/// `rt_start`, `RT_ONE_WORKER`, and `RT_PRINTS`, for a model that runs TLC's runtime operators
fn rt_items(o: &mut String, r: &crate::rt::RtModel) {
    writeln!(
        o,
        "pub const RT_RECOVERY: Option<(usize, bool, &[u32])> = Some(({}, {}, &{:?}));",
        r.recovery.seeds, r.recovery.init_reads, r.recovery.through
    )
    .unwrap();
    writeln!(
        o,
        "/// Whether the search runs on one worker, as a model that writes TLC's registers must\npub const RT_ONE_WORKER: bool = {};\n",
        r.one_worker
    )
    .unwrap();
    writeln!(
        o,
        "/// Whether the model prints with Print or PrintT as it searches, so one worker checks in\n/// TLC's order; Init's prints alone are `rt_start`'s\npub const RT_PRINTS: bool = {};\n",
        r.prints
    )
    .unwrap();
    writeln!(
        o,
        "/// Prints and sets what Init and the CONSTRAINT on its states printed and set, which\n/// the generator evaluated, each numbered by its place in Init's order (`INIT_AT`), with\n/// bit 32 set for the CONSTRAINT's: the checker records them as a run starts and does each\n/// once the states before it are checked\npub fn rt_start() -> u64 {{"
    )
    .unwrap();
    let mut n = 0usize;
    let mut tmp = |o: &mut String, expr: String| {
        writeln!(o, "    let r{n}: u64 = {expr};").unwrap();
        n += 1;
        format!("r{}", n - 1)
    };
    // each effect's number is its place in Init's order, which the checker records it under
    // and replays it at, once the states before it are checked
    for (at, x) in &r.start {
        match &x.what {
            crate::rt::StartKind::Set(i, v) => {
                tmp(o, format!("rt::reg_set(true, {at}u64, {i}i64, {v}i64)"));
            }
            crate::rt::StartKind::Print(parts) => {
                let mut t = tmp(o, format!("rt::pr_begin(true, {at}u64)"));
                for (k, part) in parts.iter().enumerate() {
                    if k > 0 {
                        t = tmp(o, format!("rt::pr_next({t}, true)"));
                    }
                    for chunk in part.as_bytes().chunks(8) {
                        let mut b = [0u8; 8];
                        b[..chunk.len()].copy_from_slice(chunk);
                        let word = u64::from_le_bytes(b);
                        t = tmp(
                            o,
                            format!("rt::pr_text({t}, true, {word:#x}u64, {}u32)", chunk.len()),
                        );
                    }
                }
                tmp(o, format!("rt::pr_end({t}, true)"));
            }
        }
    }
    o.push_str("    0\n}\n\n");
}

/// The most initial states `INIT` lists one by one; past this it is written as runs
pub const INIT_LISTED: usize = 1 << 16;

/// `states` as runs `(first, step, n)`, in order: the `n` states from `first` on, each
/// `step` past the one before it, word by word with wrapping
pub fn init_runs(states: &[Vec<u64>]) -> Vec<(&[u64], Vec<u64>, u64)> {
    let mut runs = Vec::new();
    let mut i = 0;
    while i < states.len() {
        let first = &states[i];
        let step: Vec<u64> = match states.get(i + 1) {
            Some(next) => next
                .iter()
                .zip(first)
                .map(|(b, a)| b.wrapping_sub(*a))
                .collect(),
            None => vec![0; first.len()],
        };
        let mut n = 1;
        while let Some(s) = states.get(i + n)
            && s.iter()
                .zip(&states[i + n - 1])
                .zip(&step)
                .all(|((b, a), d)| b.wrapping_sub(*a) == *d)
        {
            n += 1;
        }
        runs.push((first.as_slice(), step, n as u64));
        i += n;
    }
    runs
}

/// The generated Rust file of model `m`, which defines the helpers on wide sequences its
/// staging and this emission call
pub fn file(m: &Model, r: &Report) -> String {
    let staged = crate::stage::emitting_sites(&m.sites, || {
        crate::stage::emitting_word_helpers(&m.word_helpers, || file_in(m, r))
    });
    temp::spell(&staged)
}

fn file_in(m: &Model, r: &Report) -> String {
    let w = m.layout.words;
    let n = m.slots.len();
    let mw = n.div_ceil(64).max(1);
    let mut o = String::new();
    writeln!(
        o,
        "//! Generated by warpspec-gen from {} with {}; do not edit",
        text::comment(&r.spec),
        text::comment(&r.cfg)
    )
    .unwrap();
    writeln!(o, "//!").unwrap();
    writeln!(o, "//! Types:").unwrap();
    for t in &r.types {
        writeln!(o, "//! - {}", text::comment(t)).unwrap();
    }
    if !r.notes.is_empty() {
        writeln!(o, "//!").unwrap();
        writeln!(o, "//! Notes:").unwrap();
        for t in &r.notes {
            writeln!(o, "//! - {}", text::comment(t)).unwrap();
        }
    }
    writeln!(o, "//!").unwrap();
    writeln!(
        o,
        "//! Layout, {w} words ([c] marks a bound from CONSTRAINT):"
    )
    .unwrap();
    for l in &m.layout.table {
        writeln!(o, "//! - {}", text::comment(l)).unwrap();
    }
    writeln!(o, "//!").unwrap();
    writeln!(o, "//! Slots:").unwrap();
    for (k, s) in m.slots.iter().enumerate() {
        // an action with no label of its own leaves no trailing space
        let line = format!("//! - {k}: {}", text::comment(&s.label));
        writeln!(o, "{}", line.trim_end()).unwrap();
    }
    o.push_str(
        r#"#![allow(dead_code, unused_parens, unused_variables, unused_labels, unused_mut, clippy::all)]

"#,
    );
    if let Some(p) = &m.intern {
        o.push_str(&crate::stage::dynv::Seeds::emit(p));
        o.push('\n');
    }
    if let Some(rt) = &m.rt {
        // the runner's `models!` puts the checker's runtime beside the model
        o.push_str("use super::ws_rt as rt;\n\n");
        rt_items(&mut o, rt);
    }
    writeln!(o, "/// Words per state\npub const W: usize = {w};").unwrap();
    writeln!(o, "/// Action slots, and the u64 words of the enabled mask\npub const SLOTS: usize = {n};\npub const MASK_WORDS: usize = {mw};").unwrap();
    writeln!(
        o,
        "/// The cfg's CHECK_DEADLOCK\npub const CHECK_DEADLOCK: bool = {};",
        m.check_deadlock
    )
    .unwrap();
    writeln!(
        o,
        "/// Whether `fingerprint` reduces by the cfg's SYMMETRY\npub const SYMMETRY: bool = {};",
        m.canon.is_some()
    )
    .unwrap();
    let names: Vec<String> = m
        .layout
        .vars
        .iter()
        .map(|(n, _)| text::str_lit(n))
        .collect();
    writeln!(
        o,
        "/// The state variables, in the order `trace::var` numbers them\npub const VAR_NAMES: &[&str] = &[{}];",
        names.join(", ")
    )
    .unwrap();
    let ids = m
        .slots
        .iter()
        .map(|s| s.cx.act.id.to_string())
        .collect::<Vec<_>>()
        .join(", ");
    writeln!(
        o,
        "/// Ordered TLC action index of each slot\npub const TLC_ACTION_IDS: &[u32] = &[{ids}];"
    )
    .unwrap();
    let acts: Vec<String> = m
        .slots
        .iter()
        .map(|s| text::str_lit(s.cx.act.name.as_deref().unwrap_or("Next")))
        .collect();
    writeln!(
        o,
        "/// The TLC action each slot belongs to: the call with its constant arguments where TLC\n/// splits Next into one (`Send(p1,0)`), which a counterexample prints as its operator\npub const SLOT_NAMES: &[&str] = &[{}];",
        acts.join(", ")
    )
    .unwrap();
    o.push_str(
        r#"
pub type State = [u64; W];

/// The cfg's constants are compiled in
#[derive(Clone, Copy)]
pub struct Params;

/// Receives what the next-state relation produces from one state
pub trait Sink {
    /// One successor produced by Next, before the state constraint
    fn generated(&mut self);
    /// A successor that satisfies the CONSTRAINT
    fn emit(&mut self, s: &State);
    /// A value left the range its encoding holds
    fn overflow(&mut self);
    /// Whether `successors` runs the checks TLC still makes on a successor CONSTRAINT or
    /// ACTION_CONSTRAINT prunes, and reports their failures to `pruned`
    const PRUNED: bool;
    /// A successor CONSTRAINT or ACTION_CONSTRAINT pruned failed a check TLC still makes on
    /// it, with the code `pruned` gives; called once for each time the successor is generated
    fn pruned(&mut self, code: u32);
}

"#,
    );
    warpspec_abi::codegen::emit_rust_model_consts(&mut o).unwrap();
    // explicit per-word loads and stores keep the state in registers on the device,
    // where a loop over W could spill it to local memory
    let idx: Vec<usize> = (0..w).collect();
    writeln!(o, "/// Reads one state from `W` consecutive words\n///\n/// # Safety\n/// `p` must point to `W` readable words\n#[inline(always)]\npub unsafe fn load(p: *const u64) -> State {{\n    unsafe {{ [{}] }}\n}}\n", idx.iter().map(|i| format!("*p.add({i})")).collect::<Vec<_>>().join(", ")).unwrap();
    writeln!(o, "/// Writes one state to `W` consecutive words\n///\n/// # Safety\n/// `p` must point to `W` writable words\n#[inline(always)]\npub unsafe fn store(p: *mut u64, s: &State) {{\n    unsafe {{\n{}    }}\n}}\n", idx.iter().map(|i| format!("        *p.add({i}) = s[{i}];\n")).collect::<String>()).unwrap();
    let words = |s: &[u64]| {
        s.iter()
            .map(|x| format!("{x:#x}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    // millions of initial states listed one per line would be too much code to compile, while
    // the states a product of ranges lists step through its last range a word at a time
    if m.init.len() > INIT_LISTED {
        writeln!(o, "/// Init's states that satisfy the CONSTRAINT, too many to list: each run `(first, step, n)`\n/// stands for the `n` states `first + i * step`, word by word with wrapping, for `i` in `0..n`\npub const INIT: &[(State, State, u64)] = &[").unwrap();
        for (first, step, n) in init_runs(&m.init) {
            writeln!(o, "    ([{}], [{}], {n}),", words(first), words(&step)).unwrap();
        }
    } else {
        writeln!(
            o,
            "/// Init's states that satisfy the CONSTRAINT\npub const INIT: [State; {}] = [",
            m.init.len()
        )
        .unwrap();
        for s in &m.init {
            writeln!(o, "    [{}],", words(s)).unwrap();
        }
    }
    writeln!(o, "];\n/// Init's states as TLC counts them generated, before the CONSTRAINT\npub const INIT_GENERATED: u64 = {};", m.init_generated).unwrap();
    // no blank line before either, so a model without a VIEW, whose checkpoint identity
    // leaves out their `false` lines, hashes as before they were added
    writeln!(o, "/// Whether TLC stops with an error evaluating the VIEW of the initial state after the last of\n/// `INIT`, once `INIT` is checked\npub const INIT_ERROR: bool = {};", m.init_error == Some(InitStop::View)).unwrap();
    let init_eval = match &m.init_error {
        Some(InitStop::Eval(why)) => why.as_str(),
        Some(InitStop::View | InitStop::Constraint(_)) | None => "",
    };
    // the error quotes the spec's values, which reach the code only as a literal `text` writes
    let init_eval = text::str_lit(init_eval);
    writeln!(o, "/// TLC's error the branch of Init after the last of `INIT` raises, once `INIT` is checked, or\n/// empty where none does\npub const INIT_EVAL_ERROR: &str = {init_eval};").unwrap();
    // left out where none is raised, which the runner reads as empty, so an unchanged model's
    // code, and so the identity its checkpoints carry, is what it was before the constant
    if let Some(InitStop::Constraint(why)) = &m.init_error {
        let why = text::str_lit(why);
        writeln!(o, "/// TLC's error evaluating a CONSTRAINT on the initial state after the last of `INIT`, once\n/// `INIT` is checked\npub const INIT_CONSTRAINT_ERROR: &str = {why};").unwrap();
    }
    writeln!(o, "/// Whether the cfg's VIEW fingerprints the states, so one fingerprint can stand for several\npub const VIEW: bool = {};\n", m.view.is_some()).unwrap();
    let init_pruned: Vec<String> = m
        .init_pruned
        .iter()
        .map(|p| match &p.fail {
            InitFail::Invariant { at, error: false } => (at + 1).to_string(),
            InitFail::Invariant { at, error: true } => format!("INV_EVAL_ERROR | {}", at + 1),
            InitFail::Property { at, error: false } => format!("PRUNED_PROPERTY | {}", at + 1),
            InitFail::Property { at, error: true } => {
                format!("PRUNED_PROPERTY | INV_EVAL_ERROR | {}", at + 1)
            }
        })
        .collect();
    writeln!(o, "/// Init's states the CONSTRAINT prunes that fail a check TLC still makes on them, one\n/// code each: an `invariants_hold` code, or `PRUNED_PROPERTY` | 1 + an index into `live::INIT`\npub const INIT_PRUNED: &[u32] = &[{}];\n", init_pruned.join(", ")).unwrap();
    debug_assert_eq!(m.init_at.len(), m.init.len());
    // places that are the kept states' own indices, with none pruned, are the order a model
    // that gives no places has, so they go unwritten
    let plain = m.init_pruned.is_empty()
        && m.init_at
            .iter()
            .enumerate()
            .all(|(i, &at)| at as usize == i);
    let init_at: Vec<String> = if plain {
        Vec::new()
    } else {
        m.init_at
            .iter()
            .chain(m.init_pruned.iter().map(|p| &p.at))
            .map(u32::to_string)
            .collect()
    };
    writeln!(o, "/// The place in Init's order of each of `INIT`'s states, then of each `INIT_PRUNED` entry:\n/// how many initial states Init generated before its state, so the run checks them, and runs\n/// the effects `rt_start` numbers by the same places, in the order TLC does. Empty when the\n/// places are the states' own indices\npub const INIT_AT: &[u32] = &[{}];\n", init_at.join(", ")).unwrap();
    // the test gpu::oxide_pruned_checks makes: a `pruned_<k>` function or a pruned initial state
    let pruned_checks = m.slots.iter().any(|s| s.pruned.is_some()) || !m.init_pruned.is_empty();
    writeln!(o, "/// Whether CONSTRAINT or ACTION_CONSTRAINT prunes states TLC still checks: a slot with a\n/// `pruned` check or an `INIT_PRUNED` state\npub const HAS_PRUNED_CHECKS: bool = {pruned_checks};\n").unwrap();

    // enabled
    writeln!(o, "/// Bit k of word k / 64 set when slot k's guards over the current state hold\n#[inline(always)]\npub fn enabled(s: &State) -> [u64; MASK_WORDS] {{\n    let mut m = [0u64; MASK_WORDS];").unwrap();
    // the slots' guards share a block, as every slot's are evaluated and the slots fork
    // from common prefixes; a new scope starts after ENABLED_LETS lets, as each let nests
    // the debug info's scope a level deeper and rustc overflows its stack on a chain of
    // a few thousand
    let mut block = Block::default();
    let mut lets = 0;
    writeln!(o, "    {{").unwrap();
    for (k, sl) in m.slots.iter().enumerate() {
        if lets >= ENABLED_LETS {
            writeln!(o, "    }}\n    {{").unwrap();
            block = Block::default();
            lets = 0;
        }
        let pre: Vec<String> = sl.cx.pre.iter().map(|c| format!("({c})")).collect();
        let roots: Vec<&str> = pre.iter().map(|s| s.as_str()).collect();
        // an action with no label of its own leaves no trailing space
        let line = format!("    // {}", text::comment(&sl.label));
        writeln!(o, "{}", line.trim_end()).unwrap();
        for s in needed(&sl.cx.stmts, &roots) {
            if let Some(s) = block.push(&s) {
                lets += 1;
                writeln!(o, "    {s}").unwrap();
            }
        }
        writeln!(
            o,
            "    m[{}] |= (({}) as u64) << {};",
            k / 64,
            block.rename(&conj(&pre)),
            k % 64
        )
        .unwrap();
    }
    writeln!(o, "    }}\n    m\n}}\n").unwrap();

    // build
    let fam = m.slots.iter().map(|s| s.cx.family.len()).max().unwrap_or(0);
    let families = fam > 0;
    if families {
        // an explicit test, as comparing arrays could become a call to bcmp on the device
        let done: Vec<String> = (0..fam).map(|j| format!("it[{j}] == 0")).collect();
        writeln!(o, "/// The loop levels a family slot nests\nconst FAM: usize = {fam};\n\n/// Whether a family slot's cursor has walked every value\n#[inline(always)]\nfn cursor_done(it: &[u64; FAM]) -> bool {{\n    {}\n}}\n", done.join(" && ")).unwrap();
        writeln!(o, "/// Builds enabled slot `k`'s successor into `t`, a copy of `s`; a family slot builds\n/// the one its cursor `it` is at and steps `it`, which is all 0 once it has built them all\n#[inline(always)]\nfn build(s: &State, t: &mut State, k: u32, it: &mut [u64; FAM]) -> u32 {{\n    match k {{").unwrap();
    } else {
        writeln!(o, "/// Builds enabled slot `k`'s successor into `t`, a copy of `s`\n#[inline(always)]\nfn build(s: &State, t: &mut State, k: u32) -> u32 {{\n    match k {{").unwrap();
    }
    for k in 0..n {
        writeln!(
            o,
            "        {k} => {},",
            slot_body(m, k, "        ", Body::Build)
        )
        .unwrap();
    }
    writeln!(o, "        _ => OVERFLOW,\n    }}\n}}\n").unwrap();
    // fault: `build`'s checks again, told apart, for the trace of a run an OVERFLOW stopped
    let sig = if families {
        "s: &State, t: &mut State, k: u32, it: &mut [u64; FAM]"
    } else {
        "s: &State, t: &mut State, k: u32"
    };
    writeln!(o, "/// The `FAULT_*` code of the first check that stops the run as slot `k` builds its successor\n/// from `s`, as `build` does, which reports any of them as OVERFLOW; 0 when none does\npub fn fault({sig}) -> u32 {{\n    match k {{").unwrap();
    for k in 0..n {
        writeln!(
            o,
            "        {k} => {},",
            slot_body(m, k, "        ", Body::Fault)
        )
        .unwrap();
    }
    writeln!(o, "        _ => FAULT_OVERFLOW,\n    }}\n}}\n").unwrap();
    writeln!(o, "/// The code of the first check TLC still makes that fails on the successor slot `k`\n/// builds from `s`, with its cursor at `it`, when CONSTRAINT or ACTION_CONSTRAINT prunes it:\n/// an `invariants_hold` code, `PRUNED_PROPERTY` | 1 + an index into `live::ACTION`, or\n/// `PRUNED_TRUNCATED`; 0 when every check holds\n#[cfg_attr(warpspec_gpu_pruned_checks, inline(always))]\npub fn pruned(s: &State, k: u32, it: &[u64]) -> u32 {{\n    match k {{").unwrap();
    for (k, sl) in m.slots.iter().enumerate() {
        if sl.pruned.is_some() {
            writeln!(o, "        {k} => pruned_{k}(s, it),").unwrap();
        }
    }
    writeln!(o, "        _ => 0,\n    }}\n}}\n").unwrap();
    for (k, sl) in m.slots.iter().enumerate() {
        if let Some(p) = &sl.pruned {
            writeln!(o, "{}", pruned_fn(k, sl, p)).unwrap();
        }
    }

    let (succ, ind, call) = match (m.rt.is_some(), families) {
        (false, false) => (SUCCESSORS, 12, "pruned(s, k, &[])"),
        (false, true) => (SUCCESSORS_FAMILY, 16, "pruned(s, k, &from)"),
        (true, false) => (SUCCESSORS_RT, 8, "pruned(s, k, &[])"),
        (true, true) => (SUCCESSORS_RT_FAMILY, 12, "pruned(s, k, &from)"),
    };
    let block = copies(&" ".repeat(ind), "&t", Some(call), m.wide_forks);
    let key = if families {
        "@COPIES_FROM@"
    } else {
        "@COPIES@"
    };
    o.push_str(&text::fill(succ, &[(key, &block)]));

    // the inline ablation, which only the drivers' --inline runs. Without --inline the name
    // stays, as the drivers call it, but runs `successors`, so a large model carries no second
    // copy of every slot that no check runs; a model with runtime operators runs `successors`
    // either way, as only it keeps their effects in slot order
    let header = "#[inline(always)]\npub fn successors_inline<S: Sink>(s: &State, p: &Params, sink: &mut S) -> u32 {\n";
    let ablation = m.inline && m.rt.is_none();
    if m.inline {
        o.push_str("/// `successors` with the emit code at every slot, the ablation\n");
        o.push_str(header);
        o.push_str(if ablation {
            "    let m = enabled(s);\n    let mut n = 0u32;\n"
        } else {
            "    successors(s, p, sink)\n}\n\n"
        });
    } else {
        o.push_str(
            "/// `successors`: the model was generated without `--inline`, so it has no ablation\n",
        );
        o.push_str(header);
        o.push_str("    successors(s, p, sink)\n}\n\n");
    }
    for k in (0..n).filter(|_| ablation) {
        // a slot with nothing to check when pruned needs no call, as `pruned` returns 0 for it
        let checked = m.slots[k].pruned.is_some();
        let pruned_call = |it: &str| checked.then(|| format!("pruned_{k}(s, {it})"));
        if !m.slots[k].cx.family.is_empty() {
            let from = if checked {
                "        let from = *it;\n"
            } else {
                ""
            };
            writeln!(o, "    if (m[{}] >> {}) & 1 != 0 {{\n        let mut it = [0u64; FAM];\n        let it = &mut it;\n        loop {{\n{from}        let mut t = *s;\n        let t = &mut t;\n        let r: u32 = {};", k / 64, k % 64, slot_body(m, k, "        ", Body::Build)).unwrap();
            let call = pruned_call("&from");
            writeln!(o, "        {}\n        if cursor_done(it) {{\n            break;\n        }}\n        }}\n    }}", copies("        ", "t", call.as_deref(), m.wide_forks)).unwrap();
            continue;
        }
        writeln!(o, "    if (m[{}] >> {}) & 1 != 0 {{\n        let mut t = *s;\n        let t = &mut t;\n        let r: u32 = {};", k / 64, k % 64, slot_body(m, k, "        ", Body::Build)).unwrap();
        let call = pruned_call("&[]");
        writeln!(
            o,
            "        {}\n    }}",
            copies("        ", "t", call.as_deref(), m.wide_forks)
        )
        .unwrap();
    }
    if ablation {
        writeln!(o, "    n\n}}\n").unwrap();
    }

    if let Some(v) = &m.view
        && !v.ok.is_true()
    {
        writeln!(o, "/// Whether evaluating the cfg's VIEW on `s` raises no error TLC reports and gives a value its\n/// encoding holds\n#[inline(always)]\nfn view_ok(s: &State) -> bool {{").unwrap();
        for st in needed(&v.stmts, &[v.ok.code()]) {
            writeln!(o, "    {st}").unwrap();
        }
        writeln!(o, "    {}\n}}\n", v.ok).unwrap();
    }
    if let Some(r) = &m.rt
        && let Some(c) = &r.constraint
    {
        // TLC checks the invariants on a successor the CONSTRAINT prunes too, so what they
        // print is printed; the pruned checks leave out an invariant that runs TLC's
        // operators, which the generator refuses where it may fail
        writeln!(o, "/// The CONSTRAINT conjuncts not compiled into bounds, evaluated as TLC evaluates them:\n/// 0 when they hold, 1 when they prune the state, 2 + the overflow site of the first check\n/// they raised that fails (GENERATED_SITE for an error TLC raises)\n#[inline(always)]\nfn constraint_status(t: &State) -> u64 {{").unwrap();
        let mut roots: Vec<&str> = vec![&c.holds];
        roots.extend(c.checks.iter().map(|(c, _)| c.as_str()));
        roots.extend(c.effects.iter().map(String::as_str));
        for s in needed(&c.stmts, &roots) {
            writeln!(o, "    {s}").unwrap();
        }
        let mut status = format!(
            "if !({}) {{\n        1\n    }} else {{\n        0\n    }}",
            c.holds
        );
        for (ok, k) in c.checks.iter().rev() {
            status = format!(
                "if !{ok} {{\n        {}\n    }} else {status}",
                crate::stage::generated_site_of(k.stopping()) + 2
            );
        }
        writeln!(o, "    {status}\n}}\n").unwrap();
        // the cold path's twin, which names the first check that fails in evaluation order
        writeln!(o, "/// The `FAULT_*` code of the first check evaluating the CONSTRAINT's conjuncts on `t` raises\n/// that fails, in the order TLC evaluates them; 0 when every one holds\n#[inline(never)]\nfn constraint_fault(t: &State) -> u32 {{").unwrap();
        let mut roots: Vec<&str> = c.checks.iter().map(|(c, _)| c.as_str()).collect();
        roots.extend(c.effects.iter().map(String::as_str));
        for s in needed(&c.stmts, &roots) {
            writeln!(o, "    {s}").unwrap();
        }
        for (i, (check, k)) in c.checks.iter().enumerate() {
            let head = if i == 0 { "    if" } else { " else if" };
            write!(o, "{head} !{check} {{\n        {}\n    }}", fault_code(*k)).unwrap();
        }
        if c.checks.is_empty() {
            writeln!(o, "    0\n}}\n").unwrap();
        } else {
            writeln!(o, " else {{\n        0\n    }}\n}}\n").unwrap();
        }
    }
    let inv = &m.invariants;
    let names: Vec<String> = inv.each.iter().map(|i| text::str_lit(&i.name)).collect();
    writeln!(
        o,
        "/// The cfg's INVARIANTs, then its `[]P` PROPERTIES, in the order `invariants_hold` checks them\npub const INVARIANT_NAMES: &[&str] = &[{}];\n",
        names.join(", ")
    )
    .unwrap();
    warpspec_abi::codegen::emit_rust_inv_consts(&mut o).unwrap();
    // the search reports a level's lowest code, which is the first state TLC meets that
    // fails only where every failing state fails with the same one
    let one_code =
        matches!(inv.each.as_slice(), [i] if i.errors.is_empty() && i.overflows.is_empty());
    writeln!(
        o,
        "/// Whether `invariants_hold` fails with one code only: one invariant, whose evaluation\n/// raises no error and gives no value outside the encoding\npub const INV_ONE_CODE: bool = {one_code};\n"
    )
    .unwrap();
    o.push_str(
        r#"/// The cfg's INVARIANTs in order: 0 when every one holds, else the 1-based index into
/// `INVARIANT_NAMES` of the first that fails, with `INV_OVERFLOW` or `INV_EVAL_ERROR` set
/// when a check its evaluation raised failed
#[inline(always)]
pub fn invariants_hold(s: &State, p: &Params) -> u32 {
"#,
    );
    fn roots_of(i: &crate::Invariant) -> Vec<&str> {
        let mut roots: Vec<&str> = vec![i.holds.code()];
        roots.extend(i.errors.iter().map(|c| c.as_str()));
        roots.extend(i.overflows.iter().map(|c| c.as_str()));
        roots
    }
    if m.rt.is_none() {
        let roots: Vec<&str> = inv.each.iter().flat_map(roots_of).collect();
        for s in needed(&inv.stmts, &roots) {
            writeln!(o, "    {s}").unwrap();
        }
    }
    // with the runtime's effects, each invariant's code runs only once those before it hold,
    // as TLC stops at the first that fails
    let mut emitted: HashSet<Temp> = HashSet::new();
    // a failed check leaves the invariant's value meaningless, so it is reported first
    for (k, i) in inv.each.iter().enumerate() {
        if let Some(r) = &m.rt {
            let mut roots = roots_of(i);
            roots.extend(r.invariants[k].iter().map(String::as_str));
            for s in needed(&inv.stmts, &roots) {
                if emitted.insert(s.name()) {
                    writeln!(o, "    {s}").unwrap();
                }
            }
        }
        let k = k + 1;
        if !i.overflows.is_empty() {
            writeln!(
                o,
                "    if !({}) {{\n        return INV_OVERFLOW | {k};\n    }}",
                conj(&i.overflows)
            )
            .unwrap();
        }
        if !i.errors.is_empty() {
            writeln!(
                o,
                "    if !({}) {{\n        return INV_EVAL_ERROR | {k};\n    }}",
                conj(&i.errors)
            )
            .unwrap();
        }
        if !i.holds.is_true() {
            writeln!(o, "    if !({}) {{\n        return {k};\n    }}", i.holds).unwrap();
        }
    }
    o.push_str("    0\n}\n\n");

    // a plain u32 index rather than a callback, so the GPU and CPU lowerings translate it too
    o.push_str(
        r#"/// The `invariants_hold` code of the cfg's INVARIANT at the 1-based index `k` into
/// `INVARIANT_NAMES` alone, 0 when it holds, so TLC's `-continue` can check every one on an
/// initial state. With runtime effects, each branch emits only invariant `k`'s own statements
/// and effects, so checking `1..=N` in order runs every invariant's effects as TLC does
pub fn invariant_failed(s: &State, p: &Params, k: u32) -> u32 {
"#,
    );
    if let Some(r) = &m.rt {
        for (k, i) in inv.each.iter().enumerate() {
            let k1 = k + 1;
            let mut body = String::new();
            let mut roots = roots_of(i);
            roots.extend(r.invariants[k].iter().map(String::as_str));
            for s in needed(&inv.stmts, &roots) {
                writeln!(body, "        {s}").unwrap();
            }
            if !i.overflows.is_empty() {
                writeln!(
                    body,
                    "        if !({}) {{\n            return INV_OVERFLOW | {k1};\n        }}",
                    conj(&i.overflows)
                )
                .unwrap();
            }
            if !i.errors.is_empty() {
                writeln!(
                    body,
                    "        if !({}) {{\n            return INV_EVAL_ERROR | {k1};\n        }}",
                    conj(&i.errors)
                )
                .unwrap();
            }
            if !i.holds.is_true() {
                writeln!(
                    body,
                    "        if !({}) {{\n            return {k1};\n        }}",
                    i.holds
                )
                .unwrap();
            }
            if !body.is_empty() {
                write!(o, "    if k == {k1} {{\n{body}    }}\n").unwrap();
            }
        }
    } else {
        let roots: Vec<&str> = inv.each.iter().flat_map(roots_of).collect();
        for s in needed(&inv.stmts, &roots) {
            writeln!(o, "    {s}").unwrap();
        }
        // a failed check first, as in `invariants_hold`
        for (k, i) in inv.each.iter().enumerate() {
            let k = k + 1;
            let mut body = String::new();
            if !i.overflows.is_empty() {
                writeln!(
                    body,
                    "        if !({}) {{\n            return INV_OVERFLOW | {k};\n        }}",
                    conj(&i.overflows)
                )
                .unwrap();
            }
            if !i.errors.is_empty() {
                writeln!(
                    body,
                    "        if !({}) {{\n            return INV_EVAL_ERROR | {k};\n        }}",
                    conj(&i.errors)
                )
                .unwrap();
            }
            if !i.holds.is_true() {
                writeln!(
                    body,
                    "        if !({}) {{\n            return {k};\n        }}",
                    i.holds
                )
                .unwrap();
            }
            if !body.is_empty() {
                write!(o, "    if k == {k} {{\n{body}    }}\n").unwrap();
            }
        }
    }
    o.push_str("    0\n}\n\n");

    o.push_str(
        r#"/// splitmix64's finalizer, a bijection on u64
#[inline(always)]
fn fmix(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

"#,
    );
    if let Some(c) = &m.canon {
        o.push_str(&c.source());
    }
    // under SYMMETRY every hash below reads the orbit's least member
    let canon = if m.canon.is_some() {
        "    let s = &canon(s);\n"
    } else {
        ""
    };
    // the words both hashes read, the code that makes them, and whether they are one word
    // whose top bit is free
    let (doc, prelude, words, n, one_word) = if let Some(v) = &m.view {
        // the view's own words, computed here rather than stored in the state, so W and the
        // frontier stay as without a VIEW; `view_ok` has held on every state hashed
        let mut pre = String::new();
        if m.canon.is_some() {
            pre.push_str("    let s = &canon(s);\n    let _ = s;\n");
        }
        let roots: Vec<&str> = v.writes.iter().map(|w| w.3.as_str()).collect();
        for st in needed(&v.stmts, &roots) {
            writeln!(pre, "    {st}").unwrap();
        }
        writeln!(pre, "    let mut view = [0u64; {}];", v.words).unwrap();
        for (w, off, _, raw) in &v.writes {
            writeln!(pre, "    view[{w}] |= ({raw}) << {off};").unwrap();
        }
        let doc = "64-bit fingerprint of the cfg's VIEW of `s`, packed into words of its own: states with one\n/// view share it, and it is never 0 (0 marks an empty slot)";
        (doc, pre, "view", v.words, v.one_word)
    } else if w == 1 && m.layout.used_bits(0) < 64 {
        // the word is the state's own key where nothing stands between it and the fingerprint;
        // written only then, so every other model's code, and its checkpoints' identity, is as
        // before the constant
        if m.canon.is_none()
            && let Some(bits) = m.layout.dense_key_bits()
        {
            writeln!(o, "/// Used bits of the one packed word, which `fingerprint` mixes as it is, so the word is the
/// state's own key in a dense visited set
pub const DENSE_KEY_BITS: u32 = {bits};
").unwrap();
        }
        let doc = "64-bit fingerprint of the one packed word: a bijection on states, never 0\n/// (0 marks an empty slot) because the only word mapping to 0 has bit 63 set";
        (doc, canon.to_string(), "s", 1, true)
    } else {
        (
            "64-bit fingerprint of the packed words, never 0 (0 marks an empty slot)",
            canon.to_string(),
            "s",
            w,
            false,
        )
    };
    write!(
        o,
        "/// {doc}\n#[inline(always)]\npub fn fingerprint(s: &State) -> u64 {{\n{prelude}"
    )
    .unwrap();
    // with one word whose top bit is free, seeding with a top-bit-set constant makes
    // the preimage of 0 (which is the seed itself, as fmix(0) = 0) an unreachable
    // word, so the fingerprint is a bijection on states that never yields 0
    if one_word {
        writeln!(o, "    fmix(0x9e37_79b9_7f4a_7c15 ^ {words}[0])\n}}\n").unwrap();
    } else {
        o.push_str("    let mut h = 0x243f_6a88_85a3_08d3u64;\n");
        for i in 0..n {
            writeln!(o, "    h = fmix(h ^ {words}[{i}]);").unwrap();
        }
        o.push_str("    if h == 0 { 1 } else { h }\n}\n\n");
    }
    // a second hash of the same words, with its own seed and mixer, so two states whose
    // fingerprints collide still differ here unless both hashes collide at once
    o.push_str(FMIX_HI);
    write!(
        o,
        "/// A second 64-bit hash of the words `fingerprint` hashes, independent of it, never 0: with\n\
         /// `fingerprint` the 128-bit fingerprint a `--fp128` run keys its visited set on\n\
         #[inline(always)]\npub fn fingerprint_hi(s: &State) -> u64 {{\n{prelude}    let mut h = 0x6a09_e667_f3bc_c909u64;\n"
    )
    .unwrap();
    for i in 0..n {
        writeln!(o, "    h = fmix_hi(h ^ {words}[{i}]);").unwrap();
    }
    o.push_str("    if h == 0 { 1 } else { h }\n}\n\n");
    o.push_str(&trace_module(m, families));
    o.push_str(
        r#"
/// Slot for fingerprint `fp` in a table of `cap` slots (cap <= 2^32)
#[inline(always)]
pub fn slot_of(fp: u64, cap: u64) -> u64 {
    ((fp >> 32) * cap) >> 32
}
"#,
    );
    live(&mut o, &m.live);
    o.push_str(&sparse_helpers(&m.sparse));
    if m.subset_walk {
        o.push_str(SUBSET_NEXT);
    }
    // last, as emitting the trace decoders may call helpers too
    let helpers = crate::stage::word_helpers();
    if !helpers.is_empty() {
        o.push_str("\n/// Operations on sequences wider than two words, held as `[u64; n]`, low word first\n");
        o.push_str(&helpers);
    }
    o
}

/// The sparse-set helpers `h` records the model's code calling, one copy per size:
/// `sp_build_K_L` for each `K` slots built from `L` candidates, `sp_keep_K` for each `K`.
/// They are spelled out per size rather than over const generics, which the MSL lowering
/// (warpspec-lir) lacks
fn sparse_helpers(h: &SparseHelpers) -> String {
    let mut out = String::new();
    for &(k, l) in &h.build {
        out.push_str(
            &SP_BUILD
                .replace("SP_KL", &format!("{k}_{l}"))
                .replace("SP_K", &k.to_string())
                .replace("SP_L", &l.to_string()),
        );
    }
    for &k in &h.keep {
        out.push_str(&SP_KEEP.replace("SP_K", &k.to_string()));
    }
    out
}

/// The helper a loop level walking `SUBSET S` over a bitset steps its cursor with
/// (`act::Gen::family`): the subset of `avail` after `sub` in TLC's order
/// (`SubsetValue.elementsNormalized`), which is by size, then by the lowest member at which
/// two subsets differ, the one holding it first; 0 after `avail` itself, the last. Its loop
/// runs over a constant bound, so it inlines into straight-line code on the GPU
pub const SUBSET_NEXT: &str = r#"
/// The subset of `avail` after `sub` in TLC's order: by size, then member by member from the
/// lowest; 0 after `avail` itself
#[inline(always)]
fn subset_next(sub: u64, avail: u64) -> u64 {
    let free = avail & !sub;
    // the highest member `sub` leaves out: `sub` holds every member above it
    let h = 63 - (free | 1).leading_zeros();
    let below = sub & ((1u64 << h) - 1);
    // with no member of `sub` below `h`, the next subset is the lowest one a member larger;
    // else the highest member below `h` moves up to the next member of `avail`, and those
    // above it follow right after
    let grow = below == 0;
    let p = if grow { 0 } else { 63 - below.leading_zeros() };
    let above = !((2u64 << p).wrapping_sub(1));
    let rest = avail & above;
    let q = rest & rest.wrapping_neg();
    let mut out = if grow { 0 } else { (sub & ((1u64 << p) - 1)) | q };
    let mut from = if grow { avail } else { rest & !q };
    let t = if grow { sub.count_ones() + 1 } else { (sub & above).count_ones() };
    let mut i = 0u32;
    while i < 64 {
        if i < t {
            let b = from & from.wrapping_neg();
            out |= b;
            from &= !b;
        }
        i += 1;
    }
    if free == 0 { 0 } else { out }
}
"#;

/// The helper sparse sets (`Ty::Sparse`) are built with, for `SP_K` slots and `SP_L`
/// candidates. Its loops run over constant bounds and index arrays only below them, so it
/// inlines into straight-line code with no calls or panics on the GPU
const SP_BUILD: &str = r#"
/// The distinct keys of `xs` whose `ok` holds, sorted ascending into SP_K slots with the rest
/// 0; their count; and whether any were left out for want of room
#[inline(always)]
fn sp_build_SP_KL(xs: [u64; SP_L], ok: [bool; SP_L]) -> ([u64; SP_K], u64, bool) {
    let mut a = [0u64; SP_K];
    let mut n = 0u64;
    let mut over = false;
    let mut j = 0;
    while j < SP_L {
        let x = xs[j];
        let mut has = false;
        let mut i = 0;
        while i < SP_K {
            has |= (i as u64) < n && a[i] == x;
            i += 1;
        }
        if ok[j] && !has {
            if n == SP_K as u64 {
                over = true;
            } else {
                // x goes after every member below it, and the members above it move up one
                let mut b = [0u64; SP_K];
                let mut i = 0;
                while i < SP_K {
                    let iu = i as u64;
                    let below = iu < n && a[i] < x;
                    let after = i > 0 && iu - 1 < n && a[i - 1] < x;
                    b[i] = if below {
                        a[i]
                    } else if i == 0 || after {
                        x
                    } else if i > 0 && iu <= n {
                        a[i - 1]
                    } else {
                        0
                    };
                    i += 1;
                }
                a = b;
                n += 1;
            }
        }
        j += 1;
    }
    (a, n, over)
}
"#;

/// The helper sparse sets are filtered with, for `SP_K` slots
const SP_KEEP: &str = r#"
/// The keys of `a` whose `keep` holds, in order, into the first slots with the rest 0, and
/// their count
#[inline(always)]
fn sp_keep_SP_K(a: [u64; SP_K], keep: [bool; SP_K]) -> ([u64; SP_K], u64) {
    let mut b = [0u64; SP_K];
    let mut n = 0u64;
    let mut j = 0;
    while j < SP_K {
        if keep[j] {
            let mut i = 0;
            while i < SP_K {
                if i as u64 == n {
                    b[i] = a[j];
                }
                i += 1;
            }
            n += 1;
        }
        j += 1;
    }
    (b, n)
}
"#;

/// The body of a `live` function that sets the bits of state atoms `ks`, in order, each
/// guarded by its definedness checks; `init` where the function takes the `init` flag, else
/// the atoms only initial-state conjuncts read are skipped
fn state_atoms(o: &mut String, l: &crate::liveness::LiveCode, ks: &[usize], init: bool) {
    let only = |k: usize| l.init_only.get(k).copied().unwrap_or(false);
    let ks: Vec<usize> = ks.iter().copied().filter(|&k| init || !only(k)).collect();
    let mut roots: Vec<&str> = Vec::new();
    for &k in &ks {
        let (h, oks) = &l.state[k];
        roots.push(h);
        roots.extend(oks.iter().map(|(c, _)| c.as_str()));
    }
    let mut block = Block::default();
    for st in needed(&l.state_stmts, &roots) {
        if let Some(st) = block.push(&st) {
            writeln!(o, "        {st}").unwrap();
        }
    }
    for k in ks {
        let (h, oks) = &l.state[k];
        let h = &block.rename(h);
        let oks: &Vec<String> = &oks.iter().map(|(c, _)| block.rename(c)).collect();
        // TLC evaluates an initial-state conjunct on the initial states alone
        let only = if only(k) { "init && " } else { "" };
        if !oks.is_empty() {
            writeln!(
                o,
                "        if {only}!({}) {{\n            return {};\n        }}",
                conj(oks),
                k + 1
            )
            .unwrap();
        }
        writeln!(
            o,
            "        if {only}{h} {{\n            out[{}] |= 1 << {};\n        }}",
            k / 64,
            k % 64
        )
        .unwrap();
    }
    writeln!(o, "        0\n    }}\n").unwrap();
}

pub(crate) enum Step<'a> {
    Atom(usize),
    Node(&'a [u32], usize),
}
pub(crate) fn push_node<'a>(
    steps: &mut Vec<Step<'a>>,
    node: &'a [u32],
    can_err: &impl Fn(usize) -> bool,
) {
    if let Some(last) = node.iter().rposition(|&lit| can_err((lit >> 1) as usize)) {
        if last == 0 {
            steps.push(Step::Atom((node[0] >> 1) as usize));
        } else {
            steps.push(Step::Node(node, last));
        }
    }
}

pub(crate) fn state_steps(l: &crate::liveness::LiveCode) -> (Vec<Step<'_>>, Vec<Step<'_>>) {
    let can_err = |k: usize| !l.state[k].1.is_empty();
    let mut init_preds: Vec<usize> = Vec::new();
    for &(_, k) in &l.inits {
        if can_err(k) && !init_preds.contains(&k) {
            init_preds.push(k);
        }
    }
    let push_expanded = |steps: &mut Vec<Step<'_>>, sol: &crate::liveness::Solution| {
        for &a in &sol.action {
            if a & 1 == 0 && can_err((a >> 1) as usize) {
                steps.push(Step::Atom((a >> 1) as usize));
            }
        }
        for &a in &sol.state {
            if can_err(a as usize) {
                steps.push(Step::Atom(a as usize));
            }
        }
    };
    let mut init_steps = Vec::new();
    // 1. LiveCheck.addInitState: initial tableau nodes in solution order
    for sol in &l.solutions {
        for node in &sol.nodes[..sol.init_nodes] {
            push_node(&mut init_steps, node, &can_err);
        }
    }
    // 2. PROPERTIES' initial predicates in cfg order
    for &k in &init_preds {
        init_steps.push(Step::Atom(k));
    }
    // 3. expansion-time checks for each solution in order, including non-initial tableau
    // nodes reached when this initial state is later expanded (stuttering or as successor)
    for sol in &l.solutions {
        push_expanded(&mut init_steps, sol);
        for node in &sol.nodes[sol.init_nodes..] {
            push_node(&mut init_steps, node, &can_err);
        }
    }
    let mut other_steps = Vec::new();
    // 1. LiveCheck.addNextState: all tableau nodes in solution order
    for sol in &l.solutions {
        for node in &sol.nodes {
            push_node(&mut other_steps, node, &can_err);
        }
    }
    // 2. expansion-time checks for each solution in order
    for sol in &l.solutions {
        push_expanded(&mut other_steps, sol);
    }

    (init_steps, other_steps)
}
pub(crate) fn step_order(l: &crate::liveness::LiveCode) -> (Vec<usize>, usize) {
    let mut order: Vec<usize> = Vec::new();
    for &(_, k) in &l.actions {
        if !order.contains(&k) {
            order.push(k);
        }
    }
    // the [][A]_v conjuncts' atoms come first
    let actions = order.len();
    // remaining step atoms follow TLC's solution order so each solution's first error wins
    for sol in &l.solutions {
        for &a in &sol.action {
            if a & 1 != 0 {
                let k = (a >> 1) as usize;
                if !order.contains(&k) {
                    order.push(k);
                }
            }
        }
    }
    for k in 0..l.step.len() {
        if !order.contains(&k) {
            order.push(k);
        }
    }

    (order, actions)
}

/// The `live` module: the liveness pass's atoms, fairness and tableaux. The host's liveness
/// pass reads all of it; the GPU's (host/src/fair.rs, kernels/src/lib.rs) evaluates the atoms
/// on the device, so they are inlined like the successor function
fn live(o: &mut String, l: &crate::liveness::LiveCode) {
    let strs = |xs: &[String]| {
        xs.iter()
            .map(|x| text::str_lit(x))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let nums = |xs: &[u32]| {
        xs.iter()
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    };
    writeln!(
        o,
        r#"
/// The liveness pass: atoms over states and steps, the SPECIFICATION's fairness and a tableau
/// per check; see gen/src/liveness.rs
pub mod live {{
    use super::*;

    /// Whether the cfg's PROPERTIES need the liveness pass
    pub const ON: bool = {on};
    /// State atoms, over one state
    pub const STATE_ATOMS: usize = {ns};
    /// Step atoms, over a step `s -> t`
    pub const STEP_ATOMS: usize = {np};
    /// Labels of the state atoms, then the step atoms
    pub const ATOM_NAMES: &[&str] = &[{names}];
"#,
        on = l.on(),
        ns = l.state.len(),
        np = l.step.len(),
        names = strs(&l.names),
    )
    .unwrap();

    // state atoms: TLC checks initial-state PROPERTY conjuncts in cfg order before any
    // temporal atom, so their atoms come first and in cfg order
    writeln!(
        o,
        "    /// Sets bit k of `out` when state atom k holds in `s`; returns 0, or 1 + the index of
    /// the first atom whose evaluation raised an error. Error-capable atoms are evaluated in
    /// TLC's order: initial tableau nodes (or all tableau nodes when `!init`) short-circuiting
    /// each node at its first false literal, then where `init` is set the PROPERTIES' initial
    /// predicates, then each solution's expansion-time atoms in solution order
    #[inline(always)]
    pub fn state(s: &State, init: bool, out: &mut [u64]) -> u32 {{"
    )
    .unwrap();
    let can_err = |k: usize| !l.state[k].1.is_empty();
    let any_err = (0..l.state.len()).any(can_err);
    // build the ordered schedule of steps for one branch (`init` or `!init`): either a
    // single error-capable atom or a tableau node with at least one error-capable literal
    let emit_branch = |o: &mut String, block: &Block, steps: &[Step<'_>], pad: &str| {
        let mut uses = vec![0usize; l.state.len()];
        for st in steps {
            match *st {
                Step::Atom(k) => uses[k] += 1,
                Step::Node(node, last) => {
                    for &lit in &node[..=last] {
                        let a = (lit >> 1) as usize;
                        if can_err(a) {
                            uses[a] += 1;
                        }
                    }
                }
            }
        }
        for (k, &n) in uses.iter().enumerate() {
            if n > 1 {
                writeln!(o, "{pad}let mut done_{k}: bool = false;").unwrap();
            }
        }
        let mut seen = vec![0usize; l.state.len()];
        let mut emit_atom = |o: &mut String, k: usize, apad: &str| {
            let (h, oks) = &l.state[k];
            let h = block.rename(h);
            let oks: Vec<String> = oks.iter().map(|(c, _)| block.rename(c)).collect();
            let idx = seen[k];
            seen[k] += 1;
            let guarded = uses[k] > 1 && idx > 0;
            let mark = uses[k] > 1 && idx + 1 < uses[k];
            let body = if guarded {
                writeln!(o, "{apad}if !done_{k} {{").unwrap();
                format!("{apad}    ")
            } else {
                apad.to_string()
            };
            writeln!(
                o,
                "{body}if !({}) {{\n{body}    return {};\n{body}}}",
                conj(&oks),
                k + 1
            )
            .unwrap();
            writeln!(
                o,
                "{body}if {h} {{\n{body}    out[{}] |= 1 << {};\n{body}}}",
                k / 64,
                k % 64
            )
            .unwrap();
            if mark {
                writeln!(o, "{body}done_{k} = true;").unwrap();
            }
            if guarded {
                writeln!(o, "{apad}}}").unwrap();
            }
        };
        for st in steps {
            match *st {
                Step::Atom(k) => emit_atom(o, k, pad),
                Step::Node(node, last) => {
                    writeln!(o, "{pad}{{\n{pad}    let mut ok: bool = true;").unwrap();
                    let inner = format!("{pad}    ");
                    let deeper = format!("{pad}        ");
                    for (j, &lit) in node[..=last].iter().enumerate() {
                        let a = (lit >> 1) as usize;
                        let pos = lit & 1;
                        if can_err(a) {
                            if j == 0 {
                                emit_atom(o, a, &inner);
                            } else {
                                writeln!(o, "{inner}if ok {{").unwrap();
                                emit_atom(o, a, &deeper);
                                writeln!(o, "{inner}}}").unwrap();
                            }
                        }
                        if j < last {
                            let test = format!("((out[{}] >> {}) & 1) == {pos}", a / 64, a % 64);
                            if j == 0 {
                                writeln!(o, "{inner}ok = {test};").unwrap();
                            } else {
                                writeln!(o, "{inner}if ok {{\n{deeper}ok = {test};\n{inner}}}")
                                    .unwrap();
                            }
                        }
                    }
                    writeln!(o, "{pad}}}").unwrap();
                }
            }
        }
    };
    if !any_err {
        let all: Vec<usize> = (0..l.state.len()).collect();
        state_atoms(o, l, &all, true);
    } else {
        // track which error-capable atoms are actually reached by any solution or initial predicate
        let mut used_err = vec![false; l.state.len()];
        for &(_, k) in &l.inits {
            if can_err(k) {
                used_err[k] = true;
            }
        }
        for sol in &l.solutions {
            for &a in &sol.action {
                if a & 1 == 0 && can_err((a >> 1) as usize) {
                    used_err[(a >> 1) as usize] = true;
                }
            }
            for &a in &sol.state {
                if can_err(a as usize) {
                    used_err[a as usize] = true;
                }
            }
            for node in &sol.nodes {
                for &lit in node {
                    if can_err((lit >> 1) as usize) {
                        used_err[(lit >> 1) as usize] = true;
                    }
                }
            }
        }
        let mut roots: Vec<&str> = Vec::new();
        for (k, (h, oks)) in l.state.iter().enumerate() {
            if oks.is_empty() || used_err[k] {
                roots.push(h);
                roots.extend(oks.iter().map(|(c, _)| c.as_str()));
            }
        }
        let mut block = Block::default();
        for st in needed(&l.state_stmts, &roots) {
            if let Some(st) = block.push(&st) {
                writeln!(o, "        {st}").unwrap();
            }
        }
        // atoms that cannot raise an error set their bits first so tableau short-circuiting
        // reads them directly from `out`
        for k in (0..l.state.len()).filter(|&k| !can_err(k)) {
            let (h, _) = &l.state[k];
            let h = block.rename(h);
            let only = if l.init_only.get(k).copied().unwrap_or(false) {
                "init && "
            } else {
                ""
            };
            writeln!(
                o,
                "        if {only}{h} {{\n            out[{}] |= 1 << {};\n        }}",
                k / 64,
                k % 64
            )
            .unwrap();
        }
        let (init_steps, other_steps) = state_steps(l);
        writeln!(o, "        if init {{").unwrap();
        emit_branch(o, &block, &init_steps, "            ");
        writeln!(o, "        }} else {{").unwrap();
        emit_branch(o, &block, &other_steps, "            ");
        writeln!(o, "        }}").unwrap();
        writeln!(o, "        0\n    }}\n").unwrap();
    }

    // the tableaux's atoms alone, which TLC tests on each successor under a VIEW
    writeln!(
        o,
        "    /// Sets bit k of `out` for each state atom k in [`TABLEAU_ATOMS`] that holds in `s`,
    /// evaluating no other atom; returns as `state` on a state that is not initial
    pub fn tableau(s: &State, out: &mut [u64]) -> u32 {{"
    )
    .unwrap();
    let tableau_can_err = l.tableau_atoms.iter().any(|&k| can_err(k));
    if !tableau_can_err {
        state_atoms(o, l, &l.tableau_atoms, false);
    } else {
        let in_tableau = |k: usize| l.tableau_atoms.contains(&k);
        let mut roots: Vec<&str> = Vec::new();
        for &k in &l.tableau_atoms {
            let (h, oks) = &l.state[k];
            roots.push(h);
            roots.extend(oks.iter().map(|(c, _)| c.as_str()));
        }
        let mut block = Block::default();
        for st in needed(&l.state_stmts, &roots) {
            if let Some(st) = block.push(&st) {
                writeln!(o, "        {st}").unwrap();
            }
        }
        for &k in &l.tableau_atoms {
            if !can_err(k) {
                let h = block.rename(&l.state[k].0);
                writeln!(
                    o,
                    "        if {h} {{\n            out[{}] |= 1 << {};\n        }}",
                    k / 64,
                    k % 64
                )
                .unwrap();
            }
        }
        let mut tab_steps = Vec::new();
        for sol in &l.solutions {
            for node in &sol.nodes {
                push_node(&mut tab_steps, node, &|k| in_tableau(k) && can_err(k));
            }
        }
        emit_branch(o, &block, &tab_steps, "        ");
        writeln!(o, "        0\n    }}\n").unwrap();
    }

    // the PROPERTIES' initial predicates alone, which TLC checks on an initial state again
    // when it computes Init a second time, after an error in that state's tableau
    writeln!(
        o,
        "    /// Sets bit k of `out` for the state atom k of each PROPERTY's initial predicate that
    /// holds in `s`, in [`INIT`]'s order, evaluating no other atom; returns 0, or 1 + the
    /// index of the first whose evaluation raised an error, past which none is evaluated
    pub fn init(s: &State, out: &mut [u64]) -> u32 {{"
    )
    .unwrap();
    let mut preds: Vec<usize> = Vec::new();
    for &(_, k) in &l.inits {
        if !preds.contains(&k) {
            preds.push(k);
        }
    }
    let mut roots: Vec<&str> = Vec::new();
    for &k in &preds {
        let (h, oks) = &l.state[k];
        roots.push(h);
        roots.extend(oks.iter().map(|(c, _)| c.as_str()));
    }
    let mut block = Block::default();
    for st in needed(&l.state_stmts, &roots) {
        if let Some(st) = block.push(&st) {
            writeln!(o, "        {st}").unwrap();
        }
    }
    for &k in &preds {
        let (h, oks) = &l.state[k];
        let h = block.rename(h);
        let oks: Vec<String> = oks.iter().map(|(c, _)| block.rename(c)).collect();
        if !oks.is_empty() {
            writeln!(
                o,
                "        if !({}) {{\n            return {};\n        }}",
                conj(&oks),
                k + 1
            )
            .unwrap();
        }
        writeln!(
            o,
            "        if {h} {{\n            out[{}] |= 1 << {};\n        }}",
            k / 64,
            k % 64
        )
        .unwrap();
    }
    writeln!(o, "        0\n    }}\n").unwrap();

    // step atoms, each staged on its own
    writeln!(
        o,
        "    /// Sets bit k of `out` when step atom k holds on the step `s -> t`; returns 0, or 1 +
    /// the index of the first atom whose evaluation raised an error. A PROPERTY's `[][A]_v`
    /// conjuncts are evaluated first, in order, where `real` is set, on a transition Next
    /// generated; remaining step atoms follow TLC's solution order
    #[inline(always)]
    pub fn step(s: &State, t: &State, real: bool, out: &mut [u64]) -> u32 {{"
    )
    .unwrap();
    // TLC checks [][A]_v conjuncts as it generates each transition, before any liveness
    // predicate, so their errors must come before any other atom's
    let (order, actions) = step_order(l);
    // the atoms evaluated on every step share one block; consecutive atoms evaluated only on
    // a real transition share one `if real` block that reads what is already in `shared`
    let mut shared = Block::default();
    let mut real_block: Option<Block> = None;
    for &k in &order {
        let (stmts, h, oks) = &l.step[k];
        let oks: Vec<String> = oks.iter().map(|(c, _)| c.to_string()).collect();
        let mut roots: Vec<&str> = vec![h];
        roots.extend(oks.iter().map(|c| c.as_str()));
        // TLC checks a PROPERTY's [][A]_v only on the transitions it generates
        let real_only = l.real_only.get(k).copied().unwrap_or(false);
        let (block, ind) = if real_only {
            if real_block.is_none() {
                writeln!(o, "        if real {{").unwrap();
                real_block = Some(shared.clone());
            }
            (real_block.as_mut().unwrap(), "            ")
        } else {
            if real_block.take().is_some() {
                writeln!(o, "        }}").unwrap();
            }
            (&mut shared, "        ")
        };
        for st in needed(stmts, &roots) {
            if let Some(st) = block.push(&st) {
                writeln!(o, "{ind}{st}").unwrap();
            }
        }
        let oks: Vec<String> = oks.iter().map(|c| block.rename(c)).collect();
        if !oks.is_empty() {
            writeln!(
                o,
                "{ind}if !({}) {{\n{ind}    return {};\n{ind}}}",
                conj(&oks),
                k + 1
            )
            .unwrap();
        }
        writeln!(
            o,
            "{ind}if {} {{\n{ind}    out[{}] |= 1 << {};\n{ind}}}",
            block.rename(h),
            k / 64,
            k % 64
        )
        .unwrap();
    }
    if real_block.take().is_some() {
        writeln!(o, "        }}").unwrap();
    }
    writeln!(o, "        0\n    }}\n").unwrap();

    // Emit consecutive fault checks sharing the same `FAULT_*` code as one branch so cold
    // fault paths stay compact and match the first failing check's code exactly
    let emit_fault_runs =
        |o: &mut String, ind: &str, block: &Block, oks: &[(crate::stage::Root, Kind)]| {
            let mut i = 0;
            while i < oks.len() {
                let code = fault_code(oks[i].1);
                let mut run = Vec::new();
                while i < oks.len() && fault_code(oks[i].1) == code {
                    run.push(block.rename(&oks[i].0));
                    i += 1;
                }
                writeln!(
                    o,
                    "{ind}if !({}) {{\n{ind}    return {code};\n{ind}}}",
                    conj(&run),
                )
                .unwrap();
            }
        };

    // step_fault: the [][A]_v conjuncts' checks again, told apart, on the cold path a run
    // takes once `step` reported one of them raised an error
    writeln!(
        o,
        "    /// The `FAULT_*` code of the first check that fails among the PROPERTY's `[][A]_v`
    /// conjuncts on the transition `s -> t`, in the order `step` evaluates them; 0 when none
    pub fn step_fault(s: &State, t: &State) -> u32 {{"
    )
    .unwrap();
    let mut fault_block = Block::default();
    for &k in &order[..actions] {
        let (stmts, _, oks) = &l.step[k];
        if oks.is_empty() {
            continue;
        }
        let roots: Vec<&str> = oks.iter().map(|(c, _)| c.as_str()).collect();
        for st in needed(stmts, &roots) {
            if let Some(st) = fault_block.push(&st) {
                writeln!(o, "        {st}").unwrap();
            }
        }
        emit_fault_runs(o, "        ", &fault_block, oks);
    }
    writeln!(o, "        0\n    }}\n").unwrap();

    // atom_fault: one atom's checks again, told apart, on the cold path a run takes once
    // `state` or `step` reported that atom raised an error, so a false Assert stops it as
    // TLC's Assert does rather than as its general error
    writeln!(
        o,
        "    /// The `FAULT_*` code of the first check that fails in atom `k` of [`ATOM_NAMES`], in
    /// the order the atom evaluates them: a state atom on `s`, or past [`STATE_ATOMS`] a step
    /// atom on the step `s -> t`; 0 when none does
    pub fn atom_fault(s: &State, t: &State, k: u32) -> u32 {{"
    )
    .unwrap();
    let fault_checks = |o: &mut String,
                        k: usize,
                        stmts: &[crate::stage::Stmt],
                        oks: &[(crate::stage::Root, Kind)]| {
        if oks.is_empty() {
            return;
        }
        let roots: Vec<&str> = oks.iter().map(|(c, _)| c.as_str()).collect();
        let mut block = Block::default();
        writeln!(o, "        if k == {k} {{").unwrap();
        for st in needed(stmts, &roots) {
            if let Some(st) = block.push(&st) {
                writeln!(o, "            {st}").unwrap();
            }
        }
        emit_fault_runs(o, "            ", &block, oks);
        writeln!(o, "        }}").unwrap();
    };
    for (k, (_, oks)) in l.state.iter().enumerate() {
        fault_checks(o, k, &l.state_stmts, oks);
    }
    for (k, (stmts, _, oks)) in l.step.iter().enumerate() {
        fault_checks(o, l.state.len() + k, stmts, oks);
    }
    writeln!(o, "        0\n    }}\n").unwrap();

    let fair: Vec<String> = l
        .fair
        .iter()
        .map(|f| format!("({}, {}, {})", f.strong, f.enabled, f.step))
        .collect();
    writeln!(o, "    /// The SPECIFICATION's fairness: (strong, ENABLED <<A>>_v state atom, <<A>>_v step atom)
    pub const FAIR: &[(bool, u32, u32)] = &[{}];", fair.join(", ")).unwrap();
    let tableau: Vec<String> = l.tableau_atoms.iter().map(usize::to_string).collect();
    writeln!(o, "    /// The state atoms the checks' tableaux read, which TLC tests on each successor as Next
    /// generates it rather than on the state its VIEW stands for
    pub const TABLEAU_ATOMS: &[u32] = &[{}];", tableau.join(", ")).unwrap();
    let pairs = |xs: &[(String, usize)]| {
        xs.iter()
            .map(|(n, k)| format!("({}, {k})", text::str_lit(n)))
            .collect::<Vec<_>>()
            .join(", ")
    };
    writeln!(
        o,
        "    /// Property conjuncts checked on the initial states: (property, state atom)
    pub const INIT: &[(&str, u32)] = &[{}];",
        pairs(&l.inits)
    )
    .unwrap();
    writeln!(
        o,
        "    /// `[][A]_v` property conjuncts checked on every step: (property, step atom)
    pub const ACTION: &[(&str, u32)] = &[{}];",
        pairs(&l.actions)
    )
    .unwrap();
    writeln!(
        o,
        "    /// TLC's liveness solutions, in order: `(check_action, check_state, init_nodes,
    /// tableau_nodes)`. Each `check_action` entry is `atom << 1 | step`, each `check_state`
    /// entry is a state atom, and the first `init_nodes` of `tableau_nodes` are initial, each
    /// node an ordered slice of state literals `atom << 1 | positive`
    pub const SOLUTIONS: &[(&[u32], &[u32], usize, &[&[u32]])] = &["
    )
    .unwrap();
    for sol in &l.solutions {
        let nodes: Vec<String> = sol
            .nodes
            .iter()
            .map(|n| format!("&[{}]", nums(n)))
            .collect();
        writeln!(
            o,
            "        (&[{}], &[{}], {}, &[{}]),",
            nums(&sol.action),
            nums(&sol.state),
            sol.init_nodes,
            nodes.join(", ")
        )
        .unwrap();
    }
    writeln!(o, "    ];").unwrap();
    // the kernels take no constant holding a string, so they read the atoms from here
    let atoms: Vec<u32> = l.actions.iter().map(|&(_, k)| k as u32).collect();
    writeln!(
        o,
        "    /// The step atoms of `ACTION`, in order
    pub const ACTION_ATOMS: [u32; {}] = [{}];",
        atoms.len(),
        nums(&atoms)
    )
    .unwrap();
    writeln!(o, "    /// One tableau per check: the property, its nodes as (initial, literals, successors) with
    /// a literal `atom << 2 | step << 1 | positive`, and its acceptance sets
    pub const CHECKS: &[(&str, &[(bool, &[u32], &[u32])], &[&[u32]])] = &[").unwrap();
    for (name, t) in &l.checks {
        let nodes: Vec<String> = t
            .nodes
            .iter()
            .map(|n| {
                let succ: Vec<u32> = n.succ.iter().map(|&x| x as u32).collect();
                format!("({}, &[{}], &[{}])", n.init, nums(&n.lits), nums(&succ))
            })
            .collect();
        let acc: Vec<String> = t
            .accept
            .iter()
            .map(|a| {
                let a: Vec<u32> = a.iter().map(|&x| x as u32).collect();
                format!("&[{}]", nums(&a))
            })
            .collect();
        writeln!(
            o,
            "        ({}, &[{}], &[{}]),",
            text::str_lit(name),
            nodes.join(", "),
            acc.join(", ")
        )
        .unwrap();
    }
    writeln!(o, "    ];").unwrap();
    let sinks: Vec<u32> = l
        .checks
        .iter()
        .map(|(_, t)| t.safety_sink.map_or(u32::MAX, |s| s as u32))
        .collect();
    if sinks.iter().any(|&s| s != u32::MAX) {
        writeln!(
            o,
            "    /// Per-check safety-temporal accepting sink node index (`u32::MAX` for none)
    pub const SAFETY_SINKS: &[u32] = &[{}];",
            nums(&sinks)
        )
        .unwrap();
    } else {
        writeln!(o, "    pub const SAFETY_SINKS: &[u32] = &[];").unwrap();
    }
    writeln!(o, "}}").unwrap();
}

/// The constants of the enum and set universes a decoder reads, each emitted once as a
/// `u<k>` function from index to value
#[derive(Default)]
struct Univs(Vec<Rc<Univ>>);

impl Univs {
    fn ix(&mut self, u: &Rc<Univ>) -> usize {
        match self.0.iter().position(|x| x.list == u.list) {
            Some(k) => k,
            None => {
                self.0.push(u.clone());
                self.0.len() - 1
            }
        }
    }
}

/// How deep `Visit::open` calls nest for constant `c`
fn cv_depth(c: &CV) -> usize {
    match c {
        CV::Tup(xs) | CV::Set(xs) => 1 + xs.iter().map(cv_depth).max().unwrap_or(0),
        CV::Rec(fs) => 1 + fs.iter().map(|(_, x)| cv_depth(x)).max().unwrap_or(0),
        CV::Fun(kv) => {
            1 + kv
                .iter()
                .map(|(k, x)| cv_depth(k).max(cv_depth(x)))
                .max()
                .unwrap_or(0)
        }
        CV::Sym(_) => listed(c).map_or(0, |xs| cv_depth(&CV::Set(xs))),
        _ => 0,
    }
}

/// A state holds at most this many members of a described set before it prints as its
/// description rather than listed
const LISTED_MAX: usize = 1 << 12;

/// The members of described set `c`, when it is finite and small enough to list
pub(crate) fn listed(c: &CV) -> Option<Vec<CV>> {
    c.elems().ok().filter(|xs| xs.len() <= LISTED_MAX)
}

/// Constant `c` as TLA+ text, with described sets written as TLA+ expressions
pub(crate) fn cv_tla(c: &CV) -> String {
    let join = |xs: &[CV], sep: &str| xs.iter().map(cv_tla).collect::<Vec<_>>().join(sep);
    let CV::Sym(sym) = c else {
        return match c {
            CV::Tup(xs) => format!("<<{}>>", join(xs, ", ")),
            CV::Set(xs) => format!("{{{}}}", join(xs, ", ")),
            CV::Rec(fs) if fs.iter().all(|(n, _)| is_name(n)) => {
                let fs: Vec<String> = fs
                    .iter()
                    .map(|(n, x)| format!("{n} |-> {}", cv_tla(x)))
                    .collect();
                format!("[{}]", fs.join(", "))
            }
            CV::Rec(_) | CV::Fun(_) => {
                let kv: Vec<String> = c
                    .graph()
                    .unwrap()
                    .iter()
                    .map(|(k, x)| format!("{} :> {}", cv_tla(k), cv_tla(x)))
                    .collect();
                format!("({})", kv.join(" @@ "))
            }
            _ => c.to_string(),
        };
    };
    match &**sym {
        Sym::Nat => "Nat".into(),
        Sym::Int => "Int".into(),
        Sym::Str => "STRING".into(),
        Sym::Seq(e) => format!("Seq({})", cv_tla(e)),
        Sym::FuncSet(d, r) => format!("[{} -> {}]", cv_tla(d), cv_tla(r)),
        Sym::Subset(b) => format!("SUBSET {}", cv_tla(b)),
        Sym::RecSet(fs) => {
            let fs: Vec<String> = fs
                .iter()
                .map(|(n, x)| format!("{n} : {}", cv_tla(x)))
                .collect();
            format!("[{}]", fs.join(", "))
        }
        Sym::Product(xs) => format!("({})", join(xs, " \\X ")),
        Sym::Cup(xs) => format!("({})", join(xs, " \\cup ")),
        Sym::Unlisted(x) => cv_tla(x),
        Sym::Diff(a, b) => format!("({} \\ {})", cv_tla(a), cv_tla(b)),
        Sym::Perms(b) => format!("Permutations({})", cv_tla(b)),
        Sym::Any => "Any".into(),
        Sym::Interval(lo, hi) => format!("{lo}..{hi}"),
    }
}

/// The `Visit` calls that rebuild constant `c`
/// The branches of a variant record's shapes that are plain values rather than field sets,
/// each visiting its value when the shape index `k{l}` names it, ahead of the record branch
fn var_atoms(shapes: &[CV], l: usize, o: &mut String) {
    for (i, sh) in shapes.iter().enumerate() {
        if crate::ty::is_atom_shape(sh) {
            write!(o, "if k{l} == {i} {{ ").unwrap();
            cv_calls(sh, o);
            o.push_str("} else ");
        }
    }
}

fn cv_calls(c: &CV, o: &mut String) {
    match c {
        CV::Bool(b) => write!(o, "v.boolean({b}); ").unwrap(),
        CV::Int(i) => write!(o, "v.int({i}); ").unwrap(),
        CV::Str(s) => write!(o, "v.string({}); ", text::str_lit(s)).unwrap(),
        CV::Model(s) => write!(o, "v.model_value({}); ", text::str_lit(s)).unwrap(),
        CV::Tup(xs) | CV::Set(xs) => {
            let k = if matches!(c, CV::Tup(_)) {
                "Seq"
            } else {
                "Set"
            };
            write!(o, "v.open(Kind::{k}); ").unwrap();
            xs.iter().for_each(|x| cv_calls(x, o));
            o.push_str("v.close(); ");
        }
        // a record holds any function on strings, which TLC prints as pairs when a string
        // is no name
        CV::Rec(_) | CV::Fun(_) => {
            let kv = c.graph().unwrap();
            let keys: Vec<&CV> = kv.iter().map(|(k, _)| k).collect();
            let shape = Shape::of(&keys);
            write!(o, "v.open(Kind::{}); ", shape.kind()).unwrap();
            for (k, x) in &kv {
                shape.key(k, o);
                cv_calls(x, o);
            }
            o.push_str("v.close(); ");
        }
        // a state can hold a described set, such as SUBSET {a}; TLC lists its members
        CV::Sym(_) => match listed(c) {
            Some(xs) => cv_calls(&CV::Set(xs), o),
            None => write!(o, "v.model_value({}); ", text::str_lit(&cv_tla(c))).unwrap(),
        },
    }
}

/// How a function prints, as TLC prints it: one on 1..n, or on nothing, as a sequence, one
/// on strings as a record, any other as `k :> v` pairs
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Shape {
    Seq,
    Rec,
    Fun,
}

impl Shape {
    pub(crate) fn of(keys: &[&CV]) -> Shape {
        if keys
            .iter()
            .enumerate()
            .all(|(i, k)| **k == CV::Int(i as i64 + 1))
        {
            Shape::Seq
        } else if keys.iter().all(|k| is_field(k)) {
            Shape::Rec
        } else {
            Shape::Fun
        }
    }

    fn kind(self) -> &'static str {
        match self {
            Shape::Seq => "Seq",
            Shape::Rec => "Rec",
            Shape::Fun => "Fun",
        }
    }

    /// The calls that name key `k` before its value; returns how deep they nest
    fn key(self, k: &CV, o: &mut String) -> usize {
        match (self, k) {
            (Shape::Seq, _) => 0,
            (Shape::Rec, CV::Str(n)) => {
                write!(o, "v.field({}); ", text::str_lit(n)).unwrap();
                0
            }
            _ => {
                cv_calls(k, o);
                cv_depth(k)
            }
        }
    }
}

/// Whether TLC prints a function whose domain holds `k` as a record, when every key is one
pub(crate) fn is_field(k: &CV) -> bool {
    matches!(k, CV::Str(n) if is_name(n))
}

/// Whether TLC prints a function with string `n` in its domain as a record field
/// (FcnRcdValue.isName): letters, digits and underscores with a letter, and no WF_ or SF_
fn is_name(n: &str) -> bool {
    n.chars().all(|c| c == '_' || c.is_alphanumeric())
        && n.chars().any(char::is_alphabetic)
        && (n.len() < 4 || !(n.starts_with("WF_") || n.starts_with("SF_")))
}

/// A record's fields or a function's domain, as keys
pub(crate) fn keys_of(t: &Ty) -> Vec<(CV, &Ty)> {
    match t {
        Ty::Rec(fs) => fs.iter().map(|(n, t)| (CV::Str(n.clone()), t)).collect(),
        Ty::Fun(kv) => kv.iter().map(|(k, t)| (k.clone(), t)).collect(),
        _ => Vec::new(),
    }
}

/// Decodes a value of type `t` from `raw`, a u64 holding exactly `t.width()` bits; returns
/// how deep its `open` calls nest. `l` keeps the locals of nested values apart
fn ty_calls(t: &Ty, raw: &str, l: usize, us: &mut Univs, o: &mut String) -> usize {
    let mask = |w: u32| crate::stage::mask(w);
    match t {
        // the arena knows the value's shape; `dyn_visit` walks it
        Ty::Dyn => {
            write!(o, "dyn_visit(({raw}) as u32, v); ").unwrap();
            DYN_DEPTH
        }
        Ty::Int { lo, .. } => {
            write!(o, "v.int(({raw}) as i64 + {}); ", lo.unwrap_or(0)).unwrap();
            0
        }
        Ty::Bool => {
            write!(o, "v.boolean(({raw}) != 0); ").unwrap();
            0
        }
        Ty::Enum(u) => {
            write!(o, "u{}({raw}, v); ", us.ix(u)).unwrap();
            u.list.iter().map(cv_depth).max().unwrap_or(0)
        }
        Ty::Set(u) => {
            let k = us.ix(u);
            write!(
                o,
                "{{ let b{l}: u64 = {raw}; v.open(Kind::Set); let mut i{l} = 0u64; while i{l} < {} {{ if (b{l} >> i{l}) & 1 != 0 {{ u{k}(i{l}, v); }} i{l} += 1; }} v.close(); }} ",
                u.len()
            )
            .unwrap();
            1 + u.list.iter().map(cv_depth).max().unwrap_or(0)
        }
        // a sparse set spans several leaves, so it is decoded by `lay_calls`, never here
        Ty::Sparse { .. } => {
            o.push_str("v.model_value(\"?\"); ");
            0
        }
        Ty::Seq { elem, cap, .. } => {
            let cap = cap.unwrap_or(0);
            let lw = crate::ty::clog2(cap as u128 + 1);
            let ew = elem.width().unwrap_or(0);
            let w = crate::stage::Word::of(t);
            let e = w.field_dyn(&format!("r{l}"), &format!("({lw} + {ew} * i{l})"), ew);
            let n = w.low(&format!("r{l}"), lw);
            write!(
                o,
                "{{ let r{l}: {} = {raw}; let n{l} = ({n}).min({cap}) as u32; v.open(Kind::Seq); let mut i{l} = 0u32; while i{l} < n{l} {{ let e{l}: u64 = {e}; ",
                w.ty(),
            )
            .unwrap();
            let d = ty_calls(elem, &format!("e{l}"), l + 1, us, o);
            write!(o, "i{l} += 1; }} v.close(); }} ").unwrap();
            1 + d
        }
        // the shape index in the low bits says which fields the record has
        Ty::Var { shapes, fields } => {
            let sw = crate::ty::clog2(shapes.len() as u128);
            write!(
                o,
                "{{ let r{l}: u64 = {raw}; let k{l} = r{l} & {:#x}; ",
                mask(sw)
            )
            .unwrap();
            var_atoms(&shapes.list, l, o);
            o.push_str("{ v.open(Kind::Rec); ");
            let mut off = sw;
            let mut d = 0;
            for (n, ft) in fields {
                let has: Vec<String> = shapes
                    .list
                    .iter()
                    .enumerate()
                    .filter(|(_, sh)| {
                        CV::Str(n.clone())
                            .member(sh, &TlcOrder::default())
                            .unwrap_or(false)
                    })
                    .map(|(i, _)| i.to_string())
                    .collect();
                let fw = ft.width().unwrap_or(0);
                let sub = if fw == 0 {
                    "0u64".to_string()
                } else {
                    format!("((r{l} >> {off}) & {:#x})", mask(fw))
                };
                write!(
                    o,
                    "if matches!(k{l}, {}) {{ v.field({n:?}); ",
                    has.join(" | ")
                )
                .unwrap();
                d = d.max(ty_calls(ft, &sub, l + 1, us, o));
                o.push_str("} ");
                off += fw;
            }
            o.push_str("v.close(); } } ");
            1 + d
        }
        Ty::Map { keys, val } => {
            let n = keys.len() as u32;
            let vw = val.width().unwrap_or(0);
            write!(
                o,
                "{{ let r{l}: u64 = {raw}; let d{l}: [u64; 1] = [r{l} & {:#x}]; ",
                mask(n)
            )
            .unwrap();
            let vals: Vec<String> = (0..n)
                .map(|i| {
                    if vw == 0 {
                        "0u64".to_string()
                    } else {
                        format!("((r{l} >> {}) & {:#x})", n + vw * i, mask(vw))
                    }
                })
                .collect();
            let d = map_calls(keys, val, &vals, 1, l, us, o);
            o.push_str("} ");
            d
        }
        Ty::Rec(_) | Ty::Fun(_) => {
            let kids = keys_of(t);
            let shape = Shape::of(&kids.iter().map(|k| &k.0).collect::<Vec<_>>());
            write!(
                o,
                "{{ let r{l}: u64 = {raw}; v.open(Kind::{}); ",
                shape.kind()
            )
            .unwrap();
            let mut off = 0;
            let mut d = 0;
            for (k, ft) in kids {
                d = d.max(shape.key(&k, o));
                let fw = ft.width().unwrap_or(0);
                let sub = if fw == 0 {
                    "0u64".to_string()
                } else {
                    format!("((r{l} >> {off}) & {:#x})", mask(fw))
                };
                d = d.max(ty_calls(ft, &sub, l + 1, us, o));
                off += fw;
            }
            o.push_str("v.close(); } ");
            1 + d
        }
    }
}

/// Decodes a map whose `words` domain words are in local `d{l}` and whose values `vals` gives, per key:
/// as a sequence when the domain is 1..n, as TLC prints such a function, else as a record or
/// `k :> v` pairs by its keys. Returns how deep its `open` calls nest
fn map_calls(
    keys: &crate::cv::Univ,
    val: &Ty,
    vals: &[String],
    words: usize,
    l: usize,
    us: &mut Univs,
    o: &mut String,
) -> usize {
    // the universe positions of keys 1, 2, ..., as far as it holds them
    let mut pre = Vec::new();
    while let Some(&i) = keys.idx.get(&CV::Int(pre.len() as i64 + 1)) {
        pre.push(i);
    }
    let bit = |i: usize| format!("(d{l}[{}] >> {}) & 1 != 0", i / 64, i % 64);
    let list = |xs: &[usize]| {
        xs.iter()
            .map(|i| format!("{i}usize"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    write!(
        o,
        "let n{l}: usize = ({}) as usize; let pre{l}: [usize; {}] = [{}]; let mut q{l} = n{l} <= {}; let mut i{l} = 0usize; while q{l} && i{l} < n{l} {{ let p{l} = pre{l}[i{l}]; q{l} = (d{l}[p{l} / 64] >> (p{l} % 64)) & 1 != 0; i{l} += 1; }} if q{l} {{ v.open(Kind::Seq); ",
        // unrolled, as the lowering for the JIT takes no iterator chains
        (0..words)
            .map(|w| format!("d{l}[{w}].count_ones()"))
            .collect::<Vec<_>>()
            .join(" + "),
        pre.len(),
        list(&pre),
        pre.len()
    )
    .unwrap();
    let mut d = 0;
    for &i in &pre {
        write!(o, "if {} {{ ", bit(i)).unwrap();
        d = d.max(ty_calls(val, &vals[i], l + 1, us, o));
        o.push_str("} ");
    }
    o.push_str("v.close(); } else { ");
    // a record when every key in the domain is a name, as TLC prints a function
    let (named, odd): (Vec<usize>, Vec<usize>) =
        (0..keys.len()).partition(|&i| is_field(&keys.list[i]));
    let all: Vec<usize> = (0..keys.len()).collect();
    let mut pairs = |shape: Shape, ix: &[usize], o: &mut String| {
        write!(o, "v.open(Kind::{}); ", shape.kind()).unwrap();
        for &i in ix {
            write!(o, "if {} {{ ", bit(i)).unwrap();
            d = d.max(shape.key(&keys.list[i], o));
            d = d.max(ty_calls(val, &vals[i], l + 1, us, o));
            o.push_str("} ");
        }
        o.push_str("v.close(); ");
    };
    if odd.is_empty() {
        pairs(Shape::Rec, &named, o);
    } else if named.is_empty() {
        pairs(Shape::Fun, &all, o);
    } else {
        let any: Vec<String> = odd.iter().map(|&i| format!("({})", bit(i))).collect();
        write!(o, "if !({}) {{ ", any.join(" || ")).unwrap();
        pairs(Shape::Rec, &named, o);
        o.push_str("} else { ");
        pairs(Shape::Fun, &all, o);
        o.push_str("} ");
    }
    o.push_str("} ");
    1 + d
}

/// Decodes the part of the state `lay` places; returns how deep its `open` calls nest
fn lay_calls(lay: &Lay, l: usize, us: &mut Univs, o: &mut String) -> usize {
    let mask = |w: u32| crate::stage::mask(w);
    let leaf = |p: &Pos| {
        if p.width == 0 {
            "0u64".to_string()
        } else {
            format!("((s[{}] >> {}) & {:#x})", p.w, p.off, mask(p.width))
        }
    };
    match lay {
        Lay::Leaf(p, t) => ty_calls(t, &leaf(p), l, us, o),
        Lay::Wide(ps, t) => {
            // every part but the last fills its word
            let words: Vec<String> = ps.iter().map(leaf).collect();
            let raw = match words.as_slice() {
                [lo, hi] => format!("(({lo} as u128) | ({hi} as u128) << 64)"),
                _ => format!("[{}]", words.join(", ")),
            };
            ty_calls(t, &raw, l, us, o)
        }
        Lay::Map {
            keys,
            dom,
            vals,
            val,
        } => {
            let words: Vec<String> = dom.iter().map(leaf).collect();
            write!(
                o,
                "{{ let d{l}: [u64; {}] = [{}]; ",
                words.len(),
                words.join(", ")
            )
            .unwrap();
            let vals: Vec<String> = vals.iter().map(leaf).collect();
            let d = map_calls(keys, val, &vals, words.len(), l, us, o);
            o.push_str("} ");
            d
        }
        Lay::Set(u, ps) => {
            let k = us.ix(u);
            o.push_str("v.open(Kind::Set); ");
            for (c, p) in ps.iter().enumerate() {
                write!(
                    o,
                    "{{ let b{l}: u64 = {}; let mut i{l} = 0u64; while i{l} < {} {{ if (b{l} >> i{l}) & 1 != 0 {{ u{k}({} + i{l}, v); }} i{l} += 1; }} }} ",
                    leaf(p),
                    p.width,
                    64 * c
                )
                .unwrap();
            }
            o.push_str("v.close(); ");
            1 + u.list.iter().map(cv_depth).max().unwrap_or(0)
        }
        // the first `count` slots hold the members' order keys, in value order
        Lay::Sparse(t, n, ps) => {
            let Ty::Sparse { elem, .. } = &**t else {
                unreachable!()
            };
            write!(o, "v.open(Kind::Set); let n{l}: u64 = {}; ", leaf(n)).unwrap();
            let code = <crate::stage::Gen>::code_expr(elem, &format!("k{l}"))
                .expect("a sparse set's members have an order-preserving packing");
            let mut d = 0;
            for (i, p) in ps.iter().enumerate() {
                write!(
                    o,
                    "if n{l} > {i} {{ let k{l}: u64 = {}; let c{l}: u64 = {code}; ",
                    leaf(p)
                )
                .unwrap();
                d = d.max(ty_calls(elem, &format!("c{l}"), l + 1, us, o));
                o.push_str("} ");
            }
            o.push_str("v.close(); ");
            1 + d
        }
        Lay::Rec(_) | Lay::Fun(_) => {
            let kids: Vec<(CV, &Lay)> = match lay {
                Lay::Rec(fs) => fs.iter().map(|(n, x)| (CV::Str(n.clone()), x)).collect(),
                Lay::Fun(kv) => kv.iter().map(|(k, x)| (k.clone(), x)).collect(),
                _ => unreachable!(),
            };
            let shape = Shape::of(&kids.iter().map(|k| &k.0).collect::<Vec<_>>());
            write!(o, "v.open(Kind::{}); ", shape.kind()).unwrap();
            let mut d = 0;
            for (k, x) in kids {
                d = d.max(shape.key(&k, o));
                d = d.max(lay_calls(x, l, us, o));
            }
            o.push_str("v.close(); ");
            1 + d
        }
    }
}

/// How deep a trace prints values held as interned handles, whose nesting no type bounds
const DYN_DEPTH: usize = 256;

/// Decodes `v`, a value as an action stages it rather than as the layout packs it; returns
/// how deep its `open` calls nest. A set described by runtime parts has no members to list
fn v_calls(v: &V, l: usize, us: &mut Univs, o: &mut String) -> usize {
    match v {
        V::C(c) => {
            cv_calls(c, o);
            cv_depth(c)
        }
        V::I(e) => {
            write!(o, "v.int({e}); ").unwrap();
            0
        }
        V::B(e) => {
            write!(o, "v.boolean({e}); ").unwrap();
            0
        }
        V::E(u, code) => {
            write!(o, "u{}({code}, v); ", us.ix(u)).unwrap();
            u.list.iter().map(cv_depth).max().unwrap_or(0)
        }
        V::Seq(t, c, _) => ty_calls(t, c, l, us, o),
        V::Set(u, ws) => {
            let k = us.ix(u);
            o.push_str("v.open(Kind::Set); ");
            for (c, (code, _)) in ws.iter().enumerate() {
                let n = u.len().saturating_sub(64 * c).min(64);
                write!(
                    o,
                    "{{ let b{l}: u64 = {code}; let mut i{l} = 0u64; while i{l} < {n} {{ if (b{l} >> i{l}) & 1 != 0 {{ u{k}({} + i{l}, v); }} i{l} += 1; }} }} ",
                    64 * c
                )
                .unwrap();
            }
            o.push_str("v.close(); ");
            1 + u.list.iter().map(cv_depth).max().unwrap_or(0)
        }
        V::Rec(fs) => {
            o.push_str("v.open(Kind::Rec); ");
            let mut d = 0;
            for (n, x) in fs {
                write!(o, "v.field({}); ", text::str_lit(n)).unwrap();
                d = d.max(v_calls(x, l + 1, us, o));
            }
            o.push_str("v.close(); ");
            1 + d
        }
        V::Fun(kv) => {
            let keys: Vec<&CV> = kv.iter().map(|(k, _)| k).collect();
            let shape = Shape::of(&keys);
            write!(o, "v.open(Kind::{}); ", shape.kind()).unwrap();
            let mut d = 0;
            for (k, x) in kv {
                d = d.max(shape.key(k, o));
                d = d.max(v_calls(x, l + 1, us, o));
            }
            o.push_str("v.close(); ");
            1 + d
        }
        V::Tup(xs) => {
            o.push_str("v.open(Kind::Seq); ");
            let mut d = 0;
            for x in xs {
                d = d.max(v_calls(x, l + 1, us, o));
            }
            o.push_str("v.close(); ");
            1 + d
        }
        // the field-set index says which fields the record has, as in a packed `Ty::Var`
        V::Var(u, code, fs) => {
            write!(o, "{{ let k{l}: u64 = {code}; ").unwrap();
            var_atoms(&u.list, l, o);
            o.push_str("{ v.open(Kind::Rec); ");
            let mut d = 0;
            for (n, x) in fs {
                let has: Vec<String> = u
                    .list
                    .iter()
                    .enumerate()
                    .filter(|(_, sh)| {
                        CV::Str(n.clone())
                            .member(sh, &TlcOrder::default())
                            .unwrap_or(false)
                    })
                    .map(|(i, _)| i.to_string())
                    .collect();
                if has.is_empty() {
                    continue;
                }
                write!(
                    o,
                    "if matches!(k{l}, {}) {{ v.field({}); ",
                    has.join(" | "),
                    text::str_lit(n)
                )
                .unwrap();
                d = d.max(v_calls(x, l + 1, us, o));
                o.push_str("} ");
            }
            o.push_str("v.close(); } } ");
            1 + d
        }
        // the arena knows the value's shape; `dyn_visit` walks it
        V::H(h) => {
            write!(o, "dyn_visit({h}, v); ").unwrap();
            DYN_DEPTH
        }
        V::Elems(_) | V::X(_) => unreachable!("show places every runtime set in a universe"),
        V::Sparse(..) | V::RtFun(..) | V::Map { .. } => {
            unreachable!("show refuses sparse sets and functions over runtime domains")
        }
    }
}

/// The host-only `trace` module: state decoding into TLA+ values and successors tagged
/// with the slot that built them, for counterexample traces
fn trace_module(m: &Model, families: bool) -> String {
    let mut us = Univs::default();
    let mut depth = 1;
    let mut arms = String::new();
    for (i, (_, lay)) in m.layout.vars.iter().enumerate() {
        let mut calls = String::new();
        depth = depth.max(lay_calls(lay, 0, &mut us, &mut calls));
        writeln!(arms, "            {i} => {{ {calls}}}").unwrap();
    }
    // a pruned successor decodes from the values its slot staged, which need not fit the layout
    let mut pruned_arms = String::new();
    for (k, sl) in m.slots.iter().enumerate() {
        let Some(p) = &sl.shown else {
            continue;
        };
        let mut vars = Vec::new();
        for (n, _) in &m.layout.vars {
            let mut calls = String::new();
            let x = p
                .vars
                .get(n)
                .expect("a built successor assigns every variable");
            // a value the trace cannot print visits nothing, which the host reports as such
            if let Ok(x) = x {
                depth = depth.max(v_calls(&x.value, 0, &mut us, &mut calls));
            }
            vars.push(calls);
        }
        let mut roots = Vec::new();
        for v in p.vars.values().flatten() {
            crate::stage::v_temps(&v.value, &mut roots);
        }
        writeln!(pruned_arms, "            {k} => {{").unwrap();
        for ix in needed_ix(&p.stmts, roots) {
            let st = &p.stmts[ix];
            writeln!(pruned_arms, "                {st}").unwrap();
        }
        writeln!(pruned_arms, "                match i {{").unwrap();
        for (i, calls) in vars.iter().enumerate() {
            writeln!(pruned_arms, "                    {i} => {{ {calls}}}").unwrap();
        }
        writeln!(
            pruned_arms,
            "                    _ => {{}}\n                }}\n            }}"
        )
        .unwrap();
    }
    let mut init_arms = String::new();
    for (j, p) in m.init_pruned.iter().enumerate() {
        for (i, c) in p.vals.iter().enumerate() {
            let mut calls = String::new();
            cv_calls(c, &mut calls);
            depth = depth.max(cv_depth(c));
            writeln!(init_arms, "            ({j}, {i}) => {{ {calls}}}").unwrap();
        }
    }
    let mut univs = String::new();
    for (k, u) in us.0.iter().enumerate() {
        writeln!(
            univs,
            "    fn u{k}<V: Visit>(i: u64, v: &mut V) {{\n        match i {{"
        )
        .unwrap();
        for (i, c) in u.list.iter().enumerate() {
            let mut calls = String::new();
            cv_calls(c, &mut calls);
            writeln!(univs, "            {i} => {{ {calls}}}").unwrap();
        }
        // a code past the universe is no value the encoding writes
        writeln!(
            univs,
            "            _ => v.model_value(\"?\"),\n        }}\n    }}\n"
        )
        .unwrap();
    }
    // the body run on each enabled slot `k`, running the statement `call` when the slot's
    // result `r` meets `cond`
    let slot_body = |cond: &str, call: &str| {
        if families {
            format!(
                "let mut it = [0u64; super::FAM];\n                loop {{\n                    let mut t = *s;\n                    let r = super::build(s, &mut t, k, &mut it);\n                    if {cond} {{\n                        {call}\n                    }}\n                    if super::cursor_done(&it) {{\n                        break;\n                    }}\n                }}"
            )
        } else {
            format!(
                "let mut t = *s;\n                let r = super::build(s, &mut t, k);\n                if {cond} {{\n                    {call}\n                }}"
            )
        }
    };
    let (mask, shift) = warpspec_abi::trace_recovery::TraceSlots::PACKING;
    let pruned_build = if families {
        format!(
            "let mut it = [0u64; super::FAM];\n                loop {{\n                    let from = it;\n                    let mut t = *s;\n                    let r = super::build(s, &mut t, k, &mut it);\n                    let code = if r & {mask} == super::CONSTRAINED {{ super::pruned(s, k, &from) }} else {{ 0 }};\n                    if code != 0 {{\n                        f(k, code, &from);\n                    }}\n                    if super::cursor_done(&it) {{\n                        break;\n                    }}\n                }}"
        )
    } else {
        format!(
            "let mut t = *s;\n                let r = super::build(s, &mut t, k);\n                let code = if r & {mask} == super::CONSTRAINED {{ super::pruned(s, k, &[]) }} else {{ 0 }};\n                if code != 0 {{\n                    f(k, code, &[]);\n                }}"
        )
    };
    // once per copy, as `successors` emits them, so each copy keeps the slot that built it;
    // a count past MULT_MAX, packed as 0, emits one
    let build = slot_body(
        &format!("r & {mask} == super::BUILT"),
        &format!("for _ in 0..(r >> {shift}).max(1) {{ f(k, &t); }}"),
    );
    // the fault of the copy that overflowed, from the cursor `build` started at, and the
    // overflow site its failed check left in t[0]; a count past MULT_MAX, packed as 0,
    // overflows too, though no check of the slot's fails, so it names FORK_SITE; with `cuts`,
    // a pruned copy whose sequence its slot cut short too, where the walk meets it
    let overflow = if families {
        format!(
            "let mut it = [0u64; super::FAM];\n                loop {{\n                    let from = it;\n                    let mut t = *s;\n                    let r = super::build(s, &mut t, k, &mut it);\n                    if r & {mask} == super::OVERFLOW {{\n                        let site = t[0];\n                        let mut at = from;\n                        let mut t = *s;\n                        f(k, super::fault(s, &mut t, k, &mut at), site, &from);\n                    }} else if r & {mask} != super::DISABLED && r >> {shift} == 0 {{\n                        f(k, super::FAULT_OVERFLOW, super::FORK_SITE, &from);\n                    }} else if cuts && r & {mask} == super::CONSTRAINED && super::pruned(s, k, &from) == super::PRUNED_TRUNCATED {{\n                        f(k, super::FAULT_OVERFLOW, super::TRUNCATED_SITE, &from);\n                    }}\n                    if super::cursor_done(&it) {{\n                        break;\n                    }}\n                }}"
        )
    } else {
        format!(
            "let mut t = *s;\n                let r = super::build(s, &mut t, k);\n                if r & {mask} == super::OVERFLOW {{\n                    let site = t[0];\n                    let mut t = *s;\n                    f(k, super::fault(s, &mut t, k), site, &[]);\n                }} else if r & {mask} != super::DISABLED && r >> {shift} == 0 {{\n                    f(k, super::FAULT_OVERFLOW, super::FORK_SITE, &[]);\n                }} else if cuts && r & {mask} == super::CONSTRAINED && super::pruned(s, k, &[]) == super::PRUNED_TRUNCATED {{\n                    f(k, super::FAULT_OVERFLOW, super::TRUNCATED_SITE, &[]);\n                }}"
        )
    };
    // a model that runs TLC's runtime operators builds every slot in order, as its
    // `successors` does, so a slot's guard reads the registers the slots before it wrote
    let (mask, past) = if m.rt.is_some() {
        (
            "let m = [0xffff_ffff_ffff_ffffu64; MASK_WORDS];",
            "if k >= super::SLOTS as u32 {\n                    break;\n                }\n                ",
        )
    } else {
        ("let m = super::enabled(s);", "")
    };
    let build = format!("{past}{build}");
    let overflow = format!("{past}{overflow}");
    let pruned_build = format!("{past}{pruned_build}");
    // one pass, as the arms and universes quote spec strings that may spell a placeholder
    // the decoders above have registered every helper they call; each group is imported
    // whole, though the decoders call only some of it
    let mut names = crate::stage::word_helper_names();
    if m.rt.is_some() {
        names.push("rt".into());
    }
    let helpers = if names.is_empty() {
        String::new()
    } else {
        format!(
            "\n    #[allow(unused_imports)]\n    use super::{{{}}};",
            names.join(", ")
        )
    };
    text::fill(
        TRACE_MODULE,
        &[
            ("@DEPTH@", &depth.to_string()),
            ("@DYN@", if m.layout.uses_arena() { DYN_VISIT } else { "" }),
            (
                "@ARENA_USE@",
                if m.layout.uses_arena() { ARENA_USE } else { "" },
            ),
            ("@ARMS@", arms.trim_end()),
            ("@UNIVS@", univs.trim_end()),
            ("@MASK@", mask),
            ("@BUILD@", &build),
            ("@OVERFLOW@", &overflow),
            ("@PRUNED_BUILD@", &pruned_build),
            ("@PRUNED_ARMS@", pruned_arms.trim_end()),
            ("@INIT_ARMS@", init_arms.trim_end()),
            ("@HELPERS@", &helpers),
        ],
    )
}

/// The arena the trace module's decoders of pruned states call, as the model's own code does
const ARENA_USE: &str = r#"    #[allow(unused_imports)]
    use super::arena;
    #[allow(unused_imports)]
    use ::warpspec_intern::gm;
"#;

/// The trace module's decoder for a value held as an interned handle, walking the arena
const DYN_VISIT: &str = r#"
    /// Decodes the interned value `x` names
    fn dyn_visit<V: Visit>(x: u32, v: &mut V) {
        use ::warpspec_intern::{gm, ArenaVal};
        let a = super::arena();
        match gm::get(a, x) {
            ArenaVal::Bool(b) => v.boolean(*b),
            ArenaVal::Int(i) => v.int(*i as i64),
            ArenaVal::Str(s) => v.string(gm::str_of(a, *s)),
            ArenaVal::Model(m) => v.model_value(gm::model_name(a, *m)),
            ArenaVal::Set(xs) => {
                v.open(Kind::Set);
                for x in xs.iter() {
                    dyn_visit(x.raw(), v);
                }
                v.close();
            }
            ArenaVal::Seq(xs) => {
                v.open(Kind::Seq);
                for x in xs.iter() {
                    dyn_visit(x.raw(), v);
                }
                v.close();
            }
            ArenaVal::Record(fs) => {
                v.open(Kind::Rec);
                for (n, x) in fs.iter() {
                    v.field(gm::str_of(a, *n));
                    dyn_visit(x.raw(), v);
                }
                v.close();
            }
            ArenaVal::Func(kv) => {
                v.open(Kind::Fun);
                for (k, x) in kv.iter() {
                    dyn_visit(k.raw(), v);
                    dyn_visit(x.raw(), v);
                }
                v.close();
            }
        }
    }
"#;

/// The `trace` module's fixed part; `trace_module` fills in the model's decoders
const TRACE_MODULE: &str = r#"
/// State decoding and slot-tagged successors for counterexample traces, compiled for the
/// host only so the device code is unchanged
#[cfg(not(target_arch = "nvptx64"))]
pub mod trace {
    use super::{State, MASK_WORDS};@HELPERS@
    use core::fmt::{self, Write};
@ARENA_USE@
    /// How deep values nest in this model's states
    pub const DEPTH: usize = @DEPTH@;

    /// The kind of a compound TLA+ value
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Kind {
        Set,
        Seq,
        Rec,
        Fun,
    }

    /// Receives a decoded TLA+ value, depth first
    pub trait Visit {
        fn int(&mut self, v: i64);
        fn boolean(&mut self, v: bool);
        fn string(&mut self, s: &'static str);
        fn model_value(&mut self, name: &'static str);
        /// Starts a compound value; a function's members follow as key, then value
        fn open(&mut self, k: Kind);
        /// Names the record field whose value follows
        fn field(&mut self, name: &'static str);
        /// Ends the innermost compound value
        fn close(&mut self);
    }

    /// Decodes variable `i` (an index into `VAR_NAMES`) of `s`
    pub fn var<V: Visit>(s: &State, i: usize, v: &mut V) {
        match i {
@ARMS@
            _ => {}
        }
    }

@UNIVS@
@DYN@
    /// Writes a decoded value as TLA+ text, the way TLC prints it
    pub struct Text<'a, W: Write> {
        w: &'a mut W,
        stack: [(Kind, u32); DEPTH],
        top: usize,
        res: fmt::Result,
    }

    impl<'a, W: Write> Text<'a, W> {
        pub fn new(w: &'a mut W) -> Self {
            Text { w, stack: [(Kind::Set, 0); DEPTH], top: 0, res: Ok(()) }
        }

        /// The first write error, if any
        pub fn finish(self) -> fmt::Result {
            self.res
        }

        fn put(&mut self, s: &str) {
            if self.res.is_ok() {
                self.res = self.w.write_str(s);
            }
        }

        /// The separator before the next member of the innermost compound value
        fn item(&mut self) {
            if self.top == 0 {
                return;
            }
            let (k, n) = self.stack[self.top - 1];
            match k {
                Kind::Set | Kind::Seq if n > 0 => self.put(", "),
                Kind::Fun if n % 2 == 1 => self.put(" :> "),
                Kind::Fun if n > 0 => self.put(" @@ "),
                _ => {}
            }
            // a record counts its fields as they are named
            if k != Kind::Rec {
                self.stack[self.top - 1].1 = n + 1;
            }
        }
    }

    impl<W: Write> Visit for Text<'_, W> {
        fn int(&mut self, v: i64) {
            self.item();
            if self.res.is_ok() {
                self.res = write!(self.w, "{v}");
            }
        }

        fn boolean(&mut self, v: bool) {
            self.item();
            self.put(if v { "TRUE" } else { "FALSE" });
        }

        fn string(&mut self, s: &'static str) {
            self.item();
            self.put("\"");
            // TLC escapes a string's quotes, backslashes and control characters
            let mut rest = s;
            while let Some(i) = rest.find(|c: char| matches!(c, '"' | '\\' | '\n' | '\r' | '\t' | '\x0c')) {
                self.put(&rest[..i]);
                let c = rest[i..].chars().next().unwrap_or('"');
                self.put(match c {
                    '"' => "\\\"",
                    '\\' => "\\\\",
                    '\n' => "\\n",
                    '\r' => "\\r",
                    '\t' => "\\t",
                    _ => "\\f",
                });
                rest = &rest[i + 1..];
            }
            self.put(rest);
            self.put("\"");
        }

        fn model_value(&mut self, name: &'static str) {
            self.item();
            self.put(name);
        }

        fn open(&mut self, k: Kind) {
            self.item();
            self.put(match k {
                Kind::Set => "{",
                Kind::Seq => "<<",
                Kind::Rec => "[",
                Kind::Fun => "(",
            });
            self.stack[self.top] = (k, 0);
            self.top += 1;
        }

        fn field(&mut self, name: &'static str) {
            let n = self.stack[self.top - 1].1;
            if n > 0 {
                self.put(", ");
            }
            self.put(name);
            self.put(" |-> ");
            self.stack[self.top - 1].1 = n + 1;
        }

        fn close(&mut self) {
            self.top -= 1;
            self.put(match self.stack[self.top].0 {
                Kind::Set => "}",
                Kind::Seq => ">>",
                Kind::Rec => "]",
                Kind::Fun => ")",
            });
        }
    }

    /// Writes variable `i` of `s` as TLA+ text
    pub fn fmt_var<W: Write>(s: &State, i: usize, w: &mut W) -> fmt::Result {
        let mut t = Text::new(w);
        var(s, i, &mut t);
        t.finish()
    }

    /// Every successor of `s` that Next builds and the CONSTRAINT keeps, each with the slot
    /// that built it (an index into `SLOT_NAMES`), in the order `successors` emits them and
    /// as many times
    pub fn successors<F: FnMut(u32, &State)>(s: &State, mut f: F) {
        @MASK@
        let mut w = 0;
        while w < MASK_WORDS {
            let mut b = m[w];
            while b != 0 {
                let k = (w as u32) * 64 + b.trailing_zeros();
                b &= b - 1;
                @BUILD@
            }
            w += 1;
        }
    }

    /// Every successor of `s` that CONSTRAINT or ACTION_CONSTRAINT prunes and that fails a
    /// check TLC still makes on it: its slot, the failure's code as `Sink::pruned` takes it and
    /// the cursor its slot started from, in the order `successors` reaches them
    pub fn pruned<F: FnMut(u32, u32, &[u64])>(s: &State, mut f: F) {
        @MASK@
        let mut w = 0;
        while w < MASK_WORDS {
            let mut b = m[w];
            while b != 0 {
                let k = (w as u32) * 64 + b.trailing_zeros();
                b &= b - 1;
                @PRUNED_BUILD@
            }
            w += 1;
        }
    }

    /// Decodes variable `i` (an index into `VAR_NAMES`) of the successor slot `k` builds from
    /// `s` with its cursor at `it`, from the values the slot computes before encoding them, so a
    /// successor past a CONSTRAINT bound decodes too
    pub fn pruned_var<V: Visit>(s: &State, k: u32, it: &[u64], i: usize, v: &mut V) {
        match k {
@PRUNED_ARMS@
            _ => {}
        }
    }

    /// Decodes variable `i` of the initial state at index `j` of `INIT_PRUNED`
    pub fn init_pruned_var<V: Visit>(j: usize, i: usize, v: &mut V) {
        match (j, i) {
@INIT_ARMS@
            _ => {}
        }
    }

    /// Writes `pruned_var` as TLA+ text
    pub fn fmt_pruned_var<W: Write>(s: &State, k: u32, it: &[u64], i: usize, w: &mut W) -> fmt::Result {
        let mut t = Text::new(w);
        pruned_var(s, k, it, i, &mut t);
        t.finish()
    }

    /// Writes `init_pruned_var` as TLA+ text
    pub fn fmt_init_pruned_var<W: Write>(j: usize, i: usize, w: &mut W) -> fmt::Result {
        let mut t = Text::new(w);
        init_pruned_var(j, i, &mut t);
        t.finish()
    }

    /// Every build whose action, from `s`, gives a value outside the state encoding or raises
    /// an evaluation error, in the order `successors` makes them, a family's copy by copy, with
    /// its slot, the `FAULT_*` code of the check that failed, the overflow site it left (0
    /// for an error TLC raises, NO_SITE for one that names none, FORK_SITE for a branch count
    /// past MULT_MAX) and the cursor its slot started from, which `pruned_var` decodes the
    /// successor of when the code is flagged FAULT_PRUNING; with `cuts`, also each pruned
    /// successor whose sequence its slot cut short, as FAULT_OVERFLOW at TRUNCATED_SITE
    pub fn overflows<F: FnMut(u32, u32, u64, &[u64])>(s: &State, cuts: bool, mut f: F) {
        @MASK@
        let mut w = 0;
        while w < MASK_WORDS {
            let mut b = m[w];
            while b != 0 {
                let k = (w as u32) * 64 + b.trailing_zeros();
                b &= b - 1;
                @OVERFLOW@
            }
            w += 1;
        }
    }
}
"#;

/// MurmurHash3's 64-bit finalizer, a bijection on u64 whose constants share nothing with
/// `fmix`'s, for `fingerprint_hi`
const FMIX_HI: &str = r#"/// MurmurHash3's 64-bit finalizer, a bijection on u64 independent of `fmix`
#[inline(always)]
fn fmix_hi(mut x: u64) -> u64 {
    x ^= x >> 33;
    x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
    x ^= x >> 33;
    x = x.wrapping_mul(0xc4ce_b9fe_1a85_ec53);
    x ^ (x >> 33)
}

"#;

#[cfg(test)]
mod tests {
    use super::{Block, needed};
    use crate::stage::temp::{Temp, spell};
    use crate::stage::{StageExpr, Stmt, Stmts};
    use crate::text;

    #[test]
    fn block_reuses_pure_stmts_and_keeps_impure_ones() {
        let t: Vec<Temp> = (0..6).map(Temp).collect();
        // a spec string that spells the names of dropped temps
        let lit = text::str_lit("v1 v3");
        let mut block = Block::default();
        let raw = |c: String| StageExpr::raw(c);
        let a = Stmt::pure(t[0], "i64", raw("s[0] as i64".into()));
        let b = Stmt::pure(t[1], "i64", raw("s[0] as i64".into()));
        let c = Stmt::pure(t[2], "i64", raw(format!("{}.wrapping_add(1)", t[1])));
        let d = Stmt::impure(t[3], "u64", raw("rt::pr_begin(true, 1u64)".into()));
        let e = Stmt::impure(t[4], "u64", raw("rt::pr_begin(true, 1u64)".into()));
        let f = Stmt::impure(t[5], "u64", raw(format!("rt::put({lit}, {})", t[2])));
        let pushed = |b: &mut Block, s: &Stmt| b.push(s).map(|x| spell(&x));

        assert_eq!(
            pushed(&mut block, &a).as_deref(),
            Some("let v0: i64 = s[0] as i64;")
        );
        // repeated pure expression aliases v1 onto v0
        assert_eq!(pushed(&mut block, &b), None);
        assert_eq!(
            pushed(&mut block, &c).as_deref(),
            Some("let v2: i64 = v0.wrapping_add(1);")
        );
        // identical impure statements are never deduplicated
        assert_eq!(
            pushed(&mut block, &d).as_deref(),
            Some("let v3: u64 = rt::pr_begin(true, 1u64);")
        );
        assert_eq!(
            pushed(&mut block, &e).as_deref(),
            Some("let v4: u64 = rt::pr_begin(true, 1u64);")
        );
        // the literal's text is no temp, so it stays as it is
        assert_eq!(
            pushed(&mut block, &f).as_deref(),
            Some(r#"let v5: u64 = rt::put("v1 v3", v2);"#)
        );
        let root = format!("{} + {} + {} + {lit}", t[1], t[2], t[4]);
        assert_eq!(spell(&block.rename(&root)), r#"v0 + v2 + v4 + "v1 v3""#);

        let stmts = vec![a, b, c, d, e, f];
        let keep = needed(&stmts, &[&t[2].to_string()]);
        let names: Vec<Temp> = keep.iter().map(|s| s.name()).collect();
        assert_eq!(names, [t[1], t[2]]);
        // the literal in v5 reads neither v1 nor v3
        let keep = needed(&stmts, &[&t[5].to_string()]);
        let names: Vec<Temp> = keep.iter().map(|s| s.name()).collect();
        assert_eq!(names, [t[1], t[2], t[5]]);
        let indexed = Stmts::from(stmts.clone());
        let of = |roots: &[&str]| indexed.reads(roots.iter().copied());
        let v2 = of(&[&t[2].to_string()]);
        assert!(v2.temp(&t[2].to_string()) && v2.temp(&t[1].to_string()));
        assert!(!v2.temp(&t[0].to_string()) && !v2.temp(&t[5].to_string()));
        // code that is no temp's token is read by nothing
        assert!(!v2.temp(&format!("{} + 1", t[1])));
        assert!(!of(&[&lit]).temp(&t[1].to_string()));
        // several roots read what each of them reads
        let both = of(&[&t[0].to_string(), &t[5].to_string()]);
        for (i, read) in [true, true, true, false, false, true]
            .into_iter()
            .enumerate()
        {
            assert_eq!(both.temp(&t[i].to_string()), read, "temp {i}");
        }
    }
}
