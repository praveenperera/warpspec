//! Shared model planning for the Rust and direct LIR backends

use crate::stage::BindTy;
use crate::stage::temp::{self, Temp};
use crate::stage::{CheckStage, Cond, Kind, Raise, Root, StageExpr, Stmt};
use crate::ty::Ty;
use crate::univ::Staged;
use crate::univ::{Lazy, Value};
use crate::{Model, Slot};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

/// The indices in `stmts` of the statements `roots` depend on, in order: those whose temps
/// the roots read, and those the read statements' own expressions read
pub(crate) fn needed_ix(stmts: &[Stmt], roots: impl IntoIterator<Item = Temp>) -> Vec<usize> {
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
    values: HashMap<(BindTy, StageExpr), Temp>,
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
        let key = (stmt.ty().clone(), expr);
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

/// What a slot body yields
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Body {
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
        Kind::Overflow(_) | Kind::Incomplete | Kind::Truncated(_) | Kind::Constrained => {
            FaultCause::EncodingLimit
        }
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
/// the plan can run each right before the first check or pruning that reads one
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
pub(crate) struct PlannedStop {
    pub cond: Cond,
    pub kind: Kind,
    pub site: u64,
    pub stage: FaultStage,
}

/// Checks in TLC evaluation order, shared by both model backends
pub(crate) struct SlotChecks<'a> {
    pub steps: Vec<SlotStep<'a>>,
    pub end: SlotEnd,
}

/// Result when no step has stopped or pruned the slot
pub(crate) enum SlotEnd {
    /// A probe never produces a successor
    Disabled,
    /// The successor is ready
    Built,
    /// Replay result, with zero for no fault
    Fault(u32),
}

/// One operation in the evaluation of a successor
pub(crate) enum SlotStep<'a> {
    /// Report the first failed check
    Stops(Vec<PlannedStop>),
    /// Discard the successor if any condition is false
    Prune(Vec<Cond>),
    /// Pack the successor into state words
    Write,
    /// Check the packed state and run invariants on pruning when requested
    Runtime(&'a crate::rt::RtConstraint, bool),
    /// Check the symmetry orbit of the packed state
    Orbit,
    /// Check that the successor view can be evaluated
    View,
}

/// Order checks and writes for successor construction or fault replay
pub(crate) fn slot_checks<'a>(m: &'a Model, sl: &Slot, body: Body) -> SlotChecks<'a> {
    use SlotStep::*;
    // probes report the first failing check but never produce a successor
    if sl.cx.probe {
        let checks = sl
            .cx
            .checks
            .iter()
            .enumerate()
            .map(|(i, (c, k))| PlannedStop {
                cond: c.clone(),
                kind: *k,
                site: check_site(sl, i, *k),
                stage: FaultStage::Next,
            })
            .collect();
        return SlotChecks {
            steps: vec![Stops(checks)],
            end: SlotEnd::Disabled,
        };
    }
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
                .is_some_and(|(_, k)| k.overflows() || matches!(k, Kind::Truncated(_)))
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
    let stop_of = |i: usize| -> PlannedStop {
        let (c, k) = &sl.cx.checks[i];
        let stage = match sl.cx.stages.of(i) {
            CheckStage::ActionConstraint => FaultStage::ActionConstraint,
            CheckStage::Next | CheckStage::Fingerprint | CheckStage::Packing => FaultStage::Next,
        };
        PlannedStop {
            cond: c.clone(),
            kind: *k,
            site: check_site(sl, i, *k),
            stage,
        }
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
            let mut reads = lossy.reach(&[stop_of(i).cond.code()]);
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
    let stops_fp: Vec<PlannedStop> = fp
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
    let pre_constraint: Vec<PlannedStop> = match &sl.constraint {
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
    let runtime = m.rt.as_ref().and_then(|r| {
        r.constraint
            .as_ref()
            .map(|c| (c, r.invariants.iter().any(|e| !e.is_empty())))
    });
    let rt_constraint = runtime.is_some();
    let pre_fp: Vec<usize> = if rt_constraint {
        Vec::new()
    } else {
        let fp_refs: Vec<&str> = fp_cons.iter().map(Cond::code).collect();
        let raises = fp.clone().any(|i| sl.cx.checks[i].1.raises());
        before_prune(&mut lossy, to_action, &fp_refs, !fp_cons.is_empty(), raises)
    };
    let stops_fp: Vec<PlannedStop> = pre_fp.into_iter().map(stop_of).chain(stops_fp).collect();
    let placed: BTreeSet<usize> = lossy.taken().collect();
    // any other encoding check only fails to pack a successor, which a pruned one never needs
    let ovf: Vec<PlannedStop> = sl
        .cx
        .checks
        .iter()
        .enumerate()
        .filter(|&(i, (_, k))| {
            k.overflows() && !stops_at(i) && !placed.contains(&i) && !fp.contains(&i)
        })
        .map(|(i, _)| stop_of(i))
        .collect();
    let orbit = m
        .canon
        .as_ref()
        .is_some_and(crate::sym::Canon::checks_orbit);
    let view = m.view.as_ref().is_some_and(|v| !v.ok.is_true());
    let mut steps = vec![Stops(stops_next), Prune(cons), Stops(pre_constraint)];
    if let Some(c) = &sl.constraint {
        steps.push(Stops(
            c.checks
                .iter()
                .map(|(c, k)| PlannedStop {
                    cond: c.clone(),
                    kind: *k,
                    site: crate::stage::generated_site_of(k.stopping()),
                    stage: FaultStage::Constraint,
                })
                .collect(),
        ));
        if !c.holds.is_true() {
            steps.push(Prune(vec![c.holds.clone()]));
        }
    }
    steps.extend([Stops(stops_action), Prune(action_cons)]);
    let fingerprint = [Stops(stops_fp), Prune(fp_cons)];
    // a runtime constraint needs packed words, but fingerprinting must wait until it keeps them
    if let Some((c, invariants)) = runtime {
        steps.extend([Stops(ovf), Write, Runtime(c, invariants)]);
        steps.extend(fingerprint);
    } else {
        steps.extend(fingerprint);
        steps.push(Stops(ovf));
        if body == Body::Build || orbit {
            steps.push(Write);
        }
    }
    if orbit {
        steps.push(Orbit);
    }
    if view && body == Body::Build {
        steps.push(View);
    }
    // a replay cannot distinguish a view failure from an encoding overflow
    SlotChecks {
        steps,
        end: match body {
            Body::Build => SlotEnd::Built,
            Body::Fault if rt_constraint || view => SlotEnd::Fault(warpspec_abi::FAULT_OVERFLOW),
            Body::Fault => SlotEnd::Fault(0),
        },
    }
}

impl SlotChecks<'_> {
    /// Bind exactly the operands the slot evaluates, in staging order
    pub(crate) fn statements(&self, m: &Model, sl: &Slot, k: &crate::stage::Mult) -> Vec<Stmt> {
        let post: Vec<String> = sl.cx.post.iter().map(|c| format!("({c})")).collect();
        let mut roots: Vec<&str> = Vec::new();
        roots.extend(post.iter().map(|s| s.as_str()));
        for step in &self.steps {
            match step {
                SlotStep::Stops(xs) => roots.extend(xs.iter().map(|stop| stop.cond.code())),
                SlotStep::Prune(xs) => roots.extend(xs.iter().map(Cond::code)),
                SlotStep::Write | SlotStep::Runtime(..) | SlotStep::Orbit | SlotStep::View => {}
            }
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

/// A liveness evaluation that can raise an error
pub(crate) enum Step<'a> {
    /// Evaluate a single atom by index
    Atom(usize),
    /// Evaluate a tableau node through the last literal that can raise an error
    Node(&'a [u32], usize),
}

/// Keep the node prefix that controls whether a failing atom is reached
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

/// Plan state checks for initial states and other states, respectively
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

/// Return the evaluation order and the number of leading action checks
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

/// A state holds at most this many members of a described set before it prints as its
/// description rather than listed
const LISTED_MAX: usize = 1 << 12;

/// The members of described set `c`, when it is finite and small enough to list
pub(crate) fn listed(c: &Value) -> Option<Vec<Value>> {
    c.elems().ok().filter(|xs| xs.len() <= LISTED_MAX)
}

/// Constant `c` as TLA+ text, with described sets written as TLA+ expressions
pub(crate) fn cv_tla(c: &Value) -> String {
    let join = |xs: &[Value], sep: &str| xs.iter().map(cv_tla).collect::<Vec<_>>().join(sep);
    let Value::Lazy(sym) = c else {
        return match c {
            Value::Seq(xs, _) => format!("<<{}>>", join(xs, ", ")),
            Value::Set(xs) => format!("{{{}}}", join(xs, ", ")),
            Value::Rec(fs, _) => {
                let fs: Vec<String> = fs
                    .iter()
                    .map(|(n, x)| format!("{n} |-> {}", cv_tla(x)))
                    .collect();
                format!("[{}]", fs.join(", "))
            }
            Value::Fun(_, _) => {
                let kv: Vec<String> = c
                    .stage_graph()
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
        warpspec_tlc_value::Lazy::Cap(..)
        | warpspec_tlc_value::Lazy::Filter(_)
        | warpspec_tlc_value::Lazy::FailedFilter(..)
        | warpspec_tlc_value::Lazy::Unreduced(..) => unreachable!("not constructed during staging"),
        Lazy::Nat => "Nat".into(),
        Lazy::Int => "Int".into(),
        Lazy::Strings => "STRING".into(),
        Lazy::Seq(e) => format!("Seq({})", cv_tla(e)),
        Lazy::FunSet(d, r) => format!("[{} -> {}]", cv_tla(d), cv_tla(r)),
        Lazy::Subset(b) => format!("SUBSET {}", cv_tla(b)),
        Lazy::RecSet(fs) => {
            let fs: Vec<String> = fs
                .iter()
                .map(|(n, x)| format!("{n} : {}", cv_tla(x)))
                .collect();
            format!("[{}]", fs.join(", "))
        }
        Lazy::Product(xs) => format!("({})", join(xs, " \\X ")),
        Lazy::Union(sets) => format!("(UNION {})", cv_tla(sets)),
        Lazy::Cup(a, b, _) => format!("({} \\cup {})", cv_tla(a), cv_tla(b)),
        Lazy::Held(_, x) => cv_tla(x),
        Lazy::Diff(a, b) => format!("({} \\ {})", cv_tla(a), cv_tla(b)),
        Lazy::Perms(b) => format!("Permutations({})", cv_tla(b)),
        Lazy::Any => "Any".into(),
        Lazy::Interval(lo, hi) => format!("{lo}..{hi}"),
    }
}

/// How a function prints, as TLC prints it: one on 1..n, or on nothing, as a sequence, one
/// on field names as a record, any other as `k :> v` pairs
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Shape {
    Seq,
    Rec,
    Fun,
}

impl Shape {
    pub(crate) fn of(keys: &[&Value]) -> Shape {
        if keys
            .iter()
            .enumerate()
            .all(|(i, k)| **k == Value::Int(i as i64 + 1))
        {
            Shape::Seq
        } else if keys.iter().all(|k| is_field(k)) {
            Shape::Rec
        } else {
            Shape::Fun
        }
    }
}

/// Whether TLC prints a function whose domain holds `k` as a record, when every key is one
pub(crate) fn is_field(k: &Value) -> bool {
    matches!(k, Value::Str(n) if crate::univ::Record::accepts(n))
}

/// A record's fields or a function's domain, as keys
pub(crate) fn keys_of<'a>(t: &'a Ty, order: &crate::stage::TlcOrder) -> Vec<(Value, &'a Ty)> {
    match t {
        Ty::Rec(fs) => fs
            .iter()
            .map(|(n, t)| (order.string(n.clone()), t))
            .collect(),
        Ty::Fun(kv) => kv.iter().map(|(k, t)| (k.clone(), t)).collect(),
        _ => Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::{Block, Body, FaultStage, SlotEnd, SlotStep, needed, slot_checks};
    use crate::stage::temp::{Temp, spell};
    use crate::stage::{CheckStage, Cond, Cx, GENERATED_SITE, Kind, Raise};
    use crate::stage::{StageExpr, Stmt, Stmts};
    use crate::text;

    #[test]
    fn block_reuses_pure_stmts_and_keeps_impure_ones() {
        let t: Vec<Temp> = (0..6).map(Temp).collect();
        // a spec string that spells the names of dropped temps
        let lit = text::str_lit("v1 v3");
        let mut block = Block::default();
        use crate::stage::{BindTy, Root, expr::RuntimeOp};
        use warpspec_lir::ir::HostFn;
        let a = Stmt::pure(t[0], BindTy::I64, Root::i64(42).into());
        let b = Stmt::pure(t[1], BindTy::I64, Root::i64(42).into());
        let c = Stmt::pure(t[2], BindTy::I64, Root::from(t[1]).wrapping_add(1).into());
        let begin = StageExpr::runtime(RuntimeOp::Host(
            HostFn::PrBegin,
            vec![true.into(), Root::u64(1).into()],
        ));
        let d = Stmt::impure(t[3], BindTy::U64, begin.clone());
        let e = Stmt::impure(t[4], BindTy::U64, begin);
        let f = Stmt::impure(
            t[5],
            BindTy::U64,
            StageExpr::runtime(RuntimeOp::Host(
                HostFn::PrInt,
                vec![Root::u64(1).into(), true.into(), StageExpr::temp(t[2])],
            )),
        );
        let pushed = |b: &mut Block, s: &Stmt| b.push(s).map(|x| spell(&x));

        assert_eq!(
            pushed(&mut block, &a).as_deref(),
            Some("let v0: i64 = 42i64;")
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
            Some(r#"let v5: u64 = rt::pr_int(1u64, true, v2);"#)
        );
        let root = format!("{} + {} + {} + {lit}", t[1], t[2], t[4]);
        assert_eq!(spell(&block.rename(&root)), r#"v0 + v2 + v4 + "v1 v3""#);

        let stmts = vec![a, b, c, d, e, f];
        let keep = needed(&stmts, &[&t[2].to_string()]);
        let names: Vec<Temp> = keep.iter().map(|s| s.name()).collect();
        assert_eq!(names, [t[1], t[2]]);
        // v5 depends on v2 through its print argument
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

    #[test]
    fn stops_follow_tlc_order_and_preserve_fault_sites() {
        let (mut model, _) = crate::tests::compile_model(
            "planned-stops",
            &[("Main", "VARIABLE x\nInit == x = FALSE\nNext == x' = ~x")],
            "INIT Init\nNEXT Next\n",
        )
        .unwrap();
        let mut slot = model.slots.remove(0);
        slot.cx = Cx::default();
        slot.cx.checks.push((false.into(), Kind::Assert));
        slot.constraint = Some(crate::SlotConstraint {
            checks: vec![(true.into(), Kind::Error(Raise::Core))],
            holds: false.into(),
        });
        slot.cx.enter_stage(CheckStage::ActionConstraint);
        slot.cx
            .checks
            .push((false.into(), Kind::Error(Raise::Module)));
        slot.cx.enter_stage(CheckStage::Fingerprint);
        slot.cx.checks.push((true.into(), Kind::Assert));

        for body in [Body::Build, Body::Fault] {
            let plan = slot_checks(&model, &slot, body);
            let mut checks = Vec::new();
            let mut pruned_at = Vec::new();
            for step in &plan.steps {
                match step {
                    SlotStep::Stops(stops) => checks.extend(
                        stops
                            .iter()
                            .map(|s| (s.cond.clone(), s.kind, s.site, s.stage)),
                    ),
                    SlotStep::Prune(conds) => {
                        for cond in conds {
                            assert_eq!(*cond, Cond::Const(false));
                            pruned_at.push(checks.len());
                        }
                    }
                    SlotStep::Write => assert_eq!(checks.len(), 4),
                    _ => panic!("unexpected step"),
                }
            }
            assert_eq!(pruned_at, [2]);
            assert_eq!(
                checks,
                [
                    (false.into(), Kind::Assert, 0, FaultStage::Next),
                    (
                        true.into(),
                        Kind::Error(Raise::Core),
                        GENERATED_SITE,
                        FaultStage::Constraint
                    ),
                    (
                        false.into(),
                        Kind::Error(Raise::Module),
                        GENERATED_SITE,
                        FaultStage::ActionConstraint
                    ),
                    (true.into(), Kind::Assert, GENERATED_SITE, FaultStage::Next),
                ]
            );
            match body {
                Body::Build => {
                    assert!(matches!(plan.steps.last(), Some(SlotStep::Write)));
                    assert!(matches!(plan.end, SlotEnd::Built));
                }
                Body::Fault => {
                    assert!(!plan.steps.iter().any(|s| matches!(s, SlotStep::Write)));
                    assert!(matches!(plan.end, SlotEnd::Fault(0)));
                }
            }
        }
    }
}
