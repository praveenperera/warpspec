//! Schema, type/bound inference helpers, `VIEW` lowering, and `Model`/`Report` IR types.

use crate::stage::Root;
use crate::startup::above_constant;
use crate::univ::Staged;
use crate::{InitStop, config_error};
use crate::{const_eval, liveness, rt, stage, sym, ty, univ};
use color_eyre::eyre::{Result, bail, eyre};
use stage::{Cx, Env, Gen, V};
use std::collections::{BTreeMap, HashSet};
use ty::{Edge, Layout, Step, Ty};
use univ::Value;
use warpspec_lir::ir::BinOp;
use warpspec_syntax::lower::Ast;

/// What the generator learned, for the generated file's header
pub struct Report {
    pub spec: String,
    pub cfg: String,
    pub notes: Vec<String>,
    pub types: Vec<String>,
    /// What evaluating the constants printed, wrote and read (`const_eval`)
    pub io: const_eval::Io,
    /// Next's actions in the order TLC's coverage lists them, those no slot takes among them
    pub actions: Vec<String>,
}

/// An error check inside a live family slot that precedes a later guard or inner loop level:
/// kept inline on the slot rather than split into a separate probe slot, so earlier members'
/// successors are built and checked before a later member's error is reached
pub struct EarlyProbe {
    /// Loop levels entered before this error (`1..=slot.cx.family.len()`)
    pub family_len: usize,
    /// Guards evaluated before this error (from `pre[..np]` and `post[..nq]`)
    pub guards: Vec<stage::Root>,
    /// Checks `(cond, kind, check_ix)` that stop the run at this point
    pub checks: Vec<(stage::Cond, stage::Kind, usize)>,
}

/// One unrolled action instance
pub struct Slot {
    pub(crate) copies: stage::Mult,
    pub label: String,
    pub cx: Cx,
    pub writes: Vec<(usize, u32, u32, stage::Root)>,
    /// Error checks inside a live family slot that precede a later guard or inner loop level
    pub early_probes: Vec<EarlyProbe>,
    /// What TLC still checks on the successor when CONSTRAINT or ACTION_CONSTRAINT prunes it;
    /// None for a slot whose successor is never pruned or has nothing to check
    pub pruned: Option<Pruned>,
    /// The successor's values as a trace prints them, staged before they are packed, for a
    /// trace that ends at a successor this slot built and never packed: one CONSTRAINT or
    /// ACTION_CONSTRAINT prunes with a check that fails, or one whose evaluation raised an
    /// error TLC stops on. None for a slot that builds no such successor
    pub shown: Option<ShownSuccessor>,
    /// The CONSTRAINT conjuncts not compiled into bounds, staged over the successor's values
    /// before they are packed; None where they hold on every successor the slot builds
    pub constraint: Option<SlotConstraint>,
}

/// What one bound did to the type it bounds
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Applied {
    /// It doesn't apply to the type, and stays a conjunct the run evaluates
    No,
    /// It sizes the type, which holds no value past it
    Bound,
    /// It sizes the type with room past it, and stays a conjunct the run evaluates on a value
    /// in that room
    Checked,
}

/// The residual CONSTRAINT on one slot's successor, over the values the slot computes, so a
/// value the constraint prunes need not fit the layout, as TLC needs no encoding for it
pub struct SlotConstraint {
    /// The checks evaluating the constraint raised, in order, each of which stops the run when
    /// it fails, as TLC's error would, with the kind of error it raises
    pub checks: Vec<(stage::Cond, stage::Kind)>,
    /// The constraint itself
    pub holds: stage::Cond,
}

/// The checks TLC makes on a successor that CONSTRAINT or ACTION_CONSTRAINT prunes, which it
/// counts as generated but never explores: the invariants on the state and each `[][A]_v`
/// conjunct on the transition. They are staged over the values the slot computes for the
/// successor rather than over its packed form, since a value past a CONSTRAINT bound need not
/// fit the layout
pub struct Pruned {
    /// The slot's statements, then those these checks add
    pub stmts: Vec<stage::Stmt>,
    /// The invariants, then the `[]P` properties, in `INVARIANT_NAMES` order
    pub invs: Vec<Invariant>,
    /// Each `[][A]_v` conjunct, in `live::ACTION` order: its value and the checks that must
    /// hold for it to be defined, each with the kind of error its failure raises
    pub actions: Vec<(stage::Cond, Vec<(stage::Cond, stage::Kind)>)>,
}

/// A successor a slot builds as a trace prints it, from the values the slot computes rather
/// than its packed form, since one a CONSTRAINT or ACTION_CONSTRAINT stops at need not fit
/// the layout
pub struct ShownSuccessor {
    /// Each variable's value, every runtime set literal placed in a universe so its members
    /// print once and in order, or why it cannot be printed, which costs only a trace ending
    /// in this successor
    pub(crate) vars: BTreeMap<String, crate::univ::R<ShownValue>>,
    /// The slot's statements, then those `vars` add, which only the trace module runs
    pub stmts: Vec<stage::Stmt>,
}

/// Both backends use the same printable variable and its staging bindings
pub(crate) struct ShownValue {
    pub value: V,
    pub calls: crate::univ::R<Vec<crate::direct_lir::decoder::Call>>,
}

impl Pruned {
    /// Whether a check it makes on slot `sl`'s pruned successor may fail
    pub fn may_fail(&self, sl: &Slot) -> bool {
        sl.cx
            .checks
            .iter()
            .any(|(_, k)| matches!(k, stage::Kind::Truncated(_)))
            || self.invs.iter().any(Invariant::may_fail)
            || self
                .actions
                .iter()
                .any(|(h, oks)| !h.is_true() || !oks.is_empty())
    }
}

/// A check TLC makes on an initial state the CONSTRAINT prunes, which fails on it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitFail {
    /// The invariant at this index of `INVARIANT_NAMES` is false, or with `error` raises
    /// TLC's error evaluating it
    Invariant { at: usize, error: bool },
    /// The PROPERTY's state-predicate conjunct at this index of `live::INIT` is false, or with
    /// `error` raises TLC's error evaluating it
    Property { at: usize, error: bool },
}

/// An initial state the CONSTRAINT prunes that fails a check TLC makes on it
#[derive(Clone, Debug)]
pub struct InitPruned {
    pub fail: InitFail,
    /// Its place in Init's order: how many initial states Init generated before it
    pub at: u32,
    /// The state's values in layout order, for the counterexample trace
    pub vals: Vec<Value>,
}

pub struct Model {
    /// Name ranks used to decode and emit this model
    pub names: crate::stage::TlcOrder,
    pub layout: Layout,
    pub init: Vec<Vec<u64>>,
    /// The place in Init's order of each of `init`'s states: how many distinct states Init
    /// generated before it, which orders them with `init_pruned` and Init's effects as TLC
    /// checks them
    pub init_at: Vec<u32>,
    pub init_generated: usize,
    /// The distinct views among `init`'s states under the cfg's VIEW, which the search keeps
    /// one state of each; `init.len()` without one
    pub init_views: usize,
    /// The initial states the CONSTRAINT prunes that fail a check TLC makes on them. A state
    /// failing several invariants has one entry for each, its first failure first
    pub init_pruned: Vec<InitPruned>,
    pub slots: Vec<Slot>,
    pub invariants: Invariants,
    /// The cfg's CONSTRAINT and ACTION_CONSTRAINT operators, in its order, each with its
    /// keyword
    pub constraints: Vec<(&'static str, String)>,
    pub check_deadlock: bool,
    /// Tables for `canon`, when the cfg names a SYMMETRY set
    pub canon: Option<sym::Canon>,
    /// the cfg's VIEW, which `fingerprint` hashes in place of the state
    pub view: Option<ViewCode>,
    /// where TLC stops computing the initial states after the last of `init`
    pub init_error: Option<InitStop>,
    /// the liveness pass's atoms, fairness and tableaux (empty for a safety-only model)
    pub live: liveness::LiveCode,
    /// For a model with a variable holding interned handles: the constants its arena is
    /// seeded with and the tables it looks handles up in
    pub intern: Option<stage::dynv::Prelude>,
    /// The variables held as interned handles, each with why no packed type holds it, which
    /// keep the model off the GPU
    pub interned: Vec<InternedVar>,
    /// what TLC's runtime operators need, for a model that runs them as the search does
    pub rt: Option<rt::RtModel>,
    /// whether `successors_inline` is the ablation (`--inline`) rather than `successors`
    pub inline: bool,
    /// the generators of the SYMMETRY group `canon` reduces by, empty without one
    pub sym_gens: Vec<sym::Perm>,
    /// The sparse-set helpers the model's code calls, recorded as their calls were staged
    pub sparse: stage::SparseHelpers,
    /// The overflow sites the slots' checks name, `stage::SiteId(i + 1)` for entry i
    pub sites: Vec<stage::Site>,
    /// The helpers on sequences wider than two words the staged code calls, which the
    /// model's file defines with those its emission adds
    pub word_helpers: stage::WordHelpers,
    /// The SPECIFICATION has no `[][Next]_v`, so Next's one slot raises TLC's
    /// TLC_STATES_AND_NO_NEXT_ACTION on the first state the search expands, which warpspec
    /// reports with TLC's message rather than as an error computing a successor
    pub no_next_action: bool,
    /// Whether some slot's primeless forks can count one successor past `stage::MULT_MAX`,
    /// whose copy `successors` checks before raising the count's overflow
    pub wide_forks: bool,
    /// whether an action unrolled an `\E` over more than `stage::WITNESS_ELEMS` members, which
    /// `Args::member_loops` would walk in a loop instead
    pub unrolled_members: bool,
    /// Whether some loop level walks a powerset through the `subset_next` helper, which
    /// the model's file then defines
    pub subset_walk: bool,
    /// How TLC holds the sets each state variable stores, as the staging settled it, which
    /// an evaluation over a printed state after the check reads the variables through
    pub stored_sets: warpspec_trace::gen_meta::StoredSets,
}

/// The cfg's VIEW staged over `s`: the statements, the checks evaluating it raised (joined, or
/// `true`), and the writes packing its value into words of its own, laid out by `lay`
pub struct ViewCode {
    /// The definition the cfg's VIEW names, after substitution
    pub name: String,
    pub stmts: Vec<stage::Stmt>,
    pub ok: stage::Cond,
    pub writes: Vec<(usize, u32, u32, stage::Root)>,
    pub words: usize,
    /// whether the view packs into one word whose top bit is free, so `fmix` over it is a
    /// bijection that never gives 0, as for a one-word state
    pub one_word: bool,
    pub lay: ty::Lay,
    /// Global cached functions unconditionally normalized whenever this VIEW is fingerprinted
    pub(crate) fn_always: Vec<stage::CacheId>,
    /// Global cached functions conditionally normalized by this VIEW
    pub(crate) fn_cond: Vec<stage::CacheId>,
}

/// The cfg's INVARIANTs, then its `[]P` PROPERTIES, staged over `s`: the shared statements,
/// then one entry per invariant in the order TLC checks them
pub struct Invariants {
    pub stmts: Vec<stage::Stmt>,
    pub each: Vec<Invariant>,
}

/// One invariant's code: its name in the cfg, its value, and the checks evaluating it raised
pub struct Invariant {
    pub name: String,
    pub holds: stage::Cond,
    /// errors TLC raises too, such as a failed Assert
    pub errors: Vec<stage::Root>,
    /// values outside the state encoding, which TLC would have evaluated
    pub overflows: Vec<stage::Root>,
    /// Checks that stop at an unsupported effect before any earlier failure
    pub(crate) effect_stops: Vec<stage::Root>,
}

impl Invariant {
    pub(crate) fn may_fail(&self) -> bool {
        !self.holds.is_true()
            || !self.errors.is_empty()
            || !self.overflows.is_empty()
            || !self.effect_stops.is_empty()
    }
}

/// The error and overflow checks of one invariant, raised in `checks` in the order TLC
/// evaluates it. `invariants_hold` tests every overflow before any error, so an overflow
/// raised after errors fails only where those errors hold, and a check after one that stops
/// TLC wherever it is reached, which TLC never makes, is left out
pub(crate) fn invariant_checks(
    checks: &[(stage::Cond, stage::Kind)],
) -> (Vec<stage::Root>, Vec<stage::Root>, Vec<stage::Root>) {
    let (mut errors, mut overflows, mut effects) = (Vec::<Root>::new(), Vec::new(), Vec::new());
    for (c, k) in checks {
        match k {
            stage::Kind::Error(_) | stage::Kind::Assert => errors.push(Root::from(c)),
            _ if k.class() == stage::CheckClass::Overflow(stage::Why::RuntimeEffect) => {
                // an effect guard can run before the original invariant only when it
                // also respects every earlier error and ordinary overflow
                let earlier = errors.iter().chain(&overflows).cloned().collect::<Vec<_>>();
                effects.push(if earlier.is_empty() {
                    Root::from(c)
                } else {
                    Root::combine(&earlier, BinOp::And)
                        .not()
                        .binary(BinOp::Or, Root::from(c))
                });
            }
            _ if errors.is_empty() => overflows.push(Root::from(c)),
            _ => overflows.push(
                Root::combine(&errors, BinOp::And)
                    .not()
                    .binary(BinOp::Or, Root::from(c)),
            ),
        }
        if c.is_false() && matches!(k, stage::Kind::Error(_)) {
            break;
        }
    }
    (errors, overflows, effects)
}

/// What a bound on a state path bounds
#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Measure {
    /// the integer at the path
    Value,
    /// `Len` of the sequence at the path
    Len,
    /// `Cardinality` of the set at the path
    Card,
}

/// A bound on a state path: (path, what it bounds, lo, hi)
type BoundAtom = ((String, Vec<Step>), Measure, Option<i64>, Option<i64>);

impl<'a> Gen<'a> {
    /// Whether `a` is a conjunction of `[]P` with each P a state predicate, collecting the Ps
    /// with the names TLC reports them by; `inner` is the name `a` was reached under (the
    /// PROPERTY's, where a conjunct is written, or the innermost definition's), and `depth`
    /// how many conjunctions and names deep `a` is, past which a recursive definition is left
    /// to the liveness split, which refuses it, as it does a conjunct with no location
    pub(crate) fn boxed_state_preds(
        &self,
        inner: &str,
        a: &'a Ast,
        out: &mut Vec<(String, &'a Ast)>,
        depth: u32,
    ) -> bool {
        if depth > 64 {
            return false;
        }
        match a {
            // TLC names each conjunct by where it is written (SpecProcessor.processConfigProps)
            Ast::And(xs) => xs.iter().all(|x| {
                self.expr_loc(x)
                    .is_some_and(|by| self.boxed_state_preds(&by, x, out, depth + 1))
            }),
            Ast::Temporal("[]", _) => {
                use warpspec_sema::liveness::{Property, always_name, property};
                let Property::Invariant(p) =
                    property(a, |x| crate::level::Levels(self).bound(x, &None))
                else {
                    return false;
                };
                // the fast path cannot stage action syntax, even inside ENABLED
                if self.temporal(p) {
                    return false;
                }
                out.push((always_name(inner, p).to_string(), p));
                true
            }
            Ast::Ident(_) => {
                let (def, x) = self.unfold_named(inner, a);
                !std::ptr::eq(x, a) && self.boxed_state_preds(&def, x, out, depth + 1)
            }
            _ => false,
        }
    }

    /// [`Self::unfold`], with the name of the last definition it unfolded, else `name`
    fn unfold_named(&self, name: &str, a: &'a Ast) -> (String, &'a Ast) {
        let (mut name, mut a) = (name.to_string(), a);
        for _ in 0..64 {
            match a {
                Ast::Ident(n) if !self.vars.contains(n) => {
                    let n = self.subst.get(n).map_or(n.as_str(), String::as_str);
                    // the full property split owns names inside a substitution context
                    if self.substituted_copies.contains(n) {
                        break;
                    }
                    match self.defs.get(n) {
                        Some(d) if d.params.is_empty() => (name, a) = (n.to_string(), &d.body),
                        _ => break,
                    }
                }
                _ => break,
            }
        }
        (name, a)
    }

    /// The definition the name `a` of an operator without parameters stands for, or the one the
    /// cfg puts in its place (`Q <- R`)
    fn unfold_once(&self, a: &'a Ast) -> Option<&'a Ast> {
        match a {
            Ast::Ident(n) if !self.vars.contains(n) => {
                let n = self.subst.get(n).map_or(n.as_str(), String::as_str);
                self.defs
                    .get(n)
                    .filter(|d| d.params.is_empty())
                    .map(|d| &d.body)
            }
            _ => None,
        }
    }

    /// `a` with the name of an operator without parameters replaced by its definition, or by
    /// the definition the cfg puts in its place (`Q <- R`), until it is no such name
    fn unfold(&self, a: &'a Ast) -> &'a Ast {
        let mut a = a;
        // a bound, since a definition may name itself only through RECURSIVE, which needs
        // parameters, but a cycle must not hang the generator
        for _ in 0..64 {
            match self.unfold_once(a) {
                Some(b) => a = b,
                None => break,
            }
        }
        a
    }

    /// Whether `a`, looking through the definitions of operators without parameters, holds a
    /// temporal operator, an action or a prime
    fn temporal(&self, a: &'a Ast) -> bool {
        // each definition is looked through once, as names may share definitions
        fn go<'a>(g: &Gen<'a>, a: &'a Ast, seen: &mut HashSet<*const Ast>) -> bool {
            let a = g.unfold(a);
            if !seen.insert(a) {
                return false;
            }
            matches!(
                a,
                Ast::Temporal(..) | Ast::BoxAction(..) | Ast::Prime(_) | Ast::Unchanged(_)
            ) || warpspec_syntax::lower::children(a)
                .into_iter()
                .any(|c| go(g, c, seen))
        }
        go(self, a, &mut HashSet::new())
    }

    /// The members of a SYMMETRY set with fewer than two, which TLC warns of and checks
    /// without symmetry, or `None` when it has two or more; `Permutations(S)` is listed only
    /// for S of at most one element
    pub(crate) fn sym_few(&self, env: &Env<'a>, a: &'a Ast) -> crate::univ::R<Option<Vec<Value>>> {
        let listed = |a: &'a Ast| -> crate::univ::R<Option<Vec<Value>>> {
            match self.ev(&mut Cx::default(), env, a)? {
                V::C(s) => {
                    let xs = s.elems()?;
                    Ok((xs.len() < 2).then_some(xs))
                }
                v => Err(format!("not a constant set of permutations: {v:?}").into()),
            }
        };
        match a {
            Ast::Bin("\\cup", l, r) => {
                let (Some(l), Some(r)) = (self.sym_few(env, l)?, self.sym_few(env, r)?) else {
                    return Ok(None);
                };
                let mut all = l;
                all.extend(
                    r.into_iter()
                        .filter(|x| !all.contains(x))
                        .collect::<Vec<_>>(),
                );
                Ok((all.len() < 2).then_some(all))
            }
            Ast::Apply(p, args) if p == "Permutations" && args.len() == 1 => {
                match self.ev(&mut Cx::default(), env, &args[0])? {
                    V::C(s) if s.elems()?.len() >= 2 => Ok(None),
                    V::C(_) => listed(a),
                    v => Err(format!("Permutations of a non-constant set {v:?}").into()),
                }
            }
            Ast::Ident(n)
                if stage::lookup(env, n).is_none()
                    && self
                        .defs
                        .get(n.as_str())
                        .is_some_and(|d| d.params.is_empty()) =>
            {
                self.sym_few(env, &self.defs[n.as_str()].body)
            }
            _ => listed(a),
        }
    }

    /// Generators of a SYMMETRY set: `Permutations(S)` gives the adjacent transpositions of
    /// S, `\cup` joins, a name unfolds, and any other constant set lists the permutations
    pub(crate) fn sym_gens(
        &self,
        env: &Env<'a>,
        a: &'a Ast,
        out: &mut Vec<sym::Perm>,
    ) -> crate::univ::R<()> {
        match a {
            Ast::Bin("\\cup", l, r) => {
                self.sym_gens(env, l, out)?;
                self.sym_gens(env, r, out)
            }
            Ast::Apply(p, args) if p == "Permutations" && args.len() == 1 => {
                let v = self.ev(&mut Cx::default(), env, &args[0])?;
                match self.const_cv(&v) {
                    Some(s) => {
                        out.extend(sym::generators(&s.elems()?)?);
                        Ok(())
                    }
                    None => Err(format!("Permutations of a non-constant set {v:?}").into()),
                }
            }
            Ast::Ident(n)
                if stage::lookup(env, n).is_none()
                    && self
                        .defs
                        .get(n.as_str())
                        .is_some_and(|d| d.params.is_empty()) =>
            {
                self.sym_gens(env, &self.defs[n.as_str()].body, out)
            }
            _ => {
                let v = self.ev(&mut Cx::default(), env, a)?;
                match self.const_cv(&v) {
                    Some(s) => {
                        for f in s.elems()? {
                            out.push(sym::from_fun(&f)?);
                        }
                        Ok(())
                    }
                    None => Err(format!("not a constant set of permutations: {v:?}").into()),
                }
            }
        }
    }

    /// `x`, `x[k]...` or `x.f...` for a state variable x, with constant keys
    fn state_path(&self, env: &Env<'a>, a: &'a Ast) -> Option<(String, Vec<Step>)> {
        match a {
            Ast::Ident(v) if self.vars.contains(v) && stage::lookup(env, v).is_none() => {
                Some((v.clone(), vec![]))
            }
            Ast::App(f, args) if args.len() == 1 => {
                let (v, mut p) = self.state_path(env, f)?;
                let mut cx = Cx::default();
                match self.ev(&mut cx, env, &args[0]) {
                    Ok(val) if let Some(k) = self.const_cv(&val) => {
                        p.push(Step::Key(k));
                        Some((v, p))
                    }
                    _ => None,
                }
            }
            Ast::Field(r, f) => {
                let (v, mut p) = self.state_path(env, r)?;
                p.push(Step::Field(f.clone()));
                Some((v, p))
            }
            _ => None,
        }
    }

    fn const_int(&self, env: &Env<'a>, a: &'a Ast) -> Option<i64> {
        let mut cx = Cx::default();
        match self.ev(&mut cx, env, a) {
            Ok(V::C(Value::Int(i))) => Some(i),
            _ => None,
        }
    }

    /// Whether `a` is TRUE in every state, so as a CONSTRAINT conjunct it neither prunes nor errs
    pub(crate) fn const_true(&self, env: &Env<'a>, a: &'a Ast) -> bool {
        let mut cx = Cx::default();
        matches!(self.ev(&mut cx, env, a), Ok(V::C(Value::Bool(true))))
    }

    /// A bound `path op c` (or `c op path`, or on `Len(path)` or `Cardinality(path)`) as
    /// (path, what it bounds, lo, hi)
    pub(crate) fn bound_atom(&self, env: &Env<'a>, a: &'a Ast) -> Option<BoundAtom> {
        let Ast::Bin(op, l, r) = a else { return None };
        let flip = |op: &str| match op {
            "<=" | "=<" | "\\leq" => ">=",
            "<" => ">",
            ">=" | "\\geq" => "<=",
            ">" => "<",
            _ => "",
        };
        let (side, op, c) = match (self.const_int(env, r), self.const_int(env, l)) {
            (Some(c), _) => (&**l, *op, c),
            (None, Some(c)) => (&**r, flip(op), c),
            _ => return None,
        };
        let (path, is_len) = match side {
            Ast::Apply(n, args) if n == "Len" && args.len() == 1 => {
                (self.state_path(env, &args[0])?, Measure::Len)
            }
            Ast::Apply(n, args) if n == "Cardinality" && args.len() == 1 => {
                (self.state_path(env, &args[0])?, Measure::Card)
            }
            _ => (self.state_path(env, side)?, Measure::Value),
        };
        let (lo, hi) = match op {
            "<=" | "=<" | "\\leq" => (None, Some(c)),
            "<" => (None, Some(c - 1)),
            ">=" | "\\geq" => (Some(c), None),
            ">" => (Some(c + 1), None),
            _ => return None,
        };
        Some((path, is_len, lo, hi))
    }

    /// Tightens a type by one bound, from a CONSTRAINT or an invariant as `edge` says. At a
    /// tie the CONSTRAINT's bound wins, as a state past it is pruned rather than stopping the
    /// run. Under `cap_room` a CONSTRAINT's length bound gives the sequence room for one
    /// element more and stays a conjunct
    pub(crate) fn apply_bound(
        types: &mut [(String, Ty)],
        (var, path): &(String, Vec<Step>),
        is_len: Measure,
        (lo, hi): (Option<i64>, Option<i64>),
        edge: Edge,
        cap_room: bool,
    ) -> Applied {
        let from_constraint = edge.is_constraint();
        let Some((_, t)) = types.iter_mut().find(|(n, _)| n == var) else {
            return Applied::No;
        };
        // a constraint on a field a variant record may lack stays a constraint, evaluated as
        // TLC evaluates it, rather than a bound that skips the values lacking the field
        if from_constraint && t.reads_variant(path) {
            return Applied::No;
        }
        let Ok(t) = t.at_mut(path) else {
            return Applied::No;
        };
        match (t, is_len) {
            (Ty::Seq { elem, cap, cap_c }, Measure::Len) => {
                let Some(h) = hi else { return Applied::No };
                if h < 0 {
                    return Applied::No;
                }
                // an invariant's bound leaves room for one element more, as a sparse set's
                // does below, so a successor that grows past it is encoded and reported as
                // violating it rather than stopping the run as an overflow. Where that room
                // alone would push the sequence past what the encoding holds, the bound itself
                // is the cap, and such a successor stops the run as an overflow. A sequence the
                // invariant keeps empty gets no room either: room would type elements no state
                // holds, which a SYMMETRY must then map (specs/regress/SymEmptySeq.tla)
                let wide = |n: usize| {
                    elem.width().is_ok_and(|w| {
                        (n as u64)
                            .checked_mul(u64::from(w))
                            .and_then(|b| b.checked_add(u64::from(ty::clog2(n as u128 + 1))))
                            .is_none_or(|b| b > u64::from(ty::MAX_SEQ_BITS))
                    })
                };
                // with room for one element past a CONSTRAINT's cap, a successor the CONSTRAINT
                // prunes is staged whole, so what TLC checks on it reads every element; the
                // CONSTRAINT is then evaluated on it, as a sparse set's is
                let cap_room = from_constraint && cap_room;
                let h = h as usize;
                // a bound past any sequence the encoding holds, such as `Len(s) <= 2^30`,
                // gives no cap: the sequence is encoded as one without a bound, which a longer
                // value overflows and widens, and the bound stays a check. A smaller bound too
                // wide for 16 words is the cap, and the layout refuses it
                if h > ty::MAX_SEQ_LEN {
                    return Applied::No;
                }
                let room = if cap_room {
                    h + 1
                } else if from_constraint || h == 0 || wide(h + 1) {
                    h
                } else {
                    h + 1
                };
                if cap.is_none_or(|c| room < c || (room == c && from_constraint)) {
                    *cap = Some(room);
                    *cap_c = from_constraint;
                }
                if cap_room {
                    Applied::Checked
                } else {
                    Applied::Bound
                }
            }
            // the bound leaves room for one member more, so a successor that grows past it is
            // encoded: an invariant's bound reports it as violated, and a CONSTRAINT's stays a
            // conjunct evaluated on it, after the invariants TLC checks on every successor. A
            // successor past even that room stops the run as an overflow, never pruned unseen
            (Ty::Sparse { cap, .. }, Measure::Card) => {
                let Some(h) = hi else { return Applied::No };
                if h < 0 {
                    return Applied::No;
                }
                let room = h as usize + 1;
                if cap.is_none_or(|c| room < c) {
                    *cap = Some(room);
                }
                if from_constraint {
                    Applied::Checked
                } else {
                    Applied::Bound
                }
            }
            (
                Ty::Int {
                    lo: l,
                    hi: h,
                    lo_e,
                    hi_e,
                },
                Measure::Value,
            ) => {
                // a bound guessed from Init's values gives way to any stated one
                if let Some(x) = lo
                    && (lo_e.is_guess() || l.is_none_or(|y| x > y || (x == y && from_constraint)))
                {
                    *l = Some(x);
                    *lo_e = edge.clone();
                }
                if let Some(x) = hi
                    && (hi_e.is_guess() || h.is_none_or(|y| x < y || (x == y && from_constraint)))
                {
                    *h = Some(x);
                    *hi_e = edge;
                }
                Applied::Bound
            }
            _ => Applied::No,
        }
    }
}

pub(crate) fn describe(t: &Ty) -> String {
    match t {
        Ty::Dyn => "interned handle (any value)".into(),
        Ty::Int { lo, hi, lo_e, hi_e } => format!(
            "{}{}..{}{}",
            if lo_e.is_constraint() { "[c]" } else { "" },
            lo.map_or("?".into(), |x| x.to_string()),
            hi.map_or("?".into(), |x| x.to_string()),
            if hi_e.is_constraint() { "[c]" } else { "" }
        ),
        Ty::Bool => "BOOLEAN".into(),
        Ty::Enum(u) => format!("enum of {}", u.len()),
        Ty::Rec(fs) => format!(
            "[{}]",
            fs.iter()
                .map(|(n, t)| format!("{n}: {}", describe(t)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Ty::Var { shapes, fields } => {
            let (atoms, recs): (Vec<&Value>, Vec<&Value>) =
                shapes.list.iter().partition(|sh| ty::is_atom_shape(sh));
            let recs = format!(
                "one of {} records [{}]",
                recs.len(),
                fields
                    .iter()
                    .map(|(n, t)| format!("{n}: {}", describe(t)))
                    .collect::<Vec<_>>()
                    .join(", ")
            );
            if atoms.is_empty() {
                recs
            } else {
                let atoms: Vec<String> = atoms.iter().map(|a| a.to_string()).collect();
                format!("{recs} or {}", atoms.join(", "))
            }
        }
        Ty::Fun(kv) => {
            let first = kv.first().map(|(_, t)| describe(t)).unwrap_or_default();
            if kv.iter().all(|(_, t)| describe(t) == first) {
                format!("[{} keys -> {first}]", kv.len())
            } else {
                format!(
                    "[{}]",
                    kv.iter()
                        .map(|(k, t)| format!("{k}: {}", describe(t)))
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        }
        Ty::Set(u) => format!("subset of {} values", u.len()),
        Ty::Sparse { elem, cap } => format!(
            "sparse set of {} cap {}",
            describe(elem),
            cap.map_or("?".into(), |c| c.to_string())
        ),
        Ty::Seq { elem, cap, cap_c } => format!(
            "Seq({}) cap {}{}",
            describe(elem),
            cap.map_or("?".into(), |c| c.to_string()),
            if *cap_c { "[c]" } else { "" }
        ),
        Ty::Map { keys, val } => format!(
            "function over a subset of {} keys -> {}",
            keys.len(),
            describe(val)
        ),
    }
}

/// The type of `v \in SUBSET Seq(S)` when invariant conjuncts `\A x \in v : Len(x) op k`
/// bound its members' lengths: a bitset over the sequences of S of those lengths. A member
/// outside them cannot be encoded and stops the run, as for any bound an invariant gives
pub(crate) fn bounded_seq_subset<'a>(
    g: &Gen<'a>,
    inv_conj: &[(&'a Ast, Env<'a>)],
    v: &str,
    s: &Value,
) -> crate::univ::R<Option<Ty>> {
    let Value::Lazy(sub) = s else { return Ok(None) };
    let univ::Lazy::Subset(Value::Lazy(seq)) = &**sub else {
        return Ok(None);
    };
    let univ::Lazy::Seq(elem) = &**seq else {
        return Ok(None);
    };
    let (mut lo, mut hi) = (0i64, None::<i64>);
    for (a, env) in inv_conj {
        let Ast::Quant(true, bounds, body) = a else {
            continue;
        };
        let [b] = bounds.as_slice() else { continue };
        let ([x], false, Ast::Ident(set)) = (b.names.as_slice(), b.tuple, &b.set) else {
            continue;
        };
        if set != v || stage::lookup(env, v).is_some() {
            continue;
        }
        let is_len = |a: &Ast| matches!(a, Ast::Apply(n, xs) if n == "Len" && matches!(xs.as_slice(), [Ast::Ident(y)] if y == x));
        let Some((l2, h2)) = int_bound(g, env, body, is_len) else {
            continue;
        };
        lo = lo.max(l2.unwrap_or(0));
        hi = match (hi, h2) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
    }
    let Some(hi) = hi else { return Ok(None) };
    // every length up to hi is staged, so a bound past what a bitset can hold is refused first
    if hi > ty::MAX_SET_BITS as i64 {
        return Err(format!(
            "{v}: its members' lengths reach {hi}, past the {} a bitset can hold",
            ty::MAX_SET_BITS
        )
        .into());
    }
    let es = elem.elems()?;
    let mut all = Vec::new();
    let mut layer: Vec<Vec<Value>> = vec![vec![]];
    for n in 0..=hi {
        if n >= lo {
            all.extend(layer.iter().map(|t| Value::tuple_entries(t.clone())));
        }
        if n == hi {
            break;
        }
        if all.len() > ty::MAX_SET_BITS || layer.len() * es.len() > ty::MAX_SET_BITS {
            return Err(format!(
                "{v}: the sequences its members' length bounds allow are over {} values",
                ty::MAX_SET_BITS
            )
            .into());
        }
        layer = layer
            .iter()
            .flat_map(|t| {
                es.iter().map(move |x| {
                    let mut t = t.clone();
                    t.push(x.clone());
                    t
                })
            })
            .collect();
    }
    Ty::of_set(
        &g.order,
        &g.order
            .tracker
            .describe(univ::Lazy::Subset(Value::stage_listed(all))),
    )
    .map(Some)
}

/// Types the value at each key of `v`, whose type `t` Init's functions on one domain gave, by
/// invariant conjuncts `v[k] \in S`, such as the ones `\A x \in D : v[x] \in S` unrolls to:
/// that value is in S in every explored state, as `v \in [D -> S]` would claim, while the
/// domain stays the one Init gave, so a step that changes it still stops the run as an
/// overflow. Whether any key was typed
pub(crate) fn typed_by_key<'a>(
    g: &Gen<'a>,
    inv_conj: &[(&'a Ast, Env<'a>)],
    v: &str,
    t: &mut Ty,
) -> bool {
    let Ty::Fun(kv) = t else { return false };
    let mut typed = false;
    for (a, env) in inv_conj {
        let Ast::Bin(op @ ("\\in" | "\\subseteq"), l, r) = a else {
            continue;
        };
        let Ast::App(f, args) = &**l else { continue };
        let ([k], Ast::Ident(n)) = (args.as_slice(), &**f) else {
            continue;
        };
        if n != v || stage::lookup(env, v).is_some() {
            continue;
        }
        let mut cx = Cx::default();
        let (Ok(kv_v), Ok(sv_v)) = (g.ev(&mut cx, env, k), g.ev(&mut cx, env, r)) else {
            continue;
        };
        let (Some(k), Some(s)) = (g.const_cv(&kv_v), g.const_cv(&sv_v)) else {
            continue;
        };
        let s = match *op {
            "\\subseteq" => g.order.tracker.describe(univ::Lazy::Subset(s)),
            _ => s,
        };
        // a set with no encoding of its own leaves the value to Init and Next, as for `v \in S`,
        // and so does a SUBSET infinite in its integers, whose fixed room would replace the
        // type Init's values and Next's stores give that key
        let (Some((_, kt)), Ok(mut st)) = (
            kv.iter_mut().find(|(d, _)| *d == k),
            Ty::of_set(&g.order, &s),
        ) else {
            continue;
        };
        if st.holds_open_sparse() {
            continue;
        }
        st.claimed(&format!("{v}[{k}]"));
        *kt = st;
        typed = true;
    }
    typed
}

/// The bounds comparison `a` gives the term `is_t` picks out, `t op k` or `k op t` with `k` a
/// constant integer: a lower bound, an upper bound, or both
pub(crate) fn int_bound<'a>(
    g: &Gen<'a>,
    env: &Env<'a>,
    a: &'a Ast,
    is_t: impl Fn(&Ast) -> bool,
) -> Option<(Option<i64>, Option<i64>)> {
    let Ast::Bin(op, l, r) = a else { return None };
    let (op, k) = match (is_t(l), is_t(r)) {
        (true, false) => (*op, &**r),
        (false, true) => (
            match *op {
                "<" => ">",
                ">" => "<",
                "<=" | "=<" | "\\leq" => ">=",
                ">=" | "\\geq" => "<=",
                o => o,
            },
            &**l,
        ),
        _ => return None,
    };
    let Ok(V::C(Value::Int(k))) = g.ev(&mut Cx::default(), env, k) else {
        return None;
    };
    Some(match op {
        "<" => (None, Some(k - 1)),
        "<=" | "=<" | "\\leq" => (None, Some(k)),
        ">" => (Some(k + 1), None),
        ">=" | "\\geq" => (Some(k), None),
        "=" => (Some(k), Some(k)),
        _ => return None,
    })
}

/// The type of `v \in SUBSET [f1 : S1, ...]` with some `Si` Int or Nat, when invariant
/// conjuncts `\A x \in v : lo <= x.fi /\ x.fi <= hi` bound such fields: a bitset over the
/// records whose fields lie in those bounds when each such field has both and spans fewer
/// values than a bitset holds, and otherwise a sparse set whose members' fields take the bounds
/// found, `close` giving an open side `--int-bits` bits. A member outside them cannot be encoded
/// and stops the run, as for any bound an invariant gives. None when no conjunct bounds such a
/// field, which leaves the type to `Ty::of_set`
pub(crate) fn bounded_rec_subset<'a>(
    g: &Gen<'a>,
    inv_conj: &[(&'a Ast, Env<'a>)],
    v: &str,
    s: &Value,
) -> crate::univ::R<Option<Ty>> {
    let Value::Lazy(sub) = s else { return Ok(None) };
    let univ::Lazy::Subset(Value::Lazy(rs)) = &**sub else {
        return Ok(None);
    };
    let univ::Lazy::RecSet(fields) = &**rs else {
        return Ok(None);
    };
    // each unbounded integer field with the bounds found for it so far
    let mut bounds: BTreeMap<&str, (Option<i64>, Option<i64>)> = BTreeMap::new();
    for (f, set) in fields {
        match set {
            Value::Lazy(x) if matches!(**x, univ::Lazy::Int) => {
                bounds.insert(f, (None, None));
            }
            Value::Lazy(x) if matches!(**x, univ::Lazy::Nat) => {
                bounds.insert(f, (Some(0), None));
            }
            _ => {}
        }
    }
    if bounds.is_empty() {
        return Ok(None);
    }
    for (a, env) in inv_conj {
        let Ast::Quant(true, qb, body) = a else {
            continue;
        };
        let [b] = qb.as_slice() else { continue };
        let ([x], false, Ast::Ident(set)) = (b.names.as_slice(), b.tuple, &b.set) else {
            continue;
        };
        if set != v || stage::lookup(env, v).is_some() {
            continue;
        }
        // an infix chain nests to the left, so collect the conjuncts at every depth
        fn conjuncts<'b>(a: &'b Ast, out: &mut Vec<&'b Ast>) {
            match a {
                Ast::Label(x) => conjuncts(x, out),
                Ast::And(xs) => xs.iter().for_each(|x| conjuncts(x, out)),
                e => out.push(e),
            }
        }
        let mut atoms = Vec::new();
        conjuncts(body, &mut atoms);
        for atom in atoms {
            for (f, (lo, hi)) in bounds.iter_mut() {
                let is_field = |a: &Ast| matches!(a, Ast::Field(r, n) if n == f && matches!(&**r, Ast::Ident(y) if y == x));
                let Some((l2, h2)) = int_bound(g, env, atom, is_field) else {
                    continue;
                };
                *lo = match (*lo, l2) {
                    (Some(a), Some(b)) => Some(a.max(b)),
                    (a, b) => a.or(b),
                };
                *hi = match (*hi, h2) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (a, b) => a.or(b),
                };
            }
        }
    }
    let open = |f: &str| match fields.iter().find(|(n, _)| n == f) {
        Some((_, Value::Lazy(x))) if matches!(**x, univ::Lazy::Int) => (None, None),
        _ => (Some(0), None),
    };
    if bounds.iter().all(|(f, b)| *b == open(f)) {
        return Ok(None);
    }
    let listable = bounds.values().all(|b| match b {
        (Some(lo), Some(hi)) => hi
            .checked_sub(*lo)
            .is_some_and(|d| d < ty::MAX_SET_BITS as i64),
        _ => false,
    });
    if !listable {
        let elem = Ty::of_set(&g.order, &Value::Lazy(rs.clone()))?;
        let Ty::Rec(mut fs) = elem else {
            unreachable!("a record set types as a record")
        };
        for (f, t) in &mut fs {
            if let Some((lo, hi)) = bounds.get(f.as_str()) {
                *t = Ty::Int {
                    lo: *lo,
                    hi: *hi,
                    lo_e: Edge::Encoding,
                    hi_e: Edge::Encoding,
                };
            }
        }
        return Ok(Some(Ty::Sparse {
            elem: Box::new(Ty::Rec(fs)),
            cap: None,
        }));
    }
    let mut listed = Vec::new();
    for (f, set) in fields {
        listed.push((
            f.clone(),
            match bounds.get(f.as_str()) {
                None => set.clone(),
                Some((Some(lo), Some(hi))) => {
                    Value::stage_listed((*lo..=*hi).map(Value::Int).collect())
                }
                Some(_) => unreachable!("every field is bounded on both sides"),
            },
        ));
    }
    let base = g.order.tracker.describe(univ::Lazy::RecSet(listed));
    Ty::of_set(
        &g.order,
        &g.order.tracker.describe(univ::Lazy::Subset(base)),
    )
    .map(Some)
}

/// The name `Ty::claimed` gives the leaf at `path`
pub(crate) fn leaf_name((var, path): &(String, Vec<Step>)) -> String {
    let mut out = var.clone();
    for s in path {
        match s {
            Step::Key(k) => out.push_str(&format!("[{k}]")),
            Step::Field(f) => out.push_str(&format!(".{f}")),
        }
    }
    out
}

/// The layout name of the VIEW's value, which no TLA+ variable can take
pub(crate) const VIEW_PATH: &str = "(VIEW)";

/// The view of `n` when it fails on every state, which TLC reports only once it fingerprints
/// a state the constraints keep: such a state fails `view_ok`, and the one bit is never read
pub(crate) fn failing_view(
    n: &str,
    why: &str,
    notes: &mut Vec<String>,
) -> Result<(ViewCode, String)> {
    notes.push(format!(
        "VIEW {n}: evaluating it fails on every state ({why})"
    ));
    let t = Ty::Bool;
    let line = format!("VIEW {n}: {}", describe(&t));
    let mut layout =
        Layout::build(&[(VIEW_PATH.to_string(), t)]).map_err(|m| eyre!("VIEW {n}: {m}"))?;
    let (_, lay) = layout.vars.pop().expect("the view's one layout entry");
    Ok((
        ViewCode {
            name: n.to_string(),
            stmts: Vec::new(),
            ok: false.into(),
            writes: Vec::new(),
            words: 1,
            one_word: true,
            lay,
            fn_always: Vec::new(),
            fn_cond: Vec::new(),
        },
        line,
    ))
}

/// How TLC's startup `deepNormalize()` and runtime `fingerPrint()` treat a constant-level
/// `VIEW` expression whose lazy set constructors may fold to `{}` during staging
#[derive(Clone, Copy, PartialEq, Eq)]
enum ViewNorm {
    /// TLC's startup `deepNormalize()` succeeds, so TLC rejects the constant VIEW (exit 151)
    Normalizes,
    /// `deepNormalize()` fails (so TLC keeps the VIEW as an expression and does not exit 151),
    /// while runtime `fingerPrint()` still succeeds (e.g. `{FALSE, 1} \X {}`)
    DeepNormalizeOnly,
    /// Both `deepNormalize()` and runtime `fingerPrint()` fail (e.g. `{y \in {FALSE, 1} : FALSE}`)
    FailsFingerprint,
}

impl ViewNorm {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::FailsFingerprint, _) | (_, Self::FailsFingerprint) => Self::FailsFingerprint,
            (Self::DeepNormalizeOnly, _) | (_, Self::DeepNormalizeOnly) => Self::DeepNormalizeOnly,
            (Self::Normalizes, Self::Normalizes) => Self::Normalizes,
        }
    }
}

/// Checks lazy TLC set/composite expressions in a constant-level VIEW `a` whose unnormalizable
/// operands staging may have eagerly folded away (such as `({FALSE, 1} \X {}) \cup {}`,
/// `SUBSET ({FALSE, 1} \X {})`, `UNION {{FALSE, 1} \X {}}`, or `{y \in {FALSE, 1} : FALSE}`)
fn view_lazy_norm<'a>(g: &Gen<'a>, env: &Env<'a>, a: &'a Ast, depth: usize) -> ViewNorm {
    if depth > 64 {
        return ViewNorm::Normalizes;
    }
    let eval_c = |x: &'a Ast| -> Option<Value> {
        let mut cx = Cx::on("s");
        // a lazy set, such as a product, is the constant it stands for
        match g.ev(&mut cx, env, x) {
            Ok(v) if cx.checks.is_empty() => g.const_cv(&v),
            _ => None,
        }
    };
    let check_lazy_operand = |x: &'a Ast| -> ViewNorm {
        let from_cv = match eval_c(x) {
            Some(c) if <Gen>::unnormalizable(&c) => {
                if <Gen>::printable(&c) {
                    ViewNorm::DeepNormalizeOnly
                } else {
                    ViewNorm::FailsFingerprint
                }
            }
            _ => ViewNorm::Normalizes,
        };
        from_cv.join(view_lazy_norm(g, env, x, depth + 1))
    };
    match a {
        Ast::Ident(n) => {
            if let Some(b) = stage::lookup(env, n) {
                return match b {
                    stage::Bind::Lazy(body, e2, _) => view_lazy_norm(g, e2, body, depth + 1),
                    _ => ViewNorm::Normalizes,
                };
            }
            if g.consts.contains_key(n.as_str()) {
                return ViewNorm::Normalizes;
            }
            let r = g.subst.get(n.as_str()).map_or(n.as_str(), String::as_str);
            if g.consts.contains_key(r) {
                return ViewNorm::Normalizes;
            }
            match g.defs.get(r).copied() {
                Some(d) if d.params.is_empty() => view_lazy_norm(g, &None, &d.body, depth + 1),
                _ => ViewNorm::Normalizes,
            }
        }
        Ast::If(cond, then_a, else_a) => match eval_c(cond) {
            Some(Value::Bool(true)) => view_lazy_norm(g, env, then_a, depth + 1),
            Some(Value::Bool(false)) => view_lazy_norm(g, env, else_a, depth + 1),
            _ => ViewNorm::Normalizes,
        },
        Ast::Let(defs, body) => {
            let e = g.bind_let(env, defs);
            view_lazy_norm(g, &e, body, depth + 1)
        }
        Ast::Prefix("SUBSET" | "UNION", x) => check_lazy_operand(x),
        Ast::Bin("\\cup" | "\\", l, r) => check_lazy_operand(l).join(check_lazy_operand(r)),
        Ast::SetFilter(b, _) => check_lazy_operand(&b.set),
        Ast::SetEnum(xs) | Ast::Tuple(xs) | Ast::Product(xs) => {
            xs.iter().fold(ViewNorm::Normalizes, |acc, x| {
                acc.join(view_lazy_norm(g, env, x, depth + 1))
            })
        }
        Ast::Record(fs) | Ast::RecordSet(fs) => {
            fs.iter().fold(ViewNorm::Normalizes, |acc, (_, x)| {
                acc.join(view_lazy_norm(g, env, x, depth + 1))
            })
        }
        Ast::FuncSet(d, c) => {
            view_lazy_norm(g, env, d, depth + 1).join(view_lazy_norm(g, env, c, depth + 1))
        }
        _ => ViewNorm::Normalizes,
    }
}

/// The cfg's VIEW `n`, defined as `body`, staged over `s` and packed into words of its own,
/// with its type's line for the generated file's header. The type is the one `Gen::view_ty`
/// derives from the staged value, so every view a state can have is encoded and none widens.
/// `kept` is whether TLC keeps the view a definition rather than its constant value: a
/// numeral or string literal, or a definition the cfg substitutes for `n`, which TLC accepts
/// even when it is constant-level
pub(crate) fn view_code<'a>(
    g: &Gen<'a>,
    n: &str,
    body: &'a Ast,
    kept: bool,
    (int_bits, seq_words): (u32, Option<u32>),
    notes: &mut Vec<String>,
) -> Result<(ViewCode, String)> {
    // keep global normalization state untouched while staging VIEW before Init runs; the
    // bindings VIEW normalizes are promoted once Init actually fingerprints a state
    let fn_snap = g.snap_fn_norms();
    let mut cx = Cx::on("s");
    let ev = g.ev(&mut cx, &None, body);
    g.restore_fn_norms(fn_snap);
    let v = match ev {
        // TLC evaluates a constant-level view once at startup (`processConstantDefns`) and calls
        // `deepNormalize()`; only when that succeeds does TLC replace the definition by its value
        // and reject it as a constant. When `deepNormalize()` fails (e.g. `{<<1>>, <<TRUE>>}` or
        // `{FALSE, 1} \X {}`), TLC keeps it as an expression and fingerprints it per state:
        // `{<<1>>, <<TRUE>>}` fails `fingerprint_fails` (exit 75), while `{FALSE, 1} \X {}`
        // enumerates to `{}` and passes (exit 0)
        Ok(v)
            if cx.checks.is_empty()
                && !above_constant(g, body)
                && let Some(c) = g.const_cv(&v) =>
        {
            let norm = if <Gen>::unnormalizable(&c) {
                if <Gen>::printable(&c) {
                    ViewNorm::DeepNormalizeOnly
                } else {
                    ViewNorm::FailsFingerprint
                }
            } else {
                view_lazy_norm(g, &None, body, 0)
            };
            match norm {
                ViewNorm::Normalizes if !kept => {
                    return Err(config_error(format!(
                        "VIEW {n} is a constant, and TLC rejects such a view (\"The view function {n} cannot be a constant\")"
                    )));
                }
                ViewNorm::FailsFingerprint => {
                    return failing_view(n, "TLC cannot normalize its value", notes);
                }
                ViewNorm::Normalizes | ViewNorm::DeepNormalizeOnly => {
                    if !<Gen>::printable(&c) {
                        return failing_view(n, "TLC cannot fingerprint its value", notes);
                    }
                    V::C(c)
                }
            }
        }
        Ok(v) if <Gen>::fingerprint_fails(&v) => {
            return failing_view(n, "TLC cannot fingerprint its value", notes);
        }
        Ok(v) => v,
        Err(m) if m.is_tlc_error() => {
            return failing_view(n, m.message(), notes);
        }
        Err(m) => bail!("VIEW {n}: {m}"),
    };
    let mut t = g.view_ty(&v).ok_or(eyre!(
        "VIEW {n}: its value has no packed type to fingerprint"
    ))?;
    // TLC raises the error on just the states holding such a set; `view_ok` does not check it
    if <Gen>::ty_may_fail(&t) {
        bail!(
            "VIEW {n}: its value can be a set of values TLC cannot order, such as {{TRUE, 1}}, which TLC fails to fingerprint on the states holding one; such a view is not supported"
        );
    }
    t.close(int_bits, seq_words, None, VIEW_PATH, notes)
        .map_err(|m| eyre!("VIEW {n}: {m}"))?;
    let line = format!("VIEW {n}: {}", describe(&t));
    let mut layout =
        Layout::build(&[(VIEW_PATH.to_string(), t)]).map_err(|m| eyre!("VIEW {n}: {m}"))?;
    let (words, one_word) = (layout.words, layout.words == 1 && layout.used_bits(0) < 64);
    let (_, mut lay) = layout.vars.pop().expect("the view's one layout entry");
    // leaf ids past the state's, so `write_lay` never takes a view leaf for the state leaf a
    // value was read from and skips writing it
    let mut ps = Vec::new();
    for (_, l) in &g.layout.as_ref().expect("the state's layout").vars {
        l.positions(&mut ps);
    }
    lay.shift_ids(ps.iter().map(|p| p.id + 1).max().unwrap_or(0));
    let mut writes = Vec::new();
    // the view's type admits no value TLC fails to fingerprint, checked above
    g.write_lay(&mut cx, &lay, &v, stage::Store::Scratch, &mut writes)
        .map_err(|m| eyre!("VIEW {n}: {m}"))?;
    // cached functions returned in the VIEW value or normalized while evaluating it are
    // normalized whenever TLC fingerprints a state under this VIEW
    let mut fn_always = Vec::new();
    let mut fn_cond = Vec::new();
    for (id, c) in cx.fn_origins.flatten() {
        if c {
            fn_cond.push(id);
        } else {
            fn_always.push(id);
        }
    }
    if let Some(norms) = cx.fn_norms.as_deref() {
        for (id, rec) in norms {
            if rec.sure.iter().any(|p| p.is_empty()) {
                fn_always.push(id.clone());
            } else {
                fn_cond.push(id.clone());
            }
        }
    }
    // any check failing is an error TLC raises evaluating the view, or a value its encoding
    // cannot hold; either stops the run
    let ok: Vec<Root> = cx.checks.iter().map(|(c, _)| Root::from(c)).collect();
    Ok((
        ViewCode {
            name: n.to_string(),
            stmts: cx.stmts.into_vec(),
            ok: if ok.is_empty() {
                stage::Cond::Const(true)
            } else {
                Root::combine(&ok, BinOp::And).into()
            },
            writes,
            words,
            one_word,
            lay,
            fn_always,
            fn_cond,
        },
        line,
    ))
}

/// The constant set an invariant conjunct confines `v` to: `v \in S` gives S, `v \subseteq S`
/// gives SUBSET S, `v = e` gives {e}, and a disjunction of those gives their union
pub(crate) fn type_set<'a>(g: &Gen<'a>, env: &Env<'a>, v: &str, a: &'a Ast) -> Option<Value> {
    let is_v = |l: &Ast| matches!(l, Ast::Ident(x) if x == v);
    let mut cx = Cx::default();
    match a {
        Ast::Bin("\\in", l, r) if is_v(l) => {
            g.ev(&mut cx, env, r).ok().and_then(|x| g.const_cv(&x))
        }
        Ast::Bin("\\subseteq", l, r) if is_v(l) => g
            .ev(&mut cx, env, r)
            .ok()
            .and_then(|x| g.const_cv(&x))
            .map(|s| g.order.tracker.describe(univ::Lazy::Subset(s))),
        Ast::Bin("=", l, r) if is_v(l) => g
            .ev(&mut cx, env, r)
            .ok()
            .and_then(|x| g.const_cv(&x))
            .map(|x| Value::stage_listed(vec![x])),
        Ast::Or(xs) => {
            let mut out = Vec::new();
            for x in xs {
                // every disjunct must confine v, or the union is not a bound
                out.extend(type_set(g, env, v, x)?.elems().ok()?);
            }
            Some(Value::stage_listed(out))
        }
        _ => None,
    }
}

/// A state variable stored in the CPU arena
pub struct InternedVar {
    /// The declared variable
    pub name: String,
    /// Why generation selected an arena handle
    pub reason: String,
    /// The limit that admits the original packed build, only for size retries
    pub packed_mb: Option<usize>,
}
