//! The verifier: the one constructor of an executable model
//!
//! A [`Module`] is data: built by a generator, read from a file, edited by a test. Backends
//! never take one. [`verify`] checks a module once, at the boundary, and gives a
//! [`VerifiedModule`]: every expression carries the type its operands give it, every call
//! names a function of its arguments' types and passes, every sink call goes to a sink of the
//! protocol its function takes, and a model's trace walks ([`crate::traced`]) are written into
//! it from its slot functions, so every backend runs the same walk
//!
//! A module's purpose is part of its type. A [`VerifiedModule`] (`Verified<VerdictReady>`)
//! keeps every check TLC makes, including those on the states a CONSTRAINT prunes, so a
//! search may report a verdict from it. A [`ProbeModule`] (`Verified<Probe>`) may have left
//! those checks out, for a run that only counts or assembles, and no verdict runner accepts
//! it. A verdict-ready module serves as a probe too ([`From`])
//!
//! [`GpuModule`] narrows a verified module to what the GPU emitters translate: no call of the
//! checker's runtime, the interned-value arena or a trace decoder's visitor in any function a
//! kernel reaches, which [`GpuModule::try_from`] refuses with the blocker the generator would
//! give

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::marker::PhantomData;
use std::ops::Deref;

use crate::build::visit_reachable;
use crate::gpu::{Blocker, Kind, PRUNED_HINT};
use crate::ir::{
    Arg, BinOp, Block, ConstVal, Expr, ExprKind, Func, HostFn, Int, Intrinsic, Liveness, Module,
    Pass, Place, SinkCall, SinkProtocol, Stmt, Ty, UnOp,
};
use crate::traced::{self, SlotShape, TraceWalk};

/// Why a module is not an executable model
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// A module for a verdict whose lowering left out the checks on the states its CONSTRAINT
    /// or ACTION_CONSTRAINT prunes, which TLC still makes
    DroppedPrunedChecks,
    /// A module for a verdict whose lowering left out an INVARIANT or PROPERTY TLC checks
    DroppedChecks,
    /// A module that is no well-formed model: `item` names the function or constant at fault,
    /// or is [`MODULE`] for the module as a whole
    Malformed { item: String, reason: String },
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            VerifyError::DroppedPrunedChecks => f.write_str(
                "the model checks pruned states but was lowered without those checks, which a verdict needs",
            ),
            VerifyError::DroppedChecks => f.write_str(
                "the model was lowered without an INVARIANT or PROPERTY TLC checks, which a verdict needs",
            ),
            VerifyError::Malformed { item, reason } => write!(f, "{item}: {reason}"),
        }
    }
}

impl std::error::Error for VerifyError {}

impl From<VerifyError> for Blocker {
    fn from(e: VerifyError) -> Self {
        match e {
            VerifyError::DroppedPrunedChecks => Blocker::new(
                Kind::PrunedChecks,
                "the CONSTRAINT or ACTION_CONSTRAINT drops states that TLC still checks against the invariants and properties, and the lowering left those checks out",
                PRUNED_HINT,
            ),
            VerifyError::DroppedChecks => Blocker::new(
                Kind::UnsupportedConstruct,
                "the lowered model leaves out an INVARIANT or PROPERTY that TLC checks",
                "check it on the CPU, where the interpreter makes every check",
            ),
            e @ VerifyError::Malformed { .. } => Blocker::new(
                Kind::UnsupportedConstruct,
                format!("the lowered model does not verify: {e}"),
                "none in the spec: report it with the spec",
            ),
        }
    }
}

type R<T> = Result<T, String>;

/// The item a [`VerifyError::Malformed`] names for a fault of the module as a whole
pub const MODULE: &str = "the module";

/// The entry that replays what the ASSUMEs and Init printed and set, which only the host calls,
/// once before the search
const RT_START: &str = "rt_start";

pub(crate) fn malformed(item: &str) -> impl Fn(String) -> VerifyError + '_ {
    move |reason| VerifyError::Malformed {
        item: item.into(),
        reason,
    }
}

mod sealed {
    pub trait Sealed {}
}

/// What a verified module may be used for
pub trait Purpose: sealed::Sealed + Copy + fmt::Debug + PartialEq + 'static {
    /// Whether a module of this purpose keeps every check a verdict needs
    const VERDICT: bool;
}

/// A run that only counts or assembles, which may leave out the checks on pruned states
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Probe {}

/// A run that reports TLC's verdict: every check TLC makes is in the module
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VerdictReady {}

impl sealed::Sealed for Probe {}
impl sealed::Sealed for VerdictReady {}
impl Purpose for Probe {
    const VERDICT: bool = false;
}
impl Purpose for VerdictReady {
    const VERDICT: bool = true;
}

/// A module [`verify`] or [`verify_probe`] checked, with its trace walks; read-only, so what
/// was verified is what runs
#[derive(Clone, Debug, PartialEq)]
pub struct Verified<P: Purpose> {
    origin: Option<(
        warpspec_abi::wire::claim::StartupId,
        warpspec_abi::wire::claim::ArtifactId,
    )>,
    module: Module,
    entries: Entries,
    purpose: PhantomData<P>,
}

#[derive(Clone, Debug, PartialEq)]
enum Entries {
    Library,
    Slots(SlotShape),
    Runner(SlotShape),
}

impl Verified<VerdictReady> {
    /// The slot shape only when the complete runner ABI was verified
    pub fn runner_shape(&self) -> Result<&SlotShape, VerifyError> {
        match &self.entries {
            Entries::Runner(shape) => Ok(shape),
            Entries::Library | Entries::Slots(_) => {
                Err(malformed(MODULE)("missing runner metadata".into()))
            }
        }
    }
}

/// A module a verdict may come from
pub type VerifiedModule = Verified<VerdictReady>;

/// A module for a run that reports no verdict
pub type ProbeModule = Verified<Probe>;

impl<P: Purpose> Deref for Verified<P> {
    type Target = Module;

    fn deref(&self) -> &Module {
        &self.module
    }
}

impl<P: Purpose> Verified<P> {
    /// Attach the frozen startup to the executable, never to the cacheable IR
    pub fn with_startup(
        mut self,
        id: warpspec_abi::wire::claim::StartupId,
    ) -> Result<Self, String> {
        let digest = crate::wire::module_digest(&self.module)?;
        self.origin = Some((
            id,
            warpspec_abi::wire::claim::ArtifactId::from_hex(&digest)?,
        ));
        Ok(self)
    }

    /// Origin of this executable, absent for standalone IR
    pub fn origin(
        &self,
    ) -> Option<(
        warpspec_abi::wire::claim::StartupId,
        warpspec_abi::wire::claim::ArtifactId,
    )> {
        self.origin
    }

    /// The module, its trace walks among its functions
    pub fn module(&self) -> &Module {
        &self.module
    }

    /// The shape of its slot functions, for a model that has them; its trace walks are over
    /// these
    pub fn shape(&self) -> Option<&SlotShape> {
        match &self.entries {
            Entries::Library => None,
            Entries::Slots(shape) | Entries::Runner(shape) => Some(shape),
        }
    }

    /// The module as it was before verification, its trace walks taken out, for a caller that
    /// changes it and verifies it again
    pub fn into_module(self) -> Module {
        let mut m = self.module;
        m.funcs.retain(|f| !traced::is_generated(&f.name));
        m
    }

    /// The module, trace walks and all, for a backend that owns its copy
    pub fn into_executable(self) -> Module {
        self.module
    }

    /// The module with its liveness pass dropped for the reason `why`: a backend that cannot
    /// run the atoms still runs the safety search, which no liveness function is part of
    pub fn without_liveness(mut self, why: String) -> Self {
        self.origin = None;
        self.module.live = Liveness::Unsupported(why);
        self
    }
}

impl From<VerifiedModule> for ProbeModule {
    fn from(m: VerifiedModule) -> Self {
        Verified {
            origin: m.origin,
            module: m.module,
            entries: m.entries,
            purpose: PhantomData,
        }
    }
}

/// Verifies `m` for a run that reports a verdict: it must keep the checks on the states a
/// CONSTRAINT or ACTION_CONSTRAINT prunes when it has them
pub fn verify(m: Module) -> Result<VerifiedModule, VerifyError> {
    verify_as(m)
}

/// Verifies `m` for a run that reports no verdict, which may have left out the checks on
/// pruned states
pub fn verify_probe(m: Module) -> Result<ProbeModule, VerifyError> {
    verify_as(m)
}

fn verify_as<P: Purpose>(mut m: Module) -> Result<Verified<P>, VerifyError> {
    let err = malformed(MODULE);
    if P::VERDICT && m.meta.pruned_checks && !m.meta.pruned_lowered {
        return Err(VerifyError::DroppedPrunedChecks);
    }
    if P::VERDICT && m.meta.dropped_checks {
        return Err(VerifyError::DroppedChecks);
    }
    if m.meta.pruned_lowered && !m.meta.pruned_checks {
        return Err(err("meta.pruned_lowered without meta.pruned_checks".into()));
    }
    if m.meta
        .sites
        .iter()
        .enumerate()
        .any(|(i, site)| site.id as usize != i)
    {
        return Err(err(
            "fault site index disagrees with its table position".into()
        ));
    }
    if let Some(f) = m.all_funcs().find(|f| traced::is_generated(&f.name)) {
        return Err(malformed(&f.name)(
            "the name of a trace walk the verifier writes".into(),
        ));
    }
    if m.meta.words > 0 && !m.meta.init.len().is_multiple_of(m.meta.words as usize) {
        return Err(err(format!(
            "meta.init holds {} words, not whole states of {}",
            m.meta.init.len(),
            m.meta.words
        )));
    }
    // a model's walks are over its slot functions; a module without them (a library of
    // functions, or a model no trace reads) has none
    let shape = if m.func("enabled").is_some() || m.func("build").is_some() {
        Some(SlotShape::of(&m)?)
    } else {
        m.check_action_slots().map_err(&err)?;
        None
    };
    if let Some(shape) = &shape {
        m.funcs.extend(traced::walks(shape));
    }
    check_module(&m, shape.as_ref())?;
    let entries = if P::VERDICT && crate::build::declares_runner(&m.consts) {
        let shape = shape.ok_or_else(|| err("missing slot functions".into()))?;
        check_runner(&m, &shape)?;
        Entries::Runner(shape)
    } else {
        shape.map_or(Entries::Library, Entries::Slots)
    };
    Ok(Verified {
        origin: None,
        module: m,
        entries,
        purpose: PhantomData,
    })
}

// libraries need no search entries, but a lowered model must supply the whole host ABI
fn check_runner(m: &Module, shape: &SlotShape) -> Result<(), VerifyError> {
    let err = malformed(MODULE);
    if m.meta.layout.is_none()
        || !shape.family
        || !shape.has_fault
        || m.meta.tlc_action_ids.is_empty()
    {
        return Err(err(
            "missing layout, cursor, fault entry or action map".into()
        ));
    }
    crate::build::validate_meta_consts(&m.consts, &m.meta)
        .map_err(|(name, _)| malformed(&name)("constant disagrees with model metadata".into()))?;
    for c in crate::build::runner_metadata(&m.meta) {
        if !m.consts.contains(&c) {
            return Err(malformed(&c.name)(
                "missing or inconsistent runner table".into(),
            ));
        }
    }
    for (name, n) in [
        ("W", shape.words),
        ("SLOTS", m.meta.tlc_action_ids.len() as u64),
        ("FAM", shape.famw),
        ("MASK_WORDS", shape.mask_words),
    ] {
        if !m.consts.iter().any(|c| {
            c.name == name && c.ty == Ty::Int(Int::U64) && c.value == ConstVal::Int(n.into())
        }) {
            return Err(malformed(name)(
                "missing or inconsistent runner width".into(),
            ));
        }
    }
    if shape.mask_words != (m.meta.tlc_action_ids.len() as u64).div_ceil(64) {
        return Err(err("slot mask does not cover the action map".into()));
    }
    if m.meta.inv_eval_error != warpspec_abi::INV_EVAL_ERROR
        || m.meta.inv_overflow != warpspec_abi::INV_OVERFLOW
    {
        return Err(err("invariant flags disagree with the runner ABI".into()));
    }
    if m.meta.pruned_lowered
        && (m.meta.pruned_property != warpspec_abi::PRUNED_PROPERTY
            || m.meta.pruned_truncated != warpspec_abi::PRUNED_TRUNCATED)
    {
        return Err(err("pruned flags disagree with the runner ABI".into()));
    }
    let kept = usize::try_from(m.meta.init.len() as u64 / shape.words)
        .map_err(|_| err("initial state count overflow".into()))?;
    let initial = (kept as u64)
        .checked_add(m.meta.init_pruned.len() as u64)
        .ok_or_else(|| err("initial state count overflow".into()))?;
    if initial > m.meta.init_generated
        || ((!m.meta.init_at.is_empty() || !m.meta.init_pruned.is_empty())
            && m.meta.init_at.len() as u64 != initial)
        || m.meta
            .init_at
            .iter()
            .any(|&at| u64::from(at) >= m.meta.init_generated)
    {
        return Err(err(
            "initial state counts disagree with their positions".into()
        ));
    }
    if let Some(crate::ir::InitStop::Generation { fault, .. }) = &m.meta.init_stop
        && (fault.site != 0 || fault.raised == warpspec_abi::RaisedKind::Unknown)
    {
        return Err(err("invalid Init generation fault".into()));
    }
    let constraint_stop = matches!(m.meta.init_stop, Some(crate::ir::InitStop::Constraint(_)));
    if !m.meta.unkeyed_init.is_empty() || constraint_stop {
        use warpspec_abi::wire::claim::UnkeyedInit;
        let mut places = m
            .meta
            .init_at
            .iter()
            .take(kept)
            .copied()
            .map(u64::from)
            .collect::<Vec<_>>();
        if places.is_empty() {
            places.extend(0..kept as u64);
        }
        let mut stopped = false;
        let mut constraint = false;
        for row in &m.meta.unkeyed_init {
            let (at, state) = match row {
                UnkeyedInit::Pruned { at, state } => (u64::from(*at), state),
                UnkeyedInit::Constraint {
                    at, state, fault, ..
                } => {
                    let site = fault
                        .site
                        .checked_sub(1)
                        .and_then(|id| usize::try_from(id).ok())
                        .and_then(|id| m.meta.sites.get(id));
                    if u64::from(*at) + 1 != m.meta.init_generated
                        || fault.raised == warpspec_abi::RaisedKind::Unknown
                        || !site.is_some_and(|s| {
                            u64::from(s.id) + 1 == fault.site
                                && s.fault.stage() == warpspec_abi::FaultStage::Constraint
                                && s.fault.raised() == Some(fault.raised)
                        })
                    {
                        return Err(err("invalid initial constraint fault".into()));
                    }
                    constraint = true;
                    (u64::from(*at), state)
                }
                UnkeyedInit::View { at, state, fault } => {
                    if !m.meta.view
                        || u64::from(*at) + 1 != m.meta.init_generated
                        || fault.site != 0
                        || fault.raised == warpspec_abi::RaisedKind::Unknown
                    {
                        return Err(err("invalid initial VIEW fault".into()));
                    }
                    stopped = true;
                    (u64::from(*at), state)
                }
            };
            if state.len() as u64 != shape.words || at >= m.meta.init_generated {
                return Err(err("invalid unkeyed initial state".into()));
            }
            places.push(at);
        }
        places.sort_unstable();
        if constraint != constraint_stop
            || stopped != m.meta.view_init_error()
            || places.into_iter().ne(0..m.meta.init_generated)
        {
            return Err(err("incomplete initial states".into()));
        }
    }
    if !m.meta.init_pruned.is_empty() {
        let positions = (!m.meta.init_at.is_empty()).then_some(m.meta.init_at.as_slice());
        crate::meta::InitEvidence::parse(
            kept,
            positions,
            &m.meta.init_pruned,
            warpspec_abi::PrunedCodes::CANONICAL,
            m.meta.invariant_names.len(),
        )
        .map_err(|e| err(e.to_string()))?;
    }
    let word = Ty::Int(Int::U64);
    let code = Ty::Int(Int::U32);
    let state = (Pass::Ref, Ty::Array(Box::new(word.clone()), shape.words));
    let index = (Pass::Value, code.clone());
    let entry = |name: &str, funcs: &[Func], params: &[(Pass, Ty)], sink: bool, ret: &Ty| {
        let valid = funcs.iter().find(|f| f.name == name).is_some_and(|f| {
            f.sink == sink
                && &f.ret == ret
                && f.params.len() == params.len()
                && f.params.iter().zip(params).all(|(p, (pass, ty))| {
                    p.pass == *pass
                        && f.locals
                            .get(p.local.0 as usize)
                            .is_some_and(|d| d.ty == *ty)
                })
        });
        valid
            .then_some(())
            .ok_or_else(|| malformed(name)("missing or invalid runner signature".into()))
    };
    for (name, sink, ret) in [
        ("successors", true, &code),
        ("invariants_hold", false, &code),
        ("fingerprint", false, &word),
        ("fingerprint_hi", false, &word),
    ] {
        entry(name, &m.funcs, std::slice::from_ref(&state), sink, ret)?;
    }
    entry(
        "invariant_failed",
        &m.funcs,
        &[state.clone(), index.clone()],
        false,
        &code,
    )?;
    for i in 1..=m.meta.invariant_names.len() {
        let check_name = crate::build::invariant_entry(i);
        entry(
            &check_name,
            &m.funcs,
            std::slice::from_ref(&state),
            false,
            &code,
        )?;
    }
    // both dispatchers must call the same checks, once each, in configuration order
    let hold = m
        .func("invariants_hold")
        .ok_or_else(|| malformed("invariants_hold")("missing dispatcher".into()))?;
    let hold_state = hold.params[0].local;
    let mut hold_calls = Vec::new();
    let mut hold_args_ok = true;
    visit_block(&hold.body, &mut |expr| {
        if let ExprKind::Call { func, args, .. } = &expr.kind {
            hold_calls.push(func.as_str());
            if args != &[Arg::Place(Place::Local(hold_state))] {
                hold_args_ok = false;
            }
        }
    });
    let expected = (1..=m.meta.invariant_names.len()).map(crate::build::invariant_entry);
    if !hold_args_ok || !hold_calls.into_iter().eq(expected) {
        return Err(malformed("invariants_hold")(
            "invariant calls disagree with the check order".into(),
        ));
    }
    let failed = m
        .func("invariant_failed")
        .ok_or_else(|| malformed("invariant_failed")("missing dispatcher".into()))?;
    check_invariant_failed_dispatch(failed, m.meta.invariant_names.len())?;
    if m.meta.runtime {
        entry(RT_START, &m.funcs, &[], false, &word)?;
    }
    if m.meta.pruned_lowered {
        match &m.pruned_trace {
            Some(Ok(trace)) => {
                let cursor = (Pass::Ref, Ty::Array(Box::new(word.clone()), shape.famw));
                entry(
                    "pruned_var",
                    &trace.funcs,
                    &[state, index, cursor, (Pass::Value, word)],
                    false,
                    &Ty::Unit,
                )?;
            }
            // rebuilding a pruned successor in a runtime model would repeat its effects
            Some(Err(why)) if m.meta.runtime && !why.is_empty() => {}
            Some(Err(_)) | None => return Err(err("missing pruned decoder".into())),
        }
    } else if m.pruned_trace.is_some() || !m.meta.init_pruned.is_empty() {
        return Err(err("pruned decoding metadata without pruned checks".into()));
    }
    Ok(())
}

// every 1-based index k in invariant_failed must route directly to check_invariant_<k>(s)
fn check_invariant_failed_dispatch(f: &Func, count: usize) -> Result<(), VerifyError> {
    let err =
        || malformed("invariant_failed")("invariant calls disagree with the check order".into());
    let state = f.params[0].local;
    let index = f.params[1].local;
    let returns_check = |block: &Block, check: &str| -> bool {
        let is_call = |expr: &Expr| {
            matches!(
                &expr.kind,
                ExprKind::Call { func, args, sink: false }
                    if func == check && args == &[Arg::Place(Place::Local(state))]
            )
        };
        match block.stmts.as_slice() {
            [Stmt::Return(Some(expr))] => is_call(expr),
            [
                Stmt::Let { local, init },
                Stmt::Return(Some(Expr {
                    kind: ExprKind::Local(ret),
                    ..
                })),
            ] => ret == local && is_call(init),
            _ => false,
        }
    };
    let matches_index = |cond: &Expr, want: i128| -> bool {
        matches!(
            &cond.kind,
            ExprKind::Binary(BinOp::Eq, a, b)
                if (matches!(a.kind, ExprKind::Local(l) if l == index)
                    && matches!(b.kind, ExprKind::Int(v) if v == want))
                    || (matches!(b.kind, ExprKind::Local(l) if l == index)
                        && matches!(a.kind, ExprKind::Int(v) if v == want))
        )
    };
    let returns_zero = |stmt: &Stmt| {
        matches!(
            stmt,
            Stmt::Return(Some(Expr {
                kind: ExprKind::Int(0),
                ..
            }))
        )
    };
    if let [
        Stmt::Switch {
            scrutinee:
                Expr {
                    kind: ExprKind::Local(scrut),
                    ..
                },
            arms,
        },
    ] = f.body.stmts.as_slice()
    {
        if *scrut != index {
            return Err(err());
        }
        let mut seen = vec![false; count];
        let mut has_default = false;
        for arm in arms {
            if arm.default {
                if !arm.cases.is_empty()
                    || !matches!(arm.body.stmts.as_slice(), [stmt] if returns_zero(stmt))
                {
                    return Err(err());
                }
                has_default = true;
            } else {
                let [case] = arm.cases.as_slice() else {
                    return Err(err());
                };
                let Ok(idx) = usize::try_from(*case) else {
                    return Err(err());
                };
                if idx == 0 || idx > count || seen[idx - 1] {
                    return Err(err());
                }
                let check = crate::build::invariant_entry(idx);
                if !returns_check(&arm.body, &check) {
                    return Err(err());
                }
                seen[idx - 1] = true;
            }
        }
        if has_default && seen.into_iter().all(|s| s) {
            return Ok(());
        }
        return Err(err());
    }
    let Some((last, branches)) = f.body.stmts.split_last() else {
        return Err(err());
    };
    if !returns_zero(last) || branches.len() != count {
        return Err(err());
    }
    for (idx, stmt) in (1..=count).zip(branches) {
        let Stmt::If {
            cond,
            then,
            els: None,
        } = stmt
        else {
            return Err(err());
        };
        let check = crate::build::invariant_entry(idx);
        if !matches_index(cond, idx as i128) || !returns_check(then, &check) {
            return Err(err());
        }
    }
    Ok(())
}

/// The model's functions no kernel starts from: the CPU's traces, its replay of Init, its
/// liveness pass under a VIEW and the second hash `--fp128` keys on. They are not roots of
/// the reachability check, but a function a kernel runs may still reach them: the ordered
/// walk (`traced_ordered`), which the GPU trace kernels run, calls `trace_fault` and through
/// it `fault`, so those are checked as any function a kernel reaches
pub const CPU_ONLY_FNS: &[&str] = &[
    "fingerprint_hi",
    "fmix_hi",
    "fault",
    "live_step_fault",
    "live_init",
    "live_atom_fault",
    "live_tableau",
    TraceWalk::Builds.name(),
    traced::TRACE_FAULT_FN,
];

/// A verified module whose kernels the GPU emitters translate: no reachable kernel statement
/// calls the checker's runtime, the interned-value arena or a trace decoder's visitor
#[derive(Clone, Debug, PartialEq)]
pub struct GpuModule<P: Purpose>(Verified<P>);

impl<P: Purpose> Deref for GpuModule<P> {
    type Target = Verified<P>;

    fn deref(&self) -> &Verified<P> {
        &self.0
    }
}

impl<P: Purpose> GpuModule<P> {
    /// The verified module
    pub fn into_verified(self) -> Verified<P> {
        self.0
    }

    /// [`Verified::without_liveness`]: dropping the atoms calls nothing new
    pub fn without_liveness(self, why: String) -> Self {
        GpuModule(self.0.without_liveness(why))
    }
}

impl From<GpuModule<VerdictReady>> for GpuModule<Probe> {
    fn from(m: GpuModule<VerdictReady>) -> Self {
        GpuModule(m.0.into())
    }
}

impl<P: Purpose> TryFrom<Verified<P>> for GpuModule<P> {
    type Error = Blocker;

    fn try_from(m: Verified<P>) -> Result<Self, Blocker> {
        if matches!(
            m.meta.init_stop,
            Some(crate::ir::InitStop::Generation { .. } | crate::ir::InitStop::Constraint(_))
        ) {
            return Err(runtime("the model requires replay of an Init fault"));
        }
        if m.intern.is_some() {
            return Err(interned("the model's values are interned handles"));
        }
        if m.meta.runtime {
            return Err(runtime("the model runs TLCGet, TLCSet, Print or PrintT"));
        }
        let by_name: HashMap<&str, &Func> = m.all_funcs().map(|f| (f.name.as_str(), f)).collect();
        let mut seen: HashSet<&str> = HashSet::new();
        let mut stack: Vec<&Func> = m
            .all_funcs()
            .filter(|f| !CPU_ONLY_FNS.contains(&f.name.as_str()))
            .collect();
        seen.extend(stack.iter().map(|f| f.name.as_str()));
        while let Some(f) = stack.pop() {
            let mut bad = None;
            let mut calls = Vec::new();
            visit_reachable(&f.body, &mut |e| match &e.kind {
                ExprKind::Arena(g, _) => {
                    bad.get_or_insert_with(|| {
                        interned(&format!(
                            "{} calls gm::{}, the interned-value arena only the CPU keeps",
                            f.name,
                            g.name()
                        ))
                    });
                }
                ExprKind::Host(g, _) => {
                    bad.get_or_insert_with(|| {
                        runtime(&format!(
                            "{} calls rt::{}, which only the CPU backends provide",
                            f.name,
                            g.name()
                        ))
                    });
                }
                ExprKind::Call { func, .. } => calls.push(func.as_str()),
                _ => {}
            });
            if let Some(b) = bad {
                return Err(b);
            }
            for c in calls {
                if let Some(&g) = by_name.get(c)
                    && seen.insert(c)
                {
                    stack.push(g);
                }
            }
        }
        Ok(GpuModule(m))
    }
}

fn interned(why: &str) -> Blocker {
    Blocker::new(
        Kind::InternedHandle,
        format!("{why}, which only the CPU backends hold"),
        "check it on the CPU (--cpu)",
    )
}

fn runtime(why: &str) -> Blocker {
    Blocker::new(
        Kind::CpuOnlyBuiltin,
        format!("{why}, which only the CPU backends run"),
        "check it on the CPU (--cpu)",
    )
}

/// Visit the entire dispatcher for structural validation, including unreachable statements
fn visit_block<'a>(b: &'a Block, f: &mut impl FnMut(&'a Expr)) {
    for s in &b.stmts {
        match s {
            Stmt::Let { init: e, .. } | Stmt::Expr(e) | Stmt::Return(Some(e)) => visit_expr(e, f),
            Stmt::Exit { value: Some(e), .. } => visit_expr(e, f),
            Stmt::LetRef { place, .. } => visit_place(place, f),
            Stmt::Assign { place, value } => {
                visit_place(place, f);
                visit_expr(value, f);
            }
            Stmt::If { cond, then, els } => {
                visit_expr(cond, f);
                visit_block(then, f);
                if let Some(e) = els {
                    visit_block(e, f);
                }
            }
            Stmt::While { cond, body } => {
                visit_expr(cond, f);
                visit_block(body, f);
            }
            Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
                visit_block(body, f)
            }
            Stmt::Switch { scrutinee, arms } => {
                visit_expr(scrutinee, f);
                arms.iter().for_each(|a| visit_block(&a.body, f));
            }
            Stmt::Break | Stmt::Continue | Stmt::Return(None) | Stmt::Exit { value: None, .. } => {}
        }
    }
}

fn visit_place<'a>(p: &'a Place, f: &mut impl FnMut(&'a Expr)) {
    match p {
        Place::Local(_) => {}
        Place::Index(b, i) => {
            visit_place(b, f);
            visit_expr(i, f);
        }
        Place::Field(b, _) => visit_place(b, f),
    }
}

fn visit_expr<'a>(e: &'a Expr, f: &mut impl FnMut(&'a Expr)) {
    f(e);
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Const(_) => {}
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Field(x, _) | ExprKind::Fill(x) => {
            visit_expr(x, f)
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
            visit_expr(a, f);
            visit_expr(b, f);
        }
        ExprKind::Select(c, a, b) => {
            visit_expr(c, f);
            visit_expr(a, f);
            visit_expr(b, f);
        }
        ExprKind::Intrinsic(_, xs)
        | ExprKind::Array(xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Host(_, xs)
        | ExprKind::Arena(_, xs) => xs.iter().for_each(|x| visit_expr(x, f)),
        ExprKind::Call { args, .. } => args.iter().for_each(|a| match a {
            Arg::Value(x) => visit_expr(x, f),
            Arg::Place(p) => visit_place(p, f),
        }),
        ExprKind::Sink(s) => s.operands().into_iter().for_each(|x| visit_expr(x, f)),
        ExprKind::Block { body, .. } => visit_block(body, f),
    }
}

/// The sink protocol of a sink-taking function named `name`: a trace walk's for the walks
/// verification writes, which alone report trace events, else the search's. The verifier
/// refuses a sink call or a sink passed across protocols, so a backend lowers each function
/// against the one sink layout its protocol names
pub fn sink_protocol(name: &str) -> SinkProtocol {
    if TraceWalk::from_name(name).is_some() {
        SinkProtocol::Trace
    } else {
        SinkProtocol::Search
    }
}

/// The typing rules every backend relies on, over every function
fn check_module(m: &Module, shape: Option<&SlotShape>) -> Result<(), VerifyError> {
    let mut consts: HashMap<&str, &Ty> = HashMap::new();
    for c in &m.consts {
        if !const_fits(&c.value, &c.ty) {
            return Err(malformed(&c.name)(format!("a value that is no {:?}", c.ty)));
        }
        if consts.insert(c.name.as_str(), &c.ty).is_some() {
            return Err(malformed(&c.name)("a constant defined twice".into()));
        }
    }
    let mut funcs: HashMap<&str, &Func> = HashMap::new();
    let all: Vec<&Func> = m.all_funcs().chain(pruned_trace_funcs(m)).collect();
    for f in &all {
        if funcs.insert(f.name.as_str(), f).is_some() {
            return Err(malformed(&f.name)("a function defined twice".into()));
        }
    }
    let famw = shape.map_or(1, |s| s.famw);
    for f in all {
        Checker {
            m,
            model: shape.is_some() || funcs.contains_key("successors"),
            consts: &consts,
            funcs: &funcs,
            f,
            famw,
            scopes: Vec::new(),
        }
        .func()
        .map_err(malformed(&f.name))?;
    }
    Ok(())
}

fn pruned_trace_funcs(m: &Module) -> impl Iterator<Item = &Func> {
    m.pruned_trace
        .iter()
        .filter_map(|t| t.as_ref().ok())
        .flat_map(|t| t.funcs.iter())
}

fn const_fits(v: &ConstVal, t: &Ty) -> bool {
    match (v, t) {
        (ConstVal::Int(v), Ty::Int(i)) => i.holds(*v) || (*i == Int::U128 && *v < 0),
        (ConstVal::Bool(_), Ty::Bool) => true,
        (ConstVal::Array(vs), Ty::Array(e, n)) => {
            vs.len() as u64 == *n && vs.iter().all(|v| const_fits(v, e))
        }
        (ConstVal::Tuple(vs), Ty::Tuple(ts)) => {
            vs.len() == ts.len() && vs.iter().zip(ts).all(|(v, t)| const_fits(v, t))
        }
        _ => false,
    }
}

/// A construct a statement runs inside, innermost last: what a `break`, `continue`, `return` or
/// exit may leave, as the interpreter holds every backend to
enum Scope {
    Loop,
    /// A switch arm, which a `break` may not leave, as C's would leave the switch
    Arm,
    /// A labeled block, a statement's or, with its type, an expression's, which nothing but an
    /// exit to its own label leaves, as a C-family backend's lambda lets nothing else
    Labeled(u32, Option<Ty>),
}

struct Checker<'a> {
    m: &'a Module,
    model: bool,
    consts: &'a HashMap<&'a str, &'a Ty>,
    funcs: &'a HashMap<&'a str, &'a Func>,
    f: &'a Func,
    famw: u64,
    scopes: Vec<Scope>,
}

fn want(what: &str, got: &Ty, expected: &Ty) -> R<()> {
    if got == expected {
        Ok(())
    } else {
        Err(format!("{what} of type {got:?}, not {expected:?}"))
    }
}

impl Checker<'_> {
    /// Whether the module's metadata declares what runtime call `f` does, as the host reads
    /// only the metadata to schedule the search: a register write in the search or a draw
    /// serializes the workers (`one_worker`), and a print in the search is declared by
    /// `prints`; a read leaves the registers alone, so it needs only `runtime`. Init's writes
    /// and prints, which `rt_start` replays before the workers start and only the host calls,
    /// need neither
    fn runtime_covers(&self, f: HostFn) -> bool {
        let meta = &self.m.meta;
        let start = self.f.name == RT_START;
        meta.runtime
            && match f {
                HostFn::Level | HostFn::ExpandBegin | HostFn::RegHas | HostFn::RegGet => true,
                // Init's writes finish before the workers start
                HostFn::RegSet => meta.one_worker || start,
                HostFn::Draw => meta.one_worker,
                // the host reads Init's prints from what `rt_start` records
                HostFn::PrBegin
                | HostFn::PrText
                | HostFn::PrInt
                | HostFn::PrNext
                | HostFn::PrEnd => meta.prints || start,
                HostFn::VisitInt
                | HostFn::VisitBool
                | HostFn::VisitString
                | HostFn::VisitModelValue
                | HostFn::VisitOpen
                | HostFn::VisitField
                | HostFn::VisitClose
                | HostFn::VisitHandle => true,
            }
    }

    fn func(&mut self) -> R<()> {
        let f = self.f;
        if f.labels as usize > u32::MAX as usize {
            return Err("too many labels".into());
        }
        let mut seen = HashSet::new();
        for p in &f.params {
            if p.local.0 as usize >= f.locals.len() {
                return Err(format!("parameter local {} undeclared", p.local.0));
            }
            if !seen.insert(p.local.0) {
                return Err(format!("parameter local {} twice", p.local.0));
            }
        }
        self.block(&f.body)
    }

    fn local(&self, l: crate::ir::Local) -> R<&Ty> {
        self.f
            .locals
            .get(l.0 as usize)
            .map(|d| &d.ty)
            .ok_or_else(|| format!("local {} undeclared", l.0))
    }

    fn block(&mut self, b: &Block) -> R<()> {
        b.stmts.iter().try_for_each(|s| self.stmt(s))
    }

    fn label(&self, l: crate::ir::Label) -> R<()> {
        if l.0 >= self.f.labels {
            return Err(format!("label {} undeclared", l.0));
        }
        Ok(())
    }

    fn stmt(&mut self, s: &Stmt) -> R<()> {
        match s {
            Stmt::Let { local, init } => {
                let t = self.local(*local)?.clone();
                self.expr(init)?;
                want("a let's value", &init.ty, &t)
            }
            Stmt::LetRef { local, place, .. } => {
                let t = self.local(*local)?.clone();
                let p = self.place(place)?;
                want("a reference's place", &p, &t)
            }
            Stmt::Assign { place, value } => {
                let p = self.place(place)?;
                self.expr(value)?;
                want("an assigned value", &value.ty, &p)
            }
            Stmt::Expr(e) => self.expr(e),
            Stmt::If { cond, then, els } => {
                self.expr(cond)?;
                want("a condition", &cond.ty, &Ty::Bool)?;
                self.block(then)?;
                els.iter().try_for_each(|b| self.block(b))
            }
            Stmt::While { cond, body } => {
                self.expr(cond)?;
                want("a condition", &cond.ty, &Ty::Bool)?;
                self.looped(body)
            }
            Stmt::Loop { body } => self.looped(body),
            Stmt::Break => match self.scopes.last() {
                Some(Scope::Loop) => Ok(()),
                Some(Scope::Arm) => Err("a break inside a switch".into()),
                Some(Scope::Labeled(..)) => Err("a break crosses a labeled block".into()),
                None => Err("a break outside a loop".into()),
            },
            Stmt::Continue => match self.scopes.iter().rev().find(|s| !matches!(s, Scope::Arm)) {
                Some(Scope::Loop) => Ok(()),
                Some(Scope::Labeled(..)) => Err("a continue crosses a labeled block".into()),
                Some(Scope::Arm) | None => Err("a continue outside a loop".into()),
            },
            Stmt::Return(_) if self.scopes.iter().any(|s| matches!(s, Scope::Labeled(..))) => {
                Err("a return crosses a labeled block".into())
            }
            Stmt::Return(v) => match v {
                Some(e) => {
                    self.expr(e)?;
                    want("a returned value", &e.ty, &self.f.ret)
                }
                None if self.f.ret.is_unit() => Ok(()),
                None => Err(format!("a bare return from a function of {:?}", self.f.ret)),
            },
            Stmt::Labeled { label, body } => {
                self.label(*label)?;
                self.scoped(Scope::Labeled(label.0, None), body)
            }
            Stmt::Exit { label, value } => {
                let ty = match self.scopes.iter().rev().find_map(|s| match s {
                    Scope::Labeled(l, ty) => Some((*l, ty)),
                    Scope::Loop | Scope::Arm => None,
                }) {
                    Some((l, ty)) if l == label.0 => ty.clone(),
                    Some(_) => return Err("an exit past the innermost labeled block".into()),
                    None => {
                        return Err(format!(
                            "an exit to label {}, which no block around it opens",
                            label.0
                        ));
                    }
                };
                match (ty, value) {
                    (None, None) => Ok(()),
                    (Some(t), Some(v)) => {
                        self.expr(v)?;
                        want("an exit's value", &v.ty, &t)
                    }
                    (None, Some(_)) => Err("a value exits a statement block".into()),
                    (Some(_), None) => Err("an expression block exits with no value".into()),
                }
            }
            Stmt::Block(b) => self.block(b),
            Stmt::Switch { scrutinee, arms } => {
                self.expr(scrutinee)?;
                let Some(i) = scrutinee.ty.int() else {
                    return Err(format!("a switch on {:?}", scrutinee.ty));
                };
                let mut cases = HashSet::new();
                let mut defaults = 0;
                for a in arms {
                    defaults += usize::from(a.default);
                    for c in &a.cases {
                        if !i.holds(*c) && !(i == Int::U128 && *c < 0) {
                            return Err(format!("switch case {c} outside {i:?}"));
                        }
                        if !cases.insert(*c) {
                            return Err(format!("switch case {c} twice"));
                        }
                    }
                    self.scoped(Scope::Arm, &a.body)?;
                }
                if defaults > 1 {
                    return Err("a switch with two defaults".into());
                }
                Ok(())
            }
        }
    }

    fn looped(&mut self, body: &Block) -> R<()> {
        self.scoped(Scope::Loop, body)
    }

    fn scoped(&mut self, s: Scope, body: &Block) -> R<()> {
        self.scopes.push(s);
        let r = self.block(body);
        self.scopes.pop();
        r
    }

    fn place(&mut self, p: &Place) -> R<Ty> {
        match p {
            Place::Local(l) => self.local(*l).cloned(),
            Place::Index(b, i) => {
                let t = self.place(b)?;
                self.expr(i)?;
                if i.ty.int().is_none() {
                    return Err(format!("an index of type {:?}", i.ty));
                }
                t.array()
                    .map(|(e, _)| e.clone())
                    .ok_or_else(|| format!("an index into {t:?}"))
            }
            Place::Field(b, k) => {
                let t = self.place(b)?;
                t.tuple()
                    .and_then(|ts| ts.get(*k as usize).cloned())
                    .ok_or_else(|| format!("field {k} of {t:?}"))
            }
        }
    }

    fn args(&mut self, what: &str, xs: &[Expr], sig: &[Ty]) -> R<()> {
        if xs.len() != sig.len() {
            return Err(format!(
                "{what} with {} arguments, not {}",
                xs.len(),
                sig.len()
            ));
        }
        for (x, t) in xs.iter().zip(sig) {
            self.expr(x)?;
            want(&format!("an argument of {what}"), &x.ty, t)?;
        }
        Ok(())
    }

    fn expr(&mut self, e: &Expr) -> R<()> {
        let ty = &e.ty;
        match &e.kind {
            ExprKind::Int(v) => {
                let Some(i) = ty.int() else {
                    return Err(format!("an integer of type {ty:?}"));
                };
                if !i.holds(*v) && !(i == Int::U128 && *v < 0) {
                    return Err(format!("{v} outside {i:?}"));
                }
                Ok(())
            }
            ExprKind::Bool(_) => want("a bool", ty, &Ty::Bool),
            ExprKind::Local(l) => {
                let t = self.local(*l)?.clone();
                want("a local", ty, &t)
            }
            ExprKind::Const(n) => {
                let t = self
                    .consts
                    .get(n.as_str())
                    .ok_or_else(|| format!("unknown constant {n}"))?;
                want("a constant", ty, t)
            }
            ExprKind::Unary(op, x) => {
                self.expr(x)?;
                match op {
                    UnOp::Not => want("a not", &x.ty, &Ty::Bool)?,
                    UnOp::BitNot | UnOp::Neg if x.ty.int().is_some() => {}
                    _ => return Err(format!("{op:?} of {:?}", x.ty)),
                }
                want("a unary operation", ty, &x.ty)
            }
            ExprKind::Binary(op, a, b) => {
                self.expr(a)?;
                self.expr(b)?;
                match op {
                    _ if op.is_cmp() => {
                        want("a comparison's right side", &b.ty, &a.ty)?;
                        want("a comparison", ty, &Ty::Bool)
                    }
                    BinOp::And | BinOp::Or => {
                        want("a logical operand", &a.ty, &Ty::Bool)?;
                        want("a logical operand", &b.ty, &Ty::Bool)?;
                        want("a logical operation", ty, &Ty::Bool)
                    }
                    BinOp::Shl | BinOp::Shr => {
                        if a.ty.int().is_none() || b.ty.int().is_none() {
                            return Err(format!("{op:?} of {:?} by {:?}", a.ty, b.ty));
                        }
                        want("a shift", ty, &a.ty)
                    }
                    BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor if a.ty == Ty::Bool => {
                        want("a bitwise operand", &b.ty, &Ty::Bool)?;
                        want("a bitwise operation", ty, &Ty::Bool)
                    }
                    _ => {
                        if a.ty.int().is_none() {
                            return Err(format!("{op:?} of {:?}", a.ty));
                        }
                        want("an arithmetic operand", &b.ty, &a.ty)?;
                        want("an arithmetic operation", ty, &a.ty)
                    }
                }
            }
            ExprKind::Intrinsic(k, xs) => {
                xs.iter().try_for_each(|x| self.expr(x))?;
                let Some(first) = xs.first() else {
                    return Err(format!("{k:?} of nothing"));
                };
                let Some(i) = first.ty.int() else {
                    return Err(format!("{k:?} of {:?}", first.ty));
                };
                let (rest, ret): (Vec<Ty>, Ty) = match k {
                    Intrinsic::WrappingShl | Intrinsic::WrappingShr => {
                        (vec![Ty::Int(Int::U32)], first.ty.clone())
                    }
                    Intrinsic::DivEuclid
                    | Intrinsic::RemEuclid
                    | Intrinsic::Min
                    | Intrinsic::Max => (vec![first.ty.clone()], first.ty.clone()),
                    Intrinsic::Abs if !i.signed() => return Err(format!("abs of {i:?}")),
                    Intrinsic::Abs | Intrinsic::ReverseBits => (vec![], first.ty.clone()),
                    Intrinsic::CountOnes | Intrinsic::TrailingZeros | Intrinsic::LeadingZeros => {
                        (vec![], Ty::Int(Int::U32))
                    }
                };
                if xs.len() != rest.len() + 1 {
                    return Err(format!("{k:?} with {} arguments", xs.len()));
                }
                for (x, t) in xs[1..].iter().zip(&rest) {
                    want(&format!("an argument of {k:?}"), &x.ty, t)?;
                }
                want(&format!("{k:?}"), ty, &ret)
            }
            ExprKind::Cast(x) => {
                self.expr(x)?;
                if ty.int().is_none() || !(x.ty.is_scalar()) {
                    return Err(format!("a cast of {:?} to {ty:?}", x.ty));
                }
                Ok(())
            }
            ExprKind::Index(a, i) => {
                self.expr(a)?;
                self.expr(i)?;
                if i.ty.int().is_none() {
                    return Err(format!("an index of type {:?}", i.ty));
                }
                let Some((el, _)) = a.ty.array() else {
                    return Err(format!("an index into {:?}", a.ty));
                };
                want("an element", ty, el)
            }
            ExprKind::Field(x, k) => {
                self.expr(x)?;
                let t =
                    x.ty.tuple()
                        .and_then(|ts| ts.get(*k as usize))
                        .ok_or_else(|| format!("field {k} of {:?}", x.ty))?;
                want("a field", ty, t)
            }
            ExprKind::Call { func, args, sink } => {
                // `rt_start` is exempt from `one_worker` and `prints` as Init's replay, which
                // the host makes once before the search; a call from model code would hide its
                // writes and prints from the metadata the host schedules by
                if self.model && func == RT_START {
                    return Err(format!("a call of {RT_START}, which only the host makes"));
                }
                let g = *self
                    .funcs
                    .get(func.as_str())
                    .ok_or_else(|| format!("a call of unknown function {func}"))?;
                if *sink != g.sink {
                    return Err(format!(
                        "a call of {func} that does not pass its sink as it takes it"
                    ));
                }
                if *sink && !self.f.sink {
                    return Err(format!("{func} takes a sink this function does not have"));
                }
                if *sink && sink_protocol(func) != sink_protocol(&self.f.name) {
                    return Err(format!(
                        "a call passing its sink to {func}, which takes another protocol's"
                    ));
                }
                if args.len() != g.params.len() {
                    return Err(format!(
                        "a call of {func} with {} arguments, not {}",
                        args.len(),
                        g.params.len()
                    ));
                }
                for (a, p) in args.iter().zip(&g.params) {
                    let pt = g
                        .locals
                        .get(p.local.0 as usize)
                        .map(|d| d.ty.clone())
                        .ok_or_else(|| {
                            format!("{func}: parameter local {} undeclared", p.local.0)
                        })?;
                    // a value binds a by-value or shared parameter to a snapshot and a place
                    // binds any parameter; only a `&mut` parameter needs a place to write
                    let at = match (a, p.pass) {
                        (Arg::Value(x), Pass::Value | Pass::Ref) => {
                            self.expr(x)?;
                            x.ty.clone()
                        }
                        (Arg::Value(_), Pass::RefMut) => {
                            return Err(format!(
                                "a call of {func} passing a value for a &mut parameter"
                            ));
                        }
                        (Arg::Place(pl), Pass::Value | Pass::Ref | Pass::RefMut) => {
                            self.place(pl)?
                        }
                    };
                    want(&format!("an argument of {func}"), &at, &pt)?;
                }
                want(&format!("a call of {func}"), ty, &g.ret)
            }
            ExprKind::Sink(s) => {
                if !self.f.sink {
                    return Err("a sink call from a function without one".into());
                }
                if s.protocol() != sink_protocol(&self.f.name) {
                    return Err(match s.protocol() {
                        SinkProtocol::Trace => {
                            "a trace event outside the trace walks the verifier writes".into()
                        }
                        SinkProtocol::Search => "a search sink call in a trace walk".into(),
                    });
                }
                let (operands, ret) = match s {
                    SinkCall::Generated | SinkCall::Overflow => (vec![], Ty::Unit),
                    SinkCall::Emit(x) => {
                        if self.m.meta.words > 0 {
                            want(
                                "an emitted state",
                                &x.ty,
                                &Ty::Array(Box::new(Ty::Int(Int::U64)), self.m.meta.words),
                            )?;
                        } else if !matches!(x.ty.array(), Some((Ty::Int(Int::U64), _))) {
                            return Err(format!("an emitted state of {:?}", x.ty));
                        }
                        (vec![x.ty.clone()], Ty::Unit)
                    }
                    SinkCall::Pruned(_) => (vec![Ty::Int(Int::U32)], Ty::Unit),
                    SinkCall::ChecksPruned => (vec![], Ty::Bool),
                    SinkCall::Trace(ev) => {
                        (ev.operand_types(self.m.meta.words, self.famw), Ty::Bool)
                    }
                };
                let xs: Vec<Expr> = s.operands().into_iter().cloned().collect();
                self.args("a sink call", &xs, &operands)?;
                want("a sink call", ty, &ret)
            }
            ExprKind::Host(f, xs) => {
                if *f == HostFn::VisitHandle && self.model && self.m.intern.is_none() {
                    return Err("handle visitor without an arena".into());
                }
                // the host schedules from metadata, and the trace uses it to visit every slot
                if self.model && !f.is_visit() && !self.runtime_covers(*f) {
                    return Err(format!("runtime metadata does not cover rt::{}", f.name()));
                }
                let (params, ret) = f.sig();
                self.args(&format!("rt::{}", f.name()), xs, &params)?;
                want(&format!("rt::{}", f.name()), ty, &ret)
            }
            ExprKind::Arena(f, xs) => {
                if self.model && self.m.intern.is_none() {
                    return Err(format!("gm::{} without an arena", f.name()));
                }
                let (params, ret) = f.sig();
                self.args(&format!("gm::{}", f.name()), xs, &params)?;
                want(&format!("gm::{}", f.name()), ty, &ret)
            }
            ExprKind::Select(c, a, b) => {
                self.expr(c)?;
                self.expr(a)?;
                self.expr(b)?;
                want("a select's condition", &c.ty, &Ty::Bool)?;
                want("a select's else", &b.ty, &a.ty)?;
                want("a select", ty, &a.ty)
            }
            ExprKind::Array(xs) => {
                let Some((el, n)) = ty.array() else {
                    return Err(format!("an array of type {ty:?}"));
                };
                if xs.len() as u64 != n {
                    return Err(format!("{} elements in an array of {n}", xs.len()));
                }
                let el = el.clone();
                for x in xs {
                    self.expr(x)?;
                    want("an element", &x.ty, &el)?;
                }
                Ok(())
            }
            ExprKind::Fill(x) => {
                self.expr(x)?;
                let Some((el, _)) = ty.array() else {
                    return Err(format!("a fill of type {ty:?}"));
                };
                want("a fill's element", &x.ty, el)
            }
            ExprKind::Tuple(xs) => {
                let Some(ts) = ty.tuple() else {
                    if xs.is_empty() && *ty == Ty::Unit {
                        return Ok(());
                    }
                    return Err(format!("a tuple of type {ty:?}"));
                };
                if xs.len() != ts.len() {
                    return Err(format!("{} fields in a tuple of {}", xs.len(), ts.len()));
                }
                let ts = ts.to_vec();
                for (x, t) in xs.iter().zip(&ts) {
                    self.expr(x)?;
                    want("a field", &x.ty, t)?;
                }
                Ok(())
            }
            ExprKind::Block { label, body } => {
                self.label(*label)?;
                self.scoped(Scope::Labeled(label.0, Some(ty.clone())), body)
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{MODULE, VerifyError, check_module, verify, verify_probe};
    use crate::build::{ModuleBuilder, StagedVal as V};
    use crate::ir::{HostFn, Int, Ty};

    #[test]
    fn runtime_metadata_declares_each_call_it_schedules_by() {
        // `successors` makes the module a model whose runtime calls the host schedules
        let module = |at: &str, f: HostFn, args: Vec<V>, one_worker: bool, prints: bool| {
            let mut b = ModuleBuilder::new();
            for name in ["successors", "rt_start"] {
                b.func(name, Ty::Int(Int::U32), false, |func| {
                    let mut body = func.body();
                    if name == at {
                        body.host_stmt(f, args.clone())?;
                    }
                    body.ret(V::u32(0))
                })
                .unwrap();
            }
            let mut m = b.finish().unwrap();
            (m.meta.runtime, m.meta.one_worker, m.meta.prints) = (true, one_worker, prints);
            m
        };
        let covered = |at, f, args: Vec<V>, one_worker, prints| {
            check_module(&module(at, f, args, one_worker, prints), None).is_ok()
        };
        let set = || vec![V::bool(true), V::u64(1), V::i64(1), V::i64(2)];
        let read = || vec![V::u64(1), V::i64(1)];
        let draw = || vec![V::u64(1), V::u32(3)];
        let begin = || vec![V::bool(true), V::u64(1)];
        let text = || vec![V::u64(0), V::bool(true), V::u64(0), V::u32(0)];
        let end = || vec![V::u64(0), V::bool(true)];
        // a search that only reads leaves the registers as Init left them
        assert!(covered("successors", HostFn::RegGet, read(), false, false));
        assert!(covered("successors", HostFn::RegHas, read(), false, false));
        // Init's writes finish before the workers start; a search write serializes them
        assert!(covered("rt_start", HostFn::RegSet, set(), false, false));
        assert!(!covered("successors", HostFn::RegSet, set(), false, false));
        assert!(covered("successors", HostFn::RegSet, set(), true, false));
        assert!(!covered("successors", HostFn::Draw, draw(), false, false));
        assert!(covered("successors", HostFn::Draw, draw(), true, false));
        // every piece of a search print needs `prints`; Init's, which `rt_start` replays
        // before the workers start, needs neither flag
        for (f, args) in [
            (HostFn::PrBegin, begin()),
            (HostFn::PrText, text()),
            (HostFn::PrNext, end()),
            (HostFn::PrEnd, end()),
            (HostFn::PrInt, vec![V::u64(0), V::bool(true), V::i64(3)]),
        ] {
            assert!(
                !covered("successors", f, args.clone(), true, false),
                "{f:?}"
            );
            assert!(covered("successors", f, args.clone(), false, true), "{f:?}");
            assert!(covered("rt_start", f, args.clone(), false, false), "{f:?}");
        }
        let mut pure = module("successors", HostFn::RegGet, read(), false, false);
        pure.meta.runtime = false;
        assert!(check_module(&pure, None).is_err());
    }

    #[test]
    fn only_the_host_calls_rt_start() {
        // `rt_start` writes and prints without `one_worker` or `prints`, so a call from the
        // search or a helper it runs would hide those effects from the host's schedule
        let module = |caller: &str, callee: &str| {
            let mut b = ModuleBuilder::new();
            for name in ["rt_start", "replay", "helper", "successors"] {
                b.func(name, Ty::Int(Int::U32), false, |func| {
                    let mut body = func.body();
                    if name == caller {
                        body.call_stmt(callee, vec![])?;
                    }
                    body.ret(V::u32(0))
                })
                .unwrap();
            }
            let mut m = b.finish().unwrap();
            m.meta.runtime = true;
            check_module(&m, None)
        };
        for caller in ["successors", "helper"] {
            assert_eq!(module(caller, "replay"), Ok(()), "{caller}");
            assert!(
                matches!(
                    module(caller, "rt_start"),
                    Err(VerifyError::Malformed { item, .. }) if item == caller
                ),
                "{caller}"
            );
        }
    }

    #[test]
    fn executable_slots_require_an_ordered_action_map() {
        let mut builder = ModuleBuilder::new();
        builder.add_u64_const("SLOTS", 2).unwrap();
        builder
            .func("instruction", Ty::Unit, false, |f| f.body().ret_unit())
            .unwrap();
        let mut m = builder.finish().unwrap();
        let invalid = VerifyError::Malformed {
            item: MODULE.into(),
            reason: "expected one ordered TLC action index per slot".into(),
        };
        for ids in [vec![], vec![0], vec![1, 0]] {
            m.meta.tlc_action_ids = ids;
            assert_eq!(verify(m.clone()).err(), Some(invalid.clone()));
            assert_eq!(verify_probe(m.clone()).err(), Some(invalid.clone()));
        }
        m.meta.tlc_action_ids = vec![0, 0];
        assert_eq!(verify(m.clone()).unwrap().meta.tlc_action_ids, [0, 0]);
        m.consts.retain(|c| c.name != "SLOTS");
        m.meta.tlc_action_ids.clear();
        m.funcs[0].name = "next_slot_0".into();
        assert_eq!(verify(m).err(), Some(invalid));
    }
}
