//! Why a model cannot run on a GPU backend, as structured facts every front end reads the
//! same way: what blocks it, the TLA+ name or setting it concerns, where that is in the spec
//! when known, and what to change so the model runs on the GPU
//!
//! The lowering produces the blockers it finds itself ([`crate::lower_module`] and [`crate::emit`]);
//! the generator adds the ones only it can see (liveness PROPERTIES, the constraints that
//! prune checked states) and the checker CLI those of the machine and the command line (no
//! device, a flag the backend lacks). The JSON form, `{"kind": "liveness", "subject": ...}`, is what
//! `warpspec check --json` and `--gpu-report --json` report

use std::collections::BTreeSet;
use std::fmt;

use serde::{Deserialize, Serialize};
use warpspec_abi::walk::{MAX_DEVICE_RETRIES, StepRule, StepRuleError};

use crate::ir::{ConstVal, Int, Liveness, Pass, Ty};
use crate::{GpuModule, ModelMeta, Purpose, VerdictReady, c, meta, traced::TraceWalk, wgsl};

/// The hint of a [`Kind::PrunedChecks`] blocker for a backend that skips the checks on pruned
/// states
pub const PRUNED_HINT: &str = "check it on the CPU (--cpu), where the Cranelift JIT and the rustc runner check the states a constraint prunes, as TLC does";

/// One reason a model cannot run on a GPU backend
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Blocker {
    #[serde(flatten)]
    pub kind: Kind,
    /// The TLA+ variable, operator or property, or the flag or setting, it concerns
    #[serde(default)]
    pub subject: Option<Subject>,
    /// Where the subject is declared or defined in the spec (boxed, as most blockers have none
    /// and every `Result` that carries one stays small)
    #[serde(default)]
    pub location: Option<Box<Location>>,
    /// What blocks the GPU run, as a sentence that names the subject
    pub reason: String,
    /// What to change so the model runs on the GPU; a front end adds the CPU as the other way
    pub hint: String,
}

/// What kind of limit a [`Blocker`] is
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Kind {
    /// A value packs into `bits` bits, more than the backend's widest integer, `limit`
    WideInteger { bits: u32, limit: u32 },
    /// Generated code the lowering does not translate
    UnsupportedConstruct,
    /// A PROPERTY that needs the liveness pass, which the backend cannot run
    Liveness,
    /// A command-line mode the backend does not support
    Mode,
    /// No usable GPU, driver or toolchain on this machine
    Device,
    /// The backend's compiler refused the model's kernels
    KernelCompile,
    /// The tables the flags ask for do not fit the device
    Capacity,
    /// A builtin operator that has no GPU implementation
    CpuOnlyBuiltin,
    /// A variable holding handles into a table only the CPU keeps, such as interned strings
    /// or values too large to pack into the state
    InternedHandle,
    /// CONSTRAINT or ACTION_CONSTRAINT prunes states TLC still checks against the invariants
    /// and properties, which the backend's kernels do not check
    PrunedChecks,
}

/// What a [`Blocker`] concerns
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Subject {
    pub kind: SubjectKind,
    /// The name as the spec, cfg or command line writes it
    pub name: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SubjectKind {
    /// A state variable
    Variable,
    /// An operator definition
    Operator,
    /// A cfg PROPERTY
    Property,
    /// A command-line flag
    Flag,
    /// An environment variable
    Env,
}

/// A position in a source file, 1-based
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Location {
    pub file: String,
    pub line: u32,
    pub column: u32,
}

impl Blocker {
    pub fn new(kind: Kind, reason: impl Into<String>, hint: impl Into<String>) -> Self {
        Self {
            kind,
            subject: None,
            location: None,
            reason: reason.into(),
            hint: hint.into(),
        }
    }

    /// The blocker, about `name`
    pub fn about(mut self, kind: SubjectKind, name: impl Into<String>) -> Self {
        self.subject = Some(Subject {
            kind,
            name: name.into(),
        });
        self
    }

    /// The blocker, at `location` when it is known
    pub fn at(mut self, location: Option<Location>) -> Self {
        self.location = location.map(Box::new);
        self
    }

    /// A construct the lowering does not translate, as its error `why` names it
    pub fn construct(backend: &str, why: impl fmt::Display) -> Self {
        Self::new(
            Kind::UnsupportedConstruct,
            format!("the {backend} lowering does not translate the generated model: {why}"),
            "none in the spec: a spec TLC accepts that stops here is a gap in warpspec's GPU \
             lowering, worth reporting with the spec",
        )
    }

    /// A model whose CONSTRAINT or ACTION_CONSTRAINT prunes states TLC still checks, which
    /// `backend`'s lowering skips, so a violation only a pruned state shows would pass there
    pub fn pruned_checks(backend: &str) -> Self {
        Self::new(
            Kind::PrunedChecks,
            format!(
                "the CONSTRAINT or ACTION_CONSTRAINT drops states that TLC still checks against \
                 the invariants and properties, and the {backend} backend does not check them"
            ),
            PRUNED_HINT,
        )
    }

    /// A model whose CONSTRAINT or ACTION_CONSTRAINT prunes states TLC still checks, and whose
    /// PROPERTIES need `backend`'s liveness pass, which records only the kept states' graph
    pub fn pruned_checks_in_liveness(backend: &str) -> Self {
        Self::new(
            Kind::PrunedChecks,
            format!(
                "the CONSTRAINT or ACTION_CONSTRAINT drops states that TLC still checks against \
                 the properties, and the {backend} liveness pass does not check them"
            ),
            "rerun with --skip-liveness to check safety on the GPU, or check on the CPU (--cpu), \
             where the Cranelift JIT and the rustc runner check the states a constraint prunes",
        )
    }

    /// The snake_case name of the blocker's kind, as the JSON gives it
    pub fn kind_name(&self) -> &'static str {
        match self.kind {
            Kind::WideInteger { .. } => "wide_integer",
            Kind::UnsupportedConstruct => "unsupported_construct",
            Kind::Liveness => "liveness",
            Kind::Mode => "mode",
            Kind::Device => "device",
            Kind::KernelCompile => "kernel_compile",
            Kind::Capacity => "capacity",
            Kind::CpuOnlyBuiltin => "cpu_only_builtin",
            Kind::InternedHandle => "interned_handle",
            Kind::PrunedChecks => "pruned_checks",
        }
    }
}

impl fmt::Display for Location {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}:{}", self.file, self.line, self.column)
    }
}

/// The reason, then where its subject is when known: `variable `box` ... (Spec.tla:4:11)`
impl fmt::Display for Blocker {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.reason)?;
        if let Some(l) = &self.location {
            write!(f, " ({l})")?;
        }
        Ok(())
    }
}

/// The language the emitter writes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dialect {
    /// Metal Shading Language, for metal/msl/bfs.metal; its 128-bit integers are the
    /// prelude's two-word `ws_u128` and `ws_i128`
    Msl,
    /// CUDA C++ for NVRTC; the same text compiles as host C++ under `WS_HOST`, where the
    /// prelude's `WS_FN` and `WS_CONST` drop the device qualifiers
    Cuda,
    /// WebGPU Shading Language
    Wgsl,
}

impl Dialect {
    /// Widest integer the dialect's compiler accepts on this platform, the one owner of that
    /// limit for the lowering, the options NVRTC takes and what it is asked to compile. NVRTC
    /// has `__int128` only where the host's C++ does, which MSVC on Windows does not
    pub const fn integer_limit(self) -> IntegerLimit {
        match self {
            Self::Wgsl => IntegerLimit::Bits64,
            Self::Cuda if cfg!(windows) => IntegerLimit::Bits64,
            Self::Cuda | Self::Msl => IntegerLimit::Bits128,
        }
    }

    /// The GPU backend that compiles this dialect
    pub fn backend(self) -> &'static str {
        match self {
            Dialect::Msl => "Metal",
            Dialect::Cuda => "CUDA",
            Dialect::Wgsl => "WebGPU",
        }
    }
}

/// Model functions called by device kernels
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum EntryPoint {
    /// Enumerate successors for a search or simulation
    Successors,
    /// Check invariants on a state
    Invariants,
    /// Compute the visited key
    Fingerprint,
    /// Count and emit the successors and failed checks of a trace
    Trace,
    /// Emit every build in generation order
    Ordered,
    /// Evaluate lowered state atoms
    LiveState,
    /// Evaluate lowered transition atoms
    LiveStep,
}

impl EntryPoint {
    /// The verified function and its exported wrapper share this name
    pub const fn name(self) -> &'static str {
        match self {
            Self::Successors => "successors",
            Self::Invariants => "invariants_hold",
            Self::Fingerprint => "fingerprint",
            Self::Trace => TraceWalk::Full.name(),
            Self::Ordered => TraceWalk::Ordered.name(),
            Self::LiveState => "live_state",
            Self::LiveStep => "live_step",
        }
    }
}

pub(crate) fn entry_points<P: Purpose>(m: &GpuModule<P>) -> Result<BTreeSet<EntryPoint>, String> {
    let mut entries = BTreeSet::new();
    let state = Ty::Array(Box::new(Ty::Int(Int::U64)), m.meta.words);
    for (entry, sink, ret) in [
        (EntryPoint::Successors, true, Int::U32),
        (EntryPoint::Invariants, false, Int::U32),
        (EntryPoint::Fingerprint, false, Int::U64),
    ] {
        let name = entry.name();
        let f = m
            .funcs
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| format!("the model has no {name}"))?;
        let ok = f.sink == sink
            && f.ret == Ty::Int(ret)
            && matches!(f.params.as_slice(), [p] if p.pass == Pass::Ref
                && f.locals[p.local.0 as usize].ty == state);
        if !ok {
            return Err(format!("{name}: not the signature the kernels call"));
        }
        entries.insert(entry);
    }
    // the verifier synthesizes both walks from exactly this slot shape
    if m.shape().is_some() {
        entries.extend([EntryPoint::Trace, EntryPoint::Ordered]);
    }
    if let Liveness::Lowered(l) = &m.live {
        let words = |n: u64| Ty::Array(Box::new(Ty::Int(Int::U64)), n);
        for (entry, args) in [
            (
                EntryPoint::LiveState,
                vec![
                    (Pass::Ref, state.clone()),
                    (Pass::Value, Ty::Bool),
                    (Pass::RefMut, words(l.state_words())),
                ],
            ),
            (
                EntryPoint::LiveStep,
                vec![
                    (Pass::Ref, state.clone()),
                    (Pass::Ref, state.clone()),
                    (Pass::Value, Ty::Bool),
                    (Pass::RefMut, words(l.step_words())),
                ],
            ),
        ] {
            let name = entry.name();
            entries.insert(entry);
            let f = l
                .funcs
                .iter()
                .find(|f| f.name == name)
                .ok_or_else(|| format!("the model has no {name}"))?;
            let params: Vec<(Pass, Ty)> = f
                .params
                .iter()
                .map(|p| (p.pass, f.locals[p.local.0 as usize].ty.clone()))
                .collect();
            if f.sink || f.ret != Ty::Int(Int::U32) || params != args {
                return Err(format!(
                    "{name}: not the signature the liveness kernels call"
                ));
            }
        }
    }
    if let Some(c) = m.consts.iter().find(|c| c.name == "CHECK_DEADLOCK")
        && c.value != ConstVal::Bool(m.meta.check_deadlock)
    {
        return Err("CHECK_DEADLOCK constant disagrees with meta.check_deadlock".into());
    }
    Ok(entries)
}

/// The equivalence relation used by the model's fingerprint
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Reducer {
    /// Packed state
    State,
    /// The configured VIEW
    View,
    /// First representative of a symmetry orbit
    Symmetry,
    /// Orbit reduction with a VIEW
    SymmetryView,
}

impl Reducer {
    /// The reduction encoded by the model's host tables
    pub fn of(meta: &ModelMeta) -> Self {
        match (meta.symmetry, meta.view) {
            (false, false) => Self::State,
            (false, true) => Self::View,
            (true, false) => Self::Symmetry,
            (true, true) => Self::SymmetryView,
        }
    }
}

/// The compiler's integer support, independent of the width of the visited key
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum IntegerLimit {
    /// A compiler without 128-bit integers
    Bits64,
    /// Native or emulated 128-bit integers
    Bits128,
}

impl IntegerLimit {
    /// The widest integer the compiler has
    pub const fn bits(self) -> u32 {
        match self {
            Self::Bits64 => 64,
            Self::Bits128 => 128,
        }
    }

    /// Whether the compiler has integers of `bits` bits
    pub const fn holds(self, bits: u32) -> bool {
        bits <= self.bits()
    }

    /// Refuse an integer the target compiler cannot represent
    pub fn check(self, bits: u32) -> Result<(), Blocker> {
        if !self.holds(bits) {
            let limit = self.bits();
            return Err(Blocker::new(
                Kind::WideInteger { bits, limit },
                format!(
                    "the model needs {bits}-bit integers, but the compiler supports at most {limit} bits"
                ),
                "use a compiler with wider integers or check on the CPU",
            ));
        }
        Ok(())
    }
}

/// What the kernel does with the checks on states dropped by constraints
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrunedCoverage {
    /// The model needs no checks on pruned states
    NotRequired,
    /// A probe deliberately omits the checks
    Skipped,
    /// The search and both trace walks keep the checks
    Checked,
}

/// The kernel interface admitted for one verified module and compiler
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Capabilities {
    /// Wrappers emitted from verified functions
    pub entries: BTreeSet<EntryPoint>,
    /// Widest integer the compiler can represent
    pub limit: IntegerLimit,
    /// Widest integer the model uses
    pub integer_bits: u32,
    /// Width of the fingerprint returned by the exported function
    pub key_bits: u32,
    /// How the search chooses a representative for each key
    pub reducer: Reducer,
    /// Coverage of states excluded by constraints
    pub pruned: PrunedCoverage,
}

/// GPU source and host tables for export, sealed with the purpose of their verified input
#[derive(Clone, Debug)]
pub struct Lowered<P: Purpose = VerdictReady> {
    code: String,
    capabilities: Capabilities,
    meta: ModelMeta,
    module: GpuModule<P>,
    dialect: Dialect,
}

impl<P: Purpose> Lowered<P> {
    /// The interface of this source, including the entry points emitted for a probe
    pub fn capabilities(&self) -> &Capabilities {
        &self.capabilities
    }

    /// Source emitted for the selected dialect
    pub fn code(&self) -> &str {
        &self.code
    }

    /// Host tables bound to this source
    pub fn meta(&self) -> &ModelMeta {
        &self.meta
    }

    /// Verified GPU module that produced this source and metadata
    pub fn module(&self) -> &GpuModule<P> {
        &self.module
    }

    /// Target dialect of the emitted source
    pub fn dialect(&self) -> Dialect {
        self.dialect
    }
}

/// A sealed [`RunnableGpu`] artifact was passed to a backend for a different [`Dialect`]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DialectMismatch {
    pub expected: Dialect,
    pub actual: Dialect,
}

impl fmt::Display for DialectMismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "expected {} runnable artifact, got {}",
            self.expected.backend(),
            self.actual.backend()
        )
    }
}

impl std::error::Error for DialectMismatch {}

/// A verdict kernel and its matching host tables, immutable after admission
#[derive(Clone, Debug)]
pub struct RunnableGpu(Lowered<VerdictReady>);

impl RunnableGpu {
    /// The admitted kernel interface
    pub fn capabilities(&self) -> &Capabilities {
        self.0.capabilities()
    }

    /// Source for the device compiler
    pub fn code(&self) -> &str {
        &self.0.code
    }

    /// Host tables with complete safety checks and no pending temporal obligation
    pub fn meta(&self) -> &ModelMeta {
        &self.0.meta
    }

    /// The verified module for direct device compilation
    pub fn module(&self) -> &GpuModule<VerdictReady> {
        &self.0.module
    }

    /// The target of the kernel
    pub fn dialect(&self) -> Dialect {
        self.0.dialect
    }

    /// Ensure this artifact was lowered for `expected`, returning [`DialectMismatch`] otherwise
    pub fn require_dialect(&self, expected: Dialect) -> Result<(), DialectMismatch> {
        if self.0.dialect != expected {
            return Err(DialectMismatch {
                expected,
                actual: self.0.dialect,
            });
        }
        Ok(())
    }
}

impl From<Lowered<VerdictReady>> for Lowered<crate::Probe> {
    fn from(output: Lowered<VerdictReady>) -> Self {
        Self {
            module: output.module.into(),
            code: output.code,
            capabilities: output.capabilities,
            meta: output.meta,
            dialect: output.dialect,
        }
    }
}

impl Lowered<VerdictReady> {
    /// Seal this verdict-ready lowering into a runnable GPU artifact
    pub fn into_runnable(self) -> RunnableGpu {
        RunnableGpu(self)
    }
}

impl<P: Purpose> GpuModule<P> {
    /// Emit this exact package for a compiler with a known integer limit
    pub fn lower_for(
        self,
        name: &str,
        dialect: Dialect,
        limit: IntegerLimit,
    ) -> Result<Lowered<P>, Blocker> {
        if self.shape().is_none() {
            return Err(Blocker::construct(
                dialect.backend(),
                "the model has no slot functions to walk",
            ));
        }
        let (code, meta, capabilities) = emit_model(&self, name, dialect, limit)?;
        Ok(Lowered {
            code,
            capabilities,
            meta,
            module: self,
            dialect,
        })
    }
}

/// The definitions the simulation kernels of `dialect` (sim.cuh, sim.metal) read after the
/// model: how a step chooses, and the TLC action of each slot in `slots`. Refused where the
/// kernels cannot take `rule`'s steps
pub fn step_rule_source(
    rule: StepRule,
    slots: &[u32],
    dialect: Dialect,
) -> Result<String, Blocker> {
    rule.device_check(slots).map_err(step_rule_blocker)?;
    // the kernels compile only the chosen rule's sink, so the other's table is one unused entry
    let (generate, actions) = match rule {
        StepRule::Action { actions } => (0, actions),
        StepRule::Successor => (1, 1),
    };
    let table = match dialect {
        Dialect::Cuda => "WS_CONST ws_u32",
        Dialect::Msl => "constant uint",
        Dialect::Wgsl => return Err(Blocker::construct(dialect.backend(), "simulation kernels")),
    };
    let ids: Vec<String> = slots.iter().map(|a| format!("{a}u")).collect();
    Ok(format!(
        "#define WS_SIM_GENERATE {generate}\n#define WS_SIM_ACTIONS {actions}u\n\
         #define WS_SIM_RETRIES {MAX_DEVICE_RETRIES}u\n\
         {table} WS_SIM_ACTION[] = {{{}}};\n",
        ids.join(", ")
    ))
}

/// The blocker of a walk whose steps no GPU kernel can take
pub fn step_rule_blocker(why: StepRuleError) -> Blocker {
    let kind = match why {
        StepRuleError::Actions(_) => Kind::Capacity,
        StepRuleError::Slot(_) => Kind::UnsupportedConstruct,
    };
    Blocker::new(kind, why.to_string(), "run with --cpu")
}

pub(crate) fn metadata<P: Purpose>(
    module: &GpuModule<P>,
    name: &str,
    dialect: Dialect,
) -> Result<ModelMeta, Blocker> {
    let meta = ModelMeta::new(name, module, meta::Liveness::of_module(&module.live));
    meta::gpu_checks::<P>(&meta).map_err(|e| e.into_blocker(dialect.backend()))?;
    Ok(meta)
}

/// Check runtime and width limits after model admission has checked liveness
pub fn check_search_limits(meta: &ModelMeta, limit: IntegerLimit) -> Result<(), Blocker> {
    if meta.runtime.is_some() {
        return Err(Blocker::new(
            Kind::CpuOnlyBuiltin,
            "the model needs the CPU runtime",
            "check it on the CPU",
        ));
    }
    check_widths(meta, limit)
}

pub(crate) fn check_widths(meta: &ModelMeta, limit: IntegerLimit) -> Result<(), Blocker> {
    limit.check(meta.int_bits)?;
    if meta.words > warpspec_abi::MAX_WORDS || u32::try_from(meta.cursor_words).is_err() {
        return Err(Blocker::new(
            Kind::Capacity,
            "state or cursor exceeds device indexing",
            "reduce the model's bounds",
        ));
    }
    Ok(())
}

pub(crate) fn emit_model<P: Purpose>(
    module: &GpuModule<P>,
    name: &str,
    dialect: Dialect,
    limit: IntegerLimit,
) -> Result<(String, ModelMeta, Capabilities), Blocker> {
    match dialect {
        Dialect::Msl | Dialect::Cuda => c::emit_model(module, name, dialect, limit),
        Dialect::Wgsl => wgsl::emit_model(module, name, limit, wgsl::Options::default()),
    }
}

pub(crate) fn lower<P: Purpose>(
    module: GpuModule<P>,
    name: &str,
    dialect: Dialect,
) -> Result<Lowered<P>, Blocker> {
    module.lower_for(name, dialect, dialect.integer_limit())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_is_flat_with_the_kind_inline() {
        let b = Blocker::new(
            Kind::WideInteger {
                bits: 124,
                limit: 64,
            },
            "variable `box` packs into 124 bits",
            "bound it",
        )
        .about(SubjectKind::Variable, "box")
        .at(Some(Location {
            file: "Spec.tla".into(),
            line: 4,
            column: 11,
        }));
        let json = serde_json::to_string(&b).unwrap();
        assert_eq!(
            json,
            r#"{"kind":"wide_integer","bits":124,"limit":64,"subject":{"kind":"variable","name":"box"},"location":{"file":"Spec.tla","line":4,"column":11},"reason":"variable `box` packs into 124 bits","hint":"bound it"}"#
        );
        assert_eq!(serde_json::from_str::<Blocker>(&json).unwrap(), b);
        assert_eq!(
            b.to_string(),
            "variable `box` packs into 124 bits (Spec.tla:4:11)"
        );

        let bare: Blocker = serde_json::from_str(
            r#"{"kind":"liveness","reason":"r","hint":"h","subject":null,"location":null}"#,
        )
        .unwrap();
        assert_eq!(bare.kind, Kind::Liveness);
        assert_eq!(bare.kind_name(), "liveness");
    }
}
