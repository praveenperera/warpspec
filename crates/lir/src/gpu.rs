//! Why a model cannot run on a GPU backend, as structured facts every front end reads the
//! same way: what blocks it, the TLA+ name or setting it concerns, where that is in the spec
//! when known, and what to change so the model runs on the GPU
//!
//! The lowering produces the blockers it finds itself ([`crate::lower`] and [`crate::emit`]);
//! the generator adds the ones only it can see (liveness PROPERTIES, the constraints that
//! prune checked states) and the checker CLI those of the machine and the command line (no
//! device, a flag the backend lacks). The JSON form, `{"kind": "liveness", "subject": ...}`, is what
//! `warpspec-gen --gpu-eligibility` writes and `warpspec check --json` reports

use std::fmt;

use serde::{Deserialize, Serialize};

use crate::{
    Dialect, GpuModule, ModelMeta, Purpose, VerdictReady, emit, ir, meta, traced::TraceWalk,
};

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

/// GPU source and host tables for export, sealed with the purpose of their verified input
#[derive(Clone, Debug)]
pub struct Lowered<P: Purpose = VerdictReady> {
    code: String,
    meta: ModelMeta,
    module: GpuModule<P>,
    dialect: Dialect,
}

impl<P: Purpose> Lowered<P> {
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
#[derive(Debug)]
pub struct RunnableGpu(Lowered<VerdictReady>);

impl RunnableGpu {
    /// Source for the device compiler
    pub fn code(&self) -> &str {
        &self.0.code
    }

    /// Host tables bound to the kernel: `dropped_checks` is false, `pruned` is never
    /// `Pruned::Skipped`, `liveness` is never `Some(Liveness::Unsupported(_))`, a lowered
    /// liveness pass never accompanies `symmetry`, and a lowered liveness pass never accompanies
    /// checked pruned states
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

fn metadata<P: Purpose>(
    module: &GpuModule<P>,
    name: &str,
    dialect: Dialect,
) -> Result<ModelMeta, Blocker> {
    let live = match &module.live {
        ir::Liveness::Off => None,
        ir::Liveness::Unsupported(why) => Some(meta::Liveness::Unsupported(why.clone())),
        ir::Liveness::Lowered(l)
            if ["live_state", "live_step"]
                .iter()
                .any(|name| !l.funcs.iter().any(|f| f.name == *name)) =>
        {
            Some(meta::Liveness::Unsupported(
                "the liveness pass lacks an atom entry point".into(),
            ))
        }
        ir::Liveness::Lowered(l) => match l.meta() {
            Ok(tables) => Some(meta::Liveness::Lowered(tables)),
            Err(why) => Some(meta::Liveness::Unsupported(why)),
        },
    };
    let meta = ModelMeta::new(name, module, live);
    meta::gpu_checks::<P>(&meta).map_err(|e| e.into_blocker(dialect.backend()))?;
    Ok(meta)
}

pub(crate) fn lower<P: Purpose>(
    module: GpuModule<P>,
    name: &str,
    dialect: Dialect,
) -> Result<Lowered<P>, Blocker> {
    if module.func(TraceWalk::Full.name()).is_none() {
        return Err(Blocker::construct(
            dialect.backend(),
            "the model has no slot functions to walk",
        ));
    }
    let meta = metadata(&module, name, dialect)?;
    let code = emit(&module, dialect)?;
    Ok(Lowered {
        code,
        meta,
        module,
        dialect,
    })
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
