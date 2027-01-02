//! What lowering hands a runner: a verified module bound to the request it was compiled for
//! and the layout its states pack by

use warpspec_abi::wire::claim::{ArtifactId, Encoding, Request};
use warpspec_lir::ir::LayoutId;
use warpspec_lir::{ProbeModule, VerifiedModule};
use warpspec_sema::run_constants::{RunConstant, RunConstantOutcome};
use warpspec_sema::startup::{
    CompileRequest, EffectGrant, ModelPurpose, PackedModel, StartupIdentity,
};
use warpspec_trace::{Layout, Val};
use warpspec_value::canon::{CanonValue, MadeStrings, Tree};

use super::admission::LowerError;
use super::core_ir::Trap;
use super::options::SuccessorSink;
use super::schema::LayoutPlan;

/// Verified LIR artifact distinguishing verdict-ready models from probes at the type level
#[derive(Clone, Debug)]
pub enum CompiledArtifact {
    Verdict(VerifiedModule),
    Probe(ProbeModule),
}

/// The request and sink for which the module was lowered
#[derive(Clone, Copy, Debug)]
pub(crate) struct CompiledFor {
    pub(crate) made_strings: MadeStrings,
    pub(crate) request: CompileRequest,
    pub(crate) successor_sink: SuccessorSink,
}

/// What lowering gives for one check: its verified module, bound to the request it was
/// compiled for and the layout plan its states pack by. Only lowering makes one, so a
/// package never pairs a module with another check's request or layout
#[derive(Clone, Debug)]
pub struct CompiledPackage {
    startup: StartupIdentity,
    artifact_id: ArtifactId,
    artifact: CompiledArtifact,
    target: CompiledFor,
    plan: LayoutPlan,
    decoder: Layout,
    traps: Vec<Trap>,
    temps: usize,
    run_constants: Vec<(RunConstant, RunConstantOutcome)>,
    arena: Option<std::sync::Arc<RunArena>>,
}

struct RunArena(warpspec_intern::gm::Model);

impl std::fmt::Debug for RunArena {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("RunArena")
    }
}

warpspec_intern::arena_reader!(arena_val, Val, '_, str::to_owned);

impl CompiledPackage {
    /// The package of `artifact`, compiled for `request`, whose states pack by `plan`; an
    /// internal error for a module of another purpose than the request's, or one that calls
    /// the checker's runtime under a request that grants no effects, which the passes before
    /// lowering decline
    #[allow(
        clippy::too_many_arguments,
        reason = "each compiled package field is passed explicitly to validate its invariants"
    )]
    pub(crate) fn new(
        startup: StartupIdentity,
        artifact: CompiledArtifact,
        target: CompiledFor,
        plan: LayoutPlan,
        decoder: Layout,
        traps: Vec<Trap>,
        temps: usize,
        run_constants: Vec<(RunConstant, RunConstantOutcome)>,
    ) -> Result<Self, LowerError> {
        let request = target.request;
        let (module, purpose) = match &artifact {
            CompiledArtifact::Verdict(m) => (m.module(), ModelPurpose::VerdictReady),
            CompiledArtifact::Probe(m) => (m.module(), ModelPurpose::Probe),
        };
        if purpose != request.purpose() {
            return Err(LowerError::Internal(format!(
                "a {purpose:?} module under a request for {:?}",
                request.purpose()
            )));
        }
        if module.meta.runtime && request.target().effects() == EffectGrant::Denied {
            return Err(LowerError::Internal(
                "the module calls the checker's runtime, and its request grants no effects".into(),
            ));
        }
        let layout_id = LayoutId::for_model(&decoder, module.intern.as_ref());
        if (decoder.uses_intern() && module.intern.is_none())
            || decoder.uses_intern() != plan.schema.uses_intern
            || !module.meta.optimized
            || module.meta.layout != Some(layout_id)
            || module.meta.words != decoder.words() as u64
            || module.meta.words != plan.schema.state_words
            || module.meta.tlc_action_ids.len() != decoder.slot_names().len()
        {
            return Err(LowerError::Internal(
                "inconsistent compiled state layout or artifact".into(),
            ));
        }
        let artifact = match artifact {
            CompiledArtifact::Verdict(m) => {
                CompiledArtifact::Verdict(m.with_startup(startup.id).map_err(LowerError::Internal)?)
            }
            CompiledArtifact::Probe(m) => {
                CompiledArtifact::Probe(m.with_startup(startup.id).map_err(LowerError::Internal)?)
            }
        };
        let (_, artifact_id) = match &artifact {
            CompiledArtifact::Verdict(m) => m.origin(),
            CompiledArtifact::Probe(m) => m.origin(),
        }
        .expect("bound module");
        Ok(CompiledPackage {
            startup,
            artifact_id,
            decoder,
            traps,
            temps,
            run_constants,
            arena: None,
            artifact,
            target,
            plan,
        })
    }

    /// Run constants folded into this package, with the outcome they resolved to
    pub fn run_constants(&self) -> &[(RunConstant, RunConstantOutcome)] {
        &self.run_constants
    }

    /// Every point at which a run of the model stops without an answer because the compiler
    /// could not vouch for what follows, apart from the checks each store and register makes
    pub fn traps(&self) -> &[Trap] {
        &self.traps
    }

    /// The part of the name evidence persisted with the compiled model.
    pub fn compiled_strings(&self) -> MadeStrings {
        self.target.made_strings
    }

    /// Resolve a handle only against the installed arena of this run
    pub fn resolve_handle(&self, id: u32) -> Option<Val> {
        arena_val(self.arena.as_ref()?.0.get(), id).ok()
    }

    /// Bind this run's state words to the original seed and the exact arena extension
    pub fn install_arena(&mut self, bytes: Option<&[u8]>) -> Result<(), String> {
        match (self.lir().and_then(|m| m.intern.as_ref()), bytes) {
            (None, None) => Ok(()),
            (Some(seed), Some(bytes)) if self.arena.is_none() => {
                let model = warpspec_intern::gm::Model::new(
                    seed.order.clone(),
                    seed.seed.clone(),
                    seed.seed_strs.clone(),
                    Default::default(),
                );
                model.install(bytes).map_err(|e| e.to_string())?;
                self.arena = Some(std::sync::Arc::new(RunArena(model)));
                Ok(())
            }
            _ => Err("runner arena does not match the compiled model".into()),
        }
    }

    /// Canonical module name from startup
    pub fn name(&self) -> &str {
        &self.startup.name
    }

    /// Whether this execution selects the exact startup and state decoder
    pub fn matches_request(&self, request: &Request) -> bool {
        request.startup == self.startup.id
            && request.model.as_str() == self.name()
            && request.encoding == self.encoding()
    }

    /// Frozen startup that owns this package
    pub fn startup_id(&self) -> warpspec_abi::wire::claim::StartupId {
        self.startup.id
    }

    /// Wire identity of this package's decoder
    pub fn encoding(&self) -> Encoding {
        Encoding::Packed {
            artifact: self.artifact_id,
        }
    }

    /// The checked state decoder bound to the optimized module
    pub fn layout(&self) -> &Layout {
        &self.decoder
    }

    /// The verified module
    pub fn artifact(&self) -> &CompiledArtifact {
        &self.artifact
    }

    /// The request the module was compiled for
    pub fn request(&self) -> CompileRequest {
        self.target.request
    }

    /// The successor contract the generated code requires
    pub fn successor_sink(&self) -> SuccessorSink {
        self.target.successor_sink
    }

    /// The layout plan the module's states pack by
    pub fn plan(&self) -> &LayoutPlan {
        &self.plan
    }

    /// Number of Core IR temporaries compiled for this model, checked against `--max-temps`
    pub fn temps(&self) -> usize {
        self.temps
    }
}

impl PackedModel for CompiledPackage {
    fn made_strings(&self) -> MadeStrings {
        self.compiled_strings().join(
            self.arena
                .as_ref()
                .map_or(MadeStrings::None, |a| a.0.get().made_strings()),
        )
    }

    fn startup(&self) -> &StartupIdentity {
        &self.startup
    }
    fn projection(&self) -> CompileRequest {
        self.target.request
    }
    fn artifact_id(&self) -> ArtifactId {
        self.artifact_id
    }
    fn matches_slots(&self, claim: &warpspec_abi::wire::claim::ExitClaim) -> bool {
        self.lir().is_some_and(|m| {
            m.shape()
                .is_some_and(|shape| claim.matches_slots(&m.meta.tlc_action_ids, shape.famw))
        })
    }
    fn words(&self) -> u64 {
        self.plan.schema.state_words
    }
    fn decode(&self, tree: &Tree, state: &[u64]) -> Result<Vec<CanonValue>, String> {
        self.layout()
            .try_decode_with(state, Some(&|id| self.resolve_handle(id)))?
            .into_iter()
            .map(|(_, v)| canon(v, tree))
            .collect()
    }
}

/// A value of the compiled layout as a canonical value of the projection's `tree`
pub fn canon(v: Val, tree: &Tree) -> Result<CanonValue, String> {
    let ranked = |s: &str| {
        tree.names()
            .get(s)
            .ok_or_else(|| format!("unranked compiled name {s:?}"))
    };
    let err = |e: &dyn std::fmt::Display| e.to_string();
    match v {
        Val::Int(i) => Ok(tree.int(i.try_into().map_err(|e| err(&e))?)),
        Val::Bool(b) => Ok(tree.bool(b)),
        Val::Str(s) => tree.str(tree.names().name(&s)).map_err(|e| err(&e)),
        Val::Model(s) => tree.model(ranked(&s)?).map_err(|e| err(&e)),
        Val::Set(xs) => {
            let members = xs
                .into_iter()
                .map(|x| canon(x, tree))
                .collect::<Result<Vec<_>, _>>()?;
            tree.set(members).map_err(|e| err(&e))
        }
        Val::Seq(xs) => {
            let elems = xs
                .into_iter()
                .map(|x| canon(x, tree))
                .collect::<Result<Vec<_>, _>>()?;
            tree.seq(elems).map_err(|e| err(&e))
        }
        Val::Rec(fs) => {
            let fields = fs
                .into_iter()
                .map(|(k, x)| Ok((tree.names().name(&k), canon(x, tree)?)))
                .collect::<Result<Vec<_>, String>>()?;
            tree.record(fields).map_err(|e| err(&e))
        }
        Val::Fun(kvs) => {
            let graph = kvs
                .into_iter()
                .map(|(k, x)| Ok((canon(k, tree)?, canon(x, tree)?)))
                .collect::<Result<Vec<_>, String>>()?;
            tree.function(graph).map_err(|e| err(&e))
        }
    }
}

#[cfg(test)]
mod tests {
    use warpspec_lir::verify;

    use super::{
        CompileRequest, CompiledArtifact, CompiledPackage, EffectGrant, LayoutPlan, LowerError,
    };
    use crate::fixtures::width;
    use crate::pipeline::schema::StateSchema;
    use crate::pipeline::{CompileTarget, ProbePlatform};

    #[test]
    fn a_package_holds_effects_only_where_its_request_grants_them() {
        let plan = LayoutPlan {
            schema: StateSchema::of(Vec::new()),
            view: None,
            has_symmetry: false,
            has_constraints: false,
            has_action_constraints: false,
            has_pruned_checks: false,
            has_liveness: false,
        };
        let decoder = super::Layout::new(1, vec![], vec!["Step".into()], vec![]).unwrap();
        let mut m = width(1).into_module();
        m.meta.layout = Some(super::LayoutId::of(&decoder));
        let pure = verify(warpspec_lir::opt::optimize_lowered(&m)).unwrap();
        assert!(!pure.meta.runtime);
        let mut m = pure.clone().into_module();
        m.meta.runtime = true;
        let effects = verify(m).expect("verify");
        let package = |m: &warpspec_lir::VerifiedModule, target| {
            CompiledPackage::new(
                super::StartupIdentity {
                    id: warpspec_abi::wire::claim::StartupId::fresh(),
                    name: "Step".into(),
                },
                CompiledArtifact::Verdict(m.clone()),
                super::CompiledFor {
                    made_strings: warpspec_value::canon::MadeStrings::None,
                    request: CompileRequest::verdict(target),
                    successor_sink: super::SuccessorSink::Buffered,
                },
                plan.clone(),
                decoder.clone(),
                Vec::new(),
                0,
                Vec::new(),
            )
        };
        for target in [
            CompileTarget::Cpu(EffectGrant::Denied),
            CompileTarget::Gpu,
            CompileTarget::Cpu(EffectGrant::Runtime),
        ] {
            assert!(package(&pure, target).is_ok(), "{target:?}");
        }
        for target in [CompileTarget::Cpu(EffectGrant::Denied), CompileTarget::Gpu] {
            match package(&effects, target) {
                Err(LowerError::Internal(why)) => assert_eq!(
                    why,
                    "the module calls the checker's runtime, and its request grants no effects"
                ),
                other => panic!("{target:?}: expected an internal error, got {other:?}"),
            }
        }
        let granted =
            package(&effects, CompileTarget::Cpu(EffectGrant::Runtime)).expect("a runtime grant");
        assert_eq!(
            granted.request().target(),
            CompileTarget::Cpu(EffectGrant::Runtime)
        );
        // a module is packaged only for a request of its own purpose
        let mismatched = [
            CompiledPackage::new(
                super::StartupIdentity {
                    id: warpspec_abi::wire::claim::StartupId::fresh(),
                    name: "Step".into(),
                },
                CompiledArtifact::Verdict(pure.clone()),
                super::CompiledFor {
                    made_strings: warpspec_value::canon::MadeStrings::None,
                    request: CompileRequest::probe(ProbePlatform::Cpu),
                    successor_sink: super::SuccessorSink::Buffered,
                },
                plan.clone(),
                decoder.clone(),
                Vec::new(),
                0,
                Vec::new(),
            ),
            CompiledPackage::new(
                super::StartupIdentity {
                    id: warpspec_abi::wire::claim::StartupId::fresh(),
                    name: "Step".into(),
                },
                CompiledArtifact::Probe(pure.clone().into()),
                super::CompiledFor {
                    made_strings: warpspec_value::canon::MadeStrings::None,
                    request: CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied)),
                    successor_sink: super::SuccessorSink::Buffered,
                },
                plan.clone(),
                decoder.clone(),
                Vec::new(),
                0,
                Vec::new(),
            ),
        ];
        let whys: Vec<String> = mismatched
            .into_iter()
            .map(|p| match p {
                Err(LowerError::Internal(why)) => why,
                other => panic!("expected an internal error, got {other:?}"),
            })
            .collect();
        assert_eq!(
            whys,
            [
                "a VerdictReady module under a request for Probe",
                "a Probe module under a request for VerdictReady",
            ]
        );
    }
}
