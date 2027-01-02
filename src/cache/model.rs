//! A model rebuilt from a cached code image and its metadata, ready to check

use super::{lookup::CodeUse, meta::JitMeta};
use std::sync::Arc;
use warpspec_abi::wire::claim::{ArtifactId, ExitClaim, UnkeyedInit};
use warpspec_cranelift::wscode::Artifact;
use warpspec_gen::pipeline::{CompileRequest, types::StartupIdentity};
use warpspec_interp::PackedModel;
use warpspec_lir::{
    ir::{FaultSite, InitReplay, InitStop, Intern, LayoutId, TrapPlaces},
    meta::{Liveness, ModelMeta, Pruned},
};
use warpspec_trace::{Layout, Val};
use warpspec_value::canon::{CanonValue, MadeStrings, Tree};

warpspec_intern::arena_reader!(cached_arena_val, Val, '_, str::to_owned);

/// A validated warm-cached JIT model bound to the current run's startup identity
pub(crate) struct CachedModel {
    made_strings: MadeStrings,
    startup: StartupIdentity,
    request: CompileRequest,
    artifact_id: ArtifactId,
    pub(crate) meta: ModelMeta,
    pub(crate) layout: Layout,
    pub(crate) intern: Option<Intern>,
    pub(crate) init_stop: Option<InitStop>,
    pub(crate) init_replay: InitReplay,
    /// Where each trap of the model can have stopped a run
    pub(crate) trap_places: Vec<TrapPlaces>,
    pub(crate) sites: Vec<FaultSite>,
    pub(crate) unkeyed_init: Vec<UnkeyedInit>,
    pub(crate) checks_liveness: bool,
    pub(crate) module_digest: String,
    slot_famw: Option<u64>,
    arena: Option<Arc<warpspec_intern::gm::Model>>,
}

/// Everything a warm JIT check needs to skip `pipeline::compile`
pub(crate) struct WarmJit {
    pub(crate) artifact: Artifact,
    pub(crate) model: CachedModel,
    pub(crate) code: CodeUse,
}

impl WarmJit {
    /// Whether a walk of this model runs without compiling its trace walks first
    pub(super) fn ready_for_walk(&self) -> bool {
        self.model.meta.tlc_action_ids.len() <= 1
            || !self.model.has_slots()
            || self.artifact.model.has_traced()
    }
}

impl CachedModel {
    /// The model `meta` and `artifact` describe, none unless the two describe the same one and
    /// a warm check can run it as it is
    pub(super) fn of_pair(
        meta: JitMeta,
        artifact: &Artifact,
        startup: StartupIdentity,
        request: CompileRequest,
    ) -> Option<Self> {
        if !is_consistent(&meta, &startup) || !is_same_model(&meta, artifact) {
            return None;
        }
        Some(Self {
            made_strings: meta.made_strings,
            startup,
            request,
            artifact_id: ArtifactId::from_hex(&meta.module_digest).ok()?,
            meta: meta.meta,
            layout: meta.layout,
            intern: meta.intern,
            init_stop: meta.init_stop,
            init_replay: artifact.model.meta().init_replay,
            trap_places: artifact.model.meta().trap_places.clone(),
            sites: artifact.model.meta().sites.clone(),
            unkeyed_init: meta.unkeyed_init,
            checks_liveness: meta.checks_liveness,
            module_digest: meta.module_digest,
            slot_famw: meta.slot_famw,
            arena: None,
        })
    }

    pub(crate) fn install_arena(&mut self, bytes: Option<&[u8]>) -> Result<(), String> {
        match (self.intern.as_ref(), bytes) {
            (None, None) => Ok(()),
            (Some(seed), Some(bytes)) if self.arena.is_none() => {
                let model = warpspec_intern::gm::Model::new(
                    seed.order.clone(),
                    seed.seed.clone(),
                    seed.seed_strs.clone(),
                    Default::default(),
                );
                model.install(bytes).map_err(|e| e.to_string())?;
                self.arena = Some(Arc::new(model));
                Ok(())
            }
            _ => Err("runner arena does not match the compiled model".into()),
        }
    }

    pub(crate) fn resolve_handle(&self, id: u32) -> Option<Val> {
        cached_arena_val(self.arena.as_ref()?.get(), id).ok()
    }

    pub(crate) fn name(&self) -> &str {
        &self.startup.name
    }

    pub(crate) fn has_slots(&self) -> bool {
        self.slot_famw.is_some()
    }
}

/// Whether the parts of `meta` agree with each other and describe a model a warm check can run
fn is_consistent(meta: &JitMeta, startup: &StartupIdentity) -> bool {
    let model = &meta.meta;
    let liveness_runs = match &model.liveness {
        Some(Liveness::Lowered(live)) => live.check().is_ok(),
        Some(Liveness::Unsupported(_)) => false,
        None => true,
    };
    liveness_runs
        && model.name == startup.name
        && model.words == meta.layout.words()
        && model.tlc_action_ids.len() == meta.layout.slot_names().len()
        && model.uses_intern == meta.intern.is_some()
        && (!meta.layout.uses_intern() || meta.intern.is_some())
        && model.inv_eval_error == warpspec_abi::INV_EVAL_ERROR
        && model.inv_overflow == warpspec_abi::INV_OVERFLOW
        && !model.dropped_checks
        && !matches!(model.pruned, Pruned::Skipped)
        && model.runtime.is_none()
}

/// Whether `meta` and the metadata `artifact` carries describe the same model
fn is_same_model(meta: &JitMeta, artifact: &Artifact) -> bool {
    let (model, image) = (&meta.meta, artifact.model.meta());
    let codes = model.pruned.codes();
    let same_pruned_checks = image.pruned_checks == codes.is_some()
        && codes.is_none_or(|codes| {
            image.pruned_lowered
                && image.init_pruned == codes.init
                && image.pruned_property == codes.property
                && image.pruned_truncated == codes.truncated
        });
    same_pruned_checks
        && image.words as usize == model.words
        && image.check_deadlock == model.check_deadlock
        && image.view == model.view
        && image.symmetry == model.symmetry
        && image.init == model.init
        && image.init_generated == model.init_generated
        && image.init_at == model.init_at
        && image.view_init_error() == model.view_init_error
        && image.tlc_action_ids == model.tlc_action_ids
        && image.init_stop == meta.init_stop
        && image.unkeyed_init == meta.unkeyed_init
        && !image.runtime
        && image.layout == Some(LayoutId::for_model(&meta.layout, meta.intern.as_ref()))
        && artifact.live.is_some() == matches!(model.liveness, Some(Liveness::Lowered(_)))
}

impl PackedModel for CachedModel {
    fn made_strings(&self) -> MadeStrings {
        self.made_strings.join(
            self.arena
                .as_ref()
                .map_or(MadeStrings::None, |a| a.get().made_strings()),
        )
    }

    fn startup(&self) -> &StartupIdentity {
        &self.startup
    }

    fn projection(&self) -> CompileRequest {
        self.request
    }

    fn artifact_id(&self) -> ArtifactId {
        self.artifact_id
    }

    fn matches_slots(&self, claim: &ExitClaim) -> bool {
        self.slot_famw
            .is_some_and(|famw| claim.matches_slots(&self.meta.tlc_action_ids, famw))
    }

    fn words(&self) -> u64 {
        self.meta.words as u64
    }

    fn decode(&self, tree: &Tree, state: &[u64]) -> Result<Vec<CanonValue>, String> {
        self.layout
            .try_decode_with(state, Some(&|id| self.resolve_handle(id)))?
            .into_iter()
            .map(|(_, v)| warpspec_gen::pipeline::types::canon(v, tree))
            .collect()
    }
}
