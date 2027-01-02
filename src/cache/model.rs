//! A model rebuilt from a cached code image and its metadata, ready to check

use super::{lookup::CodeUse, meta::JitMeta};
use std::sync::Arc;
use warpspec_abi::wire::claim::{ArtifactId, ExitClaim};
use warpspec_cranelift::wscode::Artifact;
use warpspec_gen::pipeline::{
    CompileRequest,
    types::{Guesses, StartupIdentity},
};
use warpspec_interp::PackedModel;
use warpspec_lir::{
    ir::{InitReplay, Intern, LayoutId},
    meta::{CodeFacts, Liveness, ModelMeta},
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
    pub(crate) guesses: Guesses,
    intern: Option<Intern>,
    pub(crate) init_replay: InitReplay,
    pub(crate) unkeyed_init: usize,
    unbuilt: Vec<u32>,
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
    /// The model of `artifact`, with what `meta` adds to it; none unless the two fit together
    /// and a warm check can run it as it is
    pub(super) fn of_pair(
        meta: JitMeta,
        artifact: &Artifact,
        startup: StartupIdentity,
        request: CompileRequest,
    ) -> Option<Self> {
        let JitMeta {
            made_strings,
            layout,
            guesses,
            live,
            checks_liveness,
            int_bits,
            slot_famw,
            ..
        } = meta;
        let image = &artifact.model;
        let recorded = image.meta();
        if live.as_ref().is_some_and(|live| live.check().is_err())
            || live.is_some() != artifact.live.is_some()
            || recorded.layout != Some(LayoutId::for_model(&layout, image.intern()))
            || layout.words() as u64 != recorded.words
            || layout.slot_names().len() != recorded.tlc_action_ids.len()
            || (layout.uses_intern() && image.intern().is_none())
            || recorded.inv_eval_error != warpspec_abi::INV_EVAL_ERROR
            || recorded.inv_overflow != warpspec_abi::INV_OVERFLOW
            || recorded.runtime
        {
            return None;
        }
        let model = ModelMeta::of_code(
            &startup.name,
            recorded,
            CodeFacts {
                uses_intern: image.intern().is_some(),
                invariant_failed: image.has_invariant_failed(),
                int_bits,
                slot_famw,
                liveness: live.map(Liveness::Lowered),
            },
        );
        Some(Self {
            made_strings,
            startup,
            request,
            artifact_id: ArtifactId::from_hex(image.module_digest()).ok()?,
            meta: model,
            layout,
            guesses,
            intern: image.intern().cloned(),
            init_replay: recorded.init_replay,
            unkeyed_init: recorded.unkeyed_init.len(),
            unbuilt: recorded.unbuilt.clone(),
            checks_liveness,
            module_digest: image.module_digest().to_owned(),
            slot_famw,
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

    pub(crate) fn uses_intern(&self) -> bool {
        self.intern.is_some()
    }

    pub(crate) fn has_slots(&self) -> bool {
        self.slot_famw.is_some()
    }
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

    fn unbuilt(&self) -> &[u32] {
        &self.unbuilt
    }

    fn decode(&self, tree: &Tree, state: &[u64]) -> Result<Vec<CanonValue>, String> {
        self.layout
            .try_decode_with(state, Some(&|id| self.resolve_handle(id)))?
            .into_iter()
            .map(|(_, v)| warpspec_gen::pipeline::types::canon(v, tree))
            .collect()
    }
}
