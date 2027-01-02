//! Effect-free checks, whose answers wait until the check they ran beside selects them

use std::path::Path;
use std::sync::Arc;

use warpspec_abi::effect_gate::LiveGrant;
use warpspec_abi::{EffectGate, EffectGateError, ProbeLedger, SpeculativeReuseProof};
use warpspec_interp::{NoEffects, ProbeAnswer, ProbeFailure, Probed, RunConfig, SourceDeps};

/// A completed probe whose answer stays private until this check selects it
#[derive(Debug)]
pub struct Probe {
    proof: SpeculativeReuseProof,
    answer: ProbeAnswer,
    sources: Arc<SourceDeps>,
}

impl Probe {
    /// Evaluate without a live host or private writes, reporting refusals to `ledger`, which
    /// the check's gate issued for one kind of speculative run. A refusal leaves no candidate
    pub fn run(
        ledger: ProbeLedger,
        spec: &Path,
        cfg: &Path,
        config: RunConfig<NoEffects>,
    ) -> Result<Self, ProbeFailure> {
        let Probed {
            proof,
            answer,
            sources,
        } = warpspec_interp::probe(ledger, spec, cfg, config)?;
        Ok(Self {
            proof,
            answer,
            sources,
        })
    }

    /// The sources the probe loaded, which its answer is for
    pub fn sources(&self) -> &Arc<SourceDeps> {
        &self.sources
    }

    /// Read-only view of the probe's verdict, search totals, and postconditions for cross-engine
    /// comparison. Never releases the probe's answer or writes for publication.
    pub fn answer_summary(
        &self,
    ) -> (
        &warpspec_interp::Verdict,
        Option<&warpspec_interp::Stats>,
        &warpspec_interp::Postconditions,
    ) {
        match &self.answer {
            ProbeAnswer::Settled(done) => (
                &done.verdict,
                None,
                &warpspec_interp::Postconditions::NotRun,
            ),
            ProbeAnswer::Finished(done) => (
                &done.report.verdict,
                Some(&done.report.stats),
                &done.finalized.postconditions,
            ),
        }
    }

    /// Release the answer once, only to the issuing gate and only while it has no winner
    pub fn adopt(self, gate: &mut EffectGate) -> Result<(LiveGrant, ProbeAnswer), EffectGateError> {
        let grant = gate.adopt_speculative(self.proof).map_err(|r| r.error)?;
        Ok((grant, self.answer))
    }
}
