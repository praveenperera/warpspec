//! Reviewed refusals that replace the previous release's unsound answer on a corpus model
//!
//! An entry names one documented TLC soundness bug that the previous release copied. It covers
//! only that release's exact answer giving way to the candidate's exact refusal, in the listed
//! configurations. A timeout, another stop, another previous answer or an unlisted model is
//! still a lost answer, and no entry applies where TLC's success is on record
//!
//! `results/corpus-accepted-stops.toml` lists the other accepted stops: those where the previous
//! release only reached the time or memory limit, so that nobody knows whether it had an answer

use serde_json::{Value, json};

use super::*;
use crate::verify::expected::{BugSource, TlcBug, documented_bug};

/// Every accepted refusal
const ACCEPTED: &[AcceptedRefusal] = &[AcceptedRefusal {
    model: "specifications/FiniteMonotonic/MCDistributedReplicatedLog.cfg",
    bug: TlcBug::ViewLiveness,
    configs: &[CorpusConfig::Default, CorpusConfig::Cpu],
    unsound: FalseLasso {
        release: "0.4.0",
        property: "InSync",
        totals: Counts {
            distinct: 37,
            generated: 271,
            depth: 4,
        },
    },
    refusal: Refusal {
        stop: SuiteStop::DECLINED,
        backend: Backend::Interp,
    },
}];

const STOPS: &str = include_str!("../../../../results/corpus-accepted-stops.toml");

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AcceptedStops {
    stop: Vec<AcceptedStop>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct AcceptedStop {
    model: String,
    configs: BTreeSet<CorpusConfig>,
    stop: SuiteStop,
    previous: CommitSha,
    reason: Label,
}

impl AcceptedStops {
    fn parse(text: &str) -> Result<Self> {
        let list: Self = toml::from_str(text)?;
        let models = models(MODELS)?;
        let mut seen = BTreeSet::new();
        for entry in &list.stop {
            if !models.contains_key(&entry.model) || entry.configs.is_empty() {
                bail!("no corpus run of {} to accept a stop of", entry.model);
            }
            for &config in &entry.configs {
                if !seen.insert((&entry.model, config)) {
                    bail!("two accepted {} stops of {}", config.label(), entry.model);
                }
            }
        }
        Ok(list)
    }

    /// The reason to accept the candidate's `stop`, if it is listed
    fn reason(
        &self,
        model: &str,
        config: CorpusConfig,
        stop: SuiteStop,
        previous: &CommitSha,
    ) -> Option<&Label> {
        self.stop
            .iter()
            .find(|entry| {
                entry.model == model
                    && entry.configs.contains(&config)
                    && entry.stop == stop
                    && entry.previous == *previous
            })
            .map(|entry| &entry.reason)
    }
}

/// Why `stop` of `model` is acceptable where the release at `previous` only reached a limit
pub(super) fn accepted_stop(
    model: &str,
    config: CorpusConfig,
    stop: SuiteStop,
    previous: &CommitSha,
) -> Result<Option<Label>> {
    Ok(AcceptedStops::parse(STOPS)?
        .reason(model, config, stop, previous)
        .cloned())
}

struct AcceptedRefusal {
    /// The Examples configuration, as the corpus rows name it
    model: &'static str,
    /// The documented TLC bug behind the unsound answer (`docs/tlc-compatibility.md`)
    bug: TlcBug,
    configs: &'static [CorpusConfig],
    unsound: FalseLasso,
    refusal: Refusal,
}

/// A temporal violation the previous release reported with a loop no behavior contains
struct FalseLasso {
    release: &'static str,
    property: &'static str,
    totals: Counts,
}

/// The candidate's stop, always at exit 1
struct Refusal {
    stop: SuiteStop,
    backend: Backend,
}

/// Whether `pair` is exactly an accepted refusal of `model` in `config`
pub(super) fn accepts(model: &str, config: CorpusConfig, pair: &Pair) -> bool {
    ACCEPTED.iter().any(|entry| {
        entry.model == model
            && entry.documented()
            && entry.configs.contains(&config)
            && entry.unsound.is(&pair.baseline)
            && entry.refusal.is(&pair.candidate)
    })
}

impl AcceptedRefusal {
    /// Whether the model is on record as an instance of `bug`, without which nothing shows
    /// that the previous answer was unsound
    fn documented(&self) -> bool {
        Path::new(self.model)
            .file_stem()
            .and_then(|name| name.to_str())
            .and_then(|name| documented_bug(BugSource::IntegrationTest, name))
            == Some(self.bug)
    }
}

impl FalseLasso {
    fn is(&self, baseline: &Outcome) -> bool {
        let Outcome::Answer(answer) = baseline else {
            return false;
        };
        let violation = json!({"kind": "temporal", "property": self.property});
        answer
            .legacy
            .as_ref()
            .is_some_and(|old| old.version.as_str() == self.release)
            && answer.verdict == WarpspecResult::Violation
            && answer.exit_code == 13
            && answer.totals == Totals::Counts(self.totals.clone())
            && matches!(answer.witness, Witness::Trace { .. })
            && collect::failure_digest(&violation, &Value::Null)
                .is_ok_and(|sha| sha == answer.failure_sha256)
    }
}

impl Refusal {
    fn is(&self, candidate: &Outcome) -> bool {
        *candidate
            == Outcome::Stopped {
                legacy: None,
                backend: Some(self.backend),
                stop: self.stop,
                exit_code: 1,
            }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const MODEL: &str = "specifications/FiniteMonotonic/MCDistributedReplicatedLog.cfg";

    fn false_lasso() -> Value {
        let violation = json!({"kind": "temporal", "property": "InSync"});
        json!({"answer": {
            "legacy": {"version": "0.4.0", "cpu_backend": null},
            "verdict": "violation", "exit_code": 13, "backend": "interp", "origin": "check",
            "totals": {"counts": {"distinct": 37, "generated": 271, "depth": 4}},
            "failure_sha256": collect::failure_digest(&violation, &Value::Null).unwrap(),
            "witness": {"trace": {"sha256": "c".repeat(64), "check": "unavailable"}},
            "prints_sha256": "b".repeat(64),
        }})
    }

    fn refusal() -> Value {
        json!({"stopped": {"backend": "interp", "stop": "generation:unsupported", "exit_code": 1}})
    }

    fn with(mut raw: Value, pointer: &str, value: Value) -> Value {
        *raw.pointer_mut(pointer).unwrap() = value;
        raw
    }

    fn judge(
        model: &str,
        config: CorpusConfig,
        baseline: Value,
        candidate: Value,
    ) -> Result<PairResult, String> {
        let pair: Pair =
            serde_json::from_value(json!({"baseline": baseline, "candidate": candidate})).unwrap();
        judge_pair(model, config, &pair, oracles().unwrap()[model].success())
    }

    const LOST: &str = "changed an answer no oracle can judge";

    #[test]
    fn every_entry_is_a_documented_bug_without_a_tlc_success() {
        let oracles = oracles().unwrap();
        for entry in ACCEPTED {
            assert!(entry.documented(), "{}", entry.model);
            assert!(oracles[entry.model].success().is_none(), "{}", entry.model);
        }
        let models: Vec<_> = ACCEPTED.iter().map(|entry| entry.model).collect();
        assert_eq!(models, [MODEL]);
    }

    #[test]
    fn the_named_refusal_passes_as_no_evidence_only_in_its_configurations() {
        for check in ["confirmed", "unavailable"] {
            let baseline = with(false_lasso(), "/answer/witness/trace/check", json!(check));
            for config in [CorpusConfig::Default, CorpusConfig::Cpu] {
                assert_eq!(
                    judge(MODEL, config, baseline.clone(), refusal()),
                    Ok(PairResult::NoEvidence),
                    "{config:?} {check}"
                );
            }
        }
        for config in [CorpusConfig::Jit, CorpusConfig::CpuJit] {
            let baseline = with(false_lasso(), "/answer/backend", json!("jit"));
            assert_eq!(
                judge(MODEL, config, baseline, refusal()),
                Err(LOST.into()),
                "{config:?}"
            );
        }
    }

    #[test]
    fn any_other_loss_or_answer_of_the_model_fails() {
        for stop in [
            "generation",
            "runner:unsupported",
            "runner:unsettled",
            "capacity",
        ] {
            let candidate = with(refusal(), "/stopped/stop", json!(stop));
            assert_eq!(
                judge(MODEL, CorpusConfig::Cpu, false_lasso(), candidate),
                Err(LOST.into()),
                "{stop}"
            );
        }
        let pass = json!({"answer": {
            "verdict": "ok", "exit_code": 0, "backend": "interp", "origin": "check",
            "totals": {"counts": {"distinct": 37, "generated": 271, "depth": 4}},
            "failure_sha256": "a".repeat(64), "witness": "none", "prints_sha256": "b".repeat(64),
        }});
        for candidate in [
            with(refusal(), "/stopped/backend", Value::Null),
            json!("timeout"),
            pass,
        ] {
            assert_eq!(
                judge(MODEL, CorpusConfig::Cpu, false_lasso(), candidate.clone()),
                Err(LOST.into()),
                "{candidate}"
            );
        }
    }

    #[test]
    fn a_loss_of_any_other_previous_answer_fails() {
        for (pointer, value) in [
            ("/answer/legacy/version", json!("0.4.1")),
            ("/answer/failure_sha256", json!("a".repeat(64))),
            ("/answer/totals/counts/distinct", json!(38)),
            ("/answer/totals/counts/generated", json!(272)),
            ("/answer/totals/counts/depth", json!(5)),
            ("/answer/witness", json!("none")),
        ] {
            let baseline = with(false_lasso(), pointer, value.clone());
            assert_eq!(
                judge(MODEL, CorpusConfig::Cpu, baseline, refusal()),
                Err(LOST.into()),
                "{pointer} {value}"
            );
        }
    }

    #[test]
    fn the_same_loss_on_an_unlisted_model_fails() {
        let mut models = 0;
        for (model, oracle) in oracles().unwrap() {
            if oracle.success().is_some() || model == MODEL {
                continue;
            }
            models += 1;
            for config in [CorpusConfig::Default, CorpusConfig::Cpu] {
                assert_eq!(
                    judge(model, config, false_lasso(), refusal()),
                    Err(LOST.into()),
                    "{model}"
                );
            }
        }
        assert_eq!(models, 36);
    }

    /// Two models whose compiled search v0.4.0 never finished, and the candidate refuses
    #[test]
    fn a_stop_at_the_baselines_limit_passes_only_as_a_listed_row() {
        let model = "specifications/NanoBlockchain/MCNanoLarge.cfg";
        let stopped = with(refusal(), "/stopped/backend", Value::Null);
        for (baseline, limit) in [("timeout", Limit::Time), ("memory", Limit::Memory)] {
            let judged = judge(model, CorpusConfig::Jit, json!(baseline), stopped.clone());
            let stop = SuiteStop::DECLINED;
            assert_eq!(judged, Ok(PairResult::StoppedAtLimit { limit, stop }));
            // two runs without an answer are no such case
            for candidate in ["timeout", "memory"] {
                assert_eq!(
                    judge(model, CorpusConfig::Jit, json!(baseline), json!(candidate)),
                    Ok(PairResult::NoEvidence)
                );
            }
        }
        // with room to end by itself the baseline stopped too, so nothing can be lost
        let itself = json!({"stopped": {
            "legacy": {"version": "0.4.0", "cpu_backend": null},
            "backend": null, "stop": "generation", "exit_code": 1,
        }});
        assert_eq!(
            judge(model, CorpusConfig::Jit, itself, stopped),
            Ok(PairResult::NoEvidence)
        );

        let previous: CommitSha = "a".repeat(40).parse().unwrap();
        let listed = format!(
            "[[stop]]\nmodel = \"{model}\"\nconfigs = [\"jit\"]\n\
             stop = \"generation:unsupported\"\nprevious = \"{}\"\nreason = \"known\"\n",
            previous.as_str()
        );
        let list = AcceptedStops::parse(&listed).unwrap();
        let reason = |model, config, stop, previous| {
            list.reason(model, config, stop, previous)
                .map(Label::as_str)
        };
        let declined = SuiteStop::DECLINED;
        assert_eq!(
            reason(model, CorpusConfig::Jit, declined, &previous),
            Some("known")
        );
        let other: CommitSha = "b".repeat(40).parse().unwrap();
        let capacity = serde_json::from_value(json!("capacity")).unwrap();
        for unlisted in [
            reason(MODEL, CorpusConfig::Jit, declined, &previous),
            reason(model, CorpusConfig::CpuJit, declined, &previous),
            reason(model, CorpusConfig::Jit, capacity, &previous),
            reason(model, CorpusConfig::Jit, declined, &other),
        ] {
            assert_eq!(unlisted, None);
        }
        for (from, to) in [
            (model, "specifications/Other.cfg"),
            ("[\"jit\"]", "[]"),
            ("\"known\"", "\"\""),
            ("reason", "because"),
        ] {
            assert!(AcceptedStops::parse(&listed.replace(from, to)).is_err());
        }
        assert!(AcceptedStops::parse(&listed.repeat(2)).is_err());
        AcceptedStops::parse(STOPS).unwrap();
    }
}
