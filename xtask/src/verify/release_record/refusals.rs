//! Reviewed stops of the candidate on corpus models where the previous release only reached the
//! time or memory limit, so that nobody knows whether it had an answer
//! (`results/corpus-accepted-stops.toml`)

use super::*;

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

#[cfg(test)]
mod tests {
    use serde_json::{Value, json};

    use super::*;

    const MODEL: &str = "specifications/NanoBlockchain/MCNanoLarge.cfg";
    const OTHER: &str = "specifications/FiniteMonotonic/MCDistributedReplicatedLog.cfg";

    /// A spec refused before an answer
    fn declined() -> SuiteStop {
        serde_json::from_value(json!("generation:unsupported")).unwrap()
    }

    fn judge(
        config: CorpusConfig,
        baseline: Value,
        candidate: Value,
    ) -> Result<PairResult, String> {
        let pair: Pair =
            serde_json::from_value(json!({"baseline": baseline, "candidate": candidate})).unwrap();
        judge_pair(config, &pair, oracles().unwrap()[MODEL].success())
    }

    /// Two models whose compiled search v0.4.0 never finished, and the candidate refuses
    #[test]
    fn a_stop_at_the_baselines_limit_passes_only_as_a_listed_row() {
        let model = MODEL;
        let stopped =
            json!({"stopped": {"backend": null, "stop": "generation:unsupported", "exit_code": 1}});
        for (baseline, limit) in [("timeout", Limit::Time), ("memory", Limit::Memory)] {
            let judged = judge(CorpusConfig::Jit, json!(baseline), stopped.clone());
            let stop = declined();
            assert_eq!(judged, Ok(PairResult::StoppedAtLimit { limit, stop }));
            // two runs without an answer are no such case
            for candidate in ["timeout", "memory"] {
                assert_eq!(
                    judge(CorpusConfig::Jit, json!(baseline), json!(candidate)),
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
            judge(CorpusConfig::Jit, itself, stopped),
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
        let declined = declined();
        assert_eq!(
            reason(model, CorpusConfig::Jit, declined, &previous),
            Some("known")
        );
        let other: CommitSha = "b".repeat(40).parse().unwrap();
        let capacity = serde_json::from_value(json!("capacity")).unwrap();
        for unlisted in [
            reason(OTHER, CorpusConfig::Jit, declined, &previous),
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
