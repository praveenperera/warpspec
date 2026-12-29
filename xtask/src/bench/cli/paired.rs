use super::*;

#[derive(Clone, Copy, Debug, clap::ValueEnum)]
pub enum Confirmation {
    #[value(name = "3")]
    Flag,
    #[value(name = "5")]
    Five,
    #[value(name = "9")]
    Nine,
}

const LIMIT: f64 = 1.10;
const ESCALATE: f64 = 1.20;
const MEMORY_FLOOR: u64 = 4 << 20;

#[derive(Debug, PartialEq)]
enum Increase {
    Ratio(f64),
    Absolute(u128),
}

impl Confirmation {
    pub(super) fn rounds(self) -> NonZeroU32 {
        NonZeroU32::new(match self {
            Self::Flag => 3,
            Self::Five => 5,
            Self::Nine => 9,
        })
        .unwrap()
    }

    pub(super) fn limits(self) -> serde_json::Value {
        json!({
            "max_paired_ratio": LIMIT,
            "flag_floors": matches!(self, Self::Flag).then(|| json!({
                "min_wall_delta_ns": CLOCK_NOISE.as_nanos(),
                "min_rss_delta_bytes": MEMORY_FLOOR,
                "escalate_ratio": ESCALATE,
            })),
            "min_adverse_pairs": matches!(self, Self::Nine).then_some(8),
        })
    }

    pub(super) fn judge(self, ratios: &Ratios, samples: &[Sample]) -> Result<Vec<GateFailure>> {
        let mut failures: Vec<_> = relative_scaling(&ratios.warm).into_iter().collect();
        for (group, cache, metrics) in std::iter::once((
            &*ratios.cold,
            CacheState::Cold,
            [
                Metric::ColdWall,
                Metric::ColdCpu,
                Metric::ColdPeakRss,
                Metric::ColdCompile,
            ],
        ))
        .chain(ratios.warm.iter().map(|group| {
            (
                group,
                CacheState::Warm,
                [Metric::Wall, Metric::Cpu, Metric::PeakRss, Metric::Search],
            )
        })) {
            for metric in metrics {
                let pairs = samples
                    .iter()
                    .filter(|s| s.cache == cache && s.requested_threads == group.threads)
                    .map(|s| {
                        (
                            metric.value(&s.processes.baseline),
                            metric.value(&s.processes.candidate),
                        )
                    });
                if let Some(increase) = self.regression(metric, pairs)? {
                    let threads = group.threads;
                    failures.push(match increase {
                        Increase::Ratio(ratio) => GateFailure::OverLimit {
                            metric,
                            threads: Some(threads),
                            ratio,
                            limit: LIMIT,
                        },
                        Increase::Absolute(delta) => GateFailure::AbsoluteIncrease {
                            metric,
                            threads,
                            delta,
                        },
                    });
                }
            }
        }
        Ok(failures)
    }

    fn regression(
        self,
        metric: Metric,
        pairs: impl IntoIterator<Item = (u128, u128)>,
    ) -> Result<Option<Increase>> {
        let floor = match metric {
            Metric::PeakRss | Metric::ColdPeakRss => u128::from(MEMORY_FLOOR),
            _ => CLOCK_NOISE.as_nanos(),
        };
        let mut ratios = Vec::new();
        let mut deltas = Vec::new();
        let mut adverse = 0;
        for (old, new) in pairs {
            adverse += usize::from(new > old);
            deltas.push(new.saturating_sub(old));
            if old > 0 {
                ratios.push(new as f64 / old as f64);
            }
        }
        ensure!(
            deltas.len() == self.rounds().get() as usize,
            "incomplete paired {metric:?} measurements"
        );
        if matches!(self, Self::Nine) && adverse < 8 {
            return Ok(None);
        }
        deltas.sort_unstable();
        let mid = deltas.len() / 2;
        if ratios.len() != deltas.len() {
            return Ok((deltas[mid] >= floor).then_some(Increase::Absolute(deltas[mid])));
        }
        ratios.sort_unstable_by(f64::total_cmp);
        let median = ratios[mid];
        let failed = match self {
            Self::Flag => median >= ESCALATE || (median > LIMIT && deltas[mid] >= floor),
            Self::Five | Self::Nine => median > LIMIT,
        };
        Ok(failed.then_some(Increase::Ratio(median)))
    }
}

impl Metric {
    pub(super) fn unit(self) -> &'static str {
        match self {
            Self::PeakRss | Self::ColdPeakRss => "bytes",
            _ => "ns",
        }
    }

    fn value(self, sample: &ProcessSample) -> u128 {
        match self {
            Self::Wall | Self::ColdWall => sample.wall.as_nanos(),
            Self::PeakRss | Self::ColdPeakRss => sample.peak_rss_bytes.into(),
            Self::Cpu | Self::ColdCpu => sample.cpu.as_nanos(),
            Self::Search => sample.search.as_nanos(),
            Self::ColdCompile => sample.compile.as_nanos(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn flags_use_floors_and_escalate_large_changes() {
        let flag = |metric, old, new| {
            Confirmation::Flag
                .regression(metric, [(old, new); 3])
                .unwrap()
        };
        assert_eq!(
            flag(Metric::ColdPeakRss, 32 << 20, 36 << 20),
            Some(Increase::Ratio(1.125))
        );
        assert_eq!(
            flag(Metric::ColdCompile, 0, 5_000_000),
            Some(Increase::Absolute(5_000_000))
        );
        assert_eq!(flag(Metric::PeakRss, 16 << 20, 18 << 20), None);
        assert_eq!(flag(Metric::Wall, 100, 120), Some(Increase::Ratio(1.2)));
        assert_eq!(flag(Metric::ColdWall, 100_000_000, 110_000_000), None);
        assert_eq!(
            flag(Metric::Wall, 40_000_000, 45_000_000),
            Some(Increase::Ratio(1.125))
        );
    }

    #[test]
    fn confirmations_use_complete_pairs_and_count_adverse_signs() {
        let pairs = [(10, 12), (100, 100), (1000, 1200), (100, 100), (10, 12)];
        assert_eq!(
            Confirmation::Five
                .regression(Metric::Search, pairs)
                .unwrap(),
            Some(Increase::Ratio(1.2))
        );
        assert!(Confirmation::Nine.regression(Metric::Cpu, pairs).is_err());
        let mut nine = [(100, 111); 9];
        nine[0] = (100, 90);
        assert_eq!(
            Confirmation::Nine.regression(Metric::Cpu, nine).unwrap(),
            Some(Increase::Ratio(1.11))
        );
        nine[1] = (100, 100);
        assert_eq!(
            Confirmation::Nine.regression(Metric::Cpu, nine).unwrap(),
            None
        );
    }
}
