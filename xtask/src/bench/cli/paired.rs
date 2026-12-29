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
            "flag_floors": {
                "min_time_delta_ns": CLOCK_NOISE.as_nanos(),
                "min_rss_delta_bytes": MEMORY_FLOOR,
            },
            "require_floor_between_ranges": matches!(self, Self::Flag),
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
            let runs = samples
                .iter()
                .filter(|s| s.cache == cache && s.requested_threads == group.threads)
                .map(|s| &s.processes);
            for metric in metrics {
                if let Some(increase) = self.compare_metric(metric, runs.clone())? {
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

    fn compare_metric<'a>(
        self,
        metric: Metric,
        runs: impl Iterator<Item = &'a Pair<ProcessSample>> + Clone,
    ) -> Result<Option<Increase>> {
        let pairs = runs
            .clone()
            .map(|run| (metric.value(&run.baseline), metric.value(&run.candidate)));
        let increase = self.regression(metric, pairs)?;
        if matches!(metric, Metric::Cpu | Metric::ColdCpu)
            && runs
                .filter(|run| {
                    let saved = run.baseline.wall.saturating_sub(run.candidate.wall);
                    saved >= CLOCK_NOISE && saved.as_nanos() * 20 >= run.baseline.wall.as_nanos()
                })
                .count()
                > self.rounds().get() as usize / 2
        {
            return Ok(None);
        }
        Ok(increase)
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
        let mut max_old = 0;
        let mut min_new = u128::MAX;
        for (old, new) in pairs {
            max_old = max_old.max(old);
            min_new = min_new.min(new);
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
        deltas.sort_unstable();
        let mid = deltas.len() / 2;
        if deltas[mid] < floor
            || (matches!(self, Self::Flag) && min_new.saturating_sub(max_old) < floor)
            || (matches!(self, Self::Nine) && adverse < 8)
        {
            return Ok(None);
        }
        if ratios.len() <= mid {
            return Ok(Some(Increase::Absolute(deltas[mid])));
        }
        ratios.sort_unstable_by(f64::total_cmp);
        let median = ratios[(ratios.len() - 1) / 2].midpoint(ratios[ratios.len() / 2]);
        Ok((median > LIMIT).then_some(Increase::Ratio(median)))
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
    fn more_cpu_time_can_reduce_wall_time() {
        let sample = |cpu, wall| ProcessSample {
            cpu: Duration::from_millis(cpu),
            wall: Duration::from_millis(wall),
            search: Duration::ZERO,
            compile: Duration::ZERO,
            engine: CpuEngine::Jit,
            threads: NonZeroU32::new(4).unwrap(),
            parallel_batches: Some(4),
            peak_rss_bytes: 1024,
            cache_hit: None,
            inputs_hit: None,
        };
        let check = |metric, times: [u64; 3]| {
            let runs = times.map(|wall| Pair {
                baseline: sample(1000, 1000),
                candidate: sample(1540, wall),
            });
            Confirmation::Flag
                .compare_metric(metric, runs.iter())
                .unwrap()
        };
        for metric in [Metric::Cpu, Metric::ColdCpu] {
            assert_eq!(check(metric, [660, 660, 1100]), None);
            assert_eq!(check(metric, [999; 3]), Some(Increase::Ratio(1.54)));
            assert_eq!(check(metric, [951; 3]), Some(Increase::Ratio(1.54)));
            assert_eq!(check(metric, [950; 3]), None);
            assert_eq!(
                check(metric, [660, 1000, 1100]),
                Some(Increase::Ratio(1.54))
            );
            assert_eq!(check(metric, [1100; 3]), Some(Increase::Ratio(1.54)));
        }
    }

    #[test]
    fn even_large_ratios_require_an_absolute_increase_above_noise() {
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
        for mode in [Confirmation::Flag, Confirmation::Five, Confirmation::Nine] {
            let check = |metric, pair| {
                mode.regression(
                    metric,
                    std::iter::repeat_n(pair, mode.rounds().get() as usize),
                )
                .unwrap()
            };
            assert_eq!(check(Metric::PeakRss, (4 << 20, 7 << 20)), None);
            assert_eq!(check(Metric::Wall, (800_000, 993_000)), None);
        }
        assert_eq!(flag(Metric::ColdWall, 100_000_000, 110_000_000), None);
        assert_eq!(
            flag(Metric::Wall, 40_000_000, 45_000_000),
            Some(Increase::Ratio(1.125))
        );
    }

    fn millis<const N: usize>(pairs: [(u128, u128); N]) -> [(u128, u128); N] {
        pairs.map(|(old, new)| (old * 1_000_000, new * 1_000_000))
    }

    #[test]
    fn quick_flags_require_separate_ranges() {
        let flag = |pairs| {
            Confirmation::Flag
                .regression(Metric::Wall, millis::<3>(pairs))
                .unwrap()
        };
        assert_eq!(flag([(100, 112), (120, 140), (101, 114)]), None);
        assert_eq!(flag([(51, 64), (46, 65), (63, 66)]), None);
        assert_eq!(
            flag([(100, 112), (100, 113), (100, 111)]),
            Some(Increase::Ratio(1.12))
        );
    }

    #[test]
    fn a_single_zero_does_not_discard_the_other_ratios() {
        let check = |pairs| {
            Confirmation::Flag
                .regression(Metric::ColdCompile, millis::<3>(pairs))
                .unwrap()
        };
        assert_eq!(check([(0, 1006), (1000, 1006), (1000, 1006)]), None);
        assert_eq!(
            check([(0, 1200), (1000, 1250), (1000, 1500)]),
            Some(Increase::Ratio(1.375))
        );
        assert_eq!(
            check([(0, 11), (0, 12), (6, 14)]),
            Some(Increase::Absolute(11_000_000))
        );
    }

    #[test]
    fn confirmations_use_complete_pairs_and_count_adverse_signs() {
        let pairs = millis([(50, 60), (100, 100), (1000, 1200), (100, 100), (50, 60)]);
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
            Confirmation::Nine
                .regression(Metric::Cpu, millis(nine))
                .unwrap(),
            Some(Increase::Ratio(1.11))
        );
        nine[1] = (100, 100);
        assert_eq!(
            Confirmation::Nine
                .regression(Metric::Cpu, millis(nine))
                .unwrap(),
            None
        );
    }
}
