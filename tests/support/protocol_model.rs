//! Run one configuration of a protocol model and compare it with TLC's verdict and counts

use std::process::{Command, Output};

use serde::Deserialize;

#[derive(Deserialize)]
#[serde(tag = "result", rename_all = "lowercase")]
pub enum Report {
    Ok {
        cpu_backend: String,
        workers_ran: u32,
        stats: Stats,
    },
    Violation {
        stopped_bfs: Stats,
        violation: Violation,
        trace: Vec<serde_json::Value>,
    },
}

#[derive(Deserialize)]
pub struct Violation {
    property: String,
}

#[derive(Deserialize)]
pub struct Stats {
    generated: u64,
    distinct: u64,
    depth: usize,
}

/// Generated states, distinct states and depth
pub type Counts = (u64, u64, usize);

impl Stats {
    pub fn counts(&self) -> Counts {
        (self.generated, self.distinct, self.depth)
    }
}

impl Report {
    pub fn parse(config: &str, output: &Output) -> Self {
        serde_json::from_slice(&output.stdout)
            .unwrap_or_else(|e| panic!("{config}: {e}: {output:?}"))
    }
}

/// A model's directory and module
pub struct Model(pub &'static str, pub &'static str);

impl Model {
    /// `broken` is the invariant the configuration must break, none for a pass. How
    /// many of the `workers` took part, which only a passing run reports
    pub fn run(
        &self,
        config: &str,
        workers: Option<u32>,
        broken: Option<&str>,
        counts: Counts,
    ) -> Option<u32> {
        let Self(dir, model) = self;
        let mut command = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        command.current_dir(dir).args([
            "check",
            &format!("{model}.tla"),
            &format!("{config}.cfg"),
            "--cpu",
            "--cpu-backend",
            "interp",
            "--json",
        ]);
        if let Some(workers) = workers {
            command.args(["--threads", &workers.to_string()]);
        }
        let output = command.output().unwrap();
        assert_eq!(
            output.status.code(),
            Some(if broken.is_some() { 12 } else { 0 }),
            "{config}: {output:?}"
        );
        let (stats, actual, ran) = match Report::parse(config, &output) {
            Report::Ok {
                stats,
                cpu_backend,
                workers_ran,
            } => {
                assert_eq!(cpu_backend, "interp", "{config}");
                if let Some(workers) = workers {
                    assert!(
                        (1..=workers).contains(&workers_ran),
                        "{config}: {workers_ran} of {workers} workers"
                    );
                }
                (stats, None, Some(workers_ran))
            }
            Report::Violation {
                stopped_bfs,
                violation,
                trace,
            } => {
                assert_eq!(trace.len(), stopped_bfs.depth, "{config}");
                (stopped_bfs, Some(violation.property), None)
            }
        };
        assert_eq!(actual.as_deref(), broken, "{config}");
        assert_eq!(stats.counts(), counts, "{config}");
        ran
    }
}
