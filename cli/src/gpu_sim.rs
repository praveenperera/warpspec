//! `--simulate` on a GPU backend, shared by Metal (`crate::metal`) and CUDA through NVRTC
//! (`crate::cuda`): the kernels walk the same behaviors from a seed as the CPU runner
//! (host/src/simulate.rs), and their result goes out in the runner's own formats, so
//! `outcome::parse_runner` reads a GPU simulation exactly as it reads the runner's: its JSON
//! summary on stdout and, when a behavior failed, `checker error: ...` on stderr

use serde_json::{Value, json};
use warpspec_lir::gpu::{Blocker, Kind, SubjectKind};
use warpspec_lir::meta::{ModelMeta, Stop as KernelStop};

use crate::check::CheckOptions;
use crate::runner::Simulate;

/// The kernels' error bits, as host/src/generated.rs numbers them
const ERR_INVARIANT: u64 = 1;
const ERR_ENCODING: u64 = 4;
const ERR_DEADLOCK: u64 = 16;

/// The totals of the behaviors a GPU run counts: every one before the first that failed, and
/// that one's own steps
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Walked {
    pub completed: u64,
    /// Steps of the completed behaviors
    pub steps: u64,
    /// Successors Next generated, without Init's states
    pub generated: u64,
    pub max_depth: u64,
}

/// How a GPU run ended: every behavior walked, the first that failed, or an initial state
/// that failed an invariant before any walk
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ended {
    Passed,
    /// Behavior `id` failed with the kernels' error bits `err` and lowest invariant code
    /// `code`, after `steps` steps
    Failed {
        id: u64,
        steps: u64,
        err: u64,
        code: u32,
    },
    /// Init's state `index` failed the invariant `code`
    Init {
        index: usize,
        code: u32,
    },
}

/// What the trace of a failed behavior leads to: one cause, as the CPU runner ranks a
/// behavior's errors at its last step (a deadlock, then an invariant, then an overflow)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cause {
    Deadlock,
    Invariant(u32),
    Overflow,
}

impl Cause {
    pub fn of(err: u64, code: u32) -> Option<Self> {
        if err & ERR_DEADLOCK != 0 {
            Some(Self::Deadlock)
        } else if err & ERR_INVARIANT != 0 {
            Some(Self::Invariant(code))
        } else if err & ERR_ENCODING != 0 {
            Some(Self::Overflow)
        } else {
            None
        }
    }

    fn stop(self) -> KernelStop {
        match self {
            Self::Deadlock => KernelStop {
                err: ERR_DEADLOCK,
                inv: 0,
            },
            Self::Invariant(code) => KernelStop {
                err: ERR_INVARIANT,
                inv: code,
            },
            Self::Overflow => KernelStop {
                err: ERR_ENCODING,
                inv: 0,
            },
        }
    }
}

/// Whether a state with no successor kept fails a behavior: the cfg's CHECK_DEADLOCK, unless
/// `--no-deadlock`, which the kernels take at run time
pub fn deadlock(opts: &CheckOptions, meta: &ModelMeta) -> bool {
    meta.check_deadlock && !opts.no_deadlock
}

/// The blocker for a model whose PROPERTIES the GPU's walks do not check: they check the
/// invariants and deadlock, and the CPU runner also checks each step's `[][A]_v` conjuncts,
/// the initial states' state predicates and each behavior's temporal properties. The default
/// backend simulates such a model on the CPU, and `--gpu` refuses it
pub fn liveness(opts: &CheckOptions, meta: &ModelMeta) -> Option<Blocker> {
    (meta.liveness.is_some() && !opts.generator.skip_liveness).then(|| {
        Blocker::new(
            Kind::Liveness,
            "--simulate checks the cfg's temporal, action and initial-state PROPERTIES only on the CPU; the GPU's walks check invariants and deadlock",
            "pass --skip-liveness to walk the invariants and deadlock alone on the GPU",
        )
        .about(SubjectKind::Flag, "--simulate")
    })
}

/// The blocker for a CUDA build whose kernels have no simulation: cuda-oxide's
pub fn oxide_blocker() -> Blocker {
    Blocker::new(
        Kind::Mode,
        "--simulate walks behaviors with the kernels NVRTC compiles; the cuda-oxide runner has none",
        "unset WARPSPEC_CUDA_BACKEND to simulate with NVRTC",
    )
    .about(SubjectKind::Env, "WARPSPEC_CUDA_BACKEND")
}

/// Why `--simulate` cannot run under WARPSPEC_CUDA_BACKEND=ptx: the direct PTX emitter
/// writes only the search's kernels
pub fn ptx_blocker() -> Blocker {
    Blocker::new(
        Kind::Mode,
        "--simulate walks behaviors with the kernels NVRTC compiles; the direct PTX emitter writes only the search's",
        "unset WARPSPEC_CUDA_BACKEND to simulate with NVRTC (`warpspec install-nvrtc` installs it)",
    )
    .about(SubjectKind::Env, "WARPSPEC_CUDA_BACKEND")
}

/// Init's first state with the lowest nonzero invariant code, which fails the run before any
/// walk, as TLC checks every initial state first
pub fn init_failure(codes: &[u32]) -> Option<Ended> {
    codes
        .iter()
        .enumerate()
        .filter(|&(_, &c)| c != 0)
        .min_by_key(|&(i, &c)| (c, i))
        .map(|(index, &code)| Ended::Init { index, code })
}

/// A finished GPU simulation in the runner's output formats
pub struct Ran {
    pub success: bool,
    /// The JSON summary
    pub stdout: String,
    /// `Error: checker error: ...` when a behavior failed
    pub stderr: String,
    /// What the trace leads to, when a behavior failed
    pub cause: Option<Cause>,
}

/// The run's summary as the CPU runner writes it, and its stop when a behavior failed;
/// `extra` holds what the backend adds, such as its device
pub fn ran(
    meta: &ModelMeta,
    plan: &Simulate,
    walked: &Walked,
    ended: Ended,
    seconds: f64,
    extra: Value,
) -> Ran {
    // Init's states count as generated once, as the search counts them
    let generated = walked.generated + meta.init_generated;
    let failing = match ended {
        Ended::Failed { id, .. } => Some(id),
        _ => None,
    };
    let summary = json!({
        "spec": meta.name, "mode": "simulate", "generated_model": true,
        "state_bytes": meta.words * 8, "init": meta.init_states(), "seconds": seconds,
        "simulation": {
            "seed": plan.seed, "traces": plan.traces, "depth": plan.depth,
            "traces_completed": walked.completed, "states_generated": generated,
            "max_depth_reached": walked.max_depth,
            "mean_depth": if walked.completed == 0 { 0.0 } else { walked.steps as f64 / walked.completed as f64 },
            "states_per_s": generated as f64 / seconds.max(1e-9),
            "failing_trace": failing,
        },
        "extra": extra,
    });
    let cause = match ended {
        Ended::Passed => None,
        Ended::Failed { err, code, .. } => Cause::of(err, code),
        Ended::Init { code, .. } => Some(Cause::Invariant(code)),
    };
    Ran {
        success: cause.is_none(),
        stdout: summary.to_string(),
        stderr: cause.map_or_else(String::new, |c| {
            format!("Error: {}", meta.stop_message(&c.stop()))
        }),
        cause,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::{Verdict, parse_runner};

    fn meta() -> ModelMeta {
        ModelMeta {
            name: "Jugs".into(),
            words: 1,
            init: vec![0, 1],
            init_generated: 2,
            check_deadlock: true,
            invariant_names: vec!["TypeOK".into(), "NotSolved".into()],
            inv_eval_error: 1 << 30,
            inv_overflow: 1 << 29,
            liveness: None,
            symmetry: false,
            int_bits: 64,
        }
    }

    fn plan() -> Simulate {
        Simulate {
            traces: 2000,
            depth: 30,
            seed: 7,
        }
    }

    /// A failed behavior reads as the CPU runner's: the verdict, and the counts before it
    #[test]
    fn a_failed_behavior_reads_as_the_runner_s() {
        let walked = Walked {
            completed: 141,
            steps: 4230,
            generated: 25535,
            max_depth: 30,
        };
        let failed = Ended::Failed {
            id: 141,
            steps: 25,
            err: ERR_INVARIANT | ERR_ENCODING,
            code: 2,
        };
        let r = ran(&meta(), &plan(), &walked, failed, 0.5, json!({}));
        assert_eq!(r.cause, Some(Cause::Invariant(2)));
        let p = parse_runner(r.success, &r.stdout, &r.stderr);
        assert!(
            matches!(&p.verdict, Verdict::Violated { property } if property == "NotSolved"),
            "{:?}",
            p.verdict
        );
        let sim = p.simulation.expect("the counts");
        assert_eq!(
            (
                sim.traces_completed,
                sim.states_generated,
                sim.failing_trace
            ),
            (141, 25537, Some(141))
        );
        assert_eq!(sim.mean_depth, 30.0);

        let dead = ran(
            &meta(),
            &plan(),
            &walked,
            Ended::Failed {
                id: 3,
                steps: 2,
                err: ERR_DEADLOCK,
                code: 0,
            },
            0.5,
            json!({}),
        );
        let p = parse_runner(dead.success, &dead.stdout, &dead.stderr);
        assert!(matches!(p.verdict, Verdict::Deadlock), "{:?}", p.verdict);

        let ok = ran(&meta(), &plan(), &walked, Ended::Passed, 0.5, json!({}));
        let p = parse_runner(ok.success, &ok.stdout, &ok.stderr);
        assert!(matches!(p.verdict, Verdict::Simulated), "{:?}", p.verdict);
        assert_eq!(p.simulation.map(|s| s.failing_trace), Some(None));
    }

    #[test]
    fn init_failure_is_the_first_state_with_the_lowest_code() {
        assert_eq!(init_failure(&[0, 0]), None);
        assert_eq!(
            init_failure(&[0, 2, 1, 1]),
            Some(Ended::Init { index: 2, code: 1 })
        );
    }
}
