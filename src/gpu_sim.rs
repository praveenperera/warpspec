//! `--simulate` on a GPU backend, shared by Metal (`crate::metal`) and CUDA through NVRTC
//! or direct PTX (`crate::cuda`): the kernels walk the same behaviors from a seed as the CPU runner
//! (host/src/simulate.rs), and their result goes out in the runner's own formats, so
//! `outcome::parse_runner` reads a GPU simulation exactly as it reads the runner's: its JSON
//! summary on stdout and, when a behavior failed, `checker error: ...` on stderr

use serde_json::{Value, json};
use warpspec_lir::gpu::{Blocker, Kind, Location, SubjectKind};
use warpspec_lir::meta::{
    InitCutoff, InitItem, Liveness, ModelMeta, PrunedFail, Stop as KernelStop,
};

use crate::check::CheckOptions;
use crate::runner::{SimSeed, Simulate};

/// The kernels' error bits, shared with the GPU orchestration crate
use warpspec_gpu::abi::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT};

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

/// An initial state that fails an invariant before any walk: one Init keeps, by index into
/// its states, or one the CONSTRAINT prunes, by index into the model's `init_pruned`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitAt {
    Kept(usize),
    Pruned(usize),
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
    /// Init's state `at` failed the invariant `code`
    Init {
        at: InitAt,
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
            Self::Deadlock => KernelStop::new(ERR_DEADLOCK, 0),
            Self::Invariant(code) => KernelStop::new(ERR_INVARIANT, code),
            Self::Overflow => KernelStop::new(ERR_ENCODING, 0),
        }
    }
}

/// Whether a state with no successor kept fails a behavior: the cfg's CHECK_DEADLOCK, unless
/// `--no-deadlock`, which the kernels take at run time
pub fn deadlock(opts: &CheckOptions, meta: &ModelMeta) -> bool {
    meta.check_deadlock && !opts.no_deadlock
}

/// How a simulation with PROPERTIES runs on the GPU anyway
const SKIP_HINT: &str =
    "pass --skip-liveness to simulate only the invariants and deadlock on the GPU";

/// Why the GPU cannot simulate a model with PROPERTY `name` (declared at `at`): its kernels
/// check the invariants and deadlock on each behavior, and the CPU runner alone checks the
/// PROPERTIES, initial-state, `[][A]_v` and temporal alike
pub fn property_blocker(name: &str, at: Option<Location>) -> Blocker {
    Blocker::new(
        Kind::Liveness,
        format!(
            "PROPERTY {name} is checked on each simulated behavior, which only the CPU runner does"
        ),
        SKIP_HINT,
    )
    .about(SubjectKind::Property, name)
    .at(at)
}

/// The blockers of a simulation whose model has PROPERTIES the GPU cannot check, one per
/// PROPERTY the model's liveness tables name; none under `--skip-liveness`
pub fn property_blockers(opts: &CheckOptions, meta: &ModelMeta) -> Vec<Blocker> {
    if opts.generator.skip_liveness {
        return Vec::new();
    }
    match &meta.liveness {
        None => Vec::new(),
        Some(Liveness::Lowered(l)) => {
            let mut names: Vec<&str> = Vec::new();
            let all = l
                .init
                .iter()
                .map(|(n, _)| n)
                .chain(l.action.iter().map(|(n, _)| n));
            for n in all.chain(l.checks.iter().map(|c| &c.property)) {
                if !names.contains(&n.as_str()) {
                    names.push(n);
                }
            }
            names
                .into_iter()
                .map(|n| property_blocker(n, None))
                .collect()
        }
        Some(Liveness::Unsupported(_)) => vec![Blocker::new(
            Kind::Liveness,
            "the cfg's PROPERTIES are checked on each simulated behavior, which only the CPU runner does",
            SKIP_HINT,
        )],
    }
}

/// The blockers the generator gave a check, with each liveness one restated for a
/// simulation, which checks the PROPERTIES on each behavior rather than in a liveness pass,
/// and one for TLC's `seed`, whose draws only the CPU walk refuses
pub fn for_simulation(blockers: Vec<Blocker>, seed: SimSeed) -> Vec<Blocker> {
    let mut out: Vec<Blocker> = blockers
        .into_iter()
        .map(|b| match (&b.kind, &b.subject) {
            (Kind::Liveness, Some(s)) if s.kind == SubjectKind::Property => {
                property_blocker(&s.name, b.location.as_deref().cloned())
            }
            _ => b,
        })
        .collect();
    if seed.refuses_draws() {
        out.push(tlc_seed_blocker());
    }
    out
}

/// The blocker for a simulation from TLC's `-seed`: only the CPU walk can tell a choice whose
/// outcome depends on TLC's draws, which warpspec does not reproduce, and refuse it
fn tlc_seed_blocker() -> Blocker {
    Blocker::new(
        Kind::Mode,
        "-seed asks for the behaviors TLC's simulator draws, which only the CPU walk checks it does not need to reproduce",
        "drop -seed to simulate on the GPU with warpspec's own random seed",
    )
    .about(SubjectKind::Flag, "-seed")
}

/// The blocker for a CUDA build whose kernels have no simulation: cuda-oxide's
pub fn oxide_blocker() -> Blocker {
    Blocker::new(
        Kind::Mode,
        "--simulate walks behaviors with the kernels NVRTC or the direct PTX emitter writes; the cuda-oxide runner has none",
        "unset WARPSPEC_CUDA_BACKEND to simulate with the kernels written as PTX",
    )
    .about(SubjectKind::Env, "WARPSPEC_CUDA_BACKEND")
}

/// The first initial state in Init's order (`init_at`) with a nonzero invariant code, `codes`
/// holding each kept one's, which fails the run before any walk, as TLC checks every initial
/// state first (kept and CONSTRAINT-pruned alike)
pub fn init_failure(
    codes: &[u32],
    meta: &ModelMeta,
) -> Result<Option<Ended>, warpspec_lir::meta::InitError> {
    let init = meta.init_evidence()?;
    let codes = init.invariants(codes)?;
    for (_, item) in init.items() {
        let (at, code) = match item {
            InitItem::Kept(i) if codes[i] != 0 => (InitAt::Kept(i), codes[i]),
            InitItem::Kept(_) => continue,
            InitItem::Pruned(j) => match init.pruned()[j] {
                PrunedFail::Invariant(code) => (InitAt::Pruned(j), code),
                PrunedFail::Property { .. } | PrunedFail::Truncated => continue,
            },
        };
        return Ok(Some(Ended::Init { at, code }));
    }
    Ok(None)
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
        "simulation": warpspec_abi::wire::Simulation {
            init_generated: meta.init_generated, temporal_checks: 0,
            seed: Some(match plan.seed {
                crate::runner::SimSeed::Own(n)=>warpspec_abi::wire::Seed::Native(n),
                crate::runner::SimSeed::Tlc(n)=>warpspec_abi::wire::Seed::Tlc(n),
            }), traces:Some(plan.traces),depth:Some(plan.depth),
            traces_completed:walked.completed,states_generated:generated,max_depth_reached:walked.max_depth,
            mean_depth:if walked.completed==0{0.0}else{walked.steps as f64/walked.completed as f64},
            states_per_s:Some(generated as f64/seconds.max(1e-9)),failing_trace:failing,
        },
        "extra": extra,
    });
    const SIM_KNOWN_ERRORS: u64 = ERR_INVARIANT | ERR_ENCODING | ERR_DEADLOCK;
    let (success, cause, stop, bad_err) = match ended {
        Ended::Passed => (true, None, None, None),
        Ended::Failed { err, code, .. } => {
            if err == 0
                || (err & !SIM_KNOWN_ERRORS) != 0
                || (err & ERR_INVARIANT != 0 && meta.inv_failure(code).is_none())
            {
                (false, None, None, Some(err))
            } else {
                let c = Cause::of(err, code);
                (false, c, c.map(Cause::stop), None)
            }
        }
        Ended::Init { code, .. } => (
            false,
            Some(Cause::Invariant(code)),
            Some(KernelStop::in_init(
                ERR_INVARIANT,
                code,
                InitCutoff {
                    generated: meta.init_generated,
                    distinct: 0,
                },
            )),
            None,
        ),
    };
    let mut summary = summary;
    if let Some(o) = summary.as_object_mut() {
        if let Some(s) = stop.as_ref() {
            o.insert(
                "runner_stop".into(),
                crate::outcome::gpu_stop_value(meta, s),
            );
        } else if let Some(err) = bad_err {
            o.insert(
                "runner_stop".into(),
                json!(warpspec_abi::wire::RunnerStop {
                    message: Some(format!("unrecognized GPU simulation error bits {err:#x}")),
                    ..warpspec_abi::wire::RunnerStop::new(warpspec_abi::StopReason::RunnerError)
                }),
            );
        }
    }
    let stderr = match (&stop, bad_err) {
        (Some(s), _) => format!("Error: {}", meta.stop_message(s)),
        (None, Some(err)) => format!("Error: unrecognized GPU simulation error bits {err:#x}"),
        (None, None) => String::new(),
    };
    Ran {
        success,
        stdout: summary.to_string(),
        stderr,
        cause,
    }
}

/// Decrements a GPU simulation's `states_generated` by one when its failing behavior stopped on
/// a non-pruning Next evaluation failure (not a `CONSTRAINT`/`ACTION_CONSTRAINT` fault or a
/// pruned-successor sequence truncation), matching `host/src/simulate.rs` and TLC, which do not
/// count a Next evaluation that raised before producing a state.
pub fn adjust_next_overflow_generated(
    report: &mut crate::report::Draft,
    verdict: &crate::outcome::Verdict,
) {
    use crate::outcome::{EvalError, OverflowSite, Verdict};
    let non_pruning_next = match verdict {
        Verdict::Error(EvalError::Next { stage, .. }) => !stage.is_pruning(),
        Verdict::Error(EvalError::Composed { .. } | EvalError::Incomplete { .. }) => true,
        Verdict::EncodingLimit(OverflowSite::Next { site, .. }) => {
            *site != Some(warpspec_host::generated::TRUNCATED_SITE)
        }
        _ => false,
    };
    if !non_pruning_next {
        return;
    }
    if let Some(sim) = report.simulation.as_mut()
        && let Some(run) = sim.run.as_mut()
    {
        run.states_generated = run.states_generated.saturating_sub(1);
        run.states_per_s = run.states_generated as f64 / run.seconds.max(1e-9);
    }
    if let Some(runner) = report.runner.as_mut() {
        let top_secs = runner.get("seconds").and_then(Value::as_f64);
        if let Some(sim) = runner.get_mut("simulation").and_then(Value::as_object_mut) {
            let generated = sim
                .get("states_generated")
                .and_then(Value::as_u64)
                .unwrap_or(0)
                .saturating_sub(1);
            sim.insert("states_generated".into(), json!(generated));
            if let Some(secs) = top_secs.or_else(|| sim.get("seconds").and_then(Value::as_f64)) {
                sim.insert(
                    "states_per_s".into(),
                    json!(generated as f64 / secs.max(1e-9)),
                );
            }
        }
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
            view: false,
            view_init_error: false,
            inv_one_code: false,
            dense_key_bits: 0,
            int_bits: 64,
            runtime: None,
            invariant_failed: false,
            pruned: Default::default(),
            init_at: Vec::new(),
            tlc_action_ids: Vec::new(),
        }
    }

    fn plan() -> Simulate {
        Simulate {
            traces: 2000,
            depth: 30,
            seed: SimSeed::Own(7),
            aril: 0,
            file: None,
            unbounded_depth: false,
            workers: 1,
            num: Some(2000),
        }
    }

    /// TLC's seed keeps a simulation off the GPU, whose walk cannot refuse a draw, and
    /// warpspec's own seed leaves the generator's blockers as they were
    #[test]
    fn a_tlc_seed_walks_on_the_cpu() {
        let blocked = for_simulation(Vec::new(), SimSeed::Tlc(-3));
        assert_eq!(blocked.len(), 1);
        assert!(matches!(blocked[0].kind, Kind::Mode));
        assert_eq!(
            blocked[0]
                .subject
                .as_ref()
                .map(|s| (s.kind, s.name.as_str())),
            Some((SubjectKind::Flag, "-seed"))
        );
        assert!(for_simulation(Vec::new(), SimSeed::Own(7)).is_empty());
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

        // Zero, unknown, or undecodable-invariant simulation error bits never report a TLC verdict
        for (bad_err, bad_code) in [
            (0u64, 0u32),
            (1 << 60, 0),
            (ERR_DEADLOCK | (1 << 60), 0),
            (ERR_DEADLOCK | ERR_INVARIANT, 0),
        ] {
            let bad = ran(
                &meta(),
                &plan(),
                &walked,
                Ended::Failed {
                    id: 1,
                    steps: 1,
                    err: bad_err,
                    code: bad_code,
                },
                0.5,
                json!({}),
            );
            assert!(!bad.success, "bad_err={bad_err:#x}");
            let p = parse_runner(bad.success, &bad.stdout, &bad.stderr);
            assert!(
                matches!(
                    p.verdict,
                    Verdict::Stopped(crate::outcome::Stop {
                        kind: crate::outcome::StopKind::Runner,
                        ..
                    })
                ),
                "bad_err={bad_err:#x}: {:?}",
                p.verdict
            );
        }
    }

    #[test]
    fn init_failure_follows_init_order() {
        let mut m = meta();
        m.init = vec![0, 1, 2, 3];
        assert_eq!(init_failure(&[0, 0, 0, 0], &m).unwrap(), None);
        // earlier Init state failing code 2 beats a later Init state failing code 1
        assert_eq!(
            init_failure(&[0, 2, 1, 1], &m).unwrap(),
            Some(Ended::Init {
                at: InitAt::Kept(1),
                code: 2
            })
        );
        // a pruned initial state fails too, ordered with kept states by `init_at`; a property's
        // code and a sequence cut short are no invariant's
        let pruned = |init: Vec<u32>, init_at: Vec<u32>| ModelMeta {
            pruned: warpspec_lir::meta::Pruned::Checked(warpspec_lir::meta::PrunedCodes {
                init,
                property: 1 << 28,
                truncated: 1 << 27,
                cursor_words: 1,
            }),
            init_at,
            ..meta()
        };
        let m = pruned(vec![1 << 28 | 1, 1 << 27, 2], Vec::new());
        assert_eq!(
            init_failure(&[0, 0], &m).unwrap(),
            Some(Ended::Init {
                at: InitAt::Pruned(2),
                code: 2
            })
        );
        // without init_at, kept states come before pruned states
        assert_eq!(
            init_failure(&[0, 2], &m).unwrap(),
            Some(Ended::Init {
                at: InitAt::Kept(1),
                code: 2
            })
        );
        // with init_at placing a pruned failure before a kept failure, the pruned one wins
        let m = pruned(vec![1 << 28 | 1, 2], vec![1, 2, 0, 0]);
        assert_eq!(
            init_failure(&[0, 1], &m).unwrap(),
            Some(Ended::Init {
                at: InitAt::Pruned(1),
                code: 2
            })
        );
    }

    #[test]
    fn next_overflow_adjustment_matches_cpu_simulation_counts() {
        use crate::outcome::{CheckStage, EvalError, OverflowSite, Raised, SimRun};
        use crate::report::{Draft, Simulation};
        let make_draft = || {
            let mut d = Draft::new(None);
            d.simulation = Some(Simulation {
                plan: plan(),
                run: Some(SimRun {
                    temporal_checks: 0,
                    initial: None,
                    traces_completed: 0,
                    states_generated: 11,
                    max_depth_reached: 0,
                    mean_depth: 0.0,
                    states_per_s: 1100.0,
                    failing_trace: Some(0),
                    seconds: 0.01,
                }),
            });
            d.runner = Some(json!({
                "seconds": 0.01,
                "simulation": { "states_generated": 11, "states_per_s": 1100.0 }
            }));
            d
        };

        // non-pruning Next evaluation error decrements states_generated by 1 and recomputes
        // runner["simulation"]["states_per_s"] using the top-level runner["seconds"] that ran() emits
        let mut d = make_draft();
        adjust_next_overflow_generated(
            &mut d,
            &Verdict::Error(EvalError::Next {
                action: Some("Div".into()),
                raised: Raised::Module,
                stage: CheckStage::Next,
                keep_call_stack: Default::default(),
            }),
        );
        let run = d.simulation.as_ref().unwrap().run.as_ref().unwrap();
        assert_eq!(run.states_generated, 10);
        assert!(
            (run.states_per_s - 1000.0).abs() < 1e-6,
            "{}",
            run.states_per_s
        );
        let runner_sim = &d.runner.as_ref().unwrap()["simulation"];
        assert_eq!(runner_sim["states_generated"], 10);
        assert!(
            (runner_sim["states_per_s"].as_f64().unwrap() - 1000.0).abs() < 1e-6,
            "{}",
            runner_sim["states_per_s"]
        );

        // also verifies ran() -> parse_runner() -> adjust_next_overflow_generated() end to end
        let r = ran(
            &meta(),
            &plan(),
            &Walked {
                completed: 0,
                steps: 0,
                generated: 9,
                max_depth: 0,
            },
            Ended::Failed {
                id: 0,
                steps: 0,
                err: ERR_ENCODING,
                code: 0,
            },
            0.01,
            json!({"device": "test"}),
        );
        let parsed = parse_runner(r.success, &r.stdout, &r.stderr);
        let mut d_end_to_end = Draft::new(None);
        d_end_to_end.runner = parsed.raw;
        d_end_to_end.simulation = Some(Simulation {
            plan: plan(),
            run: parsed.simulation,
        });
        adjust_next_overflow_generated(&mut d_end_to_end, &parsed.verdict);
        let run = d_end_to_end
            .simulation
            .as_ref()
            .unwrap()
            .run
            .as_ref()
            .unwrap();
        assert_eq!(run.states_generated, 10);
        assert!(
            (run.states_per_s - 1000.0).abs() < 1e-6,
            "{}",
            run.states_per_s
        );
        assert_eq!(
            d_end_to_end.runner.as_ref().unwrap()["simulation"]["states_generated"],
            10
        );
        assert!(
            (d_end_to_end.runner.as_ref().unwrap()["simulation"]["states_per_s"]
                .as_f64()
                .unwrap()
                - 1000.0)
                .abs()
                < 1e-6
        );

        // CONSTRAINT fault leaves states_generated unchanged (TLC generated the successor)
        let mut d = make_draft();
        adjust_next_overflow_generated(
            &mut d,
            &Verdict::Error(EvalError::Next {
                action: Some("Step".into()),
                raised: Raised::Error,
                stage: CheckStage::Constraint,
                keep_call_stack: Default::default(),
            }),
        );
        assert_eq!(
            d.simulation
                .as_ref()
                .unwrap()
                .run
                .as_ref()
                .unwrap()
                .states_generated,
            11
        );

        // pruned-successor truncation leaves states_generated unchanged
        let mut d = make_draft();
        adjust_next_overflow_generated(
            &mut d,
            &Verdict::EncodingLimit(OverflowSite::Next {
                action: Some("Step".into()),
                site: Some(warpspec_host::generated::TRUNCATED_SITE),
            }),
        );
        assert_eq!(
            d.simulation
                .as_ref()
                .unwrap()
                .run
                .as_ref()
                .unwrap()
                .states_generated,
            11
        );
    }
}
