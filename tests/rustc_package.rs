//! A verified CPU package built by rustc into a standalone runner, outside the repository: the
//! embedded runtime is written under a temporary directory, the runner builds there against
//! its pinned Cargo.lock, and the child's claim is admitted against exactly its request, then
//! verified by the reference machine through `ReadyRun::bind_packed_claim` and
//! `ReadyRun::accept_claim` to TLC's verdict, counts and trace
//!
//! Every runner builds under one directory outside the checkout, so the host driver and its
//! dependencies compile once and each model recompiles alone

#[path = "../src/runner.rs"]
pub mod runner;
#[path = "support/settled.rs"]
mod settled;

use std::fs;
use std::num::NonZeroU64;
use std::path::Path;

use runner::runtime::Tree;
use runner::rustc::{self, Refused};
use settled::{Settled, p_kept, p_pruned, ring_passes};
use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::{ClosingTotals, WorkerStop};
use warpspec_abi::wire::claim::{
    Admission, BfsExit, ExitClaim, ExpansionFault, Occurrence, Request, Search, SearchExit,
    SuccessorCheck, WalkRequest,
};
use warpspec_gen::pipeline::{
    self as compiler, CompileRequest, CompileTarget, CompiledPackage, EffectGrant, ProbePlatform,
};
use warpspec_host::{Registers, SeenStates};
use warpspec_interp::{
    CompiledRegisters, CompiledSeenStates, Limits, Options, RunConfig, StartupOutcome, startup,
};

const CPU: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));

/// The cut ring: TLC promotes `PROPERTY P` to an invariant, which fails at `x = 2`; the
/// CONSTRAINT and the ACTION_CONSTRAINT each discard that successor, on which TLC still
/// checks it
const CUT: &str = "---- MODULE Cut ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
P == [](x < 2)
Keep == x < 2
Step == x' < 2
====
";

/// A temporary work directory outside the checkout, deleted when the test finishes
fn work_dir() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    outside_checkout(&fs::canonicalize(dir.path()).unwrap());
    dir
}

/// Fails unless `dir` is outside the repository checkout
fn outside_checkout(dir: &Path) {
    let repo = fs::canonicalize(env!("CARGO_MANIFEST_DIR")).unwrap();
    assert!(
        !dir.starts_with(&repo),
        "{} is inside the checkout",
        dir.display()
    );
}

/// What one standalone run gave: the child's evidence, admitted against its request, and the
/// answer the reference machine verified from it
struct Checked {
    claim: ExitClaim,
    registers: Registers,
    seen_states: SeenStates,
    settled: Settled,
}

/// Starts `tla` under `cfg` from a temporary directory, compiles it for the CPU, builds and
/// runs its standalone runner there, and settles the claim it printed
fn check(work: &Path, name: &str, tla: &str, cfg: &str) -> Checked {
    let dir = tempfile::tempdir().unwrap();
    outside_checkout(&fs::canonicalize(dir.path()).unwrap());
    let spec = dir.path().join(format!("{name}.tla"));
    let config = dir.path().join(format!("{name}.cfg"));
    fs::write(&spec, tla).unwrap();
    fs::write(&config, cfg).unwrap();
    startup(
        &spec,
        &config,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("{name}: startup settled the check");
            };
            let snapshot = ready.snapshot().unwrap().clone();
            let input = snapshot.compiler_input(CPU).unwrap();
            let package = compiler::compile(&input, Default::default())
                .unwrap_or_else(|e| panic!("{name}: {e}"));
            let bound = ready.bind_input(&input).unwrap();

            let request = ready.packed_request(&bound, &package)?;
            let runner = rustc::prepare(&package, &request)
                .unwrap()
                .build(work)
                .unwrap_or_else(|e| panic!("{name}: {e:?}"));
            outside_checkout(runner.path());
            let exit = runner
                .run_with(dir.path(), &Default::default())
                .unwrap_or_else(|e| panic!("{name}: {e:?}"));
            let (claim, registers, seen_states) = exit.into_parts();
            assert_eq!(claim.request(), &request);
            let exit = ready.bind_packed_claim(
                &bound,
                &package,
                claim.clone(),
                CompiledRegisters::Unused(ready.prove_unused().unwrap()),
                CompiledSeenStates::Unused(ready.prove_unused().unwrap()),
            )?;
            let (searched, verified) = ready.accept_claim(exit)?;
            let settled = Settled::of(&searched.finish(verified)?.report);
            Ok(Checked {
                claim,
                registers,
                seen_states,
                settled,
            })
        },
    )
    .unwrap_or_else(|stop| panic!("{name}: {stop:?}"))
}

/// The ring's checks, each with TLC's answer: exit 0 with 4 generated, 3 distinct and depth
/// 3 for the pass; exit 12 with 3 generated and 3 distinct, trace x = 0, 1, 2 for the kept
/// violation of the promoted `P`; exit 12 with 3 generated and 2 distinct, trace x = 0, 1 and
/// the discarded x = 2, for a violation on a successor the CONSTRAINT or ACTION_CONSTRAINT
/// discards
const RING_CHECKS: [&str; 4] = [
    "INIT Init\nNEXT Next\n",
    "INIT Init\nNEXT Next\nPROPERTY P\n",
    "INIT Init\nNEXT Next\nPROPERTY P\nCONSTRAINT Keep\n",
    "INIT Init\nNEXT Next\nPROPERTY P\nACTION_CONSTRAINT Step\n",
];

/// The standalone runner settles the ring pass and both kept and pruned violations of the
/// promoted `PROPERTY P` through the ordered trace walk with TLC's counts and traces
#[test]
fn a_cpu_runner_settles_pass_kept_and_pruned_violations_through_the_ordered_walk() {
    let work = work_dir();
    let replayed = Occurrence {
        action: 0,
        emission: 0,
        slot: 0,
        cursor: vec![0],
        copy: 0,
    };

    // pass: TLC exit 0, 4 generated, 3 distinct, depth 3
    let pass = check(work.path(), "Cut", CUT, RING_CHECKS[0]);
    assert_eq!(pass.settled, ring_passes());
    let SearchExit::Bfs(BfsExit::Finished { totals, roots }) = pass.claim.outcome() else {
        panic!("pass: {:?}", pass.claim.outcome());
    };
    assert_eq!(*roots, 1);
    assert_eq!(
        *totals,
        WorkerStop {
            initial: 1,
            generated: 4,
            distinct: 3,
            queue: 0,
            diameter: 3,
        }
    );
    assert_eq!(pass.claim.unverified_totals(), ClosingTotals::Bfs(*totals));
    assert_eq!(pass.registers, Registers::Unchanged {});
    assert_eq!(
        pass.seen_states,
        SeenStates::Recorded {
            states: vec![vec![0], vec![1], vec![2]]
        }
    );

    // kept violation of promoted P: TLC exit 12, 3 generated, 3 distinct, trace 0 -> 1 -> 2
    let kept = check(work.path(), "Cut", CUT, RING_CHECKS[1]);
    assert_eq!(kept.settled, p_kept());
    let SearchExit::Bfs(BfsExit::ExpansionFailure(exit)) = kept.claim.outcome() else {
        panic!("kept: {:?}", kept.claim.outcome());
    };
    assert!(
        matches!(
            &exit.failure,
            ExpansionFault::Check(SuccessorCheck::Invariant {
                which,
                fate: Fate::Kept,
                ..
            }) if which.name.as_str() == "P"
        ),
        "kept: {exit:?}"
    );
    assert_eq!(exit.history.rows.len(), 2);
    assert_eq!(exit.history.rows[0].emissions[0].occurrence, replayed);
    assert_eq!(exit.history.rows[0].emissions[0].candidate.state, vec![1]);
    assert_eq!(
        exit.history.rows[0].emissions[0].candidate.admission,
        Admission::New
    );
    assert_eq!(exit.history.rows[1].emissions[0].occurrence, replayed);
    assert_eq!(exit.history.rows[1].emissions[0].candidate.state, vec![2]);
    assert_eq!(
        exit.history.rows[1].emissions[0].candidate.admission,
        Admission::New
    );
    let ClosingTotals::Bfs(totals) = kept.claim.unverified_totals() else {
        panic!("kept: missing totals");
    };
    assert_eq!(
        (totals.initial, totals.generated, totals.distinct),
        (1, 3, 3)
    );
    assert_eq!(kept.registers, Registers::Unchanged {});
    assert_eq!(
        kept.seen_states,
        SeenStates::Recorded {
            states: vec![vec![0], vec![1], vec![2]]
        }
    );

    // pruned violations under CONSTRAINT Keep and ACTION_CONSTRAINT Step:
    // TLC exit 12, 3 generated, 2 distinct, trace 0 -> 1 -> pruned 2
    for cfg in &RING_CHECKS[2..] {
        let pruned = check(work.path(), "Cut", CUT, cfg);
        assert_eq!(pruned.settled, p_pruned(), "{cfg}");
        let SearchExit::Bfs(BfsExit::ExpansionFailure(exit)) = pruned.claim.outcome() else {
            panic!("{cfg}: {:?}", pruned.claim.outcome());
        };
        assert!(
            matches!(
                &exit.failure,
                ExpansionFault::Check(SuccessorCheck::Invariant {
                    which,
                    fate: Fate::Pruned,
                    ..
                }) if which.name.as_str() == "P"
            ),
            "{cfg}: {exit:?}"
        );
        assert_eq!(exit.history.rows.len(), 2, "{cfg}");
        assert_eq!(exit.history.rows[0].emissions[0].candidate.state, vec![1]);
        assert_eq!(
            exit.history.rows[0].emissions[0].candidate.admission,
            Admission::New
        );
        assert_eq!(exit.history.rows[1].emissions[0].candidate.state, vec![2]);
        assert_eq!(
            exit.history.rows[1].emissions[0].candidate.admission,
            Admission::Pruned
        );
        let ClosingTotals::Bfs(totals) = pruned.claim.unverified_totals() else {
            panic!("{cfg}: missing totals");
        };
        assert_eq!(
            (totals.initial, totals.generated, totals.distinct),
            (1, 3, 2),
            "{cfg}"
        );
        assert_eq!(pruned.registers, Registers::Unchanged {}, "{cfg}");
        assert_eq!(
            pruned.seen_states,
            SeenStates::Recorded {
                states: vec![vec![0], vec![1]]
            },
            "{cfg}"
        );
    }
}

/// A runner built for a four-state ring, inside its own work directory
#[cfg(unix)]
fn ring_runner(work: &Path, dir: &Path) -> rustc::Runner {
    let fixture = dir.join("Ring.tla");
    let config = dir.join("Ring.cfg");
    // a model of its own, which no other test's runner shares a directory with
    let ring = CUT
        .replace("MODULE Cut", "MODULE Ring")
        .replace("% 3", "% 4");
    fs::write(&fixture, ring).unwrap();
    fs::write(&config, "INIT Init\nNEXT Next\n").unwrap();
    startup(
        &fixture,
        &config,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("startup settled the check");
            };
            let input = ready.snapshot().unwrap().compiler_input(CPU).unwrap();
            let package = compiler::compile(&input, Default::default()).unwrap();

            let request = ready.packed_request(&ready.bind_input(&input).unwrap(), &package)?;

            Ok(rustc::prepare(&package, &request)
                .unwrap()
                .build(work)
                .unwrap())
        },
    )
    .unwrap()
}

#[cfg(unix)]
#[test]
fn a_failing_runner_is_refused_even_with_a_complete_claim_on_stdout() {
    use std::os::unix::fs::PermissionsExt;
    use std::process::Command;
    let work = work_dir();
    let dir = tempfile::tempdir().unwrap();
    let runner = ring_runner(work.path(), dir.path());
    let request = serde_json::to_string(runner.request()).unwrap();
    // the runner's own answer, as a passing run prints it
    let good = runner.run_with(dir.path(), &Default::default()).unwrap();
    let answer = |model: &str, request: &str| {
        Command::new(runner.path())
            .env(warpspec_host::EXIT_REQUEST_ENV, request)
            .env(warpspec_host::EXIT_MODEL_ENV, model)
            .output()
            .unwrap()
    };
    let answered = answer(runner.model(), &request);
    assert!(answered.status.success());
    assert_eq!(answered.stdout, good.encode().unwrap());
    assert_eq!(good.claim().request(), runner.request());

    // an exit request takes no arguments: the runner refuses them and prints no claim
    let refused = Command::new(runner.path())
        .env(warpspec_host::EXIT_REQUEST_ENV, &request)
        .env(warpspec_host::EXIT_MODEL_ENV, runner.model())
        .arg("check")
        .output()
        .unwrap();
    assert!(!refused.status.success());
    assert!(refused.stdout.is_empty());
    // the child answers only for the model it was built with, named by its label: neither the
    // request's identity nor another label names it
    for model in [runner.request().model.as_str(), "Other"] {
        let identity = answer(model, &request);
        assert!(!identity.status.success(), "{model}");
        assert!(identity.stdout.is_empty(), "{model}");
    }
    let mut foreign = runner.request().clone();
    foreign.model = "Other".to_owned().try_into().unwrap();
    let mismatch = answer(runner.model(), &serde_json::to_string(&foreign).unwrap());
    assert!(!mismatch.status.success());
    assert!(mismatch.stdout.is_empty());
    let mut foreign = runner.request().clone();
    foreign.encoding = warpspec_abi::wire::claim::Encoding::Packed {
        artifact: warpspec_abi::wire::claim::ArtifactId::from_hex(&"ab".repeat(32)).unwrap(),
    };
    let mismatch = answer(runner.model(), &serde_json::to_string(&foreign).unwrap());
    assert!(!mismatch.status.success());
    assert!(mismatch.stdout.is_empty());
    let unnamed = Command::new(runner.path())
        .env(warpspec_host::EXIT_REQUEST_ENV, &request)
        .output()
        .unwrap();
    assert!(!unnamed.status.success());
    assert!(unnamed.stdout.is_empty());
    // a run of another identity gets a claim bound to its own request from the same runner
    let other = Request {
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        ..runner.request().clone()
    };
    let theirs = answer(runner.model(), &serde_json::to_string(&other).unwrap());
    assert!(theirs.status.success());
    let theirs = runner::receive(&other, &theirs.stdout).unwrap();
    assert_eq!(theirs.claim().request(), &other);
    assert!(
        runner::receive(
            runner.request(),
            &answer(runner.model(), &serde_json::to_string(&other).unwrap()).stdout
        )
        .is_err()
    );

    // the runner damaged into one that prints the same complete claim and then fails
    let original = dir.path().join("original-runner");
    fs::copy(runner.path(), &original).unwrap();
    fs::write(
        runner.path(),
        format!("#!/bin/sh\n'{}'\nexit 1\n", original.display()),
    )
    .unwrap();
    fs::set_permissions(runner.path(), fs::Permissions::from_mode(0o755)).unwrap();
    let damaged = answer(runner.model(), &request);
    assert_eq!(damaged.status.code(), Some(1));
    assert_eq!(damaged.stdout, answered.stdout);
    assert!(runner.run_with(dir.path(), &Default::default()).is_err());
    // the next build of the same request replaces the damaged runner
    let rebuilt = ring_runner(work.path(), dir.path());
    assert_eq!(rebuilt.path(), runner.path());
    assert_ne!(rebuilt.request().execution, runner.request().execution);
    assert_ne!(rebuilt.request().startup, runner.request().startup);
    assert_eq!(rebuilt.request().encoding, runner.request().encoding);
    assert_eq!(rebuilt.model(), runner.model());
    assert_eq!(
        rebuilt
            .run_with(dir.path(), &Default::default())
            .unwrap()
            .claim()
            .outcome(),
        good.claim().outcome()
    );
}

/// The request a runner for the ring would answer
fn ring_request(model: &str, package: &CompiledPackage) -> Request {
    let meta = &package.lir().unwrap().meta;
    Request {
        startup: package.startup_id(),
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        encoding: package.encoding(),
        model: model.to_owned().try_into().unwrap(),
        words: NonZeroU64::new(meta.words).unwrap(),
        deadlock: meta.check_deadlock,
        liveness: false,
        search: Search::Bfs,
    }
}

/// Every refusal is a typed value from `prepare`, which starts no process: only a prepared
/// source can be built
#[test]
fn probes_other_targets_and_mismatched_requests_are_refused_before_any_build() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Cut.tla");
    let config = dir.path().join("Cut.cfg");
    fs::write(&spec, CUT).unwrap();
    fs::write(&config, "INIT Init\nNEXT Next\nPROPERTY P\n").unwrap();
    startup(
        &spec,
        &config,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("startup settled the check");
            };
            let snapshot = ready.snapshot().unwrap().clone();
            let compile = |request| {
                compiler::compile(
                    &snapshot.compiler_input(request).unwrap(),
                    Default::default(),
                )
                .unwrap()
            };
            let cpu = compile(CPU);
            let identity = ready.claim_request(
                &ready
                    .bind_input(&snapshot.compiler_input(CPU).unwrap())
                    .unwrap(),
            )?;
            let request = ring_request(identity.model.as_str(), &cpu);
            assert!(rustc::prepare(&cpu, &request).is_ok());
            assert!(rustc::prepare(&cpu, &ring_request("Cut \"quoted\"", &cpu)).is_err());
            for probe in [ProbePlatform::Cpu, ProbePlatform::Gpu] {
                let package = compile(CompileRequest::probe(probe));
                let refused = rustc::prepare(&package, &request).unwrap_err();
                match probe {
                    ProbePlatform::Cpu => assert!(matches!(refused, Refused::Probe)),
                    ProbePlatform::Gpu => {
                        assert!(matches!(refused, Refused::Target(CompileTarget::Gpu)))
                    }
                }
            }
            let gpu = compile(CompileRequest::verdict(CompileTarget::Gpu));
            assert!(matches!(
                rustc::prepare(&gpu, &request),
                Err(Refused::Target(CompileTarget::Gpu))
            ));
            let mut wide = request.clone();
            wide.words = NonZeroU64::new(2).unwrap();
            assert!(matches!(
                rustc::prepare(&cpu, &wide),
                Err(Refused::Request("state width"))
            ));
            let mut deadlock = request.clone();
            deadlock.deadlock = !deadlock.deadlock;
            assert!(matches!(
                rustc::prepare(&cpu, &deadlock),
                Err(Refused::Request("deadlock checking"))
            ));
            let mut live = request.clone();
            live.liveness = true;
            assert!(matches!(
                rustc::prepare(&cpu, &live),
                Err(Refused::Request("liveness checking"))
            ));
            let mut dfid_small = request.clone();
            dfid_small.search = Search::Dfid {
                bound: NonZeroU64::new(1).unwrap(),
                max_set_size: NonZeroU64::new(1_000_000).unwrap(),
            };
            assert!(matches!(
                rustc::prepare(&cpu, &dfid_small),
                Err(Refused::Request("depth-limited search"))
            ));
            let mut dfid_ok = request.clone();
            dfid_ok.search = Search::Dfid {
                bound: NonZeroU64::new(2).unwrap(),
                max_set_size: NonZeroU64::new(1_000_000).unwrap(),
            };
            assert!(rustc::prepare(&cpu, &dfid_ok).is_ok());
            for bad_walk in [
                Search::Simulate(WalkRequest {
                    seed: 1,
                    depth: std::num::NonZeroU64::MIN,
                    workers: std::num::NonZeroU32::MIN,
                    requested: NonZeroU64::new(2).unwrap(),
                    selected_walk: Some(2),
                    actions: 1,
                }),
                Search::Generate(WalkRequest {
                    seed: 1,
                    depth: std::num::NonZeroU64::MIN,
                    workers: std::num::NonZeroU32::MIN,
                    requested: NonZeroU64::new(2).unwrap(),
                    selected_walk: Some(3),
                    actions: 1,
                }),
            ] {
                let mut walk = request.clone();
                walk.search = bad_walk;
                assert!(matches!(
                    rustc::prepare(&cpu, &walk),
                    Err(Refused::Request("walk selection"))
                ));
            }
            let mut walk_ok = request.clone();
            walk_ok.search = Search::Simulate(WalkRequest {
                seed: 1,
                depth: std::num::NonZeroU64::MIN,
                workers: std::num::NonZeroU32::MIN,
                requested: NonZeroU64::new(2).unwrap(),
                selected_walk: Some(1),
                actions: 1,
            });
            assert!(rustc::prepare(&cpu, &walk_ok).is_ok());
            Ok(())
        },
    )
    .unwrap();
}

/// The runtime is written outside the checkout and names nothing in it, and a tree that
/// differs from the embedded one is refused rather than built
#[test]
fn the_runtime_extracts_outside_the_checkout_and_refuses_a_changed_tree() {
    let dir = tempfile::tempdir().unwrap();
    let base = fs::canonicalize(dir.path()).unwrap();
    outside_checkout(&base);
    let tree = Tree::extract(&base).unwrap();
    assert_eq!(tree.root(), base.join("runtime").join(Tree::hash()));
    for rel in [
        "host/Cargo.toml",
        "host/Cargo.lock",
        "host/src/main.rs",
        "abi/Cargo.toml",
        "intern/Cargo.toml",
        "store/Cargo.toml",
        "trace/Cargo.toml",
        "value/Cargo.toml",
        "tableau/Cargo.toml",
    ] {
        assert!(tree.root().join(rel).is_file(), "{rel}");
    }
    assert!(!tree.root().join("kernels").exists());
    // every manifest and the lock name their siblings by relative path inside the tree
    let repo = env!("CARGO_MANIFEST_DIR");
    for rel in [
        "host/Cargo.toml",
        "host/Cargo.lock",
        "intern/Cargo.toml",
        "trace/Cargo.toml",
    ] {
        let text = fs::read_to_string(tree.root().join(rel)).unwrap();
        assert!(!text.contains(repo), "{rel} names the checkout");
    }
    let lock = fs::read_to_string(tree.root().join("host/Cargo.lock")).unwrap();
    let lock: toml::Table = toml::from_str(&lock).unwrap();
    for package in lock["package"].as_array().unwrap() {
        let name = package["name"].as_str().unwrap();
        if name.starts_with("warpspec-") {
            assert!(package.get("source").is_none(), "{name} is not by path");
        }
    }
    // extracting again reuses the identical tree
    assert_eq!(Tree::extract(&base).unwrap(), tree);

    let main = tree.root().join("host/src/main.rs");
    let text = fs::read_to_string(&main).unwrap();
    fs::write(&main, format!("{text}\n")).unwrap();
    assert!(Tree::extract(&base).is_err());
    fs::write(&main, &text).unwrap();
    assert_eq!(Tree::extract(&base).unwrap(), tree);

    let config = tree.root().join("host/.cargo/config.toml");
    fs::create_dir_all(config.parent().unwrap()).unwrap();
    fs::write(&config, "[build]\nrustflags = [\"--cfg\", \"stray\"]\n").unwrap();
    assert!(Tree::extract(&base).is_err());
    // a stray empty directory is refused too
    fs::remove_file(&config).unwrap();
    assert!(Tree::extract(&base).is_err());
    fs::remove_dir(config.parent().unwrap()).unwrap();
    assert_eq!(Tree::extract(&base).unwrap(), tree);

    // concurrent same-process extractions into a fresh directory never collide on staging
    let fresh = tempfile::tempdir().unwrap();
    let fresh_base = fs::canonicalize(fresh.path()).unwrap();
    let trees: Vec<Tree> = std::thread::scope(|s| {
        (0..6)
            .map(|_| s.spawn(|| Tree::extract(&fresh_base).unwrap()))
            .collect::<Vec<_>>()
            .into_iter()
            .map(|h| h.join().unwrap())
            .collect()
    });
    for t in &trees[1..] {
        assert_eq!(t, &trees[0]);
    }

    // a symlink in place of the runtime root is refused
    #[cfg(unix)]
    {
        let linked = tempfile::tempdir().unwrap();
        let linked_base = fs::canonicalize(linked.path()).unwrap();
        let parent = linked_base.join("runtime");
        fs::create_dir_all(&parent).unwrap();
        std::os::unix::fs::symlink(tree.root(), parent.join(Tree::hash())).unwrap();
        assert!(Tree::extract(&linked_base).is_err());
    }
}
