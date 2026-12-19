//! A verified CPU package built by rustc into a standalone runner, outside the repository: the
//! embedded runtime is written under a temporary directory, the runner builds there against
//! its pinned Cargo.lock, and the child's claim is admitted against exactly its request
//!
//! Every runner builds under one directory outside the checkout, so the host driver and its
//! dependencies compile once and each model recompiles alone

#[path = "../src/runner.rs"]
pub mod runner;

use std::fs;
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

use runner::runtime::Tree;
use runner::rustc::{self, Refused};
use warpspec_abi::wire::claim::{
    EngineStop, ExitClaim, Progress, Request, Search, SearchExit, Stop as Stop_,
};
use warpspec_gen::pipeline::{
    self as compiler, CompileRequest, CompileTarget, CompiledPackage, EffectGrant, ProbePlatform,
};
use warpspec_host::{Registers, SeenStates};
use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};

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

/// The directory every runner builds under: outside the checkout, kept between runs so the
/// host's dependencies compile once
fn work() -> &'static Path {
    static WORK: OnceLock<PathBuf> = OnceLock::new();
    WORK.get_or_init(|| {
        let dir = std::env::temp_dir().join("warpspec-rustc-package");
        fs::create_dir_all(&dir).unwrap();
        let dir = fs::canonicalize(dir).unwrap();
        outside_checkout(&dir);
        dir
    })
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

/// What one standalone run gave: the child's evidence, admitted against its request
struct Checked {
    claim: ExitClaim,
    registers: Registers,
    seen_states: SeenStates,
}

/// The run's request under the runner's model name: the host finds a model by its module's
/// name, which a run's identity is not, until the host names models by string
fn named(request: Request) -> Request {
    Request {
        model: rustc::MODEL.to_owned().try_into().unwrap(),
        ..request
    }
}

/// Starts `tla` under `cfg` from a temporary directory, compiles it for the CPU, builds and
/// runs its standalone runner there
fn check(name: &str, tla: &str, cfg: &str) -> Checked {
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
            let request = named(ready.claim_request(&bound)?);
            let runner = rustc::prepare(&package, &request)
                .unwrap()
                .build(work())
                .unwrap_or_else(|e| panic!("{name}: {e:?}"));
            outside_checkout(runner.path());
            let exit = runner
                .run(dir.path())
                .unwrap_or_else(|e| panic!("{name}: {e:?}"));
            let (claim, registers, seen_states) = exit.into_parts();
            assert_eq!(claim.request(), &request);
            Ok(Checked {
                claim,
                registers,
                seen_states,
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

/// The host names a successor by its slot and the family cursor it was built from, and every
/// verified module walks its slots with a cursor, which the host's build callbacks do not
/// report yet: the runner stops with a typed refusal and no part of an answer
#[test]
fn a_cpu_runner_without_ordered_build_evidence_claims_no_answer() {
    for cfg in RING_CHECKS {
        let c = check("Cut", CUT, cfg);
        match c.claim.outcome() {
            SearchExit::Stopped(EngineStop {
                reason: Stop_::Refusal { reason },
                progress: Progress::Unavailable,
            }) => assert_eq!(reason.as_str(), "missing original build evidence", "{cfg}"),
            other => panic!("{cfg}: expected a refusal, got {other:?}"),
        }
        assert_eq!(c.registers, Registers::Unavailable {}, "{cfg}");
        assert_eq!(c.seen_states, SeenStates::Unavailable {}, "{cfg}");
    }
}

/// A runner built for a four-state ring, a model of its own, so no other test runs the runner
/// this one damages
fn ring_runner(dir: &Path) -> rustc::Runner {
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
            let request = named(ready.claim_request(&ready.bind_input(&input).unwrap())?);
            Ok(rustc::prepare(&package, &request)
                .unwrap()
                .build(work())
                .unwrap())
        },
    )
    .unwrap()
}

#[cfg(unix)]
#[test]
fn a_failing_runner_is_refused_even_with_a_complete_claim_on_stdout() {
    use std::os::unix::fs::PermissionsExt;
    let dir = tempfile::tempdir().unwrap();
    let runner = ring_runner(dir.path());
    let request = serde_json::to_string(runner.request()).unwrap();
    // the runner's own answer, as a passing run prints it
    let good = runner.run(dir.path()).unwrap();
    let answered = Command::new(runner.path())
        .env(warpspec_host::EXIT_REQUEST_ENV, &request)
        .output()
        .unwrap();
    assert!(answered.status.success());
    assert_eq!(answered.stdout, good.encode().unwrap());
    assert_eq!(good.claim().request(), runner.request());

    // an exit request takes no arguments: the runner refuses them and prints no claim
    let refused = Command::new(runner.path())
        .env(warpspec_host::EXIT_REQUEST_ENV, &request)
        .arg("check")
        .output()
        .unwrap();
    assert!(!refused.status.success());
    assert!(refused.stdout.is_empty());
    // the child answers only for the model it was built with
    let other = Request {
        model: "Ring".to_owned().try_into().unwrap(),
        ..runner.request().clone()
    };
    let identity = Command::new(runner.path())
        .env(
            warpspec_host::EXIT_REQUEST_ENV,
            serde_json::to_string(&other).unwrap(),
        )
        .output()
        .unwrap();
    assert!(!identity.status.success());
    assert!(identity.stdout.is_empty());

    // the runner damaged into one that prints the same complete claim and then fails
    let original = dir.path().join("original-runner");
    fs::copy(runner.path(), &original).unwrap();
    fs::write(
        runner.path(),
        format!("#!/bin/sh\n'{}'\nexit 1\n", original.display()),
    )
    .unwrap();
    fs::set_permissions(runner.path(), fs::Permissions::from_mode(0o755)).unwrap();
    let damaged = Command::new(runner.path())
        .env(warpspec_host::EXIT_REQUEST_ENV, &request)
        .output()
        .unwrap();
    assert_eq!(damaged.status.code(), Some(1));
    assert_eq!(damaged.stdout, answered.stdout);
    assert!(runner.run(dir.path()).is_err());
    // the next build replaces the damaged runner
    let rebuilt = ring_runner(dir.path());
    assert_eq!(rebuilt.request(), runner.request());
    assert_eq!(rebuilt.run(dir.path()).unwrap(), good);
}

/// The request a runner for the ring would answer
fn ring_request(model: &str, package: &CompiledPackage) -> Request {
    let meta = &package.lir().unwrap().meta;
    Request {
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
            let request = ring_request(rustc::MODEL, &cpu);
            assert!(rustc::prepare(&cpu, &request).is_ok());
            // the run's identity is no name the runner's model has
            let identity = ready.claim_request(
                &ready
                    .bind_input(&snapshot.compiler_input(CPU).unwrap())
                    .unwrap(),
            )?;
            for name in [identity.model.as_str(), "Cut"] {
                assert!(
                    matches!(
                        rustc::prepare(&cpu, &ring_request(name, &cpu)),
                        Err(Refused::ModelName(n)) if n == name
                    ),
                    "{name}"
                );
            }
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
}
