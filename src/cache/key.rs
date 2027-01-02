use color_eyre::eyre::Result;
use sha2::{Digest, Sha256};
use std::path::Path;
use warpspec_gen::pipeline::{CompileOptions, CompilePlan, CompiledPackage};
use warpspec_interp::{CompilerInput, Options, PackedModel, SourceDeps};
use warpspec_syntax::ReadPolicy;

include!(concat!(env!("OUT_DIR"), "/code_build.rs"));

/// Build-time fingerprint of the compiler and runtime code used to key cache files
pub(crate) fn code_build() -> &'static str {
    CODE_BUILD
}

/// Everything a startup of one check reads, hashed: the spec, the cfg, every module they load,
/// every path that must stay absent for the same modules to load, and the options
pub(crate) struct Sources(Sha256);

/// What an entry is stored under: 64 lowercase hex digits, so equal keys have one spelling
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Key(String);

impl std::fmt::Display for Key {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}
impl Key {
    /// The key a cache file name gives, when it is one
    pub(crate) fn parse(name: &str) -> Option<Self> {
        let is_digit = |b| matches!(b, b'0'..=b'9' | b'a'..=b'f');
        (name.len() == 64 && name.bytes().all(is_digit)).then(|| Self(name.into()))
    }
    pub(crate) fn bytes(&self) -> &[u8] {
        self.0.as_bytes()
    }
}

fn field(hash: &mut Sha256, value: impl AsRef<[u8]>) {
    let bytes = value.as_ref();
    hash.update((bytes.len() as u64).to_le_bytes());
    hash.update(bytes);
}

/// Pure startup can share a source lookup across scheduling choices. Observed
/// values and registers are part of the compiler input key
fn feed_source_options(hash: &mut Sha256, opts: &Options) {
    let projected = Options {
        workers: 1,
        worker_choice: warpspec_interp::WorkerChoice::Automatic,
        ..opts.clone()
    };
    field(hash, format!("{projected:?}"));
}

impl Sources {
    /// The sources of `spec` that `deps` lists, read under `opts`
    pub(crate) fn of(spec: &Path, deps: &SourceDeps, opts: &Options) -> Self {
        let mut hash = Sha256::new();
        field(&mut hash, spec.as_os_str().as_encoded_bytes());
        field(&mut hash, &deps.root_bytes);
        field(&mut hash, &deps.cfg_bytes);
        field(&mut hash, (deps.files.len() as u64).to_le_bytes());
        for (path, bytes) in &deps.files {
            field(&mut hash, path.as_os_str().as_encoded_bytes());
            field(&mut hash, bytes);
        }
        field(&mut hash, (deps.absent_paths.len() as u64).to_le_bytes());
        for path in &deps.absent_paths {
            field(&mut hash, path.as_os_str().as_encoded_bytes());
        }
        feed_source_options(&mut hash, opts);
        Self(hash)
    }

    /// Pre-compile cache key computed from sources, startup inputs, options and compiler build
    pub(crate) fn input_key(&self, input: &CompilerInput<'_>, plan: CompilePlan) -> Result<Key> {
        let mut hash = self.0.clone();
        warpspec_gen::pipeline::types::feed_compiler_input(input, plan, &mut |bytes| {
            hash.update(bytes)
        });
        field(&mut hash, crate::runner::runtime::Tree::hash());
        field(&mut hash, warpspec_host::HOST_VERSION.to_le_bytes());
        field(&mut hash, warpspec_cranelift::wscode::FORMAT.to_le_bytes());
        field(&mut hash, warpspec_cranelift::target_id()?);
        Ok(finish(hash, CODE_BUILD))
    }
}

/// Lightweight pre-startup cache key hashed from already-read `spec` and `cfg` bytes and
/// normalized options without invoking `warpspec-syntax` or `warpspec-interp`
pub(crate) fn pre_startup_key_from_bytes(
    spec: &Path,
    spec_bytes: &[u8],
    cfg: &Path,
    cfg_bytes: &[u8],
    opts: &Options,
    flags: CompileOptions,
) -> Result<Key> {
    let mut hash = Sha256::new();
    field(&mut hash, b"warpspec-pre-startup-v1");
    field(&mut hash, spec.as_os_str().as_encoded_bytes());
    field(&mut hash, spec_bytes);
    field(&mut hash, cfg.as_os_str().as_encoded_bytes());
    field(&mut hash, cfg_bytes);
    feed_source_options(&mut hash, opts);
    let plan = crate::dispatch::Engine::Jit
        .compilation(flags)
        .cache_projection();
    field(&mut hash, format!("{plan:?}"));
    field(&mut hash, crate::runner::runtime::Tree::hash());
    field(&mut hash, warpspec_host::HOST_VERSION.to_le_bytes());
    field(&mut hash, warpspec_cranelift::wscode::FORMAT.to_le_bytes());
    field(
        &mut hash,
        warpspec_trace::GENERATOR_CONTRACT_HASH.to_le_bytes(),
    );
    field(&mut hash, warpspec_cranelift::target_id()?);
    Ok(finish(hash, CODE_BUILD))
}

/// Lightweight pre-startup cache key hashed from `spec` and `cfg` files on disk and normalized
/// options without invoking `warpspec-syntax` or `warpspec-interp`
pub(crate) fn pre_startup_key(
    spec: &Path,
    cfg: &Path,
    opts: &Options,
    flags: CompileOptions,
) -> Result<Key> {
    let spec_bytes = ReadPolicy::RereadableOnly.read(spec)?;
    let cfg_bytes = ReadPolicy::RereadableOnly.read(cfg)?;
    pre_startup_key_from_bytes(spec, &spec_bytes, cfg, &cfg_bytes, opts, flags)
}

/// Binds a pre-compile cache key to `package` so cached rustc runners stay cryptographically
/// bound to the compiled package even if sources on disk change between startup and key read
pub(crate) fn package_key(code_key: &Key, package: &CompiledPackage) -> Key {
    let mut hash = Sha256::new();
    field(&mut hash, code_key.bytes());
    field(
        &mut hash,
        format!(
            "{:?}",
            (
                package.request(),
                package.plan(),
                package.layout(),
                package.artifact_id(),
                package.run_constants(),
            )
        ),
    );
    finish(hash, CODE_BUILD)
}

fn finish(mut hash: Sha256, compiler: &str) -> Key {
    field(&mut hash, compiler);
    Key(format!("{:x}", hash.finalize()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use warpspec_gen::pipeline::{self, CompileRequest, CompileTarget};
    use warpspec_interp::{EffectGrant, RunConfig, StartupOutcome, Stop, startup};

    /// The sources a startup of `spec` and `cfg` loads
    fn sources(spec: &Path, cfg: &Path) -> Result<Sources, Stop> {
        let options = Options::default();
        let config = RunConfig::recorded(options.clone(), Default::default());
        startup(spec, cfg, config, |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("expected search");
            };
            Ok(Sources::of(spec, ready.source_deps(), &options))
        })
    }

    #[test]
    fn same_inputs_require_the_same_compiler() {
        let inputs = Sha256::new_with_prefix(b"same verified model");
        let key = finish(inputs.clone(), CODE_BUILD);
        assert_eq!(key.bytes(), finish(inputs.clone(), CODE_BUILD).bytes());
        assert_ne!(key.bytes(), finish(inputs, "different compiler").bytes());
    }

    #[test]
    fn a_bundled_import_keeps_transitive_instances_in_the_key() {
        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join("M.tla");
        let cfg = dir.path().join("M.cfg");
        let local = dir.path().join("PJ.tla");
        fs::write(
            &spec,
            "---- MODULE M ----\nEXTENDS SequencesExt\nI == INSTANCE PK\nVARIABLE x\nInit == x = I!R\nNext == x' = x\n====\n",
        )
        .unwrap();
        fs::write(
            dir.path().join("PK.tla"),
            "---- MODULE PK ----\nK == INSTANCE PJ\nR == K!R\n====\n",
        )
        .unwrap();
        fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
        assert!(sources(&spec, &cfg).is_err());
        let key = |n| {
            fs::write(
                &local,
                format!("---- MODULE PJ ----\nEXTENDS Functions, FiniteSetsExt\nR == {n}\n====\n"),
            )
            .unwrap();
            finish(sources(&spec, &cfg).unwrap().0, CODE_BUILD).to_string()
        };
        assert_ne!(key(0), key(1));
    }

    #[test]
    fn package_key_changes_when_compiled_package_differs() {
        let code_a = finish(Sha256::new_with_prefix(b"code-a"), CODE_BUILD);
        let code_b = finish(Sha256::new_with_prefix(b"code-b"), CODE_BUILD);
        let keys_for = |body: &str| {
            let dir = tempfile::tempdir().unwrap();
            let tla = dir.path().join("M.tla");
            let cfg = dir.path().join("M.cfg");
            fs::write(&tla, body).unwrap();
            fs::write(&cfg, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();
            let effects = crate::dispatch::CheckEffects::new().unwrap();
            let result = startup(
                &tla,
                &cfg,
                RunConfig {
                    grant: effects.grant(),
                    limits: Default::default(),
                    options: Options::default(),
                },
                |outcome| {
                    let StartupOutcome::Ready(ready) = outcome else {
                        panic!("expected search");
                    };
                    let snap = ready.snapshot().unwrap().clone();
                    let input = snap
                        .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                            EffectGrant::Denied,
                        )))
                        .unwrap();
                    let package = pipeline::compile(&input, CompileOptions::default()).unwrap();
                    Ok((
                        package_key(&code_a, &package),
                        package_key(&code_a, &package),
                        package_key(&code_b, &package),
                    ))
                },
            );
            result.unwrap()
        };

        let (first_a1, first_a2, first_b) = keys_for(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n",
        );
        let (second_a, _, _) = keys_for(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = 0\nNext == x < 2 /\\ x' = x + 1 /\\ y' = y\n====\n",
        );

        assert_eq!(first_a1.bytes(), first_a2.bytes());
        assert_ne!(
            first_a1.bytes(),
            second_a.bytes(),
            "distinct compiled packages must not share a runner key even with the same pre-compile key"
        );
        assert_ne!(
            first_a1.bytes(),
            first_b.bytes(),
            "distinct pre-compile keys must not share a runner key"
        );
    }

    #[cfg(unix)]
    #[test]
    fn a_read_apart_from_startup_declines_a_file_that_is_not_regular() {
        let dir = tempfile::tempdir().unwrap();
        let tla = dir.path().join("M.tla");
        let cfg = dir.path().join("M.cfg");
        fs::write(
            &tla,
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        )
        .unwrap();
        fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();

        let key =
            |cfg: &Path| pre_startup_key(&tla, cfg, &Options::default(), CompileOptions::default());
        assert!(key(&cfg).is_ok());
        assert!(key(Path::new("/dev/stdin")).is_err());
        assert!(key(Path::new("/dev/null")).is_err());
    }

    #[test]
    fn input_key_isolates_expansion_and_observable_worker_counts() {
        let keys_for = |body: &str, requests: &[(u32, bool)]| {
            let dir = tempfile::tempdir().unwrap();
            let tla = dir.path().join("M.tla");
            let cfg = dir.path().join("M.cfg");
            fs::write(&tla, body).unwrap();
            fs::write(&cfg, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();
            // hold the source digest fixed so it cannot hide a missing compiler field
            let sources = sources(&tla, &cfg).unwrap();
            requests
                .iter()
                .map(|&(workers, continue_search)| {
                    let options = Options {
                        workers,
                        continue_search,
                        worker_choice: warpspec_interp::WorkerChoice::Requested,
                        ..Options::default()
                    };
                    let effects = crate::dispatch::CheckEffects::new().unwrap();
                    startup(
                        &tla,
                        &cfg,
                        RunConfig {
                            grant: effects.grant(),
                            limits: Default::default(),
                            options,
                        },
                        |outcome| {
                            let StartupOutcome::Ready(ready) = outcome else {
                                panic!("expected search");
                            };
                            let snap = ready.snapshot().unwrap().clone();
                            let input = snap
                                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                                    EffectGrant::Denied,
                                )))
                                .unwrap();
                            let buffered =
                                sources.input_key(&input, CompilePlan::default()).unwrap();
                            let streaming = sources
                                .input_key(
                                    &input,
                                    CompilePlan {
                                        successor_sink: pipeline::SuccessorSink::Streaming,
                                        ..Default::default()
                                    },
                                )
                                .unwrap();
                            assert_ne!(buffered.bytes(), streaming.bytes());
                            Ok(buffered)
                        },
                    )
                    .unwrap()
                })
                .collect::<Vec<_>>()
        };

        let plain = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n";
        for first in [false, true] {
            let keys = keys_for(plain, &[(1, first), (1, !first), (16, first), (8, !first)]);
            assert_ne!(keys[0].bytes(), keys[1].bytes());
            assert_eq!(keys[0].bytes(), keys[2].bytes());
            assert_eq!(keys[1].bytes(), keys[3].bytes());
        }
        let plain_keys = keys_for(plain, &[(1, false), (8, false), (16, false)]);
        assert_eq!(
            plain_keys[0].bytes(),
            plain_keys[1].bytes(),
            "specs whose startup does not observe worker count must share pre-compile cache keys"
        );
        assert_eq!(
            plain_keys[0].bytes(),
            plain_keys[2].bytes(),
            "multi-digit worker counts must normalize identically to single-digit counts"
        );

        let reads_worker = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nASSUME TLCSet(1, TLCGet(\"config\").worker)\nInit == x = TLCGet(1)\nNext == x' = x\n====\n";
        let worker_keys = keys_for(reads_worker, &[(1, false), (8, false)]);
        assert_ne!(
            worker_keys[0].bytes(),
            worker_keys[1].bytes(),
            "specs that observe TLCGet(\"config\").worker at startup must keep distinct cache keys"
        );
    }

    #[test]
    fn input_key_isolates_search_run_constants() {
        let dir = tempfile::tempdir().unwrap();
        let tla = dir.path().join("M.tla");
        let cfg = dir.path().join("M.cfg");
        let key_with = |body: &str, options: Options, walk: Option<warpspec_interp::WalkPlan>| {
            fs::write(&tla, body).unwrap();
            fs::write(&cfg, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();
            // Hold the source digest fixed so only `feed_compiler_input` can distinguish keys.
            let fixed_sources = sources(&tla, &cfg).unwrap();
            let effects = crate::dispatch::CheckEffects::new().unwrap();
            let run_cfg = RunConfig {
                grant: effects.grant(),
                limits: Default::default(),
                options,
            };
            let take = |outcome: StartupOutcome<'_, _>| {
                let StartupOutcome::Ready(ready) = outcome else {
                    panic!("expected search");
                };
                let snap = ready.snapshot().unwrap().clone();
                let input = snap
                    .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                        EffectGrant::Denied,
                    )))
                    .unwrap();
                fixed_sources
                    .input_key(&input, CompilePlan::default())
                    .map_err(|e| Stop::Fault(e.to_string()))
            };
            match walk {
                Some(wp) => warpspec_interp::startup_walk(&tla, &cfg, run_cfg, wp, take).unwrap(),
                None => startup(&tla, &cfg, run_cfg, take).unwrap(),
            }
        };

        // 1. Different -D values change the key when the spec reads TLCGet("-D...") in search.
        let reads_jvm = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit == x = TLCGet(\"-Dmy.key\")\nNext == x' = x\n====\n";
        let mut opt_a = Options::default();
        opt_a.jvm.set("my.key", "alpha");
        let mut opt_b = Options::default();
        opt_b.jvm.set("my.key", "beta");
        let mut opt_unrelated = Options::default();
        opt_unrelated.jvm.set("my.key", "alpha");
        opt_unrelated.jvm.set("other.key", "ignored");
        let k_a = key_with(reads_jvm, opt_a, None);
        let k_b = key_with(reads_jvm, opt_b, None);
        let k_unrel = key_with(reads_jvm, opt_unrelated, None);
        assert_ne!(k_a.bytes(), k_b.bytes(), "-D value must key compiled model");
        assert_eq!(
            k_a.bytes(),
            k_unrel.bytes(),
            "unrelated -D properties must not invalidate the input key"
        );

        // 2. Worker count changes the key when Init reads TLCGet("config").worker.
        let reads_worker = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit == x = TLCGet(\"config\").worker\nNext == x' = x\n====\n";
        let k_w1 = key_with(
            reads_worker,
            Options {
                workers: 1,
                worker_choice: warpspec_interp::WorkerChoice::Requested,
                ..Options::default()
            },
            None,
        );
        let k_w4 = key_with(
            reads_worker,
            Options {
                workers: 4,
                worker_choice: warpspec_interp::WorkerChoice::Requested,
                ..Options::default()
            },
            None,
        );
        assert_ne!(
            k_w1.bytes(),
            k_w4.bytes(),
            "search-level TLCGet(\"config\").worker must key compiled model"
        );
        let plain = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n";
        let k_plain_w1 = key_with(
            plain,
            Options {
                workers: 1,
                worker_choice: warpspec_interp::WorkerChoice::Requested,
                ..Options::default()
            },
            None,
        );
        let k_plain_w4 = key_with(
            plain,
            Options {
                workers: 4,
                worker_choice: warpspec_interp::WorkerChoice::Requested,
                ..Options::default()
            },
            None,
        );
        assert_eq!(
            k_plain_w1.bytes(),
            k_plain_w4.bytes(),
            "plain spec without TLCGet(\"config\") must keep sharing cache across worker counts"
        );

        // 3. Mode (plain vs --simulate) and --seed change the key for TLCGet("config").
        let reads_mode = "---- MODULE M ----\nEXTENDS TLC, Sequences\nVARIABLE x\nRead(k) == TLCGet(k).mode\nInit == x = Read(\"con\" \\o \"fig\")\nNext == x' = x\n====\n";
        let k_bfs = key_with(reads_mode, Options::default(), None);
        let sim_plan = |kind: warpspec_interp::WalkKind, seed: u64, depth: u64, traces: u64| {
            warpspec_interp::WalkPlan {
                kind,
                configured_traces: traces as i64,
                aril: 0,
                options: warpspec_interp::SimOptions {
                    traces,
                    depth,
                    seed,
                    startup_seed: seed,
                    replay: None,
                    refuse_draws: false,
                    file: None,
                    workers: 1,
                    per_worker: Some(traces),
                },
            }
        };
        let k_sim = key_with(
            reads_mode,
            Options {
                simulate_mode: true,
                seed: Some(7),
                ..Options::default()
            },
            Some(sim_plan(warpspec_interp::WalkKind::Simulate, 7, 10, 2)),
        );
        let k_gen = key_with(
            reads_mode,
            Options {
                simulate_mode: true,
                seed: Some(7),
                ..Options::default()
            },
            Some(sim_plan(warpspec_interp::WalkKind::Generate, 7, 10, 2)),
        );
        assert_ne!(k_bfs.bytes(), k_sim.bytes(), "BFS vs simulate must differ");
        assert_ne!(
            k_sim.bytes(),
            k_gen.bytes(),
            "simulate vs generate must differ"
        );

        let reads_seed = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit == x = TLCGet(\"config\").seed\nNext == x' = x\n====\n";
        let k_s1 = key_with(
            reads_seed,
            Options {
                seed: Some(11),
                ..Options::default()
            },
            None,
        );
        let k_s2 = key_with(
            reads_seed,
            Options {
                seed: Some(22),
                ..Options::default()
            },
            None,
        );
        assert_ne!(k_s1.bytes(), k_s2.bytes(), "--seed must key compiled model");
    }

    #[test]
    fn warm_startup_meta_rejects_mismatched_run_constants() {
        use crate::cache::{StoredRunConstant, WarmStartupMeta};
        use warpspec_gen::pipeline::types::{
            ConfigField, RunConstant, RunConstantOutcome, RunConstantValue,
        };

        let meta = |entries: Vec<(RunConstant, RunConstantOutcome)>| WarmStartupMeta {
            code_key: "0".repeat(64),
            name: "M".into(),
            modules: Vec::new(),
            absent_shadows: Vec::new(),
            message_modules: Vec::new(),
            constant_invariants: Vec::new(),
            state_properties: Vec::new(),
            temporal: None,
            notes: Vec::new(),
            under_symmetry: None,
            bounded_by_slots: false,
            deadlock: true,
            liveness: false,
            walk_actions: None,
            init_generated: 1,
            run_constants: entries.iter().map(StoredRunConstant::from_entry).collect(),
        };

        let worker_meta = meta(vec![(
            RunConstant::ConfigField(ConfigField::Worker),
            RunConstantOutcome::Value(RunConstantValue::Int(1)),
        )]);
        let w1 = Options {
            workers: 1,
            worker_choice: warpspec_interp::WorkerChoice::Requested,
            ..Options::default()
        };
        let w4 = Options {
            workers: 4,
            worker_choice: warpspec_interp::WorkerChoice::Requested,
            ..Options::default()
        };
        assert!(worker_meta.run_constants_match(&w1, None));
        assert!(!worker_meta.run_constants_match(&w4, None));

        let jvm_meta = meta(vec![(
            RunConstant::JvmProperty("-Dmy.prop".into()),
            RunConstantOutcome::Value(RunConstantValue::Str("one".into())),
        )]);
        let mut p1 = Options::default();
        p1.jvm.set("my.prop", "one");
        let mut p2 = Options::default();
        p2.jvm.set("my.prop", "two");
        assert!(jvm_meta.run_constants_match(&p1, None));
        assert!(!jvm_meta.run_constants_match(&p2, None));

        let mode_meta = meta(vec![(
            RunConstant::ConfigField(ConfigField::Mode),
            RunConstantOutcome::Value(RunConstantValue::Str("simulate".into())),
        )]);
        let sim_opts = Options {
            simulate_mode: true,
            ..Options::default()
        };
        let mk_wp = |kind| warpspec_interp::WalkPlan {
            kind,
            configured_traces: 3,
            aril: 0,
            options: warpspec_interp::SimOptions {
                traces: 3,
                depth: 5,
                seed: 1,
                startup_seed: 1,
                replay: None,
                refuse_draws: false,
                file: None,
                workers: 1,
                per_worker: Some(3),
            },
        };
        let sim_wp = mk_wp(warpspec_interp::WalkKind::Simulate);
        let gen_wp = mk_wp(warpspec_interp::WalkKind::Generate);
        assert!(mode_meta.run_constants_match(&sim_opts, Some(&sim_wp)));
        assert!(!mode_meta.run_constants_match(&sim_opts, Some(&gen_wp)));
        assert!(!mode_meta.run_constants_match(&Options::default(), None));

        let seed_meta = meta(vec![(
            RunConstant::ConfigField(ConfigField::Seed),
            RunConstantOutcome::Value(RunConstantValue::Str("42".into())),
        )]);
        let s42 = Options {
            seed: Some(42),
            ..Options::default()
        };
        let s99 = Options {
            seed: Some(99),
            ..Options::default()
        };
        assert!(seed_meta.run_constants_match(&s42, None));
        assert!(!seed_meta.run_constants_match(&s99, None));
    }
}
