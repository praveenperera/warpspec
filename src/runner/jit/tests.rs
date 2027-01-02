use super::*;
use warpspec_cranelift::Arena;
use warpspec_intern::{Handle, Unanswered, gm};
use warpspec_lir::CheckCoverage;
use warpspec_lir::ir::Intern;
use warpspec_lir::verify;
use warpspec_trace::layout::{Lay, Map, Pos, Ty, Var};

unsafe extern "C" fn count(user: *mut c_void) {
    // the test passes a live, exclusively borrowed callback count
    unsafe { *user.cast::<usize>() += 1 };
}

unsafe extern "C" fn item<T>(user: *mut c_void, _: T) {
    // every visitor callback shares the same count
    unsafe { count(user) };
}

#[test]
fn invalid_handles_reject_the_whole_jit_trace_value() {
    let leaf = |word, off| Lay::Leaf {
        at: Pos {
            word,
            off,
            width: 32,
        },
        ty: Ty::Handle,
    };
    let layout = Layout::new(
        2,
        vec![
            Var {
                name: "scalar".into(),
                lay: leaf(0, 0),
            },
            Var {
                name: "record".into(),
                lay: Lay::Map(Map::Rec(vec![
                    (
                        "a".into(),
                        Lay::Map(Map::Seq(vec![leaf(0, 32), leaf(1, 0)])),
                    ),
                    ("b".into(), leaf(1, 32)),
                ])),
            },
        ],
        vec!["Next".into(); 2],
        vec![],
    )
    .unwrap();
    let mut module = warpspec_gen::fixtures::width(2).into_module();
    module.intern = Some(Intern::default());
    module.meta.layout = Some(warpspec_lir::ir::LayoutId::for_model(
        &layout,
        module.intern.as_ref(),
    ));
    let module = verify(module).unwrap();
    let meta = ModelMeta::new("handles", &module, None);
    let model = JitModel::compile(&module, &meta, layout, None).unwrap();
    let ctx = std::ptr::from_ref(&model).cast_mut().cast();
    let visitor = ValueVisitor {
        int: item,
        boolean: item,
        string: item,
        model_value: item,
        open: item,
        field: item,
        close: count,
    };
    let decode = |state: [u64; 2], i| {
        let mut calls = 0usize;
        // the model, state and visitor live through the synchronous decode
        let status = unsafe {
            decode_var(
                ctx,
                state.as_ptr(),
                i,
                &visitor,
                std::ptr::from_mut(&mut calls).cast(),
            )
        };
        (status, calls)
    };
    let a = model.arena().unwrap();
    let good = u64::from(a.get().intern_bool(true).unwrap().raw());
    let pair = good | (good << 32);
    assert_eq!(decode([pair, pair], 1), (0, 9));
    for raw in [gm::FAILED, gm::FAILED - 1] {
        let bad = u64::from(raw) | (good << 32);
        assert_eq!(decode([pair, bad], 1), (1, 0));
        assert_eq!(decode([bad, pair], 0), (1, 0));
    }
    assert_eq!(
        a.unanswered(),
        Some(&Unanswered::InvalidHandle(Handle::FAILED))
    );
}

#[test]
fn invalid_handles_leave_jit_pruned_operations_unchanged() {
    for raw in [gm::FAILED, gm::FAILED - 1] {
        let a = Arena::new(&Intern::default());
        let mut out = vec![VisitOp::Open(KIND_SEQ)];
        assert!(JitArena(&a).visit(raw, &mut out).is_err());
        assert_eq!(out, [VisitOp::Open(KIND_SEQ)]);
        assert_eq!(
            a.unanswered(),
            Some(&Unanswered::InvalidHandle(Handle::from_raw(raw)))
        );
    }
}

struct SpecOutcome {
    traced_before: bool,
    traced_after: bool,
    pruned_after: bool,
    arena_unanswered: Option<String>,
    claim: warpspec_abi::wire::claim::ExitClaim,
    report: Result<warpspec_interp::Report, warpspec_interp::Stop>,
}

fn run_spec(
    name: &str,
    tla: &str,
    cfg: &str,
    options: warpspec_interp::Options,
    compile_opts: warpspec_gen::pipeline::CompileOptions,
    warm_wscode: bool,
) -> SpecOutcome {
    run_spec_with_storage(
        name,
        tla,
        cfg,
        options,
        compile_opts,
        warm_wscode,
        Default::default(),
    )
}

fn run_spec_with_storage(
    name: &str,
    tla: &str,
    cfg: &str,
    options: warpspec_interp::Options,
    compile_opts: warpspec_gen::pipeline::CompileOptions,
    warm_wscode: bool,
    storage: warpspec_host::Storage,
) -> SpecOutcome {
    use warpspec_cranelift::{LiveImage, ModelImage, wscode::Artifact};
    use warpspec_gen::pipeline::{self, CompileRequest, CompileTarget, EffectGrant};
    use warpspec_interp::{
        CompiledRegisters, CompiledSeenStates, RunConfig, StartupOutcome, startup,
    };

    let dir = tempfile::tempdir().unwrap();
    let tla_path = dir.path().join(format!("{name}.tla"));
    let cfg_path = dir.path().join(format!("{name}.cfg"));
    std::fs::write(&tla_path, tla).unwrap();
    std::fs::write(&cfg_path, cfg).unwrap();

    startup(
        &tla_path,
        &cfg_path,
        RunConfig::recorded(options, Default::default()),
        |out| {
            let StartupOutcome::Ready(ready) = out else {
                panic!("expected search for {name}");
            };
            let snap = ready.snapshot().unwrap().clone();
            let input = snap
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Denied,
                )))
                .unwrap();
            let mut package = pipeline::compile(&input, compile_opts).unwrap();
            let bound = ready.bind_input(&input).unwrap();
            let request = ready.packed_request(&bound, &package).unwrap();

            let decoded = warm_wscode.then(|| {
                let m = package.lir().unwrap();
                let artifact = Artifact {
                    model: ModelImage::compile(m, m.meta.runtime).unwrap(),
                    live: LiveImage::compile(m).unwrap(),
                };
                let bytes = artifact.encode(b"test-key").unwrap();
                // SAFETY: bytes were encoded from this build's freshly compiled image
                let image = unsafe { Artifact::decode(&bytes, b"test-key") }.unwrap();
                assert!(image.matches_module(m));
                image
            });
            let run = JitRun::with_image(&package, &request, || decoded).unwrap();
            let traced_before = run.model.traced.get().is_some();
            let mut exit = run.search_with(&storage).unwrap();
            let traced_after = run.model.traced.get().is_some();
            let pruned_after = run.model.pruned.get().is_some();
            let arena_unanswered = run
                .model
                .arena()
                .and_then(|a| a.unanswered())
                .map(ToString::to_string);
            if !matches!(
                exit.claim().outcome(),
                warpspec_abi::wire::claim::SearchExit::Stopped(_)
            ) {
                package
                    .install_arena(exit.take_arena().as_deref())
                    .expect("install run arena");
            }
            let (claim, _, _) = exit.into_parts();

            let report = ready
                .bind_packed_claim(
                    &bound,
                    &package,
                    claim.clone(),
                    CompiledRegisters::Unused(ready.prove_unused().unwrap()),
                    CompiledSeenStates::Unused(ready.prove_unused().unwrap()),
                    Default::default(),
                )
                .and_then(|bound| ready.accept_claim(bound))
                .and_then(|(searched, verified)| searched.finish(verified))
                .map(|final_report| final_report.report);

            Ok(SpecOutcome {
                traced_before,
                traced_after,
                pruned_after,
                arena_unanswered,
                claim,
                report,
            })
        },
    )
    .unwrap()
}

#[test]
fn passing_jit_check_never_compiles_traced_model() {
    let tla = "\
---- MODULE Ring ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 10
Inv == x < 10
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for warm in [false, true] {
        let out = run_spec(
            "Ring",
            tla,
            cfg,
            Default::default(),
            Default::default(),
            warm,
        );
        assert!(!out.traced_before, "warm={warm}");
        assert!(
            !out.traced_after,
            "warm={warm}: passing check compiled TracedModel"
        );
        assert!(
            !out.pruned_after,
            "warm={warm}: passing check built pruned decoder"
        );
        let report = out.report.expect("passing report");
        assert_eq!(report.verdict, warpspec_interp::Verdict::Passed);
        assert_eq!(report.stats.distinct, 10);
        assert_eq!(report.stats.generated, 11);
    }
}

#[test]
fn failing_jit_checks_lazily_compile_traced_model_and_match_tlc() {
    use warpspec_abi::wire::claim::{EngineStop, SearchExit, Stop as ClaimStop};
    use warpspec_interp::Verdict;

    // multi-step invariant violation
    let inv = run_spec(
        "InvFail",
        "\
---- MODULE InvFail ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 10
Inv == x < 3
====
",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        Default::default(),
        Default::default(),
        false,
    );
    assert!(!inv.traced_before);
    assert!(inv.traced_after);
    let report = inv.report.expect("inv report");
    assert_eq!(
        report.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    let trace = report.trace.expect("inv trace");
    let states = trace.json["trace"].as_array().unwrap();
    assert_eq!(states.len(), 4);
    assert_eq!(states[3]["vars"]["x"], 3);

    // multi-step deadlock
    let dl = run_spec(
        "Deadlock",
        "\
---- MODULE Deadlock ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\\ x' = x + 1
====
",
        "INIT Init\nNEXT Next\n",
        Default::default(),
        Default::default(),
        false,
    );
    assert!(!dl.traced_before);
    assert!(dl.traced_after);
    let report = dl.report.expect("deadlock report");
    assert_eq!(report.verdict, Verdict::Deadlock);
    let trace = report.trace.expect("deadlock trace");
    let states = trace.json["trace"].as_array().unwrap();
    assert_eq!(states.len(), 4);
    assert_eq!(states[3]["vars"]["x"], 3);

    // encoding overflow
    let ovf = run_spec(
        "Overflow",
        "\
---- MODULE Overflow ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
====
",
        "INIT Init\nNEXT Next\n",
        Default::default(),
        warpspec_gen::pipeline::CompileOptions {
            int_bits: Some(4),
            no_auto_widen: true,
            ..Default::default()
        },
        false,
    );
    assert!(!ovf.traced_before);
    // the single overflowing row is the first ordered walk and is handled by `interpret_ordered`
    // without compiling `TracedModel`
    assert!(!ovf.traced_after);
    assert!(
        matches!(
            ovf.claim.outcome(),
            SearchExit::Stopped(EngineStop {
                reason: ClaimStop::Encoding { .. },
                ..
            })
        ),
        "unexpected overflow outcome: {:?}",
        ovf.claim.outcome()
    );

    // pruned check failure (CONSTRAINT prunes a state that fails INVARIANT)
    let pruned = run_spec(
        "PrunedFail",
        "\
---- MODULE PrunedFail ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Keep == x < 3
Inv == x < 3
====
",
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv\n",
        Default::default(),
        Default::default(),
        false,
    );
    assert!(!pruned.traced_before);
    assert!(pruned.traced_after);
    let report = pruned.report.expect("pruned report");
    assert_eq!(
        report.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    let trace = report.trace.expect("pruned trace");
    let states = trace.json["trace"].as_array().unwrap();
    assert_eq!(states.len(), 4);
    assert_eq!(states[3]["vars"]["x"], 3);
    assert_eq!(states[3]["pruned"], true);

    // --continue mode
    let cont_opts = warpspec_interp::Options {
        continue_search: true,
        ..Default::default()
    };
    let cont = run_spec(
        "ContinueFail",
        "\
---- MODULE ContinueFail ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 5
Inv == x < 2
====
",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        cont_opts,
        Default::default(),
        false,
    );
    assert!(!cont.traced_before);
    assert!(cont.traced_after);
    let report = cont.report.expect("continue report");
    assert_eq!(report.stats.distinct, 5);
    assert_eq!(report.stats.generated, 6);
    let Verdict::Continued(failures) = &report.verdict else {
        panic!("expected Continued verdict, got {:?}", report.verdict);
    };
    assert_eq!(failures.len(), 1);
    let trace = failures[0].trace.as_ref().expect("continue trace");
    let states = trace.json["trace"].as_array().unwrap();
    assert_eq!(states.len(), 3);
    assert_eq!(states[2]["vars"]["x"], 2);

    // liveness lasso
    let live = run_spec(
        "Lasso",
        "\
---- MODULE Lasso ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Live == <>(x = 5)
Spec == Init /\\ [][Next]_x
====
",
        "SPECIFICATION Spec\nPROPERTY Live\n",
        Default::default(),
        Default::default(),
        false,
    );
    assert!(!live.traced_before);
    assert!(live.traced_after);
    let report = live.report.expect("liveness report");
    assert!(
        matches!(
            &report.verdict,
            Verdict::LivenessViolated { properties, lasso }
                if properties == "Live" && lasso.cycle > 0
        ),
        "unexpected liveness verdict: {:?}",
        report.verdict
    );
}

#[test]
fn row_zero_arena_violation_stops_before_later_unanswerable_branch() {
    use warpspec_interp::Verdict;

    let out = run_spec(
        "ArenaBranchOrder",
        "\
---- MODULE ArenaBranchOrder ----
EXTENDS Naturals
VARIABLES s, x
Init == s = 0..21 /\\ x = {}
BranchA == x' = {{1}} /\\ s' = s
BranchB == x' = SUBSET s /\\ s' = s
BranchC == s' = \"other\" /\\ x' = {}
Next == BranchA \\/ BranchB \\/ BranchC
Inv == x # {{1}}
====
",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        Default::default(),
        Default::default(),
        false,
    );
    assert_eq!(out.arena_unanswered, None);
    assert!(out.traced_after);
    let report = out
        .report
        .expect("invariant violation must not be lost to later arena branch");
    assert_eq!(
        report.verdict,
        Verdict::Violated {
            invariant: "Inv".into()
        }
    );
    let trace = report.trace.expect("violation trace");
    let states = trace.json["trace"].as_array().unwrap();
    assert_eq!(states.len(), 2);
}

#[test]
fn deeply_nested_conjuncts_lazily_compile_traced_on_worker_threads() {
    use std::num::{NonZeroU32, NonZeroU64, NonZeroUsize};
    use warpspec_abi::wire::claim::{Search, SearchExit, WalkEnd, WalkRequest};
    use warpspec_gen::pipeline::{self, CompileRequest, CompileTarget, EffectGrant};
    use warpspec_interp::{RunConfig, StartupOutcome, Verdict, startup};

    let guard: String = (1..=1500)
        .map(|k| format!("        /\\ (x * {k} + y) % {} # {}\n", k + 7, k + 5))
        .collect();
    let tla = format!(
        "---- MODULE DeepWorker ----\nEXTENDS Naturals\nVARIABLES x, y\n\
         Init == x \\in 0..2 /\\ y = 0\nNext ==\n{guard}        \
         /\\ x' = (x + 1) % 3\n        /\\ y' = (y + x) % 5\n\
         Small == x + y < 3\n====\n"
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Small\n";

    // multi-worker --continue dispatches ordered_builds onto 2 MiB search-N pool threads
    let cont_opts = warpspec_interp::Options {
        continue_search: true,
        workers: 4,
        ..Default::default()
    };
    let storage = warpspec_host::Storage {
        workers: NonZeroUsize::new(4),
        ..Default::default()
    };
    let cont = run_spec_with_storage(
        "DeepWorker",
        &tla,
        cfg,
        cont_opts,
        Default::default(),
        false,
        storage.clone(),
    );
    assert!(!cont.traced_before);
    assert!(cont.traced_after);
    let report = cont.report.expect("deep multi-worker continue report");
    assert!(
        matches!(&report.verdict, Verdict::Continued(failures) if !failures.is_empty()),
        "expected Continued violation, got {:?}",
        report.verdict
    );

    // multi-worker --simulate triggers ordered_builds directly from worker threads
    let dir = tempfile::tempdir().unwrap();
    let tla_path = dir.path().join("DeepWorker.tla");
    let cfg_path = dir.path().join("DeepWorker.cfg");
    std::fs::write(&tla_path, &tla).unwrap();
    std::fs::write(&cfg_path, cfg).unwrap();
    startup(
        &tla_path,
        &cfg_path,
        RunConfig::recorded(Default::default(), Default::default()),
        |out| {
            let StartupOutcome::Ready(ready) = out else {
                panic!("expected ready startup");
            };
            let snap = ready.snapshot().unwrap().clone();
            let input = snap
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Denied,
                )))
                .unwrap();
            let package = pipeline::compile(&input, Default::default()).unwrap();
            let bound = ready.bind_input(&input).unwrap();
            let mut request = ready.packed_request(&bound, &package).unwrap();
            request.search = Search::Simulate(WalkRequest {
                seed: 1,
                depth: NonZeroU64::new(10).unwrap(),
                workers: NonZeroU32::new(4).unwrap(),
                requested: NonZeroU64::new(16).unwrap(),
                selected_walk: None,
                actions: 1,
                refuse_draws: false,
                keep_behaviors: false,
            });
            let run = JitRun::new(&package, &request).unwrap();
            assert!(run.model.traced.get().is_none());
            let (claim, _, _) = run.search_with(&storage).unwrap().into_parts();
            assert!(run.model.traced.get().is_some());
            assert!(
                matches!(
                    claim.outcome(),
                    SearchExit::Simulate(sim) if matches!(sim.end, WalkEnd::Failure { .. })
                ),
                "unexpected simulate outcome: {:?}",
                claim.outcome()
            );
            Ok(())
        },
    )
    .unwrap();
}

/// The time moves from the search to the build, so it may not exceed what passed
#[test]
fn compile_time_counts_once_for_workers_that_wait_or_nest() {
    let took = Duration::from_millis(50);
    let on_demand = OnDemand::default();
    let compiled = OnceLock::new();
    let began = Instant::now();
    std::thread::scope(|scope| {
        for _ in 0..8 {
            scope.spawn(|| {
                on_demand.time(|| {
                    compiled.get_or_init(|| on_demand.time(|| std::thread::sleep(took)));
                });
            });
        }
    });
    let passed = began.elapsed();
    let first = on_demand.total();
    assert!(took <= first && first <= passed, "{first:?} of {passed:?}");

    on_demand.time(|| std::thread::sleep(took));
    let both = on_demand.total();
    assert!(first + took <= both && both <= began.elapsed(), "{both:?}");
}

#[test]
fn lazy_traced_compile_error_never_panics_or_passes_silently() {
    use warpspec_lir::build::{ModuleBuilder, StagedVal as V};
    use warpspec_lir::ir::{Int, Pass, Ty as IrTy};

    // build a verified module with entry points but no slot functions, so
    // `TracedModel::compile_with` returns `Err` when triggered lazily
    let mut builder = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    builder.set_init(1, vec![0], 1);
    let word = IrTy::Int(Int::U64);
    let count_ty = IrTy::Int(Int::U32);
    let state_ty = IrTy::Array(Box::new(word.clone()), 1);
    builder
        .func("successors", count_ty.clone(), true, |f| {
            let s = f.param("s", state_ty.clone(), Pass::Ref)?;
            let mut b = f.body();
            let x = s.get().index(V::u64(0))?;
            b.sink_generated()?;
            b.sink_emit(V::array(word.clone(), vec![x])?)?;
            b.ret(V::u32(1))
        })
        .unwrap();
    builder
        .func("invariants_hold", count_ty, false, |f| {
            let _s = f.param("s", state_ty.clone(), Pass::Ref)?;
            f.body().ret(V::u32(0))
        })
        .unwrap();
    builder
        .func("fingerprint", word, false, |f| {
            let s = f.param("s", state_ty, Pass::Ref)?;
            f.body()
                .ret(s.get().index(V::u64(0))?.wrapping_add(V::u64(1))?)
        })
        .unwrap();
    let module = verify(builder.finish().unwrap()).unwrap();
    assert!(module.shape().is_none());

    let layout = Layout::new(
        1,
        vec![Var {
            name: "x".into(),
            lay: Lay::Leaf {
                at: Pos {
                    word: 0,
                    off: 0,
                    width: 1,
                },
                ty: Ty::Bool,
            },
        }],
        vec!["Next".into()],
        vec![],
    )
    .unwrap();
    let meta = ModelMeta::new("no_slots", &module, None);
    let model = JitModel::compile(&module, &meta, layout, None).unwrap();
    assert!(model.traced.get().is_none());

    let ctx = std::ptr::from_ref(&model).cast_mut().cast();
    let st = [0u64];

    unsafe extern "C" fn record_ordered(
        user: *mut c_void,
        slot: u32,
        copies: u32,
        outcome: u32,
        _code: u32,
        _site: u64,
        _cursor: *const u64,
        _cursor_len: usize,
        _state: *const u64,
    ) -> u32 {
        // SAFETY: test passes a live mutable tuple
        unsafe { *user.cast::<(u32, u32, u32)>() = (slot, copies, outcome) };
        1
    }
    let mut seen_ordered = (0u32, 1u32, 0u32);
    // SAFETY: ctx, st, and seen_ordered are valid for the synchronous call
    let ordered_ret = unsafe {
        traced_ordered(
            ctx,
            st.as_ptr(),
            record_ordered,
            std::ptr::from_mut(&mut seen_ordered).cast(),
        )
    };
    assert_eq!(ordered_ret, u32::MAX);
    assert_eq!(seen_ordered, (u32::MAX, 0, u32::MAX));
    assert!(model.traced.get().is_some_and(Result::is_err));

    unsafe extern "C" fn fail_traced(_: *mut c_void, _: u32, _: *const u64) {
        panic!("traced_successors must not emit states on lazy compile failure");
    }
    // SAFETY: ctx and st are valid
    assert_eq!(
        unsafe { traced_successors(ctx, st.as_ptr(), fail_traced, std::ptr::null_mut()) },
        1
    );

    unsafe extern "C" fn fail_pruned(_: *mut c_void, _: u32, _: u32, _: *const u64, _: usize) {
        panic!("traced_pruned must not emit states on lazy compile failure");
    }
    // SAFETY: ctx and st are valid
    assert_eq!(
        unsafe { traced_pruned(ctx, st.as_ptr(), fail_pruned, std::ptr::null_mut()) },
        1
    );

    // SAFETY: ctx and st are valid
    assert_eq!(unsafe { overflow_slot(ctx, st.as_ptr()) }, u32::MAX);
    assert_eq!(unsafe { overflow_fault(ctx, st.as_ptr()) }, 0);
    assert_eq!(unsafe { overflow_site(ctx, st.as_ptr()) }, 0);

    let mut slot_out = 0u32;
    // SAFETY: ctx, st, and slot_out are valid
    assert_eq!(unsafe { overflow_next(ctx, st.as_ptr(), &mut slot_out) }, 1);
    assert_eq!(slot_out, u32::MAX);

    let visitor = ValueVisitor {
        int: item,
        boolean: item,
        string: item,
        model_value: item,
        open: item,
        field: item,
        close: count,
    };
    let mut calls = 0usize;
    // SAFETY: ctx, st, visitor, and calls are valid
    assert_eq!(
        unsafe {
            decode_overflow_var(
                ctx,
                st.as_ptr(),
                0,
                &visitor,
                std::ptr::from_mut(&mut calls).cast(),
            )
        },
        1
    );
    assert_eq!(calls, 0);
}

#[test]
fn lazy_trace_compile_error_surfaces_from_search_with() {
    use warpspec_gen::pipeline::{
        self, CompileOptions, CompileRequest, CompileTarget, EffectGrant,
    };
    use warpspec_interp::{Options, RunConfig, StartupOutcome, startup};

    assert!(stack_budget_for(Some(16 << 20)) > interp::STACK_BUDGET);
    assert_eq!(stack_budget_for(None), interp::STACK_BUDGET);

    let dir = tempfile::tempdir().unwrap();
    let tla_path = dir.path().join("FailTrace.tla");
    let cfg_path = dir.path().join("FailTrace.cfg");
    std::fs::write(
        &tla_path,
        "---- MODULE FailTrace ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 2\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg_path, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();

    startup(
        &tla_path,
        &cfg_path,
        RunConfig::recorded(Options::default(), Default::default()),
        |out| {
            let StartupOutcome::Ready(ready) = out else {
                panic!("expected ready run");
            };
            let snap = ready.snapshot().unwrap().clone();
            let input = snap
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Denied,
                )))
                .unwrap();
            let package = pipeline::compile(&input, CompileOptions::default()).unwrap();
            let bound = ready.bind_input(&input).unwrap();
            let request = ready.packed_request(&bound, &package).unwrap();
            let run = JitRun::new(&package, &request).unwrap();
            let _ = run.model.traced.set(Err(warpspec_cranelift::Error {
                item: "traced_ordered".into(),
                reason: "synthetic trace compile failure".into(),
            }));
            let err = run
                .search_with(&Default::default())
                .expect_err("lazy trace compile error must surface from search_with");
            match err {
                JitError::Compile(compile_err) => {
                    assert_eq!(compile_err.item, "traced_ordered");
                    assert_eq!(compile_err.reason, "synthetic trace compile failure");
                }
                other => panic!("expected JitError::Compile, got {other:?}"),
            }
            Ok(())
        },
    )
    .unwrap();
}
