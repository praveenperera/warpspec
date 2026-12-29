use std::cell::Cell;
use std::hint::black_box;
use std::time::Instant;

use cranelift_codegen::ir::{InstBuilder, Signature};
use warpspec_lir::VerifiedModule;
use warpspec_lir::build::{ModuleBuilder, StagedArg, StagedVal as V};
use warpspec_lir::ir::{Int, Pass};

use super::*;
use crate::bfs::{self, Counts, Stop};
use crate::wscode::Artifact;
use crate::{ImageParts, ModelImage, StateBuf, TracedImage};

fn model(helpers: usize, rounds: usize) -> VerifiedModule {
    let mut m = ModuleBuilder::new();
    let word = Ty::Int(Int::U64);
    let state = Ty::Array(Box::new(word.clone()), 1);
    m.set_init(1, vec![0], 1);
    m.set_invariants(vec!["Bound".into()], false);
    m.add_abi_model_consts().unwrap();
    for name in ["W", "SLOTS", "MASK_WORDS"] {
        m.add_u64_const(name, 1).unwrap();
    }
    m.meta_mut().tlc_action_ids = vec![0];
    m.add_u64_table("next_values", &[1, 2, 3, 3]).unwrap();
    m.func("seed", word.clone(), false, |f| {
        let x = f.param("x", word.clone(), Pass::Value)?.get();
        f.body()
            .ret(x.cast(Int::U128)?.rem_trunc(V::u128(4))?.cast(Int::U64)?)
    })
    .unwrap();
    let mut previous = "seed".to_owned();
    for index in 0..helpers {
        let name = format!("mix_{index}");
        m.func(&name, word.clone(), false, |f| {
            let x = f.param("x", word.clone(), Pass::Value)?.get();
            let mut b = f.body();
            let mut value = b.call(&previous, vec![StagedArg::value(x)])?;
            for round in 0..rounds {
                let mixed = value
                    .wrapping_mul(V::u64(5 + 4 * round as u64))?
                    .bit_xor(V::u64(4 + 4 * round as u64))?;
                value = b.let_val(&format!("value_{round}"), mixed)?.get();
            }
            b.ret(value)
        })
        .unwrap();
        previous = name;
    }
    m.func("step", word.clone(), false, |f| {
        let x = f.param("x", word.clone(), Pass::Value)?.get();
        let mut b = f.body();
        let index = b
            .call(&previous, vec![StagedArg::value(x)])?
            .bit_and(V::u64(3))?;
        b.ret(b.const_val("next_values")?.index(index)?)
    })
    .unwrap();
    m.func("successors", Ty::Int(Int::U32), true, |f| {
        let x = f
            .param("s", state.clone(), Pass::Ref)?
            .get()
            .index(V::u64(0))?;
        let mut b = f.body();
        let next = b.call("step", vec![StagedArg::value(x)])?;
        b.sink_generated()?;
        b.sink_emit(V::fill(next, 1))?;
        b.ret(V::u32(1))
    })
    .unwrap();
    m.func("invariants_hold", Ty::Int(Int::U32), false, |f| {
        let x = f
            .param("s", state.clone(), Pass::Ref)?
            .get()
            .index(V::u64(0))?;
        f.body().ret(x.eq(V::u64(3))?.cast(Int::U32)?)
    })
    .unwrap();
    m.func("fingerprint", word, false, |f| {
        let x = f
            .param("s", state.clone(), Pass::Ref)?
            .get()
            .index(V::u64(0))?;
        f.body().ret(x)
    })
    .unwrap();
    m.func("enabled", state.clone(), false, |f| {
        f.param("s", state.clone(), Pass::Ref)?;
        f.body().ret(V::fill(V::u64(1), 1))
    })
    .unwrap();
    m.func("build", Ty::Int(Int::U32), false, |f| {
        let x = f
            .param("s", state.clone(), Pass::Ref)?
            .get()
            .index(V::u64(0))?;
        let t = f.param("t", state.clone(), Pass::RefMut)?;
        f.param("k", Ty::Int(Int::U32), Pass::Value)?;
        let mut b = f.body();
        let next = b.call("step", vec![StagedArg::value(x)])?;
        b.assign(t.place(), V::fill(next, 1))?;
        b.ret(V::u32(
            (1 << warpspec_abi::COUNT_SHIFT) | warpspec_abi::BUILT,
        ))
    })
    .unwrap();
    warpspec_lir::verify(m.finish().unwrap()).unwrap()
}

fn artifact(m: &VerifiedModule, threads: usize) -> Artifact {
    let budget_checks = Cell::new(0);
    let compile = |m: &Module, exports: &[Export<'_>], runtime| {
        Image::compile_with_threads(m, exports, runtime, || {
            budget_checks.set(budget_checks.get() + 1);
            threads
        })
    };
    let mut parts = ImageParts::compile_with(m, false, compile).unwrap();
    assert_eq!(parts.image.imports, [Import::I128]);
    assert_eq!(
        parts
            .image
            .funcs
            .iter()
            .map(|(name, _)| name.as_str())
            .collect::<Vec<_>>(),
        ["successors", "invariants_hold", "fingerprint"]
    );
    parts.traced = Some(TracedImage::compile_with(m, false, compile).unwrap());
    assert_eq!(budget_checks.get(), 2);
    Artifact {
        model: ModelImage::from_parts(parts),
        live: None,
    }
}

#[test]
fn parallel_images_and_files_are_byte_identical() {
    let m = model(16, 40);
    let serial = artifact(&m, 1);
    let bytes = serial.encode(b"parallel").unwrap();
    for threads in [2, 4, 8] {
        let parallel = artifact(&m, threads);
        assert_eq!(parallel, serial, "{threads} threads");
        assert_eq!(
            parallel.encode(b"parallel").unwrap(),
            bytes,
            "{threads} threads"
        );
    }
}

#[test]
fn parallel_artifacts_execute_the_same_search_and_trace() {
    let m = model(16, 40);
    for threads in [1, 4] {
        let artifact = artifact(&m, threads);
        let model = artifact.model.load(None).unwrap();
        assert_eq!(
            bfs::search(&model),
            Counts {
                distinct: 4,
                generated: 4,
                depth: 4,
                stop: Some(Stop::Invariant(1)),
            }
        );
        let traced = artifact
            .model
            .load_traced_in(&Hosts::default())
            .unwrap()
            .unwrap();
        let mut trace = vec![vec![0]];
        let mut successors = StateBuf::new(1);
        for x in 0..3 {
            assert_eq!(model.successors(&[x], &mut successors), 1);
            assert_eq!(successors.states().collect::<Vec<_>>(), [&[x + 1]]);
            let mut steps = Vec::new();
            traced.traced_successors(&[x], &mut |slot, state| steps.push((slot, state.to_vec())));
            assert_eq!(steps, [(0, vec![x + 1])]);
            trace.extend(steps.into_iter().map(|(_, state)| state));
            successors.clear();
        }
        assert_eq!(trace, [vec![0], vec![1], vec![2], vec![3]]);
    }
}

fn clif(isa: &dyn TargetIsa, extra_instructions: usize, unknown_symbol: Option<u32>) -> Function {
    let mut func = Function::with_name_signature(
        UserFuncName::user(0, 0),
        Signature::new(isa.default_call_conv()),
    );
    let mut context = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut context);
    let block = b.create_block();
    b.switch_to_block(block);
    b.seal_block(block);
    for _ in 0..extra_instructions {
        b.ins().iconst(types::I64, 0);
    }
    if let Some(index) = unknown_symbol {
        let name = b
            .func
            .declare_imported_user_function(UserExternalName::new(99, index));
        let gv = b.func.create_global_value(GlobalValueData::Symbol {
            name: ExternalName::user(name),
            offset: Imm64::new(0),
            colocated: true,
            tls: false,
        });
        let address = b.ins().symbol_value(types::I64, gv);
        let byte = b.ins().iconst(types::I8, 0);
        b.ins()
            .store(cranelift_codegen::ir::MemFlagsData::new(), byte, address, 0);
    }
    b.ins().return_(&[]);
    b.finalize(isa.frontend_config());
    func
}

#[test]
fn thread_budget_keeps_small_and_single_function_models_on_the_caller() {
    let isa = host_isa().unwrap();
    let small = [("a", clif(&*isa, 0, None)), ("b", clif(&*isa, 0, None))];
    assert_eq!(compile_threads(&small, || panic!("small model")), 1);
    let large = [
        ("a", clif(&*isa, MIN_PARALLEL_INSTRUCTIONS, None)),
        ("b", clif(&*isa, 0, None)),
    ];
    assert_eq!(
        compile_threads(&large[..1], || panic!("single function")),
        1
    );
    assert_eq!(compile_threads(&large, || 0), 1);
    assert_eq!(compile_threads(&large, || 1), 1);
    assert_eq!(compile_threads(&large, || 8), 2);
}

#[test]
fn the_caller_drains_the_work_queue_without_spawned_workers() {
    let isa = host_isa().unwrap();
    let lowered: Vec<_> = ["first", "second", "third"]
        .into_iter()
        .map(|name| (name, clif(&*isa, 0, None)))
        .collect();
    let compiled = compile_parallel(&*isa, lowered, 0).unwrap();
    assert_eq!(
        compiled
            .into_iter()
            .map(|(name, _)| name)
            .collect::<Vec<_>>(),
        ["first", "second", "third"]
    );
}

#[test]
fn relocation_failures_report_the_first_function_in_lowering_order() {
    let isa = host_isa().unwrap();
    let earlier = clif(&*isa, MIN_PARALLEL_INSTRUCTIONS, Some(0));
    let later = clif(&*isa, 0, Some(1));
    let expected = compile_function(&*isa, "earlier", earlier.clone())
        .err()
        .unwrap();
    assert_eq!(expected.item, "earlier");
    assert!(expected.reason.contains("a relocation against"));
    for workers in [0, 1, 3, 7] {
        let lowered = vec![
            ("ok", clif(&*isa, 0, None)),
            ("earlier", earlier.clone()),
            ("later", later.clone()),
        ];
        assert_eq!(
            compile_parallel(&*isa, lowered, workers).err().unwrap(),
            expected
        );
    }
}

#[test]
#[cfg(debug_assertions)]
fn a_codegen_failure_returns_the_verifier_error() {
    let isa = host_isa().unwrap();
    let mut invalid = clif(&*isa, 0, None);
    invalid
        .signature
        .returns
        .push(cranelift_codegen::ir::AbiParam::new(types::I64));
    let expected = compile_function(&*isa, "invalid", invalid.clone())
        .err()
        .unwrap();
    assert_eq!(expected.item, "invalid");
    assert!(expected.reason.starts_with("Cranelift rejected the IR:"));
    let lowered = vec![
        ("invalid", invalid),
        ("relocation", clif(&*isa, 0, Some(0))),
    ];
    assert_eq!(compile_parallel(&*isa, lowered, 3).err().unwrap(), expected);
}

#[test]
#[ignore = "timing probe; run in a separate process for each configuration"]
fn compile_timing() {
    let cases = [
        ("small", 2, 4, 301),
        ("medium", 8, 64, 31),
        ("large", 96, 256, 9),
    ];
    let size = std::env::var("WARPSPEC_CRANELIFT_TIMING_SIZE").unwrap();
    let threads = std::env::var("WARPSPEC_CRANELIFT_TIMING_THREADS")
        .unwrap()
        .parse()
        .unwrap();
    let (_, helpers, rounds, samples) = cases.into_iter().find(|case| case.0 == size).unwrap();
    let m = model(helpers, rounds);
    let exports = [
        Export::plain("successors"),
        Export::abi("invariants_hold"),
        Export::abi("fingerprint"),
    ];
    let mut times = Vec::new();
    for _ in 0..samples {
        let start = Instant::now();
        black_box(Image::compile_with_threads(&m, &exports, false, || threads).unwrap());
        times.push(start.elapsed());
    }
    times.sort_unstable();
    println!(
        "{size}, {threads} threads: median {:?} ({samples} samples)",
        times[samples / 2]
    );
}
