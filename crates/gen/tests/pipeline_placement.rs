//! Scalar positions, packed words and trace decoding for compact layouts

use std::collections::BTreeMap;
use warpspec_gen::pipeline::schema::{Placement, placement};
use warpspec_gen::pipeline::{DeclineReason, VarRepr, Width};
use warpspec_trace::Val;
use warpspec_trace::layout::{Lay, Layout, Pos, Ty, Var};

fn int(bits: u32) -> VarRepr {
    let max = if bits < 63 {
        (1i64 << bits) - 1
    } else {
        i64::MAX
    };
    VarRepr::Int {
        min: 0,
        max,
        bits: Width::new(bits),
    }
}

// keep only sampled words so even the last element of a huge run can be decoded
fn round_trip(
    plan: &Placement,
    end: u64,
    samples: &[(u64, u64, u32, u32, u64)],
    expected: &[(u64, u64)],
) {
    assert_eq!(plan.end(), end);
    assert_eq!(plan.get(plan.len()), None);
    let mut packed = BTreeMap::new();
    let mut vars = Vec::new();
    for &(index, word, off, width, value) in samples {
        let p = plan.get(index).unwrap();
        assert_eq!((p.word(), p.offset(), p.width().bits()), (word, off, width));
        let raw = packed.entry(p.word()).or_insert(0u64);
        *raw |= value << p.offset();
        let dense = expected.iter().position(|(w, _)| *w == word).unwrap();
        vars.push(Var {
            name: index.to_string(),
            lay: Lay::Leaf {
                at: Pos {
                    word: dense,
                    off,
                    width,
                },
                ty: Ty::Int { lo: 0 },
            },
        });
    }
    let packed = packed.into_iter().collect::<Vec<_>>();
    assert_eq!(packed, expected);
    let words: Vec<_> = packed.iter().map(|(_, value)| *value).collect();
    let decoder = Layout::new(words.len(), vars, vec![], vec![]).unwrap();
    for (i, &(_, _, _, _, value)) in samples.iter().enumerate() {
        assert_eq!(
            decoder.decode_var(&words, i),
            Some(Val::Int(i64::try_from(value).unwrap()))
        );
    }
}

#[test]
fn singleton_domains_take_no_bits() {
    let plan = placement(&VarRepr::Tuple(vec![int(0), int(0)]), Width::ZERO).unwrap();
    assert_eq!(plan.len(), 2);
    round_trip(&plan, 0, &[(0, 0, 0, 0, 0), (1, 0, 0, 0, 0)], &[(0, 0)]);
}

#[test]
fn nested_records_pad_only_before_a_leaf_that_does_not_fit() {
    let record = VarRepr::Record(vec![
        ("a".into(), int(60)),
        (
            "b".into(),
            VarRepr::Record(vec![("x".into(), int(5)), ("y".into(), int(4))]),
        ),
        ("c".into(), VarRepr::Bool),
    ]);
    let plan = placement(&record, Width::ZERO).unwrap();
    round_trip(
        &plan,
        74,
        &[
            (0, 0, 0, 60, 9),
            (1, 1, 0, 5, 31),
            (2, 1, 5, 4, 10),
            (3, 1, 9, 1, 1),
        ],
        &[(0, 9), (1, 863)],
    );
}

#[test]
fn sequence_length_ends_at_bit_63_and_elements_cross_words() {
    let seq = VarRepr::Seq {
        max_len: 3,
        elem: Box::new(int(30)),
        word_bits: Width::new(30),
    };
    let plan = placement(&seq, Width::new(61)).unwrap();
    assert_eq!(plan.start(), 61);
    round_trip(
        &plan,
        158,
        &[
            (0, 0, 61, 2, 3),
            (1, 1, 0, 30, 11),
            (2, 1, 30, 30, 5),
            (3, 2, 0, 30, 7),
        ],
        &[(0, 3 << 61), (1, 11 | (5 << 30)), (2, 7)],
    );
}

#[test]
fn sparse_count_and_members_pad_independently() {
    let set = VarRepr::SparseSet {
        cap: 4,
        elem: Box::new(int(21)),
    };
    let plan = placement(&set, Width::new(63)).unwrap();
    round_trip(
        &plan,
        170,
        &[
            (0, 1, 0, 3, 3),
            (1, 1, 3, 21, 4),
            (2, 1, 24, 21, 9),
            (3, 2, 0, 21, 15),
            (4, 2, 21, 21, 0),
        ],
        &[(1, 3 | (4 << 3) | (9 << 24)), (2, 15)],
    );
}

#[test]
fn exact_word_end_does_not_add_a_trailing_word() {
    let plan = placement(&VarRepr::Tuple(vec![int(63), int(64)]), Width::ZERO).unwrap();
    assert_eq!(Width::new(plan.end().try_into().unwrap()).words_u64(), 2);
    round_trip(
        &plan,
        128,
        &[(0, 0, 0, 63, 17), (1, 1, 0, 64, 23)],
        &[(0, 17), (1, 23)],
    );
    assert!(matches!(
        placement(&int(1), Width::new(u32::MAX)),
        Err(DeclineReason::LayoutLimit { .. })
    ));
}

#[test]
fn deeply_nested_functions_place_without_memory_blowup() {
    use warpspec_value::canon::{NameTable, Tree};

    let tree = Tree::new(NameTable::new(std::iter::empty()));
    let keys: Vec<_> = (0..65).map(|i| tree.int(i)).collect();
    let mut depth5 = VarRepr::Bool;
    for _ in 0..5 {
        depth5 = VarRepr::Function {
            keys: keys.clone(),
            range: Box::new(depth5),
        };
    }
    let plan = placement(&depth5, Width::ZERO).unwrap();
    let expected_leaves = 65u64.pow(5);
    assert_eq!(plan.len(), expected_leaves);
    assert_eq!(plan.end(), expected_leaves);
    let first = plan.get(0).unwrap();
    assert_eq!(
        (first.word(), first.offset(), first.width().bits()),
        (0, 0, 1)
    );
    let last = plan.get(expected_leaves - 1).unwrap();
    assert_eq!(
        (last.word(), last.offset(), last.width().bits()),
        (
            (expected_leaves - 1) / 64,
            ((expected_leaves - 1) % 64) as u32,
            1
        )
    );
    assert_eq!(plan, placement(&depth5, Width::ZERO).unwrap());

    let depth6 = VarRepr::Function {
        keys: keys.clone(),
        range: Box::new(depth5),
    };
    assert!(matches!(
        placement(&depth6, Width::ZERO),
        Err(DeclineReason::LayoutLimit { .. })
    ));

    // non-power-of-two leaf widths exercise cross-word padding at every level
    let mut padded = int(3);
    for _ in 0..5 {
        padded = VarRepr::Function {
            keys: keys.clone(),
            range: Box::new(padded),
        };
    }
    let padded_plan = placement(&padded, Width::ZERO).unwrap();
    assert_eq!(padded_plan.len(), expected_leaves);
    assert_eq!(padded_plan, placement(&padded, Width::ZERO).unwrap());
}

#[test]
fn repeated_elements_place_a_billion_slots_without_expansion() {
    let set = VarRepr::SparseSet {
        cap: 1_000_000_000,
        elem: Box::new(int(3)),
    };
    let plan = placement(&set, Width::ZERO).unwrap();
    assert_eq!(plan.len(), 1_000_000_001);
    round_trip(
        &plan,
        3_047_619_078,
        &[
            (0, 0, 0, 30, 1_000_000_000),
            (11, 0, 60, 3, 4),
            (12, 1, 0, 3, 5),
            (33, 2, 0, 3, 6),
            (999_999_999, 47_619_048, 0, 3, 2),
            (1_000_000_000, 47_619_048, 3, 3, 7),
        ],
        &[
            (0, 1_000_000_000 | (4 << 60)),
            (1, 5),
            (2, 6),
            (47_619_048, 58),
        ],
    );
}

#[test]
fn constant_state_round_trips_through_one_zero_word() {
    use warpspec_gen::pipeline::{
        CompileOptions, CompileRequest, CompileTarget, EffectGrant, compile,
    };
    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};

    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Singleton.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        "---- MODULE Singleton ----\nVARIABLE x\nInit == x = 42\nNext == UNCHANGED x\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
    startup(
        &spec,
        &cfg,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("startup stopped")
            };
            let snap = ready.snapshot().unwrap();
            let input = snap
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Runtime,
                )))
                .unwrap();
            let package = compile(&input, CompileOptions::default()).unwrap();
            let schema = &package.plan().schema;
            assert_eq!((schema.total_bits.bits(), schema.state_words), (0, 1));
            let p = schema.vars[0].placement().get(0).unwrap();
            assert_eq!((p.word(), p.offset(), p.width().bits()), (0, 0, 0));
            let init = &package.lir().unwrap().module().meta.init;
            assert_eq!(init, &[0]);
            assert_eq!(package.layout().decode_var(init, 0), Some(Val::Int(42)));
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn trailing_zero_bit_leaf_at_word_boundary_decodes_in_one_word() {
    use warpspec_gen::pipeline::{
        CompileOptions, CompileRequest, CompileTarget, EffectGrant, compile,
    };
    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};

    let tuple = placement(&VarRepr::Tuple(vec![int(64), int(0)]), Width::ZERO).unwrap();
    assert_eq!(tuple.end(), 64);
    assert_eq!(Width::new(64).words_u64(), 1);
    let zero = tuple.get(1).unwrap();
    assert_eq!((zero.word(), zero.offset(), zero.width().bits()), (1, 0, 0));

    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("BoundaryZero.tla");
    let cfg = spec.with_extension("cfg");
    // 31 + 31 + 1 + 1 = 64 bits exact in word 0, followed by a 0-bit constant variable
    std::fs::write(
        &spec,
        "---- MODULE BoundaryZero ----\n\
         VARIABLES a, b, p, q, c\n\
         Init == a \\in {0, 2147483647} /\\ b \\in {0, 2147483647} /\\ p \\in BOOLEAN /\\ q \\in BOOLEAN /\\ c = 42\n\
         Next == UNCHANGED <<a, b, p, q, c>>\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
    startup(
        &spec,
        &cfg,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("startup stopped")
            };
            let snap = ready.snapshot().unwrap();
            let input = snap
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Runtime,
                )))
                .unwrap();
            let package = compile(&input, CompileOptions::default()).unwrap();
            let schema = &package.plan().schema;
            assert_eq!((schema.total_bits.bits(), schema.state_words), (64, 1));
            let p = schema.vars[4].placement().get(0).unwrap();
            assert_eq!((p.word(), p.offset(), p.width().bits()), (1, 0, 0));
            let decoder = package.layout();
            let init = &package.lir().unwrap().module().meta.init;
            assert!(!init.is_empty());
            assert_eq!(decoder.decode_var(&init[..1], 4), Some(Val::Int(42)));
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn stored_placement_detects_mutated_repr_in_lowering() {
    use warpspec_gen::pipeline::analysis::analyze;
    use warpspec_gen::pipeline::core_ir::verify_core;
    use warpspec_gen::pipeline::lower::{LowerError, lower};
    use warpspec_gen::pipeline::schema::infer_schema;
    use warpspec_gen::pipeline::specialize::specialize;
    use warpspec_gen::pipeline::{CompileOptions, CompileRequest, CompileTarget, EffectGrant};
    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};

    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Mutated.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        "---- MODULE Mutated ----\nVARIABLE x\nInit == x \\in {0, 1, 2, 3}\nNext == UNCHANGED x\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
    startup(
        &spec,
        &cfg,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("startup stopped")
            };
            let snap = ready.snapshot().unwrap();
            let input = snap
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Runtime,
                )))
                .unwrap();
            let solved = analyze(&input, CompileOptions::default()).unwrap();
            let layout = infer_schema(solved).unwrap();
            let core = verify_core(specialize(layout).unwrap())
                .unwrap()
                .reshaped(|p| {
                    // keep bit_offset/bit_width/placement at 2 bits while mutating repr to 1 bit
                    p.schema.vars[0].repr = VarRepr::Int {
                        min: 0,
                        max: 1,
                        bits: Width::new(1),
                    };
                });
            assert!(matches!(lower(core), Err(LowerError::Internal(_))));
            Ok(())
        },
    )
    .unwrap();
}

#[test]
fn constant_end_span_shift_is_rejected_in_lowering_and_decoder() {
    use warpspec_gen::pipeline::analysis::analyze;
    use warpspec_gen::pipeline::core_ir::verify_core;
    use warpspec_gen::pipeline::lower::{LowerError, lower};
    use warpspec_gen::pipeline::schema::infer_schema;
    use warpspec_gen::pipeline::specialize::specialize;
    use warpspec_gen::pipeline::{
        CompileOptions, CompileRequest, CompileTarget, EffectGrant, VarLayout,
    };
    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};

    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("SpanShift.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        "---- MODULE SpanShift ----\n\
         VARIABLES a, b\n\
         Init == a \\in {0, 3} /\\ b \\in {0, 15}\n\
         Next == UNCHANGED <<a, b>>\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\n").unwrap();
    startup(
        &spec,
        &cfg,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("startup stopped")
            };
            let snap = ready.snapshot().unwrap();
            let input = snap
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Runtime,
                )))
                .unwrap();
            let solved = analyze(&input, CompileOptions::default()).unwrap();
            let layout = infer_schema(solved).unwrap();
            let core = verify_core(specialize(layout).unwrap())
                .unwrap()
                .reshaped(|p| {
                    // place b at 0..4 (aliasing a at 0..2), then claim b occupies 2..4 (same end 4)
                    let b = &p.schema.vars[1];
                    let mut aliased = VarLayout::placed(
                        b.var,
                        b.name.clone(),
                        b.sort.clone(),
                        b.bounds.clone(),
                        b.repr.clone(),
                        Width::ZERO,
                    )
                    .unwrap();
                    aliased.bit_offset = Width::new(2);
                    aliased.bit_width = Width::new(2);
                    p.schema.vars[1] = aliased;
                });
            assert!(matches!(lower(core), Err(LowerError::Internal(_))));
            Ok(())
        },
    )
    .unwrap();
}
