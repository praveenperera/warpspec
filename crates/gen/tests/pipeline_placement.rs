//! Scalar positions, packed words and trace decoding for compact layouts

use std::collections::BTreeMap;
use warpspec_gen::pipeline::schema::{Placement, placement};
use warpspec_gen::pipeline::{DeclineReason, VarRepr, Width};
use warpspec_trace::Val;
use warpspec_trace::layout::{Lay, Layout, Pos, Ty, Var};

fn int(bits: u32) -> VarRepr {
    VarRepr::Int {
        min: 0,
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
            let p = schema.vars[0].placement().unwrap().get(0).unwrap();
            assert_eq!((p.word(), p.offset(), p.width().bits()), (0, 0, 0));
            let init = &package.lir().unwrap().module().meta.init;
            assert_eq!(init, &[0]);
            assert_eq!(
                package.layout().unwrap().decode_var(init, 0),
                Some(Val::Int(42))
            );
            Ok(())
        },
    )
    .unwrap();
}
