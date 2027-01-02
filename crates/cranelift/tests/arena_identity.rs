//! Native arena calls and the standalone runner must agree on the meaning of every id

const ANY: u32 = warpspec_intern::Held::ANY.bits();

use warpspec_cranelift::{Arena, CompiledModel, Hosts};
use warpspec_intern::compiled::{CompiledArena, Seed};
use warpspec_intern::gm::{FAILED, SeedOp, encode_seed, seed_op};
use warpspec_intern::{
    ArenaConfig, Handle, InternArena, ResourceStop, RestoreError, RtError, Unanswered,
};
use warpspec_lir::CheckCoverage;
use warpspec_lir::build::{ModuleBuilder, StagedVal as V};
use warpspec_lir::interp::Value;
use warpspec_lir::ir::{ArenaFn, Int, Intern, Pass, Ty};

fn constants() -> (Intern, u32, u32) {
    let a = InternArena::new();
    let mut ops = vec![];
    let mut step = |op| {
        let id = seed_op(&a, &op).unwrap();
        ops.push((op, id));
        id
    };
    let three = step(SeedOp::Int(3));
    let one = step(SeedOp::Int(1));
    let set = step(SeedOp::Set(vec![three, one, three]));
    let (seed, seed_strs) = encode_seed(&ops);
    (
        Intern {
            seed,
            seed_strs,
            ..Intern::default()
        },
        one,
        set,
    )
}

fn direct(i: &Intern) -> CompiledArena {
    CompiledArena::new(Seed {
        steps: i.seed.clone(),
        strs: i.seed_strs.clone(),
        order: i.order.clone(),
        ..Seed::default()
    })
}

// expose the native call's result and success flag in a single observable word
fn compile(i: Intern, config: ArenaConfig) -> CompiledModel {
    let hosts = Hosts {
        arena: Some(Arena::with_config(&i, config)),
        runtime: None,
    };
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    m.set_init(1, vec![0], 1).set_intern(i);
    let word = Ty::Int(Int::U64);
    for (name, ret) in [
        ("successors", Ty::Int(Int::U32)),
        ("invariants_hold", Ty::Int(Int::U32)),
        ("fingerprint", word.clone()),
    ] {
        m.func(name, ret, name == "successors", |f| {
            let state = f.param("s", Ty::Array(Box::new(word.clone()), 1), Pass::Ref)?;
            let mut b = f.body();
            let x = state.get().index(V::u64(0))?.cast(Int::U32)?;
            match name {
                "fingerprint" => {
                    let result = b.let_val(
                        "same",
                        V::arena(ArenaFn::Eq, vec![x.clone(), x, V::u32(ANY)])?,
                    )?;
                    let value = result.get().field(0)?.cast(Int::U64)?;
                    let ok = result.get().field(1)?.cast(Int::U64)?;
                    b.ret(value.bit_or(ok.wrapping_mul(V::u64(2))?)?)
                }
                "invariants_hold" => {
                    let buf = b.let_val("buf", V::arena(ArenaFn::VecNew, vec![])?)?;
                    let three = b.let_val("three", V::arena(ArenaFn::Int, vec![V::i64(3)])?)?;
                    for item in [x.clone(), three.get().field(0)?, x] {
                        b.arena_stmt(ArenaFn::VecPush, vec![buf.get(), item])?;
                    }
                    b.ret(V::arena(ArenaFn::SetOfVec, vec![buf.get(), V::u32(ANY)])?.field(0)?)
                }
                _ => b.ret(V::u32(0)),
            }
        })
        .unwrap();
    }
    CompiledModel::compile_in(&warpspec_lir::verify(m.finish().unwrap()).unwrap(), &hosts).unwrap()
}

#[test]
fn native_calls_reuse_seed_ids_and_reject_unknown_operands() {
    let (intern, one, set) = constants();
    let a = direct(&intern);
    let model = compile(intern, ArenaConfig::default());
    let jit = model.arena().unwrap();
    assert_eq!(a.int(1), (one, true));
    assert_eq!(model.invariants_hold(&[u64::from(one)]), set);
    assert_eq!(a.at(set, 0), one);
    assert_eq!(jit.get().rt_fmt_tlc(Handle::from_raw(set)), "{1, 3}");
    for id in [one, set, FAILED, FAILED - 1] {
        let expected = if id == one || id == set {
            (true, true)
        } else {
            (false, false)
        };
        assert_eq!(a.eq(id, id, ANY), expected);
        assert_eq!(
            model.fingerprint(&[u64::from(id)]),
            if expected.1 { 3 } else { 0 }
        );
        let arg = Value::int(Int::U32, i128::from(id));
        assert_eq!(
            jit.eval(
                ArenaFn::Eq,
                &[arg.clone(), arg, Value::int(Int::U32, i128::from(ANY))]
            )
            .unwrap(),
            Value::Tuple(vec![Value::Bool(expected.0), Value::Bool(expected.1)])
        );
    }
    let oversized = Value::Int(Int::U32, (1_i128 << 32) + i128::from(one));
    assert!(jit.eval(ArenaFn::GetInt, &[oversized]).is_err());
    for id in [FAILED, FAILED - 1] {
        assert_eq!(model.invariants_hold(&[u64::from(id)]), FAILED);
        let h = Handle::from_raw(id);
        assert_eq!(jit.get().resolve(h), Err(RtError::InvalidHandle(h)));
    }
    assert_eq!(
        jit.unanswered(),
        Some(&Unanswered::InvalidHandle(Handle::from_raw(FAILED - 1)))
    );
}

#[test]
fn checkpoints_cross_engines_but_not_seeds() {
    let (intern, one, set) = constants();
    let a = direct(&intern);
    let (runtime, ok) = a.single(one, set);
    assert!(ok);
    let checkpoint = tempfile::tempdir().unwrap();
    let path = checkpoint.path().join("arena.bin");
    std::fs::write(&path, a.checkpoint().unwrap().to_bytes()).unwrap();
    let bytes = std::fs::read(&path).unwrap();
    assert_eq!(&bytes[..12], b"WSARENA\0\x03\0\0\0");
    let jit = Arena::new(&intern);
    assert!(matches!(
        jit.install(&bytes[..bytes.len() - 1]),
        Err(RestoreError::Invalid(_))
    ));
    let wrong = Arena::new(&Intern::default());
    assert_eq!(wrong.install(&bytes), Err(RestoreError::IdentityMismatch));
    assert_eq!(
        jit.install(&wrong.checkpoint().unwrap().to_bytes()),
        Err(RestoreError::IdentityMismatch)
    );
    jit.install(&bytes).unwrap();
    assert_eq!(jit.checkpoint().unwrap().to_bytes(), bytes);
    assert_eq!(
        jit.get().rt_fmt_tlc(Handle::from_raw(runtime)),
        "<<{1, 3}>>"
    );
    let nine = jit.get().intern_int(9).unwrap();
    let restored = direct(&intern);
    std::fs::write(&path, jit.checkpoint().unwrap().to_bytes()).unwrap();
    restored
        .try_install(&std::fs::read(&path).unwrap())
        .unwrap();
    assert_eq!(restored.int(9), (nine.raw(), true));
    assert_eq!(restored.apply(runtime, one, ANY), (set, true));
    assert_eq!(
        restored.checkpoint().unwrap().to_bytes(),
        jit.checkpoint().unwrap().to_bytes()
    );
}

#[test]
fn native_literal_exhaustion_stops_without_reusing_an_id() {
    let config = ArenaConfig {
        shard_bits: 0,
        shard_capacity: 5,
    };
    let model = compile(Intern::default(), config);
    let jit = model.arena().unwrap();
    let direct = CompiledArena::with_config(Seed::default(), config);
    let (three, ok) = direct.int(3);
    assert!(ok);
    assert_eq!(jit.get().intern_int(3).unwrap().raw(), three);
    let buf = direct.vec_new();
    direct.vec_push(buf, three);
    assert_eq!(direct.set_of_vec(buf, ANY), (FAILED, false));
    assert_eq!(model.invariants_hold(&[u64::from(three)]), FAILED);
    assert_eq!(model.fingerprint(&[u64::from(FAILED)]), 0);
    assert_eq!(
        jit.unanswered(),
        Some(&Unanswered::Stopped(ResourceStop::Capacity {
            table: "intern arena's value"
        }))
    );
    assert_eq!(jit.unanswered(), direct.unanswered());
    assert_eq!(jit.get().len(), 5);
    assert_eq!(jit.get().intern_int(3).unwrap().raw(), three);
}
