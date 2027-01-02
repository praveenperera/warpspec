//! A value of many fields stays in memory and moves as bytes, which must keep what every place
//! that names it holds: a copy is the value it was taken from, whoever changes either later

use warpspec_cranelift::{CompiledModel, ModelImage, StateBuf};
use warpspec_lir::CheckCoverage;
use warpspec_lir::build::{ModuleBuilder, StagedArg, StagedVal as V};
use warpspec_lir::interp::{Interp, Sink, Value};
use warpspec_lir::ir::{Int, Pass, Ty};

const WORDS: u64 = 149;
const U32: Ty = Ty::Int(Int::U32);

fn state() -> Ty {
    Ty::Array(Box::new(Ty::Int(Int::U64)), WORDS)
}

fn flagged() -> Ty {
    Ty::Tuple(vec![U32, state()])
}

fn base() -> ModuleBuilder {
    let mut m = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    m.set_init(WORDS, (0..WORDS).collect(), 1);
    m.func("fingerprint", Ty::Int(Int::U64), false, |f| {
        let s = f.param("s", state(), Pass::Ref)?;
        f.body()
            .ret(s.get().index(V::u64(0))?.wrapping_add(V::u64(1))?)
    })
    .unwrap();
    m.func("invariants_hold", U32, false, |f| {
        f.param("s", state(), Pass::Ref)?;
        f.body().ret(V::u32(0))
    })
    .unwrap();
    m
}

/// Calls that change what they were given, read it, hand it on and give it back, each followed
/// by the states it must have left as they were
fn moves() -> warpspec_lir::VerifiedModule {
    let mut m = base();
    // long enough to be a function of its own, and it writes its by-value parameter
    m.func("change", flagged(), false, |f| {
        let t = f.param("t", state(), Pass::Value)?;
        let by = f.param("by", Ty::Int(Int::U64), Pass::Value)?;
        let mut b = f.body();
        b.if_then(by.get().eq(V::u64(0))?, |b| {
            b.ret(V::tuple(vec![V::u32(7), V::fill(V::u64(0), WORDS)]))
        })?;
        for i in 0..40 {
            let at = t.place().index(V::u64(3 * i))?;
            let x = at.get().wrapping_add(by.get())?;
            b.assign(at, x)?;
        }
        b.ret(V::tuple(vec![V::u32(1), t.get()]))
    })
    .unwrap();
    // a function that only reads its parameter takes the caller's own memory
    m.func("total", Ty::Int(Int::U64), false, |f| {
        let t = f.param("t", state(), Pass::Value)?;
        let mut b = f.body();
        let sum = b.let_val("sum", V::u64(0))?;
        for i in 0..40 {
            let x = t.get().index(V::u64(i))?;
            b.assign_local(&sum, sum.get().wrapping_add(x)?)?;
        }
        b.ret(sum.get())
    })
    .unwrap();
    // one of mutable references, which a caller binds to its own place
    m.func("swap_ends", Ty::Unit, false, |f| {
        let t = f.param("t", state(), Pass::RefMut)?;
        let was = f.param("was", state(), Pass::Value)?;
        let mut b = f.body();
        let (first, last) = (V::u64(0), V::u64(WORDS - 1));
        b.assign(
            t.place().index(first.clone())?,
            was.get().index(last.clone())?,
        )?;
        b.assign(t.place().index(last)?, was.get().index(first)?)?;
        b.ret_unit()
    })
    .unwrap();
    m.func("successors", U32, true, |f| {
        let s = f.param("s", state(), Pass::Ref)?;
        let mut b = f.body();
        let t = b.let_val("t", s.get())?;
        let local = StagedArg::local_ref;
        let by = |n| StagedArg::value(V::u64(n));
        let emit = |b: &mut warpspec_lir::build::BlockBuilder<'_, '_>, x: V| {
            b.sink_generated()?;
            b.sink_emit(x)
        };
        let changed = b.let_val("changed", b.call("change", vec![local(&t), by(5)])?)?;
        emit(&mut b, t.get())?;
        emit(&mut b, changed.get().field(1)?)?;
        // the field of a call's result, which no local holds
        let again = b.call(
            "change",
            vec![StagedArg::value(changed.get().field(1)?), by(9)],
        )?;
        emit(&mut b, again.field(1)?)?;
        emit(&mut b, changed.get().field(1)?)?;
        let cleared = b.call("change", vec![local(&t), by(0)])?;
        emit(&mut b, cleared.field(1)?)?;
        let sum = b.let_val("sum", b.call("total", vec![local(&t)])?)?;
        b.assign(t.place().index(V::u64(2))?, sum.get())?;
        let was = b.let_val("was", t.get())?;
        b.call_stmt("swap_ends", vec![StagedArg::local_ref(&t), local(&was)])?;
        emit(&mut b, t.get())?;
        // a place replaced by one of its own, by a call that reads it, and by zero
        b.assign_local(&t, t.get())?;
        b.assign_local(&t, b.call("change", vec![local(&t), by(1)])?.field(1)?)?;
        emit(&mut b, t.get())?;
        let odd = s.get().index(V::u64(0))?.eq(V::u64(1))?;
        let chosen = b.let_val(
            "chosen",
            V::select(odd.clone(), t.get(), changed.get().field(1)?)?,
        )?;
        emit(&mut b, chosen.get())?;
        let given = b.expr_block(state(), |b, out| {
            b.if_then(odd.clone(), |b| b.exit_val(out, s.get()))?;
            b.exit_val(out, chosen.get())
        })?;
        emit(&mut b, given)?;
        b.assign_local(&t, V::fill(V::u64(0), WORDS))?;
        b.for_range_val("i", V::u64(0), V::u64(3), |b, i| {
            let row = b.let_val("row", t.get())?;
            b.assign(row.place().index(i.clone())?, V::u64(8))?;
            b.assign_local(&t, row.get())?;
            b.sink_generated()?;
            b.sink_emit(row.get())
        })?;
        b.ret(V::u32(12))
    })
    .unwrap();
    warpspec_lir::verify(m.finish().unwrap()).expect("a well-formed module")
}

fn value(s: &[u64]) -> Value {
    Value::Array(s.iter().map(|&x| Value::int(Int::U64, x.into())).collect())
}

#[derive(Default)]
struct Kept(Vec<Value>);

impl Sink for Kept {
    fn generated(&mut self) {}
    fn emit(&mut self, s: Value) {
        self.0.push(s);
    }
    fn overflow(&mut self) {
        panic!("no walk here stops");
    }
    fn pruned(&mut self, _: u32) {
        panic!("no walk here prunes");
    }
}

#[test]
fn a_large_value_moves_as_the_interpreter_moves_it() {
    let m = moves();
    let model = CompiledModel::compile(&m).unwrap_or_else(|e| panic!("{e}"));
    let interp = Interp::new(&m).unwrap();
    for first in [0, 1] {
        let mut s: Vec<u64> = (100..100 + WORDS).collect();
        s[0] = first;
        let mut want = Kept::default();
        let count = interp
            .call("successors", &mut [value(&s)], Some(&mut want))
            .unwrap();
        let mut got = StateBuf::new(WORDS as usize);
        assert_eq!(
            count,
            Value::int(Int::U32, model.successors(&s, &mut got).into())
        );
        let got: Vec<Value> = got.states().map(value).collect();
        assert_eq!(want.0.len(), 12);
        assert_eq!(got, want.0);
    }
}

/// A set of `n` rows handed through a few locals and calls
fn handed_on(n: u64) -> usize {
    let rows = || {
        let row = Ty::Tuple(vec![Ty::Int(Int::U64); 8]);
        Ty::Tuple(vec![Ty::Int(Int::U64), Ty::Array(Box::new(row), n)])
    };
    let mut m = base();
    m.func("rows", rows(), false, |f| {
        let given = f.param("given", rows(), Pass::Value)?;
        let mut b = f.body();
        for _ in 0..40 {
            let more = given.get().field(0)?.wrapping_add(V::u64(1))?;
            b.assign(given.place().field(0)?, more)?;
        }
        b.ret(given.get())
    })
    .unwrap();
    m.func("successors", U32, true, |f| {
        f.param("s", state(), Pass::Ref)?;
        let mut b = f.body();
        let row = V::tuple(vec![V::u64(0); 8]);
        let set = b.let_val("set", V::tuple(vec![V::u64(0), V::fill(row, n)]))?;
        for _ in 0..4 {
            let next = b.let_val("next", b.call("rows", vec![StagedArg::local_ref(&set)])?)?;
            b.assign_local(&set, next.get())?;
        }
        let at = set.get().field(0)?;
        let x = b.let_val("x", set.get().field(1)?.index(at.rem_trunc(V::u64(n))?)?)?;
        b.ret(x.get().field(3)?.cast(Int::U32)?)
    })
    .unwrap();
    let m = warpspec_lir::verify(m.finish().unwrap()).expect("a well-formed module");
    ModelImage::compile(&m, false).unwrap().code_size()
}

#[test]
fn the_code_that_moves_a_value_does_not_grow_with_it() {
    let (small, large) = (handed_on(32), handed_on(160));
    assert!(large <= small + 256, "{small} and {large} bytes of code");
}
