//! A value of many scalars keeps its parts through every position an expression can have, and a
//! copy of it is its own. Each width is tried on both sides of the size held in variables

#[path = "support/ir.rs"]
pub mod ir;

use warpspec_cranelift::{CompiledModel, StateBuf};
use warpspec_lir::{
    analysis::{CallMode, call_modes},
    build::{BlockBuilder, BuildResult, StagedArg as A, StagedVal as V},
    ir::{Int, Pass, Ty},
};

const U: Ty = Ty::Int(Int::U64);

/// A count with `n` words, and `n` flags, whose bytes end inside a word
fn wide(n: u64) -> Ty {
    Ty::Tuple(vec![
        U,
        Ty::Array(Box::new(U), n),
        Ty::Array(Box::new(Ty::Bool), n + 3),
    ])
}

/// What `start` and `turned` give, in Rust
#[derive(Clone)]
struct Wide(u64, Vec<u64>, Vec<bool>);

impl Wide {
    fn start(n: u64, x: u64) -> Self {
        Self(
            x,
            (0..n).map(|k| x.wrapping_mul(k + 1)).collect(),
            (0..n + 3).map(|k| k % 3 == x % 3).collect(),
        )
    }

    fn turned(&self, by: u64) -> Self {
        let mut t = self.clone();
        t.0 = t.0.wrapping_add(by);
        let last = t.1.len() - 1;
        t.1[last] = t.1[0].wrapping_add(by);
        t.1[0] = self.1[last];
        let last = t.2.len() - 1;
        t.2[last] = !t.2[0];
        t
    }

    fn digest(&self) -> u64 {
        let words = (self.1.iter()).fold(self.0, |h, x| h.wrapping_mul(31).wrapping_add(*x));
        (self.2.iter()).fold(words, |h, x| h.wrapping_mul(3).wrapping_add(u64::from(*x)))
    }
}

/// `v` with its ends changed, as [`Wide::turned`], through a parameter the callee may write
fn turn(b: &mut BlockBuilder<'_, '_>, mode: CallMode, v: V, by: V) -> BuildResult<V> {
    let by = match mode {
        CallMode::Outlined => A::value(by),
        // a function that takes a reference is no function of its own
        CallMode::Inline => A::local_ref(&b.let_val("by", by)?),
    };
    b.call("turned", vec![A::value(v), by])
}

/// The digests of wide values that each took another way, for a state of one word
fn model(n: u64, mode: CallMode) -> warpspec_lir::VerifiedModule {
    let mut m = ir::base();
    m.func("turned", wide(n), false, |f| {
        let v = f.param("v", wide(n), Pass::Value)?;
        let by = f.param(
            "by",
            U,
            match mode {
                CallMode::Outlined => Pass::Value,
                CallMode::Inline => Pass::Ref,
            },
        )?;
        let mut b = f.body();
        let first = b.let_val("first", v.get().field(1)?.index(V::u64(0))?)?;
        let last = b.let_val("last", v.get().field(1)?.index(V::u64(n - 1))?)?;
        let mut pad = V::u64(0);
        for _ in 0..64 {
            pad = pad.wrapping_add(by.get())?;
        }
        let pad = b.let_val("pad", pad.wrapping_mul(V::u64(0))?)?;
        let count = v.get().field(0)?.wrapping_add(by.get())?;
        b.assign(v.place().field(0)?, count.wrapping_add(pad.get())?)?;
        b.assign(
            v.place().field(1)?.index(V::u64(n - 1))?,
            first.get().wrapping_add(by.get())?,
        )?;
        b.assign(v.place().field(1)?.index(V::u64(0))?, last.get())?;
        let flag = v.get().field(2)?.index(V::u64(0))?.logical_not()?;
        b.assign(v.place().field(2)?.index(V::u64(n + 2))?, flag)?;
        b.ret(v.get())
    })
    .unwrap();
    m.func("digest", U, false, |f| {
        let v = f.param("v", wide(n), Pass::Ref)?;
        let mut b = f.body();
        let h = b.let_val("h", v.get().field(0)?)?;
        b.for_range_val("k", V::u64(0), V::u64(n), |b, k| {
            let next = h.get().wrapping_mul(V::u64(31))?;
            b.assign_local(&h, next.wrapping_add(v.get().field(1)?.index(k)?)?)
        })?;
        b.for_range_val("k", V::u64(0), V::u64(n + 3), |b, k| {
            let flag = v.get().field(2)?.index(k)?.cast(Int::U64)?;
            b.assign_local(&h, h.get().wrapping_mul(V::u64(3))?.wrapping_add(flag)?)
        })?;
        b.ret(h.get())
    })
    .unwrap();
    m.func("successors", Ty::Int(Int::U32), true, |f| {
        let s = f.param("s", Ty::Array(Box::new(U), 1), Pass::Ref)?;
        let mut b = f.body();
        let x = b.let_val("x", s.get().index(V::u64(0))?)?.get();
        let start = b.let_val(
            "start",
            V::tuple(vec![
                x.clone(),
                V::fill(V::u64(0), n),
                V::fill(V::bool(false), n + 3),
            ]),
        )?;
        b.for_range_val("k", V::u64(0), V::u64(n), |b, k| {
            let at = start.place().field(1)?.index(k.clone())?;
            b.assign(at, x.clone().wrapping_mul(k.wrapping_add(V::u64(1))?)?)
        })?;
        b.for_range_val("k", V::u64(0), V::u64(n + 3), |b, k| {
            let at = start.place().field(2)?.index(k.clone())?;
            b.assign(
                at,
                k.rem_trunc(V::u64(3))?
                    .eq(x.clone().rem_trunc(V::u64(3))?)?,
            )
        })?;
        let odd = || x.clone().bit_and(V::u64(1))?.eq(V::u64(1));
        let call = |b: &mut BlockBuilder<'_, '_>, v: V, by: u64| turn(b, mode, v, V::u64(by));
        let mut out = Vec::new();
        let mut keep = |b: &mut BlockBuilder<'_, '_>, v: V| -> BuildResult<()> {
            let held = b.let_val("held", v)?;
            out.push(b.let_val("sum", b.call("digest", vec![A::local_ref(&held)])?)?);
            Ok(())
        };

        // a call of a call, whose argument stays as it was
        let once = call(&mut b, start.get(), 1)?;
        let twice = call(&mut b, once, 2)?;
        keep(&mut b, twice)?;
        keep(&mut b, start.get())?;
        // either side of a select, one of them a call
        let called = call(&mut b, start.get(), 3)?;
        keep(&mut b, V::select(odd()?, called, start.get())?)?;
        // a block with an exit from each branch, which changes the local it read
        let v = b.let_val("v", start.get())?;
        let old = b.expr_block(wide(n), |b, done| {
            let before = b.let_val("before", v.get())?;
            b.assign(v.place().field(0)?, V::u64(7))?;
            b.if_then(odd()?, |b| b.exit_val(done, before.get()))?;
            b.exit_val(done, v.get())
        })?;
        keep(&mut b, old)?;
        keep(&mut b, v.get())?;
        // a local assigned from a value made of itself, in a loop
        let turned = b.let_val("turned", start.get())?;
        b.for_range_val("i", V::u64(0), V::u64(3), |b, i| {
            let next = turn(b, mode, turned.get(), i)?;
            b.assign_local(&turned, next)
        })?;
        keep(&mut b, turned.get())?;
        // rows assigned to each other, and a row of a call's array
        let second = call(&mut b, start.get(), 4)?;
        let rows = b.let_val("rows", V::array(wide(n), vec![start.get(), second])?)?;
        let row = |i: V| rows.get().index(i);
        b.assign(
            rows.place().index(x.clone().bit_and(V::u64(1))?)?,
            row(V::u64(0))?,
        )?;
        keep(&mut b, row(V::u64(1))?)?;
        let words = call(&mut b, start.get(), 5)?.field(1)?;
        let parts = V::tuple(vec![V::u64(9), words, start.get().field(2)?]);
        keep(&mut b, parts)?;
        let source = call(&mut b, start.get(), 6)?;
        let picked = b.let_val("picked", source.field(1)?.index(x.rem_trunc(V::u64(n))?)?)?;

        b.sink_generated()?;
        let mut all = picked.get();
        for sum in out {
            all = all
                .wrapping_mul(V::u64(1_000_003))?
                .wrapping_add(sum.get())?;
        }
        b.sink_emit(V::fill(all, 1))?;
        b.ret(V::u32(1))
    })
    .unwrap();
    warpspec_lir::verify(m.finish().unwrap()).expect("a well-formed module")
}

fn wanted(n: u64, x: u64) -> u64 {
    let start = Wide::start(n, x);
    let odd = x & 1 == 1;
    let changed = Wide(7, start.1.clone(), start.2.clone());
    let fourth = start.turned(4);
    let fifth = start.turned(5);
    let parts = [
        start.turned(1).turned(2),
        start.clone(),
        if odd { start.turned(3) } else { start.clone() },
        if odd { start.clone() } else { changed.clone() },
        changed,
        start.turned(0).turned(1).turned(2),
        if odd { start.clone() } else { fourth },
        Wide(9, fifth.1, start.2.clone()),
    ];
    let picked = start.turned(6).1[usize::try_from(x % n).unwrap()];
    (parts.iter()).fold(picked, |h, v| {
        h.wrapping_mul(1_000_003).wrapping_add(v.digest())
    })
}

#[test]
fn a_wide_value_keeps_its_parts_wherever_it_goes() {
    for n in [2, 31, 32, 64, 65, 300] {
        for mode in [CallMode::Inline, CallMode::Outlined] {
            let module = model(n, mode);
            assert_eq!(call_modes(&module)["turned"], mode, "{n}");
            let compiled = CompiledModel::compile(&module).unwrap_or_else(|e| panic!("{e}"));
            for x in [0u64, 1, 5, u64::MAX] {
                let mut buf = StateBuf::new(1);
                assert_eq!(compiled.successors(&[x], &mut buf), 1);
                let want = wanted(n, x);
                assert_eq!(buf.states().next(), Some(&[want][..]), "{n} {mode:?} {x}");
            }
        }
    }
}

/// The Cranelift verifier of a debug build takes longer than the code it checks
#[cfg(not(debug_assertions))]
#[test]
fn a_wide_value_compiles_in_no_more_time_than_a_small_one() {
    let least = |n| {
        (0..3)
            .map(|_| {
                CompiledModel::compile(&model(n, CallMode::Outlined))
                    .unwrap()
                    .compile_time()
            })
            .min()
            .unwrap()
    };
    let (small, large) = (least(100), least(4_000));
    assert!(large < small * 4, "{small:?} for 100, {large:?} for 4,000");
}
