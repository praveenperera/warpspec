//! A state with more successors than a fresh buffer has room for makes the compiled code grow
//! the buffer mid-call, which must keep every state and, with every successor kept, record no
//! event stream

use warpspec_cranelift::{CompiledModel, StateBuf};

/// More than the 64 states a fresh buffer holds, so the code grows it twice
const FANOUT: u64 = 200;

fn fanout() -> warpspec_lir::VerifiedModule {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal as V},
        ir::{Int, Pass, Ty},
    };
    let mut m = warpspec_gen::fixtures::width(1).into_module();
    let mut b = ModuleBuilder::new();
    b.set_init(1, vec![0], 1);
    b.func("successors", Ty::Int(Int::U32), true, |f| {
        let s = f.param("s", Ty::Array(Box::new(Ty::Int(Int::U64)), 1), Pass::Ref)?;
        let mut b = f.body();
        let x = s.get().index(V::u64(0))?;
        b.guard(x.clone().eq(V::u64(0))?, |b| b.ret(V::u32(0)))?;
        for i in 0..FANOUT {
            b.sink_generated()?;
            b.sink_emit(V::fill(x.clone().wrapping_add(V::u64(i))?, 1))?;
        }
        b.ret(V::u32(FANOUT as u32))
    })
    .unwrap();
    *m.funcs.iter_mut().find(|f| f.name == "successors").unwrap() =
        b.finish().unwrap().funcs.remove(0);
    warpspec_lir::verify(m).expect("a well-formed module")
}

/// The states in `buf`, as their one word
fn states(buf: &StateBuf) -> Vec<u64> {
    buf.states().map(|s| s[0]).collect()
}

#[test]
fn a_wide_fanout_grows_the_buffer() {
    let m = fanout();
    let want: Vec<u64> = (0..FANOUT).collect();
    let model = CompiledModel::compile(&m).unwrap_or_else(|e| panic!("{e}"));
    let mut buf = StateBuf::new(1);
    // twice, so the second call starts from the buffer the first grew
    for _ in 0..2 {
        buf.clear();
        assert_eq!(model.successors(&[0], &mut buf), FANOUT as u32);
        assert_eq!(states(&buf), want);
        assert_eq!(buf.generated_count(), FANOUT);
        assert!(buf.events().is_empty());
    }
}
