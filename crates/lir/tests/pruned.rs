//! The lowering that keeps the checks on pruned states: the trace module's decoders lower,
//! and the interpreter runs them as the generated Rust does

use warpspec_lir::interp::{Error, Interp, Sink, Value};
use warpspec_lir::ir::{HostFn, Int, Module, VisitOp};

fn model(name: &str) -> String {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    std::fs::read_to_string(root.join(format!("model/gen/{name}.rs"))).expect("read the model")
}

/// Records the visitor calls a decoder makes
struct Calls<'a>(Vec<VisitOp>, &'a [String]);

impl Sink for Calls<'_> {
    fn generated(&mut self) {}
    fn overflow(&mut self) {}
    fn emit(&mut self, _: Value) {}
    fn pruned(&mut self, _: u32) {}

    fn visit(&mut self, f: HostFn, args: &[Value]) -> Result<(), Error> {
        let int = || match args.first() {
            Some(Value::Int(_, v)) => *v,
            _ => panic!("{f:?} of {args:?}"),
        };
        let s = || self.1[int() as usize].clone();
        let op = match f {
            HostFn::VisitInt => VisitOp::Int(int() as i64),
            HostFn::VisitString => VisitOp::String(s()),
            HostFn::VisitModelValue => VisitOp::ModelValue(s()),
            HostFn::VisitField => VisitOp::Field(s()),
            HostFn::VisitOpen => VisitOp::Open(int() as u32),
            HostFn::VisitClose => VisitOp::Close,
            f => panic!("{f:?}"),
        };
        self.0.push(op);
        Ok(())
    }
}

/// The visitor calls `pruned_var` makes for variable `i` of the successor slot `k` builds from
/// the initial state, the cursor unused
fn decode(name: &str, k: u32, i: usize) -> Vec<VisitOp> {
    let m = warpspec_lir::rust::lower_checking_pruned(&model(name)).expect("lowers");
    let t = m
        .pruned_trace
        .clone()
        .expect("decoders")
        .expect("decoders lower");
    let run = Module {
        funcs: m.funcs.iter().chain(&t.funcs).cloned().collect(),
        pruned_trace: None,
        ..m.clone()
    };
    let words = m.meta.words as usize;
    let f = run.func("pruned_var").expect("pruned_var");
    let ty = |n: usize| f.locals[f.params[n].local.0 as usize].ty.clone();
    let arr = |n: usize, xs: &[u64]| match ty(n) {
        warpspec_lir::ir::Ty::Array(_, len) => Value::Array(
            (0..len as usize)
                .map(|j| Value::Int(Int::U64, i128::from(xs.get(j).copied().unwrap_or(0))))
                .collect(),
        ),
        t => panic!("{t:?}"),
    };
    let int = |n: usize, v: u64| match ty(n) {
        warpspec_lir::ir::Ty::Int(it) => Value::Int(it, i128::from(v)),
        t => panic!("{t:?}"),
    };
    let mut args = vec![
        arr(0, &m.meta.init[..words]),
        int(1, u64::from(k)),
        arr(2, &[]),
        int(3, i as u64),
    ];
    let mut calls = Calls(Vec::new(), &t.strings);
    Interp::new(&run)
        .expect("interp")
        .call("pruned_var", &mut args, Some(&mut calls))
        .expect("decodes");
    calls.0
}

#[test]
fn trace_pruned_decoders_run() {
    use VisitOp::*;
    // Up(2) from x = 0: x' = 2, pair' = {2, 0}, r' = [a |-> 2, b |-> "lo"]
    assert_eq!(decode("trace_pruned", 1, 0), [Int(2)]);
    assert_eq!(
        decode("trace_pruned", 1, 1),
        [Open(0), Int(0), Int(2), Close]
    );
    assert_eq!(
        decode("trace_pruned", 1, 2),
        [
            Open(2),
            Field("a".into()),
            Int(2),
            Field("b".into()),
            String("lo".into()),
            Close
        ]
    );
}

#[test]
fn init_pruned_decoders_lower() {
    let m = warpspec_lir::rust::lower_checking_pruned(&model("trace_pruned_init")).expect("lowers");
    let t = m.pruned_trace.expect("decoders").expect("decoders lower");
    assert_eq!(m.meta.init_pruned, [1]);
    assert_eq!(t.init, [((0, 0), vec![VisitOp::Int(3)])]);
}
