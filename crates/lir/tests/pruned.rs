//! The lowering that keeps the checks on pruned states: the trace module's decoders lower,
//! and the interpreter runs them as the generated Rust does

#[path = "support/pipeline_fixtures.rs"]
pub mod fixtures;

use warpspec_abi::check_order::PrunedCheck;
use warpspec_abi::{BuildOutcome, FaultCause};
use warpspec_lir::interp::{Error, Interp, Sink, Value};
use warpspec_lir::ir::{HostFn, Int, Module, VisitOp};

use fixtures::module as model;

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
/// the state the slots of `path` lead to from the initial state, the cursor unused
fn decode(name: &str, path: &[u32], k: u32, i: usize) -> Vec<VisitOp> {
    let m = model(name);
    let t = m
        .pruned_trace
        .clone()
        .expect("decoders")
        .expect("decoders lower");
    let run = Module {
        funcs: m.funcs.iter().chain(&t.funcs).cloned().collect(),
        pruned_trace: None,
        ..m.module().clone()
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
    let mut state = arr(0, &m.meta.init[..words]);
    for &slot in path {
        let mut args = vec![
            state.clone(),
            arr(0, &[]),
            Value::Int(Int::U32, slot.into()),
            arr(2, &[]),
        ];
        let built = Interp::new(&run)
            .expect("interp")
            .call("build", &mut args, None)
            .expect("builds");
        let Value::Int(Int::U32, packed) = built else {
            panic!("build gives {built:?}")
        };
        let packed = u32::try_from(packed).expect("a packed build");
        assert_eq!(warpspec_abi::build_outcome(packed), BuildOutcome::Built);
        state = args.swap_remove(1);
    }
    let mut args = vec![state, int(1, u64::from(k)), arr(2, &[]), int(3, i as u64)];
    let mut calls = Calls(Vec::new(), &t.strings);
    Interp::new(&run)
        .expect("interp")
        .call("pruned_var", &mut args, Some(&mut calls))
        .expect("decodes");
    calls.0
}

#[test]
fn pruned_module_error_keeps_the_second_property_index() {
    let m = model("pruned_module");
    let zero = Value::Array(vec![Value::int(Int::U64, 0)]);
    let mut args = [zero.clone(), Value::int(Int::U32, 0), zero];
    let code = Interp::new(&m)
        .unwrap()
        .call("pruned", &mut args, None)
        .unwrap()
        .bits()
        .unwrap();
    assert_eq!(
        PrunedCheck::parse(u32::try_from(code).unwrap()),
        PrunedCheck::Property {
            index: 1,
            error: Some(FaultCause::ModuleError),
        }
    );
    assert_eq!(decode("pruned_module", &[], 0, 0), [VisitOp::Int(1)]);
}

#[test]
fn pruned_property_distinguishes_assert_from_evaluation_error() {
    let m = model("pruned_checks_order");
    let it = Interp::new(&m).unwrap();
    // slot one generates x = 1 from x = 0, before the action constraint prunes it
    let zero = Value::Array(vec![Value::int(Int::U64, 0)]);
    let mut args = [zero.clone(), Value::int(Int::U32, 1), zero];
    let code = it.call("pruned", &mut args, None).unwrap().bits().unwrap();
    assert_eq!(
        PrunedCheck::parse(u32::try_from(code).unwrap()),
        PrunedCheck::Property {
            index: 0,
            error: Some(FaultCause::AssertFalse),
        }
    );
    assert_eq!(decode("pruned_checks_order", &[], 1, 0), [VisitOp::Int(1)]);
}

#[test]
fn trace_pruned_decoders_run() {
    use VisitOp::*;
    // Up(2) twice from x = 0: x' = 4, pair' = {4, 2}, r' = [a |-> 4, b |-> "hi"], which
    // CONSTRAINT prunes
    assert_eq!(decode("trace_pruned", &[1], 1, 0), [Int(4)]);
    assert_eq!(
        decode("trace_pruned", &[1], 1, 1),
        [Open(0), Int(2), Int(4), Close]
    );
    assert_eq!(
        decode("trace_pruned", &[1], 1, 2),
        [
            Open(2),
            Field("a".into()),
            Int(4),
            Field("b".into()),
            String("hi".into()),
            Close
        ]
    );
}

/// The successor `CONSTRAINT` keeps is no pruned one, so the decoder names a string past its
/// table in its place, which a reader refuses
#[test]
fn a_kept_successor_has_no_pruned_decoding() {
    let m = model("trace_pruned");
    let decoder = warpspec_lir::pruned::Decoder::new(&m).expect("decoder");
    let init = &m.meta.init[..m.meta.words as usize];
    assert!(decoder.successor_var(init, 1, &[0], 0).is_err());
}

#[test]
fn init_pruned_decoders_lower() {
    let m = model("trace_pruned_init");
    let t = m
        .pruned_trace
        .clone()
        .expect("decoders")
        .expect("decoders lower");
    assert_eq!(m.meta.checks.pruned_codes().unwrap().init, [1]);
    assert_eq!(t.init, [((0, 0), vec![VisitOp::Int(3)])]);
}
