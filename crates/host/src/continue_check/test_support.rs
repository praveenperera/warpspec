//! An ordered Init writes 5 before x = 0, then 6 before x = 1. Next only reads it
use super::*;
use crate::generated::{Fault, InitEffects, InitReplay, LiveMeta, ModelCode, SpecMeta, Stage, rt_begin};
use crate::rt::{self, RecoveryEffects, RuntimeMeta};
use crate::trace::Val;

struct InitOnly<const OVERFLOW: bool>;

const ERROR: u32 = warpspec_abi::INV_EVAL_ERROR | 1;

impl<const OVERFLOW: bool> Spec for InitOnly<OVERFLOW> {
    const W: usize = 1;
    type St = [u64; 1];
    type Fp = u64;

    fn meta() -> &'static SpecMeta {
        static META: SpecMeta = SpecMeta {
            name: "InitOnly",
            code: ModelCode::Generated(b"InitOnly"),
            check_deadlock: false, symmetry: false, view: false, dense_key_bits: 0,
            init_generated: 2, init_error: None, init_replay: InitReplay::Indexed(&[0, 1]),
            init_pruned: &[], pruned_checks: true,
            invariant_names: &["Inv"], inv_one_code: false,
            var_names: &["x"], slot_names: &["Step"], tlc_action_ids: &[0],
            live: LiveMeta {
                on: false, state_atoms: 0, step_atoms: 0, atom_names: &[], fair: &[], init: &[],
                action: &[], checks: &[], tableau: None, solutions: &[], safety_sinks: &[],
            },
            intern: None, labels_each_copy: true,
            runtime: Some(RuntimeMeta {
                one_worker: false, prints: false,
                recovery: Some(RecoveryEffects { seeds: 0, init_reads: false, through: &[] }),
                start: || {
                    rt::reg_set(true, 0, 1, 5);
                    rt::reg_set(true, 1, 1, 6);
                },
            }),
        };
        &META
    }

    fn init() -> &'static [Self::St] { &[[0], [1]] }
    fn load(w: &[u64]) -> Self::St { [w[0]] }
    fn invariants_hold(s: &Self::St) -> u32 {
        assert_eq!(rt::reg_get(0, 1), if s[0] == 0 { 5 } else { 6 });
        0
    }
    fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
        assert_eq!(rt::reg_get(0, 1), 6);
        match s[0] {
            0 => 0,
            1 | 2 => { sink.generated(); sink.emit(&[s[0] + 1]); 1 }
            _ if OVERFLOW => { sink.overflow(); 0 }
            _ => { sink.generated(); sink.pruned(ERROR); 1 }
        }
    }
    fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
        if matches!(s[0], 1 | 2) { f(0, &[s[0] + 1]); }
    }
    fn traced_pruned(s: &Self::St, f: &mut dyn FnMut(u32, u32, &[u64])) {
        if s[0] == 3 && !OVERFLOW && rt::reg_get(0, 1) == 6 { f(0, ERROR, &[4]); }
    }
    fn overflow_action(s: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
        (s[0] == 3 && OVERFLOW && rt::reg_get(0, 1) == 6).then_some(OverflowAction::Slot {
            slot: 0, fault: Fault::Eval, site: Some(0), stage: Stage::Next,
        })
    }
    fn fingerprint(s: &Self::St) -> u64 { s[0] + 1 }
    fn fingerprint_hi(s: &Self::St) -> u64 { Self::fingerprint(s) }
    fn fp(s: &Self::St) -> u64 { Self::fingerprint(s) }
    fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out> { Some(v.run()) }
    fn slot_of(fp: u64, cap: u64) -> u64 { fp % cap }
    fn decode_var(s: &Self::St, _: usize) -> Result<Val> { Ok(Val::Int(s[0] as i64)) }
    fn fmt_var(s: &Self::St, _: usize, out: &mut String) -> Result<()> { out.push_str(&s[0].to_string()); Ok(()) }
    fn decode_pruned_var(_: &Self::St, _: u32, it: &[u64], i: usize) -> Result<Val> { Self::decode_var(&Self::load(it), i) }
    fn fmt_pruned_var(_: &Self::St, _: u32, it: &[u64], i: usize, out: &mut String) -> Result<()> { Self::fmt_var(&Self::load(it), i, out) }
    fn decode_init_pruned_var(_: usize, _: usize) -> Result<Val> { unreachable!() }
    fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> { unreachable!() }
    fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<Val> { unreachable!() }
    fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 { 0 }
    fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 { 0 }
    fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 { 0 }
    fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> { None }
    fn step_fault(_: &Self::St, _: &Self::St) -> u32 { 0 }
    fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 { 0 }
}

#[test]
fn continue_replays_init_per_attempt_and_reads_its_last_write_on_steps() {
    let _runtime = rt::test_support::runtime_alone();
    for limit in [2, 100] {
        let args = TraceArgs { trace: true, no_trace: false, trace_limit: limit, counterexample: false, max_set_size: 100 };
        let size = Sizing::Fixed(1024);
        rt_begin::<InitOnly<false>>(1, InitEffects::InOrder).unwrap();
        let v = run::<InitOnly<false>>(false, 1, &size, args, false).unwrap();
        assert_eq!(v["violations"][0]["trace_error"].is_string(), limit == 2, "{v}");
        assert_eq!(v["distinct"], 4, "{v}");
        assert_eq!(v["violations"][0]["pruned_state"]["tla"]["x"], "4", "{v}");
        assert_eq!(rt::reg_get(0, 1), 6);
        rt_begin::<InitOnly<true>>(1, InitEffects::InOrder).unwrap();
        let v = run::<InitOnly<true>>(false, 1, &size, args, false).unwrap();
        assert_eq!(v["violations"][0]["trace_error"].is_string(), limit == 2, "{v}");
        assert_eq!(v["distinct"], 4, "{v}");
        assert_eq!(v["violations"][0]["violation"]["kind"], "evaluation error", "{v}");
        assert_eq!(rt::reg_get(0, 1), 6);
    }
}
