//! Every kernel keeps what it found before a trap. The model is the one
//! `crates/lir/tests/trap_parity.rs` runs through the kernels of CUDA C++ and MSL: 0 steps to 1,
//! whose key traps

use super::*;
use warpspec_abi::TracedBuild;
use warpspec_abi::kernel::INV_KEY_TOP;
use warpspec_abi::kernel::cuda::{
    FLAG_CSET, FLAG_DEADLOCK, R_EDGES, R_ERR, R_STATES, R_WORDS, ST_ADDED, ST_ERR, ST_INV, ST_WORDS,
};

#[path = "../../../lir/tests/support/trap_order.rs"]
mod trap_order;
#[path = "../../../lir/tests/support/trapped_key.rs"]
mod trapped_key;

const TABLE: u64 = 1024;

/// Buckets of the compact set
const BUCKETS: u64 = 16;

fn program() -> Ptx {
    ptx(&verify(trapped_key::module(false)).expect("a verdict module"))
}

fn stats(mc: &mut Machine) -> u64 {
    mc.mem.buffer(ST_WORDS as u64)
}

fn slot_of(key: u64, cap: u64) -> u64 {
    ((key >> 32) * cap) >> 32
}

#[test]
fn searches_stop_at_a_state_without_a_key() {
    let p = program();
    assembles(&p, "trapped-key");
    let mut mc = Machine::new(&p);
    let (cur, next, len) = (mc.mem.buffer(1), mc.mem.buffer(4), mc.mem.buffer(1));
    let (table, st) = (mc.mem.buffer(TABLE), stats(&mut mc));
    let args = [cur, 1, next, len, 4, table, TABLE, st, 0, 0];
    mc.launch("ws_seed", &args, 1).expect("the seed runs");
    let counts = |mc: &Machine| {
        let st = &mc.mem.words(st, ST_WORDS as u64)[..];
        (st[ST_ERR], st[ST_ADDED], mc.mem.words(len, 1)[0])
    };
    assert_eq!(counts(&mc), (0, 1, 1));
    let held = mc.mem.words(table, TABLE);
    let init = slot_of(trapped_key::COLLIDING_KEY, TABLE) as usize;
    assert_eq!(held[init], trapped_key::COLLIDING_KEY);

    mc.mem.zero(len, 1);
    mc.launch("ws_expand", &args, 1).expect("the expand runs");
    assert_eq!(counts(&mc), (ERR_ENCODING, 1, 0));
    assert_eq!(mc.mem.words(table, TABLE), held);
}

/// The compact and spilled searches' kernels record the encoding error and keep neither the
/// state nor a key for it
#[test]
fn compact_searches_stop_at_a_state_without_a_key() {
    let p = program();
    let mut mc = Machine::new(&p);
    let set_words = BUCKETS * warpspec_abi::kernel::CSET_WORDS as u64;
    let (bad, next, len) = (mc.mem.buffer(1), mc.mem.buffer(4), mc.mem.buffer(1));
    let set = mc.mem.buffer(set_words);
    mc.mem.write_words(bad, &[1]);
    let err = |mc: &Machine, st: u64| mc.mem.words(st, ST_WORDS as u64)[..][ST_ERR];

    let st = stats(&mut mc);
    let args = [bad, 1, next, len, 4, set, BUCKETS, st];
    mc.launch("ws_filter", &args, 1).expect("the filter runs");
    assert_eq!((err(&mc, st), mc.mem.words(len, 1)[0]), (ERR_ENCODING, 0));

    let st = stats(&mut mc);
    let args = [bad, 1, set, BUCKETS, st];
    mc.launch("ws_vinsert", &args, 1).expect("the insert runs");
    assert_eq!(mc.mem.words(st, 4), [0, 0, 0, ERR_ENCODING]);
    assert!(mc.mem.words(set, set_words).iter().all(|&w| w == 0));

    const UNWRITTEN: u64 = 7;
    for (state, want) in [
        (0, (0, trapped_key::COLLIDING_KEY)),
        (1, (ERR_ENCODING, UNWRITTEN)),
    ] {
        let (st, out) = (stats(&mut mc), mc.mem.buffer(1));
        mc.mem.write_words(out, &[UNWRITTEN]);
        mc.mem.write_words(bad, &[state]);
        mc.launch("ws_fingerprints", &[bad, 1, out, st], 1)
            .expect("the fingerprints run");
        assert_eq!((err(&mc, st), mc.mem.words(out, 1)[0]), want);
    }
}

/// The ordered expansion, which a VIEW compiles, over either visited set
#[test]
fn ordered_expansion_stops_at_a_state_without_a_key() {
    let mut m = trapped_key::module(false);
    m.meta.view = true;
    let p = ptx(&verify(m).expect("a verdict module"));
    let mut mc = Machine::new(&p);
    for (flags, cap) in [(0, TABLE), (FLAG_CSET, BUCKETS)] {
        let st = stats(&mut mc);
        let [cur, len] = [1, 1].map(|n| mc.mem.buffer(n));
        let [cand, fps, keys] = [4, 4, 4].map(|n| mc.mem.buffer(n));
        let visited = mc.mem.buffer(TABLE);
        let args = [cur, 0, 1, cand, fps, keys, len, 4, visited, cap, st, flags];
        mc.launch("ws_expand_sym", &args, 1).expect("it runs");
        let err = mc.mem.words(st, ST_WORDS as u64)[..][ST_ERR];
        assert_eq!((err, mc.mem.words(len, 1)[0]), (ERR_ENCODING, 0));
    }
}

/// The counterexample kernels give the state the code the host refuses before it looks the
/// key up
#[test]
fn traces_mark_a_state_without_a_key() {
    let p = program();
    let mut mc = Machine::new(&p);
    let low = |mc: &Machine, a: u64| mc.mem.words(a, 1)[0] as u32;
    let b: Vec<u64> = (0..14).map(|_| mc.mem.buffer(4)).collect();
    let [cur, first, words, fp, code, slot, ..] = b[..] else {
        unreachable!("14 buffers");
    };
    let args = [
        cur, 1, first, words, fp, code, slot, first, b[6], b[7], b[8], b[9],
    ];
    mc.launch("ws_tr_emit", &args, 1).expect("the emit runs");
    assert_eq!((low(&mc, words), low(&mc, code)), (1, INV_OVERFLOW));

    let (outcome, inv) = (b[10], b[11]);
    let args = [
        cur, 1, first, slot, b[6], outcome, code, b[7], b[8], words, fp, inv,
    ];
    mc.launch("ws_tr_ordered", &args, 1)
        .expect("the ordered walk runs");
    let kept = TracedBuild::Kept.as_wire();
    assert_eq!((low(&mc, outcome), low(&mc, inv)), (kept, INV_OVERFLOW));

    mc.mem.write_words(b[12], &[1]);
    mc.launch("ws_tr_eval", &[b[12], 1, fp, b[13]], 1)
        .expect("the eval runs");
    assert_eq!(low(&mc, b[13]), INV_OVERFLOW);
}

/// The liveness recording stops too, and a trapped initial state carries the code the host
/// refuses
#[test]
fn liveness_recording_stops_at_a_state_without_a_key() {
    let m = verify(trapped_key::module(true)).expect("a verdict module");
    let p = crate::live::module(&m, Target::new(89).unwrap()).expect("the liveness kernels");
    assembles(&p, "trapped-key-live");
    let mut mc = Machine::new(&p);
    let table = mc.mem.buffer(TABLE);
    let b: Vec<u64> = (0..7).map(|_| mc.mem.buffer(TABLE)).collect();
    let [ids, states, sbits, src, dst, ebits, init_err] = b[..] else {
        unreachable!("7 buffers");
    };
    let ctl = mc.mem.buffer(R_WORDS as u64);
    mc.mem.write_words(states, &[0, 1]);
    mc.mem.write_words(ctl + R_STATES.offset(), &[1]);
    let args = |n: u64, last: u64| {
        [
            table, TABLE, ids, states, sbits, src, dst, ebits, ctl, 4, 4, 0, n, last,
        ]
    };
    let control = |mc: &Machine| {
        let c = &mc.mem.words(ctl, R_WORDS as u64)[..];
        (c[R_ERR], c[R_STATES], c[R_EDGES])
    };
    mc.launch(crate::live::SEED, &args(1, init_err), 1)
        .expect("the seed runs");
    assert_eq!(control(&mc), (0, 1, 0));
    mc.launch(crate::live::EXPAND, &args(1, 0), 1)
        .expect("the expand runs");
    assert_eq!(control(&mc), (ERR_ENCODING, 1, 0));

    mc.mem.zero(table, TABLE);
    mc.mem.zero(ctl, R_WORDS as u64);
    mc.launch(crate::live::SEED, &args(2, init_err), 2)
        .expect("the seed runs");
    assert_eq!(control(&mc).0, ERR_ENCODING);
    // three u32s a state: the second's last one is its invariant code
    let code = (mc.mem.words(init_err, 3)[2] >> 32) as u32;
    assert_eq!(code, INV_OVERFLOW);
}

/// Two ends in one level, in either order: the search stops with every one's bit, never passing,
/// and the ordered records say of each state what it came to, so the host takes the first as TLC
/// does
#[test]
fn a_trap_hides_no_violation_and_passes_for_none() {
    use trap_order::{End, LEVELS, parent};
    let p = ptx(&verify(trap_order::module(parent(LEVELS[0]))).expect("a verdict module"));
    assembles(&p, "trap-order");
    for pair in LEVELS {
        let mut mc = Machine::new(&p);
        let (cur, next, len) = (mc.mem.buffer(1), mc.mem.buffer(4), mc.mem.buffer(1));
        let (table, st) = (mc.mem.buffer(TABLE), stats(&mut mc));
        mc.mem.write_words(cur, &[parent(pair)]);
        mc.launch(
            "ws_expand",
            &[cur, 1, next, len, 4, table, TABLE, st, 0, 0],
            1,
        )
        .expect("the expand runs");
        let found = &mc.mem.words(st, ST_WORDS as u64)[..];
        let (err, code) = End::level(pair);
        let key = match code {
            0 => 0,
            code => u64::from(INV_KEY_TOP - code),
        };
        assert_eq!((found[ST_ERR], found[ST_INV]), (err, key), "{pair:?}");

        let first = mc.mem.buffer(1);
        let b: Vec<u64> = (0..9).map(|_| mc.mem.buffer(4)).collect();
        let [slot, copy, outcome, code, site, cursor, words, fp, inv] = b[..] else {
            unreachable!("9 buffers");
        };
        let args = [
            cur, 1, first, slot, copy, outcome, code, site, cursor, words, fp, inv,
        ];
        mc.launch("ws_tr_ordered", &args, 1)
            .expect("the ordered walk runs");
        let two = |a: u64| {
            let w = mc.mem.words(a, 1)[0];
            [w as u32, (w >> 32) as u32]
        };
        assert_eq!(two(outcome), [TracedBuild::Kept.as_wire(); 2], "{pair:?}");
        let codes = two(inv);
        assert_eq!(codes, pair.map(End::code), "{pair:?}");
        let host = codes.into_iter().find(|&c| c != 0);
        assert_eq!(host, Some(End::first(pair).code()), "{pair:?}");
    }
}

/// A step that traps keeps no successor, and the trace walk gives the count the host refuses to
/// lay out
#[test]
fn a_step_that_traps_is_no_deadlock_and_no_trace() {
    let m = trap_order::module(trap_order::NO_STEP);
    let p = ptx(&verify(m).expect("a verdict module"));
    let mut mc = Machine::new(&p);
    let (cur, next, len) = (mc.mem.buffer(1), mc.mem.buffer(4), mc.mem.buffer(1));
    let (table, st) = (mc.mem.buffer(TABLE), stats(&mut mc));
    mc.mem.write_words(cur, &[trap_order::NO_STEP]);
    let args = [cur, 1, next, len, 4, table, TABLE, st, 0, FLAG_DEADLOCK];
    mc.launch("ws_expand", &args, 1).expect("the expand runs");
    let err = mc.mem.words(st, ST_WORDS as u64)[..][ST_ERR];
    assert_eq!((err, mc.mem.words(len, 1)[0]), (ERR_ENCODING, 0));

    let b: Vec<u64> = (0..5).map(|_| mc.mem.buffer(1)).collect();
    let args = [cur, 1, b[0], b[1], b[2], b[3], b[4]];
    mc.launch("ws_tr_count", &args, 1).expect("the count runs");
    assert_eq!(mc.mem.words(b[1], 1)[0] as u32, warpspec_abi::SATURATED);
}

/// An atom that traps gives the one code the host never reads as an atom's error
#[test]
fn liveness_atoms_report_a_trap() {
    use warpspec_lir::ir::{BinOp, Expr, ExprKind, Liveness, Stmt, Ty};
    use warpspec_lir::meta::LIVE_TRAPPED;
    let word = Ty::Int(Int::U64);
    let mut m = trapped_key::module(true);
    let Liveness::Lowered(live) = &mut m.live else {
        panic!("a liveness pass");
    };
    for f in &mut live.funcs {
        let of = |ty: &Ty, kind| Expr {
            ty: ty.clone(),
            kind,
        };
        let state = Ty::Array(Box::new(word.clone()), 1);
        let s = of(&state, ExprKind::Local(f.params[0].local));
        let first = Box::new(of(&word, ExprKind::Int(0)));
        let x = of(&word, ExprKind::Index(Box::new(s), first));
        let sixty = Box::new(of(&word, ExprKind::Int(60)));
        let q = ExprKind::Binary(BinOp::Div, sixty, Box::new(x));
        f.body.stmts.insert(0, Stmt::Expr(of(&word, q)));
    }
    let m = verify(m).expect("a verdict module");
    let p = crate::live::module(&m, Target::new(89).unwrap()).expect("the liveness kernels");
    let mut mc = Machine::new(&p);
    let b: Vec<u64> = (0..8).map(|_| mc.mem.buffer(TABLE)).collect();
    let ctl = mc.mem.buffer(R_WORDS as u64);
    let args = [
        b[0], TABLE, b[1], b[2], b[3], b[4], b[5], b[6], ctl, 4, 4, 0, 1, b[7],
    ];
    mc.launch(crate::live::SEED, &args, 1)
        .expect("the seed runs");
    let codes = mc.mem.words(b[7], 1)[0];
    assert_eq!(
        [codes as u32, (codes >> 32) as u32],
        [LIVE_TRAPPED; 2],
        "the state's atoms, then those of an initial state"
    );
}
