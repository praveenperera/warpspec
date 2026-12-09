//! Hand-compiled EWD998 (tlaplus/Examples specifications/ewd998/EWD998.tla)
//!
//! One `no_std` source shared by the cuda-oxide kernel crate and the CPU checker, so
//! both explore with the same successor function. A state packs into one u64:
//!
//! | bits   | field                                   |
//! |--------|-----------------------------------------|
//! | 0..5   | active[i], one bit per node             |
//! | 5..10  | color[i], 1 = "black"                   |
//! | 10..35 | counter[i], 5 bits each, offset 16      |
//! | 35..50 | pending[i], 3 bits each                 |
//! | 50..53 | token.pos                               |
//! | 53..60 | token.q, offset 64                      |
//! | 60     | token.color, 1 = "black"                |
//!
//! Supports N <= 5. The encoding is exact, so the u64 is its own fingerprint and the
//! distinct count has no collision term (TLC hashes to a 64-bit fingerprint instead)
#![allow(dead_code)]

pub const MAX_N: u32 = 5;
const ACT: u32 = 0;
const COL: u32 = 5;
const CNT: u32 = 10;
const PEN: u32 = 35;
const POS: u32 = 50;
const Q: u32 = 53;
const TCOL: u32 = 60;
const C_OFF: i32 = 16;
const Q_OFF: i32 = 64;
pub const C_MIN: i32 = -16;
pub const C_MAX_ENC: i32 = 15;
pub const P_MAX_ENC: u32 = 7;
pub const Q_MIN: i32 = -64;
pub const Q_MAX_ENC: i32 = 63;

/// Never a valid state: bit 63 is outside the encoding
pub const EMPTY: u64 = u64::MAX;

/// The model's constants: N and the bounds of StateConstraint
#[derive(Clone, Copy)]
pub struct Params {
    pub n: u32,
    pub cmax: i32,
    pub pmax: u32,
    pub qmax: i32,
}

impl Params {
    /// EWD998.cfg's StateConstraint: counter <= 3, pending <= 3, token.q <= 9
    pub const fn standard(n: u32) -> Self {
        Self { n, cmax: 3, pmax: 3, qmax: 9 }
    }
}

/// Receives what the next-state relation produces from one state
pub trait Sink {
    /// One successor produced by Next, before the state constraint
    fn generated(&mut self);
    /// A successor that satisfies StateConstraint
    fn emit(&mut self, s: u64);
    /// A field left its encodable range, so these params need a wider encoding
    fn overflow(&mut self);
}

#[inline(always)]
pub fn active(s: u64, i: u32) -> bool {
    (s >> (ACT + i)) & 1 != 0
}

#[inline(always)]
pub fn black(s: u64, i: u32) -> bool {
    (s >> (COL + i)) & 1 != 0
}

#[inline(always)]
pub fn counter(s: u64, i: u32) -> i32 {
    ((s >> (CNT + 5 * i)) & 31) as i32 - C_OFF
}

#[inline(always)]
pub fn pending(s: u64, i: u32) -> u32 {
    ((s >> (PEN + 3 * i)) & 7) as u32
}

#[inline(always)]
pub fn token_pos(s: u64) -> u32 {
    ((s >> POS) & 7) as u32
}

#[inline(always)]
pub fn token_q(s: u64) -> i32 {
    ((s >> Q) & 127) as i32 - Q_OFF
}

#[inline(always)]
pub fn token_black(s: u64) -> bool {
    (s >> TCOL) & 1 != 0
}

#[inline(always)]
fn put(s: u64, off: u32, width: u32, v: u64) -> u64 {
    let m = ((1u64 << width) - 1) << off;
    (s & !m) | ((v << off) & m)
}

#[inline(always)]
fn with_bit(s: u64, off: u32, b: bool) -> u64 {
    put(s, off, 1, b as u64)
}

#[inline(always)]
fn with_counter(s: u64, i: u32, c: i32) -> u64 {
    put(s, CNT + 5 * i, 5, (c + C_OFF) as u64)
}

#[inline(always)]
fn with_pending(s: u64, i: u32, p: u32) -> u64 {
    put(s, PEN + 3 * i, 3, p as u64)
}

#[inline(always)]
fn with_token(s: u64, pos: u32, q: i32, black: bool) -> u64 {
    let s = put(s, POS, 3, pos as u64);
    let s = put(s, Q, 7, (q + Q_OFF) as u64);
    with_bit(s, TCOL, black)
}

/// The initial state for one choice of active, color and token.pos (Init's \in clauses)
#[inline(always)]
pub fn init_state(p: &Params, active_bits: u32, color_bits: u32, pos: u32) -> u64 {
    let mut s = (active_bits as u64) | ((color_bits as u64) << COL);
    let mut i = 0;
    while i < p.n {
        s = with_counter(s, i, 0);
        i += 1;
    }

    with_token(s, pos, 0, true)
}

/// Number of initial states: [Node -> BOOLEAN] x [Node -> Color] x Node
pub fn init_count(p: &Params) -> u64 {
    (1u64 << p.n) * (1u64 << p.n) * p.n as u64
}

/// Initial state number k, for k < init_count
#[inline(always)]
pub fn init_nth(p: &Params, k: u64) -> u64 {
    let mask = (1u64 << p.n) - 1;
    let a = (k & mask) as u32;
    let c = ((k >> p.n) & mask) as u32;
    let pos = (k >> (2 * p.n)) as u32;
    init_state(p, a, c, pos)
}

/// Every successor of `s` under Next, in the order of its disjuncts
///
/// Only fields an action changes are checked against StateConstraint: `s` already
/// satisfies it, because TLC never explores a state outside the constraint
#[inline(always)]
pub fn successors<S: Sink>(s: u64, p: &Params, sink: &mut S) {
    let n = p.n;
    let pos = token_pos(s);
    let q = token_q(s);
    let tb = token_black(s);

    // System: InitiateProbe. TLC enumerates a disjunction inside an action as separate
    // branches, so each true disjunct of the guard yields the successor once more; doing
    // the same keeps "states generated" equal to TLC's
    if pos == 0 {
        let t = with_token(with_bit(s, COL, false), n - 1, 0, false);
        let hits = tb as u32 + black(s, 0) as u32 + (counter(s, 0) + q > 0) as u32;
        let mut k = 0;
        while k < hits {
            sink.generated();
            sink.emit(t);
            k += 1;
        }
    }

    // System: \E i \in Node \ {0} : PassToken(i); only i = token.pos is enabled
    if pos >= 1 && !active(s, pos) {
        sink.generated();
        let nq = q + counter(s, pos);
        let nb = black(s, pos) || tb;
        if nq <= p.qmax {
            if nq < Q_MIN {
                sink.overflow();
            } else {
                sink.emit(with_token(with_bit(s, COL + pos, false), pos - 1, nq, nb));
            }
        }
    }

    // Environment: \E i \in Node : SendMsg(i) \/ RecvMsg(i) \/ Deactivate(i)
    let mut i = 0;
    while i < n {
        let c = counter(s, i);
        let act = active(s, i);
        if act {
            let mut j = 0;
            while j < n {
                if j != i {
                    sink.generated();
                    let pj = pending(s, j) + 1;
                    if c < p.cmax && pj <= p.pmax {
                        sink.emit(with_pending(with_counter(s, i, c + 1), j, pj));
                    }
                }

                j += 1;
            }
        }

        let pi = pending(s, i);
        if pi > 0 {
            sink.generated();
            if c - 1 < C_MIN {
                sink.overflow();
            } else {
                let t = with_pending(with_counter(s, i, c - 1), i, pi - 1);
                sink.emit(with_bit(with_bit(t, COL + i, true), ACT + i, true));
            }
        }

        if act {
            sink.generated();
            sink.emit(with_bit(s, ACT + i, false));
        }

        i += 1;
    }
}

/// TerminationDetection /\ Inv /\ TypeOK from EWD998.cfg
#[inline(always)]
pub fn invariants_hold(s: u64, p: &Params) -> bool {
    let n = p.n;
    let pos = token_pos(s);
    let q = token_q(s);
    let tb = token_black(s);
    let mut b = 0i32;
    let mut csum = 0i32;
    let mut any_active = false;
    let mut tail = 0i32;
    let mut tail_passive = true;
    let mut head = 0i32;
    let mut head_black = false;
    let mut i = 0;
    while i < n {
        let c = counter(s, i);
        b += pending(s, i) as i32;
        csum += c;
        any_active |= active(s, i);
        if i > pos {
            tail += c;
            tail_passive &= !active(s, i);
        } else {
            head += c;
            head_black |= black(s, i);
        }

        i += 1;
    }

    // TypeOK: token.pos \in Node; the other fields hold by construction
    let type_ok = pos < n;
    let detected = pos == 0 && !tb && q + counter(s, 0) == 0 && !black(s, 0) && !active(s, 0);
    let termination = !any_active && b == 0;
    let p0 = b == csum;
    let p1 = tail_passive && if pos == n - 1 { q == 0 } else { q == tail };
    let p2 = head + q > 0;
    type_ok & (!detected | termination) & p0 & (p1 | p2 | head_black | tb)
}

/// Slot for `key` in a table of `cap` slots (cap <= 2^32): range reduction on the
/// high 32 bits of a splitmix64 finalizer, so cap need not be a power of two
#[inline(always)]
pub fn slot_of(key: u64, cap: u64) -> u64 {
    let mut x = key;
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^= x >> 31;
    ((x >> 32) * cap) >> 32
}
