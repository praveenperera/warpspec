//! Hand-compiled LamportMutex (tlaplus/Examples specifications/lamport_mutex)
//!
//! One `no_std` source shared by the cuda-oxide kernel crate and the CPU checker. Unlike
//! EWD998, a state does not fit in one word: it holds nested functions, sets and nine to
//! sixteen FIFO channels of message records, so it packs into eight u64 words (64 bytes)
//! and the visited set stores a 64-bit fingerprint of those words, as TLC does
//!
//! The layout is fixed for N <= 4 and derived from the types alone, the way a compiler
//! could lay it out from TypeOK plus a sequence-length bound: every field gets the width
//! of its finite type, and unused processes and channels stay zero
//!
//! | word | bits    | field                                                    |
//! |------|---------|----------------------------------------------------------|
//! | 0    | 0..64   | req[p][q], 4 bits each at 4*(4p+q)                       |
//! | 1    | 0..16   | clock[p], 4 bits each                                    |
//! | 1    | 16..32  | ack[p], a 4-bit set per process                          |
//! | 1    | 32..36  | crit, a 4-bit set                                        |
//! | 2..8 | 20 each | network[p][q] for channel c = 4p+q, word 2 + c/3, slot c%3 |
//!
//! A channel is a 2-bit length and up to three 6-bit messages, head first; a message is
//! a 2-bit type (1 req, 2 ack, 3 rel) and a 4-bit clock. Three is the capacity because
//! BoundedNetwork says Len <= 3; an Append past it is reported as an encoding overflow
#![allow(dead_code)]

pub const MAX_N: u32 = 4;
/// Words per state
pub const W: usize = 8;
/// Largest maxClock the 4-bit clock fields hold, since a receive can reach maxClock + 1
pub const MAX_CLOCK_ENC: u32 = 14;

pub type State = [u64; W];

const MSG_REQ: u64 = 1;
const MSG_ACK: u64 = 2;
const MSG_REL: u64 = 3;

/// The model's constants: N, maxClock, and MaxNat (Nat <- 0..MaxNat)
#[derive(Clone, Copy)]
pub struct Params {
    pub n: u32,
    pub max_clock: u32,
    pub max_nat: u32,
}

/// Receives what the next-state relation produces from one state
pub trait Sink {
    /// One successor produced by Next, before the state constraint
    fn generated(&mut self);
    /// A successor that satisfies ClockConstraint
    fn emit(&mut self, s: &State);
    /// A channel grew past the encoding's capacity
    fn overflow(&mut self);
}

/// Repeats a block for each process index 0..MAX_N below `n`, with the index a literal
///
/// Every field offset then folds to a constant, so the state stays in registers instead
/// of an array indexed at run time, which the GPU would put in local memory
macro_rules! for_proc {
    ($n:expr, $p:ident, $body:block) => {
        {
            let $p: u32 = 0;
            if $p < $n $body
        }
        {
            let $p: u32 = 1;
            if $p < $n $body
        }
        {
            let $p: u32 = 2;
            if $p < $n $body
        }
        {
            let $p: u32 = 3;
            if $p < $n $body
        }
    };
}

#[inline(always)]
fn get(w: u64, off: u32, width: u32) -> u64 {
    (w >> off) & ((1u64 << width) - 1)
}

#[inline(always)]
fn put(w: u64, off: u32, width: u32, v: u64) -> u64 {
    let m = ((1u64 << width) - 1) << off;
    (w & !m) | ((v << off) & m)
}

#[inline(always)]
pub fn req(s: &State, p: u32, q: u32) -> u64 {
    get(s[0], 4 * (4 * p + q), 4)
}

#[inline(always)]
fn set_req(s: &mut State, p: u32, q: u32, v: u64) {
    s[0] = put(s[0], 4 * (4 * p + q), 4, v);
}

#[inline(always)]
pub fn clock(s: &State, p: u32) -> u64 {
    get(s[1], 4 * p, 4)
}

#[inline(always)]
fn set_clock(s: &mut State, p: u32, v: u64) {
    s[1] = put(s[1], 4 * p, 4, v);
}

#[inline(always)]
pub fn ack(s: &State, p: u32) -> u64 {
    get(s[1], 16 + 4 * p, 4)
}

#[inline(always)]
fn set_ack(s: &mut State, p: u32, v: u64) {
    s[1] = put(s[1], 16 + 4 * p, 4, v);
}

#[inline(always)]
pub fn crit(s: &State) -> u64 {
    get(s[1], 32, 4)
}

#[inline(always)]
fn set_crit(s: &mut State, v: u64) {
    s[1] = put(s[1], 32, 4, v);
}

/// network[from][to]
#[inline(always)]
pub fn channel(s: &State, from: u32, to: u32) -> u64 {
    let c = 4 * from + to;
    get(s[2 + (c / 3) as usize], 20 * (c % 3), 20)
}

#[inline(always)]
fn set_channel(s: &mut State, from: u32, to: u32, v: u64) {
    let c = 4 * from + to;
    let i = 2 + (c / 3) as usize;
    s[i] = put(s[i], 20 * (c % 3), 20, v);
}

#[inline(always)]
pub fn chan_len(ch: u64) -> u64 {
    ch & 3
}

/// Head(ch) as a 6-bit message
#[inline(always)]
fn chan_head(ch: u64) -> u64 {
    (ch >> 2) & 63
}

/// Tail(ch) of a non-empty channel
#[inline(always)]
fn chan_tail(ch: u64) -> u64 {
    ((ch >> 8) << 2) | (chan_len(ch) - 1)
}

#[inline(always)]
fn msg(ty: u64, clk: u64) -> u64 {
    ty | (clk << 2)
}

/// Append(network[from][to], m); false when the channel is already at capacity
#[inline(always)]
fn append(s: &mut State, from: u32, to: u32, m: u64) -> bool {
    let ch = channel(s, from, to);
    let len = chan_len(ch);
    if len == 3 {
        return false;
    }

    set_channel(s, from, to, (ch | (m << (2 + 6 * len))) & !3 | (len + 1));
    true
}

/// Broadcast(p, m): append m to every channel from p to another process
#[inline(always)]
fn broadcast(s: &mut State, p: u32, n: u32, m: u64) -> bool {
    let mut ok = true;
    for_proc!(n, r, {
        if r != p {
            ok &= append(s, p, r, m);
        }
    });

    ok
}

/// beats(p, q)
#[inline(always)]
fn beats(s: &State, p: u32, q: u32) -> bool {
    let rq = req(s, p, q);
    let rp = req(s, p, p);
    rq == 0 || rp < rq || (rp == rq && p < q)
}

/// Init: clock = 1 everywhere, everything else empty
pub fn init_state(p: &Params) -> State {
    let mut s = [0u64; W];
    for_proc!(p.n, i, {
        set_clock(&mut s, i, 1);
    });

    s
}

/// Outcome of building one action's successor
const BUILT: u32 = 0;
/// The successor violates ClockConstraint: generated but not explored
const CONSTRAINED: u32 = 1;
/// The successor needs a fourth message in a channel
const OVERFLOW: u32 = 2;

/// Action slots: Request(i) at i, Enter(i) at 4 + i, Exit(i) at 8 + i, and
/// ReceiveRequest/Ack/Release(i, j) at 12 + 4i + j (the head's type picks which)
const SLOT_ENTER: u32 = 4;
const SLOT_EXIT: u32 = 8;
const SLOT_RECV: u32 = 12;

/// Bit k set when action slot k is enabled in `s`
#[inline(always)]
pub fn enabled(s: &State, p: &Params) -> u32 {
    let n = p.n;
    let all = (1u64 << n) - 1;
    let mut m = 0u32;
    for_proc!(n, i, {
        m |= ((req(s, i, i) == 0) as u32) << i;
        let mut wins = ack(s, i) == all;
        for_proc!(n, q, {
            if q != i {
                wins &= beats(s, i, q);
            }
        });

        m |= (wins as u32) << (SLOT_ENTER + i);
        m |= (((crit(s) >> i) & 1) as u32) << (SLOT_EXIT + i);
        for_proc!(n, j, {
            if i != j {
                m |= ((chan_len(channel(s, j, i)) != 0) as u32) << (SLOT_RECV + 4 * i + j);
            }
        });
    });

    m
}

#[inline(always)]
fn build_request(s: &State, t: &mut State, i: u32, n: u32) -> u32 {
    let c = clock(s, i);
    set_req(t, i, i, c);
    set_ack(t, i, 1 << i);
    if broadcast(t, i, n, msg(MSG_REQ, c)) { BUILT } else { OVERFLOW }
}

#[inline(always)]
fn build_enter(s: &State, t: &mut State, i: u32) -> u32 {
    set_crit(t, crit(s) | (1 << i));
    BUILT
}

#[inline(always)]
fn build_exit(s: &State, t: &mut State, i: u32, n: u32) -> u32 {
    set_crit(t, crit(s) & !(1 << i));
    set_req(t, i, i, 0);
    set_ack(t, i, 0);
    if broadcast(t, i, n, msg(MSG_REL, 0)) { BUILT } else { OVERFLOW }
}

/// ReceiveRequest, ReceiveAck or ReceiveRelease(i, j), by the type of network[j][i]'s head
#[inline(always)]
fn build_recv(s: &State, t: &mut State, i: u32, j: u32, max_clock: u32) -> u32 {
    let ch = channel(s, j, i);
    let m = chan_head(ch);
    let mc = m >> 2;
    set_channel(t, j, i, chan_tail(ch));
    match m & 3 {
        MSG_REQ => {
            let ci = clock(s, i);
            let nc = if mc > ci { mc + 1 } else { ci + 1 };
            if nc > max_clock as u64 {
                return CONSTRAINED;
            }

            set_req(t, i, j, mc);
            set_clock(t, i, nc);
            if append(t, i, j, msg(MSG_ACK, 0)) { BUILT } else { OVERFLOW }
        }
        MSG_ACK => {
            set_ack(t, i, ack(s, i) | (1 << j));
            BUILT
        }
        MSG_REL => {
            set_req(t, i, j, 0);
            BUILT
        }
        _ => OVERFLOW,
    }
}

/// Builds the successor of enabled slot `k` into `t`, a copy of `s`
///
/// Every arm has literal process indices, so its field offsets stay constants
#[inline(always)]
fn build(s: &State, t: &mut State, k: u32, p: &Params) -> u32 {
    let n = p.n;
    let mc = p.max_clock;
    match k {
        0 => build_request(s, t, 0, n),
        1 => build_request(s, t, 1, n),
        2 => build_request(s, t, 2, n),
        3 => build_request(s, t, 3, n),
        4 => build_enter(s, t, 0),
        5 => build_enter(s, t, 1),
        6 => build_enter(s, t, 2),
        7 => build_enter(s, t, 3),
        8 => build_exit(s, t, 0, n),
        9 => build_exit(s, t, 1, n),
        10 => build_exit(s, t, 2, n),
        11 => build_exit(s, t, 3, n),
        13 => build_recv(s, t, 0, 1, mc),
        14 => build_recv(s, t, 0, 2, mc),
        15 => build_recv(s, t, 0, 3, mc),
        16 => build_recv(s, t, 1, 0, mc),
        18 => build_recv(s, t, 1, 2, mc),
        19 => build_recv(s, t, 1, 3, mc),
        20 => build_recv(s, t, 2, 0, mc),
        21 => build_recv(s, t, 2, 1, mc),
        23 => build_recv(s, t, 2, 3, mc),
        24 => build_recv(s, t, 3, 0, mc),
        25 => build_recv(s, t, 3, 1, mc),
        26 => build_recv(s, t, 3, 2, mc),
        _ => OVERFLOW,
    }
}

/// Every successor of `s` under Next
///
/// Each enabled action instance is one bit of a mask; the loop builds one successor per
/// bit and emits it from a single call site, so on the GPU a warp's lanes fingerprint
/// and insert together however their actions differ. Only the fields an action changes
/// are checked against ClockConstraint: `s` already satisfies it, because TLC never
/// explores a state outside the constraint
#[inline(always)]
pub fn successors<S: Sink>(s: &State, p: &Params, sink: &mut S) {
    let mut m = enabled(s, p);
    while m != 0 {
        let k = m.trailing_zeros();
        m &= m - 1;
        sink.generated();
        let mut t = *s;
        match build(s, &mut t, k, p) {
            BUILT => sink.emit(&t),
            CONSTRAINED => {}
            _ => sink.overflow(),
        }
    }
}

/// Every successor of `s` under Next, with the emit code inlined at each action
///
/// The ablation of `successors`: on the GPU every action instance gets its own copy of
/// fingerprinting and insertion, so a warp runs each copy its lanes need one after another
#[inline(always)]
pub fn successors_inline<S: Sink>(s: &State, p: &Params, sink: &mut S) {
    let n = p.n;
    let all = (1u64 << n) - 1;

    // \E p \in Proc : Request(p) \/ Enter(p) \/ Exit(p)
    for_proc!(n, i, {
        if req(s, i, i) == 0 {
            sink.generated();
            let c = clock(s, i);
            let mut t = *s;
            set_req(&mut t, i, i, c);
            set_ack(&mut t, i, 1 << i);
            if broadcast(&mut t, i, n, msg(MSG_REQ, c)) {
                sink.emit(&t);
            } else {
                sink.overflow();
            }
        }

        if ack(s, i) == all {
            let mut wins = true;
            for_proc!(n, q, {
                if q != i {
                    wins &= beats(s, i, q);
                }
            });

            if wins {
                sink.generated();
                let mut t = *s;
                set_crit(&mut t, crit(s) | (1 << i));
                sink.emit(&t);
            }
        }

        if crit(s) & (1 << i) != 0 {
            sink.generated();
            let mut t = *s;
            set_crit(&mut t, crit(s) & !(1 << i));
            set_req(&mut t, i, i, 0);
            set_ack(&mut t, i, 0);
            if broadcast(&mut t, i, n, msg(MSG_REL, 0)) {
                sink.emit(&t);
            } else {
                sink.overflow();
            }
        }
    });

    // \E p \in Proc : \E q \in Proc \ {p} : ReceiveRequest(p,q) \/ ReceiveAck(p,q) \/ ReceiveRelease(p,q)
    // the head's type enables exactly one of the three
    for_proc!(n, i, {
        for_proc!(n, j, {
            if i != j {
                let ch = channel(s, j, i);
                if chan_len(ch) != 0 {
                    sink.generated();
                    let m = chan_head(ch);
                    let mc = m >> 2;
                    let mut t = *s;
                    set_channel(&mut t, j, i, chan_tail(ch));
                    match m & 3 {
                        MSG_REQ => {
                            let ci = clock(s, i);
                            let nc = if mc > ci { mc + 1 } else { ci + 1 };
                            if nc <= p.max_clock as u64 {
                                set_req(&mut t, i, j, mc);
                                set_clock(&mut t, i, nc);
                                if append(&mut t, i, j, msg(MSG_ACK, 0)) {
                                    sink.emit(&t);
                                } else {
                                    sink.overflow();
                                }
                            }
                        }
                        MSG_ACK => {
                            set_ack(&mut t, i, ack(s, i) | (1 << j));
                            sink.emit(&t);
                        }
                        MSG_REL => {
                            set_req(&mut t, i, j, 0);
                            sink.emit(&t);
                        }
                        _ => sink.overflow(),
                    }
                }
            }
        });
    });
}

/// TypeOK /\ BoundedNetwork /\ Mutex from MCLamportMutex.cfg
///
/// BoundedNetwork holds by construction: a channel cannot encode a fifth message, and
/// an Append onto three is reported as overflow before the state exists
#[inline(always)]
pub fn invariants_hold(s: &State, p: &Params) -> bool {
    let n = p.n;
    let max_nat = p.max_nat as u64;
    let mut ok = crit(s).count_ones() <= 1;
    for_proc!(n, i, {
        let c = clock(s, i);
        ok &= c >= 1 && c <= max_nat;
        for_proc!(n, j, {
            ok &= req(s, i, j) <= max_nat;
            let ch = channel(s, i, j);
            let len = chan_len(ch);
            let mut k = 0;
            while k < 3 {
                if (k as u64) < len {
                    let m = (ch >> (2 + 6 * k)) & 63;
                    let mc = m >> 2;
                    ok &= match m & 3 {
                        MSG_REQ => mc >= 1 && mc <= max_nat,
                        MSG_ACK | MSG_REL => mc == 0,
                        _ => false,
                    };
                }

                k += 1;
            }
        });
    });

    ok
}

/// splitmix64's finalizer, a bijection on u64
#[inline(always)]
fn fmix(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

/// 64-bit fingerprint of the packed words, never 0 (0 marks an empty slot)
///
/// Each step is a bijection of the next word for a fixed prefix, so two states that
/// differ in one word never collide; others collide with the ~n^2/2^65 odds of any
/// 64-bit fingerprint, which is also TLC's model
#[inline(always)]
pub fn fingerprint(s: &State) -> u64 {
    let mut h = 0x243f_6a88_85a3_08d3u64;
    h = fmix(h ^ s[0]);
    h = fmix(h ^ s[1]);
    h = fmix(h ^ s[2]);
    h = fmix(h ^ s[3]);
    h = fmix(h ^ s[4]);
    h = fmix(h ^ s[5]);
    h = fmix(h ^ s[6]);
    h = fmix(h ^ s[7]);
    if h == 0 { 1 } else { h }
}

/// Slot for fingerprint `fp` in a table of `cap` slots (cap <= 2^32)
#[inline(always)]
pub fn slot_of(fp: u64, cap: u64) -> u64 {
    ((fp >> 32) * cap) >> 32
}
