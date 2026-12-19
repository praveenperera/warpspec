//! OrderedFamilyCut.tla, emitted as a `--cpu-backend rustc` runner model:
//!
//!     ---- MODULE OrderedFamilyCut ----
//!     EXTENDS Naturals
//!     VARIABLE x
//!     Init == x = 0
//!     Next == \E i \in {1, 2} : x' = x + i
//!     Keep == x <= 1
//!     Inv == x # 2
//!     ====
//!
//! OrderedFamilyCut.cfg:
//!
//!     INIT Init
//!     NEXT Next
//!     CONSTRAINT Keep
//!     INVARIANT Inv
#![allow(dead_code, unused_parens, unused_variables, unused_labels, unused_mut, unused_assignments, unused_imports, unreachable_code, unused_comparisons, non_upper_case_globals, non_snake_case, clippy::all)]

/// The model's own code, as the module the generator lowered it to holds it
mod lir {
    // emitted from warpspec-lir

    pub type State = [u64; 1];

    pub trait Sink {
        const PRUNED: bool = true;
        fn generated(&mut self);
        fn emit(&mut self, s: &State);
        fn overflow(&mut self);
        fn pruned(&mut self, code: u32);
    }


    pub trait TraceSink {
        fn trace_kept(&mut self, slot: u32, copies: u32, state: &State) -> bool;
        fn trace_overflow(&mut self, slot: u32, site: u64, check: bool, cursor: &[u64]) -> bool;
        fn trace_pruned(&mut self, slot: u32, code: u32, cursor: &[u64]) -> bool;
        fn trace_build(&mut self, slot: u32, copies: u32, outcome: u32, code: u32, site: u64, cursor: &[u64], state: &State) -> bool;
    }

    /// # Safety
    /// `ws_p` must point to 1 readable `u64` words.
    #[inline(always)]
    pub unsafe fn load(ws_p: *const u64) -> State {
        unsafe { [*ws_p.add(0)] }
    }

    /// # Safety
    /// `ws_p` must point to 1 writable `u64` words.
    #[inline(always)]
    pub unsafe fn store(ws_p: *mut u64, ws_s: &State) {
        unsafe {
            *ws_p.add(0) = ws_s[0];
        }
    }

    #[inline(always)]
    pub fn slot_of(ws_fp: u64, ws_cap: u64) -> u64 {
        ((ws_fp >> 32) * ws_cap) >> 32
    }

    pub const BUILT: u32 = 0u32;
    pub const CONSTRAINED: u32 = 1u32;
    pub const DISABLED: u32 = 2u32;
    pub const OVERFLOW: u32 = 3u32;
    pub const FAULT_OVERFLOW: u32 = 1u32;
    pub const FAULT_EVAL: u32 = 2u32;
    pub const FAULT_ASSERT: u32 = 3u32;
    pub const FAULT_CONSTRAINT: u32 = 4u32;
    pub const FAULT_ACTION_CONSTRAINT: u32 = 8u32;
    pub const FAULT_PRUNING: u32 = 12u32;
    pub const FAULT_MODULE: u32 = 16u32;
    pub const FAULT_UNDEFINED: u32 = 32u32;
    pub const FAULT_UNKNOWN: u32 = 64u32;
    pub const INV_EVAL_ERROR: u32 = 1073741824u32;
    pub const INV_OVERFLOW: u32 = 536870912u32;
    pub const PRUNED_PROPERTY: u32 = 268435456u32;
    pub const PRUNED_TRUNCATED: u32 = 134217728u32;
    pub const NO_SITE: u64 = 18446744073709551615u64;
    pub const GENERATED_SITE: u64 = 18446744073709551610u64;
    pub const COMPOSED_SITE: u64 = 18446744073709551611u64;
    pub const INCOMPLETE_SITE: u64 = 18446744073709551612u64;
    pub const FORK_SITE: u64 = 18446744073709551613u64;
    pub const TRUNCATED_SITE: u64 = 18446744073709551614u64;
    pub const FAULT_SITE_COUNT: u64 = 2u64;
    pub const SLOT_ACTION_IDS: [u32; 2] = [0u32, 1u32];
    pub const W: usize = 1usize;
    pub const SLOTS: u64 = 2u64;
    pub const MASK_WORDS: u64 = 1u64;
    pub const FAM: u64 = 1u64;
    pub const CHECK_DEADLOCK: bool = true;
    pub const INV_ONE_CODE: bool = false;
    pub const VIEW: bool = false;
    pub const HAS_PRUNED_CHECKS: bool = true;

    #[inline(always)]
    pub fn check_invariant_1(s: &[u64; 1]) -> u32 {
        let v13: bool = (s[0u64 as usize] & 3u64) == 2u64;
        let v14: bool = !v13;
        if !v14 {
            return 1u32;
        }
        return 0u32;
    }

    #[inline(always)]
    pub fn invariants_hold(s: &[u64; 1]) -> u32 {
        let result: u32 = check_invariant_1(s);
        if !(result == 0u32) {
            return result;
        }
        return 0u32;
    }

    pub fn invariant_failed(s: &[u64; 1], k: u32) -> u32 {
        if k == 1u32 {
            return check_invariant_1(s);
        }
        return 0u32;
    }

    #[inline(always)]
    pub fn enabled(s: &[u64; 1]) -> [u64; 1] {
        return [3u64];
    }

    pub fn cursor_done(it: &[u64; 1]) -> bool {
        return it[0u64 as usize] == 0u64;
    }

    #[cfg_attr(warpspec_gpu_pruned_checks, inline(always))]
    pub fn build(s: &[u64; 1], t: &mut [u64; 1], k: u32, it: &mut [u64; 1]) -> u32 {
        match k {
            0u32 => {
                let want: u64 = it[0u64 as usize];
                let mut at: u64 = 0u64;
                let v0: i64 = (s[0u64 as usize] & 3u64) as i64;
                let v1: i64 = v0.wrapping_add(1i64);
                let v2: bool = true;
                let v3: bool = true;
                let v4: bool = true;
                if !v4 {
                    t[0u64 as usize] = 0u64;
                    it[0u64 as usize] = 0u64;
                    return 7u32;
                }
                if !((v1 >= 0i64) && (v1 <= 3i64)) {
                    t[0u64 as usize] = 18446744073709551615u64;
                    it[0u64 as usize] = 0u64;
                    return 7u32;
                }
                t[0u64 as usize] = (t[0u64 as usize] & 18446744073709551612u64) | ((v1 as u64) & 3u64);
                let v5: bool = v1 <= 1i64;
                if v5 {
                    if at == want {
                        it[0u64 as usize] = at.wrapping_add(1u64);
                        return 4u32;
                    }
                    at = at.wrapping_add(1u64);
                } else {
                    if at == want {
                        it[0u64 as usize] = at.wrapping_add(1u64);
                        return 5u32;
                    }
                    at = at.wrapping_add(1u64);
                }
                it[0u64 as usize] = 0u64;
                return 2u32;
            }
            1u32 => {
                let want_1: u64 = it[0u64 as usize];
                let mut at_1: u64 = 0u64;
                let v6: i64 = (s[0u64 as usize] & 3u64) as i64;
                let v7: i64 = v6.wrapping_add(2i64);
                let v8: bool = true;
                let v9: bool = true;
                let v10: bool = true;
                if !v10 {
                    t[0u64 as usize] = 0u64;
                    it[0u64 as usize] = 0u64;
                    return 7u32;
                }
                if !((v7 >= 0i64) && (v7 <= 3i64)) {
                    t[0u64 as usize] = 18446744073709551615u64;
                    it[0u64 as usize] = 0u64;
                    return 7u32;
                }
                t[0u64 as usize] = (t[0u64 as usize] & 18446744073709551612u64) | ((v7 as u64) & 3u64);
                let v11: bool = v7 <= 1i64;
                if v11 {
                    if at_1 == want_1 {
                        it[0u64 as usize] = at_1.wrapping_add(1u64);
                        return 4u32;
                    }
                    at_1 = at_1.wrapping_add(1u64);
                } else {
                    if at_1 == want_1 {
                        it[0u64 as usize] = at_1.wrapping_add(1u64);
                        return 5u32;
                    }
                    at_1 = at_1.wrapping_add(1u64);
                }
                it[0u64 as usize] = 0u64;
                return 2u32;
            }
            _ => {
                return 7u32;
            }
        }
    }

    pub fn fault(s: &[u64; 1], t: &mut [u64; 1], k: u32, it: &mut [u64; 1]) -> u32 {
        match k {
            0u32 => {
                let want: u64 = it[0u64 as usize];
                let mut at: u64 = 0u64;
                let v0: i64 = (s[0u64 as usize] & 3u64) as i64;
                let v1: i64 = v0.wrapping_add(1i64);
                let v2: bool = true;
                let v3: bool = true;
                let v4: bool = true;
                if !v4 {
                    return 18u32;
                }
                if !((v1 >= 0i64) && (v1 <= 3i64)) {
                    return 1u32;
                }
                t[0u64 as usize] = (t[0u64 as usize] & 18446744073709551612u64) | ((v1 as u64) & 3u64);
                let v5: bool = v1 <= 1i64;
                if v5 {
                    if at == want {
                        return 0u32;
                    }
                    at = at.wrapping_add(1u64);
                } else {
                    if at == want {
                        return 0u32;
                    }
                    at = at.wrapping_add(1u64);
                }
                return 0u32;
            }
            1u32 => {
                let want_1: u64 = it[0u64 as usize];
                let mut at_1: u64 = 0u64;
                let v6: i64 = (s[0u64 as usize] & 3u64) as i64;
                let v7: i64 = v6.wrapping_add(2i64);
                let v8: bool = true;
                let v9: bool = true;
                let v10: bool = true;
                if !v10 {
                    return 18u32;
                }
                if !((v7 >= 0i64) && (v7 <= 3i64)) {
                    return 1u32;
                }
                t[0u64 as usize] = (t[0u64 as usize] & 18446744073709551612u64) | ((v7 as u64) & 3u64);
                let v11: bool = v7 <= 1i64;
                if v11 {
                    if at_1 == want_1 {
                        return 0u32;
                    }
                    at_1 = at_1.wrapping_add(1u64);
                } else {
                    if at_1 == want_1 {
                        return 0u32;
                    }
                    at_1 = at_1.wrapping_add(1u64);
                }
                return 0u32;
            }
            _ => {
                return 1u32;
            }
        }
    }

    #[cfg_attr(warpspec_gpu_pruned_checks, inline(always))]
    pub fn pruned(s: &[u64; 1], k: u32, it: &[u64; 1]) -> u32 {
        let mut t: [u64; 1] = *s;
        let mut cur: [u64; 1] = *it;
        if !((build(s, &mut t, k, &mut cur) & 3u32) == 1u32) {
            return 1610612736u32;
        }
        return invariants_hold(&t);
    }

    #[inline(always)]
    pub fn successors<S: Sink>(s: &[u64; 1], ws_sink: &mut S) -> u32 {
        let mut count: u32 = 0u32;
        {
            let mut t: [u64; 1] = *s;
            let v0: i64 = (s[0u64 as usize] & 3u64) as i64;
            let v1: i64 = v0.wrapping_add(1i64);
            let v2: bool = true;
            let v3: bool = true;
            let v4: bool = true;
            if !v4 {
                ws_sink.overflow();
                return count;
            }
            if !((v1 >= 0i64) && (v1 <= 3i64)) {
                ws_sink.overflow();
                return count;
            }
            t[0u64 as usize] = (t[0u64 as usize] & 18446744073709551612u64) | ((v1 as u64) & 3u64);
            let abi_a: u32 = count;
            count = if 1u32 > 4294967295u32.wrapping_sub(abi_a) { 4294967295u32 } else { abi_a.wrapping_add(1u32) };
            ws_sink.generated();
            let v5: bool = v1 <= 1i64;
            if v5 {
                ws_sink.emit(&{ t });
            } else {
                let pruned_code: u32 = invariants_hold(&t);
                if pruned_code != 0u32 {
                    ws_sink.pruned(pruned_code);
                    return count;
                }
            }
        }
        {
            let mut t_1: [u64; 1] = *s;
            let v6: i64 = (s[0u64 as usize] & 3u64) as i64;
            let v7: i64 = v6.wrapping_add(2i64);
            let v8: bool = true;
            let v9: bool = true;
            let v10: bool = true;
            if !v10 {
                ws_sink.overflow();
                return count;
            }
            if !((v7 >= 0i64) && (v7 <= 3i64)) {
                ws_sink.overflow();
                return count;
            }
            t_1[0u64 as usize] = (t_1[0u64 as usize] & 18446744073709551612u64) | ((v7 as u64) & 3u64);
            let abi_a_1: u32 = count;
            count = if 1u32 > 4294967295u32.wrapping_sub(abi_a_1) { 4294967295u32 } else { abi_a_1.wrapping_add(1u32) };
            ws_sink.generated();
            let v11: bool = v7 <= 1i64;
            if v11 {
                ws_sink.emit(&{ t_1 });
            } else {
                let pruned_code_1: u32 = invariants_hold(&t_1);
                if pruned_code_1 != 0u32 {
                    ws_sink.pruned(pruned_code_1);
                    return count;
                }
            }
        }
        return count;
    }

    #[inline(always)]
    pub fn fingerprint(s: &[u64; 1]) -> u64 {
        let mut hash: u64 = 11400714819323198485u64;
        hash = hash ^ s[0u64 as usize];
        hash = (hash ^ hash.wrapping_shr(30u32)).wrapping_mul(13787848793156543929u64);
        hash = (hash ^ hash.wrapping_shr(27u32)).wrapping_mul(10723151780598845931u64);
        hash = hash ^ hash.wrapping_shr(31u32);
        return hash;
    }

    #[inline(always)]
    pub fn fingerprint_hi(s: &[u64; 1]) -> u64 {
        let mut hash: u64 = 7640891576956012809u64;
        hash = hash ^ s[0u64 as usize];
        hash = (hash ^ hash.wrapping_shr(33u32)).wrapping_mul(18397679294719823053u64);
        hash = (hash ^ hash.wrapping_shr(33u32)).wrapping_mul(14181476777654086739u64);
        hash = hash ^ hash.wrapping_shr(33u32);
        if hash == 0u64 {
            return 1u64;
        }
        return hash;
    }

    pub fn traced_successors<S: TraceSink>(s: &[u64; 1], ws_sink: &mut S) -> u32 {
        let mut n: u32 = 0u32;
        let m: [u64; 1] = enabled(s);
        let mut w: u64 = 0u64;
        while w < 1u64 {
            let mut b: u64 = m[w as usize];
            while b != 0u64 {
                let k: u32 = (w as u32).wrapping_mul(64u32).wrapping_add(b.trailing_zeros());
                b = b & b.wrapping_sub(1u64);
                let mut it: [u64; 1] = [0u64; 1];
                loop {
                    let from: [u64; 1] = it;
                    let mut t: [u64; 1] = *s;
                    let r: u32 = build(s, &mut t, k, &mut it);
                    let c: u32 = r & 3u32;
                    let mut j: u32 = r.wrapping_shr(2u32);
                    let wide: bool = (c != 2u32) && (j == 0u32);
                    if wide {
                        j = 1u32;
                    }
                    if c != 2u32 {
                        n = if n > 4294967295u32.wrapping_sub(j) { 4294967295u32 } else { n.wrapping_add(j) };
                    }
                    if c == 0u32 {
                        if { let ev0: u32 = k; let ev1: u32 = j; let ev2: [u64; 1] = t; ws_sink.trace_kept(ev0, ev1, &ev2) } {
                            return n;
                        }
                    }
                    if (c == 3u32) || wide {
                        if { let ev3: u32 = k; let ev4: u64 = if c == 3u32 { t[0u64 as usize] } else { 18446744073709551613u64 }; let ev5: bool = c == 3u32; let ev6: [u64; 1] = from; ws_sink.trace_overflow(ev3, ev4, ev5, &ev6) } {
                            return n;
                        }
                    }
                    if c == 1u32 {
                        let code: u32 = pruned(s, k, &from);
                        if code != 0u32 {
                            if { let ev7: u32 = k; let ev8: u32 = code; let ev9: [u64; 1] = from; ws_sink.trace_pruned(ev7, ev8, &ev9) } {
                                return n;
                            }
                        }
                    }
                    if cursor_done(&it) {
                        break;
                    }
                }
            }
            w = w.wrapping_add(1u64);
        }
        return n;
    }

    pub fn traced_builds<S: TraceSink>(s: &[u64; 1], ws_sink: &mut S) -> u32 {
        let mut n: u32 = 0u32;
        let m: [u64; 1] = enabled(s);
        let mut w: u64 = 0u64;
        while w < 1u64 {
            let mut b: u64 = m[w as usize];
            while b != 0u64 {
                let k: u32 = (w as u32).wrapping_mul(64u32).wrapping_add(b.trailing_zeros());
                b = b & b.wrapping_sub(1u64);
                let mut it: [u64; 1] = [0u64; 1];
                loop {
                    let from: [u64; 1] = it;
                    let mut t: [u64; 1] = *s;
                    let r: u32 = build(s, &mut t, k, &mut it);
                    let c: u32 = r & 3u32;
                    let mut j: u32 = r.wrapping_shr(2u32);
                    let wide: bool = (c != 2u32) && (j == 0u32);
                    if wide {
                        j = 1u32;
                    }
                    if c != 2u32 {
                        n = if n > 4294967295u32.wrapping_sub(j) { 4294967295u32 } else { n.wrapping_add(j) };
                    }
                    if c == 0u32 {
                        if { let ev0: u32 = k; let ev1: u32 = j; let ev2: [u64; 1] = t; ws_sink.trace_kept(ev0, ev1, &ev2) } {
                            return n;
                        }
                    }
                    if (c == 3u32) || wide {
                        if { let ev3: u32 = k; let ev4: u64 = if c == 3u32 { t[0u64 as usize] } else { 18446744073709551613u64 }; let ev5: bool = c == 3u32; let ev6: [u64; 1] = from; ws_sink.trace_overflow(ev3, ev4, ev5, &ev6) } {
                            return n;
                        }
                    }
                    if cursor_done(&it) {
                        break;
                    }
                }
            }
            w = w.wrapping_add(1u64);
        }
        return n;
    }

    pub fn traced_ordered<S: TraceSink>(s: &[u64; 1], ws_sink: &mut S) -> u32 {
        let mut n: u32 = 0u32;
        let m: [u64; 1] = enabled(s);
        let mut w: u64 = 0u64;
        while w < 1u64 {
            let mut b: u64 = m[w as usize];
            while b != 0u64 {
                let k: u32 = (w as u32).wrapping_mul(64u32).wrapping_add(b.trailing_zeros());
                b = b & b.wrapping_sub(1u64);
                let mut it: [u64; 1] = [0u64; 1];
                loop {
                    let from: [u64; 1] = it;
                    let mut t: [u64; 1] = *s;
                    let r: u32 = build(s, &mut t, k, &mut it);
                    let c: u32 = r & 3u32;
                    let mut j: u32 = r.wrapping_shr(2u32);
                    let wide: bool = (c != 2u32) && (j == 0u32);
                    if wide {
                        j = 1u32;
                    }
                    if c != 2u32 {
                        n = if n > 4294967295u32.wrapping_sub(j) { 4294967295u32 } else { n.wrapping_add(j) };
                    }
                    if c != 2u32 {
                        let mut o: u32 = 0u32;
                        let mut code: u32 = 0u32;
                        let mut site: u64 = 18446744073709551615u64;
                        if c == 3u32 {
                            o = 2u32;
                            code = trace_fault(s, k, &from);
                            site = t[0u64 as usize];
                        } else {
                            if wide {
                                o = 3u32;
                                site = 18446744073709551613u64;
                            } else {
                                if c == 1u32 {
                                    o = 1u32;
                                    code = pruned(s, k, &from);
                                }
                            }
                        }
                        if { let ev0: u32 = k; let ev1: u32 = j; let ev2: u32 = o; let ev3: u32 = code; let ev4: u64 = site; let ev5: [u64; 1] = from; let ev6: [u64; 1] = t; ws_sink.trace_build(ev0, ev1, ev2, ev3, ev4, &ev5, &ev6) } {
                            return n;
                        }
                    }
                    if cursor_done(&it) {
                        break;
                    }
                }
            }
            w = w.wrapping_add(1u64);
        }
        return n;
    }

    pub fn trace_fault(s: &[u64; 1], k: u32, from: &[u64; 1]) -> u32 {
        let mut t: [u64; 1] = *s;
        let mut it: [u64; 1] = *from;
        return fault(s, &mut t, k, &mut it);
    }

}

pub use lir::*;

/// The cfg's constants are compiled in
#[derive(Clone, Copy)]
pub struct Params;

/// Every successor of `s` that Next builds, emitted to `sink`; the copies TLC counts generated
#[inline(always)]
pub fn successors<S: Sink>(s: &State, _: &Params, sink: &mut S) -> u32 {
    lir::successors(s, sink)
}

/// `successors`: the model has one copy of its slots, which `--inline` runs too
#[inline(always)]
pub fn successors_inline<S: Sink>(s: &State, p: &Params, sink: &mut S) -> u32 {
    successors(s, p, sink)
}

/// The cfg's INVARIANTs in order: 0 when every one holds, else the 1-based index into
/// `INVARIANT_NAMES` of the first that fails, with `INV_OVERFLOW` or `INV_EVAL_ERROR` set when a
/// check its evaluation raised failed
#[inline(always)]
pub fn invariants_hold(s: &State, _: &Params) -> u32 {
    lir::invariants_hold(s)
}

/// Invariant `k` (1-based) alone: 0 when it holds, else its code as `invariants_hold` gives it
pub fn invariant_failed(s: &State, _: &Params, k: u32) -> u32 {
    lir::invariant_failed(s, k)
}

/// Init's states as TLC counts them generated, before the CONSTRAINT
pub const INIT_GENERATED: u64 = 1;
/// Whether `fingerprint` reduces by the cfg's SYMMETRY
pub const SYMMETRY: bool = false;
/// Whether TLC stops with an error evaluating the VIEW of the initial state after the last of `INIT`
pub const INIT_ERROR: bool = false;
/// TLC's error the branch of Init after the last of `INIT` raises, or empty where none does
pub const INIT_EVAL_ERROR: &str = "";
/// The cfg's INVARIANTs, then its `[]P` PROPERTIES, in the order `invariants_hold` checks them
pub const INVARIANT_NAMES: &[&str] = &["Inv"];
/// The state variables, in the order `trace::var` numbers them
pub const VAR_NAMES: &[&str] = &["x"];
/// The TLC action each slot belongs to, which a counterexample prints as its operator
pub const SLOT_NAMES: &[&str] = &["Next", "Next"];
/// Ordered TLC action index of each slot
pub const TLC_ACTION_IDS: &[u32] = &[0, 1];
/// Init's states the CONSTRAINT prunes that fail a check TLC still makes on them, one code each
pub const INIT_PRUNED: &[u32] = &[];
/// The place in Init's order of each of `INIT`'s states, then of each `INIT_PRUNED` entry; empty when the places are the states' own indices
pub const INIT_AT: &[u32] = &[];
/// Init's states that satisfy the CONSTRAINT
pub const INIT: [State; 1] = [
    [0x0],
];

/// The liveness checks: the atoms each state and step is tested against, and the tableaux
pub mod live {
    use super::State;

    /// `hook` on the first `N` words of a buffer the host passes, which holds the module's
    /// width, through an array of them: a copy in and out, so no length check can panic in a
    /// kernel
    #[inline(always)]
    fn ws_words<const N: usize>(out: &mut [u64], hook: impl FnOnce(&mut [u64; N]) -> u32) -> u32 {
        let mut words = [0u64; N];
        for (w, o) in words.iter_mut().zip(out.iter()) {
            *w = *o;
        }
        let r = hook(&mut words);
        for (o, w) in out.iter_mut().zip(words) {
            *o = w;
        }
        r
    }

    pub const ON: bool = false;
    pub const STATE_ATOMS: usize = 0;
    pub const STEP_ATOMS: usize = 0;
    pub const ATOM_NAMES: &[&str] = &[];
    pub const FAIR: &[(bool, u32, u32)] = &[];
    pub const TABLEAU_ATOMS: &[u32] = &[];
    pub const INIT: &[(&str, u32)] = &[];
    pub const ACTION: &[(&str, u32)] = &[];
    pub const SOLUTIONS: &[(&[u32], &[u32], usize, &[&[u32]])] = &[];
    pub const CHECKS: &[(&str, &[(bool, &[u32], &[u32])], &[&[u32]])] = &[];
    pub const SAFETY_SINKS: &[u32] = &[];
    pub const ACTION_ATOMS: [u32; 0] = [];
    #[inline(always)]
    pub fn state(s: &State, init: bool, out: &mut [u64]) -> u32 {
        0
    }
    #[inline(always)]
    pub fn init(s: &State, out: &mut [u64]) -> u32 {
        0
    }
    #[inline(always)]
    pub fn step(s: &State, t: &State, real: bool, out: &mut [u64]) -> u32 {
        0
    }
    #[inline(always)]
    pub fn step_fault(s: &State, t: &State) -> u32 {
        0
    }
    #[inline(always)]
    pub fn atom_fault(s: &State, t: &State, k: u32) -> u32 {
        0
    }
    #[inline(always)]
    pub fn tableau(s: &State, out: &mut [u64]) -> u32 {
        0
    }
}

/// State decoding and slot-tagged successors for counterexample traces, compiled for the
/// host only so the device code is unchanged
#[cfg(not(target_arch = "nvptx64"))]
pub mod trace {
    #[allow(unused_imports)]
    use super::State;
    use core::fmt::{self, Write};

    /// The kind of a compound TLA+ value
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Kind {
        Set,
        Seq,
        Rec,
        Fun,
    }

    /// Receives a decoded TLA+ value, depth first
    pub trait Visit {
        fn int(&mut self, v: i64);
        fn boolean(&mut self, v: bool);
        fn string(&mut self, s: &'static str);
        fn model_value(&mut self, name: &'static str);
        /// Starts a compound value; a function's members follow as key, then value
        fn open(&mut self, k: Kind);
        /// Names the record field whose value follows
        fn field(&mut self, name: &'static str);
        /// Ends the innermost compound value
        fn close(&mut self);
    }

    /// Writes a decoded value as TLA+ text, the way TLC prints it
    pub struct Text<'a, W: Write> {
        w: &'a mut W,
        /// Each open compound value's kind and the members written so far
        stack: Vec<(Kind, u32)>,
        res: fmt::Result,
    }

    impl<'a, W: Write> Text<'a, W> {
        pub fn new(w: &'a mut W) -> Self {
            Text { w, stack: Vec::new(), res: Ok(()) }
        }

        /// The first write error, if any
        pub fn finish(self) -> fmt::Result {
            self.res
        }

        fn put(&mut self, s: &str) {
            if self.res.is_ok() {
                self.res = self.w.write_str(s);
            }
        }

        /// The separator before the next member of the innermost compound value
        fn item(&mut self) {
            let Some(&(k, n)) = self.stack.last() else {
                return;
            };
            match k {
                Kind::Set | Kind::Seq if n > 0 => self.put(", "),
                Kind::Fun if n % 2 == 1 => self.put(" :> "),
                Kind::Fun if n > 0 => self.put(" @@ "),
                _ => {}
            }
            // a record counts its fields as they are named
            if k != Kind::Rec
                && let Some(top) = self.stack.last_mut()
            {
                top.1 = n + 1;
            }
        }
    }

    impl<W: Write> Visit for Text<'_, W> {
        fn int(&mut self, v: i64) {
            self.item();
            if self.res.is_ok() {
                self.res = write!(self.w, "{v}");
            }
        }

        fn boolean(&mut self, v: bool) {
            self.item();
            self.put(if v { "TRUE" } else { "FALSE" });
        }

        fn string(&mut self, s: &'static str) {
            self.item();
            self.put("\"");
            // TLC escapes a string's quotes, backslashes and control characters
            for c in s.chars() {
                match c {
                    '"' => self.put("\\\""),
                    '\\' => self.put("\\\\"),
                    '\n' => self.put("\\n"),
                    '\r' => self.put("\\r"),
                    '\t' => self.put("\\t"),
                    '\x0c' => self.put("\\f"),
                    c => {
                        let mut b = [0u8; 4];
                        self.put(c.encode_utf8(&mut b));
                    }
                }
            }
            self.put("\"");
        }

        fn model_value(&mut self, name: &'static str) {
            self.item();
            self.put(name);
        }

        fn open(&mut self, k: Kind) {
            self.item();
            self.put(match k {
                Kind::Set => "{",
                Kind::Seq => "<<",
                Kind::Rec => "[",
                Kind::Fun => "(",
            });
            self.stack.push((k, 0));
        }

        fn field(&mut self, name: &'static str) {
            let n = self.stack.last().map_or(0, |t| t.1);
            if n > 0 {
                self.put(", ");
            }
            self.put(name);
            self.put(" |-> ");
            if let Some(top) = self.stack.last_mut() {
                top.1 = n + 1;
            }
        }

        fn close(&mut self) {
            let Some((k, _)) = self.stack.pop() else {
                return;
            };
            self.put(match k {
                Kind::Set => "}",
                Kind::Seq => ">>",
                Kind::Rec => "]",
                Kind::Fun => ")",
            });
        }
    }

    /// Decodes variable `i` (an index into `VAR_NAMES`) of `s`
    pub fn var<V: Visit>(s: &State, i: usize, v: &mut V) {
        ws_var(s, i, v)
    }

    /// Writes variable `i` of `s` as TLA+ text
    pub fn fmt_var<W: Write>(s: &State, i: usize, w: &mut W) -> fmt::Result {
        let mut t = Text::new(w);
        var(s, i, &mut t);
        t.finish()
    }

    /// The cursor words a trace event carries, as the module's functions take them
    const FAMW: usize = 1;

    /// Whether the slots build one successor per value a cursor walks
    pub const FAMILY: bool = true;

    /// `it` as a cursor of the module's width, zero past its end
    fn ws_cursor(it: &[u64]) -> [u64; FAMW] {
        let mut c = [0u64; FAMW];
        let n = it.len().min(FAMW);
        c[..n].copy_from_slice(&it[..n]);
        c
    }

    /// The cursor an event names to the host: a family's, none for a model without families
    fn ws_named(cursor: &[u64]) -> &[u64] {
        if FAMILY { cursor } else { &[] }
    }

    /// Decodes variable `i` (an index into `VAR_NAMES`) of the successor slot `k` builds from `s`
    /// with its cursor at `it`, from the values the slot computes before encoding them, so a
    /// successor past a CONSTRAINT bound decodes too
    pub fn pruned_var<V: Visit>(s: &State, k: u32, it: &[u64], i: usize, v: &mut V) {
        ws_pruned::pruned_var(s, k, &ws_cursor(it), i as u64, v)
    }

    /// Decodes variable `i` of the initial state at index `j` of `INIT_PRUNED`
    pub fn init_pruned_var<V: Visit>(j: usize, i: usize, v: &mut V) {
        ws_pruned::init_pruned_var(j, i, v)
    }

    /// Writes `pruned_var` as TLA+ text
    pub fn fmt_pruned_var<W: Write>(s: &State, k: u32, it: &[u64], i: usize, w: &mut W) -> fmt::Result {
        let mut t = Text::new(w);
        pruned_var(s, k, it, i, &mut t);
        t.finish()
    }

    /// Writes `init_pruned_var` as TLA+ text
    pub fn fmt_init_pruned_var<W: Write>(j: usize, i: usize, w: &mut W) -> fmt::Result {
        let mut t = Text::new(w);
        init_pruned_var(j, i, &mut t);
        t.finish()
    }

    /// Calls its closure with each kept successor, once per copy
    struct WsKept<'f, F>(&'f mut F);

    impl<F: FnMut(u32, &State)> super::TraceSink for WsKept<'_, F> {
        fn trace_kept(&mut self, slot: u32, copies: u32, state: &State) -> bool {
            for _ in 0..copies {
                (self.0)(slot, state);
            }
            false
        }

        fn trace_overflow(&mut self, _: u32, _: u64, _: bool, _: &[u64]) -> bool {
            false
        }

        fn trace_pruned(&mut self, _: u32, _: u32, _: &[u64]) -> bool {
            false
        }
        fn trace_build(&mut self, _: u32, _: u32, _: u32, _: u32, _: u64, _: &[u64], _: &State) -> bool {
            false
        }
    }

    /// Every successor of `s` that Next builds and the CONSTRAINT keeps, each with the slot that
    /// built it (an index into `SLOT_NAMES`), in the order `successors` emits them and as many
    /// times
    pub fn successors<F: FnMut(u32, &State)>(s: &State, mut f: F) {
        super::traced_builds(s, &mut WsKept(&mut f));
    }

    /// Calls its closure with each pruned successor that fails a check TLC still makes on it
    struct WsPruned<'f, F>(&'f mut F);

    impl<F: FnMut(u32, u32, &[u64])> super::TraceSink for WsPruned<'_, F> {
        fn trace_kept(&mut self, _: u32, _: u32, _: &State) -> bool {
            false
        }

        fn trace_overflow(&mut self, _: u32, _: u64, _: bool, _: &[u64]) -> bool {
            false
        }

        fn trace_pruned(&mut self, slot: u32, code: u32, cursor: &[u64]) -> bool {
            (self.0)(slot, code, ws_named(cursor));
            false
        }
        fn trace_build(&mut self, _: u32, _: u32, _: u32, _: u32, _: u64, _: &[u64], _: &State) -> bool {
            false
        }
    }

    /// Every successor of `s` that CONSTRAINT or ACTION_CONSTRAINT prunes and that fails a check
    /// TLC still makes on it: its slot, the failure's code as `Sink::pruned` takes it and the
    /// cursor its slot started from, in the order `successors` reaches them
    pub fn pruned<F: FnMut(u32, u32, &[u64])>(s: &State, mut f: F) {
        if true {
            super::traced_successors(s, &mut WsPruned(&mut f));
        }
    }

    /// Calls its closure with each build that stops the search
    struct WsOverflows<'a, F> {
        s: &'a State,
        cuts: bool,
        f: &'a mut F,
    }

    impl<F: FnMut(u32, u32, u64, &[u64])> super::TraceSink for WsOverflows<'_, F> {
        fn trace_kept(&mut self, _: u32, _: u32, _: &State) -> bool {
            false
        }

        fn trace_overflow(&mut self, slot: u32, site: u64, check: bool, cursor: &[u64]) -> bool {
            // a failed check names its fault; a count past MULT_MAX overflows at FORK_SITE
            let code = if check {
                super::trace_fault(self.s, slot, &ws_cursor(cursor))
            } else {
                1
            };
            (self.f)(slot, code, site, ws_named(cursor));
            false
        }

        fn trace_pruned(&mut self, slot: u32, code: u32, cursor: &[u64]) -> bool {
            if self.cuts && code == 134217728 {
                (self.f)(slot, 1, 18446744073709551614, ws_named(cursor));
            }
            false
        }

        fn trace_build(&mut self, _: u32, _: u32, _: u32, _: u32, _: u64, _: &[u64], _: &State) -> bool {
            false
        }
    }

    /// Every build whose action, from `s`, gives a value outside the state encoding or raises an
    /// evaluation error, in the order `successors` makes them, a family's copy by copy, with its
    /// slot, the `FAULT_*` code of the check that failed, the overflow site it left (0 for an
    /// error TLC raises, NO_SITE for one that names none, FORK_SITE for a branch count past
    /// MULT_MAX) and the cursor its slot started from, which `pruned_var` decodes the successor of
    /// when the code is flagged FAULT_PRUNING; with `cuts`, also each pruned successor whose
    /// sequence its slot cut short, as FAULT_OVERFLOW at TRUNCATED_SITE
    pub fn overflows<F: FnMut(u32, u32, u64, &[u64])>(s: &State, cuts: bool, mut f: F) {
        let mut sink = WsOverflows { s, cuts, f: &mut f };
        if cuts && true {
            super::traced_successors(s, &mut sink);
        } else {
            super::traced_builds(s, &mut sink);
        }
    }
    /// Decodes variable `i` (an index into `VAR_NAMES`) of `s`
    pub fn ws_var<V: Visit>(s: &State, i: usize, v: &mut V) {
        match i {
            0 => ws_var0(s, v),
            _ => {}
        }
    }

    /// Bits `off..off + width` of `x`, 0 for an empty field
    fn ws_bits(x: u128, off: u32, width: u32) -> u128 {
        if width == 0 {
            return 0;
        }
        let mask = if width >= 128 {
            u128::MAX
        } else {
            (1u128 << width) - 1
        };
        x.checked_shr(off).unwrap_or(0) & mask
    }

    /// Bits `off..off + width` of state word `word`
    fn ws_leaf(s: &State, word: usize, off: u32, width: u32) -> u128 {
        ws_bits(u128::from(s[word]), off, width)
    }

    /// Bits `off..off + width` of the words `ws`, low word first, for `width` at most 64; 0 past
    /// them
    fn ws_words_bits(ws: &[u64], off: u32, width: u32) -> u128 {
        let i = (off / 64) as usize;
        let Some(&lo) = ws.get(i) else { return 0 };
        let hi = ws.get(i + 1).copied().unwrap_or(0);
        ws_bits(u128::from(lo) | (u128::from(hi) << 64), off % 64, width.min(64))
    }

    /// The offset of element `i` of `elem_bits` bits each after a `len_bits` length, saturating
    fn ws_at(len_bits: u32, elem_bits: u32, i: u32) -> u32 {
        elem_bits
            .checked_mul(i)
            .and_then(|o| o.checked_add(len_bits))
            .unwrap_or(u32::MAX)
    }

    /// A sparse set member's packed bits from its order key: each part `(key_off, off, width,
    /// set)` moves `width` key bits to `off`, a bitset's reversed and complemented
    fn ws_member_bits(key: &[(u32, u32, u32, bool)], k: u128) -> u128 {
        key.iter().fold(0, |c, &(key_off, off, width, set)| {
            let b = ws_bits(k, key_off, width);
            let b = if set {
                (!b & ws_bits(u128::MAX, 0, width))
                    .reverse_bits()
                    .checked_shr(128 - width)
                    .unwrap_or(0)
            } else {
                b
            };
            c | b << off
        })
    }

    /// Which of a variable domain's present keys `has` the value keys as a sequence (`Kind::Seq`,
    /// over the universe positions `pre` of keys 1, 2, ...), a record (`Kind::Rec`, when every
    /// present key is a name) or `k :> v` pairs, as `warpspec_trace::layout` keys a function
    fn ws_dom_kind(len: usize, pre: &[usize], names: &[bool], has: &dyn Fn(usize) -> bool) -> Kind {
        let n = (0..len).filter(|&i| has(i)).count();
        if n <= pre.len() && pre[..n].iter().all(|&i| has(i)) {
            Kind::Seq
        } else if (0..len).filter(|&i| has(i)).all(|i| names[i]) {
            Kind::Rec
        } else {
            Kind::Fun
        }
    }

    /// Decodes variable "x"
    fn ws_var0<V: Visit>(s: &State, v: &mut V) {
        let r1: u128 = ws_leaf(s, 0, 0, 2);
        v.int((r1 as u64 as i64).wrapping_add(0i64));
    }


    /// The module's decoders of pruned successors
    mod ws_pruned {
        use super::{Kind, Visit};
        use super::super::*;

        pub fn pruned_build<V: Visit>(s: &[u64; 1], t: &mut [u64; 1], k: u32, it: &mut [u64; 1], ws_v: &mut V) -> u32 {
            match k {
                0u32 => {
                    let want: u64 = it[0u64 as usize];
                    let mut at: u64 = 0u64;
                    let v0: i64 = ((s[0u64 as usize] & 3u64) as i64).wrapping_add(0i64);
                    let v1: i64 = v0.wrapping_add(1i64);
                    let v2: bool = v1 >= (-2147483648i64);
                    let v3: bool = v1 <= 2147483647i64;
                    let v4: bool = v2 && v3;
                    if !v4 {
                        t[0u64 as usize] = 0u64;
                        it[0u64 as usize] = 0u64;
                        return 7u32;
                    }
                    let x0: i64 = v1;
                    if !((x0 >= 0i64) && (x0 <= 3i64)) {
                        t[0u64 as usize] = 18446744073709551615u64;
                        it[0u64 as usize] = 0u64;
                        return 7u32;
                    }
                    t[0u64 as usize] = (t[0u64 as usize] & 18446744073709551612u64) | ((x0.wrapping_sub(0i64) as u64) & 3u64);
                    let v5: bool = v1 <= 1i64;
                    if v5 {
                        if at == want {
                            it[0u64 as usize] = at.wrapping_add(1u64);
                            return 4u32;
                        }
                        at = at.wrapping_add(1u64);
                    } else {
                        if at == want {
                            it[0u64 as usize] = at.wrapping_add(1u64);
                            return 5u32;
                        }
                        at = at.wrapping_add(1u64);
                    }
                    it[0u64 as usize] = 0u64;
                    return 2u32;
                }
                1u32 => {
                    let want_1: u64 = it[0u64 as usize];
                    let mut at_1: u64 = 0u64;
                    let v6: i64 = ((s[0u64 as usize] & 3u64) as i64).wrapping_add(0i64);
                    let v7: i64 = v6.wrapping_add(2i64);
                    let v8: bool = v7 >= (-2147483648i64);
                    let v9: bool = v7 <= 2147483647i64;
                    let v10: bool = v8 && v9;
                    if !v10 {
                        t[0u64 as usize] = 0u64;
                        it[0u64 as usize] = 0u64;
                        return 7u32;
                    }
                    let x0_1: i64 = v7;
                    if !((x0_1 >= 0i64) && (x0_1 <= 3i64)) {
                        t[0u64 as usize] = 18446744073709551615u64;
                        it[0u64 as usize] = 0u64;
                        return 7u32;
                    }
                    t[0u64 as usize] = (t[0u64 as usize] & 18446744073709551612u64) | ((x0_1.wrapping_sub(0i64) as u64) & 3u64);
                    let v11: bool = v7 <= 1i64;
                    if v11 {
                        if at_1 == want_1 {
                            it[0u64 as usize] = at_1.wrapping_add(1u64);
                            return 4u32;
                        }
                        at_1 = at_1.wrapping_add(1u64);
                    } else {
                        if at_1 == want_1 {
                            it[0u64 as usize] = at_1.wrapping_add(1u64);
                            return 5u32;
                        }
                        at_1 = at_1.wrapping_add(1u64);
                    }
                    it[0u64 as usize] = 0u64;
                    return 2u32;
                }
                _ => {
                    return 7u32;
                }
            }
        }

        pub fn pruned_var<V: Visit>(s: &[u64; 1], k: u32, it: &[u64; 1], i: u64, ws_v: &mut V) {
            let mut t: [u64; 1] = *s;
            let mut cur: [u64; 1] = *it;
            if !((pruned_build(s, &mut t, k, &mut cur, ws_v) & 3u32) == 1u32) {
                panic!("invalid pruned state reconstruction");
                return;
            }
            match i {
                0u64 => {
                    let shown: i64 = ((t[0u64 as usize] & 3u64) as i64).wrapping_add(0i64);
                    ws_v.int(shown);
                    return;
                }
                _ => {
                    return;
                }
            }
        }

        pub fn init_pruned_var<V: Visit>(ws_j: usize, ws_i: usize, ws_v: &mut V) {
            match (ws_j, ws_i) {
                _ => {}
            }
        }
    }
}
