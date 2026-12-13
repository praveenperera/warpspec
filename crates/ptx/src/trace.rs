//! The counterexample kernels of the search's module, bfs.cuh's `ws_tr_*`: what the host
//! needs to rebuild a level's edges after the search found a violation
//!
//! - `ws_tr_eval(cur, n, fp, code)`: each state's fingerprint and `invariants_hold` code
//! - `ws_tr_count(cur, n, kids, generated, over, over_site, npruned)`: per state, its
//!   successors kept (one per copy a build counts), what `successors` returns, the slot of
//!   the first build that overflowed or whose pruned sequence was cut short (`u32::MAX` for
//!   none) with the overflow site it left (`TRUNCATED_SITE` for a cut, `FORK_SITE` for a
//!   count past `MULT_MAX`, `NO_SITE` for none), and the builds whose pruned successor failed
//!   an invariant; each count saturates at `u32::MAX`
//! - `ws_tr_emit(cur, n, first, out, fp, code, slot, pfirst, pcode, pslot, pafter, pit)`: per
//!   state, from index `first[i]` on, each kept successor's words, fingerprint, invariant code
//!   and slot, and from index `pfirst[i]` on each pruned one that failed an invariant: its
//!   code, slot, kept-before count and the cursor its slot built it from, `max(FAM, 1)` words
//!
//! Every parameter is 8 bytes, a pointer or a u64; `kids`, `generated`, `over`, `npruned`,
//! `code`, `slot`, `pcode`, `pslot` and `pafter` are u32 arrays, the rest u64. One thread takes one
//! state. The successors come in the order `successors` emits them, which needs the slot of
//! each, so the kernels walk the slots themselves over the functions every generated model has
//! (`enabled`, `build`, `cursor_done` and `pruned` when it has them), as lir/src/traced.rs
//! does in MSL. A pruned successor's invariants are never computed: `pruned` gives its code

use warpspec_lir::ir::{ConstVal, Func, Module};

use crate::isa::{Body, Class, Cmp, Function, Inst, It, Mt, Op1, Op2, PLogic, Reg, Space, Src};
use crate::kernels::{
    FINGERPRINT_FN, INVARIANTS_FN, Kernels, entry, entry_addr, load_state, mov, params,
    store_state, tid, update,
};
use crate::lower::{DataSet, ModuleCx, R, Val, translate, translate_out};

/// `build`'s results, from `warpspec-abi`
const BUILT: u64 = warpspec_abi::BUILT as u64;
const CONSTRAINED: u64 = warpspec_abi::CONSTRAINED as u64;
const DISABLED: u64 = warpspec_abi::DISABLED as u64;
const OVERFLOW: u64 = warpspec_abi::OVERFLOW as u64;
const OUTCOME_MASK: u64 = warpspec_abi::OUTCOME_MASK as u64;
const COUNT_SHIFT: u64 = warpspec_abi::COUNT_SHIFT as u64;

/// The overflow sites the count kernel names beside the generator's own, from `warpspec-abi`:
/// no overflow, a sequence a pruned successor cut short, and a branch count past `MULT_MAX`
pub(crate) const NO_SITE: u64 = warpspec_abi::NO_SITE;
pub(crate) const TRUNCATED_SITE: u64 = warpspec_abi::TRUNCATED_SITE;
pub(crate) const FORK_SITE: u64 = warpspec_abi::FORK_SITE;

/// The functions that build a state's successors slot by slot
pub(crate) struct Slots<'m> {
    enabled: &'m Func,
    build: &'m Func,
    /// Whether a slot is done, for a model with families, whose slots build one successor
    /// per value their cursor walks
    cursor_done: Option<&'m Func>,
    /// The checks on a pruned successor, for a model lowered with them
    pruned: Option<&'m Func>,
    /// Words of a cursor, `max(FAM, 1)`
    famw: u64,
}

impl<'m> Slots<'m> {
    pub fn of(m: &Module, cx: &ModuleCx<'m>) -> R<Self> {
        let fam = m
            .consts
            .iter()
            .find_map(|c| match (c.name.as_str(), &c.value) {
                ("FAM", ConstVal::Int(v)) => Some(*v),
                _ => None,
            });
        let cursor_done = cx.get("cursor_done");
        let build = cx.func("build")?;
        let fam = match (cursor_done, fam) {
            (Some(_), Some(n)) => u64::try_from(n).map_err(|_| "FAM out of range")?,
            (Some(_), None) => return Err("the model has cursor_done but no FAM".into()),
            (None, _) => 0,
        };
        let params = if cursor_done.is_some() { 4 } else { 3 };
        if build.params.len() != params {
            return Err(format!(
                "build takes {} parameters, not the {params} of its model",
                build.params.len()
            ));
        }
        let pruned = cx.get("pruned");
        let slots = warpspec_abi::trace_recovery::TraceSlots::from_model(
            m.meta.pruned_checks,
            m.meta.pruned_lowered,
            pruned.is_some(),
        )?;
        Ok(Slots {
            enabled: cx.func("enabled")?,
            build,
            cursor_done,
            pruned: match slots {
                warpspec_abi::trace_recovery::TraceSlots::Kept => None,
                warpspec_abi::trace_recovery::TraceSlots::WithPruned => pruned,
            },
            famw: fam.max(1),
        })
    }
}

/// One build of slot `k`, as [`traced`] hands it to a kernel: `r` packs the copies TLC
/// counts above the result (`r >> 2`, `r & 3`), `t` is the successor, `from` the cursor the
/// slot built it from, zeros for a slot with no families
struct Build {
    k: Reg,
    r: Reg,
    t: Vec<Reg>,
    from: Vec<Reg>,
}

type OnBuild<'a> = dyn FnMut(&mut Body, &mut DataSet, &Build) -> R<()> + 'a;

fn state_val(s: &[Reg]) -> Val {
    Val::Agg(s.iter().map(|&r| Val::S(r)).collect())
}

/// The scalars of `v`, each a register
fn regs(v: &Val) -> Vec<Reg> {
    let mut out = Vec::new();
    v.leaves(&mut out);
    out
}

/// Every build of the state `s`, in the order `successors` makes them: the slots of the
/// enabled mask bit by bit, a family slot from a zero cursor until `cursor_done`
fn traced<'m>(
    cx: &ModuleCx<'m>,
    slots: &Slots<'m>,
    data: &mut DataSet,
    b: &mut Body,
    s: &[Reg],
    on_build: &mut OnBuild,
) -> R<()> {
    let state = state_val(s);
    let mask = regs(&translate(
        cx,
        data,
        b,
        slots.enabled,
        vec![state.clone()],
        None,
    )?);
    let Some((&last, rest)) = mask.split_last() else {
        return Err("enabled returns no mask words".into());
    };
    let w = b.imm(Class::B32, 0);
    let (wtop, wend) = (b.label(), b.label());
    b.place(wtop);
    let past = b.setp(Cmp::Ge, It::U32, w, mask.len() as u64);
    b.branch(past, true, wend);
    // word w of the mask, picked with selects as MASK_WORDS is small
    let bits = b.copy(last);
    for (j, &m) in rest.iter().enumerate() {
        let hit = b.setp(Cmp::Eq, It::U32, w, j as u64);
        b.push(Inst::Selp {
            t: It::U64,
            d: bits,
            a: Src::Reg(m),
            b: Src::Reg(bits),
            p: hit,
        });
    }
    let (btop, bend) = (b.label(), b.label());
    b.place(btop);
    let none = b.setp(Cmp::Eq, It::U64, bits, 0);
    b.branch(none, true, bend);
    let rev = b.op1(Op1::Brev, It::U64, bits);
    let tz = b.op1(Op1::Clz, It::U64, rev);
    let base = b.op2(Op2::Shl, It::U32, w, 6);
    let k = b.op2(Op2::Add, It::U32, base, tz);
    let low = b.op2(Op2::Sub, It::U64, bits, 1);
    update(b, Op2::And, It::U64, bits, low);
    match slots.cursor_done {
        None => {
            let from: Vec<Reg> = (0..slots.famw).map(|_| b.imm(Class::B64, 0)).collect();
            let args = vec![state.clone(), state.clone(), Val::S(k)];
            let (r, outs) = translate_out(cx, data, b, slots.build, args, None)?;
            let [t] = outs.as_slice() else {
                return Err("build has not one &mut parameter".into());
            };
            let build = Build {
                k,
                r: r_of(&r)?,
                t: regs(t),
                from,
            };
            on_build(b, data, &build)?;
        }
        Some(done) => {
            let it: Vec<Reg> = (0..slots.famw).map(|_| b.imm(Class::B64, 0)).collect();
            let ftop = b.label();
            b.place(ftop);
            let from: Vec<Reg> = it.iter().map(|&r| b.copy(r)).collect();
            let args = vec![state.clone(), state.clone(), Val::S(k), state_val(&it)];
            let (r, outs) = translate_out(cx, data, b, slots.build, args, None)?;
            let [t, next] = outs.as_slice() else {
                return Err("build has not two &mut parameters".into());
            };
            for (&d, v) in it.iter().zip(regs(next)) {
                mov(b, d, v);
            }
            let build = Build {
                k,
                r: r_of(&r)?,
                t: regs(t),
                from,
            };
            on_build(b, data, &build)?;
            let fin = translate(cx, data, b, done, vec![state_val(&it)], None)?;
            let Val::S(fin) = fin else {
                return Err("cursor_done returns no bool".into());
            };
            b.branch(fin, false, ftop);
        }
    }
    b.goto(btop);
    b.place(bend);
    update(b, Op2::Add, It::U32, w, 1);
    b.goto(wtop);
    b.place(wend);
    Ok(())
}

fn r_of(r: &Val) -> R<Reg> {
    match r {
        Val::S(r) if r.class == Class::B32 => Ok(*r),
        _ => Err("build returns no u32".into()),
    }
}

/// A build's `r` as `successors` reads it
struct Split {
    /// Its result
    c: Reg,
    /// The copies TLC counts, one for a count past `MULT_MAX`, which `build` packs as 0
    j: Reg,
    /// Whether the count passed `MULT_MAX`, which stops the run as an overflow
    wide: Reg,
}

fn split(b: &mut Body, r: Reg) -> Split {
    let c = b.op2(Op2::And, It::U32, r, OUTCOME_MASK);
    let raw = b.op2(Op2::Shr, It::U32, r, COUNT_SHIFT);
    let j = b.op2(Op2::Max, It::U32, raw, 1);
    let zero = b.setp(Cmp::Eq, It::U32, raw, 0);
    let on = b.setp(Cmp::Ne, It::U32, c, DISABLED);
    let wide = b.plogic(PLogic::And, zero, on);
    Split { c, j, wide }
}

/// Stores the u32 `v` at element `i` of the u32 array `base`
/// `acc += add` on u32s, held at `u32::MAX` once the sum passes it
fn saturating_add(b: &mut Body, acc: Reg, add: Reg) {
    let sum = b.op2(Op2::Add, It::U32, acc, add);
    let wrapped = b.setp(Cmp::Lt, It::U32, sum, acc);
    b.push(Inst::Selp {
        t: It::U32,
        d: acc,
        a: Src::Imm(u64::from(u32::MAX)),
        b: Src::Reg(sum),
        p: wrapped,
    });
}

fn store_u32(b: &mut Body, base: Reg, i: Reg, v: impl Into<Src>) {
    let off = b.op2(Op2::Mul, It::U64, i, 4);
    let a = b.op2(Op2::Add, It::U64, base, off);
    b.push(Inst::St {
        sp: Space::Global,
        mt: Mt::U32,
        a,
        off: 0,
        v: v.into(),
    });
}

/// Whether a build with result `c` pruned its successor, the builds whose `pruned` code counts
fn pruned_build(b: &mut Body, c: Reg) -> Reg {
    b.setp(Cmp::Eq, It::U32, c, CONSTRAINED)
}

impl<'m> Kernels<'_, 'm> {
    /// The state of thread `t` of a kernel over `cur`, going to `done` past `n`
    fn state_of(&self, b: &mut Body, cur: Reg, n: Reg, done: u32) -> (Reg, Vec<Reg>) {
        let t = tid(b);
        let out = b.setp(Cmp::Ge, It::U64, t, n);
        b.branch(out, true, done);
        let a = entry_addr(b, cur, t, self.w);
        (t, load_state(b, a, self.w))
    }

    /// `ws_tr_eval(cur, n, fp, code)`
    pub(crate) fn tr_eval(&self) -> Function {
        const P: [&str; 4] = ["p_cur", "p_n", "p_fp", "p_code"];
        let mut b = Body::default();
        let p = params(&mut b, &P, &[true, false, true, true]);
        let done = b.label();
        let (t, s) = self.state_of(&mut b, p[0], p[1], done);
        let fp = b
            .call(FINGERPRINT_FN, Some(Class::B64), s.clone())
            .expect("a return register");
        let at = entry_addr(&mut b, p[2], t, 1);
        store_state(&mut b, at, &[fp]);
        let c = b
            .call(INVARIANTS_FN, Some(Class::B32), s)
            .expect("a return register");
        store_u32(&mut b, p[3], t, c);
        b.place(done);
        b.push(Inst::Ret);
        entry("ws_tr_eval", &P, b)
    }

    /// `ws_tr_count(cur, n, kids, generated, over, over_site, npruned)`
    pub(crate) fn tr_count(&self, slots: &Slots<'m>, data: &mut DataSet) -> R<Function> {
        const P: [&str; 7] = [
            "p_cur",
            "p_n",
            "p_kids",
            "p_generated",
            "p_over",
            "p_over_site",
            "p_npruned",
        ];
        let mut b = Body::default();
        let p = params(&mut b, &P, &[true, false, true, true, true, true, true]);
        let done = b.label();
        let (t, s) = self.state_of(&mut b, p[0], p[1], done);
        let kids = b.imm(Class::B32, 0);
        let generated = b.imm(Class::B32, 0);
        let over = b.imm(Class::B32, u64::from(u32::MAX));
        // the first pruned sequence cut short; of it and `over`, only the build the walk meets
        // first is set, as the CPU runner names it
        let trunc = b.imm(Class::B32, u64::from(u32::MAX));
        // the overflow site the build at `over` left in its successor's first word
        let site = b.imm(Class::B64, NO_SITE);
        let npruned = b.imm(Class::B32, 0);
        let codes = self.pruned;
        // the first build to report takes `d`, while neither `d` nor `other` is set; whether
        // it took it
        let first_of = |b: &mut Body, d: Reg, other: Reg, p: Reg, k: Reg| -> Reg {
            let unset = b.setp(Cmp::Eq, It::U32, d, u64::from(u32::MAX));
            let free = b.setp(Cmp::Eq, It::U32, other, u64::from(u32::MAX));
            let take = b.plogic(PLogic::And, p, unset);
            let take = b.plogic(PLogic::And, take, free);
            b.push(Inst::Selp {
                t: It::U32,
                d,
                a: Src::Reg(k),
                b: Src::Reg(d),
                p: take,
            });
            take
        };
        let cx = self.cx;
        let mut on_build = |b: &mut Body, data: &mut DataSet, bd: &Build| -> R<()> {
            let Split { c, j, wide } = split(b, bd.r);
            let enabled = b.setp(Cmp::Ne, It::U32, c, DISABLED);
            let add = b.selp(It::U32, j, 0, enabled);
            // saturating, as `successors` counts, so builds that together count past a u32
            // never wrap to a deadlock's 0
            saturating_add(b, generated, add);
            let built = b.setp(Cmp::Eq, It::U32, c, BUILT);
            let add = b.selp(It::U32, j, 0, built);
            // saturating, so the host refuses a state whose kept copies pass a u32 rather
            // than lay out a wrapped count the emit pass writes past
            saturating_add(b, kids, add);
            let check = b.setp(Cmp::Eq, It::U32, c, OVERFLOW);
            let ovf = b.plogic(PLogic::Or, check, wide);
            let took = first_of(b, over, trunc, ovf, bd.k);
            if let Some(&first) = bd.t.first() {
                // a count past MULT_MAX on a build no check of which failed leaves the
                // successor in its first word, not a site
                let named = b.selp(It::U64, first, FORK_SITE, check);
                b.push(Inst::Selp {
                    t: It::U64,
                    d: site,
                    a: Src::Reg(named),
                    b: Src::Reg(site),
                    p: took,
                });
            }
            if let Some(pruned) = slots.pruned {
                let skip = b.label();
                let checked = pruned_build(b, c);
                b.branch(checked, false, skip);
                let code = pruned_code(cx, data, b, pruned, &s, bd)?;
                let (truncated, inv) = codes.classify(b, code);
                first_of(b, trunc, over, truncated, bd.k);
                let add = b.selp(It::U32, 1, 0, inv);
                saturating_add(b, npruned, add);
                b.place(skip);
            }
            Ok(())
        };
        traced(cx, slots, data, &mut b, &s, &mut on_build)?;
        let none = b.setp(Cmp::Eq, It::U32, over, u64::from(u32::MAX));
        // a sequence cut short names TRUNCATED_SITE, as the CPU runner names it
        let cut = b.setp(Cmp::Ne, It::U32, trunc, u64::from(u32::MAX));
        let cut_site = b.selp(It::U64, TRUNCATED_SITE, NO_SITE, cut);
        b.push(Inst::Selp {
            t: It::U64,
            d: site,
            a: Src::Reg(cut_site),
            b: Src::Reg(site),
            p: none,
        });
        b.push(Inst::Selp {
            t: It::U32,
            d: over,
            a: Src::Reg(trunc),
            b: Src::Reg(over),
            p: none,
        });
        for (base, v) in [
            (p[2], kids),
            (p[3], generated),
            (p[4], over),
            (p[6], npruned),
        ] {
            store_u32(&mut b, base, t, v);
        }
        let a = entry_addr(&mut b, p[5], t, 1);
        store_state(&mut b, a, &[site]);
        b.place(done);
        b.push(Inst::Ret);
        Ok(entry("ws_tr_count", &P, b))
    }

    /// `ws_tr_emit(cur, n, first, out, fp, code, slot, pfirst, pcode, pslot, pafter, pit)`
    pub(crate) fn tr_emit(&self, slots: &Slots<'m>, data: &mut DataSet) -> R<Function> {
        const P: [&str; 12] = [
            "p_cur", "p_n", "p_first", "p_out", "p_fp", "p_code", "p_slot", "p_pfirst", "p_pcode",
            "p_pslot", "p_pafter", "p_pit",
        ];
        let mut b = Body::default();
        let mut ptrs = [true; 12];
        ptrs[1] = false;
        let p = params(&mut b, &P, &ptrs);
        let [
            cur,
            n,
            first,
            out,
            fp_out,
            code_out,
            slot_out,
            pfirst,
            pcode,
            pslot,
            pafter,
            pit,
        ] = [
            p[0], p[1], p[2], p[3], p[4], p[5], p[6], p[7], p[8], p[9], p[10], p[11],
        ];
        let done = b.label();
        let (t, s) = self.state_of(&mut b, cur, n, done);
        let a = entry_addr(&mut b, first, t, 1);
        let base_at = b.ld(Space::GlobalNc, Mt::U64, a, 0);
        let at = b.copy(base_at);
        let a = entry_addr(&mut b, pfirst, t, 1);
        let pat = b.ld(Space::GlobalNc, Mt::U64, a, 0);
        let pat = b.copy(pat);
        let (w, famw, codes, cx) = (self.w, slots.famw, self.pruned, self.cx);
        let mut on_build = |b: &mut Body, data: &mut DataSet, bd: &Build| -> R<()> {
            let Split { c, j, .. } = split(b, bd.r);
            let skip = b.label();
            let kept = b.setp(Cmp::Eq, It::U32, c, BUILT);
            b.branch(kept, false, skip);
            let fp = b
                .call(FINGERPRINT_FN, Some(Class::B64), bd.t.clone())
                .expect("a return register");
            let code = b
                .call(INVARIANTS_FN, Some(Class::B32), bd.t.clone())
                .expect("a return register");
            // one record per copy TLC counts, as `successors` emits each
            let left = b.copy(j);
            let (top, end) = (b.label(), b.label());
            b.place(top);
            let gone = b.setp(Cmp::Eq, It::U32, left, 0);
            b.branch(gone, true, end);
            update(b, Op2::Sub, It::U32, left, 1);
            let a = entry_addr(b, out, at, w);
            store_state(b, a, &bd.t);
            let a = entry_addr(b, fp_out, at, 1);
            store_state(b, a, &[fp]);
            store_u32(b, code_out, at, code);
            store_u32(b, slot_out, at, bd.k);
            update(b, Op2::Add, It::U64, at, 1);
            b.goto(top);
            b.place(end);
            b.place(skip);
            if let Some(pruned) = slots.pruned {
                let skip = b.label();
                let checked = pruned_build(b, c);
                b.branch(checked, false, skip);
                let code = pruned_code(cx, data, b, pruned, &s, bd)?;
                let (_, inv) = codes.classify(b, code);
                b.branch(inv, false, skip);
                store_u32(b, pcode, pat, code);
                store_u32(b, pslot, pat, bd.k);
                let diff = b.op2(Op2::Sub, It::U64, at, base_at);
                let after = b.cvt(It::U32, It::U64, diff);
                store_u32(b, pafter, pat, after);
                let a = entry_addr(b, pit, pat, famw);
                store_state(b, a, &bd.from);
                update(b, Op2::Add, It::U64, pat, 1);
                b.place(skip);
            }
            Ok(())
        };
        traced(cx, slots, data, &mut b, &s, &mut on_build)?;
        b.place(done);
        b.push(Inst::Ret);
        Ok(entry("ws_tr_emit", &P, b))
    }
}

/// `pruned(s, k, from)`, the code of the checks on the successor a build pruned
fn pruned_code<'m>(
    cx: &ModuleCx<'m>,
    data: &mut DataSet,
    b: &mut Body,
    pruned: &'m Func,
    s: &[Reg],
    bd: &Build,
) -> R<Reg> {
    let args = vec![state_val(s), Val::S(bd.k), state_val(&bd.from)];
    match translate(cx, data, b, pruned, args, None)? {
        Val::S(c) if c.class == Class::B32 => Ok(c),
        _ => Err("pruned returns no u32".into()),
    }
}
