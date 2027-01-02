//! The kernels beyond the BFS levels on the host simulator: the checks on pruned states a
//! search folds in, the counterexample kernels (`ws_tr_*`) against the slot functions as the
//! interpreter runs them, and the simulation kernels (`ws_sim_*`) against the CPU's walks,
//! the interpreter stepping cu/sim.cuh's generator, and its fixed seeded counts

use super::each::each;
use super::*;
use crate::trace::{NO_SITE, TRUNCATED_SITE};
use warpspec_abi::trace_recovery::TraceSlots;
use warpspec_abi::walk::{MAX_DEVICE_RETRIES, Rng, StepRule, visiting_order};
use warpspec_abi::{BuildOutcome, TracedBuild, pack_build};
use warpspec_lir::traced::{Event, Outcome, TraceWalk};
use warpspec_lir::{VerifiedModule, VerifyError};

/// The u32s of the u32 array `a` of `n` elements
fn u32s(mc: &Machine, a: u64, n: u64) -> Vec<u32> {
    mc.mem
        .words(a, n.div_ceil(2))
        .into_iter()
        .flat_map(|w| [w as u32, (w >> 32) as u32])
        .take(n as usize)
        .collect()
}

// ---- pruned checks in the search

/// trace_pruned's Inv fails only at x = 4, which CONSTRAINT x <= 3 prunes: the kernels of a
/// module lowered with the checks stop on it as TLC does, one lowered without them is no
/// verdict module and emits only as a probe, and every model that checks pruned states
/// searches as the interpreter does
#[test]
fn pruned_checks_fold_into_the_search() {
    let target = Target::new(89).expect("sm_89");
    let (m, dropped) = packed::recorded("trace_pruned").expect("trace_pruned");
    assert_eq!(
        verify(dropped.clone().into_module()),
        Err(VerifyError::DroppedPrunedChecks)
    );
    assert!(crate::emit_skipping_pruned_checks(&gpu(&dropped), target).is_ok());

    assert!(m.meta.checks.pruned_codes().is_some() && crate::emit(&gpu(&m), target).is_ok());
    let p = ptx(&m);
    let levels = ptx_search(&m, &p, 400, 0, u64::MAX);
    let (st, _) = levels.last().and_then(Clone::clone).expect("a last level");
    assert_eq!(st[3], ERR_INVARIANT, "{levels:?}");
    assert_eq!(st[4], 0xffff_ffff - 1, "Inv is code 1");
    // the search lowered without the checks passes the same states
    let clean = ptx_search(&dropped, &ptx(&dropped), 400, 0, u64::MAX);
    assert!(
        clean.iter().flatten().all(|(st, _)| st[3] == 0),
        "{clean:?}"
    );

    let mut compared = 0;
    for (name, m, _) in trace_models().filter(|(_, m, _)| m.meta.checks.pruned_codes().is_some()) {
        let it = Interp::new(&m).expect("an interpreter");
        let p = ptx(&m);
        let dl = m.meta.check_deadlock;
        let want = interp_search(&m, &it, 400, dl);
        let got = ptx_search(&m, &p, 400, u64::from(dl) * abi::FLAG_DEADLOCK, u64::MAX);
        assert_eq!(got, want, "{name}");
        compared += 1;
    }
    assert!(compared >= 20, "{compared} models");
}

// ---- the counterexample kernels

/// One build that pruned an invariant's failure: its code, slot, cursor and the copies TLC
/// counts
#[derive(Clone, Debug, PartialEq, Eq)]
struct PrunedRec {
    code: u32,
    slot: u32,
    after_kids: u32,
    from: Vec<u64>,
}

/// What the trace kernels give for one state
#[derive(Clone, Debug, PartialEq, Eq)]
struct Traced {
    fp: u64,
    code: u32,
    /// (slot, successor, fingerprint, invariant code), in emission order
    kept: Vec<(u32, Vec<u64>, u64, u32)>,
    generated: u32,
    over: u32,
    /// The overflow site the build at `over` left, `TRUNCATED_SITE` for a sequence its
    /// pruned successor cut short, `NO_SITE` for none
    site: u64,
    pruned: Vec<PrunedRec>,
}

/// The slot functions as the interpreter runs them, in `successors`' order, written apart
/// from the kernels' loop; `None` where a call panics
fn interp_traced<P: Purpose>(m: &Verified<P>, it: &Interp, s: &[u64]) -> Option<Traced> {
    let shape = m.shape().unwrap();
    let call = |f: &str, args: &mut [Value]| -> Option<Value> {
        match it.call(f, args, None) {
            Ok(v) => Some(v),
            Err(interp::Error::Panic(_)) => None,
            Err(e) => panic!("{f}: {e}"),
        }
    };
    let one = |f: &str, v: &[u64]| call(f, &mut [state(v)]).map(|v| scalar(&v));
    let mut out = Traced {
        fp: one("fingerprint", s)?,
        code: one("invariants_hold", s)? as u32,
        kept: Vec::new(),
        generated: 0,
        over: u32::MAX,
        site: NO_SITE,
        pruned: Vec::new(),
    };
    let (trunc, prop) = super::pruned_flags(&m.meta);
    let (generated, builds) = interp_builds(it, s)?;
    let mut sink_overflow = false;
    let mut stopped = None;
    for (k, copies, outcome, from, t) in builds.0 {
        // replay exactly the cursor the verified walk supplied, including nonzero cursors
        let mut args = vec![state(s), state(s), Value::Int(Int::U32, i128::from(k))];
        if shape.family {
            args.push(state(&from));
        }
        let r = u32::try_from(scalar(&call("build", &mut args)?)).unwrap();
        let built = words(&args[1]);
        // the walk gives a failed build's successor, whose first word the build itself leaves
        // to the site
        match outcome.operands() {
            (o, _, site) if o == TracedBuild::Failed.as_wire() => assert_eq!(built[0], site),
            _ => assert_eq!(built, t),
        }
        let before = out.generated;
        let mut representative_failed = false;
        // a count past MULT_MAX packs as 0: one copy, and an overflow
        let dec = warpspec_abi::decode_build(r);
        let j = dec.copies;
        assert_eq!(j, copies);
        if dec.outcome != warpspec_abi::BuildOutcome::Disabled {
            out.generated = warpspec_abi::saturating_copies_add(out.generated, j);
        }
        if dec.outcome == warpspec_abi::BuildOutcome::Built {
            let fp = one("fingerprint", &t)?;
            let code = one("invariants_hold", &t)? as u32;
            representative_failed = code != 0;
            for _ in 0..j {
                out.kept.push((k, t.clone(), fp, code));
            }
        }
        // the first build that overflows or cuts a pruned sequence short names the overflow,
        // as host/src/generated.rs's `overflow_action` names it; a count past MULT_MAX on a
        // build no check of which failed names FORK_SITE
        if dec.stops_search() && out.over == warpspec_abi::NO_SLOT {
            out.over = k;
            out.site = dec.overflow_site(built[0]);
        }
        let mut pruned_stopped = false;
        if dec.outcome == warpspec_abi::BuildOutcome::Constrained && shape.pruned {
            let kv = Value::Int(Int::U32, i128::from(k));
            let code = scalar(&call("pruned", &mut [state(s), kv, state(&from)])?) as u32;
            representative_failed = code != 0;
            pruned_stopped = code != 0;
            if trunc != 0 && code == trunc {
                if out.over == warpspec_abi::NO_SLOT {
                    out.over = k;
                    out.site = TRUNCATED_SITE;
                }
            } else if code != 0 && code & prop == 0 {
                out.pruned.push(PrunedRec {
                    code,
                    slot: k,
                    after_kids: u32::try_from(out.kept.len()).unwrap(),
                    from: from.clone(),
                });
            }
        }
        // traces keep the fork site even when the failing representative settles the verdict
        sink_overflow |= dec.outcome == warpspec_abi::BuildOutcome::Overflow
            || (dec.fork_overflow && !representative_failed);
        // the pipeline's search returns at the first failure, but trace kernels
        // enumerate the entire state, including builds that fail before generation
        if stopped.is_none() && (sink_overflow || pruned_stopped) {
            let mut prefix = out.clone();
            let this_site = dec.overflow_site(built[0]);
            if dec.outcome == warpspec_abi::BuildOutcome::Overflow {
                let counted = match this_site {
                    warpspec_abi::GENERATED_SITE | warpspec_abi::INCOMPLETE_SITE => true,
                    warpspec_abi::NO_SITE => uncounted_site_generated_successor(
                        m,
                        shape,
                        s,
                        k,
                        &from,
                        outcome.operands().1,
                    ),
                    site if m.meta.misfit(warpspec_abi::classify_site(site)).is_some() => {
                        uncounted_site_generated_successor(
                            m,
                            shape,
                            s,
                            k,
                            &from,
                            outcome.operands().1,
                        )
                    }
                    _ => false,
                };
                if !counted {
                    prefix.generated = before;
                }
            }
            stopped = Some((prefix, sink_overflow));
        }
    }
    assert_eq!(out.generated, generated);
    let (search, overflow) = stopped
        .as_ref()
        .map_or((&out, sink_overflow), |(t, o)| (t, *o));
    agrees_with_successors(m, it, s, search, overflow).unwrap_or_else(|e| panic!("{s:x?}: {e}"));
    Some(out)
}

/// Whether an overflow in slot `k` that left `NO_SITE` or the number of a value that did not fit, at cursor `from` happened after the successor was
/// counted as generated by `successors`:
/// - Any `CONSTRAINT` or `ACTION_CONSTRAINT` fault runs after `complete()` counts the successor.
/// - On a `VIEW` model, `view_checks` runs inside `emission()` only when `at == want`. Replaying
///   `build` at the exact cursor `from` with `view_checks` stripped from `Built` emissions
///   directly reports whether emission `from[0]` was reached without advancing to later bindings
fn uncounted_site_generated_successor(
    m: &Module,
    shape: &warpspec_lir::traced::SlotShape,
    s: &[u64],
    k: u32,
    from: &[u64],
    fault_code: u32,
) -> bool {
    if warpspec_abi::FaultStage::of_code(fault_code).is_pruning() {
        return true;
    }
    if !m.meta.view || !shape.family {
        return false;
    }
    let Some(stripped) = module_without_build_view_checks(m) else {
        return false;
    };
    let stripped_it = interp(&stripped);
    let mut args = vec![
        state(s),
        state(s),
        Value::Int(Int::U32, i128::from(k)),
        state(from),
    ];
    let raw = match stripped_it.call("build", &mut args, None) {
        Ok(v) => u32::try_from(scalar(&v)).unwrap(),
        Err(interp::Error::Panic(_)) => return false,
        Err(e) => panic!("build (view checks stripped): {e}"),
    };
    warpspec_abi::decode_build(raw).outcome == BuildOutcome::Built
}

/// Clones `m` with `view_checks` removed from every `Built` emission (`if at == want { ...;
/// it[0] = at + 1; return BUILT; }` followed by `at = at + 1`) inside `build` / `build_walk` /
/// `build_chunk_*`. Returns `None` if no `Built` emission had statements before its cursor update
fn module_without_build_view_checks(m: &Module) -> Option<Module> {
    use warpspec_lir::ir::{BinOp, Block, Expr, ExprKind, Place, Stmt};

    fn returns_built_one(expr: &Expr) -> bool {
        let one_built = i128::from((1u32 << warpspec_abi::COUNT_SHIFT) | warpspec_abi::BUILT);
        match &expr.kind {
            ExprKind::Int(v) => *v == one_built,
            ExprKind::Tuple(elems) => {
                matches!(elems.first().map(|e| &e.kind), Some(ExprKind::Int(v)) if *v == one_built)
            }
            _ => false,
        }
    }

    fn strip_block(block: &mut Block) -> usize {
        let mut stripped = 0;
        for i in 0..block.stmts.len() {
            let next_increments = block.stmts.get(i + 1).and_then(|s| match s {
                Stmt::Assign {
                    place: Place::Local(at),
                    value,
                } => match &value.kind {
                    ExprKind::Binary(BinOp::Add, lhs, rhs)
                        if matches!(lhs.kind, ExprKind::Local(l) if l == *at)
                            && matches!(rhs.kind, ExprKind::Int(1)) =>
                    {
                        Some(*at)
                    }
                    _ => None,
                },
                _ => None,
            });
            match &mut block.stmts[i] {
                Stmt::If {
                    cond,
                    then,
                    els: None,
                } if next_increments.is_some() => {
                    let at_local = next_increments.unwrap();
                    let is_at_eq_want = matches!(
                        &cond.kind,
                        ExprKind::Binary(BinOp::Eq, lhs, rhs)
                            if matches!(lhs.kind, ExprKind::Local(l) if l == at_local)
                                && matches!(rhs.kind, ExprKind::Local(_))
                    );
                    let n = then.stmts.len();
                    let ends_with_built_emit = n >= 3
                        && matches!(
                            &then.stmts[n - 2],
                            Stmt::Assign {
                                place: Place::Index(base, idx),
                                ..
                            } if matches!(**base, Place::Local(_))
                                && matches!(idx.kind, ExprKind::Int(0))
                        )
                        && matches!(
                            &then.stmts[n - 1],
                            Stmt::Return(Some(ret)) if returns_built_one(ret)
                        );
                    if is_at_eq_want && ends_with_built_emit {
                        then.stmts.drain(..n - 2);
                        stripped += 1;
                    } else {
                        stripped += strip_block(then);
                    }
                }
                Stmt::If { then, els, .. } => {
                    stripped += strip_block(then);
                    if let Some(els) = els {
                        stripped += strip_block(els);
                    }
                }
                Stmt::While { body, .. }
                | Stmt::Loop { body }
                | Stmt::Labeled { body, .. }
                | Stmt::Block(body) => {
                    stripped += strip_block(body);
                }
                Stmt::Switch { arms, .. } => {
                    for arm in arms {
                        stripped += strip_block(&mut arm.body);
                    }
                }
                Stmt::Let { .. }
                | Stmt::LetRef { .. }
                | Stmt::Assign { .. }
                | Stmt::Expr(_)
                | Stmt::Break
                | Stmt::Continue
                | Stmt::Return(_)
                | Stmt::Exit { .. } => {}
            }
        }
        stripped
    }

    let mut cloned = m.clone();
    let mut total = 0;
    for func in &mut cloned.funcs {
        if func.name == "build"
            || func.name == "build_walk"
            || func.name.starts_with("build_chunk_")
        {
            total += strip_block(&mut func.body);
        }
    }
    (total > 0).then_some(cloned)
}

/// The three trace kernels on state `s` alone, each launched as the host does: count, then
/// emit from offsets that leave a gap before the state's records
fn ptx_traced(p: &Ptx, w: u64, famw: u64, s: &[u64]) -> Option<Traced> {
    let mut mc = Machine::new(p);
    let cur = mc.mem.buffer(w);
    mc.mem.write_words(cur, s);
    let (fp, code) = (mc.mem.buffer(1), mc.mem.buffer(1));
    sim(mc.launch("ws_tr_eval", &[cur, 1, fp, code], 1))?;
    let (fp, code) = (mc.mem.words(fp, 1)[0], u32s(&mc, code, 1)[0]);
    let counts: Vec<u64> = (0..4).map(|_| mc.mem.buffer(1)).collect();
    let site = mc.mem.buffer(1);
    sim(mc.launch(
        "ws_tr_count",
        &[cur, 1, counts[0], counts[1], counts[2], site, counts[3]],
        1,
    ))?;
    let [kids, generated, over, npruned] = [0, 1, 2, 3].map(|k| u32s(&mc, counts[k], 1)[0] as u64);
    let site = mc.mem.words(site, 1)[0];
    // records go from index 2 on, so an offset the kernel ignores would show
    let (at, pat) = (2u64, 3u64);
    let n = at + kids;
    let pn = pat + npruned;
    let (first, pfirst) = (mc.mem.buffer(1), mc.mem.buffer(1));
    mc.mem.write_words(first, &[at]);
    mc.mem.write_words(pfirst, &[pat]);
    let out = mc.mem.buffer(n * w);
    let (fps, codes, slots) = (
        mc.mem.buffer(n),
        mc.mem.buffer(n.div_ceil(2)),
        mc.mem.buffer(n.div_ceil(2)),
    );
    let (pcode, pslot, pafter, pit) = (
        mc.mem.buffer(pn.div_ceil(2)),
        mc.mem.buffer(pn.div_ceil(2)),
        mc.mem.buffer(pn.div_ceil(2)),
        mc.mem.buffer(pn * famw),
    );
    sim(mc.launch(
        "ws_tr_emit",
        &[
            cur, 1, first, out, fps, codes, slots, pfirst, pcode, pslot, pafter, pit,
        ],
        1,
    ))?;
    let states = mc.mem.words(out, n * w);
    let (fps, codes, slots) = (
        mc.mem.words(fps, n),
        u32s(&mc, codes, n),
        u32s(&mc, slots, n),
    );
    let kept = (at..n)
        .map(|i| {
            let i = i as usize;
            let t = states[i * w as usize..(i + 1) * w as usize].to_vec();
            (slots[i], t, fps[i], codes[i])
        })
        .collect();
    let (pcodes, pslots, pafters, pits) = (
        u32s(&mc, pcode, pn),
        u32s(&mc, pslot, pn),
        u32s(&mc, pafter, pn),
        mc.mem.words(pit, pn * famw),
    );
    let pruned = (pat..pn)
        .map(|i| {
            let i = i as usize;
            PrunedRec {
                code: pcodes[i],
                slot: pslots[i],
                after_kids: pafters[i],
                from: pits[i * famw as usize..(i + 1) * famw as usize].to_vec(),
            }
        })
        .collect();
    Some(Traced {
        fp,
        code,
        kept,
        generated: generated as u32,
        over: over as u32,
        site,
        pruned,
    })
}

/// The oracle's builds give what `successors` gives: the same successors in the same order,
/// its exact generated count, an overflow where it overflows and each pruned failure once per
/// copy
fn agrees_with_successors(
    m: &Module,
    it: &Interp,
    s: &[u64],
    t: &Traced,
    sink_overflow: bool,
) -> Result<(), String> {
    let mut rec = Rec::default();
    let Some(n) = interp_call(it, "successors", s, Some(&mut rec)) else {
        return Ok(());
    };
    let kept: Vec<Vec<u64>> = t.kept.iter().map(|k| k.1.clone()).collect();
    if kept != rec.emitted {
        return Err(format!("successors {:x?} vs {kept:x?}", rec.emitted));
    }
    let got_gen = scalar(&n);
    if got_gen != rec.generated {
        return Err(format!(
            "successors return {got_gen} vs sink {}",
            rec.generated
        ));
    }
    let want_gen = u64::from(t.generated);
    if got_gen != want_gen {
        return Err(format!("generated {want_gen} vs {got_gen}"));
    }
    let (trunc, prop) = super::pruned_flags(&m.meta);
    let mut inv: Vec<u32> = rec
        .pruned
        .iter()
        .copied()
        .filter(|&c| !(trunc != 0 && c == trunc) && c & prop == 0)
        .collect();
    inv.dedup();
    let mut mine: Vec<u32> = t.pruned.iter().map(|p| p.code).collect();
    mine.dedup();
    if inv != mine {
        return Err(format!("pruned codes {inv:?} vs {mine:?}"));
    }
    if rec.overflow != sink_overflow {
        return Err(format!(
            "overflow {} vs expected {sink_overflow}",
            rec.overflow
        ));
    }
    Ok(())
}

/// The packed set cannot tell whether TLC uses a lazy product's membership test
#[test]
fn trace_kernels_trap_on_runtime_product_membership() {
    let m = model("runtime_effect");
    let it = interp(&m);
    // x = 3 reaches membership with the product's one element present
    let s = [8 | 3];
    let want = interp_traced(&m, &it, &s).expect("interpreter trace");
    assert_eq!(
        want.code,
        warpspec_abi::INV_OVERFLOW | warpspec_abi::TrapReason::MixedKinds.to_inv_bits() | 2
    );
    assert_eq!(ptx_traced(&ptx(&m), m.meta.words, 1, &s), Some(want));
}

/// `ListedRuntimeEffect` has two invariants (`TypeOK = 1`, `Mixed = 2`): `Mixed`'s `Assert` raises
/// `INV_EVAL_ERROR | 2`, its guarded `TLCSet("exit", TRUE)` traps with `TrapReason::Unsupported`,
/// its `<<1, 2>> \in f` evaluates cleanly (`0` when `f = {<<1, 2>>}`, `2` when `f = {}`), and
/// `x # 4` violates `Mixed` (`2`)
#[test]
fn trace_kernels_preserve_runtime_effect_order() {
    let m = model("listed_runtime_effect");
    assert_eq!(m.meta.invariant_names, ["TypeOK", "Mixed"]);
    let it = interp(&m);
    let p = ptx(&m);
    let unsupported =
        warpspec_abi::INV_OVERFLOW | warpspec_abi::TrapReason::Unsupported.to_inv_bits();
    let codes = [
        0,
        warpspec_abi::INV_EVAL_ERROR | 2,
        unsupported | 2,
        0,
        2,
        0,
    ];
    for (x, code) in codes.into_iter().enumerate() {
        // the set's one member occupies bit 3, above x
        let s = [8 | x as u64];
        let want = interp_traced(&m, &it, &s).expect("interpreter trace");
        assert_eq!(want.code, code, "x = {x}");
        assert_eq!(want.kept[0].3, codes[(x + 1) % codes.len()], "x = {x}");
        assert_eq!(ptx_traced(&p, m.meta.words, 1, &s), Some(want), "x = {x}");
    }
    // when f = {} (bit 3 clear), `<<1, 2>> \in f` at x = 3 violates Mixed (code 2)
    let empty_f = [3u64];
    let want = interp_traced(&m, &it, &empty_f).expect("interpreter trace");
    assert_eq!(want.code, 2);
    assert_eq!(ptx_traced(&p, m.meta.words, 1, &empty_f), Some(want));
}

/// Run both policies without erasing the verified purpose of a verdict module
fn trace_models() -> impl Iterator<Item = (String, VerifiedModule, ProbeModule)> {
    // vary the number of pruned candidates following each kept step
    let walks = (1..=16).map(|step| {
        let (m, probe) = packed::pair(25, step);
        (format!("Walk-{step}"), m, probe)
    });
    packed::compiled_models().iter().cloned().chain(walks)
}

/// A simulator entry for a single build at a cursor supplied by the verified walk
/// Its results are the raw packed word followed by every mutable argument
fn build_program<P: Purpose>(m: &Verified<P>) -> Ptx {
    let shape = m.shape().unwrap();
    let optimized = warpspec_lir::opt::optimize(m);
    let cx = ModuleCx::new(&optimized).unwrap();
    let mut data = DataSet::default();
    let mut body = Body::default();
    let mut array = |n| Val::Agg((0..n).map(|_| Val::S(body.reg(Class::B64))).collect());
    let s = array(shape.words);
    let cursor = shape.family.then(|| array(shape.famw));
    let slot = Val::S(body.reg(Class::B32));
    let mut params = Vec::new();
    s.leaves(&mut params);
    slot.leaves(&mut params);
    let mut args = vec![s.clone(), s, slot];
    if let Some(cursor) = cursor {
        cursor.leaves(&mut params);
        args.push(cursor);
    }
    let (result, outputs) = crate::lower::translate_out(
        &cx,
        &mut data,
        &mut body,
        cx.func("build").unwrap(),
        args,
        None,
    )
    .unwrap();
    let mut rets = Vec::new();
    result.leaves(&mut rets);
    for value in outputs {
        value.leaves(&mut rets);
    }
    body.push(Inst::Ret);
    let mut funcs = data.functions(&cx).unwrap();
    funcs.push(Function {
        name: "replay".into(),
        kind: Kind::Func { params, rets },
        body,
    });
    let target = Target::new(89).unwrap();
    Ptx {
        version: target.ptx_version(),
        sm: target.sm(),
        data: data.data,
        funcs,
    }
}

fn compare_builds(mc: &mut Machine, it: &Interp, family: bool, s: &[u64]) {
    let Some((_, builds)) = interp_builds(it, s) else {
        return;
    };
    for (slot, _, _, cursor, _) in builds.0 {
        let mut inputs = s.to_vec();
        inputs.push(u64::from(slot));
        let mut args = vec![state(s), state(s), Value::Int(Int::U32, i128::from(slot))];
        if family {
            inputs.extend(&cursor);
            args.push(state(&cursor));
        }
        let raw = it.call("build", &mut args, None).unwrap();
        let mut expected = vec![scalar(&raw)];
        expected.extend(words(&args[1]));
        if family {
            expected.extend(words(&args[3]));
        }
        assert_eq!(
            mc.call_n("replay", &inputs).unwrap(),
            expected,
            "slot {slot}, cursor {cursor:?}, state {s:x?}"
        );
    }
}

/// The trace kernels give every model's successors in `successors`' order with their slots,
/// fingerprints and codes, and the pruned ones that fail an invariant with their slots and
/// cursors, on reachable states and on flipped ones
#[test]
fn trace_kernels_match_the_slot_functions() {
    #[derive(Default)]
    struct Coverage {
        checked: usize,
        with_pruned: usize,
        families: usize,
        cursors: usize,
    }
    fn check<P: Purpose>(name: &str, m: &Verified<P>, stats: &mut Coverage) {
        let shape = m.shape().unwrap();
        let p = ptx(m);
        let raw = build_program(m);
        let mut mc = Machine::new(&raw);
        let it = interp(m);
        for s in sample(m, &it, 25) {
            compare_builds(&mut mc, &it, shape.family, &s);
            let want = interp_traced(m, &it, &s);
            let got = ptx_traced(&p, shape.words, shape.famw, &s);
            assert_eq!(got, want, "{name} {s:x?}");
            if let Some(t) = got {
                stats.with_pruned += usize::from(!t.pruned.is_empty());
                stats.cursors += t
                    .pruned
                    .iter()
                    .filter(|p| p.from.iter().any(|&w| w != 0))
                    .count();
                stats.checked += 1;
            }
        }
        stats.families += usize::from(shape.family);
    }
    let mut stats = Coverage::default();
    for (name, verdict, probe) in trace_models() {
        check(&name, &verdict, &mut stats);
        check(&name, &probe, &mut stats);
    }
    for (name, probe) in packed::probe_only_models() {
        check(name, probe, &mut stats);
    }
    let Coverage {
        checked,
        with_pruned,
        families,
        cursors,
    } = stats;
    assert!(checked > 1500, "{checked} states");
    assert!(
        with_pruned >= 10,
        "{with_pruned} states with pruned failures"
    );
    assert!(families >= 2, "{families} models with families");
    assert!(
        cursors >= 10,
        "{cursors} pruned records from a nonzero cursor"
    );
}

/// trace_pruned from x = 3: Up(1) and Up(2) both reach past the CONSTRAINT and fail Inv, so
/// the state keeps nothing and reports both pruned builds, slot by slot
#[test]
fn trace_kernels_report_trace_pruned_s_pruned_successors() {
    let m = model("trace_pruned");
    let it = Interp::new(&m).expect("an interpreter");
    // follow Up(1), Up(2) so the test is independent of the packed field positions
    let mut s = m.meta.init.clone();
    for slot in [0, 1] {
        let mut rec = Rec::default();
        interp_call(&it, "successors", &s, Some(&mut rec)).unwrap();
        assert_eq!(rec.emitted.len(), 2);
        s = rec.emitted.swap_remove(slot);
    }
    let shape = m.runner_shape().unwrap();
    let got = ptx_traced(&ptx(&m), shape.words, shape.famw, &s).expect("no trap");
    assert_eq!(Some(&got), interp_traced(&m, &it, &s).as_ref());
    assert_eq!((got.kept.len(), got.generated, got.over), (0, 2, u32::MAX));
    let pruned: Vec<(u32, u32)> = got.pruned.iter().map(|p| (p.code, p.slot)).collect();
    assert_eq!(pruned, [(1, 0), (1, 1)]);
}

/// Check the actual ordered fault record, including the cursor used for fault lookup
fn fault_code(p: &Ptx, it: &Interp, s: &[u64], slot: u32) -> u32 {
    let got = ptx_ordered(p, s.len() as u64, 1, s);
    assert_eq!(got, interp_ordered(it, s));
    got.unwrap()
        .1
        .unwrap()
        .into_iter()
        .find(|r| r.slot == slot && r.outcome == TracedBuild::Failed.as_wire())
        .expect("a failed build")
        .code
}

/// pruning_fault: x = 0 keeps x' = 1 and hits state CONSTRAINT Assert (FAULT_ASSERT |
/// FAULT_CONSTRAINT = 7) on x' = 2; x = 1 hits ACTION_CONSTRAINT div-by-zero (FAULT_EVAL |
/// FAULT_ACTION_CONSTRAINT | FAULT_MODULE = 26, the Integers module raising it) on x' = 3
/// and prunes x' = 4 cleanly. Each names the host's `GENERATED_SITE`, as TLC counted the
/// successor before its CONSTRAINT raised
#[test]
fn trace_kernels_cover_pruning_faults() {
    let m = model("pruning_fault");
    assert_eq!(m.meta.tlc_action_ids, [0, 0, 1, 1]);
    let it = Interp::new(&m).expect("an interpreter");
    let p = ptx(&m);

    let s0 = [0u64];
    let want0 = interp_traced(&m, &it, &s0).expect("interp x = 0");
    let got0 = ptx_traced(&p, m.meta.words, 1, &s0).expect("ptx x = 0");
    assert_eq!(got0, want0);
    // the host's `generated::GENERATED_SITE`
    const GENERATED_SITE: u64 = u64::MAX - 5;
    assert_eq!(
        (got0.kept.len(), got0.generated, got0.site),
        (1, 2, GENERATED_SITE)
    );
    assert_ne!(got0.over, u32::MAX);
    assert_eq!(
        fault_code(&p, &it, &s0, got0.over),
        3 | 4,
        "FAULT_ASSERT | FAULT_CONSTRAINT"
    );

    let s1 = [1u64];
    let want1 = interp_traced(&m, &it, &s1).expect("interp x = 1");
    let got1 = ptx_traced(&p, m.meta.words, 1, &s1).expect("ptx x = 1");
    assert_eq!(got1, want1);
    assert_eq!(
        (got1.kept.len(), got1.generated, got1.site),
        (0, 2, GENERATED_SITE)
    );
    assert_ne!(got1.over, u32::MAX);
    assert_eq!(
        fault_code(&p, &it, &s1, got1.over),
        2 | 8 | 16,
        "FAULT_EVAL | FAULT_ACTION_CONSTRAINT | FAULT_MODULE"
    );
}

/// `CardinalityFault` assigns heterogeneous sorts (integers, bags, sequences) to `x`, so GPU
/// compilation cleanly declines it via `InternedHandle`; `ModuleFault` and a synthetic LIR
/// module verify that PTX trace kernels still distinguish `FaultKind::ModuleError` from
/// `FaultKind::EvalError` identically to the LIR interpreter
#[test]
fn cardinality_faults_distinguish_argument_and_size_errors() {
    use warpspec_abi::FaultKind;
    let err = packed::recorded("cardinality_fault").expect_err("GPU declines cardinality_fault");
    assert!(
        matches!(
            err,
            packed::Refusal::Compiler(DeclineReason::InternedHandle { .. })
        ),
        "expected InternedHandle GPU decline for cardinality_fault, got {err}"
    );

    // ModuleFault (GPU-eligible) raises FaultKind::ModuleError on division by zero and Tail(<<>>)
    let m = model("module_fault");
    let it = interp(&m);
    let p = ptx(&m);
    let mut saw_module_err = false;
    for s in sample(&m, &it, 16) {
        let got = ptx_traced(&p, m.meta.words, 1, &s).unwrap();
        assert_eq!(got, interp_traced(&m, &it, &s).unwrap());
        if got.over != warpspec_abi::NO_SLOT {
            let code = fault_code(&p, &it, &s, got.over);
            if FaultKind::from_code(code) == Some(FaultKind::ModuleError) {
                saw_module_err = true;
            }
        }
    }
    assert!(saw_module_err, "module_fault must reach ModuleError");

    // verify PTX trace kernels distinguish ModuleError vs EvalError identically to interp
    let cases = [FaultKind::ModuleError, FaultKind::EvalError];
    let mut raw = warpspec_gen::fixtures::width(2).into_module();
    let mut b = warpspec_lir::build::ModuleBuilder::new(warpspec_lir::CheckCoverage::UNPRUNED);
    let state_ty = warpspec_lir::ir::Ty::Array(Box::new(warpspec_lir::ir::Ty::Int(Int::U64)), 2);
    let u32t = warpspec_lir::ir::Ty::Int(Int::U32);
    b.func("build", u32t.clone(), false, |f| {
        f.param("s", state_ty.clone(), warpspec_lir::ir::Pass::Ref)?;
        let t = f.param("t", state_ty.clone(), warpspec_lir::ir::Pass::RefMut)?;
        f.param("k", u32t.clone(), warpspec_lir::ir::Pass::Value)?;
        let mut b = f.body();
        b.assign(
            t.place().index(warpspec_lir::build::StagedVal::u64(0))?,
            warpspec_lir::build::StagedVal::u64(0),
        )?;
        let outcome = warpspec_lir::build::TypedVal::from_val(
            warpspec_lir::build::StagedVal::u32(BuildOutcome::Overflow.to_bits()),
        )?;
        let count =
            warpspec_lir::build::TypedVal::from_val(warpspec_lir::build::StagedVal::u32(1))?;
        let packed = warpspec_lir::build::abi::pack_build(&mut b, outcome, count)?;
        b.ret(packed)
    })
    .unwrap();
    b.func("fault", u32t.clone(), false, |f| {
        f.param("s", state_ty.clone(), warpspec_lir::ir::Pass::Ref)?;
        f.param("t", state_ty, warpspec_lir::ir::Pass::RefMut)?;
        let k = f
            .param("k", u32t.clone(), warpspec_lir::ir::Pass::Value)?
            .get()
            .cast(Int::U64)?;
        let codes = cases
            .iter()
            .map(|kind| warpspec_lir::build::StagedVal::u32(kind.to_code()))
            .collect();
        let code = warpspec_lir::build::StagedVal::array(u32t, codes)?.index(k)?;
        f.body().ret(code)
    })
    .unwrap();
    raw.funcs.retain(|f| f.name != "build" && f.name != "fault");
    raw.funcs.extend(b.finish().unwrap().funcs);
    let syn = verify(raw).unwrap();
    let syn_it = interp(&syn);
    let syn_p = ptx(&syn);
    let ordered = ptx_ordered(&syn_p, 2, 1, &syn.meta.init);
    assert_eq!(ordered, interp_ordered(&syn_it, &syn.meta.init));
    let recs = ordered.unwrap().1.unwrap();
    assert_eq!(
        recs.iter()
            .map(|r| FaultKind::from_code(r.code))
            .collect::<Vec<_>>(),
        vec![Some(FaultKind::ModuleError), Some(FaultKind::EvalError)]
    );
}

#[test]
fn ordered_trace_preserves_pruned_module_error_bits() {
    use warpspec_abi::{FaultCause, PRUNED_PROPERTY};
    // device verdicts decline pruned liveness, but the trace transports the whole code
    let code = FaultCause::ModuleError.check_code(PRUNED_PROPERTY | 2);
    let m = with_code(model("ordered_cut"), "pruned", code);
    let ordered = ptx_ordered(&ptx(&m), 1, 1, &m.meta.init);
    assert_eq!(ordered, interp_ordered(&interp(&m), &m.meta.init));
    let records = ordered.unwrap().1.unwrap();
    assert_eq!(records[4].outcome, TracedBuild::Pruned.as_wire());
    assert_eq!(records[4].code, code);
}

#[test]
fn ordered_trace_preserves_unsupported_builtin_bits() {
    use warpspec_abi::{FaultCause, TrapReason};

    let model = model("PrunedBuiltin");
    let ordered = ptx_ordered(&ptx(&model), model.meta.words, 1, &model.meta.init);
    assert_eq!(ordered, interp_ordered(&interp(&model), &model.meta.init));
    let records = ordered.unwrap().1.unwrap();
    let code = FaultCause::Trap(TrapReason::UnsupportedBuiltin).check_code(1);
    assert!(
        records.iter().any(|record| {
            record.outcome == TracedBuild::Pruned.as_wire() && record.code == code
        }),
        "{records:?}"
    );
}

#[test]
fn arithmetic_limit_stops_the_trace_and_search() {
    let m = model("arithmetic_limit");
    let it = Interp::new(&m).unwrap();
    let p = ptx(&m);
    for x in [0, 1] {
        let s = [x];
        let got = ptx_traced(&p, m.meta.words, 1, &s).unwrap();
        assert_eq!(got, interp_traced(&m, &it, &s).unwrap());
        if x == 0 {
            assert_eq!(got.kept[0].1, [0]);
        } else {
            assert!(got.kept.is_empty());
            assert_eq!(
                fault_code(&p, &it, &s, got.over),
                warpspec_abi::FaultKind::Trap(warpspec_abi::TrapReason::Capacity).to_code()
            );
        }
    }
    let levels = ptx_search(&m, &p, 4, 0, u64::MAX);
    assert_eq!(levels, interp_search(&m, &it, 4, false));
    let (stats, _) = levels.last().and_then(Clone::clone).unwrap();
    assert_eq!(stats[3], ERR_ENCODING);
}

/// abi_faults covers every `warpspec_abi::FaultKind` class (`AssertFalse`, `EvalError`,
/// `ModuleError`, `ConstraintError`, `ActionConstraintError`, `EncodingLimit`) across both
/// the PTX trace kernels and the LIR interpreter.
#[test]
fn trace_kernels_cover_all_abi_fault_kinds() {
    use warpspec_abi::{FaultCause, FaultKind, GENERATED_SITE, NO_SITE, NO_SLOT};

    let m = model("abi_faults");
    let it = Interp::new(&m).expect("an interpreter");
    let p = ptx(&m);

    // x = 0: clean kept successor, no overflow
    let s0 = [0u64];
    let want0 = interp_traced(&m, &it, &s0).expect("interp x = 0");
    let got0 = ptx_traced(&p, m.meta.words, 1, &s0).expect("ptx x = 0");
    assert_eq!(got0, want0);
    assert_eq!(
        (got0.kept.len(), got0.over, got0.site),
        (1, NO_SLOT, NO_SITE)
    );

    let cases = [
        (1, FaultKind::AssertFalse, 0),
        (2, FaultKind::EvalError, 0),
        (3, FaultKind::ModuleError, 0),
        (
            4,
            FaultKind::ConstraintError(FaultCause::AssertFalse),
            GENERATED_SITE,
        ),
        (
            5,
            FaultKind::ActionConstraintError(FaultCause::ModuleError),
            GENERATED_SITE,
        ),
    ];
    for (x, expected_kind, expected_site) in cases {
        let s = [x];
        let want = interp_traced(&m, &it, &s).expect("interp");
        let got = ptx_traced(&p, m.meta.words, 1, &s).expect("ptx");
        assert_eq!(got, want, "x = {x}");
        assert_ne!(got.over, NO_SLOT, "x = {x}");
        let code = fault_code(&p, &it, &s, got.over);
        assert_eq!(
            FaultKind::from_code(code),
            Some(expected_kind),
            "x = {x}, code = {code}"
        );
        assert_eq!(code, expected_kind.to_code(), "x = {x}");
        assert_eq!(got.site, expected_site);
    }

    // the compiler sizes x to hold 100, as TLC does for the successor of x = 6
    let got = ptx_traced(&p, m.meta.words, 1, &[6]).unwrap();
    assert_eq!(got, interp_traced(&m, &it, &[6]).unwrap());
    assert_eq!((got.generated, got.over), (1, NO_SLOT));
    assert_eq!(got.kept[0].1, [100]);

    // force an encoding stop independently of the layout the compiler chooses
    let limited = packed_slots(&[(BuildOutcome::Overflow, 1)]);
    let p = ptx(&limited);
    let it = Interp::new(&limited).unwrap();
    let got = ptx_traced(&p, 1, 1, &[0]).unwrap();
    assert_eq!((got.generated, got.over, got.site), (1, 0, 1));
    assert_eq!(
        fault_code(&p, &it, &[0], 0),
        FaultKind::EncodingLimit.to_code()
    );

    // verify FAULT_UNKNOWN round-trips identically through LIR lowering, LIR interpreter, and PTX
    // trace kernels alongside FAULT_MODULE.
    let unk_m = with_code(m.clone(), "fault", FaultKind::UnknownError.to_code());
    let unk_it = Interp::new(&unk_m).expect("an interpreter");
    let unk_p = ptx(&unk_m);
    let s3 = [3u64];
    let want3 = interp_traced(&unk_m, &unk_it, &s3).expect("interp x = 3");
    let got3 = ptx_traced(&unk_p, unk_m.meta.words, 1, &s3).expect("ptx x = 3");
    assert_eq!(got3, want3);
    let code3 = fault_code(&unk_p, &unk_it, &s3, got3.over);
    assert_eq!(FaultKind::from_code(code3), Some(FaultKind::UnknownError));
    assert_eq!(code3, FaultKind::UnknownError.to_code());
}

/// A build that stops on a value too large for its variable leaves the number of that value and
/// of the limit it is past in the trace kernels as in the interpreter
#[test]
fn trace_kernels_number_the_value_that_does_not_fit() {
    use warpspec_abi::{FaultKind, NO_SLOT, classify_site};
    use warpspec_lir::ir::MisfitKind;

    let m = model("numbered_misfit");
    let it = Interp::new(&m).expect("an interpreter");
    let p = ptx(&m);
    let values = [
        (0, "x", MisfitKind::Int),
        (1, "y", MisfitKind::Int),
        (2, "z", MisfitKind::Int),
        (3, "z", MisfitKind::SeqLen),
        (4, "w", MisfitKind::Int),
    ];
    for (slot, at, kind) in values {
        let mut s = m.meta.init.clone();
        let want = loop {
            let found = interp_traced(&m, &it, &s).expect("interp");
            if found.over != NO_SLOT {
                break found;
            }
            let next = found.kept.iter().find(|(k, ..)| *k == slot);
            s = next.expect("the slot has a successor").1.clone();
        };
        let got = ptx_traced(&p, m.meta.words, 1, &s).expect("ptx");
        assert_eq!(got, want, "{at}");
        assert_eq!(got.over, slot);
        assert_eq!(
            fault_code(&p, &it, &s, slot),
            FaultKind::EncodingLimit.to_code()
        );
        let misfit = m.meta.misfit(classify_site(got.site));
        let named = misfit.map(|v| (v.at.as_str(), v.kind));
        assert_eq!(named, Some((at, kind)), "{}", got.site);
    }
}

/// Force a callback result independently of the state layout and reverify the walks
fn with_code(base: VerifiedModule, callback: &str, code: u32) -> VerifiedModule {
    use warpspec_lir::{build::StagedVal, ir::Stmt};
    let mut m = base.into_module();
    let f = m.funcs.iter_mut().find(|f| f.name == callback).unwrap();
    f.body.stmts = vec![Stmt::Return(Some(StagedVal::u32(code).into_expr()))];
    verify(m).unwrap()
}

/// A self-consistent single-slot LIR module whose `build` returns a fork-overflowed count
/// (`MULT_MAX + 1`, packing as raw count 0 -> 1 copy + `FORK_SITE`), with matching
/// `successors`, `invariants_hold`, and (for `Constrained`) `pruned`
fn wide_fork_module(outcome: BuildOutcome, inv_code: u32, pruned_code: u32) -> VerifiedModule {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal as V, TypedVal, abi},
        ir::{Pass, Ty},
    };
    let mut m = warpspec_gen::fixtures::width(1).into_module();
    let state_ty = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
    let u32t = Ty::Int(Int::U32);
    let mut b = ModuleBuilder::new(warpspec_lir::CheckCoverage::UNPRUNED);
    if outcome == BuildOutcome::Constrained {
        m.meta.checks = super::lowered_pruned_checks();
        *b.meta_mut() = m.meta.clone();
        b.func("pruned", u32t.clone(), false, |f| {
            f.param("s", state_ty.clone(), Pass::Ref)?;
            f.param("k", u32t.clone(), Pass::Value)?;
            f.param("it", state_ty.clone(), Pass::Ref)?;
            f.body().ret(V::u32(pruned_code))
        })
        .unwrap();
    }
    b.func("build", u32t.clone(), false, |f| {
        f.param("s", state_ty.clone(), Pass::Ref)?;
        let t = f.param("t", state_ty.clone(), Pass::RefMut)?;
        f.param("k", u32t.clone(), Pass::Value)?;
        let mut b = f.body();
        let word0 = if outcome == BuildOutcome::Overflow {
            0
        } else {
            1
        };
        b.assign(t.place().index(V::u64(0))?, V::u64(word0))?;
        let o = TypedVal::from_val(V::u32(outcome.to_bits()))?;
        let count = TypedVal::from_val(V::u32(warpspec_abi::MULT_MAX + 1))?;
        let packed = abi::pack_build(&mut b, o, count)?;
        b.ret(packed)
    })
    .unwrap();
    b.func("invariants_hold", u32t.clone(), false, |f| {
        let s = f.param("s", state_ty.clone(), Pass::Ref)?;
        let mut b = f.body();
        b.ret(V::select(
            s.get().index(V::u64(0))?.eq(V::u64(1))?,
            V::u32(inv_code),
            V::u32(0),
        )?)
    })
    .unwrap();
    b.func("successors", u32t, true, |f| {
        f.param("s", state_ty, Pass::Ref)?;
        let mut b = f.body();
        match outcome {
            BuildOutcome::Built => {
                let t = b.let_val("t", V::fill(V::u64(1), 1))?;
                b.sink_generated()?;
                b.sink_emit(t.get())?;
                if inv_code == 0 {
                    b.sink_overflow()?;
                }
                b.ret(V::u32(1))
            }
            BuildOutcome::Constrained => {
                b.sink_generated()?;
                if pruned_code != 0 {
                    b.sink_pruned(V::u32(pruned_code))?;
                } else {
                    b.sink_overflow()?;
                }
                b.ret(V::u32(1))
            }
            BuildOutcome::Overflow => {
                b.sink_overflow()?;
                b.ret(V::u32(0))
            }
            BuildOutcome::Intermediate => {
                b.sink_generated()?;
                b.ret(V::u32(1))
            }
            BuildOutcome::Disabled => b.ret(V::u32(0)),
        }
    })
    .unwrap();
    m.funcs
        .retain(|f| !matches!(f.name.as_str(), "build" | "invariants_hold" | "successors"));
    m.funcs.extend(b.finish().unwrap().funcs);
    verify(m).unwrap()
}

/// A fork past `MULT_MAX` (packed as raw count 0) keeps or checks one copy and names the slot
/// with `FORK_SITE`, while `successors` emits one copy and reports overflow only if the
/// representative passes
#[test]
fn trace_kernels_count_a_wide_fork_once_and_overflow() {
    for (outcome, kept, pruned_code, expect_pruned) in [
        (BuildOutcome::Built, 1, 0, 0),
        (BuildOutcome::Constrained, 0, 1, 1),
    ] {
        let m = wide_fork_module(outcome, 0, pruned_code);
        let it = interp(&m);
        let p = ptx(&m);
        let s = &m.meta.init;
        let got = ptx_traced(&p, m.meta.words, 1, s).expect("no trap");
        assert_eq!(
            Some(&got),
            interp_traced(&m, &it, s).as_ref(),
            "{outcome:?}"
        );
        assert_eq!(
            (got.kept.len(), got.generated, got.over, got.pruned.len()),
            (kept, 1, 0, expect_pruned),
            "{outcome:?}"
        );
        assert_eq!(got.site, TraceSlots::FORK_SITE, "{outcome:?}");
        assert_eq!(ptx_ordered(&p, m.meta.words, 1, s), interp_ordered(&it, s));
        let mut rec = Rec::default();
        interp_call(&it, "successors", s, Some(&mut rec)).expect("successors runs");
        assert_eq!(
            (rec.generated, rec.overflow),
            (1, expect_pruned == 0),
            "{outcome:?}"
        );
    }
}

/// One build per slot with the requested outcome and multiplicity. The source compiler
/// expands each copy, so use verified LIR to reach the count limits without that expansion
fn packed_slots(slots: &[(BuildOutcome, u32)]) -> VerifiedModule {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal as V, TypedVal, abi},
        ir::{Pass, Ty},
    };
    let w = slots.len() as u64;
    let mut m = warpspec_gen::fixtures::width(w).into_module();
    let mut b = ModuleBuilder::new(warpspec_lir::CheckCoverage::UNPRUNED);
    let state_ty = Ty::Array(Box::new(Ty::Int(Int::U64)), w);
    let u32t = Ty::Int(Int::U32);
    if slots.iter().any(|&(o, _)| o == BuildOutcome::Constrained) {
        m.meta.checks = super::lowered_pruned_checks();
        *b.meta_mut() = m.meta.clone();
        b.func("pruned", u32t.clone(), false, |f| {
            f.param("s", state_ty.clone(), Pass::Ref)?;
            f.param("k", u32t.clone(), Pass::Value)?;
            f.param("it", Ty::Array(Box::new(Ty::Int(Int::U64)), 1), Pass::Ref)?;
            f.body().ret(V::u32(1))
        })
        .unwrap();
    }
    b.func("build", u32t.clone(), false, |f| {
        f.param("s", state_ty.clone(), Pass::Ref)?;
        let t = f.param("t", state_ty, Pass::RefMut)?;
        let k = f
            .param("k", u32t.clone(), Pass::Value)?
            .get()
            .cast(Int::U64)?;
        let mut b = f.body();
        b.assign(t.place().index(k.clone())?, V::u64(1))?;
        let outcomes = slots.iter().map(|(o, _)| V::u32(o.to_bits())).collect();
        let counts = slots.iter().map(|&(_, n)| V::u32(n)).collect();
        let outcome = TypedVal::from_val(V::array(u32t.clone(), outcomes)?.index(k.clone())?)?;
        let count = TypedVal::from_val(V::array(u32t, counts)?.index(k)?)?;
        let packed = abi::pack_build(&mut b, outcome, count)?;
        b.ret(packed)
    })
    .unwrap();
    m.funcs.retain(|f| f.name != "build");
    m.funcs.extend(b.finish().unwrap().funcs);
    let m = verify(m).unwrap();
    let it = Interp::new(&m).unwrap();
    for (index, &(outcome, count)) in slots.iter().enumerate() {
        let s = state(&m.meta.init);
        let mut args = [s.clone(), s, Value::Int(Int::U32, index as i128)];
        let raw = it.call("build", &mut args, None).unwrap();
        assert_eq!(scalar(&raw), u64::from(pack_build(outcome, count)));
    }
    m
}

#[test]
fn packed_intermediates_advance_only_the_worker_count() {
    let m = packed_slots(&[(BuildOutcome::Disabled, 0), (BuildOutcome::Intermediate, 3)]);
    let it = interp(&m);
    let s = &m.meta.init[..m.meta.words as usize];
    let ordered = interp_ordered(&it, s);
    assert_eq!(
        ptx_ordered(&ptx(&m), m.meta.words, m.shape().unwrap().famw, s),
        ordered
    );
    let (count, Some(records)) = ordered.unwrap() else {
        panic!("missing counts")
    };
    assert_eq!(count, 3);
    assert_eq!(records.len(), 3);
    assert!(
        records
            .iter()
            .all(|r| r.outcome == TracedBuild::Intermediate.as_wire())
    );
}

#[test]
fn saturated_builds_preserve_pruned_payload_and_fault_priority() {
    let wide = warpspec_abi::MULT_MAX + 1;
    let m = packed_slots(&[
        (BuildOutcome::Built, 3),
        (BuildOutcome::Constrained, wide),
        (BuildOutcome::Overflow, wide),
    ]);
    let s = &m.meta.init;
    let it = Interp::new(&m).unwrap();
    let p = ptx(&m);
    compare_builds(&mut Machine::new(&build_program(&m)), &it, false, s);
    let got = ptx_traced(&p, 3, 1, s).unwrap();
    assert_eq!(
        (got.generated, got.over, got.site),
        (5, 1, TraceSlots::FORK_SITE)
    );
    assert_eq!(
        got.pruned,
        [PrunedRec {
            code: 1,
            slot: 1,
            after_kids: 3,
            from: vec![0]
        }]
    );
    let ordered = ptx_ordered(&p, 3, 1, s);
    assert_eq!(ordered, interp_ordered(&it, s));
    let records = ordered.unwrap().1.unwrap();
    assert_eq!(records.len(), 5);
    assert_eq!(records[3].outcome, TracedBuild::Fork.as_wire());
    assert_eq!(records[4].outcome, TracedBuild::Failed.as_wire());
    assert_eq!(records[4].site, 0);
    assert_eq!(records[4].code, warpspec_abi::FAULT_OVERFLOW);
}

#[test]
fn trap_reason_fault_codes_round_trip_between_interp_and_ptx() {
    use warpspec_abi::{FaultKind, TrapReason};
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal as V, TypedVal, abi},
        ir::{Pass, Ty},
    };
    let mut cases: Vec<(FaultKind, u32)> =
        vec![(FaultKind::EncodingLimit, FaultKind::EncodingLimit.to_code())];
    for reason in TrapReason::ALL {
        let kind = FaultKind::Trap(reason);
        cases.push((kind, kind.to_code()));
    }
    let w = cases.len() as u64;
    let mut m = warpspec_gen::fixtures::width(w).into_module();
    let mut b = ModuleBuilder::new(warpspec_lir::CheckCoverage::UNPRUNED);
    let state_ty = Ty::Array(Box::new(Ty::Int(Int::U64)), w);
    let u32t = Ty::Int(Int::U32);
    b.func("build", u32t.clone(), false, |f| {
        f.param("s", state_ty.clone(), Pass::Ref)?;
        let t = f.param("t", state_ty.clone(), Pass::RefMut)?;
        f.param("k", u32t.clone(), Pass::Value)?;
        let mut b = f.body();
        b.assign(t.place().index(V::u64(0))?, V::u64(warpspec_abi::NO_SITE))?;
        let outcome = TypedVal::from_val(V::u32(BuildOutcome::Overflow.to_bits()))?;
        let count = TypedVal::from_val(V::u32(1))?;
        let packed = abi::pack_build(&mut b, outcome, count)?;
        b.ret(packed)
    })
    .unwrap();
    b.func("fault", u32t.clone(), false, |f| {
        f.param("s", state_ty.clone(), Pass::Ref)?;
        f.param("t", state_ty, Pass::RefMut)?;
        let k = f
            .param("k", u32t.clone(), Pass::Value)?
            .get()
            .cast(Int::U64)?;
        let codes = cases.iter().map(|&(_, code)| V::u32(code)).collect();
        let code = V::array(u32t, codes)?.index(k)?;
        f.body().ret(code)
    })
    .unwrap();
    m.funcs.retain(|f| f.name != "build" && f.name != "fault");
    m.funcs.extend(b.finish().unwrap().funcs);
    let m = verify(m).unwrap();
    let s = &m.meta.init;
    let it = Interp::new(&m).unwrap();
    let p = ptx(&m);
    let ordered = ptx_ordered(&p, w, 1, s);
    assert_eq!(ordered, interp_ordered(&it, s));
    let records = ordered.unwrap().1.unwrap();
    assert_eq!(records.len(), cases.len());
    for (rec, (expected, expected_code)) in records.iter().zip(&cases) {
        assert_eq!(rec.outcome, TracedBuild::Failed.as_wire());
        assert_eq!(rec.site, warpspec_abi::NO_SITE);
        assert_eq!(rec.code, *expected_code);
        assert_eq!(FaultKind::from_code(rec.code), Some(*expected));
    }
}

#[test]
fn ordered_copies_stop_at_the_packed_count_limit() {
    let m = packed_slots(&[
        (BuildOutcome::Built, 3),
        (BuildOutcome::Built, warpspec_abi::MULT_MAX + 1),
    ]);
    let it = Interp::new(&m).unwrap();
    let p = ptx(&m);
    let s = &m.meta.init;
    compare_builds(&mut Machine::new(&build_program(&m)), &it, false, s);
    let got = ptx_traced(&p, 2, 1, s).unwrap();
    assert_eq!(
        (got.generated, got.kept.len(), got.over, got.site),
        (4, 4, 1, TraceSlots::FORK_SITE)
    );
    let ordered = ptx_ordered(&p, 2, 1, s);
    assert_eq!(ordered, interp_ordered(&it, s));
    let records = ordered.unwrap().1.unwrap();
    assert_eq!(
        records.iter().map(|r| r.copy).collect::<Vec<_>>(),
        [0, 1, 2, 0]
    );
    assert_eq!(records[3].outcome, TracedBuild::Fork.as_wire());
    assert_eq!(records[3].state, [0, 1]);
}

/// Four maximum counts and five more copies sum to 2^32 + 1. Neither the kept nor
/// the generated count may wrap to one and let the host allocate a single record
#[test]
fn trace_count_saturates_kept_successors_past_a_u32() {
    let mut counts = [warpspec_abi::MULT_MAX; 5];
    counts[4] = 5;
    let m = packed_slots(&counts.map(|n| (BuildOutcome::Built, n)));
    let it = Interp::new(&m).unwrap();
    compare_builds(
        &mut Machine::new(&build_program(&m)),
        &it,
        false,
        &m.meta.init,
    );
    let (n, builds) = interp_builds(&it, &m.meta.init).unwrap();
    assert_eq!(n, warpspec_abi::SATURATED);
    assert_eq!(builds.0.iter().map(|b| b.1).collect::<Vec<_>>(), counts);
    let p = ptx(&m);
    let mut mc = Machine::new(&p);
    // the model's one initial state, x = 0
    let cur = mc.mem.buffer(m.meta.init.len() as u64);
    mc.mem.write_words(cur, &m.meta.init);
    let counts: Vec<u64> = (0..4).map(|_| mc.mem.buffer(1)).collect();
    let site = mc.mem.buffer(1);
    sim(mc.launch(
        "ws_tr_count",
        &[cur, 1, counts[0], counts[1], counts[2], site, counts[3]],
        1,
    ))
    .expect("no trap");
    let got = [0, 1, 2, 3].map(|k| u32s(&mc, counts[k], 1)[0]);
    // kids, generated, over, npruned
    assert_eq!(got, [u32::MAX, u32::MAX, u32::MAX, 0]);
    assert_eq!(mc.mem.words(site, 1)[0], NO_SITE);
}

/// trace_familycut from Init: copy i = 0 of Next's `\E i` appends one past s's CONSTRAINT
/// cap, which the layout holds, so the kernels record the pruned successor's failure, and copy
/// i = 1 then divides by zero. TLC stops at the first, which the records order first
#[test]
fn trace_kernels_record_a_pruned_failure_before_a_later_error() {
    let m = model("trace_familycut");
    let it = Interp::new(&m).expect("an interpreter");
    let famw = match it.constant("FAM") {
        Some(Value::Int(_, v)) => (*v as u64).max(1),
        _ => 1,
    };
    let s = m.meta.init[..m.meta.words as usize].to_vec();
    let got = ptx_traced(&ptx(&m), m.meta.words, famw, &s).expect("no trap");
    assert_eq!(Some(&got), interp_traced(&m, &it, &s).as_ref());
    assert_eq!((got.over, got.site), (0, 0), "{got:?}");
    let pruned = PrunedRec {
        code: 2,
        slot: 0,
        after_kids: 0,
        from: vec![0],
    };
    assert_eq!(got.pruned, [pruned]);
    assert!(got.kept.is_empty(), "{got:?}");
}

/// lazy_union: Init generates 3 states in TLC order (`[<<0,0>>, <<2,2>>, <<0,0>>]`, with
/// repeats preserved); from `<<0,0>>`, built `{<<1,1>>, <<5,5>>}` precedes lazy `(5..5) \X (5..5)`
/// so slot 0 fails `x # <<1,1>>` (code 1) and `<<5,5>>` repeats in slots 1 and 2; from `<<2,2>>`,
/// slots 3 and 4 both emit `<<2,2>>`. States that pass `x # <<1,1>>` reach `ENABLED (...)` in
/// `Inv`, which traps with `TrapReason::Unsupported` so the host hands off to the interpreter
#[test]
fn trace_kernels_preserve_lazy_union_repeats_order_and_filter_witness() {
    let m = model("lazy_union");
    assert_eq!(m.meta.init_generated, 3);
    assert_eq!(m.meta.init.len(), 3);
    let (s0, s2) = (m.meta.init[0], m.meta.init[1]);
    assert_ne!(s0, s2);
    assert_eq!(m.meta.init, [s0, s2, s0]);
    let it = interp(&m);
    let p = ptx(&m);
    let enabled_trap =
        warpspec_abi::INV_OVERFLOW | warpspec_abi::TrapReason::Unsupported.to_inv_bits() | 1;

    // <<0,0>> -> slots 0 (<<1,1>>, fails Inv code 1), 1 (<<5,5>>), 2 (<<5,5>> repeat)
    let got0 = ptx_traced(&p, m.meta.words, 1, &[s0]).expect("no trap");
    assert_eq!(Some(&got0), interp_traced(&m, &it, &[s0]).as_ref());
    assert_eq!(
        (got0.code, got0.generated, got0.over),
        (enabled_trap, 3, u32::MAX)
    );
    assert_eq!(got0.kept.len(), 3);
    let slots0: Vec<(u32, u32)> = got0
        .kept
        .iter()
        .map(|(slot, _, _, code)| (*slot, *code))
        .collect();
    assert_eq!(slots0, [(0, 1), (1, enabled_trap), (2, enabled_trap)]);
    assert_ne!(got0.kept[0].1, got0.kept[1].1);
    assert_eq!(got0.kept[1].1, got0.kept[2].1);

    // <<2,2>> -> slots 3 and 4 both emit <<2,2>>
    let got2 = ptx_traced(&p, m.meta.words, 1, &[s2]).expect("no trap");
    assert_eq!(Some(&got2), interp_traced(&m, &it, &[s2]).as_ref());
    assert_eq!(
        (got2.code, got2.generated, got2.over),
        (enabled_trap, 2, u32::MAX)
    );
    let slots2: Vec<(u32, u64, u32)> = got2
        .kept
        .iter()
        .map(|(slot, st, _, code)| (*slot, st[0], *code))
        .collect();
    assert_eq!(slots2, [(3, s2, enabled_trap), (4, s2, enabled_trap)]);
}

/// pruned_cup: from x = 0 (word 0), `Left` (slot 0) and `Right` (slot 1) contain the mixed-kind
/// lazy intersection `(SUBSET {0}) \cap ({0} \X {0})`, which lowers as `Trap(MixedKinds)` with
/// `NO_SITE` so the host hands off to the interpreter rather than emulating TLC's lazy-set heap
/// history; `Kept` (slot 2) still emits x = 2 (word 2)
#[test]
fn trace_kernels_trap_mixed_kind_lazy_unions() {
    use warpspec_abi::{FaultKind, TrapReason};
    let m = model("pruned_cup");
    assert_eq!(m.meta.init, [0]);
    let it = interp(&m);
    let p = ptx(&m);
    let got = ptx_traced(&p, m.meta.words, 1, &[0]).expect("no trap");
    assert_eq!(Some(&got), interp_traced(&m, &it, &[0]).as_ref());
    assert_eq!(
        (got.code, got.generated, got.over, got.site),
        (0, 3, 0, NO_SITE)
    );
    let slots: Vec<(u32, u64, u32)> = got
        .kept
        .iter()
        .map(|(slot, st, _, code)| (*slot, st[0], *code))
        .collect();
    assert_eq!(slots, [(2, 2, 0)]);
    for slot in [0, 1] {
        assert_eq!(
            fault_code(&p, &it, &[0], slot),
            FaultKind::Trap(TrapReason::MixedKinds).to_code(),
            "slot {slot}"
        );
    }
}

/// Verify the worker count, the resulting candidate and both distinct fault sites
/// against the LIR interpreter on every initial state.
#[test]
fn trace_kernels_name_a_composition_error_and_an_incomplete_successor() {
    use warpspec_abi::{COMPOSED_SITE, FaultKind, INCOMPLETE_SITE};
    let m = model("cdot_sites");
    let it = interp(&m);
    let p = ptx(&m);
    let w = m.meta.words as usize;
    let mut seen = Vec::new();
    for s in m.meta.init.chunks_exact(w) {
        let (x, y) = (s[0] & 3, (s[0] >> 2) & 3);
        let got = ptx_traced(&p, m.meta.words, 1, s).expect("no trap");
        assert_eq!(
            Some(&got),
            interp_traced(&m, &it, s).as_ref(),
            "x = {x}, y = {y}"
        );
        if (x, y) == (0, 1) {
            assert_eq!((got.generated, got.kept.len()), (2, 1));
            assert!(got.pruned.is_empty());
            let ordered = ptx_ordered(&p, m.meta.words, m.shape().unwrap().famw, s);
            assert_eq!(ordered, interp_ordered(&it, s));
            let (n, Some(records)) = ordered.unwrap() else {
                panic!("missing builds")
            };
            assert_eq!(n, 2);
            assert_eq!(records[0].outcome, TracedBuild::Intermediate.as_wire());
            assert_eq!(records[1].outcome, TracedBuild::Kept.as_wire());
            seen.push((x, y));
            continue;
        }
        let (want_over, want_site, want_kind) = match x {
            0 => (0, COMPOSED_SITE, FaultKind::ModuleError),
            // Slot zero counts the intermediate, slot one emits the composed result.
            _ => (2, INCOMPLETE_SITE, FaultKind::EncodingLimit),
        };
        assert_eq!(
            (got.over, got.site),
            (want_over, want_site),
            "x = {x}, y = {y}: {got:?}"
        );
        assert_eq!(
            FaultKind::from_code(fault_code(&p, &it, s, got.over)),
            Some(want_kind),
            "x = {x}, y = {y}"
        );
        seen.push((x, y));
    }
    seen.sort_unstable();
    assert_eq!(seen, [(0, 0), (0, 1), (1, 0), (1, 1)]);

    // verify PTX trace kernels preserve COMPOSED_SITE and INCOMPLETE_SITE identically to interp
    let sites = [COMPOSED_SITE, INCOMPLETE_SITE];
    let mut raw = warpspec_gen::fixtures::width(2).into_module();
    let mut b = warpspec_lir::build::ModuleBuilder::new(warpspec_lir::CheckCoverage::UNPRUNED);
    let state_ty = warpspec_lir::ir::Ty::Array(Box::new(warpspec_lir::ir::Ty::Int(Int::U64)), 2);
    let u32t = warpspec_lir::ir::Ty::Int(Int::U32);
    b.func("build", u32t.clone(), false, |f| {
        f.param("s", state_ty.clone(), warpspec_lir::ir::Pass::Ref)?;
        let t = f.param("t", state_ty, warpspec_lir::ir::Pass::RefMut)?;
        let k = f
            .param("k", u32t.clone(), warpspec_lir::ir::Pass::Value)?
            .get()
            .cast(Int::U64)?;
        let mut b = f.body();
        let vals = sites
            .iter()
            .map(|&s| warpspec_lir::build::StagedVal::u64(s))
            .collect();
        let site =
            warpspec_lir::build::StagedVal::array(warpspec_lir::ir::Ty::Int(Int::U64), vals)?
                .index(k)?;
        b.assign(
            t.place().index(warpspec_lir::build::StagedVal::u64(0))?,
            site,
        )?;
        let outcome = warpspec_lir::build::TypedVal::from_val(
            warpspec_lir::build::StagedVal::u32(BuildOutcome::Overflow.to_bits()),
        )?;
        let count =
            warpspec_lir::build::TypedVal::from_val(warpspec_lir::build::StagedVal::u32(1))?;
        let packed = warpspec_lir::build::abi::pack_build(&mut b, outcome, count)?;
        b.ret(packed)
    })
    .unwrap();
    raw.funcs.retain(|f| f.name != "build");
    raw.funcs.extend(b.finish().unwrap().funcs);
    let syn = verify(raw).unwrap();
    let syn_it = interp(&syn);
    let syn_p = ptx(&syn);
    let got = ptx_traced(&syn_p, 2, 1, &syn.meta.init).unwrap();
    assert_eq!((got.over, got.site), (0, COMPOSED_SITE));
    let ordered = ptx_ordered(&syn_p, 2, 1, &syn.meta.init);
    assert_eq!(ordered, interp_ordered(&syn_it, &syn.meta.init));
    let recs = ordered.unwrap().1.unwrap();
    assert_eq!(
        recs.iter().map(|r| r.site).collect::<Vec<_>>(),
        vec![COMPOSED_SITE, INCOMPLETE_SITE]
    );
}

/// generated_site from each initial state: A's heterogeneous lazy `\cap` traps with
/// `TrapReason::MixedKinds` (`NO_SITE`) so the host falls back to the interpreter; B (x = 1)
/// generates its successor and fails `CONSTRAINT Keep` with `GENERATED_SITE`; C (x = 2)
/// passes `Keep` and fails `ACTION_CONSTRAINT Act` with `GENERATED_SITE`, so the host counts
/// each generated successor as TLC does
#[test]
fn trace_kernels_name_an_error_on_a_generated_successor() {
    use warpspec_abi::{FaultCause, FaultKind, GENERATED_SITE, TrapReason};
    let m = model("generated_site");
    let it = interp(&m);
    let p = ptx(&m);
    let w = m.meta.words as usize;
    let mut seen = Vec::new();
    for s in m.meta.init.chunks_exact(w) {
        let x = s[0] & 31;
        let got = ptx_traced(&p, m.meta.words, 1, s).expect("no trap");
        assert_eq!(Some(&got), interp_traced(&m, &it, s).as_ref(), "x = {x}");
        let (want_site, want_kind) = match x {
            0 => (NO_SITE, FaultKind::Trap(TrapReason::MixedKinds)),
            1 => (
                GENERATED_SITE,
                FaultKind::ConstraintError(FaultCause::EvalError),
            ),
            2 => (
                GENERATED_SITE,
                FaultKind::ActionConstraintError(FaultCause::EvalError),
            ),
            _ => panic!("unexpected initial state x = {x}"),
        };
        assert_eq!(
            (got.over, got.site),
            (x as u32, want_site),
            "x = {x}: {got:?}"
        );
        assert_eq!(
            FaultKind::from_code(fault_code(&p, &it, s, got.over)),
            Some(want_kind),
            "x = {x}"
        );
        seen.push(x);
    }
    seen.sort_unstable();
    assert_eq!(seen, [0, 1, 2]);
}

/// A non-`VIEW` `CONSTRAINT` trap stops with `NO_SITE` after `successors` already counted the
/// successor, whereas a pre-generation `Next` trap stops with `NO_SITE` before counting it.
/// `interp_traced` must match `successors`' exact count in both cases without `+1` slack
#[test]
fn no_site_oracle_tracks_post_generation_constraint_traps_without_view() {
    use warpspec_abi::{FaultCause, FaultKind, TrapReason};
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal as V, TypedVal, abi},
        ir::{Pass, Ty},
    };

    for (fault_kind, expected_generated) in [
        (
            FaultKind::ConstraintError(FaultCause::Trap(TrapReason::Unsupported)),
            1u32,
        ),
        (FaultKind::Trap(TrapReason::Unsupported), 0u32),
    ] {
        let mut raw = warpspec_gen::fixtures::width(1).into_module();
        let state_ty = Ty::Array(Box::new(Ty::Int(Int::U64)), 1);
        let u32t = Ty::Int(Int::U32);
        let mut b = ModuleBuilder::new(warpspec_lir::CheckCoverage::UNPRUNED);
        b.func("build", u32t.clone(), false, |f| {
            f.param("s", state_ty.clone(), Pass::Ref)?;
            let t = f.param("t", state_ty.clone(), Pass::RefMut)?;
            f.param("k", u32t.clone(), Pass::Value)?;
            let mut b = f.body();
            b.assign(t.place().index(V::u64(0))?, V::u64(NO_SITE))?;
            let outcome = TypedVal::from_val(V::u32(BuildOutcome::Overflow.to_bits()))?;
            let count = TypedVal::from_val(V::u32(1))?;
            let packed = abi::pack_build(&mut b, outcome, count)?;
            b.ret(packed)
        })
        .unwrap();
        b.func("fault", u32t.clone(), false, |f| {
            f.param("s", state_ty.clone(), Pass::Ref)?;
            f.param("t", state_ty.clone(), Pass::RefMut)?;
            f.param("k", u32t.clone(), Pass::Value)?;
            f.body().ret(V::u32(fault_kind.to_code()))
        })
        .unwrap();
        b.func("successors", u32t, true, |f| {
            f.param("s", state_ty, Pass::Ref)?;
            let mut b = f.body();
            if expected_generated == 1 {
                b.sink_generated()?;
            }
            b.sink_overflow()?;
            b.ret(V::u32(expected_generated))
        })
        .unwrap();
        raw.funcs
            .retain(|f| !matches!(f.name.as_str(), "build" | "fault" | "successors"));
        raw.funcs.extend(b.finish().unwrap().funcs);
        let m = verify(raw).unwrap();
        assert!(!m.meta.view);
        let it = interp(&m);
        let p = ptx(&m);
        let s = &m.meta.init;
        let want = interp_traced(&m, &it, s).expect("exact successor-count agreement");
        assert_eq!(ptx_traced(&p, m.meta.words, 1, s), Some(want));
    }
}

/// On a `VIEW` model whose first `\E` binding stops in `VIEW` with `NO_SITE` while a later
/// binding in the same slot overflows before generation, `interp_traced` must directly detect
/// that emission 0 was reached (1 generated) rather than confusing it with a pre-generation
/// overflow (0 generated)
#[test]
fn no_site_oracle_detects_view_stop_before_later_binding_overflow() {
    use warpspec_gen::pipeline::{self, CompileOptions, CompileRequest, CompileTarget};
    use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};

    let compile_inline = |name: &str, tla: &str, cfg: &str| -> VerifiedModule {
        let dir = tempfile::tempdir().expect("temp dir");
        let spec = dir.path().join(format!("{name}.tla"));
        let conf = dir.path().join(format!("{name}.cfg"));
        std::fs::write(&spec, tla).expect("write spec");
        std::fs::write(&conf, cfg).expect("write cfg");
        startup(
            &spec,
            &conf,
            RunConfig::recorded(Options::default(), Limits::default()),
            |outcome| match outcome {
                StartupOutcome::Ready(ready) => {
                    let snap = ready.snapshot().expect("snapshot");
                    let input = snap
                        .compiler_input(CompileRequest::verdict(CompileTarget::Gpu))
                        .expect("compiler input");
                    let pkg =
                        pipeline::compile(&input, CompileOptions::default()).expect("compile");
                    Ok(pkg.lir().expect("verdict module").clone())
                }
                StartupOutcome::Settled(r) => panic!("{name}: unexpected startup stop: {r:?}"),
            },
        )
        .expect("startup")
    };

    let cfg = "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n";

    // i = 1 completes and traps in VIEW V (1 generated), while i = 2 traps before generation
    let post_view = compile_inline(
        "ViewStopThenLaterOverflow",
        "---- MODULE ViewStopThenLaterOverflow ----\n\
         EXTENDS Integers\n\
         VARIABLES x, n\n\
         Lazy == (SUBSET {0}) \\cap ({0} \\X {0})\n\
         Init == x = 0 /\\ n = 2\n\
         Next == \\E i \\in 1..n : x = 0 /\\ (i = 1 \\/ Lazy = {}) /\\ x' = 2 + i /\\ n' = n\n\
         V == IF x = 3 THEN Lazy = {} ELSE x = 1\n\
         ====\n",
        cfg,
    );
    assert!(post_view.meta.view);
    let it = interp(&post_view);
    let p = ptx(&post_view);
    let s = &post_view.meta.init;
    let mut rec = Rec::default();
    let succ_gen = scalar(&interp_call(&it, "successors", s, Some(&mut rec)).expect("successors"));
    assert_eq!((succ_gen, rec.generated, rec.overflow), (1, 1, true));
    let want = interp_traced(&post_view, &it, s).expect("interp_traced matches 1 generated");
    assert_eq!((want.over, want.site), (0, NO_SITE));
    assert_eq!(ptx_traced(&p, post_view.meta.words, 1, s), Some(want));

    // i = 1 traps before generation on a VIEW model (0 generated)
    let pre_gen = compile_inline(
        "ViewPreGenOverflow",
        "---- MODULE ViewPreGenOverflow ----\n\
         EXTENDS Integers\n\
         VARIABLES x, n\n\
         Lazy == (SUBSET {0}) \\cap ({0} \\X {0})\n\
         Init == x = 0 /\\ n = 2\n\
         Next == \\E i \\in 1..n : x = 0 /\\ Lazy = {} /\\ x' = 2 + i /\\ n' = n\n\
         V == IF x = 3 THEN Lazy = {} ELSE x = 1\n\
         ====\n",
        cfg,
    );
    assert!(pre_gen.meta.view);
    let it2 = interp(&pre_gen);
    let p2 = ptx(&pre_gen);
    let s2 = &pre_gen.meta.init;
    let mut rec2 = Rec::default();
    let succ_gen2 =
        scalar(&interp_call(&it2, "successors", s2, Some(&mut rec2)).expect("successors"));
    assert_eq!((succ_gen2, rec2.generated, rec2.overflow), (0, 0, true));
    let want2 = interp_traced(&pre_gen, &it2, s2).expect("interp_traced matches 0 generated");
    assert_eq!((want2.over, want2.site), (0, NO_SITE));
    assert_eq!(ptx_traced(&p2, pre_gen.meta.words, 1, s2), Some(want2));
}

// ---- the simulation kernels

const SEG: u64 = 32;
/// u64s of a walk record
const WALK: u64 = 6;

/// How a walk ended, as the kernels' words give it: status, steps, generated, error bits
/// and code
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Ended {
    status: u32,
    steps: u64,
    generated: u64,
    err: u32,
    code: u32,
}

/// The rule `--simulate` steps `m` by
fn by_action(m: &Module) -> StepRule {
    let actions = m.meta.tlc_action_ids.iter().max().map_or(1, |a| a + 1);
    StepRule::Action { actions }
}

/// Where one step of a behavior goes, or the error bits and code it ends with, no bits for a
/// state the walk may stop at
enum Stepped {
    To(Vec<u64>),
    Ends(u64, u32),
}

/// One step from `s` on the interpreter, by the CPU walk's visiting order over the ordered
/// builds, and the successors it counts
fn interp_step(
    m: &Module,
    it: &Interp,
    rule: StepRule,
    s: &[u64],
    (rng, retries): (&mut Rng, &mut Rng),
    deadlock: bool,
) -> (Stepped, u64) {
    let encoding = Stepped::Ends(ERR_ENCODING, 0);
    let (_, builds) = interp_builds(it, s).expect("no panic");
    let judge =
        |t: &[u64]| scalar(&interp_call(it, "invariants_hold", t, None).expect("no panic")) as u32;
    // each copy as (action, kept, error bits, code, successor)
    let mut copies = Vec::new();
    let mut failing = false;
    for (slot, n, outcome, _, t) in builds.0 {
        let (kept, code) = match outcome {
            Outcome::Intermediate => continue,
            Outcome::Kept => (true, judge(&t)),
            Outcome::Pruned { code } => (false, code),
            Outcome::Failed { .. } | Outcome::Fork => {
                // a lone action stops at its first failure, before this build
                if rule == (StepRule::Action { actions: 1 }) && failing {
                    break;
                }
                return (encoding, 0);
            }
        };
        if rule == StepRule::Successor && n != 1 {
            return (encoding, 0);
        }
        let (trunc, prop) = super::pruned_flags(&m.meta);
        let unanswered = (trunc != 0 && code == trunc) || code & prop != 0;
        let err = match code {
            0 => 0,
            _ if !kept && unanswered => ERR_ENCODING,
            _ => ERR_INVARIANT,
        };
        failing |= err != 0;
        let action = m.meta.tlc_action_ids[slot as usize];
        copies.extend((0..n).map(|_| (action, kept, err, code, t.clone())));
    }
    let others = copies.iter().filter(|c| !c.1);
    if rule == StepRule::Successor
        && others.clone().count() > MAX_DEVICE_RETRIES as usize
        && others.clone().any(|c| c.2 != 0)
    {
        return (encoding, 0);
    }
    let groups = visiting_order(rule, copies, |c| c.0, |c| c.1, rng, retries).expect("actions");
    let mut generated = 0;
    for group in groups {
        let mut to = Vec::new();
        for (_, kept, err, code, t) in group {
            generated += 1;
            if err != 0 {
                return (Stepped::Ends(err, code), generated);
            }
            if kept {
                to.push(t);
            }
        }
        if !to.is_empty() {
            let pick = match rule {
                StepRule::Action { .. } => rng.pick(to.len()),
                StepRule::Successor => 0,
            };
            return (Stepped::To(to.swap_remove(pick)), generated);
        }
    }
    let err = if deadlock { ERR_DEADLOCK } else { 0 };
    (Stepped::Ends(err, 0), generated)
}

/// Behavior `id` on the interpreter: its end and its states
fn interp_walk(
    m: &Module,
    it: &Interp,
    rule: StepRule,
    seed: u64,
    id: u64,
    depth: u64,
    deadlock: bool,
) -> (Ended, Vec<Vec<u64>>) {
    let init: Vec<&[u64]> = m.meta.init.chunks(m.meta.words as usize).collect();
    let (mut rng, mut retries) = (Rng::for_trace(seed, id), Rng::retries(seed, id));
    let mut path = vec![init[rng.below(init.len() as u64) as usize].to_vec()];
    let mut e = Ended {
        status: 1,
        steps: 0,
        generated: 0,
        err: 0,
        code: 0,
    };
    while e.steps < depth {
        let s = path.last().expect("a state").clone();
        let (step, generated) = interp_step(m, it, rule, &s, (&mut rng, &mut retries), deadlock);
        e.generated += generated;
        match step {
            Stepped::To(t) => path.push(t),
            Stepped::Ends(err, code) => {
                (e.err, e.code) = (err as u32, code);
                e.status = if err == 0 { 1 } else { 2 };
                return (e, path);
            }
        }
        e.steps += 1;
    }
    (e, path)
}

/// A run's totals (completed, steps, generated, deepest) and its lowest failing behavior
type Run = ((u64, u64, u64, u64), Option<(u64, Ended)>);

fn interp_run(
    m: &Module,
    it: &Interp,
    rule: StepRule,
    traces: u64,
    depth: u64,
    seed: u64,
    dl: bool,
) -> Run {
    let mut t = (0, 0, 0, 0);
    for id in 0..traces {
        let (e, _) = interp_walk(m, it, rule, seed, id, depth, dl);
        if e.status == 2 {
            t.2 += e.generated;
            return (t, Some((id, e)));
        }
        t = (t.0 + 1, t.1 + e.steps, t.2 + e.generated, t.3.max(e.steps));
    }
    (t, None)
}

fn walk_of(w: &[u64]) -> Ended {
    Ended {
        status: w[4] as u32,
        steps: w[3],
        generated: w[2],
        err: (w[4] >> 32) as u32,
        code: w[5] as u32,
    }
}

/// The run as warpspec-cuda's simulator drives the kernels, chunk by chunk, `SEG` steps a
/// launch until no walk of the chunk runs
fn ptx_run(m: &Module, p: &Ptx, traces: u64, depth: u64, seed: u64, dl: bool, chunk: u64) -> Run {
    let w = m.meta.words;
    let n_init = m.meta.init.len() as u64 / w;
    let mut mc = Machine::new(p);
    let init = mc.mem.buffer(m.meta.init.len() as u64);
    mc.mem.write_words(init, &m.meta.init);
    let cur = mc.mem.buffer(chunk * w);
    let walks = mc.mem.buffer(chunk * WALK);
    let (stop, alive) = (mc.mem.buffer(1), mc.mem.buffer(1));
    let mut t = (0, 0, 0, 0);
    let mut base = 0;
    while base < traces {
        let n = chunk.min(traces - base);
        mc.mem.write_words(stop, &[u64::MAX]);
        let args = [init, n_init, seed, base, n, cur, walks];
        sim(mc.launch("ws_sim_start", &args, n)).expect("the start runs");
        for launch in 0.. {
            assert!(launch <= depth.div_ceil(SEG), "walks still running");
            mc.mem.zero(alive, 1);
            let args = [cur, walks, n, depth, SEG, u64::from(dl), stop, alive, 0];
            sim(mc.launch("ws_sim_walk", &args, n)).expect("the walks run");
            if mc.mem.words(alive, 1)[0] == 0 {
                break;
            }
        }
        let rows = mc.mem.words(walks, n * WALK);
        let low = mc.mem.words(stop, 1)[0];
        for r in rows
            .chunks(WALK as usize)
            .take(low.min(n) as usize)
            .map(walk_of)
        {
            assert_eq!(r.status, 1, "a walk below the lowest failing one");
            t = (t.0 + 1, t.1 + r.steps, t.2 + r.generated, t.3.max(r.steps));
        }
        if low != u64::MAX {
            let r = walk_of(&rows[(low * WALK) as usize..]);
            t.2 += r.generated;
            return (t, Some((base + low, r)));
        }
        base += n;
    }
    (t, None)
}

/// `ws_sim_replay` of behavior `id`: its states and its end
fn ptx_replay(
    m: &Module,
    p: &Ptx,
    seed: u64,
    id: u64,
    depth: u64,
    dl: bool,
) -> (Ended, Vec<Vec<u64>>) {
    let w = m.meta.words;
    let mut mc = Machine::new(p);
    let init = mc.mem.buffer(m.meta.init.len() as u64);
    mc.mem.write_words(init, &m.meta.init);
    let n_init = m.meta.init.len() as u64 / w;
    let (path, out) = (mc.mem.buffer((depth + 1) * w), mc.mem.buffer(WALK));
    let args = [init, n_init, seed, id, depth, u64::from(dl), path, out];
    sim(mc.launch("ws_sim_replay", &args, 1)).expect("the replay runs");
    let e = walk_of(&mc.mem.words(out, WALK));
    let states = mc.mem.words(path, (e.steps + 1) * w);
    (e, states.chunks(w as usize).map(<[u64]>::to_vec).collect())
}

fn sim_ptx(m: &Module, rule: StepRule) -> Ptx {
    let o = warpspec_lir::opt::optimize(m);
    crate::sim::module(&o, rule, Target::new(89).expect("sm_89")).expect("the simulation kernels")
}

/// The CPU's seeded walks of DieHard under each rule, whatever the chunk, and the failing
/// behavior's replay
#[test]
fn simulation_walks_the_cpu_s_behaviors() {
    let m = model("trace_diehard");
    let it = Interp::new(&m).expect("an interpreter");
    let dl = m.meta.check_deadlock;
    // `warpspec check DieHard --simulate num=2000 --depth 30 --seed 7`, and `--generate`
    for (rule, behavior, states) in [(by_action(&m), 265, 7976), (StepRule::Successor, 230, 6909)] {
        let p = sim_ptx(&m, rule);
        let run = ptx_run(&m, &p, 300, 30, 7, dl, 300);
        let ((completed, _, generated, _), failed) = run;
        let (id, e) = failed.expect("the jugs reach 4 gallons");
        assert_eq!((id, u64::from(e.err)), (behavior, ERR_INVARIANT));
        assert_eq!(completed, behavior);
        assert_eq!(generated + m.meta.init_generated, states);
        for chunk in [64, behavior + 1] {
            assert_eq!(ptx_run(&m, &p, 300, 30, 7, dl, chunk), run, "chunk {chunk}");
        }
        let replayed = ptx_replay(&m, &p, 7, id, e.steps + 1, dl);
        assert_eq!(replayed.0, e);
        assert_eq!(replayed.1.len() as u64, e.steps + 1);
        assert_eq!(interp_walk(&m, &it, rule, 7, id, e.steps + 1, dl), replayed);
    }

    let m = model("trace_widedead");
    for rule in [by_action(&m), StepRule::Successor] {
        let p = sim_ptx(&m, rule);
        let (_, failed) = ptx_run(&m, &p, 50, 100, 1, m.meta.check_deadlock, 16);
        assert_eq!(failed.map(|f| u64::from(f.1.err)), Some(ERR_DEADLOCK));
    }
}

/// Compares the simulation of `m` by the kernels with the interpreter's under both rules, and
/// gives the end of each run
fn simulated(name: &str, m: &Module) -> Vec<u64> {
    // few traces and steps keep the simulated launches short, over every compiled model
    let (traces, depth, seed) = (30, 12, 3);
    let it = interp(m);
    let mut ends = Vec::new();
    for rule in [by_action(m), StepRule::Successor] {
        let p = sim_ptx(m, rule);
        for dl in [false, true] {
            let want = interp_run(m, &it, rule, traces, depth, seed, dl);
            assert_eq!(
                ptx_run(m, &p, traces, depth, seed, dl, 16),
                want,
                "{name} {rule:?} {dl}"
            );
            ends.push(want.1.map_or(0, |(_, e)| u64::from(e.err)));
            if let Some((id, e)) = want.1 {
                let (got, states) = ptx_replay(m, &p, seed, id, depth, dl);
                assert_eq!(got, e, "{name} {rule:?}: the replay of {id}");
                let path = interp_walk(m, &it, rule, seed, id, depth, dl).1;
                assert_eq!(states, path, "{name} {rule:?}: the path of {id}");
            }
        }
    }
    ends
}

/// The kernels walk the interpreter's behaviors under both rules, pruned failures and builds
/// they cannot judge included
#[test]
fn simulation_matches_the_interpreter() {
    // the host starts no walk where the CONSTRAINT prunes every initial state
    let walked: Vec<_> = packed::compiled_models()
        .iter()
        .filter(|(_, m, _)| !m.meta.init.is_empty())
        .collect();
    let (mut ends, mut wrong) = (Vec::new(), Vec::new());
    for ((name, ..), found) in walked
        .iter()
        .zip(each(&walked, |(name, m, _)| simulated(name, m)))
    {
        match found {
            Ok(found) => ends.extend(found),
            Err(why) => wrong.push(format!("{name}: {why}")),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(ends.len() >= 80, "{} runs", ends.len());
    assert_eq!(
        std::collections::BTreeSet::from_iter(ends),
        [0, ERR_INVARIANT, ERR_ENCODING, ERR_DEADLOCK].into()
    );

    let m = model("trace_diehard");
    let p = sim_ptx(&m, by_action(&m));
    let it = Interp::new(&m).expect("an interpreter");
    let init: Vec<u64> = m.meta.init.clone();
    let n = init.len() as u64 / m.meta.words;
    let mut mc = Machine::new(&p);
    let (buf, codes) = (mc.mem.buffer(init.len() as u64), mc.mem.buffer(n));
    mc.mem.write_words(buf, &init);
    sim(mc.launch("ws_sim_init", &[buf, n, codes], n)).expect("runs");
    let want: Vec<u64> = init
        .chunks(m.meta.words as usize)
        .map(|s| scalar(&interp_call(&it, "invariants_hold", s, None).expect("a code")))
        .collect();
    assert_eq!(mc.mem.words(codes, n), want);
}

/// A branch of several copies the CONSTRAINT prunes stops on its first copy, as TLC's
/// simulator does: SimPrunedCopies generates `x = 1` eight times from Init, each pruned and
/// failing Inv, and TLC -simulate counts 2 states generated, Init's and the first copy
/// (tlc2 -simulate -depth 2 -seed 1)
#[test]
fn simulation_stops_on_a_pruned_branch_s_first_copy() {
    let m = model("sim_pruned_copies");
    let rule = by_action(&m);
    let p = sim_ptx(&m, rule);
    let it = Interp::new(&m).expect("an interpreter");
    for run in [
        ptx_run(&m, &p, 1, 2, 1, true, 1),
        interp_run(&m, &it, rule, 1, 2, 1, true),
    ] {
        let (id, e) = want_failure(&run);
        assert_eq!(
            (id, u64::from(e.err), e.code, e.steps),
            (0, ERR_INVARIANT, 1, 0)
        );
        assert_eq!(e.generated + m.meta.init_generated, 2);
    }
}

/// Direct PTX `ws_tr_eval` paired with `ModelMeta::first_init_failure` resolves depth-0
/// failures in Init's order (`init_at`), both for kept-only (`InitOrderGpu`: invariant B at
/// x = 0 before invariant A at x = 1) and for pruned-before-kept (`InitOrderPruned`: pruned
/// x = 0 failing B at init_at = 0 before kept x = 1 failing A at init_at = 1)
#[test]
fn init_order_resolves_earliest_failing_initial_state() {
    use warpspec_lir::meta::{InitItem, ModelMeta, Stop};

    let eval_init = |name: &str| {
        let m = model(name);
        let meta = ModelMeta::new(name, &m, None);
        let p = ptx(&m);
        let n = meta.init_states() as u64;
        let mut mc = Machine::new(&p);
        let cur = mc.mem.buffer(meta.init.len() as u64);
        mc.mem.write_words(cur, &meta.init);
        let fp = mc.mem.buffer(n.max(1));
        let code = mc.mem.buffer(n.div_ceil(2).max(1));
        sim(mc.launch("ws_tr_eval", &[cur, n, fp, code], n)).expect("ws_tr_eval runs");
        let fps = mc.mem.words(fp, n);
        let codes = u32s(&mc, code, n);
        (meta, fps, codes)
    };

    // InitOrderGpu: x = 0 fails B (code 2), x = 1 fails A (code 1) -> B at Kept(0)
    let (meta, fps, codes) = eval_init("init_order_gpu");
    assert_eq!(codes, vec![2, 1]);
    let first = meta
        .first_init_failure(&codes, &fps)
        .unwrap()
        .expect("init failure");
    assert_eq!(first.item, InitItem::Kept(0));
    assert_eq!(
        first.stop,
        Stop::in_init(
            1,
            2,
            warpspec_lir::meta::InitCutoff {
                generated: 1,
                distinct: 1,
            },
        )
    );
    assert_eq!(meta.invariant_names[(first.stop.inv - 1) as usize], "B");

    // InitOrderPruned: pruned x = 0 fails B (code 2, init_at 0) before kept x = 1 fails A
    // (code 1, init_at 1) -> B at Pruned(0)
    let (meta, fps, codes) = eval_init("init_order_pruned");
    assert_eq!(meta.init_at, vec![1, 2, 0]);
    assert_eq!(codes, vec![1, 0]);
    let first = meta
        .first_init_failure(&codes, &fps)
        .unwrap()
        .expect("pruned init failure");
    assert_eq!(first.item, InitItem::Pruned(0));
    assert_eq!(
        first.stop,
        Stop::in_init(
            1,
            2,
            warpspec_lir::meta::InitCutoff {
                generated: 1,
                distinct: 0,
            },
        )
    );
    assert_eq!(meta.invariant_names[(first.stop.inv - 1) as usize], "B");
}

fn want_failure(r: &Run) -> (u64, Ended) {
    r.1.expect("a failing behavior")
}

/// A failed representative suppresses a second search error, not the trace's fork site
#[test]
fn trace_kernels_keep_the_fork_site_beside_a_false_invariant() {
    let m = wide_fork_module(BuildOutcome::Built, 1, 0);
    let it = interp(&m);
    let p = ptx(&m);
    let s = &m.meta.init;
    let got = ptx_traced(&p, m.meta.words, 1, s).expect("no trap");
    assert_eq!(Some(&got), interp_traced(&m, &it, s).as_ref());
    assert_eq!(
        (got.generated, got.over, got.site),
        (1, 0, TraceSlots::FORK_SITE)
    );
    assert_eq!(got.kept.len(), 1);
    assert_ne!(got.kept[0].3, 0);
    assert_eq!(ptx_ordered(&p, m.meta.words, 1, s), interp_ordered(&it, s));
}

#[test]
fn a_failed_wide_build_reports_only_its_check() {
    // compiled `fork_fault` hits `1 \div 0` on its first iteration (before generating a
    // successor, matching TLC's 1 state = Init only) and reports `ModuleError` at site 0
    let m = model("fork_fault");
    let it = interp(&m);
    let p = ptx(&m);
    let s = &m.meta.init;
    let mut args = [state(s), state(s), Value::Int(Int::U32, 0), state(&[0])];
    let raw = it.call("build", &mut args, None).unwrap();
    assert_eq!(scalar(&raw) as u32, pack_build(BuildOutcome::Overflow, 1));
    let mut sink = Rec::default();
    interp_call(&it, "successors", s, Some(&mut sink)).unwrap();
    assert!(matches!(
        sink.events.as_slice(),
        [RecEvent::Overflow { at_gen: 0 }]
    ));
    let got = ptx_traced(&p, m.meta.words, 1, s).expect("no trap");
    assert_eq!(Some(&got), interp_traced(&m, &it, s).as_ref());
    assert_eq!((got.generated, got.over, got.site), (1, 0, 0));
    assert_eq!(
        warpspec_abi::FaultKind::from_code(fault_code(&p, &it, s, 0)),
        Some(warpspec_abi::FaultKind::ModuleError)
    );

    // when `build` packs both a failed check and a fork overflow (`raw == OVERFLOW`), trace
    // kernels report only the check's site (0), never `FORK_SITE`
    let wide = wide_fork_module(BuildOutcome::Overflow, 0, 0);
    let wit = interp(&wide);
    let wp = ptx(&wide);
    let ws = &wide.meta.init;
    let mut wargs = [state(ws), state(ws), Value::Int(Int::U32, 0)];
    let wraw = wit.call("build", &mut wargs, None).unwrap();
    assert_eq!(scalar(&wraw) as u32, warpspec_abi::OVERFLOW);
    let wgot = ptx_traced(&wp, wide.meta.words, 1, ws).expect("no trap");
    assert_eq!(Some(&wgot), interp_traced(&wide, &wit, ws).as_ref());
    assert_eq!((wgot.generated, wgot.over, wgot.site), (1, 0, 0));
    let ordered = ptx_ordered(&wp, wide.meta.words, 1, ws);
    assert_eq!(ordered, interp_ordered(&wit, ws));
    let recs = ordered.unwrap().1.unwrap();
    assert_eq!(recs.len(), 1);
    assert_eq!(recs[0].outcome, TracedBuild::Failed.as_wire());
    assert_eq!(recs[0].site, 0);
}

// ---- the ordered trace kernel

/// The most records a state's ordered expansion may take for the comparison to lay it out
const ORDERED_RECORDS: u64 = 4096;

/// One record `ws_tr_ordered` writes: a copy of a build as the ordered walk reports it, with
/// a kept successor's fingerprint and invariant code
#[derive(Clone, Debug, PartialEq, Eq)]
struct OrderedRec {
    slot: u32,
    copy: u32,
    outcome: u32,
    code: u32,
    site: u64,
    cursor: Vec<u64>,
    state: Vec<u64>,
    key: u64,
    inv: u32,
}

/// One build the ordered walk reports: its slot, copies, outcome, cursor and successor
type Built = (u32, u32, Outcome, Vec<u64>, Vec<u64>);

/// The builds the ordered walk hands the interpreter's sink
#[derive(Default)]
struct Builds(Vec<Built>);

impl interp::Sink for Builds {
    fn generated(&mut self) {}
    fn overflow(&mut self) {}
    fn emit(&mut self, _: Value) {}
    fn pruned(&mut self, _: u32) {}

    fn trace(&mut self, ev: Event<'_>) -> Result<bool, interp::Error> {
        let Event::Build {
            slot,
            copies,
            outcome,
            cursor,
            state,
        } = ev
        else {
            panic!("{ev:?}: an event the ordered walk does not report");
        };
        self.0
            .push((slot, copies, outcome, cursor.to_vec(), state.to_vec()));
        Ok(false)
    }
}

fn interp_builds(it: &Interp, s: &[u64]) -> Option<(u32, Builds)> {
    let mut builds = Builds::default();
    let n = match it.call(
        TraceWalk::Ordered.name(),
        &mut [state(s)],
        Some(&mut builds),
    ) {
        Ok(v) => scalar(&v) as u32,
        Err(interp::Error::Panic(_)) => return None,
        Err(e) => panic!("{}: {e}", TraceWalk::Ordered.name()),
    };
    Some((n, builds))
}

/// The interpreter's ordered walk from `s`: what it returns and its records, one per copy;
/// `None` where a call panics, and no records where they pass [`ORDERED_RECORDS`]
fn interp_ordered(it: &Interp, s: &[u64]) -> Option<(u32, Option<Vec<OrderedRec>>)> {
    let (n, builds) = interp_builds(it, s)?;
    if u64::from(n) > ORDERED_RECORDS {
        return Some((n, None));
    }
    let mut out = Vec::new();
    for (slot, copies, outcome, cursor, t) in builds.0 {
        let (key, inv) = if outcome == Outcome::Kept {
            (
                scalar(&interp_call(it, "fingerprint", &t, None)?),
                scalar(&interp_call(it, "invariants_hold", &t, None)?) as u32,
            )
        } else {
            (0, 0)
        };
        let (o, code, site) = outcome.operands();
        out.extend((0..copies).map(|copy| OrderedRec {
            slot,
            copy,
            outcome: o,
            code,
            site,
            cursor: cursor.clone(),
            state: t.clone(),
            key,
            inv,
        }));
    }
    Some((n, Some(out)))
}

/// `ws_tr_count` then `ws_tr_ordered` on state `s` alone, as the host launches them, from an
/// offset that leaves a gap before the state's records
fn ptx_ordered(p: &Ptx, w: u64, famw: u64, s: &[u64]) -> Option<(u32, Option<Vec<OrderedRec>>)> {
    let mut mc = Machine::new(p);
    let cur = mc.mem.buffer(w);
    mc.mem.write_words(cur, s);
    let counts: Vec<u64> = (0..4).map(|_| mc.mem.buffer(1)).collect();
    let site = mc.mem.buffer(1);
    sim(mc.launch(
        "ws_tr_count",
        &[cur, 1, counts[0], counts[1], counts[2], site, counts[3]],
        1,
    ))?;
    let generated = u32s(&mc, counts[1], 1)[0];
    if u64::from(generated) > ORDERED_RECORDS {
        return Some((generated, None));
    }
    let at = 2u64;
    let n = at + u64::from(generated);
    let first = mc.mem.buffer(1);
    mc.mem.write_words(first, &[at]);
    let half = |mc: &mut Machine| mc.mem.buffer(n.div_ceil(2));
    let (slot, copy, outcome, code, inv) = (
        half(&mut mc),
        half(&mut mc),
        half(&mut mc),
        half(&mut mc),
        half(&mut mc),
    );
    let (site, cursor, words, key) = (
        mc.mem.buffer(n),
        mc.mem.buffer(n * famw),
        mc.mem.buffer(n * w),
        mc.mem.buffer(n),
    );
    sim(mc.launch(
        "ws_tr_ordered",
        &[
            cur, 1, first, slot, copy, outcome, code, site, cursor, words, key, inv,
        ],
        1,
    ))?;
    let (slots, copies, outcomes, codes, invs) = (
        u32s(&mc, slot, n),
        u32s(&mc, copy, n),
        u32s(&mc, outcome, n),
        u32s(&mc, code, n),
        u32s(&mc, inv, n),
    );
    let (sites, cursors, states, keys) = (
        mc.mem.words(site, n),
        mc.mem.words(cursor, n * famw),
        mc.mem.words(words, n * w),
        mc.mem.words(key, n),
    );
    let (w, famw) = (w as usize, famw as usize);
    let records = (at as usize..n as usize)
        .map(|i| OrderedRec {
            slot: slots[i],
            copy: copies[i],
            outcome: outcomes[i],
            code: codes[i],
            site: sites[i],
            cursor: cursors[i * famw..(i + 1) * famw].to_vec(),
            state: states[i * w..(i + 1) * w].to_vec(),
            key: keys[i],
            inv: invs[i],
        })
        .collect();
    Some((generated, Some(records)))
}

/// How many records of each kind a comparison met
#[derive(Debug, Default)]
struct Seen {
    states: usize,
    kept: usize,
    passing_pruned: usize,
    failing_pruned: usize,
    failed: usize,
    cursors: usize,
}

/// The ordered kernel on `m`'s sample states against the interpreter's ordered walk, record
/// for record, and its kept records against the slot functions' own successors
fn compare_ordered<P: Purpose>(name: &str, m: &Verified<P>, seen: &mut Seen) {
    let it = interp(m);
    let p = ptx(m);
    let famw = m.shape().unwrap().famw;
    for s in sample(m, &it, 25) {
        let want = interp_ordered(&it, &s);
        let got = ptx_ordered(&p, m.meta.words, famw, &s);
        assert_eq!(got, want, "{name} {s:x?}");
        let (Some((n, Some(records))), Some(oracle)) = (want, interp_traced(m, &it, &s)) else {
            continue;
        };
        assert_eq!(n as usize, records.len(), "{name} {s:x?}");
        assert_eq!(n, oracle.generated, "{name} {s:x?}");
        let kept: Vec<_> = records
            .iter()
            .filter(|r| r.outcome == TracedBuild::Kept.as_wire())
            .map(|r| (r.slot, r.state.clone(), r.key, r.inv))
            .collect();
        // a count past MULT_MAX is a fork in the ordered walk, though the full one keeps it
        if records
            .iter()
            .all(|r| r.outcome != TracedBuild::Fork.as_wire())
        {
            assert_eq!(kept, oracle.kept, "{name} {s:x?}");
        }
        seen.states += 1;
        for r in &records {
            match TracedBuild::from_wire(r.outcome).expect("an outcome the walk writes") {
                TracedBuild::Intermediate => {}
                TracedBuild::Kept => seen.kept += 1,
                TracedBuild::Pruned if r.code == 0 => seen.passing_pruned += 1,
                TracedBuild::Pruned => seen.failing_pruned += 1,
                TracedBuild::Failed | TracedBuild::Fork => seen.failed += 1,
            }
            seen.cursors += usize::from(r.cursor.iter().any(|&w| w != 0));
        }
    }
}

/// OrderedTrace reaches every outcome a compiled model's ordered walk reports: the ordered
/// kernel writes the interpreter's records for each of its states, cursors, passing and
/// failing pruned successors and the raising build included
#[test]
fn ordered_trace_kernel_covers_every_outcome() {
    let m = model("ordered_trace");
    let mut seen = Seen::default();
    compare_ordered("ordered_trace", &m, &mut seen);
    assert!(
        seen.states >= 8
            && seen.kept > 0
            && seen.passing_pruned > 0
            && seen.failing_pruned > 0
            && seen.failed > 0
            && seen.cursors > 0,
        "{seen:?}"
    );
}

/// The ordered kernel writes the interpreter's records on every model's sample states, those
/// that check pruned successors included
#[test]
fn ordered_trace_kernel_matches_the_interpreter() {
    let mut seen = Seen::default();
    for (name, m, probe) in trace_models() {
        compare_ordered(&name, &m, &mut seen);
        compare_ordered(&name, &probe, &mut seen);
    }
    for (name, probe) in packed::probe_only_models() {
        compare_ordered(name, probe, &mut seen);
    }
    assert!(seen.states > 1500, "{seen:?}");
    assert!(
        seen.failing_pruned >= 10 && seen.passing_pruned >= 10 && seen.failed > 0,
        "{seen:?}"
    );
}

#[test]
fn ordered_cut_preserves_the_failing_cursor_before_a_cut_and_a_fault() {
    let m = model("ordered_cut");
    let it = Interp::new(&m).unwrap();
    let p = ptx(&m);
    let shape = m.runner_shape().unwrap();
    assert!(shape.family && shape.pruned);
    let s = &m.meta.init;
    compare_builds(&mut Machine::new(&build_program(&m)), &it, shape.family, s);
    let got = ptx_traced(&p, shape.words, shape.famw, s).unwrap();
    let ordered = ptx_ordered(&p, shape.words, shape.famw, s).unwrap();
    assert_eq!(got.generated, 9);
    assert_eq!(got.kept.len(), 6);
    assert_eq!(
        got.pruned,
        [
            PrunedRec {
                code: 1,
                slot: 3,
                after_kids: 4,
                from: vec![1]
            },
            PrunedRec {
                code: 1,
                slot: 3,
                after_kids: 6,
                from: vec![5]
            }
        ]
    );
    let records = ordered.1.as_ref().unwrap();
    assert_eq!(records[7].inv, 2);
    assert_eq!(records[5].outcome, TracedBuild::Pruned.as_wire());
    assert_eq!(records[5].code, 0);
    assert_eq!(records.len(), 9);
    assert!(records[..3].iter().all(|r| r.state == *s));
    assert_eq!(records[4].state, [489]);
    assert_eq!(records[4].cursor, got.pruned[0].from);
    assert_eq!(records[4].code, 1);
    assert_eq!(records[4].outcome, TracedBuild::Pruned.as_wire());
    let next = &records[3].state;
    let replay = ptx_ordered(&p, shape.words, shape.famw, next);
    assert_eq!(replay, interp_ordered(&it, next));
    let replay = replay.unwrap().1.unwrap();
    let fault = replay.last().unwrap();
    assert_eq!(fault.cursor, [2]);
    assert_eq!(fault.outcome, TracedBuild::Failed.as_wire());
    assert_eq!(fault.code, warpspec_abi::FaultKind::ModuleError.to_code());
    assert_eq!(Some(got), interp_traced(&m, &it, s));
    assert_eq!(Some(ordered), interp_ordered(&it, s));
}

#[test]
fn ordered_cut_names_a_truncation_before_a_fault_in_the_same_slot() {
    let base = model("ordered_cut");
    let next = ptx_traced(&ptx(&base), 1, 1, &base.meta.init).unwrap().kept[3]
        .1
        .clone();
    // exercise the truncation sentinel at the pruned Take(2) before Take(3) divides by zero
    let m = with_code(base, "pruned", warpspec_abi::PRUNED_TRUNCATED);
    let p = ptx(&m);
    let it = Interp::new(&m).unwrap();
    let got = ptx_traced(&p, 1, 1, &next).unwrap();
    assert_eq!((got.generated, got.over, got.site), (6, 3, TRUNCATED_SITE));
    assert!(got.pruned.is_empty());
    let ordered = ptx_ordered(&p, 1, 1, &next);
    assert_eq!(ordered, interp_ordered(&it, &next));
    let records = ordered.unwrap().1.unwrap();
    assert_eq!(records[4].cursor, [1]);
    assert_eq!(records[4].code, warpspec_abi::PRUNED_TRUNCATED);
    assert_eq!(records[5].outcome, TracedBuild::Failed.as_wire());
}

fn fixture_trace(m: &VerifiedModule, s: &[u64]) -> (Traced, Vec<OrderedRec>) {
    let it = interp(m);
    let p = ptx(m);
    let shape = m.runner_shape().unwrap();
    let trace = ptx_traced(&p, shape.words, shape.famw, s).unwrap();
    assert_eq!(Some(&trace), interp_traced(m, &it, s).as_ref());
    let ordered = ptx_ordered(&p, shape.words, shape.famw, s).unwrap();
    assert_eq!(Some(&ordered), interp_ordered(&it, s).as_ref());
    assert_eq!(ordered.0, trace.generated);
    let records = ordered.1.unwrap();
    assert_eq!(records.len(), trace.generated as usize);
    (trace, records)
}

#[test]
fn fixture_boundary_copies_and_fault_before_fork() {
    use warpspec_abi::{FaultKind, MULT_MAX};
    let m = model("copy_count_boundary");
    let it = interp(&m);
    let s = &m.meta.init;
    assert_eq!(s.len(), 6);
    let bp = build_program(&m);
    let mut mc = Machine::new(&bp);
    let max = u64::from(MULT_MAX);
    let built = u64::from(pack_build(BuildOutcome::Built, 1));
    let disabled = u64::from(warpspec_abi::DISABLED);
    for (cursor, raw, next) in [
        (max - 2, built, max - 1),
        (max - 1, built, 0),
        (max, disabled, 0),
    ] {
        let mut args = [
            state(&s[2..3]),
            state(&s[2..3]),
            Value::int(Int::U32, 1),
            state(&[cursor]),
        ];
        let result = it.call("build", &mut args, None).unwrap();
        let expected = [raw, if raw == disabled { s[2] } else { s[0] }, next];
        assert_eq!(
            [scalar(&result), words(&args[1])[0], words(&args[3])[0]],
            expected
        );
        assert_eq!(mc.call_n("replay", &[s[2], 1, cursor]).unwrap(), expected);
    }
    for (i, slot) in [(3, 3), (4, 4), (5, 3)] {
        assert_eq!(mc.call_n("replay", &[s[i], slot, 0]).unwrap(), [0, s[0], 0]);
    }
    let packed = packed_slots(&[(BuildOutcome::Built, MULT_MAX)]);
    assert_eq!(
        ptx_ordered(&ptx(&packed), 1, 1, &[0]),
        Some((MULT_MAX, None))
    );
    assert_eq!(
        interp_ordered(&interp(&packed), &[0]),
        Some((MULT_MAX, None))
    );
    for (i, generated, over, site) in [
        (0, 0, u32::MAX, NO_SITE),
        (1, 1, u32::MAX, NO_SITE),
        (3, 1, 3, TraceSlots::FORK_SITE),
        (4, 1, 4, TraceSlots::FORK_SITE),
        (5, 2, 2, 0),
    ] {
        let (t, r) = fixture_trace(&m, &s[i..=i]);
        assert_eq!((t.generated, t.over, t.site), (generated, over, site));
        assert!(t.pruned.is_empty());
        assert_eq!(t.kept.len(), usize::from(i != 0));
        if i == 0 {
            continue;
        }
        let last = r.last().unwrap();
        assert_eq!(
            (last.slot, last.copy, last.cursor.as_slice()),
            (
                if i == 1 {
                    0
                } else if i == 4 {
                    4
                } else {
                    3
                },
                0,
                &[0][..]
            )
        );
        assert_eq!(last.state, [s[0]]);
        assert_eq!(
            (last.outcome, last.code, last.site),
            if i == 1 { Outcome::Kept } else { Outcome::Fork }.operands()
        );
        if i == 5 {
            assert_eq!(
                (r[0].slot, r[0].outcome, r[0].code, r[0].site),
                (
                    2,
                    TracedBuild::Failed.as_wire(),
                    FaultKind::ModuleError.to_code(),
                    0
                )
            );
        }
    }
}

#[test]
fn fixture_boundary_ordered_arms() {
    let m = model("ordered_multi_arm");
    let (t, r) = fixture_trace(&m, &m.meta.init);
    assert_eq!((t.generated, t.over, t.site), (6, 6, 0));
    assert_eq!(
        t.pruned,
        [PrunedRec {
            code: 1,
            slot: 4,
            after_kids: 3,
            from: vec![0]
        }]
    );
    let fault = Outcome::Failed {
        fault: warpspec_abi::FaultKind::ModuleError.to_code(),
        site: 0,
    };
    for (index, (rec, outcome)) in r
        .iter()
        .zip([
            Outcome::Kept,
            Outcome::Kept,
            Outcome::Kept,
            Outcome::Pruned { code: 1 },
            Outcome::Kept,
            fault,
        ])
        .enumerate()
    {
        assert_eq!(rec.slot as usize, index + 1);
        assert_eq!((rec.copy, rec.inv, rec.cursor.as_slice()), (0, 0, &[0][..]));
        assert_eq!((rec.outcome, rec.code, rec.site), outcome.operands());
    }
    assert_eq!(
        r.iter().map(|rec| rec.state[0]).collect::<Vec<_>>(),
        [32, 32, 32, 33, 34, 0]
    );
}

#[test]
fn fixture_boundary_pruned_buffers_and_full_table() {
    let m = model("pruned_short_buffer");
    let (t, r) = fixture_trace(&m, &m.meta.init);
    assert_eq!((t.generated, t.over, t.site), (4, u32::MAX, NO_SITE));
    assert_eq!(
        t.pruned,
        [1, 3].map(|i| PrunedRec {
            code: 1,
            slot: 1,
            after_kids: 1,
            from: vec![i]
        })
    );
    for (i, rec) in r.iter().enumerate() {
        assert_eq!((rec.slot, rec.copy, rec.inv), (1, 0, 0));
        assert_eq!(rec.cursor, [i as u64]);
        let outcome = if i == 0 {
            Outcome::Kept
        } else {
            Outcome::Pruned {
                code: [0, 1, 0, 1][i],
            }
        };
        assert_eq!((rec.outcome, rec.code, rec.site), outcome.operands());
    }
    let truncated = with_code(m.clone(), "pruned", warpspec_abi::PRUNED_TRUNCATED);
    let (replay, records) = fixture_trace(&truncated, &r[0].state);
    assert_eq!((replay.generated, replay.over, replay.site), (4, 0, 0));
    assert!(replay.pruned.is_empty());
    assert_eq!(
        (records[0].outcome, records[0].code),
        (
            TracedBuild::Failed.as_wire(),
            warpspec_abi::FaultKind::ModuleError.to_code()
        )
    );
    for (i, record) in records[1..].iter().enumerate() {
        assert_eq!(
            (record.slot, record.outcome, record.code),
            (
                1,
                TracedBuild::Pruned.as_wire(),
                warpspec_abi::PRUNED_TRUNCATED
            )
        );
        assert_eq!(record.cursor, [i as u64]);
    }
    let p = ptx(&m);
    let (levels, table) = ptx_search_in(&m, &p, 10, 0, 1, 1);
    assert_eq!(table, [t.fp]);
    assert_eq!(
        levels,
        [
            Some(([0, 1, 1, 0, 0], m.meta.init.clone())),
            Some((
                [2, 2, 1, ERR_TABLE_FULL | ERR_INVARIANT, 0xffff_fffe],
                vec![]
            ))
        ]
    );
    let mut mc = Machine::new(&p);
    let [
        cur,
        first,
        out,
        fps,
        codes,
        slots,
        pfirst,
        pcode,
        pslot,
        pafter,
        pit,
    ] = std::array::from_fn(|_| mc.mem.buffer(1));
    mc.mem.write_words(cur, &m.meta.init);
    let result = mc.launch(
        "ws_tr_emit",
        &[
            cur, 1, first, out, fps, codes, slots, pfirst, pcode, pslot, pafter, pit,
        ],
        1,
    );
    assert!(matches!(result, Err(Stop::Undefined(_))));
    assert_eq!(mc.mem.words(pit, 1), [1]);
    assert_eq!(u32s(&mc, pcode, 1), [1]);
    assert_eq!(u32s(&mc, pafter, 1), [1]);
}

#[test]
fn fixture_boundary_mask_high_bits() {
    let m = model("mask_widths");
    let (t, r) = fixture_trace(&m, &m.meta.init);
    assert_eq!((t.generated, t.over, t.site), (1, u32::MAX, NO_SITE));
    assert_eq!(
        (r[0].slot, r[0].copy, r[0].inv, r[0].outcome),
        (0, 0, 0, TracedBuild::Kept.as_wire())
    );
    // the 65 pairs of `r` start the state, `a` fills the rest of their second word, and `b`
    // takes the third. `c` holds its integers as a list, so `p` and `q` take the last two
    let high = 1u64 << 63;
    for (state, removed) in [(&m.meta.init, 0), (&r[0].state, 1)] {
        let [narrow, whole] = [(high >> removed) - 1, u64::MAX >> removed];
        assert_eq!(
            &state[..3],
            &[u64::MAX, (narrow << 1) | (1 - removed), whole]
        );
        assert_eq!(&state[state.len() - 2..], &[narrow, whole]);
    }
}
