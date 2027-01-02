//! The whole host ABI a verdict model declares when it carries the runner's tables: its entry
//! points, the order of its checks and the initial states a witness is rebuilt from

use super::{MODULE, RT_START, VerifyError, malformed};
use crate::ir::{
    Arg, BinOp, Block, ConstVal, Expr, ExprKind, Func, Int, Module, Pass, Place, Stmt, Ty,
};
use crate::traced::SlotShape;
use crate::walk::Walk;

// libraries need no search entries, but a lowered model must supply the whole host ABI
pub(super) fn check(m: &Module, shape: &SlotShape) -> Result<(), VerifyError> {
    let err = malformed(MODULE);
    if m.meta.layout.is_none()
        || !shape.family
        || !shape.has_fault
        || m.meta.tlc_action_ids.is_empty()
    {
        return Err(err(
            "missing layout, cursor, fault entry or action map".into()
        ));
    }
    crate::build::validate_meta_consts(&m.consts, &m.meta)
        .map_err(|(name, _)| malformed(&name)("constant disagrees with model metadata".into()))?;
    for c in crate::build::runner_metadata(&m.meta) {
        if !m.consts.contains(&c) {
            return Err(malformed(&c.name)(
                "missing or inconsistent runner table".into(),
            ));
        }
    }
    for (name, n) in [
        ("W", shape.words),
        ("SLOTS", m.meta.tlc_action_ids.len() as u64),
        ("FAM", shape.famw),
        ("MASK_WORDS", shape.mask_words),
    ] {
        if !m.consts.iter().any(|c| {
            c.name == name && c.ty == Ty::Int(Int::U64) && c.value == ConstVal::Int(n.into())
        }) {
            return Err(malformed(name)(
                "missing or inconsistent runner width".into(),
            ));
        }
    }
    if shape.mask_words != (m.meta.tlc_action_ids.len() as u64).div_ceil(64) {
        return Err(err("more mask words than the action map fills".into()));
    }
    if m.meta.inv_eval_error != warpspec_abi::INV_EVAL_ERROR
        || m.meta.inv_overflow != warpspec_abi::INV_OVERFLOW
    {
        return Err(err("invariant flags disagree with the runner ABI".into()));
    }
    let pruned = m.meta.checks.pruned_codes();
    let init_pruned: &[u32] = pruned.map_or(&[], |codes| &codes.init);
    if pruned.is_some_and(|codes| {
        codes.property != warpspec_abi::PRUNED_PROPERTY
            || codes.truncated != warpspec_abi::PRUNED_TRUNCATED
    }) {
        return Err(err("pruned flags disagree with the runner ABI".into()));
    }
    let kept = usize::try_from(m.meta.init.len() as u64 / shape.words)
        .map_err(|_| err("initial state count overflow".into()))?;
    let initial = (kept as u64)
        .checked_add(init_pruned.len() as u64)
        .ok_or_else(|| err("initial state count overflow".into()))?;
    if initial > m.meta.init_generated
        || ((!m.meta.init_at.is_empty() || !init_pruned.is_empty())
            && m.meta.init_at.len() as u64 != initial)
        || m.meta
            .init_at
            .iter()
            .any(|&at| u64::from(at) >= m.meta.init_generated)
    {
        return Err(err(
            "initial state counts disagree with their positions".into()
        ));
    }
    if let Some(crate::ir::InitStop::Generation { fault, .. }) = &m.meta.init_stop
        && (fault.fault.site != 0 || fault.fault.raised == warpspec_abi::RaisedKind::Unknown)
    {
        return Err(err("invalid Init generation fault".into()));
    }
    let constraint_stop = matches!(m.meta.init_stop, Some(crate::ir::InitStop::Constraint(_)));
    if !m.meta.unkeyed_init.is_empty() || constraint_stop {
        use warpspec_abi::wire::claim::UnkeyedInit;
        let mut places = m
            .meta
            .init_at
            .iter()
            .take(kept)
            .copied()
            .map(u64::from)
            .collect::<Vec<_>>();
        if places.is_empty() {
            places.extend(0..kept as u64);
        }
        let mut stopped = false;
        let mut constraint = false;
        for row in &m.meta.unkeyed_init {
            let (at, state) = match row {
                UnkeyedInit::Pruned { at, state } => (u64::from(*at), state),
                UnkeyedInit::Constraint {
                    at, state, fault, ..
                } => {
                    let site = fault
                        .site
                        .checked_sub(1)
                        .and_then(|id| usize::try_from(id).ok())
                        .and_then(|id| m.meta.sites.get(id));
                    if u64::from(*at) + 1 != m.meta.init_generated
                        || fault.raised == warpspec_abi::RaisedKind::Unknown
                        || !site.is_some_and(|s| {
                            u64::from(s.id) + 1 == fault.site
                                && s.fault.stage() == warpspec_abi::FaultStage::Constraint
                                && s.fault.raised() == Some(fault.raised)
                        })
                    {
                        return Err(err("invalid initial constraint fault".into()));
                    }
                    constraint = true;
                    (u64::from(*at), state)
                }
                UnkeyedInit::View { at, state, fault } => {
                    if !m.meta.view
                        || u64::from(*at) + 1 != m.meta.init_generated
                        || fault.site != 0
                        || fault.raised == warpspec_abi::RaisedKind::Unknown
                    {
                        return Err(err("invalid initial VIEW fault".into()));
                    }
                    stopped = true;
                    (u64::from(*at), state)
                }
            };
            if state.len() as u64 != shape.words || at >= m.meta.init_generated {
                return Err(err("invalid unkeyed initial state".into()));
            }
            places.push(at);
        }
        places.sort_unstable();
        if constraint != constraint_stop
            || stopped != m.meta.view_init_error()
            || places.into_iter().ne(0..m.meta.init_generated)
        {
            return Err(err("incomplete initial states".into()));
        }
    }
    if !init_pruned.is_empty() {
        let positions = (!m.meta.init_at.is_empty()).then_some(m.meta.init_at.as_slice());
        crate::meta::InitEvidence::parse(
            kept,
            positions,
            init_pruned,
            warpspec_abi::PrunedCodes::CANONICAL,
            m.meta.invariant_names.len(),
        )
        .map_err(|e| err(e.to_string()))?;
    }
    let word = Ty::Int(Int::U64);
    let code = Ty::Int(Int::U32);
    let state = (Pass::Ref, Ty::Array(Box::new(word.clone()), shape.words));
    let index = (Pass::Value, code.clone());
    let entry = |name: &str, funcs: &[Func], params: &[(Pass, Ty)], sink: bool, ret: &Ty| {
        let valid = funcs.iter().find(|f| f.name == name).is_some_and(|f| {
            f.sink == sink
                && &f.ret == ret
                && f.params.len() == params.len()
                && f.params.iter().zip(params).all(|(p, (pass, ty))| {
                    p.pass == *pass
                        && f.locals
                            .get(p.local.0 as usize)
                            .is_some_and(|d| d.ty == *ty)
                })
        });
        valid
            .then_some(())
            .ok_or_else(|| malformed(name)("missing or invalid runner signature".into()))
    };
    for (name, sink, ret) in [
        ("successors", true, &code),
        ("invariants_hold", false, &code),
        ("fingerprint", false, &word),
        ("fingerprint_hi", false, &word),
    ] {
        entry(name, &m.funcs, std::slice::from_ref(&state), sink, ret)?;
    }
    entry(
        "invariant_failed",
        &m.funcs,
        &[state.clone(), index.clone()],
        false,
        &code,
    )?;
    for i in 1..=m.meta.invariant_names.len() {
        let check_name = crate::build::invariant_entry(i);
        entry(
            &check_name,
            &m.funcs,
            std::slice::from_ref(&state),
            false,
            &code,
        )?;
    }
    // both dispatchers must call the same checks, once each, in configuration order
    let hold = m
        .func("invariants_hold")
        .ok_or_else(|| malformed("invariants_hold")("missing dispatcher".into()))?;
    let hold_state = hold.params[0].local;
    let mut hold_calls = Vec::new();
    let mut hold_args_ok = true;
    Walk::All.expressions(&hold.body, |expr| {
        if let ExprKind::Call { func, args, .. } = &expr.kind {
            hold_calls.push(func.as_str());
            if args != &[Arg::Place(Place::Local(hold_state))] {
                hold_args_ok = false;
            }
        }
    });
    let expected = (1..=m.meta.invariant_names.len()).map(crate::build::invariant_entry);
    if !hold_args_ok || !hold_calls.into_iter().eq(expected) {
        return Err(malformed("invariants_hold")(
            "invariant calls disagree with the check order".into(),
        ));
    }
    let failed = m
        .func("invariant_failed")
        .ok_or_else(|| malformed("invariant_failed")("missing dispatcher".into()))?;
    check_invariant_failed_dispatch(failed, m.meta.invariant_names.len())?;
    if m.meta.runtime {
        entry(RT_START, &m.funcs, &[], false, &word)?;
    }
    if pruned.is_some() {
        match &m.pruned_trace {
            Some(Ok(trace)) => {
                let cursor = (Pass::Ref, Ty::Array(Box::new(word.clone()), shape.famw));
                entry(
                    "pruned_var",
                    &trace.funcs,
                    &[state, index, cursor, (Pass::Value, word)],
                    false,
                    &Ty::Unit,
                )?;
            }
            // rebuilding a pruned successor in a runtime model would repeat its effects, and a
            // slot left unbuilt has no value to decode
            Some(Err(why)) if (m.meta.runtime || !m.meta.unbuilt.is_empty()) && !why.is_empty() => {
            }
            Some(Err(_)) | None => return Err(err("missing pruned decoder".into())),
        }
    } else if m.pruned_trace.is_some() {
        return Err(err("pruned decoding metadata without pruned checks".into()));
    }
    Ok(())
}

// every 1-based index k in invariant_failed must route directly to check_invariant_<k>(s)
fn check_invariant_failed_dispatch(f: &Func, count: usize) -> Result<(), VerifyError> {
    let err =
        || malformed("invariant_failed")("invariant calls disagree with the check order".into());
    let state = f.params[0].local;
    let index = f.params[1].local;
    let returns_check = |block: &Block, check: &str| -> bool {
        let is_call = |expr: &Expr| {
            matches!(
                &expr.kind,
                ExprKind::Call { func, args, sink: false }
                    if func == check && args == &[Arg::Place(Place::Local(state))]
            )
        };
        match block.stmts.as_slice() {
            [Stmt::Return(Some(expr))] => is_call(expr),
            [
                Stmt::Let { local, init },
                Stmt::Return(Some(Expr {
                    kind: ExprKind::Local(ret),
                    ..
                })),
            ] => ret == local && is_call(init),
            _ => false,
        }
    };
    let matches_index = |cond: &Expr, want: i128| -> bool {
        matches!(
            &cond.kind,
            ExprKind::Binary(BinOp::Eq, a, b)
                if (matches!(a.kind, ExprKind::Local(l) if l == index)
                    && matches!(b.kind, ExprKind::Int(v) if v == want))
                    || (matches!(b.kind, ExprKind::Local(l) if l == index)
                        && matches!(a.kind, ExprKind::Int(v) if v == want))
        )
    };
    let returns_zero = |stmt: &Stmt| {
        matches!(
            stmt,
            Stmt::Return(Some(Expr {
                kind: ExprKind::Int(0),
                ..
            }))
        )
    };
    if let [
        Stmt::Switch {
            scrutinee:
                Expr {
                    kind: ExprKind::Local(scrut),
                    ..
                },
            arms,
        },
    ] = f.body.stmts.as_slice()
    {
        if *scrut != index {
            return Err(err());
        }
        let mut seen = vec![false; count];
        let mut has_default = false;
        for arm in arms {
            if arm.default {
                if !arm.cases.is_empty()
                    || !matches!(arm.body.stmts.as_slice(), [stmt] if returns_zero(stmt))
                {
                    return Err(err());
                }
                has_default = true;
            } else {
                let [case] = arm.cases.as_slice() else {
                    return Err(err());
                };
                let Ok(idx) = usize::try_from(*case) else {
                    return Err(err());
                };
                if idx == 0 || idx > count || seen[idx - 1] {
                    return Err(err());
                }
                let check = crate::build::invariant_entry(idx);
                if !returns_check(&arm.body, &check) {
                    return Err(err());
                }
                seen[idx - 1] = true;
            }
        }
        if has_default && seen.into_iter().all(|s| s) {
            return Ok(());
        }
        return Err(err());
    }
    let Some((last, branches)) = f.body.stmts.split_last() else {
        return Err(err());
    };
    if !returns_zero(last) || branches.len() != count {
        return Err(err());
    }
    for (idx, stmt) in (1..=count).zip(branches) {
        let Stmt::If {
            cond,
            then,
            els: None,
        } = stmt
        else {
            return Err(err());
        };
        let check = crate::build::invariant_entry(idx);
        if !matches_index(cond, idx as i128) || !returns_check(then, &check) {
            return Err(err());
        }
    }
    Ok(())
}
