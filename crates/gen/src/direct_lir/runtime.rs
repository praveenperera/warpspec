//! Replay Init effects at their original positions, before successor expansion
use super::{ModuleBuilder, R, U64, Val};
use crate::rt::{RtModel, StartKind};
use warpspec_lir::ir::HostFn;

pub(super) fn start(out: &mut ModuleBuilder, r: &RtModel) -> R<()> {
    out.meta_mut().runtime = true;
    out.meta_mut().one_worker = r.one_worker;
    out.meta_mut().prints = r.prints;
    out.meta_mut().recovery = Some(r.recovery.clone());
    out.add_bool_const("RT_ONE_WORKER", r.one_worker)?;
    out.add_bool_const("RT_PRINTS", r.prints)?;
    out.func("rt_start", U64, false, |f| {
        let mut b = f.body();
        let on = Val::bool(true);
        for (at, x) in &r.start {
            match &x.what {
                StartKind::Set(i, v) => b.host_stmt(
                    HostFn::RegSet,
                    vec![on.clone(), Val::u64(*at), Val::i64(*i), Val::i64(*v)],
                )?,
                StartKind::Print(parts) => {
                    let token = b.let_val(
                        "token",
                        Val::host(HostFn::PrBegin, vec![on.clone(), Val::u64(*at)])?,
                    )?;
                    for (k, part) in parts.iter().enumerate() {
                        if k > 0 {
                            b.assign_local(
                                &token,
                                Val::host(HostFn::PrNext, vec![token.get(), on.clone()])?,
                            )?;
                        }
                        for chunk in part.as_bytes().chunks(8) {
                            let mut bytes = [0; 8];
                            bytes[..chunk.len()].copy_from_slice(chunk);
                            b.assign_local(
                                &token,
                                Val::host(
                                    HostFn::PrText,
                                    vec![
                                        token.get(),
                                        on.clone(),
                                        Val::u64(u64::from_le_bytes(bytes)),
                                        Val::u32(chunk.len() as u32),
                                    ],
                                )?,
                            )?;
                        }
                    }
                    b.host_stmt(HostFn::PrEnd, vec![token.get(), on.clone()])?;
                }
            }
        }
        b.ret(Val::u64(0))
    })
}
