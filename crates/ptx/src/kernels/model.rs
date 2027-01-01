//! The model's device functions every kernel calls, and a state's invariant code

use warpspec_lir::ir::{Int, Module, Pass, Ty};

use crate::isa::{Body, Class, Function, Reg};
use crate::kernels::Kernels;
use crate::kernels::frame::{func, ret_with};
use crate::lower::{DataSet, R, Val, translate};

pub(crate) const FINGERPRINT_FN: &str = "ws_fingerprint";

pub(crate) const INVARIANTS_FN: &str = "ws_invariants";

/// `state`'s words as the aggregate the model's functions take
pub(crate) fn state_val(state: &[Reg]) -> Val {
    Val::Agg(state.iter().map(|&r| Val::S(r)).collect())
}

/// The code of the first invariant `state` fails, 0 when it holds them all
pub(crate) fn invariant_code(b: &mut Body, state: &[Reg]) -> Reg {
    b.call(INVARIANTS_FN, Some(Class::B32), state.to_vec())
        .expect("a return register")
}

/// Checks that the functions the kernels call have the signatures they assume
pub(crate) fn entry_points(m: &Module) -> R<()> {
    let state = Ty::Array(Box::new(Ty::Int(Int::U64)), m.meta.words);
    for (name, sink, ret) in [
        ("successors", true, Int::U32),
        ("invariants_hold", false, Int::U32),
        ("fingerprint", false, Int::U64),
    ] {
        let f = m
            .func(name)
            .ok_or_else(|| format!("the model has no {name}"))?;
        let ok = f.sink == sink
            && f.ret == Ty::Int(ret)
            && matches!(f.params.as_slice(), [p] if p.pass == Pass::Ref
                && f.locals[p.local.0 as usize].ty == state);
        if !ok {
            return Err(format!("{name}: not the signature the kernels call"));
        }
    }
    Ok(())
}

impl Kernels<'_, '_> {
    /// A device function of the state's words computing the model's `model_fn` of it
    pub(crate) fn state_fn(
        &self,
        data: &mut DataSet,
        name: &str,
        model_fn: &str,
        ret: Class,
    ) -> R<Function> {
        let w = self.w as usize;
        let (mut f, params, r) = func(name, &vec![Class::B64; w], Some(ret));
        let ret = r.expect("a return register");
        let b = &mut f.body;
        let state = state_val(&params);
        let v = translate(self.cx, data, b, self.cx.func(model_fn)?, vec![state], None)?;
        if let Val::S(v) = v {
            ret_with(b, ret, v);
        } else {
            return Err(format!("{model_fn} returns no scalar"));
        }
        Ok(f)
    }
}
