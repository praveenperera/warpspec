//! The model's device functions every kernel calls, and a state's invariant code

use warpspec_abi::INV_OVERFLOW;
use warpspec_lir::ir::{Int, Module, Pass, Ty};

use crate::isa::{Body, Class, Function, Reg};
use crate::kernels::Kernels;
use crate::kernels::frame::{func, ret_with};
use crate::kernels::key::NO_KEY;
use crate::lower::{DataSet, R, Sink, Val, translate};

pub(crate) const FINGERPRINT_FN: &str = "ws_fingerprint";

pub(crate) const INVARIANTS_FN: &str = "ws_invariants";

/// `state`'s words as the aggregate the model's functions take
pub(crate) fn state_val(state: &[Reg]) -> Val {
    Val::Agg(state.iter().map(|&r| Val::S(r)).collect())
}

/// The code of the first invariant `state` fails, 0 when it holds them all. One whose evaluation
/// trapped gives [`INV_OVERFLOW`], which names no check and the host refuses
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
    /// [`FINGERPRINT_FN`], which gives [`NO_KEY`] for a state whose key trapped
    pub(crate) fn fingerprint_fn(&self, data: &mut DataSet) -> R<Function> {
        self.state_fn(data, FINGERPRINT_FN, "fingerprint", Class::B64, NO_KEY)
    }

    /// [`INVARIANTS_FN`], which [`invariant_code`] calls
    pub(crate) fn invariants_fn(&self, data: &mut DataSet) -> R<Function> {
        let trapped = INV_OVERFLOW.into();
        self.state_fn(data, INVARIANTS_FN, "invariants_hold", Class::B32, trapped)
    }

    /// The model's `successors` of `state` into `sink`, inlined: how many it generated. A trap
    /// stops the search as a value its encoding cannot hold does, and counts as a successor so
    /// the state is no deadlock
    pub(crate) fn successors(
        &self,
        data: &mut DataSet,
        b: &mut Body,
        state: &[Reg],
        sink: &dyn Sink,
    ) -> R<Reg> {
        let trapped = b.label();
        let f = self.cx.func("successors")?;
        let Val::S(count) = translate(
            self.cx,
            data,
            b,
            f,
            vec![state_val(state)],
            Some(sink),
            trapped,
        )?
        else {
            return Err("successors returns no count".into());
        };
        Ok(b.on_trap(trapped, &[(count, 1)], |b| sink.overflow(b))[0])
    }

    /// A device function of the state's words computing the model's `model_fn` of it, or
    /// `trapped` where that traps
    fn state_fn(
        &self,
        data: &mut DataSet,
        name: &str,
        model_fn: &str,
        ret: Class,
        trapped: u64,
    ) -> R<Function> {
        let w = self.w as usize;
        let (mut f, params, r) = func(name, &vec![Class::B64; w], Some(ret));
        let ret = r.expect("a return register");
        let b = &mut f.body;
        let state = state_val(&params);
        let trap = b.label();
        let model_fn = self.cx.func(model_fn)?;
        let Val::S(v) = translate(self.cx, data, b, model_fn, vec![state], None, trap)? else {
            return Err(format!("{} returns no scalar", model_fn.name));
        };
        let v = b.on_trap(trap, &[(v, trapped)], |_| {});
        ret_with(b, ret, v[0]);
        Ok(f)
    }
}
