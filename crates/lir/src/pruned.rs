//! The decoders of the states CONSTRAINT or ACTION_CONSTRAINT prunes, run by the interpreter
//! for a counterexample that ends at one: such a state never enters a level, so it may hold
//! values outside the state encoding that no layout decodes, and the generated `trace`
//! module's `pruned_var` decodes it again from its parent instead

use crate::interp::{self, Interp, Sink};
use crate::ir::{ArenaFn, HostFn, Int, Liveness, Module, PrunedTrace, Ty, VisitOp};

/// The interned-value arena of a host whose model holds handles, which a pruned state's
/// decoders compute that state's values in and read them back from
pub trait ArenaHost {
    /// One arena call, its arguments and result as compiled code passes them
    fn call(&self, f: ArenaFn, args: &[interp::Value]) -> Result<interp::Value, String>;
    /// Appends the visitor calls that decode the value handle `h` names
    fn visit(&self, h: u32, out: &mut Vec<VisitOp>) -> Result<(), String>;
}

/// A model's pruned-state decoders, lowered with `rust::lower_checking_pruned`
pub struct Decoder {
    /// The model's functions with the decoders', which call the model's
    module: Module,
    trace: PrunedTrace,
}

impl Decoder {
    /// The decoders of `m`, which must be lowered with its pruned checks
    pub fn new(m: &Module) -> Result<Self, String> {
        let trace = match &m.pruned_trace {
            Some(Ok(t)) => t.clone(),
            Some(Err(why)) => return Err(why.clone()),
            None => return Err("the model has no decoders of pruned states".into()),
        };
        let module = Module {
            consts: m.consts.clone(),
            funcs: m.funcs.iter().chain(&trace.funcs).cloned().collect(),
            meta: m.meta.clone(),
            live: Liveness::Off,
            pruned_trace: None,
            intern: m.intern.clone(),
        };
        Ok(Self { module, trace })
    }

    /// The visitor calls that decode variable `var` of the successor slot `slot` builds from
    /// `from` with its family cursor at `it`, for a model without an arena
    pub fn successor_var(
        &self,
        from: &[u64],
        slot: u32,
        it: &[u64],
        var: usize,
    ) -> Result<Vec<VisitOp>, String> {
        self.successor_var_in(from, slot, it, var, None)
    }

    /// [`Self::successor_var`] for a model whose states hold handles into `arena`, the one
    /// its search interned `from`'s values in
    pub fn successor_var_in(
        &self,
        from: &[u64],
        slot: u32,
        it: &[u64],
        var: usize,
        arena: Option<&dyn ArenaHost>,
    ) -> Result<Vec<VisitOp>, String> {
        let f = self
            .module
            .func("pruned_var")
            .ok_or("the model has no pruned_var")?;
        let words: [&[u64]; 4] = [from, &[u64::from(slot)], it, &[var as u64]];
        if f.params.len() != words.len() {
            return Err(format!("pruned_var takes {} arguments", f.params.len()));
        }
        let mut args = f
            .params
            .iter()
            .zip(words)
            .map(|(p, w)| {
                let ty = &f
                    .locals
                    .get(p.local.0 as usize)
                    .ok_or("a missing local")?
                    .ty;
                value_of(ty, w).ok_or_else(|| format!("a pruned_var argument of type {ty:?}"))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let it = Interp::new(&self.module).map_err(|e| e.to_string())?;
        let mut sink = Ops {
            ops: Vec::new(),
            strings: &self.trace.strings,
            arena,
        };
        it.call("pruned_var", &mut args, Some(&mut sink))
            .map_err(|e| e.to_string())?;
        Ok(sink.ops)
    }

    /// The visitor calls that decode variable `var` of the initial state at index `j` of the
    /// model's `init_pruned`; none for a value the generator could not print
    pub fn init_var(&self, j: usize, var: usize) -> &[VisitOp] {
        self.trace
            .init
            .iter()
            .find(|(at, _)| *at == (j, var))
            .map_or(&[], |(_, ops)| ops.as_slice())
    }
}

/// An interpreter value of type `ty` from `words`, zero past their end: a state, a cursor or
/// an integer argument
fn value_of(ty: &Ty, words: &[u64]) -> Option<interp::Value> {
    match ty {
        Ty::Array(e, n) if **e == Ty::Int(Int::U64) => Some(interp::Value::Array(
            (0..*n as usize)
                .map(|k| {
                    interp::Value::Int(Int::U64, i128::from(words.get(k).copied().unwrap_or(0)))
                })
                .collect(),
        )),
        Ty::Int(i) => Some(interp::Value::Int(*i, i.wrap(i128::from(*words.first()?)))),
        _ => None,
    }
}

/// Collects a decoder's visitor calls
struct Ops<'a> {
    ops: Vec<VisitOp>,
    strings: &'a [String],
    arena: Option<&'a dyn ArenaHost>,
}

impl Sink for Ops<'_> {
    fn generated(&mut self) {}
    fn overflow(&mut self) {}
    fn emit(&mut self, _: interp::Value) {}
    fn pruned(&mut self, _: u32) {}

    fn arena(
        &mut self,
        f: ArenaFn,
        args: &[interp::Value],
    ) -> Result<interp::Value, interp::Error> {
        let arena = self.arena.ok_or_else(|| {
            interp::Error::Malformed(format!("gm::{}: the host keeps no arena", f.name()))
        })?;
        arena.call(f, args).map_err(interp::Error::Malformed)
    }

    fn visit(&mut self, f: HostFn, args: &[interp::Value]) -> Result<(), interp::Error> {
        let bad =
            || interp::Error::Malformed(format!("{}: arguments of the wrong kinds", f.name()));
        let int = |k: usize| match args.get(k) {
            Some(interp::Value::Int(_, v)) => Ok(*v),
            _ => Err(bad()),
        };
        let string = |k: usize| -> Result<String, interp::Error> {
            let i = usize::try_from(int(k)?).map_err(|_| bad())?;
            self.strings.get(i).cloned().ok_or_else(bad)
        };
        let op = match f {
            HostFn::VisitInt => VisitOp::Int(i64::try_from(int(0)?).map_err(|_| bad())?),
            HostFn::VisitBool => match args.first() {
                Some(interp::Value::Bool(b)) => VisitOp::Bool(*b),
                _ => return Err(bad()),
            },
            HostFn::VisitString => VisitOp::String(string(0)?),
            HostFn::VisitModelValue => VisitOp::ModelValue(string(0)?),
            HostFn::VisitField => VisitOp::Field(string(0)?),
            HostFn::VisitOpen => VisitOp::Open(u32::try_from(int(0)?).map_err(|_| bad())?),
            HostFn::VisitClose => VisitOp::Close,
            HostFn::VisitHandle => {
                let arena = self.arena.ok_or_else(bad)?;
                let h = u32::try_from(int(0)?).map_err(|_| bad())?;
                return arena
                    .visit(h, &mut self.ops)
                    .map_err(interp::Error::Malformed);
            }
            _ => return Err(bad()),
        };
        self.ops.push(op);
        Ok(())
    }
}
