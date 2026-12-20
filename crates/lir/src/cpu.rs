//! A lowered model for the CPU host drivers' model ABI (host/src/model_abi.rs), which the
//! Cranelift JIT compiles in-process from the IR, so checking it runs no rustc
//!
//! [`lower_cpu_module`] packages the typed module and gives the IR with the metadata the drivers
//! need, or the blocker that sends the model to the rustc runner: liveness atoms the lowering
//! cannot translate (the rustc runner runs the Rust atoms, so a liveness check is never
//! dropped), a state wider than the drivers hold, or invariant flags not at the ABI's bits

use crate::gpu::{Blocker, Kind};
use crate::interp::{Error, Value};
use crate::ir::{self, HostFn, Int, Ty};
use crate::meta::{self, ModelMeta};
use crate::verify::VerifiedModule;

/// The widest state, in 64-bit words, the model ABI's drivers run (`MAX_WORDS` there)
pub const MAX_WORDS: usize = warpspec_abi::MAX_WORDS;

/// The model ABI's invariant code flags (`INV_EVAL_ERROR` and `INV_OVERFLOW` there)
const INV_EVAL_ERROR: u32 = warpspec_abi::INV_EVAL_ERROR;
const INV_OVERFLOW: u32 = warpspec_abi::INV_OVERFLOW;

/// A model lowered for the CPU host drivers
#[derive(Clone, Debug)]
pub struct CpuLowered {
    /// The IR the JIT compiles, before verification wrote its trace walks in, which `wire`
    /// writes for the drivers that load and verify it again
    pub module: ir::Module,
    /// The metadata, liveness tables included when the PROPERTIES need the pass
    pub meta: ModelMeta,
}

/// Reject a state wider than the CPU drivers before constructing its packed operations
pub fn check_width(words: usize) -> Result<(), Blocker> {
    if words > MAX_WORDS {
        return Err(Blocker::new(
            Kind::Capacity,
            format!("a state of {words} words, past the {MAX_WORDS} the model ABI's drivers hold"),
            "narrow the state with bounds in TypeOK or a smaller --int-bits, or check it with the rustc runner",
        ));
    }
    Ok(())
}

/// Packages a verified module for the CPU host drivers: a verdict module, so one that checks
/// pruned states comes lowered with those checks
pub fn lower_cpu_module(module: VerifiedModule, name: &str) -> Result<CpuLowered, Blocker> {
    let liveness = match &module.live {
        ir::Liveness::Off => None,
        ir::Liveness::Unsupported(why) => return Err(no_atoms(why)),
        // the tables serialize as the host reads them, every index checked
        ir::Liveness::Lowered(l) => Some(meta::Liveness::Lowered(
            l.meta().map_err(|why| no_atoms(&why))?,
        )),
    };
    let meta = ModelMeta::new(name, &module, liveness);
    check_width(meta.words)?;
    // the runner reads an invariant code's flags at the ABI's bits
    if meta.inv_eval_error != INV_EVAL_ERROR || meta.inv_overflow != INV_OVERFLOW {
        return Err(Blocker::new(
            Kind::UnsupportedConstruct,
            format!(
                "invariant code flags {:#x} and {:#x}, not the model ABI's",
                meta.inv_eval_error, meta.inv_overflow
            ),
            "none in the spec: report it with the spec",
        ));
    }
    Ok(CpuLowered {
        module: module.into_module(),
        meta,
    })
}

/// The blocker for liveness atoms the lowering cannot translate, for the reason given
fn no_atoms(why: &str) -> Blocker {
    Blocker::new(
        Kind::Liveness,
        format!("the CPU lowering cannot translate the liveness atoms: {why}"),
        "rerun with --skip-liveness to check safety only, leaving the liveness PROPERTIES unchecked",
    )
}

trait Scalar: Sized {
    const TY: Ty;
    fn read(value: &Value) -> Option<Self>;
    fn value(self) -> Value;
}

macro_rules! integer {
    ($ty:ty, $kind:ident) => {
        impl Scalar for $ty {
            const TY: Ty = Ty::Int(Int::$kind);

            fn read(value: &Value) -> Option<Self> {
                let Value::Int(Int::$kind, n) = value else {
                    return None;
                };
                Self::try_from(*n).ok()
            }

            fn value(self) -> Value {
                Value::Int(Int::$kind, self.into())
            }
        }
    };
}

integer!(i64, I64);
integer!(u64, U64);
integer!(u32, U32);

impl Scalar for bool {
    const TY: Ty = Ty::Bool;
    fn read(value: &Value) -> Option<Self> {
        let Value::Bool(b) = value else { return None };
        Some(*b)
    }
    fn value(self) -> Value {
        Value::Bool(self)
    }
}

// the interpreter and native code must call exactly the signature the verifier checked
macro_rules! runtime_hooks {
    ($($op:ident => $name:ident($($arg:ident: $ty:ty),*) -> $ret:ty),+ $(,)?) => {
        /// Typed CPU runtime imports, shared by the interpreter and native compiler
        #[derive(Clone, Copy, Debug)]
        pub struct RuntimeHooks {
            $(
                #[doc = concat!("Implementation of HostFn::", stringify!($op))]
                pub $name: extern "C" fn($($ty),*) -> $ret,
            )+
        }

        impl RuntimeHooks {
            /// The native import addresses in [`HostFn::ALL`] order
            pub fn addresses(self) -> [usize; HostFn::ALL.len()] {
                [$(self.$name as usize),+]
            }

            pub(crate) fn call(self, op: HostFn, args: &[Value]) -> Result<Value, Error> {
                let invalid = || Error::Malformed(format!("invalid arguments to rt::{}", op.name()));
                match (op, args) {
                    $((HostFn::$op, [$($arg),*]) => Ok((self.$name)(
                        $(<$ty>::read($arg).ok_or_else(invalid)?),*
                    ).value()),)+
                    _ => Err(invalid()),
                }
            }
        }

        impl HostFn {
            /// Runtime imports in native table order
            pub const ALL: [Self; [$(Self::$op),+].len()] = [$(Self::$op),+];

            pub(crate) fn runtime_sig(self) -> Option<(Vec<Ty>, Ty)> {
                match self {
                    $(Self::$op => Some((vec![$(<$ty>::TY),*], <$ret>::TY)),)+
                    _ => None,
                }
            }
        }
    };
}

runtime_hooks! {
    Level => level() -> i64,
    RegHas => reg_has(fx: u64, i: i64) -> bool,
    RegGet => reg_get(fx: u64, i: i64) -> i64,
    RegSet => reg_set(on: bool, fx: u64, i: i64, value: i64) -> u64,
    PrBegin => pr_begin(on: bool, fx: u64) -> u64,
    PrText => pr_text(token: u64, on: bool, word: u64, n: u32) -> u64,
    PrInt => pr_int(token: u64, on: bool, value: i64) -> u64,
    PrNext => pr_next(token: u64, on: bool) -> u64,
    PrEnd => pr_end(token: u64, on: bool) -> u64,
    ExpandBegin => expand_begin() -> u64,
    Draw => draw(fx: u64, bound: u32) -> u32,
}
