//! The interned-value arena a model compiled from [`warpspec_lir::ir::ExprKind::Arena`]
//! calls reaches, in this process: [`Arena`] owns a `warpspec_intern::compiled::CompiledArena`
//! seeded as the generated model seeds its own, and the trampolines compiled code calls through
//!
//! Every trampoline has the one native signature
//! `extern "C" fn(ctx: *const Arena, a: u64, b: u64, c: u64) -> u64` that
//! [`ArenaFn`]'s documentation fixes, so the lowering builds every call the same way, and only
//! unpacks its arguments and packs its result: what each operation does is
//! [`CompiledArena`]'s, which the Rust the LIR emits calls too. The arena is shared by every
//! thread that runs the model: it never moves a value once interned, so reads take no lock
//! (`warpspec_intern::arena`)

mod memo;
use memo::{Literal, Part};
use std::sync::Arc;

use warpspec_intern::compiled::{CompiledArena, Seed};
use warpspec_intern::{
    ArenaConfig, CheckpointError, InternArena, RestoreError, Snapshot, Unanswered, gm,
};
use warpspec_lir::interp::Value;
use warpspec_lir::ir::{ArenaFn, Int, Intern, LazySet, Ty};

/// A model's arena, with the sets it tests lazily and its SYMMETRY's permutations
pub struct Arena {
    inner: Arc<CompiledArena>,
}

impl Arena {
    /// The arena a module's [`Intern`] describes, seeded on first use
    pub fn new(i: &Intern) -> Arc<Arena> {
        Self::with_config(i, ArenaConfig::default())
    }

    /// Use the same bounded layout as the generator that assigned the seed ids
    pub fn with_config(i: &Intern, config: ArenaConfig) -> Arc<Arena> {
        Arc::new(Arena {
            inner: Arc::new(CompiledArena::with_config(
                Seed {
                    order: i.order.clone(),
                    steps: i.seed.clone(),
                    strs: i.seed_strs.clone(),
                    lazies: i.lazies.iter().map(lazy).collect(),
                    perms: i.perms.clone(),
                },
                config,
            )),
        })
    }

    /// The arena, seeded the first time it is reached
    #[inline]
    pub fn get(&self) -> &InternArena {
        self.inner.get()
    }

    /// The arena's contents, for a checkpoint ([`CompiledArena::checkpoint`])
    pub fn checkpoint(&self) -> Result<Snapshot, CheckpointError> {
        self.inner.checkpoint()
    }

    /// Restores a checkpoint's arena; fails once the model has used its own
    pub fn install(&self, bytes: &[u8]) -> Result<(), RestoreError> {
        self.inner.try_install(bytes)
    }

    /// The first operation compiled code asked of the arena that got neither a value nor
    /// TLC's error, which leaves the run with no verdict ([`gm::Model::unanswered`])
    pub fn unanswered(&self) -> Option<&Unanswered> {
        self.inner.unanswered()
    }

    /// The address of `f`'s trampoline
    pub(crate) fn addr(f: ArenaFn) -> usize {
        tramp(f) as usize
    }

    /// One call of `f` with the interpreter's values, packed and unpacked as compiled code
    /// packs them, for a host that runs part of the model's IR in `warpspec_lir::interp`,
    /// such as a pruned successor's trace decoders, against the search's handles
    pub fn eval(&self, f: ArenaFn, args: &[Value]) -> Result<Value, String> {
        let (params, ret) = f.sig();
        if params.len() != args.len() || args.len() > ARGS {
            return Err(format!("gm::{}: argument count", f.name()));
        }
        let mut words = [0u64; ARGS];
        for ((w, a), t) in words.iter_mut().zip(args).zip(&params) {
            // `as` from the i128 keeps the low 64 bits, sign- or zero-extending as compiled
            // code does from the argument's own width
            *w = match (a, t) {
                (Value::Bool(b), Ty::Bool) => u64::from(*b),
                (Value::Int(Int::U32, v), Ty::Int(Int::U32)) => u64::from(
                    u32::try_from(*v).map_err(|_| format!("gm::{}: id out of range", f.name()))?,
                ),
                (Value::Int(i, v), Ty::Int(want)) if i == want => *v as u64,
                _ => return Err(format!("gm::{}: an argument of the wrong kind", f.name())),
            };
        }
        let r = {
            let [x, y, z, w] = words;
            tramp(f)(self, x, y, z, w)
        };
        let low = |t: &Ty| -> Result<Value, String> {
            Ok(match t {
                Ty::Bool => Value::Bool(r & 1 != 0),
                Ty::Int(Int::U32) => Value::int(Int::U32, i128::from(r as u32)),
                Ty::Int(Int::I64) => Value::int(Int::I64, i128::from(r as u32 as i32)),
                Ty::Int(Int::U64) => Value::int(Int::U64, i128::from(r & 0xffff_ffff)),
                t => return Err(format!("gm::{}: an arena result of {t:?}", f.name())),
            })
        };
        Ok(match &ret {
            Ty::Unit => Value::Unit,
            Ty::Tuple(parts) => {
                let [value, _] = parts.as_slice() else {
                    return Err(format!("gm::{}: an arena result of {ret:?}", f.name()));
                };
                let value = match value {
                    // a slice: the handle the call was given, with the length it returned
                    Ty::Tuple(_) => Value::Tuple(vec![args[0].clone(), low(&Ty::Int(Int::U64))?]),
                    t => low(t)?,
                };
                Value::Tuple(vec![value, Value::Bool(r >> OK & 1 != 0)])
            }
            Ty::Int(Int::U64) => Value::int(Int::U64, i128::from(r)),
            t => low(t)?,
        })
    }
}

fn lazy(l: &LazySet) -> gm::Lazy {
    let b = |l: &LazySet| Box::new(lazy(l));
    match l {
        LazySet::Fin(h) => gm::Lazy::Fin(*h),
        LazySet::Int => gm::Lazy::Int,
        LazySet::Any => gm::Lazy::Any,
        LazySet::Nat => gm::Lazy::Nat,
        LazySet::Str => gm::Lazy::Str,
        LazySet::Subset(s) => gm::Lazy::Subset(b(s)),
        LazySet::Seq(s) => gm::Lazy::Seq(b(s)),
        LazySet::FuncSet(d, r) => gm::Lazy::FuncSet(b(d), b(r)),
        LazySet::RecSet(fs) => gm::Lazy::RecSet(fs.iter().map(|(n, s)| (*n, lazy(s))).collect()),
        LazySet::Product(ss) => gm::Lazy::Product(ss.iter().map(lazy).collect()),
        LazySet::Cup(x, y) => gm::Lazy::Cup(b(x), b(y)),
    }
}

/// The most arguments an arena call has
pub(crate) const ARGS: usize = 4;

type Tramp = extern "C" fn(*const Arena, u64, u64, u64, u64) -> u64;

const OK: u32 = ArenaFn::OK_BIT;

fn pack_h((v, ok): (u32, bool)) -> u64 {
    u64::from(v) | (u64::from(ok) << OK)
}

fn pack_b((v, ok): (bool, bool)) -> u64 {
    u64::from(v) | (u64::from(ok) << OK)
}

/// An integer in the 32 bits the caller sign-extends; [`CompiledArena`] fails any result
/// past TLC's 32-bit integers, so the truncation keeps every value
fn pack_i((v, ok): (i64, bool)) -> u64 {
    u64::from(v as i32 as u32) | (u64::from(ok) << OK)
}

/// A slice's length with whether the value was one, the handle being the caller's argument;
/// [`CompiledArena`] fails a length past `u32`
fn pack_slice(((_, n), ok): ((u32, u64), bool)) -> u64 {
    (n & 0xffff_ffff) | (u64::from(ok) << OK)
}

/// The trampolines, each over the model's arena `a` and its arguments `x`, `y`, `z`, `w`. Only
/// `Except` has a fourth, whose third is a handle that leaves the high half of its word
macro_rules! tramps {
    ($($variant:ident => $name:ident $([$cached:ident])? |$a:ident, $x:ident, $y:ident, $z:ident, $w:ident| $body:expr;)*) => {
        fn tramp(f: ArenaFn) -> Tramp {
            match f { $(ArenaFn::$variant => $name,)* }
        }
        $(
        #[allow(unused_variables)]
        extern "C" fn $name(ctx: *const Arena, $x: u64, $y: u64, $z: u64, $w: u64) -> u64 {
            // SAFETY: compiled code passes the Arena it was compiled against, which the
            // compiled model keeps alive
            let $a = unsafe { &(*ctx).inner };
            tramps!(@call $([$cached])? $variant, $a, [$x, $y, $z | $w << 32], $body)
        }
    )*};
    (@call [memo] $variant:ident, $arena:ident, $args:expr, $body:expr) => {
        memo::call($arena, ArenaFn::$variant, $args, || $body)
    };
    (@call $variant:ident, $arena:ident, $args:expr, $body:expr) => { $body };
}

tramps! {
    Boolean => boolean |a, x, y, z, w| u64::from(a.boolean(x != 0));
    Int => int [memo] |a, x, y, z, w| pack_h(a.int(x as i64));
    Interval => interval |a, x, y, z, w| pack_h(a.interval(x as i64, y as i64));
    GetInt => get_int [memo] |a, x, y, z, w| pack_i(a.get_int(x as u32));
    GetBool => get_bool |a, x, y, z, w| pack_b(a.get_bool(x as u32));
    IsABag => is_a_bag |a, x, y, z, w| pack_b(a.is_a_bag(x as u32));
    Eq => eq [memo] |a, x, y, z, w| pack_b(a.eq(x as u32, y as u32, z as u32));
    Mem => mem [memo] |a, x, y, z, w| pack_b(a.mem(x as u32, y as u32, z as u32));
    Union => union |a, x, y, z, w| pack_h(a.union(x as u32, y as u32, z as u32));
    Inter => inter |a, x, y, z, w| pack_h(a.inter(x as u32, y as u32, z as u32));
    Diff => diff [memo] |a, x, y, z, w| pack_h(a.diff(x as u32, y as u32, z as u32));
    Subseteq => subseteq |a, x, y, z, w| pack_b(a.subseteq(x as u32, y as u32, z as u32));
    IsInjective => is_injective |a, x, y, z, w| pack_b(a.is_injective(x as u32, y as u32));
    Card => card |a, x, y, z, w| pack_i(a.card(x as u32));
    BigUnion => big_union |a, x, y, z, w| pack_h(a.big_union(x as u32, y as u32));
    Powerset => powerset |a, x, y, z, w| pack_h(a.powerset(x as u32));
    Unlisted => unlisted |a, x, y, z, w| pack_h(a.unlisted(x as u32));
    Len => len |a, x, y, z, w| pack_i(a.len(x as u32));
    Head => head |a, x, y, z, w| pack_h(a.head(x as u32));
    Tail => tail |a, x, y, z, w| pack_h(a.tail(x as u32));
    Append => append [memo] |a, x, y, z, w| pack_h(a.append(x as u32, y as u32));
    Concat => concat |a, x, y, z, w| pack_h(a.concat(x as u32, y as u32));
    Subseq => subseq |a, x, y, z, w| pack_h(a.subseq(x as u32, y as i64, z as i64));
    IsTuple => is_tuple |a, x, y, z, w| u64::from(a.is_tuple(x as u32, y));
    Apply => apply [memo] |a, x, y, z, w| pack_h(a.apply(x as u32, y as u32, z as u32));
    Field => field [memo] |a, x, y, z, w| pack_h(a.field(x as u32, y as u32));
    Except => except [memo] |a, x, y, z, w| pack_h(a.except(x as u32, y as u32, z as u32, w as u32));
    Range => range |a, x, y, z, w| pack_h(a.range(x as u32, y as u32));
    Domain => domain [memo] |a, x, y, z, w| pack_h(a.domain(x as u32));
    FuncMerge => func_merge |a, x, y, z, w| pack_h(a.func_merge(x as u32, y as u32, z as u32));
    Single => single |a, x, y, z, w| pack_h(a.single(x as u32, y as u32));
    MemLazy => mem_lazy [memo] |a, x, y, z, w| pack_b(a.mem_lazy(x as u32, y as u32));
    SubseteqLazy => subseteq_lazy |a, x, y, z, w| pack_b(a.subseteq_lazy(x as u32, y as u32));
    Permute => permute |a, x, y, z, w| u64::from(a.permute(x as u32, y as u32));
    OrbitOk => orbit_ok |a, x, y, z, w| pack_b(a.orbit_ok(x as u32));
    SymLess => sym_less |a, x, y, z, w| u64::from(a.sym_less(x as u32, y as u32));
    Members => members |a, x, y, z, w| pack_slice(a.members(x as u32));
    Elems => elems |a, x, y, z, w| pack_slice(a.elems(x as u32));
    At => at |a, x, y, z, w| u64::from(a.at(x as u32, y));
    VecNew => vec_new |a, x, y, z, w| memo::begin();
    VecPush => vec_push |a, x, y, z, w| { memo::push(x, Part::One(y as u32)); 0 };
    VecPush2 => vec_push2 |a, x, y, z, w| { memo::push(x, Part::Pair(y as u32, z as u32)); 0 };
    SetOfVec => set_of_vec |a, x, y, z, w| pack_h(Literal::Set(y as u32).finish(a, x));
    SeqOfVec => seq_of_vec |a, x, y, z, w| pack_h(Literal::Sequence.finish(a, x));
    RecOfVec => rec_of_vec |a, x, y, z, w| pack_h(Literal::Record.finish(a, x));
    FunOfVec => fun_of_vec |a, x, y, z, w| pack_h(Literal::Function(y as u32).finish(a, x));
}
