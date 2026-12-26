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

use std::sync::Arc;

use warpspec_intern::compiled::{CompiledArena, Seed};
use warpspec_intern::{ArenaConfig, InternArena, RestoreError, Unanswered, gm};
use warpspec_lir::interp::Value;
use warpspec_lir::ir::{ArenaFn, Int, Intern, LazySet, Ty};

/// A model's arena, with the sets it tests lazily and its SYMMETRY's permutations
pub struct Arena {
    inner: CompiledArena,
}

impl Arena {
    /// The arena a module's [`Intern`] describes, seeded on first use
    pub fn new(i: &Intern) -> Arc<Arena> {
        Self::with_config(i, ArenaConfig::default())
    }

    /// Use the same bounded layout as the generator that assigned the seed ids
    pub fn with_config(i: &Intern, config: ArenaConfig) -> Arc<Arena> {
        Arc::new(Arena {
            inner: CompiledArena::with_config(
                Seed {
                    order: i.order.clone(),
                    steps: i.seed.clone(),
                    strs: i.seed_strs.clone(),
                    lazies: i.lazies.iter().map(lazy).collect(),
                    perms: i.perms.clone(),
                },
                config,
            ),
        })
    }

    /// The arena, seeded the first time it is reached
    #[inline]
    pub fn get(&self) -> &InternArena {
        self.inner.get()
    }

    /// The arena's contents, for a checkpoint
    pub fn export(&self) -> Vec<u8> {
        self.inner.export()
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
        if params.len() != args.len() || args.len() > 3 {
            return Err(format!("gm::{}: argument count", f.name()));
        }
        let mut words = [0u64; 3];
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
        let r = tramp(f)(self, words[0], words[1], words[2]);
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

/// `f`'s trampoline
fn tramp(f: ArenaFn) -> Tramp {
    match f {
        ArenaFn::Boolean => boolean,
        ArenaFn::Int => int,
        ArenaFn::Interval => interval,
        ArenaFn::GetInt => get_int,
        ArenaFn::GetBool => get_bool,
        ArenaFn::IsABag => is_a_bag,
        ArenaFn::Eq => eq,
        ArenaFn::Mem => mem,
        ArenaFn::Union => union,
        ArenaFn::Inter => inter,
        ArenaFn::Diff => diff,
        ArenaFn::Subseteq => subseteq,
        ArenaFn::Card => card,
        ArenaFn::BigUnion => big_union,
        ArenaFn::Powerset => powerset,
        ArenaFn::Len => len,
        ArenaFn::Head => head,
        ArenaFn::Tail => tail,
        ArenaFn::Append => append,
        ArenaFn::Concat => concat,
        ArenaFn::Subseq => subseq,
        ArenaFn::IsTuple => is_tuple,
        ArenaFn::Apply => apply,
        ArenaFn::Field => field,
        ArenaFn::Except => except,
        ArenaFn::Range => range,
        ArenaFn::Domain => domain,
        ArenaFn::FuncMerge => func_merge,
        ArenaFn::Single => single,
        ArenaFn::MemLazy => mem_lazy,
        ArenaFn::SubseteqLazy => subseteq_lazy,
        ArenaFn::Permute => permute,
        ArenaFn::OrbitOk => orbit_ok,
        ArenaFn::SymLess => sym_less,
        ArenaFn::Members => members,
        ArenaFn::Elems => elems,
        ArenaFn::At => at,
        ArenaFn::VecNew => vec_new,
        ArenaFn::VecPush => vec_push,
        ArenaFn::VecPush2 => vec_push2,
        ArenaFn::SetOfVec => set_of_vec,
        ArenaFn::SeqOfVec => seq_of_vec,
        ArenaFn::RecOfVec => rec_of_vec,
        ArenaFn::FunOfVec => fun_of_vec,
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

type Tramp = extern "C" fn(*const Arena, u64, u64, u64) -> u64;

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

/// The trampolines, each over the model's arena `a` and its arguments `x`, `y`, `z`
macro_rules! tramps {
    ($($name:ident |$a:ident, $x:ident, $y:ident, $z:ident| $body:expr;)*) => {$(
        #[allow(unused_variables)]
        extern "C" fn $name(ctx: *const Arena, $x: u64, $y: u64, $z: u64) -> u64 {
            // SAFETY: compiled code passes the Arena it was compiled against, which the
            // compiled model keeps alive
            let $a = unsafe { &(*ctx).inner };
            $body
        }
    )*};
}

tramps! {
    boolean |a, x, y, z| u64::from(a.boolean(x != 0));
    int |a, x, y, z| pack_h(a.int(x as i64));
    interval |a, x, y, z| pack_h(a.interval(x as i64, y as i64));
    get_int |a, x, y, z| pack_i(a.get_int(x as u32));
    get_bool |a, x, y, z| pack_b(a.get_bool(x as u32));
    is_a_bag |a, x, y, z| pack_b(a.is_a_bag(x as u32));
    eq |a, x, y, z| pack_b(a.eq(x as u32, y as u32));
    mem |a, x, y, z| pack_b(a.mem(x as u32, y as u32));
    union |a, x, y, z| pack_h(a.union(x as u32, y as u32));
    inter |a, x, y, z| pack_h(a.inter(x as u32, y as u32));
    diff |a, x, y, z| pack_h(a.diff(x as u32, y as u32));
    subseteq |a, x, y, z| pack_b(a.subseteq(x as u32, y as u32));
    card |a, x, y, z| pack_i(a.card(x as u32));
    big_union |a, x, y, z| pack_h(a.big_union(x as u32));
    powerset |a, x, y, z| pack_h(a.powerset(x as u32));
    len |a, x, y, z| pack_i(a.len(x as u32));
    head |a, x, y, z| pack_h(a.head(x as u32));
    tail |a, x, y, z| pack_h(a.tail(x as u32));
    append |a, x, y, z| pack_h(a.append(x as u32, y as u32));
    concat |a, x, y, z| pack_h(a.concat(x as u32, y as u32));
    subseq |a, x, y, z| pack_h(a.subseq(x as u32, y as i64, z as i64));
    is_tuple |a, x, y, z| u64::from(a.is_tuple(x as u32, y));
    apply |a, x, y, z| pack_h(a.apply(x as u32, y as u32));
    field |a, x, y, z| pack_h(a.field(x as u32, y as u32));
    except |a, x, y, z| pack_h(a.except(x as u32, y as u32, z as u32));
    range |a, x, y, z| pack_h(a.range(x as u32));
    domain |a, x, y, z| pack_h(a.domain(x as u32));
    func_merge |a, x, y, z| pack_h(a.func_merge(x as u32, y as u32));
    single |a, x, y, z| pack_h(a.single(x as u32, y as u32));
    mem_lazy |a, x, y, z| pack_b(a.mem_lazy(x as u32, y as u32));
    subseteq_lazy |a, x, y, z| pack_b(a.subseteq_lazy(x as u32, y as u32));
    permute |a, x, y, z| u64::from(a.permute(x as u32, y as u32));
    orbit_ok |a, x, y, z| pack_b(a.orbit_ok(x as u32));
    sym_less |a, x, y, z| u64::from(a.sym_less(x as u32, y as u32));
    members |a, x, y, z| pack_slice(a.members(x as u32));
    elems |a, x, y, z| pack_slice(a.elems(x as u32));
    at |a, x, y, z| u64::from(a.at(x as u32, y));
    vec_new |a, x, y, z| a.vec_new();
    vec_push |a, x, y, z| { a.vec_push(x, y as u32); 0 };
    vec_push2 |a, x, y, z| { a.vec_push2(x, y as u32, z as u32); 0 };
    set_of_vec |a, x, y, z| pack_h(a.set_of_vec(x));
    seq_of_vec |a, x, y, z| pack_h(a.seq_of_vec(x));
    rec_of_vec |a, x, y, z| pack_h(a.rec_of_vec(x));
    fun_of_vec |a, x, y, z| pack_h(a.fun_of_vec(x));
}
