//! The interned-value arena a model compiled from [`warpspec_lir::ir::ExprKind::Arena`]
//! calls reaches, in this process: [`Arena`] owns a `warpspec_intern::gm::Model` seeded as the
//! generated model seeds its own, and the trampolines compiled code calls through
//!
//! Every trampoline has the one native signature
//! `extern "C" fn(ctx: *const Arena, a: u64, b: u64, c: u64) -> u64` that
//! [`ArenaFn`]'s documentation fixes, so the lowering builds every call the same way. The arena
//! is shared by every thread that runs the model: it never moves a value once interned, so
//! reads take no lock (`warpspec_intern::arena`). The buffers a set, sequence, record or
//! function literal is built in are the calling thread's own, named by a token

use std::cell::RefCell;
use std::sync::{Arc, OnceLock};

use warpspec_intern::{ArenaVal, InternArena, Perm, Unanswered, gm};
use warpspec_lir::interp::Value;
use warpspec_lir::ir::{ArenaFn, Int, Intern, LazySet, Ty};

/// A model's arena, with the sets it tests lazily and its SYMMETRY's permutations
pub struct Arena {
    model: gm::Model,
    seed: Vec<u32>,
    seed_strs: Vec<String>,
    lazies: Vec<gm::Lazy>,
    perm_names: Vec<Vec<(String, String)>>,
    perms: OnceLock<Vec<Perm>>,
}

impl Arena {
    /// The arena a module's [`Intern`] describes, seeded on first use
    pub fn new(i: &Intern) -> Arc<Arena> {
        Arc::new(Arena {
            model: gm::Model::with_order(i.order.clone()),
            seed: i.seed.clone(),
            seed_strs: i.seed_strs.clone(),
            lazies: i.lazies.iter().map(lazy).collect(),
            perm_names: i.perms.clone(),
            perms: OnceLock::new(),
        })
    }

    fn seed(&self, a: &InternArena) {
        let strs: Vec<&str> = self.seed_strs.iter().map(String::as_str).collect();
        gm::seed_stream(a, &self.seed, &strs);
    }

    /// The arena, seeded the first time it is reached
    #[inline]
    pub fn get(&self) -> &InternArena {
        self.model.get(|a| self.seed(a))
    }

    /// The arena's contents, for a checkpoint
    pub fn export(&self) -> Vec<u8> {
        self.model.export(|a| self.seed(a))
    }

    /// Restores a checkpoint's arena; fails once the model has used its own
    pub fn install(&self, bytes: &[u8]) -> Result<(), String> {
        self.model.install(bytes, |a| self.seed(a))
    }

    /// The first operation compiled code asked of the arena that got neither a value nor
    /// TLC's error, which leaves the run with no verdict ([`gm::Model::unanswered`])
    pub fn unanswered(&self) -> Option<&Unanswered> {
        self.model.unanswered()
    }

    fn perms(&self) -> &[Perm] {
        self.perms.get_or_init(|| {
            let a = self.get();
            self.perm_names
                .iter()
                .map(|p| {
                    let pairs: Vec<(&str, &str)> =
                        p.iter().map(|(x, y)| (x.as_str(), y.as_str())).collect();
                    gm::perm_named(a, &pairs)
                })
                .collect()
        })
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

/// An integer in the 32 bits the caller sign-extends: TLC's integers fit, and a count past
/// them (a set of 2^31 members, which no arena holds) fails
fn pack_i((v, ok): (i64, bool)) -> u64 {
    match i32::try_from(v) {
        Ok(v) => u64::from(v as u32) | (u64::from(ok) << OK),
        Err(_) => 0,
    }
}

/// A slice's length with whether the value was one, the handle being the caller's argument
fn pack_slice((xs, ok): (&[u32], bool)) -> u64 {
    match u32::try_from(xs.len()) {
        Ok(n) => u64::from(n) | (u64::from(ok) << OK),
        Err(_) => 0,
    }
}

/// The trampolines, each over the seeded arena `a` and its arguments `x`, `y`, `z`
macro_rules! tramps {
    ($($name:ident |$ar:ident, $a:ident, $x:ident, $y:ident, $z:ident| $body:expr;)*) => {$(
        #[allow(unused_variables)]
        extern "C" fn $name(ctx: *const Arena, $x: u64, $y: u64, $z: u64) -> u64 {
            // SAFETY: compiled code passes the Arena it was compiled against, which the
            // compiled model keeps alive
            let $ar = unsafe { &*ctx };
            let $a = $ar.get();
            $body
        }
    )*};
}

tramps! {
    boolean |ar, a, x, y, z| u64::from(gm::boolean(a, x != 0));
    int |ar, a, x, y, z| pack_h(gm::int(a, x as i64));
    interval |ar, a, x, y, z| pack_h(gm::interval(a, x as i64, y as i64));
    get_int |ar, a, x, y, z| pack_i(gm::get_int(a, x as u32));
    get_bool |ar, a, x, y, z| pack_b(gm::get_bool(a, x as u32));
    eq |ar, a, x, y, z| pack_b(gm::eq(a, x as u32, y as u32));
    mem |ar, a, x, y, z| pack_b(gm::mem(a, x as u32, y as u32));
    union |ar, a, x, y, z| pack_h(gm::union(a, x as u32, y as u32));
    inter |ar, a, x, y, z| pack_h(gm::inter(a, x as u32, y as u32));
    diff |ar, a, x, y, z| pack_h(gm::diff(a, x as u32, y as u32));
    subseteq |ar, a, x, y, z| pack_b(gm::subseteq(a, x as u32, y as u32));
    card |ar, a, x, y, z| pack_i(gm::card(a, x as u32));
    big_union |ar, a, x, y, z| pack_h(gm::big_union(a, x as u32));
    powerset |ar, a, x, y, z| pack_h(gm::powerset(a, x as u32));
    len |ar, a, x, y, z| pack_i(gm::len(a, x as u32));
    head |ar, a, x, y, z| pack_h(gm::head(a, x as u32));
    tail |ar, a, x, y, z| pack_h(gm::tail(a, x as u32));
    append |ar, a, x, y, z| pack_h(gm::append(a, x as u32, y as u32));
    concat |ar, a, x, y, z| pack_h(gm::concat(a, x as u32, y as u32));
    subseq |ar, a, x, y, z| pack_h(gm::subseq(a, x as u32, y as i64, z as i64));
    is_tuple |ar, a, x, y, z| u64::from(gm::is_tuple(a, x as u32, y as usize));
    apply |ar, a, x, y, z| pack_h(gm::apply(a, x as u32, y as u32));
    field |ar, a, x, y, z| pack_h(gm::field(a, x as u32, y as u32));
    except |ar, a, x, y, z| pack_h(gm::except(a, x as u32, y as u32, z as u32));
    range |ar, a, x, y, z| pack_h(gm::range(a, x as u32));
    domain |ar, a, x, y, z| pack_h(gm::domain(a, x as u32));
    func_merge |ar, a, x, y, z| pack_h(gm::func_merge(a, x as u32, y as u32));
    single |ar, a, x, y, z| pack_h(gm::single(a, x as u32, y as u32));
    mem_lazy |ar, a, x, y, z| pack_b(gm::mem_lazy(a, x as u32, &ar.lazies[y as usize]));
    subseteq_lazy |ar, a, x, y, z| pack_b(gm::subseteq_lazy(a, x as u32, &ar.lazies[y as usize]));
    permute |ar, a, x, y, z| u64::from(gm::permute(a, x as u32, &ar.perms()[y as usize]));
    orbit_ok |ar, a, x, y, z| pack_b(gm::orbit_ok(a, x as u32, ar.perms()));
    sym_less |ar, a, x, y, z| u64::from(gm::sym_less(a, x as u32, y as u32));
    members |ar, a, x, y, z| pack_slice(gm::members(a, x as u32));
    elems |ar, a, x, y, z| pack_slice(gm::elems(a, x as u32));
    at |ar, a, x, y, z| u64::from(nth(a, x as u32, y));
    vec_new |ar, a, x, y, z| Bufs::with(|b| b.new_buf());
    vec_push |ar, a, x, y, z| Bufs::with(|b| { b.bufs[x as usize].one.push(y as u32); 0 });
    vec_push2 |ar, a, x, y, z| Bufs::with(|b| { b.bufs[x as usize].two.push((y as u32, z as u32)); 0 });
    set_of_vec |ar, a, x, y, z| Bufs::consume(x, |b| pack_h(gm::set_of(a, &b.one)));
    seq_of_vec |ar, a, x, y, z| Bufs::consume(x, |b| pack_h(gm::seq_of(a, &b.one)));
    rec_of_vec |ar, a, x, y, z| Bufs::consume(x, |b| pack_h(gm::rec_of(a, &b.two)));
    fun_of_vec |ar, a, x, y, z| Bufs::consume(x, |b| pack_h(gm::fun_of(a, &b.two)));
}

/// Member or element `i` of the set or sequence `s`, 0 past its end: the slices `members` and
/// `elems` give are of one value, which the loop over them names by handle
fn nth(a: &InternArena, s: u32, i: u64) -> u32 {
    let xs = match gm::get(a, s) {
        ArenaVal::Set(xs) | ArenaVal::Seq(xs) => xs,
        _ => return 0,
    };
    usize::try_from(i)
        .ok()
        .and_then(|i| xs.get(i))
        .map_or(0, |x| x.raw())
}

/// One literal's handles, or its pairs for a record or function
#[derive(Default)]
struct Buf {
    one: Vec<u32>,
    two: Vec<(u32, u32)>,
}

/// The calling thread's buffers, by token, and the tokens free for reuse
#[derive(Default)]
struct Bufs {
    bufs: Vec<Buf>,
    free: Vec<usize>,
}

thread_local! {
    static BUFS: RefCell<Bufs> = RefCell::new(Bufs::default());
}

impl Bufs {
    fn with<T>(f: impl FnOnce(&mut Bufs) -> T) -> T {
        BUFS.with(|b| f(&mut b.borrow_mut()))
    }

    fn new_buf(&mut self) -> u64 {
        let k = match self.free.pop() {
            Some(k) => k,
            None => {
                self.bufs.push(Buf::default());
                self.bufs.len() - 1
            }
        };
        k as u64
    }

    /// Builds a value from buffer `k` and frees it, keeping its storage for the next literal;
    /// the arena call runs with the buffers released, so it may not reenter them
    fn consume(k: u64, f: impl FnOnce(&Buf) -> u64) -> u64 {
        let k = k as usize;
        let buf = Bufs::with(|b| std::mem::take(&mut b.bufs[k]));
        let r = f(&buf);
        let Buf { mut one, mut two } = buf;
        one.clear();
        two.clear();
        Bufs::with(|b| {
            b.bufs[k] = Buf { one, two };
            b.free.push(k);
        });
        r
    }
}
