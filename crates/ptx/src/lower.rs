//! The translation of a model function into a PTX function body
//!
//! Recursive and large value helpers use device calls. Mutable references and kernel-specific
//! sink actions stay inline, so they can use the caller's places and registers. A local lives in
//! registers, one per scalar leaf, unless it exceeds [`VARS_LIMIT`] or [`in_memory`] finds an
//! index not known at compile time, when it lives in a local buffer. A small array read through
//! such an index picks the element with selects. An aggregate constant folds where its indices
//! are constants and is read from global data elsewhere
//!
//! Integers keep Rust's release semantics: arithmetic wraps, an 8- or 16-bit result is
//! normalized back into its 32-bit register, shift amounts are masked to the width (PTX clamps
//! them), and what a release build panics on (a zero divisor, `MIN / -1`, an index out of
//! bounds) traps, as does code Rust would not reach. A 128-bit integer is a pair of 64-bit
//! registers ([`wide`](crate::wide)). A bool is a predicate. Control flow maps
//! one to one onto labels and branches; after a jump the body drops what follows up to the
//! next label, so an expression may diverge part way

use std::collections::{BTreeSet, HashMap, HashSet};

use warpspec_lir::analysis::{CallMode, call_modes, in_memory, leaf_count, pure_within};
use warpspec_lir::ir::{
    Arg, Arm, BinOp, Block as LBlock, Const, ConstVal, Expr, ExprKind, Func, Int, Intrinsic, Local,
    Meta, Module, Pass, Place, SinkCall, Stmt, TraceEvent, Ty, UnOp,
};

use crate::isa::{
    Body, Class, Cmp, Data, Function, Inst, It, Kind, Mt, Op1, Op2, PLogic, Reg, Space, Src, Sym,
};
use crate::wide::{self, Helper, Wide};

pub(crate) type R<T> = Result<T, String>;

/// Elements times leaves up to which an array read through an unknown index stays in registers
/// and is picked with selects
const PICK_LIMIT: u64 = 16;

/// Nodes up to which a side-effect-free operand is computed outright rather than behind a
/// branch
const SAFE_BUDGET: u32 = 48;

/// Scalars up to which a local may live in registers
const VARS_LIMIT: u64 = 1 << 16;

/// Budget for the register arguments and result of one private device call
const CALL_WORDS: usize = 64;

/// The integer type of an operation on values of type `i`
pub(crate) fn it(i: Int) -> It {
    It::of(i.bits() == 64, i.signed())
}

/// Whether `t` is a scalar: a bool or an integer, one register or, at 128 bits, two
fn is_scalar(t: &Ty) -> bool {
    matches!(t, Ty::Bool | Ty::Int(_))
}

/// Whether integer type `i` lives in a pair of registers
fn is_wide(i: Int) -> bool {
    i.bits() == 128
}

/// The register class of a scalar of type `t` that fits one register
fn scalar_class(t: &Ty) -> Option<Class> {
    match t {
        Ty::Bool => Some(Class::Pred),
        Ty::Int(i) if i.bits() == 64 => Some(Class::B64),
        Ty::Int(i) if i.bits() < 64 => Some(Class::B32),
        _ => None,
    }
}

/// `v`, of type `i`, as the bits its register holds: extended to the register's width by the
/// type's signedness
pub(crate) fn reg_bits(i: Int, v: i128) -> u64 {
    let bits = i.wrap(v) as i64 as u64;
    if i.bits() == 64 {
        bits
    } else {
        bits & 0xffff_ffff
    }
}

/// Size and alignment in memory, laid out as C lays out the same structs and arrays; a bool
/// is a byte
pub(crate) fn size_align(t: &Ty) -> R<(u64, u64)> {
    Ok(match t {
        Ty::Bool => (1, 1),
        Ty::Int(i) => (u64::from(i.bits() / 8), u64::from(i.bits() / 8)),
        Ty::Unit => (0, 1),
        Ty::Array(e, n) => {
            let (s, a) = size_align(e)?;
            let size = s
                .checked_mul(*n)
                .filter(|&s| s <= u64::from(u32::MAX))
                .ok_or_else(|| format!("a value of {n} elements of {s} bytes"))?;
            (size, a)
        }
        Ty::Tuple(ts) => {
            let (mut off, mut al) = (0u64, 1u64);
            for t in ts {
                let (s, a) = size_align(t)?;
                off = off.next_multiple_of(a) + s;
                al = al.max(a);
            }
            (off.next_multiple_of(al), al)
        }
    })
}

/// The offset of field `j` of a tuple of `ts`
fn field_offset(ts: &[Ty], j: usize) -> R<u64> {
    let mut off = 0u64;
    for (k, t) in ts.iter().enumerate() {
        let (s, a) = size_align(t)?;
        off = off.next_multiple_of(a);
        if k == j {
            return Ok(off);
        }
        off += s;
    }
    Err(format!("field {j} of a {}-tuple", ts.len()))
}

/// The memory type a scalar of type `t` is stored as
fn mem_type(t: &Ty) -> R<Mt> {
    Ok(match t {
        Ty::Bool => Mt::U8,
        Ty::Int(i) => match (i.bits(), i.signed()) {
            (8, false) => Mt::U8,
            (8, true) => Mt::S8,
            (16, false) => Mt::U16,
            (16, true) => Mt::S16,
            (32, _) => Mt::U32,
            (64, _) => Mt::U64,
            // two u64s, which load and store place themselves
            _ => return Err(format!("a scalar store of a {}-bit integer", i.bits())),
        },
        t => return Err(format!("a scalar store of {t:?}")),
    })
}

/// Writes constant `v` of type `t` into `out` at `off`, laid out as [`size_align`] lays it out
fn const_bytes(v: &ConstVal, t: &Ty, out: &mut [u8], off: u64) -> R<()> {
    let at = off as usize;
    match (v, t) {
        (ConstVal::Int(x), Ty::Int(i)) => {
            let n = (i.bits() / 8) as usize;
            let bytes = (i.wrap(*x) as u128).to_le_bytes();
            out[at..at + n].copy_from_slice(&bytes[..n]);
        }
        (ConstVal::Bool(b), Ty::Bool) => out[at] = u8::from(*b),
        (ConstVal::Array(vs), Ty::Array(e, n)) if vs.len() as u64 == *n => {
            let (s, _) = size_align(e)?;
            for (k, v) in vs.iter().enumerate() {
                const_bytes(v, e, out, off + s * k as u64)?;
            }
        }
        (ConstVal::Tuple(vs), Ty::Tuple(ts)) if vs.len() == ts.len() => {
            for (j, (v, t)) in vs.iter().zip(ts).enumerate() {
                const_bytes(v, t, out, off + field_offset(ts, j)?)?;
            }
        }
        _ => return Err(format!("a constant value that is not a {t:?}")),
    }
    Ok(())
}

/// What every function's translation shares: the model, its constants and where each local
/// lives
pub(crate) struct ModuleCx<'m> {
    funcs: HashMap<&'m str, &'m Func>,
    modes: HashMap<&'m str, CallMode>,
    consts: HashMap<&'m str, &'m Const>,
    /// Per function, per local: whether it lives in memory
    mem: HashMap<&'m str, Vec<bool>>,
    /// Words per state, the width of every emitted state
    pub words: u64,
}

impl<'m> ModuleCx<'m> {
    pub fn new(m: &'m Module) -> R<Self> {
        let mut modes = call_modes(m);
        for f in &m.funcs {
            let mut words = word_count(&f.ret);
            for p in &f.params {
                let Some(local) = f.locals.get(p.local.0 as usize) else {
                    return Err(format!(
                        "{}: parameter local {} undeclared",
                        f.name, p.local.0
                    ));
                };
                words = words.saturating_add(word_count(&local.ty));
            }
            // the sink owns kernel registers and large signatures would expand
            // each array element into a separate PTX parameter
            if f.sink || words > CALL_WORDS {
                modes.insert(&f.name, CallMode::Inline);
            }
        }
        Ok(ModuleCx {
            funcs: m.funcs.iter().map(|f| (f.name.as_str(), f)).collect(),
            consts: m.consts.iter().map(|c| (c.name.as_str(), c)).collect(),
            mem: in_memory(m, PICK_LIMIT),
            modes,
            words: m.meta.words,
        })
    }

    pub fn func(&self, name: &str) -> R<&'m Func> {
        self.get(name)
            .ok_or_else(|| format!("the model has no {name}"))
    }

    /// The model's function `name`, when it has one
    pub fn get(&self, name: &str) -> Option<&'m Func> {
        self.funcs.get(name).copied()
    }
}

/// What the module's functions share beyond themselves: global data, the aggregate constants
/// read through an index not known at compile time, each written once; and the helper
/// functions 128-bit division calls
#[derive(Default)]
pub(crate) struct DataSet {
    pub data: Vec<Data>,
    by_name: HashMap<String, u32>,
    pub helpers: BTreeSet<Helper>,
    internal: Vec<String>,
}

impl DataSet {
    fn register(&mut self, f: &Func) -> String {
        let index = self
            .internal
            .iter()
            .position(|n| n == &f.name)
            .unwrap_or_else(|| {
                self.internal.push(f.name.clone());
                self.internal.len() - 1
            });
        format!("ws_lir_{index}")
    }

    /// Emit each reachable private body once, including any it calls itself
    pub fn functions(&mut self, cx: &ModuleCx) -> R<Vec<Function>> {
        let mut functions = Vec::new();
        while functions.len() < self.internal.len() {
            let index = functions.len();
            let f = cx.func(&self.internal[index])?;
            let mut body = Body::default();
            let mut params = Vec::new();
            let mut args = Vec::new();
            for p in &f.params {
                let t = &f.locals[p.local.0 as usize].ty;
                let words = registers(&mut body, t);
                args.push(unpack(&mut body, t, &mut words.iter().copied())?);
                params.extend(words);
            }
            let v = translate(cx, self, &mut body, f, args, None)?;
            let rets = pack(&mut body, &v);
            body.push(Inst::Ret);
            functions.push(Function {
                name: format!("ws_lir_{index}"),
                kind: Kind::Func { params, rets },
                body,
            });
        }
        let mut all = wide::helper_funcs(&self.helpers);
        all.extend(functions);
        Ok(all)
    }

    fn of(&mut self, c: &Const) -> R<u32> {
        if let Some(&k) = self.by_name.get(&c.name) {
            return Ok(k);
        }
        let (size, align) = size_align(&c.ty)?;
        let mut bytes = vec![0u8; size as usize];
        const_bytes(&c.value, &c.ty, &mut bytes, 0)?;
        let k = self.data.len() as u32;
        self.data.push(Data {
            name: format!("ws_k{k}"),
            align: align.max(8),
            bytes,
        });
        self.by_name.insert(c.name.clone(), k);
        Ok(k)
    }

    /// A table of u32s a kernel reads that no constant of the model holds
    pub fn table(&mut self, values: &[u32]) -> Sym {
        let k = self.data.len() as u32;
        self.data.push(Data {
            name: format!("ws_k{k}"),
            align: 8,
            bytes: values.iter().flat_map(|v| v.to_le_bytes()).collect(),
        });
        Sym::Data(k)
    }
}

/// What a kernel does with the sink calls of the `successors` inlined into it: each method
/// writes the call's effect into the body at the call site. The search's level kernels
/// insert and count (`kernels`), a simulation step checks and picks (`sim`)
pub(crate) trait Sink {
    /// One successor Next generated, before the CONSTRAINT
    fn generated(&self, b: &mut Body);
    /// A value left the range its encoding holds
    fn overflow(&self, b: &mut Body);
    /// A successor the CONSTRAINT keeps, the model's words of it
    fn emit(&self, b: &mut Body, state: Vec<Reg>);
    /// A successor the CONSTRAINT or ACTION_CONSTRAINT pruned failed a check TLC still makes,
    /// with this nonzero u32 code ([`PrunedCodes`] reads it); once per generated copy
    fn pruned(&self, b: &mut Body, code: Reg);
    /// A trace walk's event ([`warpspec_lir::traced`]), its operands in registers: the
    /// predicate that stops the walk. The search's sinks take none
    fn trace(&self, _b: &mut Body, ev: TraceArgs) -> R<Reg> {
        Err(format!("{ev:?}: a trace event outside a trace walk"))
    }
}

/// A trace event's operands, as [`Sink::trace`] takes them
#[derive(Debug)]
pub(crate) enum TraceArgs {
    /// A kept successor `state` slot `slot` built, with the u32 count of its copies
    Kept {
        slot: Reg,
        copies: Reg,
        state: Vec<Reg>,
    },
    /// A build that stops the search, at the u64 `site`; which check failed there is the
    /// host's to find, on the CPU
    Overflow { slot: Reg, site: Reg },
    /// A pruned successor that fails a check with the u32 `code`
    Pruned {
        slot: Reg,
        code: Reg,
        cursor: Vec<Reg>,
    },
    /// An enabled build as the ordered walk reports it: the u32 copies, the u32
    /// `warpspec_abi::TracedBuild` outcome the walk decided, its u32 code and u64 site, the
    /// cursor before the build and the successor
    Build {
        slot: Reg,
        copies: Reg,
        outcome: Reg,
        code: Reg,
        site: Reg,
        cursor: Vec<Reg>,
        state: Vec<Reg>,
    },
}

/// The codes that tell apart the failures of the checks on a pruned successor, as the
/// lowering that kept those checks records them ([`Meta::pruned_truncated`],
/// [`Meta::pruned_property`]): a sequence its slot cut short, a PROPERTY conjunct, else an
/// invariant code as `invariants_hold` gives it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct PrunedCodes {
    /// The code of a truncated successor, 0 for a model that has none
    pub truncated: u32,
    /// The flag of a PROPERTY conjunct's code
    pub property: u32,
}

impl PrunedCodes {
    pub fn of(meta: &Meta) -> Self {
        PrunedCodes {
            truncated: meta.pruned_truncated,
            property: meta.pruned_property,
        }
    }

    /// Predicates of whether the u32 `code` is a truncated successor's, and whether it is a
    /// failed invariant's; zero is neither, and what is neither else is a PROPERTY's
    pub fn classify(self, b: &mut Body, code: Reg) -> (Reg, Reg) {
        let truncated = if self.truncated != 0 {
            b.setp(Cmp::Eq, It::U32, code, u64::from(self.truncated))
        } else {
            b.imm(Class::Pred, 0)
        };
        let prop = b.op2(Op2::And, It::U32, code, u64::from(self.property));
        let no_prop = b.setp(Cmp::Eq, It::U32, prop, 0);
        let nonzero = b.setp(Cmp::Ne, It::U32, code, 0);
        let not_truncated = b.pnot(truncated);
        let inv = b.plogic(PLogic::And, no_prop, nonzero);
        let inv = b.plogic(PLogic::And, inv, not_truncated);
        (truncated, inv)
    }
}

/// `acc = first_failure(acc, c)` of u32 invariant codes: the lowest nonzero one, 0 for none,
/// so a zero `c` leaves `acc`
pub(crate) fn fold_first_failure(b: &mut Body, acc: Reg, c: Reg) {
    let m = b.op2(Op2::Min, It::U32, acc, c);
    let none = b.setp(Cmp::Eq, It::U32, acc, 0);
    let first = b.selp(It::U32, c, m, none);
    let zero = b.setp(Cmp::Eq, It::U32, c, 0);
    b.push(Inst::Selp {
        t: It::U32,
        d: acc,
        a: Src::Reg(acc),
        b: Src::Reg(first),
        p: zero,
    });
}

/// A value: a scalar in one register, a 128-bit integer, an aggregate's parts, or nothing
#[derive(Clone, Debug)]
pub(crate) enum Val {
    S(Reg),
    W(Wide),
    Agg(Vec<Val>),
    Unit,
}

impl Val {
    fn s(&self) -> R<Reg> {
        match self {
            Val::S(v) => Ok(*v),
            Val::W(_) => Err("a 128-bit integer where a narrower scalar is expected".into()),
            _ => Err("an aggregate where a scalar is expected".into()),
        }
    }

    fn w(&self) -> R<Wide> {
        match self {
            Val::W(w) => Ok(*w),
            _ => Err("a value where a 128-bit integer is expected".into()),
        }
    }

    /// Each scalar leaf, 128-bit integers whole, in memory order
    fn scalars(&self, out: &mut Vec<Val>) {
        match self {
            Val::S(_) | Val::W(_) => out.push(self.clone()),
            Val::Agg(p) => p.iter().for_each(|v| v.scalars(out)),
            Val::Unit => {}
        }
    }

    fn parts(&self) -> R<&[Val]> {
        match self {
            Val::Agg(p) => Ok(p),
            _ => Err("a scalar where an aggregate is expected".into()),
        }
    }

    /// Each register, a 128-bit integer's low half first
    pub fn leaves(&self, out: &mut Vec<Reg>) {
        match self {
            Val::S(v) => out.push(*v),
            Val::W(w) => out.extend([w.lo, w.hi]),
            Val::Agg(p) => p.iter().for_each(|v| v.leaves(out)),
            Val::Unit => {}
        }
    }
}

// the PTX multi-result convention uses 64-bit words, low half first for wide values
fn word_count(t: &Ty) -> usize {
    match t {
        Ty::Unit => 0,
        Ty::Bool => 1,
        Ty::Int(i) => {
            if is_wide(*i) {
                2
            } else {
                1
            }
        }
        Ty::Array(elem, n) => {
            word_count(elem).saturating_mul(usize::try_from(*n).unwrap_or(usize::MAX))
        }
        Ty::Tuple(fields) => fields.iter().map(word_count).fold(0, usize::saturating_add),
    }
}

fn registers(b: &mut Body, t: &Ty) -> Vec<Reg> {
    (0..word_count(t)).map(|_| b.reg(Class::B64)).collect()
}

fn pack(b: &mut Body, value: &Val) -> Vec<Reg> {
    let mut leaves = Vec::new();
    value.leaves(&mut leaves);
    leaves
        .into_iter()
        .map(|r| match r.class {
            Class::Pred => b.selp(It::U64, 1, 0, r),
            Class::B32 => b.cvt(It::U64, It::U32, r),
            Class::B64 => b.copy(r),
        })
        .collect()
}

fn unpack(b: &mut Body, t: &Ty, words: &mut impl Iterator<Item = Reg>) -> R<Val> {
    Ok(match t {
        Ty::Unit => Val::Unit,
        Ty::Array(e, n) => Val::Agg((0..*n).map(|_| unpack(b, e, words)).collect::<R<_>>()?),
        Ty::Tuple(ts) => Val::Agg(ts.iter().map(|t| unpack(b, t, words)).collect::<R<_>>()?),
        Ty::Int(i) if is_wide(*i) => Val::W(Wide {
            lo: words.next().ok_or("missing low word")?,
            hi: words.next().ok_or("missing high word")?,
        }),
        Ty::Int(_) | Ty::Bool => {
            let word = words.next().ok_or("missing scalar")?;
            Val::S(match t {
                Ty::Bool => b.setp(Cmp::Ne, It::U64, word, 0),
                Ty::Int(i) if i.bits() < 64 => b.cvt(It::U32, It::U64, word),
                _ => word,
            })
        }
    })
}

/// A local's registers, one per scalar leaf, two for a 128-bit one
#[derive(Clone, Debug)]
enum Vars {
    Leaf(Reg),
    Wide(Wide),
    Node(Vec<Vars>),
    Unit,
}

impl Vars {
    /// The registers of a value, taken as a local's own: only for a value nothing writes again
    fn of(v: &Val) -> Vars {
        match v {
            Val::S(r) => Vars::Leaf(*r),
            Val::W(w) => Vars::Wide(*w),
            Val::Agg(p) => Vars::Node(p.iter().map(Vars::of).collect()),
            Val::Unit => Vars::Unit,
        }
    }
}

/// A place in memory: base, a byte offset known only at run time, and a constant one
#[derive(Clone, Debug)]
struct Mem {
    base: Sym,
    sp: Space,
    dynoff: Option<Reg>,
    off: u64,
}

impl Mem {
    fn at(&self, off: u64) -> Mem {
        Mem {
            off: self.off + off,
            ..self.clone()
        }
    }
}

/// Where a local or a place is
#[derive(Clone, Debug)]
enum Loc {
    Vars(Vars),
    Mem(Mem),
}

/// What a place-like expression reads
#[derive(Clone, Debug)]
enum Src2<'m> {
    Loc(Loc),
    /// Part of a constant, `off` bytes into it
    Const {
        c: &'m Const,
        val: &'m ConstVal,
        off: u64,
    },
    /// A value already computed
    Val(Val),
}

/// One function being translated, the entry or one inlined into it
struct Frame<'m> {
    f: &'m Func,
    mem: Vec<bool>,
    locals: Vec<Option<Loc>>,
    /// Per local, whether it names a place behind a shared reference, which nothing may write
    shared: Vec<bool>,
    labels: HashMap<u32, (u32, Option<Loc>)>,
    /// (continue, break) of each enclosing loop
    loops: Vec<(u32, u32)>,
    ret: u32,
    ret_loc: Option<Loc>,
}

/// Translates `f` into `b`, with its parameters bound to `args` (a
/// reference parameter reads the value's registers, which the caller must not change while
/// it runs) and, for a function that takes the sink, `sink`; gives its return value
pub(crate) fn translate<'m>(
    cx: &ModuleCx<'m>,
    data: &mut DataSet,
    b: &mut Body,
    f: &'m Func,
    args: Vec<Val>,
    sink: Option<&dyn Sink>,
) -> R<Val> {
    translate_out(cx, data, b, f, args, sink).map(|(v, _)| v)
}

/// [`translate`], also giving the value each `&mut` parameter holds when `f` returns, in
/// the parameters' order: what a caller reads back from `build(s, &mut t, k, &mut it)`
pub(crate) fn translate_out<'m>(
    cx: &ModuleCx<'m>,
    data: &mut DataSet,
    b: &mut Body,
    f: &'m Func,
    args: Vec<Val>,
    sink: Option<&dyn Sink>,
) -> R<(Val, Vec<Val>)> {
    let mut t = Tr {
        cx,
        data,
        b,
        frames: Vec::new(),
        sink,
    };
    t.entry(f, args).map_err(|e| format!("{}: {e}", f.name))
}

struct Tr<'a, 'm> {
    cx: &'a ModuleCx<'m>,
    data: &'a mut DataSet,
    b: &'a mut Body,
    frames: Vec<Frame<'m>>,
    sink: Option<&'a dyn Sink>,
}

impl<'m> Tr<'_, 'm> {
    fn entry(&mut self, f: &'m Func, args: Vec<Val>) -> R<(Val, Vec<Val>)> {
        if args.len() != f.params.len() {
            return Err(format!(
                "{} arguments for {} parameters",
                args.len(),
                f.params.len()
            ));
        }
        if f.sink && self.sink.is_none() {
            return Err("a function that takes the sink, called without one".into());
        }
        let ret = self.b.label();
        let ret_loc = self.declare_ret(&f.ret)?;
        self.push_frame(f, ret, ret_loc.clone())?;
        let mut outs = Vec::new();
        for (p, v) in f.params.iter().zip(args) {
            let i = p.local.0 as usize;
            let ty = &f.locals[i].ty;
            let loc = match p.pass {
                Pass::Ref if !self.frame().mem[i] && leaf_count(ty) <= VARS_LIMIT => {
                    Loc::Vars(Vars::of(&v))
                }
                _ => {
                    let loc = self.new_local(p.local, ty)?;
                    self.write(&loc, ty, v)?;
                    loc
                }
            };
            if p.pass == Pass::RefMut {
                outs.push((loc.clone(), ty));
            }
            self.frame_mut().locals[i] = Some(loc);
        }
        self.block(&f.body)?;
        self.fall_off(f);
        self.frames.pop();
        self.b.place(ret);
        let v = match &ret_loc {
            Some(v) => self.read(v, &f.ret)?,
            None => Val::Unit,
        };
        // every return path joins here, so the places hold what the function left in them
        let outs = outs
            .into_iter()
            .map(|(loc, ty)| self.read(&loc, ty))
            .collect::<R<_>>()?;
        Ok((v, outs))
    }

    fn push_frame(&mut self, f: &'m Func, ret: u32, ret_loc: Option<Loc>) -> R<()> {
        let mem = self
            .cx
            .mem
            .get(f.name.as_str())
            .ok_or_else(|| format!("{}: not analyzed", f.name))?
            .clone();
        let shared = f
            .locals
            .iter()
            .enumerate()
            .map(|(k, _)| {
                f.params
                    .iter()
                    .any(|p| p.local.0 as usize == k && p.pass == Pass::Ref)
            })
            .collect();
        self.frames.push(Frame {
            f,
            mem,
            locals: vec![None; f.locals.len()],
            shared,
            labels: HashMap::new(),
            loops: Vec::new(),
            ret,
            ret_loc,
        });
        Ok(())
    }

    /// The end of a function's body: a unit function returns, any other cannot get there
    fn fall_off(&mut self, f: &Func) {
        if f.ret == Ty::Unit {
            let ret = self.frame().ret;
            self.b.goto(ret);
        } else {
            self.b.push(Inst::Trap);
        }
    }

    fn frame(&self) -> &Frame<'m> {
        self.frames.last().expect("a frame")
    }

    fn frame_mut(&mut self) -> &mut Frame<'m> {
        self.frames.last_mut().expect("a frame")
    }

    fn is_shared(&self, p: &Place) -> bool {
        self.frame().shared[p.root().0 as usize]
    }

    /// Refuses a write to `p`, or a mutable borrow of it, when it lies behind a shared
    /// reference: the caller's state is `&` and must come back unchanged
    fn writable(&self, p: &Place) -> R<()> {
        if self.is_shared(p) {
            let l = p.root();
            let name = &self.frame().f.locals[l.0 as usize].name;
            return Err(format!("a write through the shared reference {name}"));
        }
        Ok(())
    }

    fn declare_ret(&mut self, t: &Ty) -> R<Option<Loc>> {
        Ok(match t {
            Ty::Unit => None,
            t => Some(self.storage(t, false)?),
        })
    }

    // ---- storage

    fn declare(&mut self, t: &Ty) -> R<Vars> {
        Ok(match t {
            Ty::Int(i) if is_wide(*i) => Vars::Wide(wide::var(self.b)),
            Ty::Bool | Ty::Int(_) => {
                let c = scalar_class(t).ok_or_else(|| format!("a local of type {t:?}"))?;
                Vars::Leaf(self.b.reg(c))
            }
            Ty::Unit => Vars::Unit,
            Ty::Array(e, n) => Vars::Node((0..*n).map(|_| self.declare(e)).collect::<R<_>>()?),
            Ty::Tuple(ts) => Vars::Node(ts.iter().map(|t| self.declare(t)).collect::<R<_>>()?),
        })
    }

    fn buffer(&mut self, t: &Ty) -> R<Mem> {
        let (size, align) = size_align(t)?;
        Ok(Mem {
            base: self.b.local(size, align.max(8)),
            sp: Space::Local,
            dynoff: None,
            off: 0,
        })
    }

    // block results and join values have the same register limit as named locals
    fn storage(&mut self, t: &Ty, indexed: bool) -> R<Loc> {
        let leaves = leaf_count(t);
        Ok(
            if leaves > VARS_LIMIT || (indexed && !is_scalar(t) && leaves > 0) {
                Loc::Mem(self.buffer(t)?)
            } else {
                Loc::Vars(self.declare(t)?)
            },
        )
    }

    /// The storage of local `l` of the current frame, made on its first declaration
    fn new_local(&mut self, l: Local, t: &Ty) -> R<Loc> {
        let i = l.0 as usize;
        if let Some(loc) = self.frame().locals.get(i).ok_or("an undeclared local")? {
            return Ok(loc.clone());
        }
        let loc = self.storage(t, self.frame().mem[i])?;
        self.frame_mut().locals[i] = Some(loc.clone());
        Ok(loc)
    }

    fn local(&self, l: Local) -> R<Loc> {
        let f = self.frame();
        f.locals
            .get(l.0 as usize)
            .cloned()
            .flatten()
            .ok_or_else(|| format!("local {} used before its declaration", self.local_name(l)))
    }

    fn local_name(&self, l: Local) -> String {
        self.frame()
            .f
            .locals
            .get(l.0 as usize)
            .map_or_else(|| format!("#{}", l.0), |d| d.name.clone())
    }

    fn local_ty(&self, l: Local) -> R<&'m Ty> {
        let f: &'m Func = self.frame().f;
        f.locals
            .get(l.0 as usize)
            .map(|d| &d.ty)
            .ok_or_else(|| format!("unknown local {}", l.0))
    }

    /// The value in `v`, copied into fresh registers so a later write to the local leaves it
    fn read_vars(&mut self, v: &Vars) -> Val {
        match v {
            Vars::Leaf(x) => Val::S(self.b.copy(*x)),
            Vars::Wide(w) => Val::W(wide::copy(self.b, *w)),
            Vars::Node(ch) => Val::Agg(ch.iter().map(|c| self.read_vars(c)).collect()),
            Vars::Unit => Val::Unit,
        }
    }

    fn write_vars(&mut self, v: &Vars, val: Val) -> R<()> {
        match (v, val) {
            (Vars::Leaf(x), Val::S(s)) => {
                if x.class != s.class {
                    return Err("a value of another register class".into());
                }
                self.b.push(Inst::Mov {
                    d: *x,
                    a: Src::Reg(s),
                });
                Ok(())
            }
            (Vars::Wide(d), Val::W(x)) => {
                wide::mov(self.b, *d, x);
                Ok(())
            }
            (Vars::Node(ch), Val::Agg(parts)) if ch.len() == parts.len() => {
                for (c, p) in ch.iter().zip(parts) {
                    self.write_vars(c, p)?;
                }
                Ok(())
            }
            (Vars::Unit, _) => Ok(()),
            _ => Err("a value that does not fit its place".into()),
        }
    }

    fn read(&mut self, loc: &Loc, t: &Ty) -> R<Val> {
        match loc {
            Loc::Vars(v) => Ok(self.read_vars(v)),
            Loc::Mem(m) => self.load(m, t),
        }
    }

    fn write(&mut self, loc: &Loc, t: &Ty, v: Val) -> R<()> {
        match loc {
            Loc::Vars(vars) => self.write_vars(vars, v),
            Loc::Mem(m) => self.store(m, t, v),
        }
    }

    /// The register holding `m`'s address, less its constant offset
    fn addr(&mut self, m: &Mem) -> Reg {
        let p = self.b.addr(m.base.clone());
        match m.dynoff {
            Some(d) => self.b.op2(Op2::Add, It::U64, p, d),
            None => p,
        }
    }

    fn load(&mut self, m: &Mem, t: &Ty) -> R<Val> {
        Ok(match t {
            Ty::Int(i) if is_wide(*i) => {
                let a = self.addr(m);
                let lo = self.b.ld(m.sp, Mt::U64, a, m.off as i64);
                let hi = self.b.ld(m.sp, Mt::U64, a, m.off as i64 + 8);
                Val::W(Wide { lo, hi })
            }
            Ty::Bool | Ty::Int(_) => {
                let a = self.addr(m);
                let mt = mem_type(t)?;
                let v = self.b.ld(m.sp, mt, a, m.off as i64);
                Val::S(if *t == Ty::Bool {
                    self.b.setp(Cmp::Ne, It::U32, v, 0)
                } else {
                    v
                })
            }
            Ty::Unit => Val::Unit,
            Ty::Array(e, n) => {
                let (stride, _) = size_align(e)?;
                let mut parts = Vec::new();
                for k in 0..*n {
                    parts.push(self.load(&m.at(stride * k), e)?);
                }
                Val::Agg(parts)
            }
            Ty::Tuple(ts) => {
                let mut parts = Vec::new();
                for (j, t) in ts.iter().enumerate() {
                    parts.push(self.load(&m.at(field_offset(ts, j)?), t)?);
                }
                Val::Agg(parts)
            }
        })
    }

    fn store(&mut self, m: &Mem, t: &Ty, v: Val) -> R<()> {
        match (t, v) {
            (Ty::Int(i), Val::W(x)) if is_wide(*i) => {
                let a = self.addr(m);
                for (k, h) in [x.lo, x.hi].into_iter().enumerate() {
                    self.b.push(Inst::St {
                        sp: m.sp,
                        mt: Mt::U64,
                        a,
                        off: m.off as i64 + 8 * k as i64,
                        v: Src::Reg(h),
                    });
                }
                Ok(())
            }
            (Ty::Bool | Ty::Int(_), Val::S(x)) => {
                let a = self.addr(m);
                let mt = mem_type(t)?;
                let x = if *t == Ty::Bool {
                    self.b.selp(It::U32, 1, 0, x)
                } else {
                    x
                };
                self.b.push(Inst::St {
                    sp: m.sp,
                    mt,
                    a,
                    off: m.off as i64,
                    v: Src::Reg(x),
                });
                Ok(())
            }
            (Ty::Unit, _) => Ok(()),
            (Ty::Array(e, n), Val::Agg(parts)) if parts.len() as u64 == *n => {
                let (stride, _) = size_align(e)?;
                for (k, p) in parts.into_iter().enumerate() {
                    self.store(&m.at(stride * k as u64), e, p)?;
                }
                Ok(())
            }
            (Ty::Tuple(ts), Val::Agg(parts)) if parts.len() == ts.len() => {
                for (j, (t, p)) in ts.iter().zip(parts).enumerate() {
                    self.store(&m.at(field_offset(ts, j)?), t, p)?;
                }
                Ok(())
            }
            _ => Err(format!("a value that is not a {t:?}")),
        }
    }

    // ---- constants

    fn int_const(&mut self, i: Int, v: i128) -> R<Val> {
        if is_wide(i) {
            return Ok(Val::W(wide::imm(self.b, v as u128)));
        }
        let c = scalar_class(&Ty::Int(i)).ok_or_else(|| format!("a {}-bit integer", i.bits()))?;
        Ok(Val::S(self.b.imm(c, reg_bits(i, v))))
    }

    fn bool_const(&mut self, b: bool) -> Reg {
        self.b.imm(Class::Pred, u64::from(b))
    }

    fn const_val(&mut self, v: &ConstVal, t: &Ty) -> R<Val> {
        Ok(match (v, t) {
            (ConstVal::Int(x), Ty::Int(i)) => self.int_const(*i, *x)?,
            (ConstVal::Bool(b), Ty::Bool) => Val::S(self.bool_const(*b)),
            (ConstVal::Array(vs), Ty::Array(e, n)) if vs.len() as u64 == *n => {
                Val::Agg(vs.iter().map(|v| self.const_val(v, e)).collect::<R<_>>()?)
            }
            (ConstVal::Tuple(vs), Ty::Tuple(ts)) if vs.len() == ts.len() => Val::Agg(
                vs.iter()
                    .zip(ts)
                    .map(|(v, t)| self.const_val(v, t))
                    .collect::<R<_>>()?,
            ),
            _ => return Err(format!("a constant value that is not a {t:?}")),
        })
    }

    // ---- statements

    fn block(&mut self, b: &'m LBlock) -> R<()> {
        for s in &b.stmts {
            if !self.b.live() {
                break;
            }
            self.stmt(s)?;
        }
        Ok(())
    }

    /// Evaluate the right operand before computing the destination, including its indices
    fn assign(&mut self, init: &'m Expr, dest: impl FnOnce(&mut Self) -> R<Loc>) -> R<()> {
        let mut elem = init;
        let mut count = 1u64;
        if leaf_count(&init.ty) > VARS_LIMIT {
            // consecutive fills have contiguous elements, even across nested arrays
            while let ExprKind::Fill(x) = &elem.kind {
                let (_, n) = elem.ty.array().ok_or("a fill of a non-array")?;
                count = count.checked_mul(n).ok_or("oversized array fill")?;
                elem = x;
            }
        }
        let value = self.eval(elem)?;
        if !self.b.live() {
            return Ok(());
        }
        let loc = dest(self)?;
        if !self.b.live() {
            return Ok(());
        }
        if count == 1 {
            return self.write(&loc, &elem.ty, value);
        }
        let Loc::Mem(m) = loc else {
            return Err("an oversized array requires local storage".into());
        };
        let (stride, _) = size_align(&elem.ty)?;
        let i = self.b.imm(Class::B64, 0);
        let top = self.b.label();
        self.b.place(top);
        let dst = self.offset(m, i, stride);
        self.store(&dst, &elem.ty, value)?;
        let next = self.b.op2(Op2::Add, It::U64, i, 1);
        self.b.push(Inst::Mov {
            d: i,
            a: next.into(),
        });
        let more = self.b.setp(Cmp::Lt, It::U64, i, count);
        self.b.branch(more, true, top);
        Ok(())
    }

    fn stmt(&mut self, s: &'m Stmt) -> R<()> {
        match s {
            Stmt::Let { local, init } => {
                let t = self.local_ty(*local)?;
                if t != &init.ty {
                    return Err("a local initialized with a different type".into());
                }
                self.assign(init, |tr| tr.new_local(*local, t))?;
            }
            Stmt::LetRef {
                local,
                place,
                mutable,
            } => {
                if *mutable {
                    self.writable(place)?;
                }
                let shared = !*mutable || self.is_shared(place);
                let (loc, _) = self.place(place)?;
                let fr = self.frame_mut();
                let slot = fr
                    .locals
                    .get_mut(local.0 as usize)
                    .ok_or("an undeclared reference local")?;
                *slot = Some(loc);
                fr.shared[local.0 as usize] = shared;
            }
            Stmt::Assign { place, value } => {
                self.writable(place)?;
                self.assign(value, |tr| {
                    let (loc, ty) = tr.place(place)?;
                    if ty != value.ty {
                        return Err("a value assigned to a place of a different type".into());
                    }
                    Ok(loc)
                })?;
            }
            Stmt::Expr(e) => {
                self.eval(e)?;
            }
            Stmt::If { cond, then, els } => {
                let c = self.eval_scalar(cond)?;
                let merge = self.b.label();
                let other = if els.is_some() { self.b.label() } else { merge };
                self.b.branch(c, false, other);
                self.block(then)?;
                self.b.goto(merge);
                if let Some(els) = els {
                    self.b.place(other);
                    self.block(els)?;
                    self.b.goto(merge);
                }
                self.b.place(merge);
            }
            Stmt::While { cond, body } => {
                let (header, exit) = (self.b.label(), self.b.label());
                self.b.place(header);
                let c = self.eval_scalar(cond)?;
                self.b.branch(c, false, exit);
                self.frame_mut().loops.push((header, exit));
                let r = self.block(body);
                self.frame_mut().loops.pop();
                r?;
                self.b.goto(header);
                self.b.place(exit);
            }
            Stmt::Loop { body } => {
                let (header, exit) = (self.b.label(), self.b.label());
                self.b.place(header);
                self.frame_mut().loops.push((header, exit));
                let r = self.block(body);
                self.frame_mut().loops.pop();
                r?;
                self.b.goto(header);
                self.b.place(exit);
            }
            Stmt::Break => {
                let (_, exit) = *self.frame().loops.last().ok_or("break outside a loop")?;
                self.b.goto(exit);
            }
            Stmt::Continue => {
                let (header, _) = *self.frame().loops.last().ok_or("continue outside a loop")?;
                self.b.goto(header);
            }
            Stmt::Return(v) => {
                if let Some(v) = v {
                    let val = self.eval(v)?;
                    let vars = self
                        .frame()
                        .ret_loc
                        .clone()
                        .ok_or("a value returned from a unit function")?;
                    self.write(&vars, &v.ty, val)?;
                }
                let ret = self.frame().ret;
                self.b.goto(ret);
            }
            Stmt::Labeled { label, body } => {
                let exit = self.b.label();
                self.frame_mut().labels.insert(label.0, (exit, None));
                let r = self.block(body);
                self.frame_mut().labels.remove(&label.0);
                r?;
                self.b.place(exit);
            }
            Stmt::Exit { label, value } => {
                let (l, vars) = self
                    .frame()
                    .labels
                    .get(&label.0)
                    .cloned()
                    .ok_or_else(|| format!("an exit to label {} outside it", label.0))?;
                match (value, vars) {
                    (Some(v), Some(vars)) => {
                        let val = self.eval(v)?;
                        self.write(&vars, &v.ty, val)?;
                    }
                    (None, None) => {}
                    // a statement block's exit with a unit value
                    (Some(v), None) => {
                        self.eval(v)?;
                    }
                    (None, Some(_)) => return Err("an exit without the block's value".into()),
                }
                self.b.goto(l);
            }
            Stmt::Block(b) => self.block(b)?,
            Stmt::Switch { scrutinee, arms } => self.switch(scrutinee, arms)?,
        }
        Ok(())
    }

    fn switch(&mut self, scrutinee: &'m Expr, arms: &'m [Arm]) -> R<()> {
        let it = scrutinee.ty.int().ok_or("a switch on a non-integer")?;
        if is_wide(it) {
            return self.switch_wide(scrutinee, arms);
        }
        let v = self.eval_scalar(scrutinee)?;
        let merge = self.b.label();
        let mut seen = HashSet::new();
        let mut keys: Vec<(u64, u32)> = Vec::new();
        let mut default = None;
        let mut labels = Vec::new();
        for arm in arms {
            let l = self.b.label();
            for &c in &arm.cases {
                if !it.holds(c) {
                    return Err(format!("switch case {c} is not a {it:?}"));
                }
                let key = reg_bits(it, c);
                // a value an earlier arm takes never reaches this one, as in Rust
                if seen.insert(key) {
                    keys.push((key, l));
                }
            }
            if arm.default && default.is_none() {
                default = Some(l);
            }
            labels.push(l);
        }
        let trap = self.b.label();
        let default = default.unwrap_or(trap);
        self.dispatch(it, v, &keys, default);
        for (arm, &l) in arms.iter().zip(&labels) {
            self.b.place(l);
            self.block(&arm.body)?;
            self.b.goto(merge);
        }
        self.b.place(trap);
        self.b.push(Inst::Trap);
        self.b.place(merge);
        Ok(())
    }

    /// A switch on a 128-bit value: a compare for each case, in the arms' order
    fn switch_wide(&mut self, scrutinee: &'m Expr, arms: &'m [Arm]) -> R<()> {
        let v = self.eval(scrutinee)?.w()?;
        let merge = self.b.label();
        let mut seen = HashSet::new();
        let mut default = None;
        let mut labels = Vec::new();
        for arm in arms {
            let l = self.b.label();
            for &c in &arm.cases {
                // a value an earlier arm takes never reaches this one, as in Rust
                if seen.insert(c as u128) {
                    let k = wide::imm(self.b, c as u128);
                    let hit = wide::cmp(self.b, Cmp::Eq, false, v, k);
                    self.b.branch(hit, true, l);
                }
            }
            if arm.default && default.is_none() {
                default = Some(l);
            }
            labels.push(l);
        }
        let trap = self.b.label();
        self.b.goto(default.unwrap_or(trap));
        for (arm, &l) in arms.iter().zip(&labels) {
            self.b.place(l);
            self.block(&arm.body)?;
            self.b.goto(merge);
        }
        self.b.place(trap);
        self.b.push(Inst::Trap);
        self.b.place(merge);
        Ok(())
    }

    /// Branches on `v` to the label of its key, else to `default`: through a jump table when
    /// the keys are dense from zero, else a compare for each
    fn dispatch(&mut self, i: Int, v: Reg, keys: &[(u64, u32)], default: u32) {
        let wide = i.bits() == 64;
        let ut = It::of(wide, false);
        let n = keys
            .iter()
            .map(|&(k, _)| k)
            .max()
            .map_or(0, |m| m.saturating_add(1));
        if keys.len() >= 4 && n <= 4096 && n <= 4 * keys.len() as u64 {
            let mut ls = vec![default; n as usize];
            for &(k, l) in keys {
                ls[k as usize] = l;
            }
            // a negative value reads as a large unsigned one, out of the table
            let out = self.b.setp(Cmp::Ge, ut, v, n);
            self.b.branch(out, true, default);
            let idx = if wide {
                self.b.cvt(It::U32, It::U64, v)
            } else {
                v
            };
            let table = self.b.label();
            self.b.push(Inst::BrxIdx { i: idx, ls, table });
            return;
        }
        for &(k, l) in keys {
            let hit = self.b.setp(Cmp::Eq, ut, v, k);
            self.b.branch(hit, true, l);
        }
        self.b.goto(default);
    }

    // ---- places

    /// Where `p` is and its type, for a write or a reference
    fn place(&mut self, p: &'m Place) -> R<(Loc, Ty)> {
        match p {
            Place::Local(l) => Ok((self.local(*l)?, self.local_ty(*l)?.clone())),
            Place::Index(b, i) => {
                let (loc, t) = self.place(b)?;
                let (et, n) = t.array().ok_or("an index into a non-array")?;
                let et = et.clone();
                match self.index_src(Src2::Loc(loc), &et, n, i, true)? {
                    Src2::Loc(l) => Ok((l, et)),
                    _ => Err("an indexed place that is not a place".into()),
                }
            }
            Place::Field(b, j) => {
                let (loc, t) = self.place(b)?;
                let Ty::Tuple(ts) = &t else {
                    return Err("a field of a non-tuple".into());
                };
                let ft = ts.get(*j as usize).ok_or("a field out of range")?.clone();
                match self.field_src(Src2::Loc(loc), ts, *j as usize)? {
                    Src2::Loc(l) => Ok((l, ft)),
                    _ => Err("a field place that is not a place".into()),
                }
            }
        }
    }

    /// An index expression as a 64-bit index, trapping when out of `n`, as Rust panics
    fn index_value(&mut self, i: &'m Expr, n: u64) -> R<Reg> {
        let it = i.ty.int().ok_or("an index that is not an integer")?;
        if is_wide(it) {
            // past 64 bits, or negative, is out of range of any array
            let v = self.eval(i)?.w()?;
            let high = self.b.setp(Cmp::Ne, It::U64, v.hi, 0u64);
            self.b.push(Inst::TrapIf { p: high });
            let oob = self.b.setp(Cmp::Ge, It::U64, v.lo, n);
            self.b.push(Inst::TrapIf { p: oob });
            return Ok(v.lo);
        }
        let v = self.eval_scalar(i)?;
        let v = match (it.bits(), it.signed()) {
            (64, _) => v,
            (_, true) => self.b.cvt(It::S64, It::S32, v),
            (_, false) => self.b.cvt(It::U64, It::U32, v),
        };
        let oob = self.b.setp(Cmp::Ge, It::U64, v, n);
        self.b.push(Inst::TrapIf { p: oob });
        Ok(v)
    }

    /// Element `i` of the array `s` (of `n` elements of type `et`); `write` when the result
    /// must stay a place
    fn index_src(&mut self, s: Src2<'m>, et: &Ty, n: u64, i: &'m Expr, write: bool) -> R<Src2<'m>> {
        let (stride, _) = size_align(et)?;
        if let ExprKind::Int(c) = i.kind {
            let k = match u64::try_from(c).ok().filter(|&k| k < n) {
                Some(k) => k,
                // Rust panics here whenever this runs, which may be never, so the code traps
                // and what follows the trap, built on element 0, is dead
                None if n > 0 => {
                    self.b.push(Inst::Trap);
                    0
                }
                None => return Err(format!("index {c} into an empty array")),
            };
            return Ok(match s {
                Src2::Loc(Loc::Vars(Vars::Node(ch))) => {
                    Src2::Loc(Loc::Vars(ch[k as usize].clone()))
                }
                Src2::Loc(Loc::Mem(m)) => Src2::Loc(Loc::Mem(m.at(stride * k))),
                Src2::Const {
                    c,
                    val: ConstVal::Array(vs),
                    off,
                } => Src2::Const {
                    c,
                    val: &vs[k as usize],
                    off: off + stride * k,
                },
                Src2::Val(Val::Agg(parts)) => Src2::Val(parts[k as usize].clone()),
                _ => return Err("an index into a non-array".into()),
            });
        }
        let idx = self.index_value(i, n)?;
        let arr = Ty::Array(Box::new(et.clone()), n);
        let small = leaf_count(&arr) <= PICK_LIMIT;
        Ok(match s {
            Src2::Loc(Loc::Mem(m)) => Src2::Loc(Loc::Mem(self.offset(m, idx, stride))),
            Src2::Const { c, off, .. } => {
                let k = self.data.of(c)?;
                let m = Mem {
                    base: Sym::Data(k),
                    sp: Space::GlobalNc,
                    dynoff: None,
                    off,
                };
                Src2::Loc(Loc::Mem(self.offset(m, idx, stride)))
            }
            Src2::Loc(Loc::Vars(_)) if write => {
                return Err(
                    "an index not known at compile time into a local kept in registers".into(),
                );
            }
            Src2::Loc(Loc::Vars(v)) => {
                let val = self.read_vars(&v);
                self.pick_or_spill(val, &arr, idx, stride, small)?
            }
            Src2::Val(val) => self.pick_or_spill(val, &arr, idx, stride, small)?,
        })
    }

    fn offset(&mut self, m: Mem, idx: Reg, stride: u64) -> Mem {
        let d = self.b.op2(Op2::Mul, It::U64, idx, stride);
        let dynoff = match m.dynoff {
            Some(o) => self.b.op2(Op2::Add, It::U64, o, d),
            None => d,
        };
        Mem {
            dynoff: Some(dynoff),
            ..m
        }
    }

    /// Element `idx` of the array value `val`: picked with selects when small, else read back
    /// from a local copy
    fn pick_or_spill(
        &mut self,
        val: Val,
        arr: &Ty,
        idx: Reg,
        stride: u64,
        small: bool,
    ) -> R<Src2<'m>> {
        let parts = val.parts()?.to_vec();
        if small {
            let mut res = parts
                .last()
                .cloned()
                .ok_or("an index into an empty array")?;
            for k in (0..parts.len() - 1).rev() {
                let hit = self.b.setp(Cmp::Eq, It::U64, idx, k as u64);
                res = self.select_val(hit, &parts[k], &res)?;
            }
            return Ok(Src2::Val(res));
        }
        let m = self.buffer(arr)?;
        self.store(&m, arr, val)?;
        Ok(Src2::Loc(Loc::Mem(self.offset(m, idx, stride))))
    }

    fn field_src(&mut self, s: Src2<'m>, ts: &[Ty], j: usize) -> R<Src2<'m>> {
        if j >= ts.len() {
            return Err("a field out of range".into());
        }
        Ok(match s {
            Src2::Loc(Loc::Vars(Vars::Node(ch))) => Src2::Loc(Loc::Vars(ch[j].clone())),
            Src2::Loc(Loc::Mem(m)) => Src2::Loc(Loc::Mem(m.at(field_offset(ts, j)?))),
            Src2::Const {
                c,
                val: ConstVal::Tuple(vs),
                off,
            } => Src2::Const {
                c,
                val: &vs[j],
                off: off + field_offset(ts, j)?,
            },
            Src2::Val(Val::Agg(parts)) => Src2::Val(parts[j].clone()),
            _ => return Err("a field of a non-tuple".into()),
        })
    }

    /// What a place-like expression (a local, a constant, or an index or field of one)
    /// reads, or `None` for any other expression
    fn expr_src(&mut self, e: &'m Expr) -> R<Option<Src2<'m>>> {
        Ok(match &e.kind {
            ExprKind::Local(l) => Some(Src2::Loc(self.local(*l)?)),
            ExprKind::Const(n) => {
                let c: &'m Const = self
                    .cx
                    .consts
                    .get(n.as_str())
                    .copied()
                    .ok_or_else(|| format!("unknown constant {n}"))?;
                Some(Src2::Const {
                    c,
                    val: &c.value,
                    off: 0,
                })
            }
            ExprKind::Index(a, i) => {
                let Some(s) = self.expr_src(a)? else {
                    return Ok(None);
                };
                let (et, n) = a.ty.array().ok_or("an index into a non-array")?;
                Some(self.index_src(s, et, n, i, false)?)
            }
            ExprKind::Field(b, j) => {
                let Some(s) = self.expr_src(b)? else {
                    return Ok(None);
                };
                let Ty::Tuple(ts) = &b.ty else {
                    return Err("a field of a non-tuple".into());
                };
                Some(self.field_src(s, ts, *j as usize)?)
            }
            _ => None,
        })
    }

    fn read_src(&mut self, s: Src2<'m>, t: &Ty) -> R<Val> {
        match s {
            Src2::Loc(l) => self.read(&l, t),
            Src2::Const { val, .. } => self.const_val(val, t),
            Src2::Val(v) => Ok(v),
        }
    }

    // ---- expressions

    fn eval_scalar(&mut self, e: &'m Expr) -> R<Reg> {
        self.eval(e)?.s()
    }

    fn eval(&mut self, e: &'m Expr) -> R<Val> {
        match &e.kind {
            ExprKind::Int(v) => {
                let i = e.ty.int().ok_or("an integer literal of no integer type")?;
                self.int_const(i, *v)
            }
            ExprKind::Bool(b) => Ok(Val::S(self.bool_const(*b))),
            ExprKind::Local(_) | ExprKind::Const(_) | ExprKind::Index(..) | ExprKind::Field(..) => {
                if let Some(s) = self.expr_src(e)? {
                    return self.read_src(s, &e.ty);
                }
                match &e.kind {
                    ExprKind::Index(a, i) => {
                        let v = self.eval(a)?;
                        let (et, n) = a.ty.array().ok_or("an index into a non-array")?;
                        let s = self.index_src(Src2::Val(v), et, n, i, false)?;
                        self.read_src(s, &e.ty)
                    }
                    ExprKind::Field(b, j) => {
                        let v = self.eval(b)?;
                        Ok(v.parts()?
                            .get(*j as usize)
                            .ok_or("a field out of range")?
                            .clone())
                    }
                    _ => unreachable!("locals and constants are places"),
                }
            }
            ExprKind::Unary(op, x) => {
                let v = self.eval(x)?;
                if let Val::W(w) = v {
                    return Ok(Val::W(match op {
                        UnOp::BitNot => wide::not(self.b, w),
                        UnOp::Neg => wide::neg(self.b, w),
                        UnOp::Not => return Err("a logical not of an integer".into()),
                    }));
                }
                let v = v.s()?;
                Ok(Val::S(match op {
                    UnOp::Not => self.b.pnot(v),
                    UnOp::BitNot => {
                        let i = e.ty.int().ok_or("a bitwise not of a non-integer")?;
                        let r = self.b.op1(Op1::Not, it(i), v);
                        self.normalize(i, r)
                    }
                    UnOp::Neg => {
                        let i = e.ty.int().ok_or("a negation of a non-integer")?;
                        let r = self.b.op1(Op1::Neg, it(i), v);
                        self.normalize(i, r)
                    }
                }))
            }
            ExprKind::Binary(op, l, r) => self.binary(*op, l, r, e),
            ExprKind::Intrinsic(k, args) => self.intrinsic(*k, args),
            ExprKind::Cast(x) => {
                let v = self.eval(x)?;
                if x.ty == e.ty {
                    return Ok(v);
                }
                let to = e.ty.int().ok_or_else(|| format!("a cast to {:?}", e.ty))?;
                self.cast_val(v, &x.ty, to)
            }
            ExprKind::Call { func, args, .. } => self.call(func, args),
            ExprKind::Sink(SinkCall::Trace(ev)) => self.trace_event(ev),
            // the JIT and the PTX kernels check every pruned successor
            ExprKind::Sink(SinkCall::ChecksPruned) => Ok(Val::S(self.bool_const(true))),
            ExprKind::Sink(s) => {
                self.sink_call(s)?;
                Ok(Val::Unit)
            }
            // TLC's registers and prints live on the host, which a kernel cannot reach
            ExprKind::Host(..) => Err("a call to TLC's runtime, which runs on the CPU only".into()),
            ExprKind::Arena(f, _) => Err(format!(
                "gm::{} calls the model's interned-value arena, which only the CPU keeps",
                f.name()
            )),
            ExprKind::Select(c, a, b) => {
                let cv = self.eval_scalar(c)?;
                if safe(a) && safe(b) {
                    let x = self.eval(a)?;
                    let y = self.eval(b)?;
                    return self.select_val(cv, &x, &y);
                }
                let vars = self.storage(&e.ty, false)?;
                let (no, merge) = (self.b.label(), self.b.label());
                self.b.branch(cv, false, no);
                let v = self.eval(a)?;
                self.write(&vars, &e.ty, v)?;
                self.b.goto(merge);
                self.b.place(no);
                let v = self.eval(b)?;
                self.write(&vars, &e.ty, v)?;
                self.b.place(merge);
                self.read(&vars, &e.ty)
            }
            ExprKind::Array(parts) | ExprKind::Tuple(parts) => Ok(if parts.is_empty() {
                Val::Unit
            } else {
                Val::Agg(parts.iter().map(|x| self.eval(x)).collect::<R<_>>()?)
            }),
            ExprKind::Fill(v) => {
                let (_, n) = e.ty.array().ok_or("a fill of a non-array")?;
                let x = self.eval(v)?;
                Ok(Val::Agg(vec![x; n as usize]))
            }
            ExprKind::Block { label, body } => {
                let vars = self.storage(&e.ty, false)?;
                let exit = self.b.label();
                self.frame_mut()
                    .labels
                    .insert(label.0, (exit, Some(vars.clone())));
                let r = self.block(body);
                self.frame_mut().labels.remove(&label.0);
                r?;
                // every path that does not diverge exits
                self.b.push(Inst::Trap);
                self.b.place(exit);
                self.read(&vars, &e.ty)
            }
        }
    }

    /// `r`, a result of type `i` computed in its 32-bit register, extended again from its
    /// width as the register's normal form has it
    fn normalize(&mut self, i: Int, r: Reg) -> Reg {
        match (i.bits(), i.signed()) {
            (32 | 64, _) => r,
            (bits, true) => {
                let d = self.b.reg(Class::B32);
                self.b.push(Inst::Bfe {
                    t: It::S32,
                    d,
                    a: r,
                    pos: 0,
                    len: bits,
                });
                d
            }
            (bits, false) => self.b.op2(Op2::And, It::U32, r, (1u64 << bits) - 1),
        }
    }

    /// `v` of type `from` converted to `to` as `as` converts, either side maybe 128 bits:
    /// a narrower value extends by its own signedness, a wider one keeps its low bits
    fn cast_val(&mut self, v: Val, from: &Ty, to: Int) -> R<Val> {
        let from_wide = matches!(from, Ty::Int(i) if is_wide(*i));
        Ok(match (from_wide, is_wide(to)) {
            (true, true) => v,
            (true, false) => Val::S(self.cast(v.w()?.lo, &Ty::Int(Int::U64), to)?),
            (false, true) => {
                let signed = matches!(from, Ty::Int(i) if i.signed());
                let via = if signed { Int::I64 } else { Int::U64 };
                let v64 = self.cast(v.s()?, from, via)?;
                Val::W(wide::extend(self.b, v64, signed))
            }
            (false, false) => Val::S(self.cast(v.s()?, from, to)?),
        })
    }

    /// `v` of type `from` converted to `to` as `as` converts, both at most 64 bits
    fn cast(&mut self, v: Reg, from: &Ty, to: Int) -> R<Reg> {
        let to_wide = to.bits() == 64;
        let from = match from {
            Ty::Bool => {
                return Ok(self.b.selp(It::of(to_wide, false), 1, 0, v));
            }
            Ty::Int(i) => *i,
            t => return Err(format!("a cast from {t:?}")),
        };
        Ok(match (from.bits() == 64, to_wide) {
            (true, true) => v,
            (false, true) => {
                // the 32-bit register already holds the value extended by its signedness
                let src = if from.signed() { It::S32 } else { It::U32 };
                let dst = if from.signed() { It::S64 } else { It::U64 };
                self.b.cvt(dst, src, v)
            }
            (true, false) => {
                let r = self.b.cvt(It::U32, It::U64, v);
                self.normalize(to, r)
            }
            (false, false) => self.normalize(to, v),
        })
    }

    fn select_val(&mut self, c: Reg, x: &Val, y: &Val) -> R<Val> {
        Ok(match (x, y) {
            (Val::S(a), Val::S(b)) => Val::S(self.select(c, *a, *b)?),
            (Val::W(a), Val::W(b)) => Val::W(wide::select(self.b, c, *a, *b)),
            (Val::Agg(xs), Val::Agg(ys)) if xs.len() == ys.len() => Val::Agg(
                xs.iter()
                    .zip(ys)
                    .map(|(a, b)| self.select_val(c, a, b))
                    .collect::<R<_>>()?,
            ),
            (Val::Unit, Val::Unit) => Val::Unit,
            _ => return Err("a select between values of different shapes".into()),
        })
    }

    fn select(&mut self, c: Reg, a: Reg, b: Reg) -> R<Reg> {
        if a.class != b.class {
            return Err("a select between registers of different classes".into());
        }
        Ok(match a.class {
            Class::Pred => {
                let ya = self.b.plogic(PLogic::And, c, a);
                let nc = self.b.pnot(c);
                let nb = self.b.plogic(PLogic::And, nc, b);
                self.b.plogic(PLogic::Or, ya, nb)
            }
            Class::B32 => self.b.selp(It::U32, a, b, c),
            Class::B64 => self.b.selp(It::U64, a, b, c),
        })
    }

    fn binary(&mut self, op: BinOp, l: &'m Expr, r: &'m Expr, e: &Expr) -> R<Val> {
        if matches!(op, BinOp::And | BinOp::Or) {
            return self.short_circuit(op == BinOp::And, l, r).map(Val::S);
        }
        if op.is_cmp() && !is_scalar(&l.ty) {
            let x = self.eval(l)?;
            let y = self.eval(r)?;
            return self.compare_agg(op, &l.ty, &x, &y).map(Val::S);
        }
        let x = self.eval(l)?;
        if matches!(op, BinOp::Shl | BinOp::Shr) {
            let i = e.ty.int().ok_or("a shift of a non-integer")?;
            let amount = self.shift_amount(i, r)?;
            return self.shift_val(op == BinOp::Shr, i, x, amount);
        }
        let y = self.eval(r)?;
        if op.is_cmp() {
            return self.compare_val(op, &l.ty, &x, &y).map(Val::S);
        }
        if let (Val::W(x), Val::W(y)) = (&x, &y) {
            let i = l.ty.int().ok_or("a 128-bit operation of a non-integer")?;
            return self.wide_binary(op, i, *x, *y).map(Val::W);
        }
        let (x, y) = (x.s()?, y.s()?);
        if l.ty == Ty::Bool {
            let p = match op {
                BinOp::BitAnd => PLogic::And,
                BinOp::BitOr => PLogic::Or,
                BinOp::BitXor => PLogic::Xor,
                _ => return Err(format!("{op:?} of bools")),
            };
            return Ok(Val::S(self.b.plogic(p, x, y)));
        }
        let i = l.ty.int().ok_or_else(|| format!("{op:?} of {:?}", l.ty))?;
        let t = it(i);
        Ok(Val::S(match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul => {
                let o = match op {
                    BinOp::Add => Op2::Add,
                    BinOp::Sub => Op2::Sub,
                    _ => Op2::Mul,
                };
                let r = self.b.op2(o, t, x, y);
                self.normalize(i, r)
            }
            BinOp::Div | BinOp::Rem => self.divide(i, op == BinOp::Rem, false, x, y),
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                // bitwise operations keep both normal forms: zero- and sign-extension alike
                let o = match op {
                    BinOp::BitAnd => Op2::And,
                    BinOp::BitOr => Op2::Or,
                    _ => Op2::Xor,
                };
                self.b.op2(o, t, x, y)
            }
            _ => return Err(format!("{op:?} of integers")),
        }))
    }

    /// `x op y` of 128-bit integers of type `i`
    fn wide_binary(&mut self, op: BinOp, i: Int, x: Wide, y: Wide) -> R<Wide> {
        let b = &mut *self.b;
        Ok(match op {
            BinOp::Add => wide::add(b, x, y),
            BinOp::Sub => wide::sub(b, x, y),
            BinOp::Mul => wide::mul(b, x, y),
            BinOp::Div | BinOp::Rem => {
                let helpers = &mut self.data.helpers;
                wide::divide(b, helpers, i.signed(), op == BinOp::Rem, false, x, y)
            }
            BinOp::BitAnd => wide::bitwise(b, Op2::And, x, y),
            BinOp::BitOr => wide::bitwise(b, Op2::Or, x, y),
            BinOp::BitXor => wide::bitwise(b, Op2::Xor, x, y),
            _ => return Err(format!("{op:?} of 128-bit integers")),
        })
    }

    /// The amount of a shift of a value of type `i`, masked to the width as Rust's release
    /// builds and wrapping_shl/shr do: an immediate when it is a literal
    fn shift_amount(&mut self, i: Int, n: &'m Expr) -> R<Src> {
        let mask = u64::from(i.bits() - 1);
        if let ExprKind::Int(a) = n.kind {
            return Ok(Src::Imm((a as u64) & mask));
        }
        // only the amount's low bits count, as for a 128-bit amount's low half
        let v = match self.eval(n)? {
            Val::W(w) => w.lo,
            v => v.s()?,
        };
        let v = match v.class {
            Class::B64 => self.b.cvt(It::U32, It::U64, v),
            Class::B32 => v,
            Class::Pred => return Err("a shift by a bool".into()),
        };
        Ok(Src::Reg(self.b.op2(Op2::And, It::U32, v, mask)))
    }

    /// `x << n` or `x >> n` of type `i`, the amount from [`Self::shift_amount`]
    fn shift_val(&mut self, right: bool, i: Int, x: Val, n: Src) -> R<Val> {
        if is_wide(i) {
            let x = x.w()?;
            return Ok(Val::W(if right {
                wide::shr(self.b, i.signed(), x, n)
            } else {
                wide::shl(self.b, x, n)
            }));
        }
        Ok(Val::S(self.shift(right, i, x.s()?, n)))
    }

    fn shift(&mut self, right: bool, i: Int, x: Reg, n: Src) -> Reg {
        if right {
            // the register's normal form extends by the type's signedness, as the shift does
            self.b.op2(Op2::Shr, it(i), x, n)
        } else {
            let r = self.b.op2(Op2::Shl, it(i), x, n);
            self.normalize(i, r)
        }
    }

    /// `x op y` of scalars of type `t`, 128-bit integers among them
    fn compare_val(&mut self, op: BinOp, t: &Ty, x: &Val, y: &Val) -> R<Reg> {
        match (x, y) {
            (Val::W(x), Val::W(y)) => {
                let i = t.int().ok_or_else(|| format!("a comparison of {t:?}"))?;
                Ok(wide::cmp(self.b, cmp(op), i.signed(), *x, *y))
            }
            _ => self.compare(op, t, x.s()?, y.s()?),
        }
    }

    /// `x op y` of scalars of type `t` that fit a register
    fn compare(&mut self, op: BinOp, t: &Ty, x: Reg, y: Reg) -> R<Reg> {
        if *t == Ty::Bool {
            // false < true, as Rust orders bools
            let b = &mut *self.b;
            return Ok(match op {
                BinOp::Eq => {
                    let d = b.plogic(PLogic::Xor, x, y);
                    b.pnot(d)
                }
                BinOp::Ne => b.plogic(PLogic::Xor, x, y),
                BinOp::Lt => {
                    let nx = b.pnot(x);
                    b.plogic(PLogic::And, nx, y)
                }
                BinOp::Gt => {
                    let ny = b.pnot(y);
                    b.plogic(PLogic::And, x, ny)
                }
                BinOp::Le => {
                    let nx = b.pnot(x);
                    b.plogic(PLogic::Or, nx, y)
                }
                _ => {
                    let ny = b.pnot(y);
                    b.plogic(PLogic::Or, x, ny)
                }
            });
        }
        let i = t.int().ok_or_else(|| format!("a comparison of {t:?}"))?;
        Ok(self.b.setp(cmp(op), it(i), x, y))
    }

    fn short_circuit(&mut self, and: bool, l: &'m Expr, r: &'m Expr) -> R<Reg> {
        let x = self.eval_scalar(l)?;
        if safe(r) {
            // nothing on the right can trap or act, so both sides are computed, branch free
            let y = self.eval_scalar(r)?;
            let op = if and { PLogic::And } else { PLogic::Or };
            return Ok(self.b.plogic(op, x, y));
        }
        let var = self.b.copy(x);
        let merge = self.b.label();
        // `and` skips the right side when the left is false, `or` when it is true
        self.b.branch(x, !and, merge);
        let y = self.eval_scalar(r)?;
        self.b.push(Inst::Mov {
            d: var,
            a: Src::Reg(y),
        });
        self.b.place(merge);
        Ok(self.b.copy(var))
    }

    /// `l op r` on aggregates of type `t`: equality leaf by leaf, order lexicographic, as
    /// Rust compares arrays and tuples
    fn compare_agg(&mut self, op: BinOp, t: &Ty, l: &Val, r: &Val) -> R<Reg> {
        let (mut xs, mut ys, mut tys) = (Vec::new(), Vec::new(), Vec::new());
        l.scalars(&mut xs);
        r.scalars(&mut ys);
        leaf_types(t, &mut tys);
        if xs.len() != ys.len() || xs.len() != tys.len() {
            return Err("a comparison of values of different shapes".into());
        }
        let eq = |me: &mut Self| -> R<Reg> {
            let mut acc = me.bool_const(true);
            for ((x, y), t) in xs.iter().zip(&ys).zip(&tys) {
                let e = me.compare_val(BinOp::Eq, t, x, y)?;
                acc = me.b.plogic(PLogic::And, acc, e);
            }
            Ok(acc)
        };
        // a < b: the first unequal leaf decides
        let lt = |me: &mut Self, a: &[Val], b: &[Val]| -> R<Reg> {
            let mut acc = me.bool_const(false);
            for k in (0..a.len()).rev() {
                let less = me.compare_val(BinOp::Lt, &tys[k], &a[k], &b[k])?;
                let same = me.compare_val(BinOp::Eq, &tys[k], &a[k], &b[k])?;
                acc = me.select(same, acc, less)?;
            }
            Ok(acc)
        };
        Ok(match op {
            BinOp::Eq => eq(self)?,
            BinOp::Ne => {
                let v = eq(self)?;
                self.b.pnot(v)
            }
            BinOp::Lt => lt(self, &xs, &ys)?,
            BinOp::Gt => lt(self, &ys, &xs)?,
            BinOp::Le => {
                let v = lt(self, &ys, &xs)?;
                self.b.pnot(v)
            }
            BinOp::Ge => {
                let v = lt(self, &xs, &ys)?;
                self.b.pnot(v)
            }
            _ => return Err(format!("{op:?} on aggregates")),
        })
    }

    /// Division or remainder, truncating or Euclidean; zero divisors and `MIN / -1` trap
    /// where Rust panics, for either
    fn divide(&mut self, i: Int, rem: bool, euclid: bool, x: Reg, y: Reg) -> Reg {
        let t = it(i);
        let zero = self.b.setp(Cmp::Eq, t, y, 0);
        self.b.push(Inst::TrapIf { p: zero });
        if !i.signed() {
            return self.b.op2(if rem { Op2::Rem } else { Op2::Div }, t, x, y);
        }
        let at_min = self.b.setp(Cmp::Eq, t, x, reg_bits(i, i.min()));
        let by_m1 = self.b.setp(Cmp::Eq, t, y, reg_bits(i, -1));
        let ov = self.b.plogic(PLogic::And, at_min, by_m1);
        self.b.push(Inst::TrapIf { p: ov });
        if !euclid {
            return self.b.op2(if rem { Op2::Rem } else { Op2::Div }, t, x, y);
        }
        let r = self.b.op2(Op2::Rem, t, x, y);
        let neg = self.b.setp(Cmp::Lt, t, r, 0);
        if rem {
            // r < 0: r + |y|, in range for the type, so no normalizing
            let ny = self.b.op1(Op1::Neg, t, y);
            let yneg = self.b.setp(Cmp::Lt, t, y, 0);
            let abs = self.b.selp(t, ny, y, yneg);
            let fixed = self.b.op2(Op2::Add, t, r, abs);
            self.b.selp(t, fixed, r, neg)
        } else {
            // r < 0: q - 1 for a positive divisor, q + 1 for a negative one
            let q = self.b.op2(Op2::Div, t, x, y);
            let ypos = self.b.setp(Cmp::Gt, t, y, 0);
            let down = self.b.op2(Op2::Sub, t, q, 1);
            let up = self.b.op2(Op2::Add, t, q, 1);
            let adj = self.b.selp(t, down, up, ypos);
            self.b.selp(t, adj, q, neg)
        }
    }

    fn intrinsic(&mut self, k: Intrinsic, args: &'m [Expr]) -> R<Val> {
        let arity = match k {
            Intrinsic::Abs
            | Intrinsic::CountOnes
            | Intrinsic::TrailingZeros
            | Intrinsic::LeadingZeros
            | Intrinsic::ReverseBits => 1,
            _ => 2,
        };
        if args.len() != arity {
            return Err(format!("{k:?} with {} arguments", args.len()));
        }
        let i = args[0]
            .ty
            .int()
            .ok_or("an integer method of a non-integer")?;
        let x = self.eval(&args[0])?;
        if let Intrinsic::WrappingShl | Intrinsic::WrappingShr = k {
            let n = self.shift_amount(i, &args[1])?;
            return self.shift_val(k == Intrinsic::WrappingShr, i, x, n);
        }
        let y = if arity == 2 {
            Some(self.eval(&args[1])?)
        } else {
            None
        };
        if is_wide(i) {
            let y = y.map(|y| y.w()).transpose()?;
            return self.wide_intrinsic(k, i, x.w()?, y);
        }
        let t = it(i);
        let x = x.s()?;
        let y = y.map(|y| y.s()).transpose()?;
        let y2 = || y.ok_or_else(|| "a missing argument".to_string());
        Ok(Val::S(match k {
            Intrinsic::WrappingShl | Intrinsic::WrappingShr => unreachable!("handled above"),
            Intrinsic::DivEuclid => self.divide(i, false, true, x, y2()?),
            Intrinsic::RemEuclid => self.divide(i, true, true, x, y2()?),
            Intrinsic::Min => self.b.op2(Op2::Min, t, x, y2()?),
            Intrinsic::Max => self.b.op2(Op2::Max, t, x, y2()?),
            Intrinsic::Abs if !i.signed() => x,
            Intrinsic::Abs => {
                let neg = self.b.setp(Cmp::Lt, t, x, 0);
                let nx = self.b.op1(Op1::Neg, t, x);
                let r = self.b.selp(t, nx, x, neg);
                // the absolute value of MIN wraps back to MIN
                self.normalize(i, r)
            }
            Intrinsic::ReverseBits => {
                let bits = i.bits();
                let r = self.b.op1(Op1::Brev, It::of(bits == 64, false), x);
                if bits < 32 {
                    // a narrow value's own bits end up at the top of its 32-bit register
                    let low = self.b.op2(Op2::Shr, It::U32, r, u64::from(32 - bits));
                    self.normalize(i, low)
                } else {
                    r
                }
            }
            Intrinsic::CountOnes | Intrinsic::TrailingZeros | Intrinsic::LeadingZeros => {
                let bits = i.bits();
                // a narrow value's own bits, zero-extended to 32
                let w = if bits < 32 && i.signed() {
                    self.b.op2(Op2::And, It::U32, x, (1u64 << bits) - 1)
                } else {
                    x
                };
                let ut = It::of(bits == 64, false);
                match k {
                    Intrinsic::CountOnes => self.b.op1(Op1::Popc, ut, w),
                    Intrinsic::LeadingZeros => {
                        let c = self.b.op1(Op1::Clz, ut, w);
                        if bits < 32 {
                            self.b.op2(Op2::Sub, It::U32, c, u64::from(32 - bits))
                        } else {
                            c
                        }
                    }
                    _ => {
                        // a bit just above a narrow width stops the count there
                        let w = if bits < 32 {
                            self.b.op2(Op2::Or, It::U32, w, 1u64 << bits)
                        } else {
                            w
                        };
                        let r = self.b.op1(Op1::Brev, ut, w);
                        self.b.op1(Op1::Clz, ut, r)
                    }
                }
            }
        }))
    }

    /// An intrinsic of a 128-bit integer `x` of type `i`, with `y` when it takes two
    fn wide_intrinsic(&mut self, k: Intrinsic, i: Int, x: Wide, y: Option<Wide>) -> R<Val> {
        let y2 = || y.ok_or_else(|| "a missing argument".to_string());
        let b = &mut *self.b;
        Ok(match k {
            Intrinsic::WrappingShl | Intrinsic::WrappingShr => unreachable!("handled above"),
            Intrinsic::DivEuclid | Intrinsic::RemEuclid => {
                let rem = k == Intrinsic::RemEuclid;
                let helpers = &mut self.data.helpers;
                Val::W(wide::divide(b, helpers, i.signed(), rem, true, x, y2()?))
            }
            Intrinsic::Min | Intrinsic::Max => {
                let y = y2()?;
                // y when it orders strictly before (min) or after (max), else x, as Rust picks
                let c = if k == Intrinsic::Min {
                    Cmp::Lt
                } else {
                    Cmp::Gt
                };
                let pick_y = wide::cmp(b, c, i.signed(), y, x);
                Val::W(wide::select(b, pick_y, y, x))
            }
            Intrinsic::Abs if !i.signed() => Val::W(x),
            Intrinsic::Abs => Val::W(wide::abs(b, x)),
            Intrinsic::CountOnes => Val::S(wide::popc(b, x)),
            Intrinsic::LeadingZeros => Val::S(wide::clz(b, x)),
            Intrinsic::TrailingZeros => Val::S(wide::ctz(b, x)),
            Intrinsic::ReverseBits => Val::W(wide::brev(b, x)),
        })
    }

    // ---- calls and the sink

    fn call(&mut self, func: &str, args: &'m [Arg]) -> R<Val> {
        let f: &'m Func = self
            .cx
            .funcs
            .get(func)
            .copied()
            .ok_or_else(|| format!("a call of unknown function {func}"))?;
        if args.len() != f.params.len() {
            return Err(format!(
                "{func}: {} arguments for {} parameters",
                args.len(),
                f.params.len()
            ));
        }
        let outlined = self.cx.modes[func] == CallMode::Outlined;
        if !outlined && self.frames.iter().any(|fr| fr.f.name == f.name) {
            return Err(format!(
                "a recursive call of {func} requires an inline-only signature"
            ));
        }
        enum Bound {
            Val(Val),
            Loc(Loc),
        }
        let mut bound = Vec::new();
        for (a, p) in args.iter().zip(&f.params) {
            let ty = &f.locals[p.local.0 as usize].ty;
            bound.push(match a {
                Arg::Value(x) if p.pass != Pass::RefMut && x.ty == *ty => Bound::Val(self.eval(x)?),
                Arg::Value(_) => return Err(format!("{func}: incompatible value argument")),
                Arg::Place(pl) => {
                    if p.pass == Pass::RefMut {
                        self.writable(pl)?;
                    }
                    let (loc, actual) = self.place(pl)?;
                    if actual != *ty {
                        return Err(format!("{func}: wrong argument type"));
                    }
                    if p.pass == Pass::Value {
                        Bound::Val(self.read(&loc, ty)?)
                    } else {
                        Bound::Loc(loc)
                    }
                }
            });
        }
        if outlined {
            let mut words = Vec::new();
            for (arg, p) in bound.into_iter().zip(&f.params) {
                let value = match arg {
                    Bound::Val(v) => v,
                    Bound::Loc(loc) => self.read(&loc, &f.locals[p.local.0 as usize].ty)?,
                };
                words.extend(pack(self.b, &value));
            }
            let name = self.data.register(f);
            let rets = self
                .b
                .call_n(&name, &vec![Class::B64; word_count(&f.ret)], words);
            return unpack(self.b, &f.ret, &mut rets.into_iter());
        }
        let ret = self.b.label();
        let ret_loc = self.declare_ret(&f.ret)?;
        self.push_frame(f, ret, ret_loc.clone())?;
        let r = (|| -> R<()> {
            for (p, b) in f.params.iter().zip(bound) {
                let t = &f.locals[p.local.0 as usize].ty;
                match b {
                    Bound::Val(v) => {
                        let loc = self.new_local(p.local, t)?;
                        self.write(&loc, t, v)?;
                    }
                    Bound::Loc(l) => self.frame_mut().locals[p.local.0 as usize] = Some(l),
                }
            }
            self.block(&f.body)?;
            self.fall_off(f);
            Ok(())
        })();
        self.frames.pop();
        r.map_err(|e| format!("{func}: {e}"))?;
        self.b.place(ret);
        Ok(match &ret_loc {
            Some(v) => self.read(v, &f.ret)?,
            None => Val::Unit,
        })
    }

    /// A trace walk's event, its operands evaluated in order and handed to the sink
    fn trace_event(&mut self, ev: &'m TraceEvent) -> R<Val> {
        let sink = self.sink.ok_or("a sink call from a function without one")?;
        let mut vals = Vec::new();
        for x in ev.operands() {
            let v = self.eval(x)?;
            let mut regs = Vec::new();
            v.leaves(&mut regs);
            vals.push(regs);
        }
        let one = |rs: &[Reg]| -> R<Reg> {
            match rs {
                [r] => Ok(*r),
                _ => Err(format!("{}: an operand that is not a scalar", ev.name())),
            }
        };
        let args = match (ev, vals.as_slice()) {
            (TraceEvent::Kept { .. }, [slot, copies, state]) => TraceArgs::Kept {
                slot: one(slot)?,
                copies: one(copies)?,
                state: state.clone(),
            },
            (TraceEvent::Overflow { .. }, [slot, site, _, _]) => TraceArgs::Overflow {
                slot: one(slot)?,
                site: one(site)?,
            },
            (TraceEvent::Pruned { .. }, [slot, code, cursor]) => TraceArgs::Pruned {
                slot: one(slot)?,
                code: one(code)?,
                cursor: cursor.clone(),
            },
            (TraceEvent::Build { .. }, [slot, copies, outcome, code, site, cursor, state]) => {
                TraceArgs::Build {
                    slot: one(slot)?,
                    copies: one(copies)?,
                    outcome: one(outcome)?,
                    code: one(code)?,
                    site: one(site)?,
                    cursor: cursor.clone(),
                    state: state.clone(),
                }
            }
            _ => return Err(format!("{}: operands of the wrong number", ev.name())),
        };
        Ok(Val::S(sink.trace(self.b, args)?))
    }

    fn sink_call(&mut self, s: &'m SinkCall) -> R<()> {
        let sink = self.sink.ok_or("a sink call from a function without one")?;
        match s {
            SinkCall::Trace(_) | SinkCall::ChecksPruned => {
                return Err("a trace event or a sink query is a value, not a statement".into());
            }
            SinkCall::Generated => sink.generated(self.b),
            SinkCall::Overflow => sink.overflow(self.b),
            SinkCall::Emit(x) => {
                let v = self.eval(x)?;
                let mut words = Vec::new();
                v.leaves(&mut words);
                if words.iter().any(|w| w.class != Class::B64) {
                    return Err("an emitted state that is not u64 words".into());
                }
                // the frontier holds states of exactly the model's width
                if words.len() as u64 != self.cx.words {
                    return Err(format!(
                        "an emitted state of {} words in a model of {}",
                        words.len(),
                        self.cx.words
                    ));
                }
                sink.emit(self.b, words);
            }
            SinkCall::Pruned(x) => {
                let code = self.eval_scalar(x)?;
                if code.class != Class::B32 {
                    return Err("a pruned state's code that is not a u32".into());
                }
                sink.pruned(self.b, code);
            }
        }
        Ok(())
    }
}

/// Each scalar leaf's type, in memory order
fn leaf_types(t: &Ty, out: &mut Vec<Ty>) {
    match t {
        Ty::Bool | Ty::Int(_) => out.push(t.clone()),
        Ty::Unit => {}
        Ty::Array(e, n) => {
            for _ in 0..*n {
                leaf_types(e, out);
            }
        }
        Ty::Tuple(ts) => ts.iter().for_each(|t| leaf_types(t, out)),
    }
}

fn cmp(op: BinOp) -> Cmp {
    match op {
        BinOp::Eq => Cmp::Eq,
        BinOp::Ne => Cmp::Ne,
        BinOp::Lt => Cmp::Lt,
        BinOp::Le => Cmp::Le,
        BinOp::Gt => Cmp::Gt,
        _ => Cmp::Ge,
    }
}

/// Whether `e` can be computed whether or not Rust would have: it cannot trap or act and is
/// small, so `&&`, `||` and a select over it need no branch
fn safe(e: &Expr) -> bool {
    pure_within(e, &mut { SAFE_BUDGET })
}
