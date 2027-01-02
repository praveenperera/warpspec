//! The translation of a model function to Cranelift IR
//!
//! Calls with mutable references bind the caller's places inline. Recursive and
//! large value helpers use private calls with a pointer to the image's import table.
//! A local lives in Cranelift variables, one per scalar leaf, which
//! cranelift-frontend's SSA construction keeps in registers. Only a local written through an
//! index not known at compile time, or read through one over a large array (here or in a
//! callee that takes it by reference), lives in a stack slot instead; a small array read
//! through such an index picks the element with selects. An aggregate constant folds where its
//! indices are constants and is read from read-only data elsewhere
//!
//! Integer operations keep Rust's release semantics: Cranelift's arithmetic wraps and its
//! shifts mask the amount to the width as Rust's do, division traps where Rust panics, and
//! 128-bit division calls a Rust helper. A bool is an `i8` holding 0 or 1. Control flow maps
//! one to one onto blocks; after a jump the translation continues in a fresh unreachable block,
//! which Cranelift drops, so an expression may diverge part way

use std::collections::{HashMap, HashSet};

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    self, AbiParam, InstBuilder, MemFlagsData, Signature, StackSlotData, StackSlotKind, TrapCode,
    Type, Value, types,
};
use cranelift_frontend::{FunctionBuilder, Switch, Variable};
use warpspec_lir::analysis::{
    CallMode, Division, DivisionOp, Trap, TrapTest, call_modes, in_memory, leaf_count, pure_within,
};
use warpspec_lir::ir::{
    ArenaFn, Arg, BinOp, Block as LBlock, Const, ConstVal, Expr, ExprKind, Func, HostFn, Int,
    Intrinsic, Local, Module, Pass, Place, SinkCall, Stmt, TraceEvent, Ty, UnOp,
};

use crate::image::{Import, Syms};
use crate::sink_layout;
use crate::traced::trace_layout;

type R<T> = Result<T, String>;

/// The key of the import table among a function's symbols, which no constant's name is
const IMPORTS_GV: &str = " imports";

/// Elements times leaves up to which an array read through an unknown index stays in variables
/// and is picked with selects
const PICK_LIMIT: u64 = 16;

/// The most scalars of a value held in variables. A larger one stays in memory from its making
/// to its use, since the register allocator's time grows with the square of the values live at
/// once. This is what the widest state of a few sets takes, and far below a set's thousands
const VARIABLES: u64 = 64;

/// Bytes one turn of a copying loop moves
const COPY_STEP: u32 = 32;

/// The trap for code Rust would have rejected or that cannot run
fn unreachable_trap() -> TrapCode {
    TrapCode::user(1).expect("a user trap code")
}

pub(crate) fn int_type(i: Int) -> Type {
    match i.bits() {
        8 => types::I8,
        16 => types::I16,
        32 => types::I32,
        64 => types::I64,
        _ => types::I128,
    }
}

/// The Cranelift type of a scalar: a bool is an `i8` holding 0 or 1
pub(crate) fn scalar_type(t: &Ty) -> Option<Type> {
    match t {
        Ty::Bool => Some(types::I8),
        Ty::Int(i) => Some(int_type(*i)),
        _ => None,
    }
}

/// Size and alignment in memory, laid out as C lays out the same structs and arrays
pub(crate) fn size_align(t: &Ty) -> R<(u32, u32)> {
    let fit = |n: u64| -> R<u32> {
        u32::try_from(n)
            .ok()
            .filter(|&n| n <= i32::MAX as u32)
            .ok_or_else(|| format!("a value of {n} bytes"))
    };
    Ok(match t {
        Ty::Bool => (1, 1),
        Ty::Int(i) => (i.bits() / 8, i.bits() / 8),
        Ty::Unit => (0, 1),
        Ty::Array(e, n) => {
            let (s, a) = size_align(e)?;
            (fit(u64::from(s) * n)?, a)
        }
        Ty::Tuple(ts) => {
            let (mut off, mut al) = (0u64, 1u32);
            for t in ts {
                let (s, a) = size_align(t)?;
                off = off.next_multiple_of(u64::from(a)) + u64::from(s);
                al = al.max(a);
            }
            (fit(off.next_multiple_of(u64::from(al)))?, al)
        }
    })
}

/// The offset of field `j` of a tuple of `ts`
pub(crate) fn field_offset(ts: &[Ty], j: usize) -> R<u32> {
    let mut off = 0u32;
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

/// Each scalar leaf's integer type, in memory order; `None` for a bool
fn leaf_ints(t: &Ty, out: &mut Vec<Option<Int>>) {
    match t {
        Ty::Bool => out.push(None),
        Ty::Int(i) => out.push(Some(*i)),
        Ty::Unit => {}
        Ty::Array(e, n) => {
            for _ in 0..*n {
                leaf_ints(e, out);
            }
        }
        Ty::Tuple(ts) => ts.iter().for_each(|t| leaf_ints(t, out)),
    }
}

/// What every function's translation shares: the model, its constants' data and where each
/// local lives
pub(crate) struct ModuleCx<'m> {
    funcs: HashMap<&'m str, &'m Func>,
    modes: HashMap<&'m str, CallMode>,
    consts: HashMap<&'m str, &'m Const>,
    /// Each aggregate constant's index among the image's data
    data: HashMap<String, u32>,
    /// Per function, per local: whether it lives in a stack slot
    mem: HashMap<&'m str, Vec<bool>>,
    /// Words per state, the width of every emitted state
    words: usize,
    /// Whether the code may call the checker's runtime, which a model that does needs
    runtime: bool,
    /// Whether the code may call the model's arena, which a model with one needs
    arena: bool,
}

impl<'m> ModuleCx<'m> {
    /// Errors are (item, reason)
    pub(crate) fn new(
        m: &'m Module,
        data: HashMap<String, u32>,
        runtime: bool,
    ) -> Result<Self, (String, String)> {
        let funcs: HashMap<&str, &Func> = m.funcs.iter().map(|f| (f.name.as_str(), f)).collect();
        let consts = m.consts.iter().map(|c| (c.name.as_str(), c)).collect();
        for f in &m.funcs {
            for p in &f.params {
                if f.locals.get(p.local.0 as usize).is_none() {
                    return Err((
                        f.name.clone(),
                        format!("parameter local {} undeclared", p.local.0),
                    ));
                }
            }
        }
        let mem = in_memory(m, PICK_LIMIT);
        Ok(ModuleCx {
            funcs,
            modes: call_modes(m),
            consts,
            data,
            mem,
            words: usize::try_from(m.meta.words)
                .map_err(|_| ("module".to_string(), "too many words per state".to_string()))?,
            runtime,
            arena: m.intern.is_some(),
        })
    }
}

/// A value: a scalar, an aggregate's parts, or nothing
#[derive(Clone, Debug)]
enum Val {
    S(Value),
    Agg(Vec<Val>),
    /// A value of a [`wide`] type, in a temporary of its own that nothing else writes
    Mem(Mem),
    Unit,
}

/// Whether a value of this type is held in memory and never in variables
fn wide(t: &Ty) -> bool {
    leaf_count(t) > VARIABLES
}

impl Val {
    fn s(&self) -> R<Value> {
        match self {
            Val::S(v) => Ok(*v),
            _ => Err("an aggregate where a scalar is expected".into()),
        }
    }

    fn parts(&self) -> R<&[Val]> {
        match self {
            Val::Agg(p) => Ok(p),
            _ => Err("a scalar where an aggregate is expected".into()),
        }
    }

    fn leaves(&self, out: &mut Vec<Value>) -> R<()> {
        match self {
            Val::S(v) => out.push(*v),
            Val::Agg(p) => p.iter().try_for_each(|v| v.leaves(out))?,
            Val::Mem(_) => return Err("the scalars of a value in memory".into()),
            Val::Unit => {}
        }
        Ok(())
    }
}

/// A local's variables, one per scalar leaf
#[derive(Clone, Debug)]
enum Vars {
    Leaf(Variable),
    Node(Vec<Vars>),
    Unit,
}

#[derive(Clone, Copy, Debug)]
enum Base {
    Slot(ir::StackSlot),
    Ptr(Value),
}

/// A place in memory: base, a byte offset known only at run time, and a constant one
#[derive(Clone, Copy, Debug)]
struct Mem {
    base: Base,
    dynoff: Option<Value>,
    off: i32,
    flags: MemFlagsData,
}

impl Mem {
    fn slot(slot: ir::StackSlot) -> Self {
        Self {
            base: Base::Slot(slot),
            dynoff: None,
            off: 0,
            flags: MemFlagsData::trusted(),
        }
    }

    fn pointer(v: Value) -> Self {
        Self {
            base: Base::Ptr(v),
            dynoff: None,
            off: 0,
            flags: MemFlagsData::trusted(),
        }
    }

    fn at(self, off: u64) -> R<Mem> {
        let off = i64::from(self.off) + i64::try_from(off).map_err(|_| "offset overflow")?;
        Ok(Mem {
            off: i32::try_from(off).map_err(|_| "a place beyond 2 GiB")?,
            ..self
        })
    }
}

/// Where a local or a place is
#[derive(Clone, Debug)]
enum Loc {
    Vars(Vars),
    Mem(Mem),
}

/// A value argument captures its value immediately, a reference captures its place
enum Bound {
    Val(Val),
    Loc(Loc),
}

/// What a place-like expression reads
#[derive(Clone, Debug)]
enum Src<'m> {
    Loc(Loc),
    /// Part of a constant, `off` bytes into it
    Const {
        name: &'m str,
        val: &'m ConstVal,
        off: u64,
    },
    /// A value already computed
    Val(Val),
}

impl Src<'_> {
    /// The same, a value in memory as the place it is at
    fn placed(self) -> Self {
        match self {
            Self::Val(Val::Mem(m)) => Self::Loc(Loc::Mem(m)),
            src => src,
        }
    }
}

/// One function being translated, the exported one or one inlined into it
struct Frame<'m> {
    f: &'m Func,
    mem: &'m [bool],
    locals: Vec<Option<Loc>>,
    /// Per local, whether it names a place behind a shared reference, which nothing may write
    shared: Vec<bool>,
    labels: HashMap<u32, (ir::Block, Option<Loc>)>,
    /// (continue, break) of each enclosing loop
    loops: Vec<(ir::Block, ir::Block)>,
    ret: ir::Block,
    result: Option<Loc>,
    /// The stack slots of its locals, free once it ends
    slots: Vec<Room>,
}

/// A stack slot with its size and alignment
#[derive(Clone, Copy, Debug)]
struct Room {
    size: u32,
    align: u32,
    slot: ir::StackSlot,
}

/// The stack slots of values in memory. A statement's temporaries are free once it ends, since
/// a value never outlives the statement that made it
#[derive(Default)]
struct Temps {
    used: Vec<Room>,
    free: Vec<Room>,
}

struct Tr<'a, 'b> {
    cx: &'a ModuleCx<'a>,
    syms: &'a mut Syms,
    b: FunctionBuilder<'b>,
    frames: Vec<Frame<'a>>,
    /// Whether the current block is reachable; when not, it is a fresh unreachable block
    live: bool,
    /// Instructions when the current unreachable block was opened
    dead_mark: usize,
    /// Blocks some branch targets
    reached: HashSet<ir::Block>,
    sink: Option<Value>,
    imports: Option<Value>,
    gvs: HashMap<String, ir::GlobalValue>,
    grow_sig: Option<ir::SigRef>,
    i128_sig: Option<ir::SigRef>,
    temps: Temps,
}

/// The host passes a context for model entries. Private calls pass the import table
/// instead, then arguments, the optional sink, and storage for an aggregate result
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Entry {
    Export { ctx: bool },
    Internal,
}

// the native x86 ABI cannot take an i128 directly without LLVM extensions
fn register_type(t: &Ty) -> Option<Type> {
    scalar_type(t).filter(|t| t.bits() <= 64)
}

fn indirect(t: &Ty) -> bool {
    *t != Ty::Unit && register_type(t).is_none()
}

pub(crate) fn internal_signature(f: &Func, syms: &Syms) -> Signature {
    let mut sig = Signature::new(syms.call_conv());
    let ptr = AbiParam::new(types::I64);
    sig.params.push(ptr);
    for p in &f.params {
        let t = &f.locals[p.local.0 as usize].ty;
        sig.params
            .push(AbiParam::new(register_type(t).unwrap_or(types::I64)));
    }
    if f.sink {
        sig.params.push(ptr);
    }
    if indirect(&f.ret) {
        sig.params.push(ptr);
    } else if let Some(t) = scalar_type(&f.ret) {
        sig.returns.push(AbiParam::new(t));
    }
    sig
}

pub(crate) fn translate<'a>(
    cx: &'a ModuleCx<'a>,
    syms: &'a mut Syms,
    b: FunctionBuilder<'_>,
    f: &'a Func,
    abi: Entry,
) -> R<()> {
    let config = syms.isa().frontend_config();
    let mut t = Tr {
        cx,
        syms,
        b,
        frames: Vec::new(),
        live: true,
        dead_mark: 0,
        reached: HashSet::new(),
        sink: None,
        imports: None,
        gvs: HashMap::new(),
        grow_sig: None,
        i128_sig: None,
        temps: Temps::default(),
    };
    t.entry(f, abi)?;
    t.b.seal_all_blocks();
    t.b.finalize(config);
    Ok(())
}

impl<'a> Tr<'a, '_> {
    fn entry(&mut self, f: &'a Func, abi: Entry) -> R<()> {
        let entry = self.b.create_block();
        self.b.append_block_params_for_function_params(entry);
        self.b.switch_to_block(entry);
        self.b.seal_block(entry);
        let params = self.b.block_params(entry);
        let params = match abi {
            Entry::Export { ctx } => &params[usize::from(ctx)..],
            Entry::Internal => {
                self.imports = Some(params[0]);
                &params[1..]
            }
        }
        .to_vec();
        let ret = self.b.create_block();
        let out = (abi == Entry::Internal && indirect(&f.ret))
            .then(|| params.last().copied().ok_or("missing result pointer"))
            .transpose()?
            .map(Mem::pointer);
        let result = match out {
            // no argument names the caller's place for the result
            Some(out) if wide(&f.ret) => Some(Loc::Mem(out)),
            _ => self.declare_ret(&f.ret)?,
        };
        self.push_frame(f, ret, result.clone())?;
        for (p, &v) in f.params.iter().zip(&params) {
            let ty = self.local_ty(p.local)?;
            let by_pointer = match abi {
                Entry::Internal => register_type(ty).is_none(),
                Entry::Export { .. } => p.pass != Pass::Value,
            };
            let loc = if by_pointer {
                let mut mem = Mem::pointer(v);
                if matches!(abi, Entry::Export { .. }) && p.pass == Pass::Ref {
                    mem.flags = mem.flags.with_readonly(true).with_can_move(true);
                }
                Loc::Mem(mem)
            } else {
                let loc = self.new_local(p.local, ty)?;
                self.write(&loc, ty, Val::S(v))?;
                loc
            };
            self.frame_mut().locals[p.local.0 as usize] = Some(loc);
        }
        if f.sink {
            self.sink = Some(params[f.params.len()]);
        }
        self.block(&f.body)?;
        self.fall_off(f)?;
        self.frames.pop();
        self.open_if_reached(ret);
        if self.live {
            match &result {
                Some(Loc::Mem(_)) if out.is_some() => {
                    self.b.ins().return_(&[]);
                }
                Some(loc) => {
                    let val = self.taken(loc);
                    let mut leaves = Vec::new();
                    match out {
                        Some(out) => self.store(out, &f.ret, val)?,
                        None => val.leaves(&mut leaves)?,
                    }
                    self.b.ins().return_(&leaves);
                }
                None => {
                    self.b.ins().return_(&[]);
                }
            }
            self.terminate();
        }
        // a diverging subexpression may have left code in the unreachable block, which
        // Cranelift requires terminated
        self.close_dead();
        Ok(())
    }

    fn push_frame(&mut self, f: &'a Func, ret: ir::Block, result: Option<Loc>) -> R<()> {
        let mem = self
            .cx
            .mem
            .get(f.name.as_str())
            .ok_or_else(|| format!("{}: not analyzed", f.name))?;
        self.frames.push(Frame {
            f,
            mem,
            locals: vec![None; f.locals.len()],
            shared: shared_params(f),
            labels: HashMap::new(),
            loops: Vec::new(),
            ret,
            result,
            slots: Vec::new(),
        });
        Ok(())
    }

    /// The end of a function's body: a unit function returns, any other cannot get there
    fn fall_off(&mut self, f: &Func) -> R<()> {
        if !self.live {
            return Ok(());
        }
        if f.ret == Ty::Unit {
            let ret = self.frame().ret;
            self.goto(ret);
        } else {
            self.trap();
        }
        Ok(())
    }

    fn frame(&self) -> &Frame<'a> {
        self.frames.last().expect("a frame")
    }

    fn frame_mut(&mut self) -> &mut Frame<'a> {
        self.frames.last_mut().expect("a frame")
    }

    /// Whether `p` lies behind a shared reference
    fn is_shared(&self, p: &Place) -> R<bool> {
        let l = p.root();
        self.frame()
            .shared
            .get(l.0 as usize)
            .copied()
            .ok_or_else(|| format!("unknown local {}", l.0))
    }

    /// Refuses a write to `p`, or a mutable borrow of it, when it lies behind a shared
    /// reference: the caller's state is `&` and must come back unchanged
    fn writable(&self, p: &Place) -> R<()> {
        if self.is_shared(p)? {
            let name = self.local_name(p.root());
            return Err(format!("a write through the shared reference {name}"));
        }
        Ok(())
    }

    fn declare_ret(&mut self, t: &Ty) -> R<Option<Loc>> {
        Ok(match t {
            Ty::Unit => None,
            t => Some(self.merged(t)?),
        })
    }

    /// Where several paths each leave a `t` for the code they meet at
    fn merged(&mut self, t: &Ty) -> R<Loc> {
        Ok(match wide(t) {
            true => Loc::Mem(self.temp(t)?),
            false => Loc::Vars(self.declare(t)?),
        })
    }

    /// The value the paths left in `loc`, a place of [`Self::merged`] nothing writes again
    fn taken(&mut self, loc: &Loc) -> Val {
        match loc {
            Loc::Vars(vars) => self.read_vars(vars),
            Loc::Mem(m) => Val::Mem(*m),
        }
    }

    // ---- blocks and reachability

    /// After a terminator: continue in a fresh block no branch reaches
    fn terminate(&mut self) {
        self.live = false;
        let d = self.b.create_block();
        self.b.switch_to_block(d);
        self.b.seal_block(d);
        self.dead_mark = self.b.func.dfg.num_insts();
    }

    /// Terminates the current unreachable block if anything went in it
    fn close_dead(&mut self) {
        debug_assert!(!self.live, "close a live block");
        if self.b.func.dfg.num_insts() != self.dead_mark {
            self.b.ins().trap(unreachable_trap());
            self.dead_mark = self.b.func.dfg.num_insts();
        }
    }

    /// Moves to `blk` from an unreachable block, filling that block if anything went in it
    fn switch_to(&mut self, blk: ir::Block) {
        self.close_dead();
        self.b.switch_to_block(blk);
        self.live = true;
    }

    /// Opens `blk`, whose predecessors are all known
    fn open(&mut self, blk: ir::Block) {
        self.switch_to(blk);
        self.b.seal_block(blk);
    }

    fn open_if_reached(&mut self, blk: ir::Block) {
        if self.reached.contains(&blk) {
            self.open(blk);
        }
    }

    fn goto(&mut self, blk: ir::Block) {
        if self.live {
            self.b.ins().jump(blk, &[]);
            self.reached.insert(blk);
            self.terminate();
        }
    }

    fn branch(&mut self, c: Value, yes: ir::Block, no: ir::Block) {
        if self.live {
            self.b.ins().brif(c, yes, &[], no, &[]);
            self.reached.insert(yes);
            self.reached.insert(no);
            self.terminate();
        }
    }

    fn trap(&mut self) {
        if self.live {
            self.b.ins().trap(unreachable_trap());
            self.terminate();
        }
    }

    // ---- storage

    fn declare(&mut self, t: &Ty) -> R<Vars> {
        Ok(match t {
            Ty::Bool | Ty::Int(_) => Vars::Leaf(self.b.declare_var(scalar_type(t).unwrap())),
            Ty::Unit => Vars::Unit,
            Ty::Array(e, n) => {
                if leaf_count(t) > 1 << 16 {
                    return Err(format!("a local of {} scalars", leaf_count(t)));
                }
                Vars::Node((0..*n).map(|_| self.declare(e)).collect::<R<_>>()?)
            }
            Ty::Tuple(ts) => Vars::Node(ts.iter().map(|t| self.declare(t)).collect::<R<_>>()?),
        })
    }

    /// Room for a `t` until the caller frees it
    fn room(&mut self, t: &Ty) -> R<Room> {
        let (size, align) = size_align(t)?;
        let free = &mut self.temps.free;
        if let Some(i) = (free.iter()).position(|r| r.size == size && r.align == align) {
            return Ok(free.swap_remove(i));
        }
        let slot = self.b.create_sized_stack_slot(StackSlotData::new(
            StackSlotKind::ExplicitSlot,
            size.max(1),
            align.trailing_zeros() as u8,
        ));
        Ok(Room { size, align, slot })
    }

    /// A temporary for a `t` until the statement being translated ends
    fn temp(&mut self, t: &Ty) -> R<Mem> {
        let room = self.room(t)?;
        self.temps.used.push(room);
        Ok(Mem::slot(room.slot))
    }

    /// The storage of local `l` of the current frame, made on its first declaration
    fn new_local(&mut self, l: Local, t: &Ty) -> R<Loc> {
        let i = l.0 as usize;
        if let Some(loc) = self.frame().locals.get(i).ok_or("an undeclared local")? {
            return Ok(loc.clone());
        }
        let in_mem = self.frame().mem[i] && scalar_type(t).is_none() && leaf_count(t) > 0;
        let loc = if in_mem || wide(t) {
            let room = self.room(t)?;
            self.frame_mut().slots.push(room);
            Loc::Mem(Mem::slot(room.slot))
        } else {
            Loc::Vars(self.declare(t)?)
        };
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

    fn local_ty(&self, l: Local) -> R<&'a Ty> {
        let f: &'a Func = self.frame().f;
        f.locals
            .get(l.0 as usize)
            .map(|d| &d.ty)
            .ok_or_else(|| format!("unknown local {}", l.0))
    }

    fn read_vars(&mut self, v: &Vars) -> Val {
        match v {
            Vars::Leaf(x) => Val::S(self.b.use_var(*x)),
            Vars::Node(ch) => Val::Agg(ch.iter().map(|c| self.read_vars(c)).collect()),
            Vars::Unit => Val::Unit,
        }
    }

    fn write_vars(&mut self, v: &Vars, val: Val) -> R<()> {
        match (v, val) {
            (Vars::Leaf(x), Val::S(s)) => {
                self.b.def_var(*x, s);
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
            Loc::Mem(m) => self.load(*m, t),
        }
    }

    fn write(&mut self, loc: &Loc, t: &Ty, v: Val) -> R<()> {
        match loc {
            Loc::Vars(vars) => self.write_vars(vars, v),
            Loc::Mem(m) => self.store(*m, t, v),
        }
    }

    fn addr(&mut self, m: &Mem) -> Value {
        let p = match m.base {
            Base::Slot(s) => self.b.ins().stack_addr(types::I64, s, 0),
            Base::Ptr(p) => p,
        };
        match m.dynoff {
            Some(d) => self.b.ins().iadd(p, d),
            None => p,
        }
    }

    /// The address of `m` itself, its constant offset added
    fn pointer(&mut self, m: &Mem) -> Value {
        let at = self.addr(m);
        match m.off {
            0 => at,
            off => self.b.ins().iadd_imm_s(at, i64::from(off)),
        }
    }

    fn load(&mut self, m: Mem, t: &Ty) -> R<Val> {
        if wide(t) {
            let to = self.temp(t)?;
            self.copy(to, m, t)?;
            return Ok(Val::Mem(to));
        }
        self.scalars(m, t)
    }

    /// The `t` at `m` with each of its scalars in a variable
    fn scalars(&mut self, m: Mem, t: &Ty) -> R<Val> {
        Ok(match t {
            Ty::Bool | Ty::Int(_) => {
                let ty = scalar_type(t).unwrap();
                Val::S(match (m.base, m.dynoff) {
                    (Base::Slot(s), None) => self.b.ins().stack_load(types::I64, ty, s, m.off),
                    _ => {
                        let a = self.addr(&m);
                        self.b.ins().load(ty, m.flags, a, m.off)
                    }
                })
            }
            Ty::Unit => Val::Unit,
            Ty::Array(e, n) => {
                let (stride, _) = size_align(e)?;
                let mut parts = Vec::new();
                for k in 0..*n {
                    parts.push(self.scalars(m.at(u64::from(stride) * k)?, e)?);
                }
                Val::Agg(parts)
            }
            Ty::Tuple(ts) => {
                let mut parts = Vec::new();
                for (j, t) in ts.iter().enumerate() {
                    parts.push(self.scalars(m.at(u64::from(field_offset(ts, j)?))?, t)?);
                }
                Val::Agg(parts)
            }
        })
    }

    fn store(&mut self, m: Mem, t: &Ty, v: Val) -> R<()> {
        match (t, v) {
            (Ty::Bool | Ty::Int(_), Val::S(x)) => {
                match (m.base, m.dynoff) {
                    (Base::Slot(s), None) => {
                        self.b.ins().stack_store(types::I64, x, s, m.off);
                    }
                    _ => {
                        let a = self.addr(&m);
                        self.b.ins().store(m.flags, x, a, m.off);
                    }
                }
                Ok(())
            }
            (Ty::Unit, _) => Ok(()),
            (t, Val::Mem(from)) => self.copy(m, from, t),
            (Ty::Array(e, n), Val::Agg(parts)) if parts.len() as u64 == *n => {
                let (stride, _) = size_align(e)?;
                for (k, p) in parts.into_iter().enumerate() {
                    self.store(m.at(u64::from(stride) * k as u64)?, e, p)?;
                }
                Ok(())
            }
            (Ty::Tuple(ts), Val::Agg(parts)) if parts.len() == ts.len() => {
                for (j, (t, p)) in ts.iter().zip(parts).enumerate() {
                    self.store(m.at(u64::from(field_offset(ts, j)?))?, t, p)?;
                }
                Ok(())
            }
            _ => Err(format!("a value that is not a {t:?}")),
        }
    }

    /// Evaluates `e` into `m`, a place `e` cannot name. Each part is stored before the next is
    /// evaluated, so no more than [`VARIABLES`] scalars of it are live at once
    fn init(&mut self, m: Mem, t: &Ty, e: &'a Expr) -> R<()> {
        match (&e.kind, t) {
            (ExprKind::Array(parts), Ty::Array(elem, n)) if parts.len() as u64 == *n => {
                let (stride, _) = size_align(elem)?;
                for (k, part) in (0..).zip(parts) {
                    self.init(m.at(u64::from(stride) * k)?, elem, part)?;
                }
                Ok(())
            }
            (ExprKind::Tuple(parts), Ty::Tuple(ts)) if parts.len() == ts.len() => {
                for (j, (t, part)) in ts.iter().zip(parts).enumerate() {
                    self.init(m.at(u64::from(field_offset(ts, j)?))?, t, part)?;
                }
                Ok(())
            }
            (
                ExprKind::Local(_) | ExprKind::Const(_) | ExprKind::Index(..) | ExprKind::Field(..),
                Ty::Array(..) | Ty::Tuple(_),
            ) => {
                let src = match self.expr_src(e)? {
                    Some(src) => src,
                    None => self.part_src(e)?,
                };
                match src {
                    Src::Loc(Loc::Mem(from)) => self.copy(m, from, t),
                    Src::Const { name, off, .. } if wide(t) => {
                        let from = self.const_mem(name, off)?;
                        self.copy(m, from, t)
                    }
                    src => {
                        let v = self.read_src(src, t)?;
                        self.store(m, t, v)
                    }
                }
            }
            (ExprKind::Cast(x), _) if wide(t) && x.ty == *t => self.init(m, t, x),
            (ExprKind::Call { func, args, .. }, _) if wide(t) => {
                self.call(func, args, Some(m)).map(drop)
            }
            (ExprKind::Fill(x), Ty::Array(elem, n)) if wide(t) => self.fill(m, elem, *n, x),
            (ExprKind::Select(c, a, b), _) if wide(t) => {
                let c = self.eval_scalar(c)?;
                let (yes, no, merge) = (
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                );
                if !self.live {
                    return Ok(());
                }
                self.branch(c, yes, no);
                for (blk, x) in [(yes, a), (no, b)] {
                    self.open(blk);
                    self.init(m, t, x)?;
                    self.goto(merge);
                }
                self.open_if_reached(merge);
                Ok(())
            }
            (ExprKind::Block { label, body }, _) if wide(t) => {
                self.labeled(label.0, Loc::Mem(m), body)
            }
            _ => {
                let v = self.eval(e)?;
                self.store(m, t, v)
            }
        }
    }

    /// Runs `body`, whose every path leaves its value in `to` by an exit to `label`
    fn labeled(&mut self, label: u32, to: Loc, body: &'a LBlock) -> R<()> {
        let exit = self.b.create_block();
        (self.frame_mut().labels).insert(label, (exit, Some(to)));
        let r = self.block(body);
        self.frame_mut().labels.remove(&label);
        r?;
        // every path that does not diverge exits
        self.trap();
        self.open_if_reached(exit);
        Ok(())
    }

    /// Stores `x`, evaluated once, in each of the `n` elements at `m`
    fn fill(&mut self, m: Mem, elem: &Ty, n: u64, x: &'a Expr) -> R<()> {
        let (stride, _) = size_align(elem)?;
        let stride = u64::from(stride);
        let v = self.eval(x)?;
        self.counted(0, n * stride, stride, |tr, at| {
            let to = tr.moved(m, at);
            tr.store(to, elem, v.clone())
        })
    }

    /// Runs `body` for each `step`th number from `from` to below `to`
    fn counted(
        &mut self,
        from: u64,
        to: u64,
        step: u64,
        body: impl FnOnce(&mut Self, Value) -> R<()>,
    ) -> R<()> {
        if !self.live || from >= to {
            return Ok(());
        }
        let number = |n: u64| i64::try_from(n).map_err(|_| "a place beyond 2 GiB");
        let (to, step) = (number(to)?, number(step)?);
        let (head, done) = (self.b.create_block(), self.b.create_block());
        let at = self.b.append_block_param(head, types::I64);
        let first = self.b.ins().iconst(types::I64, number(from)?);
        self.b.ins().jump(head, &[first.into()]);
        self.terminate();
        self.switch_to(head);
        body(self, at)?;
        let next = self.b.ins().iadd_imm_s(at, step);
        let more = self.b.ins().icmp_imm_u(IntCC::UnsignedLessThan, next, to);
        self.b.ins().brif(more, head, &[next.into()], done, &[]);
        self.terminate();
        self.b.seal_block(head);
        self.open(done);
        Ok(())
    }

    /// The place `by` bytes past `m`
    fn moved(&mut self, m: Mem, by: Value) -> Mem {
        let dynoff = match m.dynoff {
            Some(o) => self.b.ins().iadd(o, by),
            None => by,
        };
        Mem {
            dynoff: Some(dynoff),
            // a computed address is valid only behind what guards it
            flags: m.flags.with_can_move(false),
            ..m
        }
    }

    /// Copies a `t` between two places that are the same or do not overlap
    fn copy(&mut self, to: Mem, from: Mem, t: &Ty) -> R<()> {
        if wide(t) {
            return self.copy_bytes(to, from, size_align(t)?.0);
        }
        match t {
            Ty::Array(elem, n) => {
                let (stride, _) = size_align(elem)?;
                for k in 0..*n {
                    let at = u64::from(stride) * k;
                    self.copy(to.at(at)?, from.at(at)?, elem)?;
                }
                Ok(())
            }
            Ty::Tuple(ts) => {
                for (j, t) in ts.iter().enumerate() {
                    let at = u64::from(field_offset(ts, j)?);
                    self.copy(to.at(at)?, from.at(at)?, t)?;
                }
                Ok(())
            }
            Ty::Bool | Ty::Int(_) | Ty::Unit => {
                let v = self.load(from, t)?;
                self.store(to, t, v)
            }
        }
    }

    fn copy_bytes(&mut self, to: Mem, from: Mem, size: u32) -> R<()> {
        let loops = size / COPY_STEP * COPY_STEP;
        self.counted(0, loops.into(), COPY_STEP.into(), |tr, at| {
            let (to, from) = (tr.moved(to, at), tr.moved(from, at));
            let (to_at, from_at) = (tr.addr(&to), tr.addr(&from));
            for k in (0..COPY_STEP as i32).step_by(8) {
                let word = (tr.b.ins()).load(types::I64, from.flags, from_at, from.off + k);
                tr.b.ins().store(to.flags, word, to_at, to.off + k);
            }
            Ok(())
        })?;
        let mut at = loops;
        for ty in [types::I64, types::I32, types::I16, types::I8] {
            while size - at >= ty.bytes() {
                let (to, from) = (to.at(at.into())?, from.at(at.into())?);
                let (to_at, from_at) = (self.addr(&to), self.addr(&from));
                let part = self.b.ins().load(ty, from.flags, from_at, from.off);
                self.b.ins().store(to.flags, part, to_at, to.off);
                at += ty.bytes();
            }
        }
        Ok(())
    }

    /// A constant's read-only data, `off` bytes in
    fn const_mem(&mut self, name: &str, off: u64) -> R<Mem> {
        let gv = match self.gvs.get(name) {
            Some(gv) => *gv,
            None => {
                let id = *self
                    .cx
                    .data
                    .get(name)
                    .ok_or_else(|| format!("constant {name} has no data"))?;
                let gv = Syms::const_gv(self.b.func, id);
                self.gvs.insert(name.to_string(), gv);
                gv
            }
        };
        let p = self.b.ins().symbol_value(types::I64, gv);
        Mem {
            base: Base::Ptr(p),
            dynoff: None,
            off: 0,
            // readonly, so repeated reads merge, but not movable: a read at a computed index
            // must stay behind the bounds check and any branch that guards it
            flags: MemFlagsData::trusted().with_readonly(true),
        }
        .at(off)
    }

    // ---- constants

    fn int_const(&mut self, i: Int, v: i128) -> Value {
        let bits = i.bits();
        if bits == 128 {
            let lo = self.b.ins().iconst(types::I64, v as u64 as i64);
            let hi = self.b.ins().iconst(types::I64, (v >> 64) as u64 as i64);
            self.b.ins().iconcat(lo, hi)
        } else {
            let mask = if bits == 64 {
                u64::MAX
            } else {
                (1u64 << bits) - 1
            };
            self.b.ins().iconst(int_type(i), ((v as u64) & mask) as i64)
        }
    }

    fn bool_const(&mut self, b: bool) -> Value {
        self.b.ins().iconst(types::I8, i64::from(b))
    }

    fn const_val(&mut self, v: &ConstVal, t: &Ty) -> R<Val> {
        Ok(match (v, t) {
            (ConstVal::Int(x), Ty::Int(i)) => Val::S(self.int_const(*i, *x)),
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

    fn block(&mut self, b: &'a LBlock) -> R<()> {
        for s in &b.stmts {
            if !self.live {
                break;
            }
            self.stmt(s)?;
        }
        Ok(())
    }

    fn stmt(&mut self, s: &'a Stmt) -> R<()> {
        let held = self.temps.used.len();
        let r = self.statement(s);
        let freed = self.temps.used.drain(held..);
        self.temps.free.extend(freed);
        r
    }

    fn statement(&mut self, s: &'a Stmt) -> R<()> {
        match s {
            Stmt::Let { local, init } => {
                let t = self.local_ty(*local)?;
                match self.new_local(*local, t)? {
                    Loc::Mem(m) => self.init(m, t, init)?,
                    loc @ Loc::Vars(_) => {
                        let v = self.eval(init)?;
                        self.write(&loc, t, v)?;
                    }
                }
            }
            Stmt::LetRef {
                local,
                place,
                mutable,
            } => {
                if *mutable {
                    self.writable(place)?;
                }
                let shared = !*mutable || self.is_shared(place)?;
                let (loc, t) = self.place(place)?;
                let want = self.local_ty(*local)?;
                if t != *want {
                    return Err(format!(
                        "a reference {} of type {want:?} to a {t:?}",
                        self.local_name(*local)
                    ));
                }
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
                let v = match value.kind {
                    // one place read whole needs no temporary on its way to another
                    ExprKind::Local(_) | ExprKind::Index(..) | ExprKind::Field(..)
                        if wide(&value.ty) =>
                    {
                        match self.expr_src(value)? {
                            Some(Src::Loc(Loc::Mem(from))) => Val::Mem(from),
                            Some(src) => self.read_src(src, &value.ty)?,
                            None => self.eval(value)?,
                        }
                    }
                    _ => self.eval(value)?,
                };
                let (loc, t) = self.place(place)?;
                self.write(&loc, &t, v)?;
            }
            Stmt::Expr(e) => {
                self.eval(e)?;
            }
            Stmt::If { cond, then, els } => {
                let c = self.eval_scalar(cond)?;
                if !self.live {
                    return Ok(());
                }
                let tb = self.b.create_block();
                let merge = self.b.create_block();
                let eb = if els.is_some() {
                    self.b.create_block()
                } else {
                    merge
                };
                self.branch(c, tb, eb);
                self.open(tb);
                self.block(then)?;
                self.goto(merge);
                if let Some(els) = els {
                    self.open(eb);
                    self.block(els)?;
                    self.goto(merge);
                }
                self.open_if_reached(merge);
            }
            Stmt::While { cond, body } => {
                let header = self.b.create_block();
                let bodyb = self.b.create_block();
                let exit = self.b.create_block();
                self.goto(header);
                self.switch_to(header);
                let c = self.eval_scalar(cond)?;
                if !self.live {
                    // the condition diverges: the loop never runs and nothing follows it
                    self.b.seal_block(header);
                    return Ok(());
                }
                self.branch(c, bodyb, exit);
                self.open(bodyb);
                self.frame_mut().loops.push((header, exit));
                let r = self.block(body);
                self.frame_mut().loops.pop();
                r?;
                self.goto(header);
                self.b.seal_block(header);
                self.open_if_reached(exit);
            }
            Stmt::Loop { body } => {
                let header = self.b.create_block();
                let exit = self.b.create_block();
                self.goto(header);
                self.switch_to(header);
                self.frame_mut().loops.push((header, exit));
                let r = self.block(body);
                self.frame_mut().loops.pop();
                r?;
                self.goto(header);
                self.b.seal_block(header);
                self.open_if_reached(exit);
            }
            Stmt::Break => {
                let (_, exit) = *self.frame().loops.last().ok_or("break outside a loop")?;
                self.goto(exit);
            }
            Stmt::Continue => {
                let (header, _) = *self.frame().loops.last().ok_or("continue outside a loop")?;
                self.goto(header);
            }
            Stmt::Return(v) => {
                match v {
                    Some(v) => {
                        let to = (self.frame().result.clone())
                            .ok_or("a value returned from a unit function")?;
                        self.leave(&to, v)?;
                    }
                    None if self.frame().result.is_some() => {
                        return Err("a return without the function's value".into());
                    }
                    None => {}
                }
                let ret = self.frame().ret;
                self.goto(ret);
            }
            Stmt::Labeled { label, body } => {
                let exit = self.b.create_block();
                self.frame_mut().labels.insert(label.0, (exit, None));
                let r = self.block(body);
                self.frame_mut().labels.remove(&label.0);
                r?;
                self.goto(exit);
                self.open_if_reached(exit);
            }
            Stmt::Exit { label, value } => {
                let (blk, vars) = self
                    .frame()
                    .labels
                    .get(&label.0)
                    .cloned()
                    .ok_or_else(|| format!("an exit to label {} outside it", label.0))?;
                match (value, vars) {
                    (Some(v), Some(to)) => self.leave(&to, v)?,
                    (None, None) => {}
                    (Some(v), None) => {
                        // a statement block's exit with a unit value
                        self.eval(v)?;
                    }
                    (None, Some(_)) => return Err("an exit without the block's value".into()),
                }
                self.goto(blk);
            }
            Stmt::Block(b) => self.block(b)?,
            Stmt::Switch { scrutinee, arms } => self.switch(scrutinee, arms)?,
        }
        Ok(())
    }

    /// Leaves `v` in `to`, which no expression names, for the code several paths meet at
    fn leave(&mut self, to: &Loc, v: &'a Expr) -> R<()> {
        match to {
            Loc::Mem(m) => self.init(*m, &v.ty, v),
            Loc::Vars(vars) => {
                let v = self.eval(v)?;
                self.write_vars(vars, v)
            }
        }
    }

    fn switch(&mut self, scrutinee: &'a Expr, arms: &'a [warpspec_lir::ir::Arm]) -> R<()> {
        let it = scrutinee.ty.int().ok_or("a switch on a non-integer")?;
        let v = self.eval_scalar(scrutinee)?;
        if !self.live {
            return Ok(());
        }
        let merge = self.b.create_block();
        let mut seen = HashSet::new();
        let mut default = None;
        let mut blocks = Vec::new();
        // each case's bits at the scrutinee's width, the first arm to take a value keeping it
        // as in Rust
        let mut entries = Vec::new();
        let mask = u128::MAX >> (128 - it.bits());
        for arm in arms {
            let blk = self.b.create_block();
            for &c in &arm.cases {
                let key = (c as u128) & mask;
                if seen.insert(key) {
                    entries.push((key, blk));
                }
            }
            if arm.default && default.is_none() {
                default = Some(blk);
            }
            blocks.push(blk);
        }
        let fallback = default.unwrap_or_else(|| self.b.create_block());
        if it.bits() == 128 {
            self.wide_dispatch(it, v, &entries, fallback);
        } else {
            let mut sw = Switch::new();
            for (key, blk) in entries {
                sw.set_entry(key, blk);
            }
            sw.emit(&mut self.b, v, fallback);
        }
        self.terminate();
        for (arm, blk) in arms.iter().zip(blocks) {
            self.open(blk);
            self.block(&arm.body)?;
            self.goto(merge);
        }
        if default.is_none() {
            self.open(fallback);
            self.trap();
        }
        self.open_if_reached(merge);
        Ok(())
    }

    /// Branches on 128-bit `v` to the block of the case equal to it, else to `default`, by a
    /// chain of compares, as cranelift-frontend's `Switch` takes no 128-bit entries
    fn wide_dispatch(
        &mut self,
        it: Int,
        v: Value,
        entries: &[(u128, ir::Block)],
        default: ir::Block,
    ) {
        for &(key, blk) in entries {
            let c = self.int_const(it, key as i128);
            let eq = self.b.ins().icmp(IntCC::Equal, v, c);
            let next = self.b.create_block();
            self.b.ins().brif(eq, blk, &[], next, &[]);
            self.b.switch_to_block(next);
            self.b.seal_block(next);
        }
        self.b.ins().jump(default, &[]);
    }

    // ---- places

    /// Where `p` is and its type, for a write or a reference
    fn place(&mut self, p: &'a Place) -> R<(Loc, Ty)> {
        match p {
            Place::Local(l) => Ok((self.local(*l)?, self.local_ty(*l)?.clone())),
            Place::Index(b, i) => {
                let (loc, t) = self.place(b)?;
                let (et, n) = t.array().ok_or("an index into a non-array")?;
                let et = et.clone();
                match self.index_src(Src::Loc(loc), &et, n, i, true)? {
                    Src::Loc(l) => Ok((l, et)),
                    _ => Err("an indexed place that is not a place".into()),
                }
            }
            Place::Field(b, j) => {
                let (loc, t) = self.place(b)?;
                let Ty::Tuple(ts) = &t else {
                    return Err("a field of a non-tuple".into());
                };
                let ft = ts.get(*j as usize).ok_or("a field out of range")?.clone();
                match self.field_src(Src::Loc(loc), ts, *j as usize)? {
                    Src::Loc(l) => Ok((l, ft)),
                    _ => Err("a field place that is not a place".into()),
                }
            }
        }
    }

    /// An index expression as a 64-bit index, trapping when out of `n`, as Rust panics
    fn index_value(&mut self, i: &'a Expr, n: u64) -> R<Value> {
        let v = self.eval_scalar(i)?;
        let it = i.ty.int().ok_or("an index that is not an integer")?;
        let v = match it.bits() {
            64 => v,
            128 => {
                // an index past u64 is out of bounds too, which truncating would hide
                let (lo, hi) = self.b.ins().isplit(v);
                self.b.ins().trapnz(hi, TrapCode::HEAP_OUT_OF_BOUNDS);
                lo
            }
            _ if it.signed() => self.b.ins().sextend(types::I64, v),
            _ => self.b.ins().uextend(types::I64, v),
        };
        let n = i64::try_from(n).map_err(|_| "an array too long")?;
        let oob = self
            .b
            .ins()
            .icmp_imm_s(IntCC::UnsignedGreaterThanOrEqual, v, n);
        self.b.ins().trapnz(oob, TrapCode::HEAP_OUT_OF_BOUNDS);
        Ok(v)
    }

    /// Element `i` of the array `s` (of `n` elements of type `et`); `write` when the result
    /// must stay a place
    fn index_src(&mut self, s: Src<'a>, et: &Ty, n: u64, i: &'a Expr, write: bool) -> R<Src<'a>> {
        let (stride, _) = size_align(et)?;
        let stride = u64::from(stride);
        let s = s.placed();
        if let ExprKind::Int(c) = i.kind {
            let k = match u64::try_from(c).ok().filter(|&k| k < n) {
                Some(k) => k,
                // Rust panics here whenever this runs, which may be never, so the code traps
                // (a trap that does not end the block, as an expression may be mid-way) and
                // goes on, dead, with element 0
                None if n > 0 => {
                    let yes = self.b.ins().iconst(types::I8, 1);
                    self.b.ins().trapnz(yes, TrapCode::HEAP_OUT_OF_BOUNDS);
                    0
                }
                None => return Err(format!("index {c} into an empty array")),
            };
            return Ok(match s {
                Src::Loc(Loc::Vars(Vars::Node(ch))) => Src::Loc(Loc::Vars(ch[k as usize].clone())),
                Src::Loc(Loc::Mem(m)) => Src::Loc(Loc::Mem(m.at(stride * k)?)),
                Src::Const {
                    name,
                    val: ConstVal::Array(vs),
                    off,
                } => Src::Const {
                    name,
                    val: &vs[k as usize],
                    off: off + stride * k,
                },
                Src::Val(Val::Agg(parts)) => Src::Val(parts[k as usize].clone()),
                _ => return Err("an index into a non-array".into()),
            });
        }
        let idx = self.index_value(i, n)?;
        let arr = Ty::Array(Box::new(et.clone()), n);
        let small = leaf_count(&arr) <= PICK_LIMIT;
        Ok(match s {
            Src::Loc(Loc::Mem(m)) => Src::Loc(Loc::Mem(self.offset(m, idx, stride))),
            Src::Const { name, off, .. } => {
                let m = self.const_mem(name, off)?;
                Src::Loc(Loc::Mem(self.offset(m, idx, stride)))
            }
            Src::Loc(Loc::Vars(_)) if write => {
                return Err("an index not known at compile time into a local kept in \
                            variables"
                    .into());
            }
            Src::Loc(Loc::Vars(v)) => {
                let val = self.read_vars(&v);
                self.pick_or_spill(val, &arr, idx, stride, small)?
            }
            Src::Val(val) => self.pick_or_spill(val, &arr, idx, stride, small)?,
        })
    }

    fn offset(&mut self, m: Mem, idx: Value, stride: u64) -> Mem {
        let d = self.b.ins().imul_imm_u(idx, stride as i64);
        self.moved(m, d)
    }

    /// Element `idx` of the array value `val`: picked with selects when small, else read back
    /// from a stack copy
    fn pick_or_spill(
        &mut self,
        val: Val,
        arr: &Ty,
        idx: Value,
        stride: u64,
        small: bool,
    ) -> R<Src<'a>> {
        let parts = val.parts()?.to_vec();
        if small {
            let mut res = parts
                .last()
                .cloned()
                .ok_or("an index into an empty array")?;
            for k in (0..parts.len() - 1).rev() {
                let hit = self.b.ins().icmp_imm_s(IntCC::Equal, idx, k as i64);
                res = self.select_val(hit, &parts[k], &res)?;
            }
            return Ok(Src::Val(res));
        }
        let m = self.temp(arr)?;
        self.store(m, arr, val)?;
        Ok(Src::Loc(Loc::Mem(self.offset(m, idx, stride))))
    }

    fn field_src(&mut self, s: Src<'a>, ts: &[Ty], j: usize) -> R<Src<'a>> {
        if j >= ts.len() {
            return Err("a field out of range".into());
        }
        Ok(match s.placed() {
            Src::Loc(Loc::Vars(Vars::Node(ch))) => Src::Loc(Loc::Vars(ch[j].clone())),
            Src::Loc(Loc::Mem(m)) => Src::Loc(Loc::Mem(m.at(u64::from(field_offset(ts, j)?))?)),
            Src::Const {
                name,
                val: ConstVal::Tuple(vs),
                off,
            } => Src::Const {
                name,
                val: &vs[j],
                off: off + u64::from(field_offset(ts, j)?),
            },
            Src::Val(Val::Agg(parts)) => Src::Val(parts[j].clone()),
            _ => return Err("a field of a non-tuple".into()),
        })
    }

    /// What a place-like expression (a local, a constant, or an index or field of one)
    /// reads, or `None` for any other expression
    fn expr_src(&mut self, e: &'a Expr) -> R<Option<Src<'a>>> {
        Ok(match &e.kind {
            ExprKind::Local(l) => Some(Src::Loc(self.local(*l)?)),
            ExprKind::Const(n) => {
                let c = *self
                    .cx
                    .consts
                    .get(n.as_str())
                    .ok_or_else(|| format!("unknown constant {n}"))?;
                Some(Src::Const {
                    name: c.name.as_str(),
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

    fn read_src(&mut self, s: Src<'a>, t: &Ty) -> R<Val> {
        match s {
            Src::Loc(l) => self.read(&l, t),
            Src::Const { name, off, .. } if wide(t) => {
                let from = self.const_mem(name, off)?;
                self.load(from, t)
            }
            Src::Const { val, .. } => self.const_val(val, t),
            Src::Val(v) => Ok(v),
        }
    }

    // ---- expressions

    fn eval_scalar(&mut self, e: &'a Expr) -> R<Value> {
        self.eval(e)?.s()
    }

    /// The part an index or a field reads of a value that is not a place
    fn part_src(&mut self, e: &'a Expr) -> R<Src<'a>> {
        match &e.kind {
            ExprKind::Index(a, i) => {
                let v = self.eval(a)?;
                let (et, n) = a.ty.array().ok_or("an index into a non-array")?;
                self.index_src(Src::Val(v), et, n, i, false)
            }
            ExprKind::Field(b, j) => {
                let v = self.eval(b)?;
                let Ty::Tuple(ts) = &b.ty else {
                    return Err("a field of a non-tuple".into());
                };
                self.field_src(Src::Val(v), ts, *j as usize)
            }
            _ => unreachable!("locals and constants are places"),
        }
    }

    fn eval(&mut self, e: &'a Expr) -> R<Val> {
        if wide(&e.ty) {
            let m = self.temp(&e.ty)?;
            self.init(m, &e.ty, e)?;
            return Ok(Val::Mem(m));
        }
        match &e.kind {
            ExprKind::Int(v) => {
                let i = e.ty.int().ok_or("an integer literal of no integer type")?;
                Ok(Val::S(self.int_const(i, *v)))
            }
            ExprKind::Bool(b) => Ok(Val::S(self.bool_const(*b))),
            ExprKind::Local(_) | ExprKind::Const(_) | ExprKind::Index(..) | ExprKind::Field(..) => {
                let src = match self.expr_src(e)? {
                    Some(src) => src,
                    None => self.part_src(e)?,
                };
                self.read_src(src, &e.ty)
            }
            ExprKind::Unary(op, x) => {
                let v = self.eval_scalar(x)?;
                Ok(Val::S(match op {
                    UnOp::Not => self.b.ins().bxor_imm_u(v, 1),
                    UnOp::BitNot => self.b.ins().bnot(v),
                    UnOp::Neg => self.b.ins().ineg(v),
                }))
            }
            ExprKind::Binary(op, l, r) => self.binary(*op, l, r, e),
            ExprKind::Intrinsic(k, args) => self.intrinsic(*k, args, e).map(Val::S),
            ExprKind::Cast(x) => {
                let v = self.eval(x)?;
                if x.ty == e.ty {
                    return Ok(v);
                }
                let v = v.s()?;
                let to = e.ty.int().ok_or_else(|| format!("a cast to {:?}", e.ty))?;
                let (from_bits, signed) = match &x.ty {
                    Ty::Bool => (8, false),
                    Ty::Int(i) => (i.bits(), i.signed()),
                    t => return Err(format!("a cast from {t:?}")),
                };
                let tt = int_type(to);
                Ok(Val::S(if to.bits() < from_bits {
                    self.b.ins().ireduce(tt, v)
                } else if to.bits() > from_bits {
                    if signed {
                        self.b.ins().sextend(tt, v)
                    } else {
                        self.b.ins().uextend(tt, v)
                    }
                } else {
                    v
                }))
            }
            ExprKind::Call { func, args, .. } => self.call(func, args, None),
            ExprKind::Host(f, args) => self.host(*f, args),
            ExprKind::Arena(f, args) => self.arena(*f, args),
            ExprKind::Sink(SinkCall::Trace(ev)) => self.trace_event(ev),
            // the JIT and the PTX kernels check every pruned successor
            ExprKind::Sink(SinkCall::ChecksPruned) => Ok(Val::S(self.bool_const(true))),
            ExprKind::Sink(s) => {
                self.sink_call(s)?;
                Ok(Val::Unit)
            }
            ExprKind::Select(c, a, b) => {
                let cv = self.eval_scalar(c)?;
                if !self.live {
                    // a stand-in of the right shape for the unreachable code that follows
                    let vars = self.declare(&e.ty)?;
                    return Ok(self.read_vars(&vars));
                }
                if safe(a) && safe(b) {
                    let x = self.eval(a)?;
                    let y = self.eval(b)?;
                    return self.select_val(cv, &x, &y);
                }
                let vars = self.declare(&e.ty)?;
                let (yes, no, merge) = (
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                );
                self.branch(cv, yes, no);
                for (blk, x) in [(yes, a), (no, b)] {
                    self.open(blk);
                    let v = self.eval(x)?;
                    if self.live {
                        self.write_vars(&vars, v)?;
                    }
                    self.goto(merge);
                }
                self.open_if_reached(merge);
                Ok(self.read_vars(&vars))
            }
            ExprKind::Array(parts) | ExprKind::Tuple(parts) => Ok(Val::Agg(
                parts.iter().map(|x| self.eval(x)).collect::<R<_>>()?,
            )),
            ExprKind::Fill(v) => {
                let (_, n) = e.ty.array().ok_or("a fill of a non-array")?;
                let x = self.eval(v)?;
                Ok(Val::Agg(vec![x; n as usize]))
            }
            ExprKind::Block { label, body } => {
                let vars = self.declare(&e.ty)?;
                self.labeled(label.0, Loc::Vars(vars.clone()), body)?;
                Ok(self.read_vars(&vars))
            }
        }
    }

    fn select_val(&mut self, c: Value, x: &Val, y: &Val) -> R<Val> {
        Ok(match (x, y) {
            (Val::S(a), Val::S(b)) => Val::S(self.b.ins().select(c, *a, *b)),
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

    fn binary(&mut self, op: BinOp, l: &'a Expr, r: &'a Expr, e: &Expr) -> R<Val> {
        if matches!(op, BinOp::And | BinOp::Or) {
            return self.short_circuit(op == BinOp::And, l, r).map(Val::S);
        }
        if op.is_cmp() && scalar_type(&l.ty).is_none() {
            let x = self.spread(l)?;
            let y = self.spread(r)?;
            return self.compare_agg(op, &l.ty, &x, &y).map(Val::S);
        }
        let x = self.eval_scalar(l)?;
        let y = self.eval_scalar(r)?;
        let int = l.ty.int();
        if let Some(division) = int.and_then(|i| Division::of_binary(op, i)) {
            return self.divide(division, x, y).map(Val::S);
        }
        let signed = int.is_some_and(Int::signed);
        let ins = self.b.ins();
        Ok(Val::S(match op {
            BinOp::Add => ins.iadd(x, y),
            BinOp::Sub => ins.isub(x, y),
            BinOp::Mul => ins.imul(x, y),
            BinOp::Div | BinOp::Rem => return Err("a division of a non-integer".into()),
            BinOp::BitAnd => ins.band(x, y),
            BinOp::BitOr => ins.bor(x, y),
            BinOp::BitXor => ins.bxor(x, y),
            BinOp::Shl | BinOp::Shr => {
                let i = e.ty.int().ok_or("a shift of a non-integer")?;
                return Ok(Val::S(self.shift(op == BinOp::Shr, i, x, y)));
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                ins.icmp(cc(op, signed), x, y)
            }
            BinOp::And | BinOp::Or => unreachable!("handled above"),
        }))
    }

    fn shift(&mut self, right: bool, i: Int, x: Value, n: Value) -> Value {
        // Cranelift masks the amount to the width, as Rust's release builds do
        match (right, i.signed()) {
            (false, _) => self.b.ins().ishl(x, n),
            (true, true) => self.b.ins().sshr(x, n),
            (true, false) => self.b.ins().ushr(x, n),
        }
    }

    fn short_circuit(&mut self, and: bool, l: &'a Expr, r: &'a Expr) -> R<Value> {
        let x = self.eval_scalar(l)?;
        if !self.live {
            return Ok(x);
        }
        if safe(r) {
            // nothing on the right can trap or act, so both sides are computed, branch free
            let y = self.eval_scalar(r)?;
            return Ok(if and {
                self.b.ins().band(x, y)
            } else {
                self.b.ins().bor(x, y)
            });
        }
        let var = self.b.declare_var(types::I8);
        self.b.def_var(var, x);
        let (rhs, merge) = (self.b.create_block(), self.b.create_block());
        if and {
            self.branch(x, rhs, merge);
        } else {
            self.branch(x, merge, rhs);
        }
        self.open(rhs);
        let y = self.eval_scalar(r)?;
        if self.live {
            self.b.def_var(var, y);
        }
        self.goto(merge);
        self.open_if_reached(merge);
        Ok(self.b.use_var(var))
    }

    /// `l op r` on aggregates of type `t`: equality leaf by leaf, order lexicographic, as
    /// Rust compares arrays and tuples
    /// The value of `e` with each of its scalars in a variable, whatever their number
    fn spread(&mut self, e: &'a Expr) -> R<Val> {
        match self.eval(e)? {
            Val::Mem(m) => self.scalars(m, &e.ty),
            v => Ok(v),
        }
    }

    fn compare_agg(&mut self, op: BinOp, t: &Ty, l: &Val, r: &Val) -> R<Value> {
        let (mut xs, mut ys, mut ints) = (Vec::new(), Vec::new(), Vec::new());
        l.leaves(&mut xs)?;
        r.leaves(&mut ys)?;
        leaf_ints(t, &mut ints);
        if xs.len() != ys.len() || xs.len() != ints.len() {
            return Err("a comparison of values of different shapes".into());
        }
        let eq = |me: &mut Self| -> Value {
            let mut acc = me.bool_const(true);
            for (x, y) in xs.iter().zip(&ys) {
                let e = me.b.ins().icmp(IntCC::Equal, *x, *y);
                acc = me.b.ins().band(acc, e);
            }
            acc
        };
        // a < b: the first unequal leaf decides
        let lt = |me: &mut Self, a: &[Value], b: &[Value]| -> Value {
            let mut acc = me.bool_const(false);
            for k in (0..a.len()).rev() {
                let signed = ints[k].is_some_and(Int::signed);
                let c = cc(BinOp::Lt, signed);
                let less = me.b.ins().icmp(c, a[k], b[k]);
                let same = me.b.ins().icmp(IntCC::Equal, a[k], b[k]);
                acc = me.b.ins().select(same, acc, less);
            }
            acc
        };
        Ok(match op {
            BinOp::Eq => eq(self),
            BinOp::Ne => {
                let v = eq(self);
                self.b.ins().bxor_imm_u(v, 1)
            }
            BinOp::Lt => lt(self, &xs, &ys),
            BinOp::Gt => lt(self, &ys, &xs),
            BinOp::Le => {
                let v = lt(self, &ys, &xs);
                self.b.ins().bxor_imm_u(v, 1)
            }
            BinOp::Ge => {
                let v = lt(self, &xs, &ys);
                self.b.ins().bxor_imm_u(v, 1)
            }
            _ => return Err(format!("{op:?} on aggregates")),
        })
    }

    /// `x` by `y`, trapping on what [`Division::trap_tests`] gives
    fn divide(&mut self, division: Division, x: Value, y: Value) -> R<Value> {
        let Division { op, int } = division;
        if int.bits() == 128 {
            return self.wide_divide(division, x, y);
        }
        for test in division.trap_tests() {
            if !instruction_traps(op, test.trap) {
                self.trap_on(int, test, x, y);
            }
        }
        let ins = self.b.ins();
        Ok(match (op, int.signed()) {
            (DivisionOp::Div | DivisionOp::DivEuclid, false) => ins.udiv(x, y),
            (DivisionOp::Rem | DivisionOp::RemEuclid, false) => ins.urem(x, y),
            (DivisionOp::Div, true) => ins.sdiv(x, y),
            (DivisionOp::Rem, true) => ins.srem(x, y),
            (DivisionOp::DivEuclid, true) => {
                let r = ins.srem(x, y);
                let neg = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, r, 0);
                // r < 0: q - 1 for a positive divisor, q + 1 for a negative one
                let q = self.b.ins().sdiv(x, y);
                let ypos = self.b.ins().icmp_imm_s(IntCC::SignedGreaterThan, y, 0);
                let down = self.b.ins().iadd_imm_s(q, -1);
                let up = self.b.ins().iadd_imm_s(q, 1);
                let adj = self.b.ins().select(ypos, down, up);
                self.b.ins().select(neg, adj, q)
            }
            (DivisionOp::RemEuclid, true) => {
                let r = ins.srem(x, y);
                let neg = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, r, 0);
                // r < 0: r + |y|, wrapping
                let ny = self.b.ins().ineg(y);
                let yneg = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, y, 0);
                let abs = self.b.ins().select(yneg, ny, y);
                let fixed = self.b.ins().iadd(r, abs);
                self.b.ins().select(neg, fixed, r)
            }
        })
    }

    /// Traps where `test` holds of `x` by `y`, of type `int`
    fn trap_on(&mut self, int: Int, test: TrapTest, x: Value, y: Value) {
        let dividend = test.dividend.map(|dividend| {
            let dividend = self.int_const(int, dividend);
            self.b.ins().icmp(IntCC::Equal, x, dividend)
        });
        let divisor = self.int_const(int, test.divisor);
        let mut holds = self.b.ins().icmp(IntCC::Equal, y, divisor);
        if let Some(dividend) = dividend {
            holds = self.b.ins().band(dividend, holds);
        }
        let code = match test.trap {
            Trap::DivideByZero => TrapCode::INTEGER_DIVISION_BY_ZERO,
            Trap::DivideOverflow => TrapCode::INTEGER_OVERFLOW,
        };
        self.b.ins().trapnz(holds, code);
    }

    /// Calls [`i128_op`] for a 128-bit `division`
    fn wide_divide(&mut self, division: Division, x: Value, y: Value) -> R<Value> {
        let op = WIDE_DIVISIONS
            .iter()
            .position(|&d| d == division)
            .ok_or_else(|| format!("no helper for {division:?}"))?;
        let sig = match self.i128_sig {
            Some(s) => s,
            None => {
                let mut sig = Signature::new(self.syms.call_conv());
                sig.params.push(AbiParam::new(types::I32));
                for _ in 0..5 {
                    sig.params.push(AbiParam::new(types::I64));
                }
                let s = self.b.import_signature(sig);
                self.i128_sig = Some(s);
                s
            }
        };
        let out =
            self.b
                .create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 16, 4));
        let (xl, xh) = self.b.ins().isplit(x);
        let (yl, yh) = self.b.ins().isplit(y);
        let p = self.b.ins().stack_addr(types::I64, out, 0);
        let opv = self.b.ins().iconst(types::I32, op as i64);
        let f = self.import(Import::I128);
        self.b
            .ins()
            .call_indirect(sig, f, &[opv, xl, xh, yl, yh, p]);
        let lo = self.b.ins().stack_load(types::I64, types::I64, out, 0);
        let hi = self.b.ins().stack_load(types::I64, types::I64, out, 8);
        Ok(self.b.ins().iconcat(lo, hi))
    }

    fn intrinsic(&mut self, k: Intrinsic, args: &'a [Expr], e: &Expr) -> R<Value> {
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
        let x = self.eval_scalar(&args[0])?;
        let y = if arity == 2 {
            Some(self.eval_scalar(&args[1])?)
        } else {
            None
        };
        let y2 = || y.ok_or_else(|| "a missing argument".to_string());
        if let Some(division) = Division::of_intrinsic(k, i) {
            return self.divide(division, x, y2()?);
        }
        Ok(match k {
            Intrinsic::WrappingShl | Intrinsic::WrappingShr => {
                self.shift(k == Intrinsic::WrappingShr, i, x, y2()?)
            }
            Intrinsic::DivEuclid | Intrinsic::RemEuclid => unreachable!("handled above"),
            Intrinsic::Min | Intrinsic::Max => {
                let y = y2()?;
                let op = if k == Intrinsic::Min {
                    BinOp::Lt
                } else {
                    BinOp::Gt
                };
                let pick_x = self.b.ins().icmp(cc(op, i.signed()), x, y);
                self.b.ins().select(pick_x, x, y)
            }
            Intrinsic::Abs => {
                if !i.signed() {
                    x
                } else {
                    let neg = self.b.ins().icmp_imm_s(IntCC::SignedLessThan, x, 0);
                    let nx = self.b.ins().ineg(x);
                    self.b.ins().select(neg, nx, x)
                }
            }
            Intrinsic::ReverseBits => self.b.ins().bitrev(x),
            Intrinsic::CountOnes | Intrinsic::TrailingZeros | Intrinsic::LeadingZeros => {
                let bits = i.bits();
                let (w, wt) = if bits < 32 {
                    (self.b.ins().uextend(types::I32, x), types::I32)
                } else {
                    (x, int_type(i))
                };
                let r = match k {
                    Intrinsic::CountOnes => self.b.ins().popcnt(w),
                    Intrinsic::LeadingZeros if bits < 32 => {
                        let c = self.b.ins().clz(w);
                        self.b.ins().iadd_imm_s(c, -i64::from(32 - bits))
                    }
                    Intrinsic::LeadingZeros => self.b.ins().clz(w),
                    Intrinsic::TrailingZeros if bits < 32 => {
                        // a bit just above the width stops the count at the width
                        let w = self.b.ins().bor_imm_u(w, 1i64 << bits);
                        self.b.ins().ctz(w)
                    }
                    _ => self.b.ins().ctz(w),
                };
                let _ = e;
                match wt.bits() {
                    32 => r,
                    _ => self.b.ins().ireduce(types::I32, r),
                }
            }
        })
    }

    // ---- calls and the sink

    /// A call of the checker's runtime, through its address
    fn host(&mut self, f: HostFn, args: &'a [Expr]) -> R<Val> {
        if f.is_visit() {
            return Err(format!(
                "{}: a trace decoder's call, which only the interpreter runs",
                f.name()
            ));
        }
        if !self.cx.runtime {
            return Err(format!(
                "rt::{}: the model calls the checker's runtime, and was compiled without it",
                f.name()
            ));
        }
        let (params, ret) = f.sig();
        if params.len() != args.len() {
            return Err(format!("rt::{}: argument count", f.name()));
        }
        // a bool or a narrow integer is extended to 32 bits, as C callers on every target do
        let abi = |t: &Ty| -> R<AbiParam> {
            let ct = scalar_type(t).ok_or("a runtime value that is not a scalar")?;
            let a = AbiParam::new(ct);
            Ok(if ct.bits() < 32 { a.uext() } else { a })
        };
        let mut sig = Signature::new(self.syms.call_conv());
        for p in &params {
            sig.params.push(abi(p)?);
        }
        sig.returns.push(abi(&ret)?);
        let sr = self.b.import_signature(sig);
        let mut vals = Vec::with_capacity(args.len());
        for a in args {
            vals.push(self.eval_scalar(a)?);
        }
        let callee = self.import(Import::Host(f));
        let call = self.b.ins().call_indirect(sr, callee, &vals);
        Ok(Val::S(self.b.inst_results(call)[0]))
    }

    /// A call into the model's arena, through its trampoline's address with the arena's, both
    /// read from the import table: the arguments widened to 64 bits, and a packed result split
    /// into the value and whether it succeeded ([`ArenaFn`]'s calling convention)
    fn arena(&mut self, f: ArenaFn, args: &'a [Expr]) -> R<Val> {
        if !self.cx.arena {
            return Err(format!(
                "gm::{}: the model calls its interned-value arena, and has none",
                f.name()
            ));
        }
        let (params, ret) = f.sig();
        if params.len() != args.len() || args.len() > crate::intern::ARGS {
            return Err(format!("gm::{}: argument count", f.name()));
        }
        let mut sig = Signature::new(self.syms.call_conv());
        for _ in 0..=crate::intern::ARGS {
            sig.params.push(AbiParam::new(types::I64));
        }
        sig.returns.push(AbiParam::new(types::I64));
        let sr = self.b.import_signature(sig);
        let ctx = self.import(Import::ArenaCtx);
        let mut vals = vec![ctx];
        let mut handle = None;
        for (a, t) in args.iter().zip(&params) {
            let v = self.eval_scalar(a)?;
            handle.get_or_insert(v);
            let ct = scalar_type(t).ok_or("an arena argument that is not a scalar")?;
            vals.push(match (ct.bits() < 64, t.int().is_some_and(Int::signed)) {
                (false, _) => v,
                (true, true) => self.b.ins().sextend(types::I64, v),
                (true, false) => self.b.ins().uextend(types::I64, v),
            });
        }
        while vals.len() <= crate::intern::ARGS {
            vals.push(self.b.ins().iconst(types::I64, 0));
        }
        let callee = self.import(Import::Arena(f));
        let call = self.b.ins().call_indirect(sr, callee, &vals);
        let r = self.b.inst_results(call)[0];
        // the low 32 bits as a value of type `t`
        let low = |cx: &mut Self, t: &Ty| -> R<Value> {
            Ok(match t {
                Ty::Bool => {
                    let b = cx.b.ins().band_imm_u(r, 1);
                    cx.b.ins().ireduce(types::I8, b)
                }
                Ty::Int(Int::U32) => cx.b.ins().ireduce(types::I32, r),
                Ty::Int(Int::I64) => {
                    let w = cx.b.ins().ireduce(types::I32, r);
                    cx.b.ins().sextend(types::I64, w)
                }
                Ty::Int(Int::U64) => cx.b.ins().band_imm_u(r, 0xffff_ffff),
                t => return Err(format!("gm::{}: an arena result of {t:?}", f.name())),
            })
        };
        Ok(match &ret {
            Ty::Unit => Val::Unit,
            Ty::Tuple(parts) => {
                let [value, _] = parts.as_slice() else {
                    return Err(format!("gm::{}: an arena result of {ret:?}", f.name()));
                };
                let ok = {
                    let o = self.b.ins().ushr_imm_u(r, i64::from(ArenaFn::OK_BIT));
                    let o = self.b.ins().band_imm_u(o, 1);
                    self.b.ins().ireduce(types::I8, o)
                };
                let value = match value {
                    // a slice: the handle the call was given, with the length it returned
                    Ty::Tuple(_) => Val::Agg(vec![
                        Val::S(handle.ok_or("a slice of no handle")?),
                        Val::S(low(self, &Ty::Int(Int::U64))?),
                    ]),
                    t => Val::S(low(self, t)?),
                };
                Val::Agg(vec![value, Val::S(ok)])
            }
            Ty::Int(Int::U64) => Val::S(r),
            t => Val::S(low(self, t)?),
        })
    }

    /// The result of a call, left in `to` where it is a [`wide`] one and the caller has a place
    fn call(&mut self, func: &str, args: &'a [Arg], to: Option<Mem>) -> R<Val> {
        let f: &'a Func = self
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
            return Err(format!("a recursive reference call of {func}"));
        }
        let mut bound = Vec::new();
        for (a, p) in args.iter().zip(&f.params) {
            let ty = &f.locals[p.local.0 as usize].ty;
            bound.push(match a {
                Arg::Value(_) if p.pass == Pass::RefMut => {
                    return Err(format!("{func}: a value for a &mut parameter"));
                }
                Arg::Value(x) if x.ty == *ty => Bound::Val(self.eval(x)?),
                Arg::Value(_) => return Err(format!("{func}: incompatible value argument")),
                Arg::Place(pl) => {
                    if p.pass == Pass::RefMut {
                        self.writable(pl)?;
                    }
                    let (loc, actual) = self.place(pl)?;
                    if actual != *ty {
                        return Err(format!(
                            "{func}: a reference to a {actual:?} for a parameter of type {ty:?}"
                        ));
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
            return self.outlined(f, bound, to);
        }
        let ret = self.b.create_block();
        let result = match to {
            Some(m) => Some(Loc::Mem(m)),
            None => self.declare_ret(&f.ret)?,
        };
        self.push_frame(f, ret, result.clone())?;
        let r = (|| -> R<()> {
            for (p, b) in f.params.iter().zip(bound) {
                let t = self.local_ty(p.local)?;
                match b {
                    // the temporary is the call's own, as a parameter is
                    Bound::Val(Val::Mem(m)) => {
                        self.frame_mut().locals[p.local.0 as usize] = Some(Loc::Mem(m));
                    }
                    Bound::Val(v) => {
                        let loc = self.new_local(p.local, t)?;
                        self.write(&loc, t, v)?;
                    }
                    Bound::Loc(l) => self.frame_mut().locals[p.local.0 as usize] = Some(l),
                }
            }
            self.block(&f.body)?;
            self.fall_off(f)
        })();
        let ended = self.frames.pop();
        (self.temps.free).extend(ended.into_iter().flat_map(|frame| frame.slots));
        r.map_err(|e| format!("{func}: {e}"))?;
        self.open_if_reached(ret);
        Ok(match &result {
            Some(loc) => self.taken(loc),
            None => Val::Unit,
        })
    }

    fn outlined(&mut self, f: &'a Func, args: Vec<Bound>, to: Option<Mem>) -> R<Val> {
        let mut vals = vec![self.import_table()];
        for (arg, p) in args.into_iter().zip(&f.params) {
            let ty = &f.locals[p.local.0 as usize].ty;
            let v = match arg {
                Bound::Val(v) => v,
                // shared places outlive the call and need no per-frame aggregate copy
                Bound::Loc(Loc::Mem(m)) if p.pass == Pass::Ref && indirect(ty) => {
                    let at = self.pointer(&m);
                    vals.push(at);
                    continue;
                }
                Bound::Loc(loc) => self.read(&loc, ty)?,
            };
            vals.push(match v {
                Val::Mem(m) => self.pointer(&m),
                v if register_type(ty).is_none() => {
                    let m = self.temp(ty)?;
                    self.store(m, ty, v)?;
                    self.addr(&m)
                }
                v => v.s()?,
            });
        }
        if f.sink {
            vals.push(self.sink.ok_or("missing sink for internal call")?);
        }
        let result = if indirect(&f.ret) {
            let m = match to {
                Some(m) => m,
                None => self.temp(&f.ret)?,
            };
            let at = self.pointer(&m);
            vals.push(at);
            Some(m)
        } else {
            None
        };
        let signature = self.b.import_signature(internal_signature(f, self.syms));
        let name = self.syms.internal(self.b.func, &f.name)?;
        let callee = self.b.import_function(ir::ExtFuncData {
            name,
            signature,
            colocated: true,
            patchable: false,
        });
        let call = self.b.ins().call(callee, &vals);
        match result {
            Some(m) if wide(&f.ret) => Ok(Val::Mem(m)),
            Some(m) => self.load(m, &f.ret),
            None if f.ret == Ty::Unit => Ok(Val::Unit),
            None => Ok(Val::S(self.b.inst_results(call)[0])),
        }
    }

    /// A trace walk's event: an indirect call of the trace sink's function for it, a state or
    /// cursor operand spilled to the stack and passed by address; its u8 result is the bool
    /// that stops the walk
    fn trace_event(&mut self, ev: &'a TraceEvent) -> R<Val> {
        let sink = self.sink.ok_or("a sink call from a function without one")?;
        let mut sig = Signature::new(self.syms.call_conv());
        sig.params.push(AbiParam::new(types::I64));
        let mut vals = vec![sink];
        for x in ev.operands() {
            let v = self.eval(x)?;
            match &x.ty {
                Ty::Array(..) => {
                    let m = match v {
                        Val::Mem(m) => m,
                        v => {
                            let m = self.temp(&x.ty)?;
                            self.store(m, &x.ty, v)?;
                            m
                        }
                    };
                    let at = self.pointer(&m);
                    vals.push(at);
                    sig.params.push(AbiParam::new(types::I64));
                }
                t => {
                    let ct = scalar_type(t).ok_or("a trace event operand of no scalar type")?;
                    // a bool or a narrow integer is extended to 32 bits, as C callers do
                    let a = AbiParam::new(ct);
                    sig.params.push(if ct.bits() < 32 { a.uext() } else { a });
                    vals.push(v.s()?);
                }
            }
        }
        sig.returns.push(AbiParam::new(types::I8).uext());
        if !self.live {
            return Ok(Val::S(self.b.ins().iconst(types::I8, 0)));
        }
        let sr = self.b.import_signature(sig);
        let f = self.b.ins().load(
            types::I64,
            MemFlagsData::trusted(),
            sink,
            trace_layout::offset(ev),
        );
        let call = self.b.ins().call_indirect(sr, f, &vals);
        Ok(Val::S(self.b.inst_results(call)[0]))
    }

    fn sink_call(&mut self, s: &'a SinkCall) -> R<()> {
        let sink = self.sink.ok_or("a sink call from a function without one")?;
        let fl = MemFlagsData::trusted();
        match s {
            SinkCall::Trace(_) | SinkCall::ChecksPruned => {
                return Err("a trace event or a sink query is a value, not a statement".into());
            }
            SinkCall::Generated => {
                if !self.live {
                    return Ok(());
                }
                let g = self
                    .b
                    .ins()
                    .load(types::I64, fl, sink, sink_layout::GENERATED);
                let g = self.b.ins().iadd_imm_s(g, 1);
                self.b.ins().store(fl, g, sink, sink_layout::GENERATED);
            }
            SinkCall::Overflow => {
                if !self.live {
                    return Ok(());
                }
                // cold path: records the overflow in exact event order alongside constrained
                // states and updates the overflow count and first-overflow offset
                self.call_sink_fn(sink, sink_layout::ON_OVERFLOW);
            }
            SinkCall::Pruned(x) => {
                let code = self.eval(x)?.s()?;
                if self.b.func.dfg.value_type(code) != types::I32 {
                    return Err("a pruned state's code that is not a u32".into());
                }
                if !self.live {
                    return Ok(());
                }
                let mut sig = Signature::new(self.syms.call_conv());
                sig.params.push(AbiParam::new(types::I64));
                sig.params.push(AbiParam::new(types::I32));
                let sig = self.b.import_signature(sig);
                let f = self.b.ins().load(types::I64, fl, sink, sink_layout::PRUNED);
                self.b.ins().call_indirect(sig, f, &[sink, code]);
            }
            SinkCall::Emit(x) => {
                let v = self.eval(x)?;
                let words = match &x.ty {
                    Ty::Array(word, n) if **word == Ty::Int(Int::U64) => *n,
                    _ => return Err("an emitted state that is not u64 words".into()),
                };
                // the sink's buffer holds states of exactly the model's width
                if words != self.cx.words as u64 {
                    return Err(format!(
                        "an emitted state of {words} words in a model of {}",
                        self.cx.words
                    ));
                }
                if !self.live {
                    return Ok(());
                }
                // fast path: every successor so far was kept in order (generated == fast_gen + 1);
                // otherwise record constrained states and this Kept event in exact order first
                let generated = self
                    .b
                    .ins()
                    .load(types::I64, fl, sink, sink_layout::GENERATED);
                let fg = self
                    .b
                    .ins()
                    .load(types::I64, fl, sink, sink_layout::FAST_GEN);
                let expected = self.b.ins().iadd_imm_s(fg, 1);
                let ordered = self.b.ins().icmp(IntCC::NotEqual, generated, expected);
                let (sync, fast, after_sync) = (
                    self.b.create_block(),
                    self.b.create_block(),
                    self.b.create_block(),
                );
                self.b.set_cold_block(sync);
                self.branch(ordered, sync, fast);
                self.open(sync);
                self.call_sink_fn(sink, sink_layout::SYNC_EMIT);
                self.goto(after_sync);
                self.open(fast);
                self.b
                    .ins()
                    .store(fl, generated, sink, sink_layout::FAST_GEN);
                self.goto(after_sync);
                self.open(after_sync);
                let len = self.b.ins().load(types::I64, fl, sink, sink_layout::LEN);
                let cap = self.b.ins().load(types::I64, fl, sink, sink_layout::CAP);
                let full = self.b.ins().icmp(IntCC::Equal, len, cap);
                let (grow, put) = (self.b.create_block(), self.b.create_block());
                self.b.set_cold_block(grow);
                // a full buffer can either grow or forward a chunk and start again at zero
                let offset = self.b.append_block_param(put, types::I64);
                self.b.ins().brif(full, grow, &[], put, &[len.into()]);
                self.terminate();
                self.open(grow);
                self.call_grow(sink);
                let resumed = self.b.ins().load(types::I64, fl, sink, sink_layout::LEN);
                self.b.ins().jump(put, &[resumed.into()]);
                self.terminate();
                self.open(put);
                let states = self.b.ins().load(types::I64, fl, sink, sink_layout::STATES);
                let off = self.b.ins().imul_imm_u(offset, 8 * words as i64);
                let at = self.b.ins().iadd(states, off);
                self.store(Mem::pointer(at), &x.ty, v)?;
                let len1 = self.b.ins().iadd_imm_s(offset, 1);
                self.b.ins().store(fl, len1, sink, sink_layout::LEN);
                // TLC checks each successor as Next generates it, before the next one prints
                // or sets anything, so the sink's owner sees it here
                if self.cx.runtime {
                    self.call_grow(sink);
                }
            }
        }
        Ok(())
    }

    fn import_table(&mut self) -> Value {
        if let Some(table) = self.imports {
            return table;
        }
        let gv = match self.gvs.get(IMPORTS_GV) {
            Some(gv) => *gv,
            None => {
                let gv = Syms::import_table(self.b.func);
                self.gvs.insert(IMPORTS_GV.to_string(), gv);
                gv
            }
        };
        self.b.ins().symbol_value(types::I64, gv)
    }

    fn import(&mut self, import: Import) -> Value {
        let slot = self.syms.import_slot(import);
        let table = self.import_table();
        // the loader writes the table before the code first runs, and never again
        let fl = MemFlagsData::trusted()
            .with_readonly(true)
            .with_can_move(true);
        self.b.ins().load(types::I64, fl, table, slot)
    }

    /// Calls the sink's `grow`
    fn call_grow(&mut self, sink: Value) {
        self.call_sink_fn(sink, sink_layout::GROW);
    }

    /// Calls a `fn(*mut Sink)` stored at `offset` in `sink`
    fn call_sink_fn(&mut self, sink: Value, offset: i32) {
        let sig = match self.grow_sig {
            Some(s) => s,
            None => {
                let mut sig = Signature::new(self.syms.call_conv());
                sig.params.push(AbiParam::new(types::I64));
                let s = self.b.import_signature(sig);
                self.grow_sig = Some(s);
                s
            }
        };
        let f = self
            .b
            .ins()
            .load(types::I64, MemFlagsData::trusted(), sink, offset);
        self.b.ins().call_indirect(sig, f, &[sink]);
    }
}

/// Per local of `f`, whether it is a parameter passed by shared reference
fn shared_params(f: &Func) -> Vec<bool> {
    let mut v = vec![false; f.locals.len()];
    for p in &f.params {
        // ModuleCx::new checked every parameter local is declared
        if let (Pass::Ref, Some(s)) = (p.pass, v.get_mut(p.local.0 as usize)) {
            *s = true;
        }
    }
    v
}

fn cc(op: BinOp, signed: bool) -> IntCC {
    let cc = match op {
        BinOp::Eq => IntCC::Equal,
        BinOp::Ne => IntCC::NotEqual,
        BinOp::Lt => IntCC::SignedLessThan,
        BinOp::Le => IntCC::SignedLessThanOrEqual,
        BinOp::Gt => IntCC::SignedGreaterThan,
        BinOp::Ge => IntCC::SignedGreaterThanOrEqual,
        _ => unreachable!("comparison operator"),
    };
    if signed { cc } else { cc.unsigned() }
}

/// Nodes up to which a side-effect-free operand is computed outright rather than behind a
/// branch
const SAFE_BUDGET: u32 = 48;

/// Whether `e` can be computed whether or not Rust would have: it cannot trap or act and is
/// small, so `&&`, `||` and `if` over it need no branch
fn safe(e: &Expr) -> bool {
    pure_within(e, &mut { SAFE_BUDGET })
}

/// Whether the instructions [`Tr::divide`] computes `op` with trap on `trap` themselves, in
/// each type the operation can trap on it. Cranelift divides with a trap on both, but its
/// `srem` gives 0 for `MIN % -1`
fn instruction_traps(op: DivisionOp, trap: Trap) -> bool {
    match (trap, op) {
        (Trap::DivideByZero, _) => true,
        (Trap::DivideOverflow, DivisionOp::Div | DivisionOp::DivEuclid) => true,
        (Trap::DivideOverflow, DivisionOp::Rem | DivisionOp::RemEuclid) => false,
    }
}

/// Each 128-bit division, at the number compiled code passes [`i128_op`] for it
const WIDE_DIVISIONS: [Division; 8] = {
    const fn of(op: DivisionOp, int: Int) -> Division {
        Division { op, int }
    }
    [
        of(DivisionOp::Div, Int::I128),
        of(DivisionOp::Rem, Int::I128),
        of(DivisionOp::Div, Int::U128),
        of(DivisionOp::Rem, Int::U128),
        of(DivisionOp::DivEuclid, Int::I128),
        of(DivisionOp::RemEuclid, Int::I128),
        of(DivisionOp::DivEuclid, Int::U128),
        of(DivisionOp::RemEuclid, Int::U128),
    ]
};

/// 128-bit division for the compiled code, which Cranelift does not lower natively; it panics,
/// and so aborts, where the division traps
pub(crate) extern "C" fn i128_op(op: u32, xl: u64, xh: u64, yl: u64, yh: u64, out: *mut u64) {
    let x = (u128::from(xh) << 64) | u128::from(xl);
    let y = (u128::from(yh) << 64) | u128::from(yl);
    let r = match WIDE_DIVISIONS[op as usize].apply(x as i128, y as i128) {
        Ok(r) => r as u128,
        Err(trap) => panic!("{trap}"),
    };
    // SAFETY: the compiled code passes a 16-byte stack slot
    unsafe {
        *out = r as u64;
        *out.add(1) = (r >> 64) as u64;
    }
}
