//! A reference interpreter for the IR, with Rust's release-build semantics
//!
//! It evaluates a [`Module`]'s functions directly: integers wrap to their type, shifts mask
//! their amount to the width, `as` truncates or extends, division and remainder truncate, and
//! what a release build panics on (a zero divisor, `MIN / -1`, an index out of bounds) is a
//! [`Error::Panic`]. It is an oracle independent of every emitter: when a backend's result
//! differs from rustc's, the interpreter's tells whether the staged model or the
//! backend went wrong.
//!
//! It also holds the module to the rules a C-family backend relies on, reporting a breach as
//! [`Error::Malformed`] rather than giving it a meaning: an expression's value has the
//! expression's type, an exit leaves only the innermost labeled block, no `break`,
//! `continue` or `return` crosses a labeled block, and no switch arm falls through or breaks.
//! A step budget (fuel) bounds a run that would not end

use std::collections::HashMap;

use crate::cpu::RuntimeHooks;
use crate::ir::{
    ArenaFn, Arg, BinOp, Block, ConstVal, Expr, ExprKind, Func, HostFn, Int, Intrinsic, Label,
    Module, Pass, Place, SinkCall, Stmt, TraceEvent, Ty, UnOp,
};
use crate::traced::{Event, Outcome};

/// A value of the IR
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Value {
    Bool(bool),
    /// An integer of the given type, wrapped to it (a u128 above i128::MAX as its
    /// two's-complement twin, as [`Int::wrap`] holds it)
    Int(Int, i128),
    Array(Vec<Value>),
    /// A tuple of one or more fields
    Tuple(Vec<Value>),
    Unit,
}

impl Value {
    /// The integer `v` of type `i`, wrapped to it as `as` converts
    pub fn int(i: Int, v: i128) -> Self {
        Value::Int(i, i.wrap(v))
    }

    /// The value's bits as a u128: a signed value sign-extended, an unsigned one
    /// zero-extended, a bool 0 or 1; `None` for an aggregate
    pub fn bits(&self) -> Option<u128> {
        match self {
            Value::Bool(b) => Some(u128::from(*b)),
            Value::Int(_, v) => Some(*v as u128),
            _ => None,
        }
    }

    /// The value of type `t` a fresh local holds before its `let`: zeros and `false`
    pub fn zero(t: &Ty) -> Self {
        match t {
            Ty::Bool => Value::Bool(false),
            Ty::Int(i) => Value::Int(*i, 0),
            Ty::Array(e, n) => Value::Array(vec![Value::zero(e); *n as usize]),
            Ty::Tuple(ts) if ts.is_empty() => Value::Unit,
            Ty::Tuple(ts) => Value::Tuple(ts.iter().map(Value::zero).collect()),
            Ty::Unit => Value::Unit,
        }
    }

    /// Whether the value has type `t`, all the way down
    pub fn has_type(&self, t: &Ty) -> bool {
        match (self, t) {
            (Value::Bool(_), Ty::Bool) | (Value::Unit, Ty::Unit) => true,
            (Value::Unit, Ty::Tuple(ts)) => ts.is_empty(),
            (Value::Int(i, v), Ty::Int(j)) => i == j && i.wrap(*v) == *v,
            (Value::Array(vs), Ty::Array(e, n)) => {
                vs.len() as u64 == *n && vs.iter().all(|v| v.has_type(e))
            }
            (Value::Tuple(vs), Ty::Tuple(ts)) => {
                vs.len() == ts.len() && vs.iter().zip(ts).all(|(v, t)| v.has_type(t))
            }
            _ => false,
        }
    }

    /// Whether the value has type `t` at its top level: the integer type, the array length or
    /// tuple arity, without looking at the elements
    fn has_shape(&self, t: &Ty) -> bool {
        match (self, t) {
            (Value::Int(i, _), Ty::Int(j)) => i == j,
            (Value::Array(vs), Ty::Array(_, n)) => vs.len() as u64 == *n,
            (Value::Tuple(vs), Ty::Tuple(ts)) => vs.len() == ts.len(),
            _ => self.has_type(t),
        }
    }

    fn as_int(&self) -> Option<(Int, i128)> {
        match self {
            Value::Int(i, v) => Some((*i, *v)),
            _ => None,
        }
    }
}

/// Why a call returned no value
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    /// What a Rust release build panics on: a zero divisor, `MIN / -1` or `MIN % -1`, an index
    /// out of bounds
    Panic(String),
    /// The step budget, or the stack budget of nested calls, ran out
    OutOfFuel,
    /// The module breaks a rule of the IR
    Malformed(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Panic(m) => write!(f, "panic: {m}"),
            Error::OutOfFuel => write!(f, "out of fuel"),
            Error::Malformed(m) => write!(f, "malformed IR: {m}"),
        }
    }
}

impl std::error::Error for Error {}

type R<T> = Result<T, Error>;

fn malformed<T>(m: impl Into<String>) -> R<T> {
    Err(Error::Malformed(m.into()))
}

/// What the sink of `successors`, and of the functions it passes it to, receives
pub trait Sink {
    /// One successor produced by Next, before the state constraint
    fn generated(&mut self);
    /// A value left the range its encoding holds
    fn overflow(&mut self);
    /// A successor that satisfies the CONSTRAINT
    fn emit(&mut self, state: Value);
    /// A successor the CONSTRAINT or ACTION_CONSTRAINT pruned failed a check TLC still makes on
    /// it, with this code; only a module lowered with its pruned checks calls it
    fn pruned(&mut self, code: u32);
    /// A checker runtime call, in evaluation order, with the result type from [`HostFn::sig`]
    fn runtime(&mut self, f: HostFn, _args: &[Value]) -> R<Value> {
        malformed(format!(
            "rt::{}: the interpreter has no checker runtime",
            f.name()
        ))
    }
    /// A trace decoder's visitor call ([`HostFn::is_visit`]) with its arguments; a sink that
    /// decodes nothing refuses it
    fn visit(&mut self, f: HostFn, _args: &[Value]) -> R<()> {
        malformed(format!("{}: the sink decodes no value", f.name()))
    }
    /// A trace walk's event ([`crate::traced`]); true stops the walk. A sink of the search's
    /// protocol refuses it
    fn trace(&mut self, ev: Event<'_>) -> R<bool> {
        malformed(format!("{ev:?}: the sink takes no trace events"))
    }
    /// A call into the model's interned-value arena ([`ArenaFn`]) with its arguments, its
    /// value of the type [`ArenaFn::sig`] gives; a sink that keeps no arena refuses it
    fn arena(&mut self, f: ArenaFn, _args: &[Value]) -> R<Value> {
        malformed(format!(
            "gm::{}: the sink keeps no interned-value arena",
            f.name()
        ))
    }
}

/// Steps a call may take by default
pub const DEFAULT_FUEL: u64 = 100_000_000;

/// How much stack one [`Interp::call`] may take by default before a statement or expression
/// reports running out rather than overflow its thread's stack, small enough that a thread of
/// 512 KiB keeps room for the frames past the check. Every statement and expression checks it,
/// not only a call, so a recursion, or a nest of blocks, passes it by one statement's or
/// expression's frames, about 16 KiB in an unoptimized build on Linux. A caller on a larger
/// stack sets its own ([`Interp::with_stack_budget`]), as a large model's deeply nested
/// `successors` passes this one in an unoptimized build
pub const STACK_BUDGET: usize = 384 << 10;

/// An interpreter over one module, whose constants it evaluates once
pub struct Interp<'m> {
    runtime: Option<RuntimeHooks>,
    funcs: HashMap<&'m str, &'m Func>,
    consts: HashMap<&'m str, Value>,
    fuel: u64,
    /// Bytes of stack a call may take ([`STACK_BUDGET`] by default)
    stack_budget: usize,
}

impl<'m> Interp<'m> {
    /// An interpreter over `m`, its constants evaluated, or [`Error::Malformed`] for a
    /// constant whose value is not of its type
    pub fn new(m: &'m Module) -> R<Self> {
        let mut consts = HashMap::new();
        for c in &m.consts {
            let v = const_value(&c.value, &c.ty).ok_or_else(|| {
                Error::Malformed(format!("constant {}: not a {:?}", c.name, c.ty))
            })?;
            consts.insert(c.name.as_str(), v);
        }
        let mut funcs = HashMap::new();
        for f in &m.funcs {
            if funcs.insert(f.name.as_str(), f).is_some() {
                return malformed(format!("duplicate function {}", f.name));
            }
        }
        if let crate::ir::Liveness::Lowered(live) = &m.live {
            for f in &live.funcs {
                if crate::build::is_non_live_model_hook(&f.name) {
                    return malformed(format!(
                        "liveness function {} may not use a safety/model hook name",
                        f.name
                    ));
                }
                if let Some(existing) = funcs.insert(f.name.as_str(), f)
                    && existing != f
                {
                    return malformed(format!("duplicate function {}", f.name));
                }
            }
        }
        Ok(Interp {
            runtime: None,
            funcs,
            consts,
            fuel: DEFAULT_FUEL,
            stack_budget: STACK_BUDGET,
        })
    }

    /// Use the native runtime even in entries without a search sink, such as invariants
    pub fn with_runtime(mut self, runtime: RuntimeHooks) -> Self {
        self.runtime = Some(runtime);
        self
    }

    /// The same interpreter with `fuel` steps per call: each statement and each loop
    /// iteration takes one
    pub fn with_fuel(mut self, fuel: u64) -> Self {
        self.fuel = fuel;
        self
    }

    /// The same interpreter with `bytes` of stack per call, for a caller whose thread's stack
    /// holds that much past the frames below the call
    pub fn with_stack_budget(mut self, bytes: usize) -> Self {
        self.stack_budget = bytes;
        self
    }

    /// A module constant's value
    pub fn constant(&self, name: &str) -> Option<&Value> {
        self.consts.get(name)
    }

    /// Calls function `name` with `args`, one per parameter, and gives its return value
    /// ([`Value::Unit`] for none). A parameter passed by `&mut` writes its argument back. The
    /// sink is for a function that takes one, `successors` and what it calls with it
    pub fn call(&self, name: &str, args: &mut [Value], sink: Option<&mut dyn Sink>) -> R<Value> {
        let f = *self
            .funcs
            .get(name)
            .ok_or_else(|| Error::Malformed(format!("no function {name}")))?;
        if args.len() != f.params.len() {
            return malformed(format!("{name}: {} arguments", args.len()));
        }
        if f.sink && sink.is_none() {
            return malformed(format!("{name}: takes a sink"));
        }
        let mut run = Run {
            it: self,
            mem: args.to_vec(),
            fuel: self.fuel,
            sink,
            stack: stack_addr(),
        };
        let binds = (0..args.len()).map(|a| Some((a, Vec::new()))).collect();
        let v = run.invoke(f, binds)?;
        // the arguments sit at the bottom of memory, parameter k's at slot k
        for (k, (a, p)) in args.iter_mut().zip(&f.params).enumerate() {
            if p.pass == Pass::RefMut {
                *a = run.mem[k].clone();
            }
        }
        Ok(v)
    }
}

/// A constant's value as the interpreter holds it
fn const_value(v: &ConstVal, t: &Ty) -> Option<Value> {
    Some(match (v, t) {
        (ConstVal::Int(v), Ty::Int(i)) => {
            if i.wrap(*v) != *v {
                return None;
            }
            Value::Int(*i, *v)
        }
        (ConstVal::Bool(b), Ty::Bool) => Value::Bool(*b),
        (ConstVal::Array(vs), Ty::Array(e, n)) if vs.len() as u64 == *n => Value::Array(
            vs.iter()
                .map(|v| const_value(v, e))
                .collect::<Option<_>>()?,
        ),
        (ConstVal::Tuple(vs), Ty::Tuple(ts)) if vs.len() == ts.len() => Value::Tuple(
            vs.iter()
                .zip(ts)
                .map(|(v, t)| const_value(v, t))
                .collect::<Option<_>>()?,
        ),
        _ => return None,
    })
}

/// How a statement ended
#[derive(Debug)]
enum Flow {
    Normal,
    Break,
    Continue,
    Return(Value),
    Exit(Label, Option<Value>),
}

/// Where a local lives: a slot of memory and the path of indices and fields into it, so a
/// reference names its place in the caller's frame
type Addr = (usize, Vec<usize>);

/// What a place expression reads: memory or a module constant
enum Root<'a> {
    Mem(usize),
    Const(&'a Value),
}

/// One call's run: the memory every frame's locals live in, and the steps left
struct Run<'i, 'm, 's> {
    it: &'i Interp<'m>,
    mem: Vec<Value>,
    fuel: u64,
    sink: Option<&'s mut dyn Sink>,
    /// Where the stack stood when the call began
    stack: usize,
}

/// One function's frame: each local's address, `None` before its binding, and whether it
/// is read only (a shared reference)
struct Frame<'f> {
    f: &'f Func,
    binds: Vec<Option<Addr>>,
    shared: Vec<bool>,
    base: usize,
}

impl<'i, 'm, 's> Run<'i, 'm, 's> {
    /// Running out when the call has taken its stack budget
    fn stack_room(&self) -> R<()> {
        if self.stack.abs_diff(stack_addr()) > self.it.stack_budget {
            return Err(Error::OutOfFuel);
        }
        Ok(())
    }

    fn step(&mut self) -> R<()> {
        if self.fuel == 0 {
            return Err(Error::OutOfFuel);
        }
        self.fuel -= 1;
        Ok(())
    }

    /// Runs `f` with its parameters bound to `params`, the addresses of their arguments
    fn invoke(&mut self, f: &'m Func, params: Vec<Option<Addr>>) -> R<Value> {
        self.stack_room()?;
        let base = self.mem.len();
        for l in &f.locals {
            self.mem.push(Value::zero(&l.ty));
        }
        let mut fr = Frame {
            f,
            binds: vec![None; f.locals.len()],
            shared: vec![false; f.locals.len()],
            base,
        };
        for (p, at) in f.params.iter().zip(params) {
            let l = p.local.0 as usize;
            if l >= f.locals.len() {
                return malformed(format!("{}: parameter local {l}", f.name));
            }
            let at = at.ok_or_else(|| Error::Malformed("an unbound argument".into()))?;
            match p.pass {
                Pass::Value => {
                    let v = self.read(&at)?;
                    self.mem[base + l] = v;
                    fr.binds[l] = Some((base + l, Vec::new()));
                }
                Pass::Ref | Pass::RefMut => {
                    fr.binds[l] = Some(at);
                    fr.shared[l] = p.pass == Pass::Ref;
                }
            }
            let v = self.read(fr.binds[l].as_ref().unwrap())?;
            if !v.has_type(&f.locals[l].ty) {
                return malformed(format!(
                    "{}: argument {v:?} for a {:?}",
                    f.name, f.locals[l].ty
                ));
            }
        }
        let flow = self.block(&mut fr, &f.body)?;
        let v = match flow {
            Flow::Normal if f.ret == Ty::Unit => Value::Unit,
            Flow::Normal => return malformed(format!("{}: falls off its end", f.name)),
            Flow::Return(v) => v,
            Flow::Break | Flow::Continue => {
                return malformed(format!("{}: break or continue outside a loop", f.name));
            }
            Flow::Exit(..) => {
                return malformed(format!("{}: an exit outside its block", f.name));
            }
        };
        if !v.has_type(&f.ret) {
            return malformed(format!("{}: returns {v:?} for a {:?}", f.name, f.ret));
        }
        self.mem.truncate(base);
        Ok(v)
    }

    fn read(&self, (slot, path): &Addr) -> R<Value> {
        let mut v = &self.mem[*slot];
        for &k in path {
            v = child(v, k)?;
        }
        Ok(v.clone())
    }

    fn write(&mut self, (slot, path): &Addr, val: Value) -> R<()> {
        let mut v = &mut self.mem[*slot];
        for &k in path {
            v = match v {
                Value::Array(vs) | Value::Tuple(vs) => vs
                    .get_mut(k)
                    .ok_or_else(|| Error::Malformed("a path past its value".into()))?,
                _ => return malformed("a path into a scalar"),
            };
        }
        if !val.has_shape(&ty_of(v)) {
            return malformed(format!("store of {val:?} over {v:?}"));
        }
        *v = val;
        Ok(())
    }

    fn block(&mut self, fr: &mut Frame<'m>, b: &'m Block) -> R<Flow> {
        for s in &b.stmts {
            match self.stmt(fr, s)? {
                Flow::Normal => {}
                flow => return Ok(flow),
            }
        }
        Ok(Flow::Normal)
    }

    fn local_decl<'f>(fr: &Frame<'f>, l: crate::ir::Local) -> R<&'f crate::ir::LocalDecl> {
        fr.f.locals
            .get(l.0 as usize)
            .ok_or_else(|| Error::Malformed(format!("unknown local {}", l.0)))
    }

    fn stmt(&mut self, fr: &mut Frame<'m>, s: &'m Stmt) -> R<Flow> {
        self.step()?;
        // nested blocks recurse through here with no expression between them
        self.stack_room()?;
        Ok(match s {
            Stmt::Let { local, init } => {
                let decl = Self::local_decl(fr, *local)?;
                let v = self.expr(fr, init)?;
                if !v.has_type(&decl.ty) {
                    return malformed(format!("let {}: {v:?} for a {:?}", decl.name, decl.ty));
                }
                let l = local.0 as usize;
                self.mem[fr.base + l] = v;
                fr.binds[l] = Some((fr.base + l, Vec::new()));
                fr.shared[l] = false;
                Flow::Normal
            }
            Stmt::LetRef {
                local,
                place,
                mutable,
            } => {
                let decl = Self::local_decl(fr, *local)?;
                let shared = shared_root(fr, place);
                if *mutable && shared {
                    return malformed(format!(
                        "let {}: &mut through a shared reference",
                        decl.name
                    ));
                }
                let at = self.place(fr, place)?;
                if !self.peek(&at)?.has_type(&decl.ty) {
                    return malformed(format!("let {}: a reference of another type", decl.name));
                }
                fr.binds[local.0 as usize] = Some(at);
                fr.shared[local.0 as usize] = !*mutable || shared;
                Flow::Normal
            }
            Stmt::Assign { place, value } => {
                if shared_root(fr, place) {
                    return malformed("a write through a shared reference");
                }
                // Rust evaluates the value before the place it is assigned to
                let v = self.expr(fr, value)?;
                let at = self.place(fr, place)?;
                if !v.has_type(&ty_of(self.peek(&at)?)) {
                    return malformed(format!("assignment of {v:?} of another type"));
                }
                self.write(&at, v)?;
                Flow::Normal
            }
            Stmt::Expr(e) => {
                self.expr(fr, e)?;
                Flow::Normal
            }
            Stmt::If { cond, then, els } => {
                if self.cond(fr, cond)? {
                    self.block(fr, then)?
                } else if let Some(els) = els {
                    self.block(fr, els)?
                } else {
                    Flow::Normal
                }
            }
            Stmt::While { cond, body } => loop {
                self.step()?;
                if !self.cond(fr, cond)? {
                    break Flow::Normal;
                }
                match self.block(fr, body)? {
                    Flow::Normal | Flow::Continue => {}
                    Flow::Break => break Flow::Normal,
                    flow => break flow,
                }
            },
            Stmt::Loop { body } => loop {
                self.step()?;
                match self.block(fr, body)? {
                    Flow::Normal | Flow::Continue => {}
                    Flow::Break => break Flow::Normal,
                    flow => break flow,
                }
            },
            Stmt::Break => Flow::Break,
            Stmt::Continue => Flow::Continue,
            Stmt::Return(v) => {
                let v = match v {
                    Some(v) => self.expr(fr, v)?,
                    None => Value::Unit,
                };
                Flow::Return(v)
            }
            Stmt::Labeled { label, body } => match self.block(fr, body)? {
                Flow::Normal => Flow::Normal,
                Flow::Exit(l, None) if l == *label => Flow::Normal,
                Flow::Exit(l, Some(_)) if l == *label => {
                    return malformed("an exit with a value from a statement block");
                }
                other => return crossing(other),
            },
            Stmt::Exit { label, value } => {
                let v = match value {
                    Some(v) => Some(self.expr(fr, v)?),
                    None => None,
                };
                Flow::Exit(*label, v)
            }
            Stmt::Block(b) => self.block(fr, b)?,
            Stmt::Switch { scrutinee, arms } => {
                let (it, v) = self
                    .expr(fr, scrutinee)?
                    .as_int()
                    .ok_or_else(|| Error::Malformed("a switch on a non-integer".into()))?;
                let mut seen = std::collections::HashSet::new();
                for c in arms.iter().flat_map(|a| &a.cases) {
                    if it.wrap(*c) != *c {
                        return malformed(format!("switch case {c} is not a {it:?}"));
                    }
                    // C refuses a case twice, where Rust would take the first
                    if !seen.insert(*c) {
                        return malformed(format!("switch case {c} twice"));
                    }
                }
                if arms.iter().filter(|a| a.default).count() > 1 {
                    return malformed("a switch with two defaults");
                }
                let arm = arms
                    .iter()
                    .find(|a| a.cases.contains(&v))
                    .or_else(|| arms.iter().find(|a| a.default))
                    .ok_or_else(|| Error::Malformed("a switch with no arm to take".into()))?;
                match self.block(fr, &arm.body)? {
                    // C's switch would fall into the next arm, or leave the switch, not the loop
                    Flow::Normal => return malformed("a switch arm falls through"),
                    Flow::Break => return malformed("a break inside a switch"),
                    flow => flow,
                }
            }
        })
    }

    fn cond(&mut self, fr: &mut Frame<'m>, e: &'m Expr) -> R<bool> {
        truth(self.expr(fr, e)?)
    }

    /// The address of place `p`, its indices evaluated and checked
    fn place(&mut self, fr: &mut Frame<'m>, p: &'m Place) -> R<Addr> {
        match p {
            Place::Local(l) => fr
                .binds
                .get(l.0 as usize)
                .cloned()
                .flatten()
                .ok_or_else(|| Error::Malformed(format!("local {} read before its let", l.0))),
            Place::Index(b, i) => {
                let mut at = self.place(fr, b)?;
                let i = self.index(fr, i)?;
                let n = match self.peek(&at)? {
                    Value::Array(vs) => vs.len(),
                    v => return malformed(format!("index into {v:?}")),
                };
                at.1.push(bounded(i, n)?);
                Ok(at)
            }
            Place::Field(b, j) => {
                let mut at = self.place(fr, b)?;
                match self.peek(&at)? {
                    Value::Tuple(vs) if (*j as usize) < vs.len() => {}
                    v => return malformed(format!("field {j} of {v:?}")),
                }
                at.1.push(*j as usize);
                Ok(at)
            }
        }
    }

    fn peek(&self, (slot, path): &Addr) -> R<&Value> {
        let mut v = &self.mem[*slot];
        for &k in path {
            v = child(v, k)?;
        }
        Ok(v)
    }

    fn index(&mut self, fr: &mut Frame<'m>, i: &'m Expr) -> R<(Int, i128)> {
        match self.expr(fr, i)? {
            Value::Int(i, v) => Ok((i, v)),
            v => malformed(format!("an index of {v:?}, not an integer")),
        }
    }

    /// The root and path of an expression that names a place or part of a constant, so a
    /// read copies only what it reads
    fn lvalue(&mut self, fr: &mut Frame<'m>, e: &'m Expr) -> R<Option<(Root<'i>, Vec<usize>)>> {
        Ok(match &e.kind {
            ExprKind::Local(l) => {
                let (slot, path) =
                    fr.binds
                        .get(l.0 as usize)
                        .cloned()
                        .flatten()
                        .ok_or_else(|| {
                            Error::Malformed(format!("local {} read before its let", l.0))
                        })?;
                Some((Root::Mem(slot), path))
            }
            ExprKind::Const(n) => {
                let it: &'i Interp<'m> = self.it;
                let v = it
                    .consts
                    .get(n.as_str())
                    .ok_or_else(|| Error::Malformed(format!("unknown constant {n}")))?;
                Some((Root::Const(v), Vec::new()))
            }
            ExprKind::Index(a, i) => match self.lvalue(fr, a)? {
                Some((root, mut path)) => {
                    let i = self.index(fr, i)?;
                    let n = match self.resolve(&root, &path)? {
                        Value::Array(vs) => vs.len(),
                        v => return malformed(format!("index into {v:?}")),
                    };
                    path.push(bounded(i, n)?);
                    Some((root, path))
                }
                None => None,
            },
            ExprKind::Field(b, j) => match self.lvalue(fr, b)? {
                Some((root, mut path)) => {
                    path.push(*j as usize);
                    Some((root, path))
                }
                None => None,
            },
            _ => None,
        })
    }

    /// Whether `e` is a chain of indices and fields over a local or constant
    fn is_lvalue(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Local(_) | ExprKind::Const(_) => true,
            ExprKind::Index(a, _) | ExprKind::Field(a, _) => self.is_lvalue(a),
            _ => false,
        }
    }

    fn resolve<'a>(&'a self, root: &Root<'a>, path: &[usize]) -> R<&'a Value> {
        let mut v = match root {
            Root::Mem(slot) => &self.mem[*slot],
            Root::Const(v) => *v,
        };
        for &k in path {
            v = child(v, k)?;
        }
        Ok(v)
    }

    /// Whether two types have the exact same [`Value::has_shape`] predicate
    fn same_shape(a: &Ty, b: &Ty) -> bool {
        match (a, b) {
            (Ty::Bool, Ty::Bool) | (Ty::Unit, Ty::Unit) => true,
            (Ty::Int(i), Ty::Int(j)) => i == j,
            (Ty::Array(_, m), Ty::Array(_, n)) => m == n,
            (Ty::Tuple(a), Ty::Tuple(b)) => a.len() == b.len(),
            _ => false,
        }
    }

    fn is_unit_compat(t: &Ty) -> bool {
        matches!(t, Ty::Unit) || matches!(t, Ty::Tuple(ts) if ts.is_empty())
    }

    fn expr(&mut self, fr: &mut Frame<'m>, mut e: &'m Expr) -> R<Value> {
        // between two calls the nested expressions take stack too, which an unoptimized
        // build spends freely
        self.stack_room()?;
        let outer_ty = &e.ty;
        // unwind Select chains iteratively so deep decision trees use constant stack while
        // preserving shape validation at every traversed Select node
        let mut mismatch_ty: Option<&'m Ty> = None;
        let mut saw_unit = false;
        while let ExprKind::Select(c, x, y) = &e.kind {
            if !Self::same_shape(&e.ty, outer_ty) {
                if Self::is_unit_compat(&e.ty) && Self::is_unit_compat(outer_ty) {
                    saw_unit = true;
                } else {
                    mismatch_ty.get_or_insert(&e.ty);
                }
            }
            e = if self.cond(fr, c)? { x } else { y };
        }
        let v = self.eval(fr, e)?;
        if !v.has_shape(&e.ty) {
            return malformed(format!("{v:?} for an expression of type {:?}", e.ty));
        }
        if !v.has_shape(outer_ty) {
            return malformed(format!("{v:?} for an expression of type {:?}", outer_ty));
        }
        if saw_unit && !v.has_shape(&Ty::Unit) {
            return malformed(format!("{v:?} for an expression of type {:?}", Ty::Unit));
        }
        if let Some(ty) = mismatch_ty
            && !v.has_shape(ty)
        {
            return malformed(format!("{v:?} for an expression of type {ty:?}"));
        }
        Ok(v)
    }

    fn eval(&mut self, fr: &mut Frame<'m>, e: &'m Expr) -> R<Value> {
        let int = e.ty.int();
        Ok(match &e.kind {
            ExprKind::Int(v) => {
                let i =
                    int.ok_or_else(|| Error::Malformed("an integer of no integer type".into()))?;
                if i.wrap(*v) != *v {
                    return malformed(format!("literal {v} is not a {i:?}"));
                }
                Value::Int(i, *v)
            }
            ExprKind::Bool(b) => Value::Bool(*b),
            ExprKind::Local(_) | ExprKind::Const(_) => match self.lvalue(fr, e)? {
                Some((root, path)) => self.resolve(&root, &path)?.clone(),
                None => unreachable!("a local or constant is an lvalue"),
            },
            ExprKind::Index(..) | ExprKind::Field(..) if self.is_lvalue(e) => {
                match self.lvalue(fr, e)? {
                    Some((root, path)) => self.resolve(&root, &path)?.clone(),
                    None => unreachable!("checked by is_lvalue"),
                }
            }
            ExprKind::Index(a, i) => {
                let a = self.expr(fr, a)?;
                let i = self.index(fr, i)?;
                match a {
                    Value::Array(mut vs) => {
                        let k = bounded(i, vs.len())?;
                        vs.swap_remove(k)
                    }
                    v => return malformed(format!("index into {v:?}")),
                }
            }
            ExprKind::Field(b, j) => match self.expr(fr, b)? {
                Value::Tuple(mut vs) if (*j as usize) < vs.len() => vs.swap_remove(*j as usize),
                v => return malformed(format!("field {j} of {v:?}")),
            },
            ExprKind::Unary(op, x) => unary(*op, self.expr(fr, x)?)?,
            ExprKind::Binary(..) => self.binary(fr, e)?,
            ExprKind::Intrinsic(k, args) => {
                let mut vs = Vec::with_capacity(args.len());
                for a in args {
                    vs.push(self.expr(fr, a)?);
                }
                intrinsic(*k, &vs)?
            }
            ExprKind::Cast(x) => {
                let to = int.ok_or_else(|| Error::Malformed("a cast to a non-integer".into()))?;
                cast(to, self.expr(fr, x)?)?
            }
            ExprKind::Call { func, args, sink } => self.call(fr, func, args, *sink)?,
            // a trace decoder's visitor calls go to the sink; the oracle checks the model's own
            // semantics, not the checker's runtime
            ExprKind::Host(f, xs) if f.is_visit() => {
                let mut vs = Vec::with_capacity(xs.len());
                for x in xs {
                    vs.push(self.expr(fr, x)?);
                }
                let sink = self.sink.as_deref_mut().ok_or_else(|| {
                    Error::Malformed(format!("{}: a visitor call without a sink", f.name()))
                })?;
                sink.visit(*f, &vs)?;
                Value::Unit
            }
            ExprKind::Host(f, xs) => {
                let args = xs.iter().map(|x| self.expr(fr, x)).collect::<R<Vec<_>>>()?;
                match (self.it.runtime, self.sink.as_deref_mut()) {
                    (Some(runtime), _) => runtime.call(*f, &args)?,
                    (None, Some(sink)) => sink.runtime(*f, &args)?,
                    (None, None) => {
                        return malformed(format!(
                            "rt::{}: the interpreter has no checker runtime",
                            f.name()
                        ));
                    }
                }
            }
            // the model's arena is the sink's, as only a host that keeps one can answer
            ExprKind::Arena(f, xs) => {
                let mut vs = Vec::with_capacity(xs.len());
                for x in xs {
                    vs.push(self.expr(fr, x)?);
                }
                let sink = self.sink.as_deref_mut().ok_or_else(|| {
                    Error::Malformed(format!("gm::{}: an arena call without a sink", f.name()))
                })?;
                sink.arena(*f, &vs)?
            }
            // the interpreter checks every pruned successor a module reports
            ExprKind::Sink(SinkCall::ChecksPruned) => {
                if !fr.f.sink {
                    return malformed(format!("{}: a sink call without a sink", fr.f.name));
                }
                Value::Bool(true)
            }
            ExprKind::Sink(SinkCall::Trace(ev)) => {
                let mut vs = Vec::new();
                for x in ev.operands() {
                    vs.push(self.expr(fr, x)?);
                }
                if !fr.f.sink {
                    return malformed(format!("{}: a sink call without a sink", fr.f.name));
                }
                let sink = self
                    .sink
                    .as_deref_mut()
                    .ok_or_else(|| Error::Malformed("a sink call without a sink".into()))?;
                Value::Bool(trace(sink, ev, &vs)?)
            }
            ExprKind::Sink(s) => {
                let v = match s {
                    SinkCall::Emit(x) | SinkCall::Pruned(x) => Some(self.expr(fr, x)?),
                    _ => None,
                };
                if !fr.f.sink {
                    return malformed(format!("{}: a sink call without a sink", fr.f.name));
                }
                let sink = self
                    .sink
                    .as_deref_mut()
                    .ok_or_else(|| Error::Malformed("a sink call without a sink".into()))?;
                match (s, v) {
                    (SinkCall::Generated, _) => sink.generated(),
                    (SinkCall::Overflow, _) => sink.overflow(),
                    (SinkCall::Emit(_), Some(v)) => sink.emit(v),
                    (SinkCall::Pruned(_), Some(Value::Int(_, c))) => {
                        sink.pruned(u32::try_from(c).map_err(|_| {
                            Error::Malformed(format!("a pruned state's code {c} is not a u32"))
                        })?)
                    }
                    (SinkCall::Pruned(_), Some(_)) => {
                        return malformed(format!(
                            "{}: a pruned state's code that is not an integer",
                            fr.f.name
                        ));
                    }
                    (SinkCall::Emit(_) | SinkCall::Pruned(_), None) => {
                        unreachable!("evaluated above")
                    }
                    (SinkCall::Trace(_) | SinkCall::ChecksPruned, _) => {
                        unreachable!("matched above")
                    }
                }
                Value::Unit
            }
            ExprKind::Select(..) => {
                unreachable!("ExprKind::Select chains are unwound iteratively in expr")
            }
            ExprKind::Array(parts) => {
                let mut vs = Vec::with_capacity(parts.len());
                for p in parts {
                    vs.push(self.expr(fr, p)?);
                }
                Value::Array(vs)
            }
            ExprKind::Fill(v) => {
                let (_, n) =
                    e.ty.array()
                        .ok_or_else(|| Error::Malformed("a fill of a non-array".into()))?;
                let v = self.expr(fr, v)?;
                Value::Array(vec![v; n as usize])
            }
            ExprKind::Tuple(parts) if parts.is_empty() => Value::Unit,
            ExprKind::Tuple(parts) => {
                let mut vs = Vec::with_capacity(parts.len());
                for p in parts {
                    vs.push(self.expr(fr, p)?);
                }
                Value::Tuple(vs)
            }
            ExprKind::Block { label, body } => match self.block(fr, body)? {
                Flow::Exit(l, Some(v)) if l == *label => {
                    if !v.has_type(&e.ty) {
                        return malformed(format!("a block's value {v:?} for a {:?}", e.ty));
                    }
                    v
                }
                Flow::Exit(l, None) if l == *label => {
                    return malformed("an exit without a value from a value block");
                }
                Flow::Normal => return malformed("a value block ends without an exit"),
                other => return crossing(other),
            },
        })
    }

    /// The value of the binary expression `e`. Its left operands are unwound iteratively, so a
    /// long sum or conjunction, one term per member of a universe, uses constant stack while
    /// every operator on the way still evaluates left to right and checks its value's shape
    fn binary(&mut self, fr: &mut Frame<'m>, e: &'m Expr) -> R<Value> {
        let mut spine = Vec::new();
        let mut first = e;
        while let ExprKind::Binary(op, l, r) = &first.kind {
            spine.push((*op, &**r, &first.ty));
            first = l;
        }
        let mut v = self.expr(fr, first)?;
        for (op, r, ty) in spine.into_iter().rev() {
            v = match op {
                BinOp::And | BinOp::Or => {
                    let a = truth(v)?;
                    // short-circuit
                    Value::Bool(if a == (op == BinOp::Or) {
                        a
                    } else {
                        self.cond(fr, r)?
                    })
                }
                _ => binary(op, v, self.expr(fr, r)?)?,
            };
            if !v.has_shape(ty) {
                return malformed(format!("{v:?} for an expression of type {ty:?}"));
            }
        }
        Ok(v)
    }

    fn call(&mut self, fr: &mut Frame<'m>, name: &str, args: &'m [Arg], sink: bool) -> R<Value> {
        let it: &'i Interp<'m> = self.it;
        let f: &'m Func = it
            .funcs
            .get(name)
            .copied()
            .ok_or_else(|| Error::Malformed(format!("call of unknown function {name}")))?;
        if args.len() != f.params.len() || sink != f.sink || (sink && !fr.f.sink) {
            return malformed(format!("a call of {name} that does not fit its signature"));
        }
        let mark = self.mem.len();
        let mut addrs = Vec::with_capacity(args.len());
        // arguments are evaluated left to right, as Rust does
        for (a, p) in args.iter().zip(&f.params) {
            addrs.push(Some(match (a, p.pass) {
                (Arg::Value(x), Pass::Value | Pass::Ref) => {
                    let v = self.expr(fr, x)?;
                    self.mem.push(v);
                    (self.mem.len() - 1, Vec::new())
                }
                (Arg::Place(pl), Pass::RefMut) if shared_root(fr, pl) => {
                    return malformed(format!("{name}: &mut through a shared reference"));
                }
                (Arg::Place(pl), Pass::Ref | Pass::RefMut) => self.place(fr, pl)?,
                (Arg::Place(pl), Pass::Value) => {
                    let at = self.place(fr, pl)?;
                    let v = self.read(&at)?;
                    self.mem.push(v);
                    (self.mem.len() - 1, Vec::new())
                }
                (Arg::Value(_), Pass::RefMut) => {
                    return malformed(format!("{name}: a value for a &mut parameter"));
                }
            }));
        }
        let v = self.invoke(f, addrs)?;
        self.mem.truncate(mark);
        Ok(v)
    }
}

/// The boolean a condition's value holds
fn truth(v: Value) -> R<bool> {
    match v {
        Value::Bool(b) => Ok(b),
        v => malformed(format!("a condition of {v:?}")),
    }
}

/// `a op b` for an operator that evaluates both operands (none of `&&` and `||`), as a run
/// computes it
pub(crate) fn binary(op: BinOp, a: Value, b: Value) -> R<Value> {
    if op.is_cmp() {
        if ty_of(&a) != ty_of(&b) {
            return malformed(format!("{op:?} of {a:?} and {b:?}"));
        }
        let ord = compare(&a, &b)?;
        return Ok(Value::Bool(match op {
            BinOp::Eq => ord.is_eq(),
            BinOp::Ne => ord.is_ne(),
            BinOp::Lt => ord.is_lt(),
            BinOp::Le => ord.is_le(),
            BinOp::Gt => ord.is_gt(),
            _ => ord.is_ge(),
        }));
    }
    match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => Ok(Value::Bool(match op {
            BinOp::BitAnd => x & y,
            BinOp::BitOr => x | y,
            BinOp::BitXor => x ^ y,
            _ => return malformed(format!("{op:?} of bools")),
        })),
        (Value::Int(i, x), Value::Int(j, y)) => {
            if matches!(op, BinOp::Shl | BinOp::Shr) {
                return Ok(shift(op == BinOp::Shr, i, x, y));
            }
            if i != j {
                return malformed(format!("{op:?} of a {i:?} and a {j:?}"));
            }
            arith(op, i, x, y)
        }
        (a, b) => malformed(format!("{op:?} of {a:?} and {b:?}")),
    }
}

/// `op x`, as a run computes it
pub(crate) fn unary(op: UnOp, x: Value) -> R<Value> {
    Ok(match (op, x) {
        (UnOp::Not, Value::Bool(b)) => Value::Bool(!b),
        (UnOp::BitNot, Value::Int(i, v)) => Value::int(i, !v),
        (UnOp::Neg, Value::Int(i, v)) => Value::int(i, v.wrapping_neg()),
        (op, v) => return malformed(format!("{op:?} of {v:?}")),
    })
}

/// Hands `sink` the trace event `ev` of the operand values `vs`, whether it stops the walk
fn trace(sink: &mut dyn Sink, ev: &TraceEvent, vs: &[Value]) -> R<bool> {
    let bad = || Error::Malformed(format!("{}: operands of the wrong kinds", ev.name()));
    let int = |k: usize| match vs.get(k) {
        Some(Value::Int(_, v)) => Ok(*v),
        _ => Err(bad()),
    };
    let slot = || u32::try_from(int(0)?).map_err(|_| bad());
    let words = |k: usize| -> R<Vec<u64>> {
        match vs.get(k) {
            Some(Value::Array(xs)) => xs
                .iter()
                .map(|x| match x {
                    Value::Int(Int::U64, w) => Ok(*w as u64),
                    _ => Err(bad()),
                })
                .collect(),
            _ => Err(bad()),
        }
    };
    match ev {
        TraceEvent::Kept { .. } => {
            let state = words(2)?;
            sink.trace(Event::Kept {
                slot: slot()?,
                copies: u32::try_from(int(1)?).map_err(|_| bad())?,
                state: &state,
            })
        }
        TraceEvent::Overflow { .. } => {
            let cursor = words(3)?;
            let Some(Value::Bool(check)) = vs.get(2) else {
                return Err(bad());
            };
            sink.trace(Event::Overflow {
                slot: slot()?,
                site: int(1)? as u64,
                check: *check,
                cursor: &cursor,
            })
        }
        TraceEvent::Pruned { .. } => {
            let cursor = words(2)?;
            sink.trace(Event::Pruned {
                slot: slot()?,
                code: u32::try_from(int(1)?).map_err(|_| bad())?,
                cursor: &cursor,
            })
        }
        TraceEvent::Build { .. } => {
            let u32_at = |k: usize| u32::try_from(int(k)?).map_err(|_| bad());
            let (cursor, state) = (words(5)?, words(6)?);
            let outcome =
                Outcome::of_event(u32_at(2)?, u32_at(3)?, int(4)? as u64).ok_or_else(|| {
                    Error::Malformed(format!("{}: an outcome no walk reports", ev.name()))
                })?;
            sink.trace(Event::Build {
                slot: slot()?,
                copies: u32_at(1)?,
                outcome,
                cursor: &cursor,
                state: &state,
            })
        }
    }
}

/// `x as to`, as a run computes it
pub(crate) fn cast(to: Int, x: Value) -> R<Value> {
    Ok(match x {
        Value::Int(_, v) => Value::int(to, v),
        Value::Bool(b) => Value::Int(to, i128::from(b)),
        v => return malformed(format!("a cast of {v:?}")),
    })
}

/// An address in a new frame, which tells how deep the stack is
#[inline(never)]
fn stack_addr() -> usize {
    let probe = 0u8;
    std::hint::black_box(&probe) as *const u8 as usize
}

/// Whether place `p` lies behind a shared reference, which nothing may write through
fn shared_root(fr: &Frame<'_>, p: &Place) -> bool {
    match p {
        Place::Local(l) => fr.shared.get(l.0 as usize).copied().unwrap_or(false),
        Place::Index(b, _) | Place::Field(b, _) => shared_root(fr, b),
    }
}

/// A `break`, `continue`, `return` or exit to another label reaching a labeled block, which a
/// C-family backend's lambda would not let it leave
fn crossing<T>(flow: Flow) -> R<T> {
    malformed(match flow {
        Flow::Break | Flow::Continue => "a break or continue crosses a labeled block",
        Flow::Return(_) => "a return crosses a labeled block",
        Flow::Exit(..) => "an exit past the innermost labeled block",
        Flow::Normal => unreachable!("not a crossing"),
    })
}

fn child(v: &Value, k: usize) -> R<&Value> {
    match v {
        Value::Array(vs) | Value::Tuple(vs) => vs
            .get(k)
            .ok_or_else(|| Error::Malformed("a path past its value".into())),
        _ => malformed("a path into a scalar"),
    }
}

/// Index `x` of type `i` into an array of `n`. A u128 above i128::MAX is negative here, as its
/// twin, and so out of range as its value is
fn bounded((i, x): (Int, i128), n: usize) -> R<usize> {
    match usize::try_from(x) {
        Ok(k) if k < n => Ok(k),
        _ => {
            let shown = match i {
                Int::U128 => (x as u128).to_string(),
                _ => x.to_string(),
            };
            Err(Error::Panic(format!(
                "index out of bounds: the len is {n} but the index is {shown}"
            )))
        }
    }
}

/// A value's type, as far as the value shows it; an empty array's element type is unknown
/// and given as Unit
fn ty_of(v: &Value) -> Ty {
    match v {
        Value::Bool(_) => Ty::Bool,
        Value::Int(i, _) => Ty::Int(*i),
        Value::Array(vs) => Ty::Array(
            Box::new(vs.first().map(ty_of).unwrap_or(Ty::Unit)),
            vs.len() as u64,
        ),
        Value::Tuple(vs) => Ty::Tuple(vs.iter().map(ty_of).collect()),
        Value::Unit => Ty::Unit,
    }
}

/// `x` of type `i` as an ordered number: u128's twins above i128::MAX order above it
fn key(i: Int, x: i128) -> (bool, i128) {
    if i == Int::U128 {
        let u = x as u128;
        (u > i128::MAX as u128, (u & i128::MAX as u128) as i128)
    } else {
        (false, x)
    }
}

/// Rust's ordering of two values of one type; arrays and tuples lexicographically
fn compare(a: &Value, b: &Value) -> R<std::cmp::Ordering> {
    Ok(match (a, b) {
        (Value::Bool(x), Value::Bool(y)) => x.cmp(y),
        (Value::Int(i, x), Value::Int(_, y)) => key(*i, *x).cmp(&key(*i, *y)),
        (Value::Array(xs), Value::Array(ys)) | (Value::Tuple(xs), Value::Tuple(ys)) => {
            for (x, y) in xs.iter().zip(ys) {
                let o = compare(x, y)?;
                if o.is_ne() {
                    return Ok(o);
                }
            }
            xs.len().cmp(&ys.len())
        }
        (Value::Unit, Value::Unit) => std::cmp::Ordering::Equal,
        _ => return malformed(format!("a comparison of {a:?} and {b:?}")),
    })
}

/// The bits of `x` of type `i`, zero-extended
fn ubits(i: Int, x: i128) -> u128 {
    let u = x as u128;
    if i.bits() == 128 {
        u
    } else {
        u & ((1u128 << i.bits()) - 1)
    }
}

/// `x << n` or `x >> n` for `x` of type `i`, the amount (of any integer type) masked to the
/// width as Rust's release builds mask it
fn shift(right: bool, i: Int, x: i128, n: i128) -> Value {
    let n = (n as u32) & (i.bits() - 1);
    let v = if !right {
        x.wrapping_shl(n)
    } else if i.signed() {
        x >> n
    } else {
        (ubits(i, x) >> n) as i128
    };
    Value::int(i, v)
}

/// Integer `x op y`, both of type `i`
fn arith(op: BinOp, i: Int, x: i128, y: i128) -> R<Value> {
    Ok(Value::int(
        i,
        match op {
            BinOp::Add => x.wrapping_add(y),
            BinOp::Sub => x.wrapping_sub(y),
            BinOp::Mul => x.wrapping_mul(y),
            BinOp::Div | BinOp::Rem => {
                divisible(i, x, y)?;
                match (op, i.signed()) {
                    (BinOp::Div, true) => x / y,
                    (BinOp::Div, false) => (ubits(i, x) / ubits(i, y)) as i128,
                    (_, true) => x % y,
                    (_, false) => (ubits(i, x) % ubits(i, y)) as i128,
                }
            }
            BinOp::BitAnd => x & y,
            BinOp::BitOr => x | y,
            BinOp::BitXor => x ^ y,
            _ => return malformed(format!("{op:?} of integers")),
        },
    ))
}

/// What Rust panics on before it divides `x` by `y`, even in a release build
fn divisible(i: Int, x: i128, y: i128) -> R<()> {
    if y == 0 {
        return Err(Error::Panic("attempt to divide by zero".into()));
    }
    if i.signed() && y == -1 && x == i.min() {
        return Err(Error::Panic("attempt to divide with overflow".into()));
    }
    Ok(())
}

/// An intrinsic of `args`, as a run computes it
pub(crate) fn intrinsic(k: Intrinsic, args: &[Value]) -> R<Value> {
    let ints: Vec<(Int, i128)> = args
        .iter()
        .map(|a| {
            a.as_int()
                .ok_or_else(|| Error::Malformed(format!("{k:?} of {a:?}")))
        })
        .collect::<R<_>>()?;
    let arity = match k {
        Intrinsic::Abs
        | Intrinsic::CountOnes
        | Intrinsic::TrailingZeros
        | Intrinsic::LeadingZeros
        | Intrinsic::ReverseBits => 1,
        _ => 2,
    };
    if ints.len() != arity {
        return malformed(format!("{k:?} with {} arguments", ints.len()));
    }
    let (i, x) = ints[0];
    let same = || -> R<i128> {
        let (j, y) = ints[1];
        if i != j {
            return malformed(format!("{k:?} of a {i:?} and a {j:?}"));
        }
        Ok(y)
    };
    let count = |n: u32| Value::Int(Int::U32, i128::from(n));
    Ok(match k {
        Intrinsic::WrappingShl | Intrinsic::WrappingShr => {
            let (j, n) = ints[1];
            if j != Int::U32 {
                return malformed(format!("{k:?} by a {j:?}"));
            }
            shift(k == Intrinsic::WrappingShr, i, x, n)
        }
        Intrinsic::DivEuclid | Intrinsic::RemEuclid => {
            let y = same()?;
            divisible(i, x, y)?;
            if !i.signed() {
                let (a, b) = (ubits(i, x), ubits(i, y));
                let v = if k == Intrinsic::DivEuclid {
                    a / b
                } else {
                    a % b
                };
                return Ok(Value::int(i, v as i128));
            }
            let (q, r) = (x / y, x % y);
            Value::int(
                i,
                match (k, r < 0) {
                    (Intrinsic::DivEuclid, true) if y > 0 => q - 1,
                    (Intrinsic::DivEuclid, true) => q + 1,
                    (Intrinsic::DivEuclid, false) => q,
                    // |y| may be i128::MIN, so the sum wraps, as Rust's does
                    (_, true) => r.wrapping_add(y.wrapping_abs()),
                    (_, false) => r,
                },
            )
        }
        Intrinsic::Min | Intrinsic::Max => {
            let y = same()?;
            let pick_y = if k == Intrinsic::Min {
                key(i, y) < key(i, x)
            } else {
                key(i, y) > key(i, x)
            };
            Value::Int(i, if pick_y { y } else { x })
        }
        Intrinsic::Abs => {
            if !i.signed() {
                return malformed(format!("abs of a {i:?}"));
            }
            Value::int(i, x.wrapping_abs())
        }
        Intrinsic::CountOnes => count(ubits(i, x).count_ones()),
        Intrinsic::TrailingZeros => count(ubits(i, x).trailing_zeros().min(i.bits())),
        Intrinsic::LeadingZeros => count(ubits(i, x).leading_zeros() - (128 - i.bits())),
        // reversing all 128 bits leaves the width's reversal in its top bits
        Intrinsic::ReverseBits => {
            Value::int(i, (ubits(i, x).reverse_bits() >> (128 - i.bits())) as i128)
        }
    })
}

#[cfg(test)]
mod tests {
    use super::{Error, Interp, Value};
    use crate::build::ModuleBuilder;
    use crate::ir::{BinOp, Block, Expr, ExprKind, Func, Int, Stmt, Ty};

    /// Which operand of each binary expression holds the next one
    #[derive(Clone, Copy)]
    enum Nest {
        Left,
        Right,
    }

    fn u32_lit(v: i128) -> Expr {
        Expr {
            ty: Ty::Int(Int::U32),
            kind: ExprKind::Int(v),
        }
    }

    fn bool_lit(b: bool) -> Expr {
        Expr {
            ty: Ty::Bool,
            kind: ExprKind::Bool(b),
        }
    }

    /// `op` over `first` and `n` copies of `term`
    fn chain(op: BinOp, first: Expr, term: &Expr, n: usize, nest: Nest) -> Expr {
        (0..n).fold(first, |acc, _| {
            let ty = acc.ty.clone();
            let (l, r) = match nest {
                Nest::Left => (acc, term.clone()),
                Nest::Right => (term.clone(), acc),
            };
            Expr {
                ty,
                kind: ExprKind::Binary(op, Box::new(l), Box::new(r)),
            }
        })
    }

    /// `e` as the interpreter evaluates it on a thread of 512 KiB
    fn eval(e: Expr) -> Result<Value, Error> {
        let mut module = ModuleBuilder::new().finish().unwrap();
        module.funcs.push(Func {
            name: "f".into(),
            params: Vec::new(),
            sink: false,
            ret: e.ty.clone(),
            locals: Vec::new(),
            labels: 0,
            body: Block {
                stmts: vec![Stmt::Return(Some(e))],
            },
        });
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(512 << 10)
                .spawn_scoped(s, || Interp::new(&module).unwrap().call("f", &mut [], None))
                .unwrap()
                .join()
                .unwrap()
        })
    }

    #[test]
    fn left_nested_operators_use_constant_stack() {
        const N: usize = 8192;
        // the deep trees are built and dropped on a stack of their own
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(|| {
                let sum = |nest| chain(BinOp::Add, u32_lit(5), &u32_lit(3), N, nest);
                let total = Value::Int(Int::U32, 5 + 3 * N as i128);
                assert_eq!(eval(sum(Nest::Left)), Ok(total));
                // the guard still ends a nest that recurses
                assert_eq!(eval(sum(Nest::Right)), Err(Error::OutOfFuel));

                let and =
                    |first| chain(BinOp::And, bool_lit(first), &bool_lit(true), N, Nest::Left);
                assert_eq!(eval(and(true)), Ok(Value::Bool(true)));
                assert_eq!(eval(and(false)), Ok(Value::Bool(false)));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn a_left_spine_keeps_order_short_circuits_and_shapes() {
        let fault = Expr {
            ty: Ty::Bool,
            kind: ExprKind::Binary(
                BinOp::Eq,
                Box::new(chain(BinOp::Div, u32_lit(1), &u32_lit(0), 1, Nest::Left)),
                Box::new(u32_lit(0)),
            ),
        };
        let joined = |op, l: Expr, r: &Expr| chain(op, l, r, 1, Nest::Left);
        // (FALSE && fault) || TRUE skips the fault; (TRUE && fault) || TRUE reaches it first
        let skipped = joined(BinOp::And, bool_lit(false), &fault);
        assert_eq!(
            eval(joined(BinOp::Or, skipped, &bool_lit(true))),
            Ok(Value::Bool(true))
        );
        let reached = joined(BinOp::And, bool_lit(true), &fault);
        assert_eq!(
            eval(joined(BinOp::Or, reached, &bool_lit(true))),
            Err(Error::Panic("attempt to divide by zero".into()))
        );
        // (10 - 4) - 3, not 10 - (4 - 3)
        let sub = joined(BinOp::Sub, u32_lit(10), &u32_lit(4));
        assert_eq!(
            eval(joined(BinOp::Sub, sub, &u32_lit(3))),
            Ok(Value::Int(Int::U32, 3))
        );
        // an inner operator whose value is not of its type
        let mut wrong = joined(BinOp::Add, u32_lit(1), &u32_lit(1));
        wrong.ty = Ty::Int(Int::U64);
        let mut outer = joined(BinOp::Add, wrong, &u32_lit(1));
        outer.ty = Ty::Int(Int::U32);
        assert!(matches!(eval(outer), Err(Error::Malformed(_))));
    }
}
