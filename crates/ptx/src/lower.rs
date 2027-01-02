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
//! bounds) sets the flag of a [`Trap`], as does code Rust would not reach. A 128-bit integer is a
//! pair of 64-bit registers ([`wide`](crate::wide)). A bool is a predicate. Control flow maps
//! one to one onto labels and branches; after a jump the body drops what follows up to the
//! next label, so an expression may diverge part way
//!
//! [`translate`] inlines a function at the end of a kernel's body, and [`translate_out`] also
//! returns what it left in its `&mut` parameters. Nothing ends a launch: each returns its
//! [`Trap`], with which the kernel records that the state has no answer and keeps what its earlier
//! levels found ([`Trap::settle`]). A device function returns its flag after its value, and its
//! caller traps on it. Where each part lives:
//!
//! - `layout.rs`: the register class, size, offsets and bytes of each type
//! - `value.rs`: values in registers, and as words across a device call
//! - `place.rs`: locals, and the places inside them that expressions read and write
//! - `expr.rs` and `arith.rs`: expressions, and the integer semantics above
//! - `control.rs`: statements, loops, labels and switches
//! - `call.rs`: calls, and the events a walk sends its sink
//! - `sink.rs`: what a kernel plugs in to take those events
//! - `trap.rs`: the flag a trap sets, and what heeds it

mod arith;
mod call;
mod control;
mod expr;
pub(crate) mod layout;
mod place;
mod sink;
mod trap;
mod value;

use std::collections::{BTreeSet, HashMap};

use warpspec_lir::analysis::{CallMode, call_modes, in_memory, leaf_count};
use warpspec_lir::ir::{Const, Func, Module, Pass, Ty};

use crate::isa::{Body, Class, Data, Function, Inst, Kind, Sym};
use crate::wide::{self, Helper};
use layout::{const_bytes, size_align};
use place::{Loc, Vars};
pub(crate) use sink::{Output, PrunedCodes, Sink, TraceArgs, TraceSink, fold_first_failure};
pub(crate) use trap::Trap;
pub(crate) use value::Val;
use value::{pack, registers, unpack, word_count};

pub(crate) type R<T> = Result<T, String>;

/// Elements times leaves up to which an array read through an unknown index stays in registers
/// and is picked with selects
const PICK_LIMIT: u64 = 16;

/// Scalars up to which a local may live in registers
const VARS_LIMIT: u64 = 1 << 16;

/// Budget for the register arguments and result of one private device call
const CALL_WORDS: usize = 64;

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
            let (v, trap) = translate(cx, self, &mut body, f, args, None)?;
            let words = pack(&mut body, &v);
            let mut regs: Vec<_> = words.into_iter().map(|r| (r, 0)).collect();
            regs.push((body.imm(Class::B64, 0), 1));
            let rets = trap.settle(&mut body, &regs, |_| {});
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

/// A loop around the code being translated
struct Loop {
    /// Where `continue` goes
    next: u32,
    /// Where `break` goes
    exit: u32,
    /// Whether its body has a `continue`, so something goes to `next`
    continues: bool,
}

/// One function being translated, the entry or one inlined into it
struct Frame<'m> {
    f: &'m Func,
    mem: Vec<bool>,
    locals: Vec<Option<Loc>>,
    /// Per local, whether it names a place behind a shared reference, which nothing may write
    shared: Vec<bool>,
    labels: HashMap<u32, (u32, Option<Loc>)>,
    loops: Vec<Loop>,
    ret: u32,
    ret_loc: Option<Loc>,
}

/// Translates `f` into `b`, with its parameters bound to `args` (a
/// reference parameter reads the value's registers, which the caller must not change while
/// it runs) and, for a function that takes the sink, `sink`; gives its return value and whether it
/// trapped, where Rust panics, which leaves nothing to read in the value
pub(crate) fn translate<'m>(
    cx: &ModuleCx<'m>,
    data: &mut DataSet,
    b: &mut Body,
    f: &'m Func,
    args: Vec<Val>,
    sink: Option<&dyn Sink>,
) -> R<(Val, Trap)> {
    translate_out(cx, data, b, f, args, sink.map(Output::Successors)).map(|(v, _, trap)| (v, trap))
}

/// [`translate`], also giving the value each `&mut` parameter holds when `f` returns, in
/// the parameters' order: what a caller reads back from `build(s, &mut t, k, &mut it)`
pub(crate) fn translate_out<'m>(
    cx: &ModuleCx<'m>,
    data: &mut DataSet,
    b: &mut Body,
    f: &'m Func,
    args: Vec<Val>,
    sink: Option<Output<'_>>,
) -> R<(Val, Vec<Val>, Trap)> {
    let trap = Trap::new(b);
    let mut t = Tr {
        cx,
        data,
        b,
        frames: Vec::new(),
        sink,
        trap,
    };
    let (v, outs) = (t.entry(f, args)).map_err(|e| format!("{}: {e}", f.name))?;
    Ok((v, outs, t.trap))
}

struct Tr<'a, 'm> {
    cx: &'a ModuleCx<'m>,
    data: &'a mut DataSet,
    b: &'a mut Body,
    frames: Vec<Frame<'m>>,
    sink: Option<Output<'a>>,
    trap: Trap,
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
        if f.ret != Ty::Unit {
            self.trap.always(self.b);
        }
        let ret = self.frame().ret;
        self.b.goto(ret);
    }

    fn frame(&self) -> &Frame<'m> {
        self.frames.last().expect("a frame")
    }

    fn frame_mut(&mut self) -> &mut Frame<'m> {
        self.frames.last_mut().expect("a frame")
    }
}
