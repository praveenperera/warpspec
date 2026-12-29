//! WebGPU source for verified packed models. A shader exposes BFS, symmetry and the
//! verifier's trace walks through the storage layouts in `wgsl/bfs.wgsl` and `wgsl/trace.wgsl`.
//! Recursive calls and overlapping mutable pointer arguments require a CPU backend.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

use crate::build::{block_diverges, func_has_sink_pruned, reachable_stmts, visit_reachable};
use crate::gpu::{self, Blocker, Capabilities, EntryPoint, IntegerLimit, PrunedCoverage, Reducer};
use crate::ir::{
    Arg, Arm, BinOp, Block, ConstVal, Expr, ExprKind, Func, Int, Intrinsic, Label, Local, Module,
    Pass, Place, SinkCall, Stmt, Ty, UnOp,
};
use crate::meta::{ModelMeta, Pruned};
use crate::verify::{CPU_ONLY_FNS, GpuModule, Purpose};

const DIALECT: crate::Dialect = crate::Dialect::Wgsl;
type Result<T> = std::result::Result<T, Blocker>;

/// WebGPU shader features that the host can opt into.
#[derive(Clone, Copy, Debug, Default)]
pub struct Options {
    /// Require the WebGPU `subgroups` device feature. Workgroup reduction is used by default.
    pub subgroups: bool,
}

/// Emit WGSL with an explicit device feature selection.
pub fn emit_with<P: Purpose>(module: &GpuModule<P>, options: Options) -> Result<String> {
    emit_model(module, "model", DIALECT.integer_limit(), options).map(|(source, _, _)| source)
}

fn unsupported(reason: impl std::fmt::Display) -> Blocker {
    Blocker::construct(DIALECT.backend(), reason)
}

macro_rules! helpers {
    ($($variant:ident => $name:literal),+ $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
        enum Helper { $($variant),+ }

        impl Helper {
            const ALL: &'static [Self] = &[$(Self::$variant),+];

            fn name(self) -> &'static str {
                match self { $(Self::$variant => $name),+ }
            }
        }
    };
}

helpers! {
    Add => "ws_add",
    Sub => "ws_sub",
    Mul => "ws_mul",
    Shl => "ws_shl",
    Shr => "ws_shr",
    Sar => "ws_sar",
    UCmp => "ws_ucmp",
    ICmp => "ws_icmp",
    UDivRem => "ws_udivrem",
    IDivRem => "ws_idivrem",
    IDivRemEuclid => "ws_idivrem_euclid",
    Ctz => "ws_ctz",
    Clz => "ws_clz",
    Popcount => "ws_popcount",
    Reverse => "ws_reverse",
    FromU32 => "ws_from_u32",
    FromI32 => "ws_from_i32",
    ToU32 => "ws_to_u32",
    ToI32 => "ws_to_i32",
}

#[derive(Default)]
struct WgslHelpers(BTreeSet<Helper>);

impl WgslHelpers {
    fn require(&mut self, helper: Helper) {
        use Helper::*;
        let deps: &[Helper] = match helper {
            ICmp => &[UCmp],
            UDivRem => &[Shl, Shr, Sub, UCmp],
            IDivRem => &[UDivRem, Sub],
            IDivRemEuclid => &[IDivRem, Add, Sub],
            _ => &[],
        };
        if self.0.insert(helper) {
            for &dep in deps {
                self.require(dep);
            }
        }
    }

    fn write(&self, out: &mut String) {
        // Sections of the static prelude follow Helper::ALL.
        let mut sections = include_str!("../wgsl/prelude.wgsl").split("\n// ---\n");
        out.push_str(sections.next().unwrap_or_default());
        for (helper, source) in Helper::ALL.iter().zip(sections) {
            if self.0.contains(helper) {
                out.push_str(source);
            }
        }
    }
}

pub(crate) fn emit_model<P: Purpose>(
    m: &GpuModule<P>,
    name: &str,
    requested: IntegerLimit,
    options: Options,
) -> Result<(String, ModelMeta, Capabilities)> {
    let limit = requested.min(DIALECT.integer_limit());
    let meta = gpu::metadata(m, name, DIALECT)?;
    if P::VERDICT {
        gpu::check_search_limits(&meta, limit)?;
        if meta.liveness.is_some() {
            return Err(Blocker::new(
                gpu::Kind::Liveness,
                "the WebGPU kernels support safety checks only",
                "check liveness on the CPU",
            ));
        }
    } else {
        gpu::check_widths(&meta, limit)?;
    }
    if m.meta.words == 0 {
        return Err(unsupported("a zero-word state"));
    }
    let entries = gpu::entry_points(m).map_err(unsupported)?;
    let famw = m.shape().map_or(1, |s| s.famw);
    layout(&Ty::Array(Box::new(Ty::Int(Int::U64)), famw))?;
    let mut emitter = Emitter::new(m, famw);
    let mut emitted = HashSet::new();
    let mut active = HashSet::new();
    let search = m
        .func(EntryPoint::Successors.name())
        .ok_or_else(|| unsupported("missing successors"))?;
    let mut funcs = Vec::new();
    order(m, search, &mut emitted, &mut active, &mut funcs)?;
    let emits_pruned = funcs.iter().any(|f| func_has_sink_pruned(f));
    for f in m
        .all_funcs()
        .filter(|f| !CPU_ONLY_FNS.contains(&f.name.as_str()))
    {
        order(m, f, &mut emitted, &mut active, &mut funcs)?;
    }
    let pruned = match (
        &meta.pruned,
        m.shape().is_some_and(|s| s.pruned),
        emits_pruned,
    ) {
        (Pruned::None, false, false) => PrunedCoverage::NotRequired,
        (Pruned::Skipped, false, false) => PrunedCoverage::Skipped,
        (Pruned::Checked(_), true, _) => PrunedCoverage::Checked,
        _ => return Err(Blocker::pruned_checks(DIALECT.backend())),
    };
    let mut model = String::new();
    for (i, c) in m.consts.iter().enumerate() {
        let ty = emitter.ty(&c.ty)?;
        let value = emitter.constant(&c.ty, &c.value)?;
        writeln!(model, "const m_c{i}: {ty} = {value};").unwrap();
    }
    for f in funcs {
        FnEmitter::new(&mut emitter, f).write(&mut model)?;
    }
    for &entry in &entries {
        let name = entry.name();
        let f = m
            .func(name)
            .ok_or_else(|| unsupported(format_args!("missing {name}")))?;
        let (params, args) = emitter.signature(f)?;
        let ret = emitter.return_type(&f.ret)?;
        writeln!(
            model,
            "fn {name}({params}){ret} {{ return {}({args}); }}",
            emitter.name(name)
        )
        .unwrap();
    }
    let mut out = String::new();
    if options.subgroups {
        out.push_str("enable subgroups;\n");
    }
    warpspec_abi::codegen::emit_wgsl_consts(&mut out, m.meta.words)
        .map_err(|_| unsupported("state width exceeds WGSL indexing"))?;
    writeln!(
        out,
        "const WS_CHECK_DEADLOCK: bool = {};",
        m.meta.check_deadlock
    )
    .unwrap();
    writeln!(
        out,
        "const WS_PRUNED_CHECK: u32 = {}u;",
        m.meta.pruned_property
    )
    .unwrap();
    writeln!(
        out,
        "const WS_TRUNCATION: u32 = {}u;",
        m.meta.pruned_truncated
    )
    .unwrap();
    writeln!(
        out,
        "const WS_TRACED_KEPT: u32 = {}u;",
        warpspec_abi::TracedBuild::Kept.as_wire()
    )
    .unwrap();
    writeln!(out, "const WS_FAMW: u32 = {famw}u;").unwrap();
    // The BFS counters, dense keys and table growth use these families independently of LIR.
    emitter
        .helpers
        .0
        .extend([Helper::Add, Helper::Shr, Helper::UCmp]);
    emitter.helpers.write(&mut out);
    let cursor = if famw == m.meta.words {
        "State"
    } else {
        "array<WsWord, WS_FAMW>"
    };
    writeln!(out, "alias WsCursor = {cursor};").unwrap();
    out.push_str(&emitter.structs);
    out.push_str(&model);
    if options.subgroups {
        out.push_str(SUBGROUP_FLUSH);
    } else {
        out.push_str("fn ws_flush(lane: u32) { ws_flush_tree(lane); }\n");
    }
    out.push_str(include_str!("../wgsl/bfs.wgsl"));
    if m.shape().is_some() {
        out.push_str(include_str!("../wgsl/trace.wgsl"));
    }
    let caps = Capabilities {
        entries,
        limit,
        integer_bits: meta.int_bits,
        key_bits: 64,
        reducer: Reducer::of(&meta),
        pruned,
    };
    Ok((out, meta, caps))
}

fn order<'a>(
    m: &'a Module,
    f: &'a Func,
    done: &mut HashSet<&'a str>,
    active: &mut HashSet<&'a str>,
    out: &mut Vec<&'a Func>,
) -> Result<()> {
    if done.contains(f.name.as_str()) {
        return Ok(());
    }
    if !active.insert(&f.name) {
        return Err(unsupported(format_args!("recursive call of {:?}", f.name)));
    }
    let mut calls = Vec::new();
    visit_reachable(&f.body, &mut |e| {
        if let ExprKind::Call { func, .. } = &e.kind {
            calls.push(func.as_str());
        }
    });
    for name in calls {
        let callee = m
            .func(name)
            .ok_or_else(|| unsupported(format_args!("unknown function {name:?}")))?;
        order(m, callee, done, active, out)?;
    }
    active.remove(f.name.as_str());
    done.insert(&f.name);
    out.push(f);
    Ok(())
}

struct Emitter<'a> {
    module: &'a Module,
    famw: u64,
    funcs: HashMap<&'a str, usize>,
    consts: HashMap<&'a str, usize>,
    tuples: HashMap<Vec<Ty>, usize>,
    structs: String,
    helpers: WgslHelpers,
}

impl<'a> Emitter<'a> {
    fn new(module: &'a Module, famw: u64) -> Self {
        Self {
            module,
            famw,
            funcs: module
                .all_funcs()
                .enumerate()
                .map(|(i, f)| (f.name.as_str(), i))
                .collect(),
            consts: module
                .consts
                .iter()
                .enumerate()
                .map(|(i, c)| (c.name.as_str(), i))
                .collect(),
            tuples: HashMap::new(),
            structs: String::new(),
            helpers: WgslHelpers::default(),
        }
    }

    fn name(&self, name: &str) -> String {
        format!("m_f{}", self.funcs[name])
    }

    fn ty(&mut self, ty: &Ty) -> Result<String> {
        Ok(match ty {
            Ty::Bool => "bool".into(),
            Ty::Int(i) => {
                DIALECT.integer_limit().check(i.bits())?;
                int_type(*i).into()
            }
            Ty::Unit => "u32".into(),
            Ty::Array(t, n) if **t == Ty::Int(Int::U64) && *n == self.module.meta.words => {
                "State".into()
            }
            Ty::Array(t, n) if **t == Ty::Int(Int::U64) && *n == self.famw => "WsCursor".into(),
            Ty::Array(t, n) => {
                layout(ty)?;
                format!("array<{}, {}u>", self.ty(t)?, (*n).max(1))
            }
            Ty::Tuple(fields) if fields.is_empty() => "u32".into(),
            Ty::Tuple(fields) => {
                layout(ty)?;
                if let Some(i) = self.tuples.get(fields) {
                    return Ok(format!("WsTuple{i}"));
                }
                let mut decls = Vec::new();
                for (i, field) in fields.iter().enumerate() {
                    decls.push(format!("f{i}: {},", self.ty(field)?));
                }
                let i = self.tuples.len();
                self.tuples.insert(fields.clone(), i);
                writeln!(self.structs, "struct WsTuple{i} {{ {} }}", decls.join(" ")).unwrap();
                format!("WsTuple{i}")
            }
        })
    }

    fn constant(&mut self, ty: &Ty, v: &ConstVal) -> Result<String> {
        Ok(match (ty, v) {
            (Ty::Int(i), ConstVal::Int(x)) => literal(*i, *x),
            (Ty::Bool, ConstVal::Bool(x)) => x.to_string(),
            (Ty::Array(t, _), ConstVal::Array(xs)) => {
                let parts = xs
                    .iter()
                    .map(|x| self.constant(t, x))
                    .collect::<Result<Vec<_>>>()?;
                format!("{}({})", self.ty(ty)?, parts.join(", "))
            }
            (Ty::Tuple(ts), ConstVal::Tuple(xs)) if !ts.is_empty() => {
                let parts = ts
                    .iter()
                    .zip(xs)
                    .map(|(t, x)| self.constant(t, x))
                    .collect::<Result<Vec<_>>>()?;
                format!("{}({})", self.ty(ty)?, parts.join(", "))
            }
            (t, ConstVal::Tuple(xs)) if t.is_unit() && xs.is_empty() => "0u".into(),
            _ => return Err(unsupported(format_args!("constant of type {ty:?}"))),
        })
    }

    fn signature(&mut self, f: &Func) -> Result<(String, String)> {
        let mut params = Vec::new();
        let mut args = Vec::new();
        for p in &f.params {
            let name = format!("p{}", p.local.0);
            let ty = self.ty(&f.locals[p.local.0 as usize].ty)?;
            let ty = if p.pass == Pass::Value {
                ty
            } else {
                format!("ptr<function, {ty}>")
            };
            params.push(format!("{name}: {ty}"));
            args.push(name);
        }
        Ok((params.join(", "), args.join(", ")))
    }

    fn return_type(&mut self, ty: &Ty) -> Result<String> {
        if ty.is_unit() {
            Ok(String::new())
        } else {
            Ok(format!(" -> {}", self.ty(ty)?))
        }
    }
}

fn layout(ty: &Ty) -> Result<(u64, u64)> {
    let (align, size) = match ty {
        Ty::Array(t, n) => {
            let (align, size) = layout(t)?;
            (align, size.saturating_mul((*n).max(1)))
        }
        Ty::Tuple(ts) if !ts.is_empty() => {
            let (mut align, mut size) = (4u64, 0u64);
            for t in ts {
                let (a, s) = layout(t)?;
                align = align.max(a);
                size = size.next_multiple_of(a) + s;
            }
            (align, size.next_multiple_of(align))
        }
        Ty::Int(i) => {
            DIALECT.integer_limit().check(i.bits())?;
            if i.bits() == 64 { (8, 8) } else { (4, 4) }
        }
        _ => (4, 4),
    };
    if u32::try_from(size).is_err() {
        return Err(unsupported("a value exceeding WGSL's type layout size"));
    }
    Ok((align, size))
}

fn int_type(i: Int) -> &'static str {
    if i.bits() == 64 {
        "WsWord"
    } else if i.signed() {
        "i32"
    } else {
        "u32"
    }
}

fn literal(i: Int, v: i128) -> String {
    if i.bits() == 64 {
        format!("WsWord({}u, {}u)", v as u32, ((v as u64) >> 32) as u32)
    } else if i.signed() {
        if v == i128::from(i32::MIN) {
            "(-2147483647i - 1i)".into()
        } else {
            format!("{v}i")
        }
    } else {
        format!("{v}u")
    }
}

fn narrow(i: Int, value: String) -> String {
    if i.bits() >= 32 {
        value
    } else if i.signed() {
        let shift = 32 - i.bits();
        format!("(bitcast<i32>(bitcast<u32>({value}) << {shift}u) >> {shift}u)")
    } else {
        format!("({value} & {}u)", (1u32 << i.bits()) - 1)
    }
}

#[derive(Clone)]
struct Reference {
    pointer: String,
    root: String,
    projected: bool,
    writable: bool,
}

impl Reference {
    fn read(&self) -> String {
        format!("(*{})", self.pointer)
    }
}

struct Frame {
    label: Label,
    result: Option<String>,
    flag: String,
    depth: usize,
}

struct FnEmitter<'a, 'm> {
    e: &'a mut Emitter<'m>,
    f: &'m Func,
    refs: HashMap<Local, Reference>,
    bindings: Vec<(Local, Option<Reference>)>,
    labels: Vec<Frame>,
    loop_depth: usize,
    seq: usize,
    indent: usize,
    out: String,
}

impl<'a, 'm> FnEmitter<'a, 'm> {
    fn new(e: &'a mut Emitter<'m>, f: &'m Func) -> Self {
        Self {
            e,
            f,
            refs: HashMap::new(),
            bindings: Vec::new(),
            labels: Vec::new(),
            loop_depth: 0,
            seq: 0,
            indent: 0,
            out: String::new(),
        }
    }

    fn write(mut self, out: &mut String) -> Result<()> {
        if !self.f.ret.is_unit() && !block_diverges(&self.f.body) {
            return Err(unsupported(format_args!(
                "function {:?} can exit without a value",
                self.f.name
            )));
        }
        let name = self.e.name(&self.f.name);
        let (params, _) = self.e.signature(self.f)?;
        let ret = self.e.return_type(&self.f.ret)?;
        self.open(format_args!("fn {name}({params}){ret} {{"));
        for p in &self.f.params {
            let root = format!("p{}", p.local.0);
            let pointer = match p.pass {
                Pass::Value => {
                    let local = self.fresh();
                    self.line(format_args!("var {local} = {root};"));
                    format!("&{local}")
                }
                Pass::Ref | Pass::RefMut => root.clone(),
            };
            self.bind(
                p.local,
                Reference {
                    pointer,
                    root,
                    projected: false,
                    writable: p.pass != Pass::Ref,
                },
            );
        }
        self.block(&self.f.body)?;
        self.close();
        out.push_str(&self.out);
        Ok(())
    }

    fn fresh(&mut self) -> String {
        let name = format!("v{}", self.seq);
        self.seq += 1;
        name
    }

    fn line(&mut self, line: impl std::fmt::Display) {
        writeln!(self.out, "{:width$}{line}", "", width = self.indent * 4).unwrap();
    }

    fn open(&mut self, line: impl std::fmt::Display) {
        self.line(line);
        self.indent += 1;
    }

    fn close(&mut self) {
        self.indent -= 1;
        self.line("}");
    }

    fn temp(&mut self, value: impl std::fmt::Display) -> String {
        let tmp = self.fresh();
        self.line(format_args!("let {tmp} = {value};"));
        tmp
    }

    fn var(&mut self, ty: &Ty) -> Result<String> {
        let ty = self.e.ty(ty)?;
        let tmp = self.fresh();
        self.line(format_args!("var {tmp}: {ty};"));
        Ok(tmp)
    }

    fn bind(&mut self, local: Local, r: Reference) {
        let prev = self.refs.insert(local, r);
        self.bindings.push((local, prev));
    }

    fn local(&self, local: Local) -> Result<Reference> {
        self.refs.get(&local).cloned().ok_or_else(|| {
            unsupported(format_args!(
                "unbound local {} in {:?}",
                local.0, self.f.name
            ))
        })
    }

    fn block(&mut self, block: &Block) -> Result<()> {
        let start = self.bindings.len();
        for s in reachable_stmts(block) {
            self.stmt(s)?;
        }
        while self.bindings.len() > start {
            let (local, prev) = self.bindings.pop().unwrap();
            if let Some(r) = prev {
                self.refs.insert(local, r);
            } else {
                self.refs.remove(&local);
            }
        }
        Ok(())
    }

    fn place(&mut self, p: &Place) -> Result<Reference> {
        let (mut base, projection) = match p {
            Place::Local(local) => return self.local(*local),
            Place::Index(base, i) => {
                let base = self.place(base)?;
                let i = self.index(i)?;
                (base, format!("[{i}]"))
            }
            Place::Field(base, k) => (self.place(base)?, format!(".f{k}")),
        };
        base.pointer = format!("&{}{projection}", base.read());
        base.projected = true;
        Ok(base)
    }

    fn labeled(&mut self, label: Label, result: Option<String>, body: &Block) -> Result<()> {
        let flag = self.fresh();
        self.line(format_args!("var {flag} = false;"));
        self.labels.push(Frame {
            label,
            result,
            flag,
            depth: self.loop_depth,
        });
        self.open("loop {");
        self.block(body)?;
        if !block_diverges(body) {
            self.line("break;");
        }
        self.close();
        self.labels.pop();
        Ok(())
    }

    fn loop_stmt(&mut self, cond: Option<&Expr>, body: &Block) -> Result<()> {
        self.open("loop {");
        if let Some(c) = cond {
            let c = self.expr(c)?;
            self.line(format_args!("if (!{c}) {{ break; }}"));
        }
        self.loop_depth += 1;
        self.block(body)?;
        self.loop_depth -= 1;
        self.close();
        if let Some(flag) = self.labels.last().map(|f| f.flag.clone()) {
            self.line(format_args!("if ({flag}) {{ break; }}"));
        }
        Ok(())
    }

    fn stmt(&mut self, s: &Stmt) -> Result<()> {
        match s {
            Stmt::Let { local, init } => {
                let value = self.expr(init)?;
                let root = self.fresh();
                self.line(format_args!("var {root} = {value};"));
                let pointer = format!("&{root}");
                self.bind(
                    *local,
                    Reference {
                        pointer,
                        root,
                        projected: false,
                        writable: true,
                    },
                );
            }
            Stmt::LetRef {
                local,
                place,
                mutable,
            } => {
                let mut r = self.place(place)?;
                if *mutable && !r.writable {
                    return Err(unsupported("a mutable reference to a shared reference"));
                }
                r.writable = *mutable;
                let ty = self.e.ty(&self.f.locals[local.0 as usize].ty)?;
                let ptr = self.fresh();
                self.line(format_args!(
                    "let {ptr}: ptr<function, {ty}> = {};",
                    r.pointer
                ));
                r.pointer = ptr;
                self.bind(*local, r);
            }
            Stmt::Assign { place, value } => {
                let r = self.place(place)?;
                if !r.writable {
                    return Err(unsupported("an assignment through a shared reference"));
                }
                let value = self.expr(value)?;
                self.line(format_args!("{} = {value};", r.read()));
            }
            Stmt::Expr(e) => {
                self.expr(e)?;
            }
            Stmt::If { cond, then, els } => {
                let cond = self.expr(cond)?;
                self.open(format_args!("if ({cond}) {{"));
                self.block(then)?;
                self.close();
                if let Some(els) = els {
                    self.open("else {");
                    self.block(els)?;
                    self.close();
                }
            }
            Stmt::Loop { body } => self.loop_stmt(None, body)?,
            Stmt::While { cond, body } => self.loop_stmt(Some(cond), body)?,
            Stmt::Break => self.line("break;"),
            Stmt::Continue => self.line("continue;"),
            Stmt::Return(value) => {
                let value = value.as_ref().map(|v| self.expr(v)).transpose()?;
                if self.f.ret.is_unit() {
                    self.line("return;");
                } else if let Some(value) = value {
                    self.line(format_args!("return {value};"));
                }
            }
            Stmt::Labeled { label, body } => self.labeled(*label, None, body)?,
            Stmt::Exit { label, value } => {
                let v = value.as_ref().map(|v| self.expr(v)).transpose()?;
                let f = self
                    .labels
                    .last()
                    .filter(|f| f.label == *label)
                    .ok_or_else(|| unsupported("an exit past the innermost label"))?;
                if let (Some(v), Some(result)) = (v, f.result.clone()) {
                    self.line(format_args!("{result} = {v};"));
                }
                let f = self.labels.last().unwrap();
                if self.loop_depth > f.depth {
                    let flag = f.flag.clone();
                    self.line(format_args!("{flag} = true;"));
                }
                self.line("break;");
            }
            Stmt::Block(body) => {
                self.open("{");
                self.block(body)?;
                self.close();
            }
            Stmt::Switch { scrutinee, arms } => self.switch(scrutinee, arms)?,
        }
        Ok(())
    }

    fn switch(&mut self, scrutinee: &Expr, arms: &[Arm]) -> Result<()> {
        let ty = scrutinee
            .ty
            .int()
            .ok_or_else(|| unsupported("a non-integer switch"))?;
        if !arms.iter().any(|arm| arm.default) {
            return Err(unsupported("a switch without a default"));
        }
        if arms.iter().any(|arm| !block_diverges(&arm.body)) {
            return Err(unsupported("a switch arm that falls through"));
        }
        let value = self.expr(scrutinee)?;
        let mut first = true;
        for arm in arms
            .iter()
            .filter(|arm| !arm.default && !arm.cases.is_empty())
        {
            let tests = arm
                .cases
                .iter()
                .map(|v| {
                    let lit = literal(ty, *v);
                    if ty.bits() == 64 {
                        format!("all({value} == {lit})")
                    } else {
                        format!("({value} == {lit})")
                    }
                })
                .collect::<Vec<_>>();
            let prefix = if first { "if" } else { "else if" };
            self.open(format_args!("{prefix} ({}) {{", tests.join(" || ")));
            self.block(&arm.body)?;
            self.close();
            first = false;
        }
        if let Some(default) = arms.iter().find(|a| a.default) {
            self.open(if first { "{" } else { "else {" });
            self.block(&default.body)?;
            self.close();
        }
        Ok(())
    }

    fn index(&mut self, e: &Expr) -> Result<String> {
        let i = self.expr(e)?;
        if e.ty.int().is_some_and(|t| t.bits() == 64) {
            Ok(self.temp(format_args!("select(WS_SATURATED, {i}.x, {i}.y == 0u)")))
        } else {
            Ok(i)
        }
    }

    fn expr(&mut self, e: &Expr) -> Result<String> {
        let value = match &e.kind {
            ExprKind::Int(v) => literal(integer(&e.ty)?, *v),
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Local(local) => self.local(*local)?.read(),
            ExprKind::Const(name) => format!("m_c{}", self.e.consts[name.as_str()]),
            ExprKind::Unary(op, x) => {
                let v = self.expr(x)?;
                match op {
                    UnOp::Not => format!("!{v}"),
                    UnOp::BitNot => narrow(integer(&e.ty)?, format!("~{v}")),
                    UnOp::Neg => {
                        let i = integer(&e.ty)?;
                        if i.bits() == 64 {
                            self.helper(Helper::Sub, &format!("WsWord(0u), {v}"))
                        } else {
                            narrow(i, format!("{} - {v}", literal(i, 0)))
                        }
                    }
                }
            }
            ExprKind::Binary(op @ (BinOp::And | BinOp::Or), left, right) => {
                let left = self.expr(left)?;
                let result = self.fresh();
                self.line(format_args!("var {result} = {left};"));
                let test = if *op == BinOp::And {
                    left
                } else {
                    format!("!{left}")
                };
                self.open(format_args!("if ({test}) {{"));
                let right = self.expr(right)?;
                self.line(format_args!("{result} = {right};"));
                self.close();
                return Ok(result);
            }
            ExprKind::Binary(op, a, b) => {
                let left = self.expr(a)?;
                let right = self.expr(b)?;
                self.binary(*op, &a.ty, &b.ty, &left, &right)?
            }
            ExprKind::Intrinsic(op, args) => self.intrinsic(*op, args)?,
            ExprKind::Cast(x) => {
                let v = self.expr(x)?;
                self.cast(&x.ty, integer(&e.ty)?, &v)
            }
            ExprKind::Index(a, i) => {
                let a = self.expr(a)?;
                let i = self.index(i)?;
                format!("{a}[{i}]")
            }
            ExprKind::Field(s, f) => format!("{}.f{f}", self.expr(s)?),
            ExprKind::Call { func, args, .. } => return self.call(func, args),
            ExprKind::Sink(s) => {
                let name = match s {
                    SinkCall::Generated => "generated",
                    SinkCall::Overflow => "overflow",
                    SinkCall::Emit(_) => "emit",
                    SinkCall::Pruned(_) => "pruned",
                    SinkCall::ChecksPruned => return Ok("true".into()),
                    SinkCall::Trace(ev) => ev.name(),
                };
                let args = s
                    .operands()
                    .into_iter()
                    .map(|x| self.expr(x))
                    .collect::<Result<Vec<_>>>()?;
                return Ok(self.call_result(&e.ty, &format!("ws_sink_{name}({})", args.join(", "))));
            }
            ExprKind::Host(..) | ExprKind::Arena(..) => {
                return Err(unsupported("a CPU runtime call"));
            }
            ExprKind::Select(cond, yes, no) => {
                let cond = self.expr(cond)?;
                let result = self.var(&e.ty)?;
                self.open(format_args!("if ({cond}) {{"));
                let v = self.expr(yes)?;
                self.line(format_args!("{result} = {v};"));
                self.close();
                self.open("else {");
                let v = self.expr(no)?;
                self.line(format_args!("{result} = {v};"));
                self.close();
                return Ok(result);
            }
            ExprKind::Array(parts) | ExprKind::Tuple(parts) => {
                let ty = self.e.ty(&e.ty)?;
                let vals = parts
                    .iter()
                    .map(|x| self.expr(x))
                    .collect::<Result<Vec<_>>>()?;
                format!("{ty}({})", vals.join(", "))
            }
            ExprKind::Fill(x) => {
                let (_, n) =
                    e.ty.array()
                        .ok_or_else(|| unsupported("a fill of a non-array"))?;
                let v = self.expr(x)?;
                let array = self.var(&e.ty)?;
                let i = self.fresh();
                self.open(format_args!("for (var {i} = 0u; {i} < {n}u; {i} += 1u) {{"));
                self.line(format_args!("{array}[{i}] = {v};"));
                self.close();
                return Ok(array);
            }
            ExprKind::Block { label, body } => {
                let tmp = self.var(&e.ty)?;
                self.labeled(*label, Some(tmp.clone()), body)?;
                return Ok(tmp);
            }
        };
        Ok(self.temp(value))
    }

    fn call_result(&mut self, ty: &Ty, code: &str) -> String {
        if ty.is_unit() {
            self.line(format_args!("{code};"));
            "0u".into()
        } else {
            self.temp(code)
        }
    }

    fn call(&mut self, name: &str, args: &[Arg]) -> Result<String> {
        let target = self
            .e
            .module
            .func(name)
            .ok_or_else(|| unsupported(format_args!("unknown function {name:?}")))?;
        let mut values = Vec::new();
        let mut pointers = Vec::new();
        for (i, (arg, param)) in args.iter().zip(&target.params).enumerate() {
            let value = match arg {
                Arg::Value(x) => {
                    let v = self.expr(x)?;
                    if param.pass == Pass::Value {
                        v
                    } else {
                        let tmp = self.fresh();
                        self.line(format_args!("var {tmp} = {v};"));
                        format!("&{tmp}")
                    }
                }
                Arg::Place(p) => {
                    let r = self.place(p)?;
                    if param.pass == Pass::Value {
                        self.temp(r.read())
                    } else {
                        let mutable = param.pass == Pass::RefMut;
                        if mutable && !r.writable {
                            return Err(unsupported(
                                "a mutable argument bound to a shared reference",
                            ));
                        }
                        pointers.push((i, r, mutable));
                        String::new()
                    }
                }
            };
            values.push(value);
        }
        let mut roots = HashMap::new();
        let mut write_back = Vec::new();
        for (i, r, mutable) in pointers {
            let previous = roots.insert(r.root.clone(), mutable);
            if previous.is_some_and(|other| mutable || other) {
                return Err(unsupported(format_args!(
                    "overlapping reference arguments to {name:?}"
                )));
            }
            values[i] = if r.projected {
                // Baseline WGSL pointer arguments must point to whole variables.
                let tmp = self.fresh();
                self.line(format_args!("var {tmp} = {};", r.read()));
                if mutable {
                    write_back.push((r.read(), tmp.clone()));
                }
                format!("&{tmp}")
            } else {
                r.pointer
            };
        }
        let code = format!("{}({})", self.e.name(name), values.join(", "));
        let result = self.call_result(&target.ret, &code);
        for (place, value) in write_back {
            self.line(format_args!("{place} = {value};"));
        }
        Ok(result)
    }

    fn helper(&mut self, helper: Helper, args: &str) -> String {
        self.e.helpers.require(helper);
        format!("{}({args})", helper.name())
    }

    fn cast(&mut self, from: &Ty, to: Int, v: &str) -> String {
        let value = match (from.int(), to.bits()) {
            (Some(i), 64) if i.bits() == 64 => v.into(),
            (Some(i), 64) if i.signed() => self.helper(Helper::FromI32, v),
            (Some(_), 64) => self.helper(Helper::FromU32, v),
            (None, 64) => self.helper(Helper::FromU32, &format!("u32({v})")),
            (Some(i), _) if i.bits() == 64 => self.helper(
                if to.signed() {
                    Helper::ToI32
                } else {
                    Helper::ToU32
                },
                v,
            ),
            (Some(i), _) if i.signed() != to.signed() => format!("bitcast<{}>({v})", int_type(to)),
            (Some(_), _) => v.into(),
            (None, _) => format!("{}({v})", int_type(to)),
        };
        narrow(to, value)
    }

    fn binary(&mut self, op: BinOp, ty: &Ty, rhs: &Ty, a: &str, b: &str) -> Result<String> {
        use BinOp::*;
        if op.is_cmp() {
            let sign = match op {
                Eq => "==",
                Ne => "!=",
                Lt => "<",
                Le => "<=",
                Gt => ">",
                Ge => ">=",
                _ => return Err(unsupported("an unknown comparison")),
            };
            return match ty {
                Ty::Int(i) if i.bits() == 64 && matches!(op, Eq | Ne) => Ok(format!(
                    "{}({a} {sign} {b})",
                    if op == Eq { "all" } else { "any" }
                )),
                Ty::Int(i) if i.bits() < 64 => Ok(format!("{a} {sign} {b}")),
                _ => Ok(format!("{} {sign} 0i", self.compare(ty, a, b)?)),
            };
        }
        if ty == &Ty::Bool {
            let sign = match op {
                BitAnd => "&",
                BitOr => "|",
                BitXor => "^",
                _ => return Err(unsupported("a non-bitwise Boolean operation")),
            };
            return Ok(format!("(u32({a}) {sign} u32({b})) != 0u"));
        }
        let i = integer(ty)?;
        let shift = matches!(op, Shl | Shr);
        let b = if shift {
            self.cast(rhs, Int::U32, b)
        } else {
            b.into()
        };
        if i.bits() == 64 {
            let args = format!("{a}, {b}");
            let code = match op {
                Add => self.helper(Helper::Add, &args),
                Sub => self.helper(Helper::Sub, &args),
                Mul => self.helper(Helper::Mul, &args),
                Shl => self.helper(Helper::Shl, &args),
                Shr => self.helper(if i.signed() { Helper::Sar } else { Helper::Shr }, &args),
                Div | Rem => self.divrem(i, a, &b, op == Rem, false),
                BitAnd => format!("{a} & {b}"),
                BitOr => format!("{a} | {b}"),
                BitXor => format!("{a} ^ {b}"),
                _ => return Err(unsupported("an unknown 64-bit operation")),
            };
            return Ok(code);
        }
        let sign = match op {
            Add => "+",
            Sub => "-",
            Mul => "*",
            Div => "/",
            Rem => "%",
            Shl => "<<",
            Shr => ">>",
            BitAnd => "&",
            BitOr => "|",
            BitXor => "^",
            _ => return Err(unsupported("an unknown integer operation")),
        };
        Ok(narrow(
            i,
            if shift {
                format!("({a} {sign} ({b} & {}u))", i.bits() - 1)
            } else {
                format!("({a} {sign} {b})")
            },
        ))
    }

    fn compare(&mut self, t: &Ty, a: &str, b: &str) -> Result<String> {
        Ok(match t {
            Ty::Int(i) if i.bits() == 64 => self.helper(
                if i.signed() {
                    Helper::ICmp
                } else {
                    Helper::UCmp
                },
                &format!("{a}, {b}"),
            ),
            Ty::Int(_) => format!("(i32({a} > {b}) - i32({a} < {b}))"),
            Ty::Bool => format!("(i32({a}) - i32({b}))"),
            Ty::Unit => "0i".into(),
            Ty::Array(t, n) => {
                let cmp = self.fresh();
                let i = self.fresh();
                self.line(format_args!("var {cmp} = 0i;"));
                self.open(format_args!(
                    "for (var {i} = 0u; {i} < {n}u && {cmp} == 0i; {i} += 1u) {{"
                ));
                let value = self.compare(t, &format!("{a}[{i}]"), &format!("{b}[{i}]"))?;
                self.line(format_args!("{cmp} = {value};"));
                self.close();
                cmp
            }
            Ty::Tuple(ts) => {
                let cmp = self.fresh();
                self.line(format_args!("var {cmp} = 0i;"));
                for (i, t) in ts.iter().enumerate() {
                    self.open(format_args!("if ({cmp} == 0i) {{"));
                    let value = self.compare(t, &format!("{a}.f{i}"), &format!("{b}.f{i}"))?;
                    self.line(format_args!("{cmp} = {value};"));
                    self.close();
                }
                cmp
            }
        })
    }

    fn divrem(&mut self, i: Int, a: &str, b: &str, rem: bool, euclid: bool) -> String {
        if i.bits() == 64 {
            let helper = match (i.signed(), euclid) {
                (false, _) => Helper::UDivRem,
                (true, false) => Helper::IDivRem,
                (true, true) => Helper::IDivRemEuclid,
            };
            let qr = self.helper(helper, &format!("{a}, {b}"));
            return format!("{qr}.{}", if rem { "r" } else { "q" });
        }
        let code = match (i.signed() && euclid, rem) {
            (true, true) => format!("ws_irem32_euclid({a}, {b})"),
            (true, false) => format!("ws_idiv32_euclid({a}, {b})"),
            (false, true) => format!("({a} % {b})"),
            (false, false) => format!("({a} / {b})"),
        };
        narrow(i, code)
    }

    fn intrinsic(&mut self, op: Intrinsic, args: &[Expr]) -> Result<String> {
        use Intrinsic::*;
        let i = integer(&args[0].ty)?;
        let vals = args
            .iter()
            .map(|x| self.expr(x))
            .collect::<Result<Vec<_>>>()?;
        let a = &vals[0];
        if let [a, b] = vals.as_slice() {
            return match op {
                WrappingShl | WrappingShr => {
                    let op = if op == WrappingShl {
                        BinOp::Shl
                    } else {
                        BinOp::Shr
                    };
                    self.binary(op, &args[0].ty, &args[1].ty, a, b)
                }
                DivEuclid | RemEuclid => Ok(self.divrem(i, a, b, op == RemEuclid, true)),
                Min | Max if i.bits() == 64 => {
                    let cmp = self.compare(&args[0].ty, a, b)?;
                    let sign = if op == Min { "<" } else { ">" };
                    Ok(format!("select({b}, {a}, {cmp} {sign} 0i)"))
                }
                Min => Ok(format!("min({a}, {b})")),
                Max => Ok(format!("max({a}, {b})")),
                _ => Err(unsupported("an unknown binary intrinsic")),
            };
        }
        Ok(match (i.bits(), op) {
            (64, Abs) => {
                let neg = self.helper(Helper::Sub, &format!("WsWord(0u), {a}"));
                format!("select({a}, {neg}, bitcast<i32>({a}.y) < 0i)")
            }
            (64, CountOnes) => self.helper(Helper::Popcount, a),
            (64, TrailingZeros) => self.helper(Helper::Ctz, a),
            (64, LeadingZeros) => self.helper(Helper::Clz, a),
            (64, ReverseBits) => self.helper(Helper::Reverse, a),
            (_, Abs) => narrow(i, format!("abs({a})")),
            (_, CountOnes | TrailingZeros | LeadingZeros | ReverseBits) => {
                let bits = if i.bits() == 32 {
                    format!("bitcast<u32>({a})")
                } else {
                    format!("(bitcast<u32>({a}) & {}u)", (1u32 << i.bits()) - 1)
                };
                let trim = 32 - i.bits();
                match op {
                    CountOnes => format!("countOneBits({bits})"),
                    TrailingZeros => format!("min({}u, countTrailingZeros({bits}))", i.bits()),
                    LeadingZeros => format!("countLeadingZeros({bits}) - {trim}u"),
                    _ => {
                        let rev = format!("(reverseBits({bits}) >> {trim}u)");
                        narrow(
                            i,
                            if i.signed() {
                                format!("bitcast<i32>({rev})")
                            } else {
                                rev
                            },
                        )
                    }
                }
            }
            _ => return Err(unsupported("an unknown unary intrinsic")),
        })
    }
}

fn integer(ty: &Ty) -> Result<Int> {
    let i = ty
        .int()
        .ok_or_else(|| unsupported(format_args!("integer operation on {ty:?}")))?;
    DIALECT.integer_limit().check(i.bits())?;
    Ok(i)
}

const SUBGROUP_FLUSH: &str = r#"
fn ws_flush(lane: u32) {
    let large = ((ws_gen_all.x | ws_gen_in.x | ws_added.x) >= (1u << 26u))
        || ((ws_gen_all.y | ws_gen_in.y | ws_added.y) != 0u);
    let first = subgroupElect();
    let fallback = subgroupAny(large);
    let ga = subgroupAdd(ws_gen_all.x);
    let gi = subgroupAdd(ws_gen_in.x);
    let added = subgroupAdd(ws_added.x);
    if (fallback) {
        ws_add64(WS_ST_GEN_ALL, ws_gen_all);
        ws_add64(WS_ST_GEN_IN, ws_gen_in);
        ws_add64(WS_ST_ADDED, ws_added);
    } else if (first) {
        ws_add64(WS_ST_GEN_ALL, WsWord(ga, 0u));
        ws_add64(WS_ST_GEN_IN, WsWord(gi, 0u));
        ws_add64(WS_ST_ADDED, WsWord(added, 0u));
    }
    let err = subgroupOr(ws_err);
    let inv = subgroupMax(ws_inv);
    if (first) {
        ws_flush_errors(err, inv);
    }
}
"#;

#[cfg(test)]
mod tests;
