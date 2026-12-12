//! Relocatable native code: the functions Cranelift compiles for one model, laid out as one
//! image that loads at any page-aligned address, with no linker
//!
//! An image is the functions' code, then the aggregate constants they read, then an import
//! table of one address per function or object outside the image the code calls (the
//! checker's runtime, the model's interned-value arena and its functions, and the 128-bit
//! division helper). The code reaches private functions, constants and the table
//! PC-relatively (`lea` on x86_64, `adrp` + `add` on aarch64), so every relocation is resolved
//! when the image is built, and loading it only copies the bytes into executable memory and
//! writes the import table. That makes an image something to keep on disk
//! ([`crate::wscode`]) and load in another process, as long as that process runs the same
//! build on the same CPU target
//!
//! No unwind information is kept: the compiled code calls only `extern "C"` functions, which
//! abort rather than unwind on a panic, so nothing ever unwinds through it

use std::collections::HashMap;
use std::num::NonZeroUsize;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, OnceLock};

use cranelift_codegen::binemit::Reloc;
use cranelift_codegen::control::ControlPlane;
use cranelift_codegen::ir::{
    ExternalName, Function, GlobalValue, GlobalValueData, UserExternalName, UserFuncName,
    immediates::Imm64, types,
};
use cranelift_codegen::isa::{CallConv, TargetIsa};
use cranelift_codegen::settings::{self, Configurable};
use cranelift_codegen::{Context, RelocTarget};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use warpspec_lir::ir::{ArenaFn, HostFn, Module, Ty};

use crate::exec::ExecMem;
use crate::{Arena, Error, Hosts, lower};

/// The namespace of the symbols an image's code names: its constants and its import table
const NS_DATA: u32 = 1;
const NS_INTERNAL: u32 = 2;
/// The data index that names the import table rather than a constant
const IMPORT_TABLE: u32 = u32::MAX;

/// Something outside the image the compiled code reaches, through the import table
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Import {
    /// One of the checker's runtime functions, which [`crate::Runtime`] gives the address of
    Host(HostFn),
    /// The trampoline of one of the arena's functions ([`Arena`])
    Arena(ArenaFn),
    /// The model's arena itself, which every arena trampoline takes first
    ArenaCtx,
    /// The 128-bit division helper, `lower::i128_op`
    I128,
}

/// The first code of an [`Import::Arena`], past every [`HostFn`]'s
const ARENA_CODES: u8 = 64;
const ARENA_CTX_CODE: u8 = u8::MAX - 1;
// every import's code is distinct, so a file names each one unambiguously
const _: () = assert!(
    HostFn::ALL.len() <= ARENA_CODES as usize
        && ARENA_CODES as usize + ArenaFn::ALL.len() <= ARENA_CTX_CODE as usize
);

impl Import {
    fn code(self) -> u8 {
        match self {
            Import::Host(f) => HostFn::ALL
                .iter()
                .position(|&g| g == f)
                .expect("every HostFn is in ALL") as u8,
            Import::Arena(f) => {
                ARENA_CODES
                    + ArenaFn::ALL
                        .iter()
                        .position(|&g| g == f)
                        .expect("every ArenaFn is in ALL") as u8
            }
            Import::ArenaCtx => ARENA_CTX_CODE,
            Import::I128 => u8::MAX,
        }
    }

    fn from_code(c: u8) -> Option<Self> {
        match c {
            u8::MAX => Some(Import::I128),
            ARENA_CTX_CODE => Some(Import::ArenaCtx),
            c if c >= ARENA_CODES => ArenaFn::ALL
                .get(usize::from(c - ARENA_CODES))
                .copied()
                .map(Import::Arena),
            c => HostFn::ALL.get(usize::from(c)).copied().map(Import::Host),
        }
    }

    /// Where the import is in this process
    fn address(self, hosts: &Hosts) -> Result<usize, Error> {
        let missing = |what: String| Error::new("module", what);
        match self {
            Import::I128 => Ok(lower::i128_op as *const () as usize),
            Import::Host(f) => hosts.runtime.as_ref().map(|r| r.addr(f)).ok_or_else(|| {
                missing(format!(
                    "rt::{}: the model calls the checker's runtime, and was loaded without it",
                    f.name()
                ))
            }),
            Import::Arena(f) => Ok(Arena::addr(f)),
            Import::ArenaCtx => hosts
                .arena
                .as_ref()
                .map(|a| Arc::as_ptr(a) as usize)
                .ok_or_else(|| {
                    missing(
                        "the model calls its interned-value arena, and was loaded without one"
                            .into(),
                    )
                }),
        }
    }
}

/// What the translation of each function of one image shares: the target and the imports
/// the code calls so far
pub(crate) struct Syms {
    isa: Arc<dyn TargetIsa>,
    imports: Vec<Import>,
    internal: Vec<String>,
}

impl Syms {
    /// Register a body before lowering it so recursive calls reuse its index
    pub(crate) fn internal(
        &mut self,
        func: &mut Function,
        name: &str,
    ) -> Result<ExternalName, String> {
        let i = self
            .internal
            .iter()
            .position(|n| n == name)
            .unwrap_or_else(|| {
                self.internal.push(name.to_owned());
                self.internal.len() - 1
            });
        let index = u32::try_from(i).map_err(|_| "too many private functions")?;
        Ok(ExternalName::user(func.declare_imported_user_function(
            UserExternalName::new(NS_INTERNAL, index),
        )))
    }

    pub(crate) fn isa(&self) -> &dyn TargetIsa {
        &*self.isa
    }

    pub(crate) fn call_conv(&self) -> CallConv {
        self.isa.default_call_conv()
    }

    /// The address of the constant with data index `index`, as a symbol of `func`
    pub(crate) fn const_gv(func: &mut Function, index: u32) -> GlobalValue {
        data_gv(func, index)
    }

    /// The import table's slot of `import`, added when it is new: its byte offset in the table
    pub(crate) fn import_slot(&mut self, import: Import) -> i32 {
        let k = match self.imports.iter().position(|&i| i == import) {
            Some(k) => k,
            None => {
                self.imports.push(import);
                self.imports.len() - 1
            }
        };
        (k * 8) as i32
    }

    /// The import table's address, as a symbol of `func`
    pub(crate) fn import_table(func: &mut Function) -> GlobalValue {
        data_gv(func, IMPORT_TABLE)
    }
}

/// A colocated symbol of `func` naming the image's data `index`, so the code reaches it
/// PC-relatively
fn data_gv(func: &mut Function, index: u32) -> GlobalValue {
    let name = func.declare_imported_user_function(UserExternalName::new(NS_DATA, index));
    func.create_global_value(GlobalValueData::Symbol {
        name: ExternalName::user(name),
        offset: Imm64::new(0),
        colocated: true,
        tls: false,
    })
}

/// Compiled functions, constants and an import table, laid out as loaded at address 0
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Image {
    bytes: Vec<u8>,
    /// Each exported function and its offset
    funcs: Vec<(String, u32)>,
    /// The import table's entries, 8 bytes each from `imports_at`
    imports: Vec<Import>,
    imports_at: u32,
}

/// A relocation in one function, to resolve once the image's layout is known
struct Fixup {
    /// Bytes into the function
    offset: u32,
    kind: Reloc,
    target: Target,
    addend: i64,
}

enum Target {
    Constant(u32),
    Imports,
    Internal(u32),
}

/// A function an image exports
#[derive(Clone, Copy, Debug)]
pub(crate) struct Export<'a> {
    pub(crate) name: &'a str,
    /// Whether its native signature starts with a context pointer it ignores, as the model
    /// ABI's table calls it, so the host's table points at the code itself
    pub(crate) ctx: bool,
}

impl<'a> Export<'a> {
    /// `name` called with its own parameters only
    pub(crate) const fn plain(name: &'a str) -> Self {
        Export { name, ctx: false }
    }

    /// `name` called as the model ABI calls a table entry, with the context pointer first
    pub(crate) const fn abi(name: &'a str) -> Self {
        Export { name, ctx: true }
    }
}

impl Image {
    /// Compiles the functions `exports` of `m` and their private callees, as functions
    /// whose by-value parameters are scalars, references are pointers and the sink is a
    /// [`crate::Sink`] pointer last, after an ignored context pointer for an [`Export::abi`];
    /// `runtime` says whether the code may call the checker's runtime, which it must then be
    /// loaded with
    pub(crate) fn compile(
        m: &Module,
        exports: &[Export<'_>],
        runtime: bool,
    ) -> Result<Self, Error> {
        Self::compile_on(m, exports, runtime, codegen_threads())
    }

    /// [`Image::compile`] generating the functions' code on at most `threads` threads: the
    /// image is the same byte for byte whatever `threads` is
    pub(crate) fn compile_on(
        m: &Module,
        exports: &[Export<'_>],
        runtime: bool,
        threads: NonZeroUsize,
    ) -> Result<Self, Error> {
        let isa = host_isa()?;
        let call_conv = isa.default_call_conv();
        let consts = consts(m)?;
        let data = consts
            .iter()
            .enumerate()
            .map(|(k, c)| (c.name.clone(), k as u32))
            .collect();
        let cx = lower::ModuleCx::new(m, data, runtime).map_err(|(item, e)| Error::new(item, e))?;
        let mut syms = Syms {
            isa: isa.clone(),
            imports: Vec::new(),
            internal: Vec::new(),
        };

        // translating stays serial: lowering a body registers the imports and private callees
        // it calls, which numbers them in the order the bodies are met
        let mut fctx = FunctionBuilderContext::new();
        let mut bodies: Vec<(&str, Function)> = Vec::new();
        // lowering a body queues only the private callees it actually calls
        while bodies.len() < exports.len() + syms.internal.len() {
            let k = bodies.len();
            let (name, entry) = match exports.get(k) {
                Some(export) => (export.name, lower::Entry::Export { ctx: export.ctx }),
                None => (
                    syms.internal[k - exports.len()].as_str(),
                    lower::Entry::Internal,
                ),
            };
            let f = m
                .func(name)
                .ok_or_else(|| Error::new(name, "the model has no such function"))?;
            let name = f.name.as_str();
            let sig = match entry {
                lower::Entry::Export { ctx } => {
                    crate::signature(f, call_conv, ctx).map_err(|e| Error::new(name, e))?
                }
                lower::Entry::Internal => lower::internal_signature(f, &syms),
            };
            let index = u32::try_from(k).map_err(|_| Error::new(name, "too many functions"))?;
            let mut func = Function::with_name_signature(UserFuncName::user(0, index), sig);
            {
                let b = FunctionBuilder::new(&mut func, &mut fctx);
                lower::translate(&cx, &mut syms, b, f, entry).map_err(|e| Error::new(name, e))?;
            }
            bodies.push((name, func));
        }
        let funcs = codegen_all(&*isa, bodies, threads)?;

        // code, then constants, then the import table
        let mut bytes = Vec::new();
        let mut placed = Vec::with_capacity(funcs.len());
        for (_, code, align, _) in &funcs {
            pad_to(&mut bytes, *align as usize);
            placed.push(bytes.len());
            bytes.extend_from_slice(code);
        }
        let mut const_at = Vec::with_capacity(consts.len());
        for c in &consts {
            pad_to(&mut bytes, c.align);
            const_at.push(bytes.len());
            bytes.extend_from_slice(&c.bytes);
        }
        pad_to(&mut bytes, 8);
        let imports_at = bytes.len();
        bytes.resize(imports_at + 8 * syms.imports.len(), 0);
        let too_big = || Error::new("module", "the compiled code exceeds 2 GiB");
        if bytes.len() > i32::MAX as usize {
            return Err(too_big());
        }

        for ((name, _, _, fixups), &start) in funcs.iter().zip(&placed) {
            for x in fixups {
                let target = match x.target {
                    Target::Imports => imports_at,
                    Target::Internal(i) => {
                        *placed.get(exports.len() + i as usize).ok_or_else(|| {
                            Error::new(*name, format!("no private function of index {i}"))
                        })?
                    }
                    Target::Constant(k) => *const_at
                        .get(k as usize)
                        .ok_or_else(|| Error::new(*name, format!("no constant of index {k}")))?,
                };
                let at = start + x.offset as usize;
                let what = target as i64 + x.addend;
                apply(&mut bytes, at, x.kind, what).map_err(|e| Error::new(*name, e))?;
            }
        }
        Ok(Image {
            bytes,
            funcs: funcs
                .iter()
                .zip(&placed)
                .take(exports.len())
                .map(|((n, ..), &at)| (n.to_string(), at as u32))
                .collect(),
            imports: syms.imports,
            imports_at: imports_at as u32,
        })
    }

    /// Copies the image into executable memory, with the import table filled from `hosts`, in
    /// this process
    pub(crate) fn load(&self, hosts: &Hosts) -> Result<Loaded, Error> {
        let addrs = self
            .imports
            .iter()
            .map(|i| i.address(hosts))
            .collect::<Result<Vec<_>, _>>()?;
        let at = self.imports_at as usize;
        let end = addrs.len().checked_mul(8).and_then(|n| at.checked_add(n));
        if (!addrs.is_empty() && !at.is_multiple_of(8)) || end.is_none_or(|e| e > self.bytes.len())
        {
            return Err(Error::new(
                "module",
                "the import table lies outside the code",
            ));
        }
        let mem = ExecMem::new(&self.bytes, |dst| {
            for (k, a) in addrs.iter().enumerate() {
                dst[at + 8 * k..at + 8 * k + 8].copy_from_slice(&(*a as u64).to_le_bytes());
            }
        })
        .map_err(|e| Error::new("module", format!("map the compiled code executable: {e}")))?;
        let base = mem.base();
        let ptrs = self
            .funcs
            .iter()
            // SAFETY: `encode`'s reader and `compile` keep each offset inside the image
            .map(|(n, off)| (n.clone(), unsafe { base.add(*off as usize) }))
            .collect();
        Ok(Loaded {
            code: Code {
                _mem: mem,
                arena: self
                    .imports
                    .contains(&Import::ArenaCtx)
                    .then(|| hosts.arena.clone())
                    .flatten(),
            },
            ptrs,
        })
    }

    /// The bytes the image maps
    pub(crate) fn size(&self) -> usize {
        self.bytes.len()
    }

    /// Appends the image to `out`
    pub(crate) fn encode(&self, out: &mut Vec<u8>) {
        put_bytes(out, &self.bytes);
        put_u32(out, self.funcs.len() as u32);
        for (n, off) in &self.funcs {
            put_bytes(out, n.as_bytes());
            put_u32(out, *off);
        }
        put_bytes(
            out,
            &self.imports.iter().map(|i| i.code()).collect::<Vec<u8>>(),
        );
        put_u32(out, self.imports_at);
    }

    /// The image `encode` appended at the front of `r`, checked so that loading it never
    /// writes or points outside it
    pub(crate) fn decode(r: &mut Reader<'_>) -> Result<Self, String> {
        let bytes = r.bytes()?.to_vec();
        let n = r.u32()? as usize;
        let mut funcs = Vec::with_capacity(n.min(64));
        for _ in 0..n {
            let name = String::from_utf8(r.bytes()?.to_vec())
                .map_err(|_| "a function name that is not UTF-8")?;
            let off = r.u32()?;
            if off as usize >= bytes.len() {
                return Err(format!("function {name} starts past the code"));
            }
            funcs.push((name, off));
        }
        let imports = r
            .bytes()?
            .iter()
            .map(|&c| Import::from_code(c).ok_or_else(|| format!("unknown import {c}")))
            .collect::<Result<Vec<_>, _>>()?;
        let imports_at = r.u32()?;
        let end = imports
            .len()
            .checked_mul(8)
            .and_then(|n| (imports_at as usize).checked_add(n));
        if !imports_at.is_multiple_of(8) || end.is_none_or(|e| e > bytes.len()) {
            return Err("an import table outside the code".into());
        }
        Ok(Image {
            bytes,
            funcs,
            imports,
            imports_at,
        })
    }
}

/// An image loaded into executable memory, and where its exported functions are
pub(crate) struct Loaded {
    pub(crate) code: Code,
    ptrs: HashMap<String, *const u8>,
}

impl Loaded {
    /// Whether the image exports `name`
    pub(crate) fn has(&self, name: &str) -> bool {
        self.ptrs.contains_key(name)
    }

    /// The address of `name`, which the image must export
    pub(crate) fn ptr(&self, name: &str) -> Result<*const u8, Error> {
        self.ptrs
            .get(name)
            .copied()
            .ok_or_else(|| Error::new(name, "the compiled code has no such function"))
    }

    pub(crate) fn into_ptrs(self) -> (Code, HashMap<String, *const u8>) {
        (self.code, self.ptrs)
    }
}

/// Executable memory holding compiled code, which every pointer into it borrows, with the
/// arena the code calls, which must outlive it
pub(crate) struct Code {
    _mem: ExecMem,
    arena: Option<Arc<Arena>>,
}

impl Code {
    /// The arena the code calls, for code that calls one
    pub(crate) fn arena(&self) -> Option<&Arc<Arena>> {
        self.arena.as_ref()
    }
}

/// Writes the value `what` (an image offset) for the relocation `kind` at `at`, as the code
/// will read it loaded at any page-aligned address
fn apply(bytes: &mut [u8], at: usize, kind: Reloc, what: i64) -> Result<(), String> {
    let Some(field) = bytes.get_mut(at..at + 4) else {
        return Err(format!("a {kind:?} relocation past the code"));
    };
    let mut patch32 = |f: &dyn Fn(u32) -> u32| -> Result<(), String> {
        let old = u32::from_le_bytes((*field).try_into().expect("4 bytes"));
        field.copy_from_slice(&f(old).to_le_bytes());
        Ok(())
    };
    let at = at as i64;
    match kind {
        Reloc::Arm64Call => {
            let delta = what - at;
            if delta % 4 != 0 || !(-(1 << 27)..(1 << 27)).contains(&delta) {
                return Err("a misaligned or distant Arm64 call".into());
            }
            patch32(&|i| (i & 0xfc00_0000) | ((delta >> 2) as u32 & 0x03ff_ffff))
        }
        Reloc::X86PCRel4 | Reloc::X86CallPCRel4 => {
            let pcrel = i32::try_from(what - at).map_err(|_| "a PC-relative reference too far")?;
            patch32(&|_| pcrel as u32)
        }
        Reloc::Aarch64AdrPrelPgHi21 => {
            // a page-aligned load address keeps the pages' distance
            let page = |x: i64| x & !0xfff;
            let hi21 = ((page(what) - page(at)) >> 12) as u32;
            patch32(&|i| i | ((hi21 & 0x3) << 29) | ((hi21 & 0x1f_fffc) << 3))
        }
        Reloc::Aarch64AddAbsLo12Nc => {
            let lo12 = (what as u32) & 0xfff;
            patch32(&|i| i | (lo12 << 10))
        }
        k => Err(format!(
            "Cranelift emitted a {k:?} relocation, which the image cannot resolve"
        )),
    }
}

fn pad_to(bytes: &mut Vec<u8>, align: usize) {
    bytes.resize(bytes.len().next_multiple_of(align.max(1)), 0);
}

/// An aggregate constant laid out as the compiled code reads memory, for the indexing a
/// constant index cannot fold
struct ConstData {
    name: String,
    bytes: Vec<u8>,
    align: usize,
}

fn consts(m: &Module) -> Result<Vec<ConstData>, Error> {
    let mut out = Vec::new();
    for c in &m.consts {
        if !matches!(c.ty, Ty::Array(..) | Ty::Tuple(_)) {
            continue;
        }
        let (size, align) = lower::size_align(&c.ty).map_err(|e| Error::new(&c.name, e))?;
        let mut bytes = vec![0u8; size as usize];
        crate::write_const(&c.value, &c.ty, &mut bytes, 0).map_err(|e| Error::new(&c.name, e))?;
        out.push(ConstData {
            name: c.name.clone(),
            bytes,
            align: align.max(8) as usize,
        });
    }
    Ok(out)
}

/// One function's machine code: its name, bytes, alignment and the relocations to resolve
/// once the image is laid out
type Generated<'a> = (&'a str, Vec<u8>, u32, Vec<Fixup>);

/// The stack each code generation thread gets: Cranelift's passes keep their own work lists,
/// so this is headroom for the largest bodies, well past what the calling thread has
const CODEGEN_STACK: usize = 16 << 20;

/// Bodies at or under this many instructions in all are generated on the calling thread, as
/// starting threads costs more than they take
const CODEGEN_SERIAL_INSTS: usize = 4_000;

/// The threads code generation may use: every CPU this process may run on
pub(crate) fn codegen_threads() -> NonZeroUsize {
    std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN)
}

/// Generates the machine code of each of `bodies`, on at most `threads` threads, in the order
/// given whatever thread generated each, so the image does not depend on how many ran; of the
/// bodies that fail, the first in that order gives the error
fn codegen_all<'a>(
    isa: &dyn TargetIsa,
    bodies: Vec<(&'a str, Function)>,
    threads: NonZeroUsize,
) -> Result<Vec<Generated<'a>>, Error> {
    let insts: usize = bodies.iter().map(|(_, f)| f.dfg.num_insts()).sum();
    let threads = threads.get().min(bodies.len());
    if threads <= 1 || insts <= CODEGEN_SERIAL_INSTS {
        return bodies
            .into_iter()
            .map(|(name, func)| codegen(isa, name, func))
            .collect();
    }
    let n = bodies.len();
    // the largest bodies go first, so no thread is left with a large one at the end
    let mut queue: Vec<(usize, &'a str, Function)> = bodies
        .into_iter()
        .enumerate()
        .map(|(k, (name, func))| (k, name, func))
        .collect();
    queue.sort_by_key(|(k, _, f)| (f.dfg.num_insts(), std::cmp::Reverse(*k)));
    let queue = Mutex::new(queue);
    let failed = AtomicBool::new(false);
    let mut out: Vec<Option<Result<Generated<'a>, Error>>> = (0..n).map(|_| None).collect();
    let done = std::thread::scope(|s| {
        let workers: Result<Vec<_>, _> = (0..threads)
            .map(|_| {
                std::thread::Builder::new()
                    .stack_size(CODEGEN_STACK)
                    .spawn_scoped(s, || {
                        let mut mine = Vec::new();
                        while !failed.load(Ordering::Relaxed) {
                            let next = queue.lock().unwrap_or_else(|p| p.into_inner()).pop();
                            let Some((k, name, func)) = next else { break };
                            let r = codegen(isa, name, func);
                            if r.is_err() {
                                failed.store(true, Ordering::Relaxed);
                            }
                            mine.push((k, r));
                        }
                        mine
                    })
            })
            .collect();
        let workers = match workers {
            Ok(w) => w,
            Err(e) => {
                return Err(Error::new(
                    "module",
                    format!("start a code generation thread: {e}"),
                ));
            }
        };
        let mut done = Vec::with_capacity(n);
        for w in workers {
            done.extend(w.join().unwrap_or_else(|p| std::panic::resume_unwind(p)));
        }
        Ok(done)
    })?;
    for (k, r) in done {
        out[k] = Some(r);
    }
    // with no failure every body was generated; with one, bodies may be left ungenerated
    let mut funcs = Vec::with_capacity(n);
    for r in out {
        match r {
            Some(Ok(g)) => funcs.push(g),
            Some(Err(e)) => return Err(e),
            None => {}
        }
    }
    match funcs.len() == n {
        true => Ok(funcs),
        false => Err(Error::new(
            "module",
            "code generation stopped without the failure that stopped it",
        )),
    }
}

/// The machine code of the translated body `func` of `name`
fn codegen<'a>(isa: &dyn TargetIsa, name: &'a str, func: Function) -> Result<Generated<'a>, Error> {
    let mut ctx = Context::for_function(func);
    let code = ctx
        .compile(isa, &mut ControlPlane::default())
        .map_err(|e| Error::new(name, codegen_error(&e.inner, e.func)))?;
    let align = code
        .buffer
        .min_alignment
        .max(isa.function_alignment().preferred);
    let bytes = code.code_buffer().to_vec();
    let relocs = code.buffer.relocs().to_vec();
    let mut fixups = Vec::with_capacity(relocs.len());
    for r in &relocs {
        let target = match &r.target {
            RelocTarget::ExternalName(ExternalName::User(u)) => {
                let n = &ctx.func.params.user_named_funcs()[*u];
                match (n.namespace, n.index) {
                    (NS_DATA, IMPORT_TABLE) => Target::Imports,
                    (NS_DATA, i) => Target::Constant(i),
                    (NS_INTERNAL, i) => Target::Internal(i),
                    _ => return Err(Error::new(name, format!("a relocation against {n:?}"))),
                }
            }
            t => {
                return Err(Error::new(
                    name,
                    format!("Cranelift emitted a relocation the image cannot resolve: {t:?}"),
                ));
            }
        };
        fixups.push(Fixup {
            offset: r.offset,
            kind: r.kind,
            target,
            addend: r.addend,
        });
    }
    Ok((name, bytes, align, fixups))
}

fn codegen_error(e: &cranelift_codegen::CodegenError, func: &Function) -> String {
    match e {
        cranelift_codegen::CodegenError::Verifier(errs) => format!(
            "Cranelift rejected the IR: {}",
            cranelift_codegen::print_errors::pretty_verifier_error(func, None, errs.clone())
        ),
        e => format!("Cranelift: {e}"),
    }
}

/// The host's ISA, optimizing for speed, made once per process
pub(crate) fn host_isa() -> Result<Arc<dyn TargetIsa>, Error> {
    static ISA: OnceLock<Result<Arc<dyn TargetIsa>, Error>> = OnceLock::new();
    ISA.get_or_init(make_host_isa).clone()
}

fn make_host_isa() -> Result<Arc<dyn TargetIsa>, Error> {
    let err = |e: String| Error::new("module", format!("set up Cranelift for the host: {e}"));
    let mut flags = settings::builder();
    for (k, v) in [
        ("opt_level", "speed"),
        // the image reaches its own data PC-relatively, and nothing else
        ("is_pic", "false"),
        // nothing unwinds through the code (see the module's docs)
        ("unwind_info", "false"),
        (
            "enable_verifier",
            if cfg!(debug_assertions) {
                "true"
            } else {
                "false"
            },
        ),
    ] {
        flags.set(k, v).map_err(|e| err(e.to_string()))?;
    }
    let isa = cranelift_native::builder()
        .map_err(|e| err(e.to_string()))?
        .finish(settings::Flags::new(flags))
        .map_err(|e| err(e.to_string()))?;
    if isa.pointer_type() != types::I64 {
        return Err(err("a 64-bit host is required".into()));
    }
    Ok(isa)
}

/// The code generation target an image is compiled for: the triple, the CPU features the ISA
/// uses and every Cranelift setting, so an image is only ever loaded where it was built for
pub fn target_id() -> Result<String, Error> {
    let isa = host_isa()?;
    let features: Vec<String> = isa.isa_flags().iter().map(|v| v.to_string()).collect();
    Ok(format!(
        "{} [{}] [{}]",
        isa.triple(),
        features.join(" "),
        isa.flags()
    ))
}

pub(crate) fn put_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

pub(crate) fn put_bytes(out: &mut Vec<u8>, b: &[u8]) {
    put_u32(out, b.len() as u32);
    out.extend_from_slice(b);
}

/// Reads what `put_u32` and `put_bytes` wrote, refusing to read past the end
pub(crate) struct Reader<'a>(pub(crate) &'a [u8]);

impl<'a> Reader<'a> {
    pub(crate) fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        if n > self.0.len() {
            return Err("the file ends early".into());
        }
        let (head, rest) = self.0.split_at(n);
        self.0 = rest;
        Ok(head)
    }

    pub(crate) fn u32(&mut self) -> Result<u32, String> {
        Ok(u32::from_le_bytes(
            self.take(4)?.try_into().expect("4 bytes"),
        ))
    }

    pub(crate) fn u64(&mut self) -> Result<u64, String> {
        Ok(u64::from_le_bytes(
            self.take(8)?.try_into().expect("8 bytes"),
        ))
    }

    pub(crate) fn bytes(&mut self) -> Result<&'a [u8], String> {
        let n = self.u32()? as usize;
        self.take(n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn load_rejects_out_of_range_import_table() {
        let hosts = Hosts::default();
        for (bytes_len, imports_at) in [(8, 8), (8, 4), (8, u32::MAX)] {
            let img = Image {
                bytes: vec![0; bytes_len],
                funcs: Vec::new(),
                imports: vec![Import::I128],
                imports_at,
            };
            let err = img
                .load(&hosts)
                .err()
                .expect("out-of-range import table must fail load");
            assert_eq!(err.item, "module");
            assert!(err.reason.contains("import table"), "{err}");
        }
    }
}
