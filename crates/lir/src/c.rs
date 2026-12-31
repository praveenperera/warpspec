//! The C-family emitter: the IR as MSL for Metal or as CUDA C++ for NVRTC
//!
//! MSL and CUDA are C++ underneath, so they share this emitter and differ only in spellings:
//! type names, address-space qualifiers, how a constant and a function are
//! declared, literal suffixes. The output defines `successors`, `invariants_hold`,
//! `fingerprint` and `CHECK_DEADLOCK` over `State` for the backend's BFS kernels, which also
//! supply the prelude of `ws_*` helpers: metal/msl/prelude.metal for MSL, the CUDA backend's
//! prelude for CUDA. Executable models also supply both trace walks. Only probes may
//! export lowered liveness atoms while temporal verdicts require the CPU
//!
//! C++ leaves undefined or spells differently what Rust defines, so: signed `+ - *` and
//! negation wrap through helpers, a shift by an amount not known to be in range goes through
//! a helper that masks it, every binary expression is parenthesized (Rust ranks `&` above
//! `==`, C++ below), and an 8- or 16-bit result is cast back to its type, since C++ promotes
//! those operands to int. Labeled and expression blocks are hoisted into structured C/MSL
//! control flow (`do { ... } while (false);` plus an exit flag when an exit leaves a nested
//! loop or switch) with no lambdas, GNU statement expressions, or `goto`, so both CUDA/NVRTC
//! and Apple Metal MSL compile them identically
//!
//! What traps in the other backends (an index out of range, a zero divisor, `MIN / -1`, code
//! that cannot be reached) is undefined in C++, so it goes through a checked helper
//! ([`Guard`]) unless a literal operand rules it out. The helper traps the kernel in CUDA and
//! the process in a host build. MSL has no trap, so there every function takes the flag
//! `ws_trap`, which a failed check sets. From then on no loop goes round again and nothing
//! reaches the sink, and the exported functions return codes no host takes for an answer:
//! `successors` reports an encoding overflow, the trace walks a saturated count,
//! `invariants_hold` a code that names no check, the liveness atoms [`LIVE_TRAPPED`].
//! `fingerprint` has no code to return, so it gives a key of its own and `invariants_hold`,
//! which the kernels call on every state with a new key, reports its trap

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

use crate::ModelMeta;
use crate::analysis::{index_below, safe_divisor};
use crate::build::{block_diverges, reachable_stmts, visit_reachable};
use crate::gpu::{self, Blocker, Capabilities, EntryPoint, IntegerLimit, PrunedCoverage, Reducer};
use crate::ir::{
    Arg, Arm, BinOp, Block, Const, ConstVal, Expr, ExprKind, Func, Int, Intrinsic, Label, Liveness,
    Module, Pass, Place, SinkCall, Stmt, Ty, UnOp,
};
use crate::meta::{LIVE_TRAPPED, Pruned};
use crate::verify::{CPU_ONLY_FNS, GpuModule, Purpose};

type R<T> = Result<T, String>;

/// The language the emitter writes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Dialect {
    /// Metal Shading Language, for metal/msl/bfs.metal; its 128-bit integers are the
    /// prelude's two-word `ws_u128` and `ws_i128`
    Msl,
    /// CUDA C++ for NVRTC; the same text compiles as host C++ under `WS_HOST`, where the
    /// prelude's `WS_FN` and `WS_CONST` drop the device qualifiers
    Cuda,
}

impl Dialect {
    /// Widest integer the dialect's compiler accepts on this platform, the one owner of that
    /// limit for the lowering, the options NVRTC takes and what it is asked to compile. NVRTC
    /// has `__int128` only where the host's C++ does, which MSVC on Windows does not
    pub const fn integer_limit(self) -> IntegerLimit {
        match self {
            Self::Cuda if cfg!(windows) => IntegerLimit::Bits64,
            Self::Cuda | Self::Msl => IntegerLimit::Bits128,
        }
    }

    /// The GPU backend that compiles this dialect
    pub fn backend(self) -> &'static str {
        match self {
            Dialect::Msl => "Metal",
            Dialect::Cuda => "CUDA",
        }
    }
}

/// The C++ dialects, which share this emitter
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cxx {
    Msl,
    Cuda,
}

impl Cxx {
    fn int(self, i: Int) -> R<&'static str> {
        Ok(match (self, i) {
            (Cxx::Msl, Int::I8) => "char",
            (Cxx::Msl, Int::I16) => "short",
            (Cxx::Msl, Int::I32) => "int",
            (Cxx::Msl, Int::I64) => "long",
            (Cxx::Msl, Int::U8) => "uchar",
            (Cxx::Msl, Int::U16) => "ushort",
            (Cxx::Msl, Int::U32) => "uint",
            (Cxx::Msl, Int::U64) => "ulong",
            (Cxx::Msl, Int::I128) => "ws_i128",
            (Cxx::Msl, Int::U128) => "ws_u128",
            (Cxx::Cuda, Int::I8) => "ws_i8",
            (Cxx::Cuda, Int::I16) => "ws_i16",
            (Cxx::Cuda, Int::I32) => "ws_i32",
            (Cxx::Cuda, Int::I64) => "ws_i64",
            (Cxx::Cuda, Int::I128) => "ws_i128",
            (Cxx::Cuda, Int::U8) => "ws_u8",
            (Cxx::Cuda, Int::U16) => "ws_u16",
            (Cxx::Cuda, Int::U32) => "ws_u32",
            (Cxx::Cuda, Int::U64) => "ws_u64",
            (Cxx::Cuda, Int::U128) => "ws_u128",
        })
    }

    /// The qualifier of a reference to a function's own memory
    fn thread(self) -> &'static str {
        match self {
            Cxx::Msl => "thread ",
            Cxx::Cuda => "",
        }
    }

    /// How a function is declared
    fn func(self) -> &'static str {
        match self {
            Cxx::Msl => "inline",
            Cxx::Cuda => "WS_FN",
        }
    }

    /// How a program-scope constant is declared
    fn constant(self) -> &'static str {
        match self {
            Cxx::Msl => "constant",
            Cxx::Cuda => "WS_CONST",
        }
    }

    fn array(self, elem: &str, n: u64) -> String {
        // a zero-length C array cannot bind a reference, even for a comparison
        let n = n.max(1);
        match self {
            Cxx::Msl => format!("array<{elem}, {n}>"),
            Cxx::Cuda => format!("ws_array<{elem}, {n}>"),
        }
    }

    /// An array value from its elements
    fn array_lit(self, ty: &str, parts: &[String]) -> String {
        match self {
            Cxx::Msl => format!("{ty}{{{}}}", parts.join(", ")),
            // ws_array is a struct around a C array
            Cxx::Cuda => format!("{ty}{{{{{}}}}}", parts.join(", ")),
        }
    }

    fn cast(self, ty: &str, code: &str) -> String {
        match self {
            Cxx::Msl => format!("{ty}({code})"),
            Cxx::Cuda => format!("(({ty})({code}))"),
        }
    }

    /// `c`, an integer of type `from`, cast to another integer type `to`. MSL's 128-bit struct
    /// widens through a 64-bit value of the source's signedness, which the prelude zero- or
    /// sign-extends, and narrows by its low half, which C++'s own conversion truncates
    fn int_cast(self, from: Int, to: Int, c: &str) -> R<String> {
        let name = self.int(to)?;
        if self == Cxx::Cuda || (from.bits() < 128 && to.bits() < 128) {
            return Ok(self.cast(name, c));
        }
        Ok(if to.bits() < 128 {
            self.cast(name, &format!("ws_lo({c})"))
        } else if from.bits() == 128 {
            format!("{name}_of({c})")
        } else {
            let via = if from.signed() { "long" } else { "ulong" };
            format!("{name}_of({})", self.cast(via, c))
        })
    }

    /// The parameter by which every function takes the trap flag, in MSL alone
    fn trap_param(self) -> Option<String> {
        match self {
            Cxx::Msl => Some(format!("thread uint& {TRAP}")),
            Cxx::Cuda => None,
        }
    }

    /// The argument that passes the trap flag on
    fn trap_arg(self) -> Option<String> {
        match self {
            Cxx::Msl => Some(TRAP.into()),
            Cxx::Cuda => None,
        }
    }

    /// The statement that traps. MSL's only marks the trap, so a return follows it
    fn trap(self) -> String {
        match self {
            Cxx::Msl => format!("{TRAP} = 1u;"),
            Cxx::Cuda => format!("{TRAP}();"),
        }
    }

    /// Whether `t` is an integer of 64-bit words, whose equality MSL takes by [`word_equality`]
    fn by_halves(self, t: &Ty) -> bool {
        self == Cxx::Msl && t.int().is_some_and(|i| i.bits() >= 64)
    }

    /// The test that `a` and `b`, scalars of type `t`, are equal
    fn equal(self, t: &Ty, a: &str, b: &str) -> String {
        if self.by_halves(t) {
            format!("ws_eq({a}, {b})")
        } else {
            format!("({a} == {b})")
        }
    }

    /// The test that `a` and `b`, scalars of type `t`, differ
    fn unequal(self, t: &Ty, a: &str, b: &str) -> String {
        if self.by_halves(t) {
            format!("(!ws_eq({a}, {b}))")
        } else {
            format!("({a} != {b})")
        }
    }

    fn min_max(self, max: bool) -> &'static str {
        match (self, max) {
            (Cxx::Msl, false) => "min",
            (Cxx::Msl, true) => "max",
            (Cxx::Cuda, false) => "ws_min",
            (Cxx::Cuda, true) => "ws_max",
        }
    }

    /// `v` as a literal of type `i`, `v` in range (u128 above i128::MAX as its twin)
    fn lit(self, i: Int, v: i128) -> R<String> {
        let name = self.int(i)?;
        if !i.holds(v) && !(i == Int::U128 && v < 0) {
            return Err(format!("literal {v} is out of range for {i:?}"));
        }
        let (l, ul) = match self {
            Cxx::Msl => ("l", "ul"),
            Cxx::Cuda => ("ll", "ull"),
        };
        Ok(match i {
            Int::U64 => format!("{v}{ul}"),
            Int::U32 => format!("{v}u"),
            Int::U8 | Int::U16 => self.cast(name, &format!("{v}u")),
            // the most negative value has no positive literal to negate
            Int::I64 if v == i.min() => format!("(-9223372036854775807{l} - 1{l})"),
            Int::I64 => format!("{v}{l}"),
            Int::I32 if v == i.min() => "(-2147483647 - 1)".into(),
            Int::I32 => format!("{v}"),
            Int::I8 | Int::I16 => self.cast(name, &v.to_string()),
            // MSL's 128-bit integers are the prelude's structs, built from their halves
            Int::U128 | Int::I128 if self == Cxx::Msl => {
                let bits = v as u128;
                format!("{name}({}ul, {}ul)", bits as u64, (bits >> 64) as u64)
            }
            // C has no 128-bit literals: build one from its 64-bit halves
            Int::U128 | Int::I128 => {
                let bits = v as u128;
                let (hi, lo) = ((bits >> 64) as u64, bits as u64);
                let wide = if hi == 0 {
                    format!("((ws_u128){lo}{ul})")
                } else {
                    format!("((((ws_u128){hi}{ul}) << 64) | (ws_u128){lo}{ul})")
                };
                if i == Int::I128 {
                    format!("((ws_i128){wide})")
                } else {
                    wide
                }
            }
        })
    }
}

/// Emit a C-family model or library after admitting its checks and compiler limits
pub fn emit<P: Purpose>(m: &GpuModule<P>, d: Dialect) -> Result<String, Blocker> {
    emit_model(m, "model", d, d.integer_limit()).map(|(code, _, _)| code)
}

pub(crate) fn emit_model<P: Purpose>(
    m: &GpuModule<P>,
    name: &str,
    d: Dialect,
    requested: IntegerLimit,
) -> Result<(String, ModelMeta, Capabilities), Blocker> {
    let meta = gpu::metadata(m, name, d)?;
    let cxx = match d {
        Dialect::Msl => Cxx::Msl,
        Dialect::Cuda => Cxx::Cuda,
    };
    let limit = d.integer_limit().min(requested);
    if P::VERDICT {
        gpu::check_search_limits(&meta, limit)?;
    } else {
        gpu::check_widths(&meta, limit)?;
    }
    let entries = entry_points(m).map_err(|why| Blocker::construct(d.backend(), why))?;
    let (code, emits_pruned) =
        emit_text(m, cxx, &entries).map_err(|why| Blocker::construct(d.backend(), why))?;
    let pruned = match (
        &meta.pruned,
        m.shape().is_some_and(|s| s.pruned),
        emits_pruned,
    ) {
        (Pruned::None, false, false) => PrunedCoverage::NotRequired,
        (Pruned::Skipped, false, false) => PrunedCoverage::Skipped,
        // initialization can prune states even when every successor is kept
        (Pruned::Checked(_), true, _) => PrunedCoverage::Checked,
        _ => return Err(Blocker::pruned_checks(d.backend())),
    };
    let capabilities = Capabilities {
        entries,
        limit,
        integer_bits: meta.int_bits,
        key_bits: FINGERPRINT.bits(),
        reducer: Reducer::of(&meta),
        pruned,
    };
    Ok((code, meta, capabilities))
}

const FINGERPRINT: Int = Int::U64;

fn emit_text(m: &Module, d: Cxx, entries: &BTreeSet<EntryPoint>) -> R<(String, bool)> {
    let mut e = Emitter {
        d,
        tuples: Vec::new(),
        emits_pruned: false,
        guards: BTreeSet::new(),
        trapping: HashSet::new(),
    };
    let mut consts = String::new();
    for c in &m.consts {
        e.constant(c, &mut consts)
            .map_err(|err| format!("constant {}: {err}", c.name))?;
    }
    let mut protos = String::new();
    let mut fns = String::new();
    // only reachable calls can contradict a search that declares no pruned checks
    let by_name: HashMap<_, _> = m.all_funcs().map(|f| (f.name.as_str(), f)).collect();
    let mut reachable = HashSet::new();
    let mut search = HashSet::new();
    for root in std::iter::once(by_name[EntryPoint::Successors.name()]).chain(
        m.all_funcs()
            .filter(|f| !CPU_ONLY_FNS.contains(&f.name.as_str())),
    ) {
        if !reachable.insert(root.name.as_str()) {
            continue;
        }
        let mut stack = vec![root];
        while let Some(cur) = stack.pop() {
            if root.name == EntryPoint::Successors.name() {
                search.insert(cur.name.as_str());
            }
            visit_reachable(&cur.body, &mut |expr| {
                if let ExprKind::Call { func, .. } = &expr.kind
                    && let Some(&target) = by_name.get(func.as_str())
                    && reachable.insert(target.name.as_str())
                {
                    stack.push(target);
                }
            });
        }
    }
    let const_names: HashSet<&str> = m.consts.iter().map(|c| c.name.as_str()).collect();
    let mut checks_pruned = false;
    for f in m
        .all_funcs()
        .filter(|f| reachable.contains(f.name.as_str()))
    {
        if const_names.contains(f.name.as_str()) {
            return Err(format!(
                "function `{}` collides with a constant of the same name",
                f.name
            ));
        }
        let head = e.head(f).map_err(|err| format!("{}: {err}", f.name))?;
        writeln!(protos, "{head};").unwrap();
        e.emits_pruned = false;
        let body = FnEmitter::new(&mut e, m, f)
            .run()
            .map_err(|err| format!("{}: {err}", f.name))?;
        checks_pruned |= e.emits_pruned && search.contains(f.name.as_str());
        write!(fns, "{head} {{\n{body}}}\n\n").unwrap();
    }

    let mut out = String::from("// emitted from typed model IR by warpspec-lir\n\n");
    for i in 0..e.tuples.len() {
        let ts = e.tuples[i].clone();
        write!(out, "struct ws_tup{i} {{").unwrap();
        for (j, t) in ts.iter().enumerate() {
            write!(out, " {} f{j};", e.ty(t)?).unwrap();
        }
        out.push_str(" };\n");
    }
    out.push_str(&consts);
    out.push('\n');
    if d == Cxx::Msl {
        out.push_str(&word_equality());
    }
    if d == Cxx::Cuda && !e.trapping.is_empty() {
        // __trap stops the kernel as PTX's `trap` does, and the driver call that waits for it
        // fails
        writeln!(
            out,
            "WS_FN void {TRAP}() {{\n#ifdef __CUDACC__\n    __trap();\n#else\n    __builtin_trap();\n#endif\n}}"
        )
        .unwrap();
    }
    for g in &e.guards {
        out.push_str(&g.define(d)?);
    }
    out.push_str(&protos);
    out.push('\n');
    out.push_str(&fns);
    let (t, k, f) = (d.thread(), d.constant(), d.func());
    let (u32_, u64_) = (d.int(Int::U32)?, d.int(Int::U64)?);
    writeln!(out, "{k} bool CHECK_DEADLOCK = {};", m.meta.check_deadlock).unwrap();
    // how the kernels' sinks read a code `sink.pruned` takes, 0 for a model with no such code
    writeln!(
        out,
        "{k} {u32_} PRUNED_PROPERTY = {}u;\n{k} {u32_} PRUNED_TRUNCATED = {}u;",
        m.meta.pruned_property, m.meta.pruned_truncated
    )
    .unwrap();
    // the outcomes of a complete build in the ordered walk's events: the kept one the
    // counterexample kernels fingerprint and check, and the pruned one a walk also visits
    writeln!(
        out,
        "{k} {u32_} TRACED_KEPT = {}u;\n{k} {u32_} TRACED_PRUNED = {}u;\n{k} {u32_} TRACED_INTERMEDIATE = {}u;",
        warpspec_abi::TracedBuild::Kept.as_wire(),
        warpspec_abi::TracedBuild::Pruned.as_wire(),
        warpspec_abi::TracedBuild::Intermediate.as_wire()
    )
    .unwrap();
    let trapping = std::mem::take(&mut e.trapping);
    // MSL reports a trap in the key along with the invariants, which run on each new key
    let key_traps = d == Cxx::Msl && reaches(&by_name, FINGERPRINT_FN, &trapping);
    if d == Cxx::Msl {
        out.push_str(TRAP_KEY);
    }
    let live_trapped = format!("return {LIVE_TRAPPED:#x}u;");
    for &entry in entries {
        let name = entry.name();
        // MSL's wrappers own the trap flag and turn it into the entry point's own refusal
        let wrap = |out: &mut String, ret: &str, params: &str, args: &str, trapped: &str| match d {
            Cxx::Cuda => writeln!(
                out,
                "{f} {ret} {name}({params}) {{ return m_{name}({args}); }}"
            ),
            Cxx::Msl => {
                let key = if entry == EntryPoint::Invariants && key_traps {
                    format!("    m_{FINGERPRINT_FN}(s, {TRAP});\n")
                } else {
                    String::new()
                };
                writeln!(
                    out,
                    "{f} {ret} {name}({params}) {{\n    uint {TRAP} = 0u;\n    {ret} ws_ret = m_{name}({args}, {TRAP});\n{key}    if ({TRAP} != 0u) {{ {trapped} }}\n    return ws_ret;\n}}"
                )
            }
        };
        match entry {
            EntryPoint::Successors | EntryPoint::Trace | EntryPoint::Ordered => {
                out.push_str("template <typename S> ");
                let trapped = if entry == EntryPoint::Successors {
                    // a state that trapped has no count, so it is no deadlock either
                    "sink.overflow(); return 1u;".into()
                } else {
                    format!("return {}u;", warpspec_abi::SATURATED)
                };
                let params = format!("{t}const State& s, {t}S& sink");
                wrap(&mut out, u32_, &params, "s, sink", &trapped).unwrap();
            }
            EntryPoint::Invariants | EntryPoint::Fingerprint => {
                let ret = if entry == EntryPoint::Fingerprint {
                    d.int(FINGERPRINT)?
                } else {
                    u32_
                };
                let trapped = if entry == EntryPoint::Fingerprint {
                    "return ws_trap_key(s);".into()
                } else {
                    // names no invariant, which every host refuses
                    format!("return {}u;", warpspec_abi::INV_OVERFLOW)
                };
                wrap(&mut out, ret, &format!("{t}const State& s"), "s", &trapped).unwrap();
            }
            EntryPoint::LiveState | EntryPoint::LiveStep => {
                let Liveness::Lowered(l) = &m.live else {
                    unreachable!()
                };
                if entry == EntryPoint::LiveState {
                    let sw = l.state_words();
                    let sa = d.array(u64_, sw);
                    writeln!(out, "{k} {u32_} LIVE_SW = {sw};").unwrap();
                    let params = format!("{t}const State& s, bool init, {t}{sa}& out");
                    wrap(&mut out, u32_, &params, "s, init, out", &live_trapped).unwrap();
                } else {
                    let ew = l.step_words();
                    let ea = d.array(u64_, ew);
                    writeln!(out, "{k} {u32_} LIVE_EW = {ew};").unwrap();
                    let params =
                        format!("{t}const State& s, {t}const State& t, bool real, {t}{ea}& out");
                    wrap(&mut out, u32_, &params, "s, t, real, out", &live_trapped).unwrap();
                }
            }
        }
    }
    Ok((out, checks_pruned))
}

/// The key's function, as the kernels name it
const FINGERPRINT_FN: &str = EntryPoint::Fingerprint.name();

/// MSL's equality of 64- and 128-bit integers, and of arrays of them, by 32-bit halves
///
/// LLVM turns a branch on one 64-bit value equal to any of three constants into a `switch`, and
/// narrows the switch to the value's known bits. For a masked field such as
/// `s[0] & 0x3fffe000000000` that leaves a 54-bit `and`, which Apple's GPU backend splits into 32
/// bits and a 22-bit rest it cannot legalize, so `MTLCompilerService` aborts. A half never
/// needs splitting. The constants may appear only once LLVM has inlined and unrolled, so every
/// equality takes this form, not only one with a literal
fn word_equality() -> String {
    let mut out = String::new();
    for t in ["ulong", "long"] {
        writeln!(
            out,
            "inline bool ws_eq({t} a, {t} b) {{ return all(as_type<uint2>(a) == as_type<uint2>(b)); }}"
        )
        .unwrap();
    }
    for t in ["ws_u128", "ws_i128"] {
        writeln!(
            out,
            "inline bool ws_eq({t} a, {t} b) {{ return ws_eq(a.lo, b.lo) && ws_eq(a.hi, b.hi); }}"
        )
        .unwrap();
    }
    // more specialized than the prelude's `ws_eq` of arrays, which compares elements by `!=`
    for t in ["ulong", "long", "ws_u128", "ws_i128"] {
        writeln!(
            out,
            "template <size_t N> inline bool ws_eq(thread const array<{t}, N>& a, thread const array<{t}, N>& b) {{\n    for (size_t i = 0; i < N; i++) {{\n        if (!ws_eq(a[i], b[i])) {{\n            return false;\n        }}\n    }}\n    return true;\n}}"
        )
        .unwrap();
    }
    out
}

/// A key for a state whose fingerprint trapped, mixed from its words so that it is new to the
/// visited set and the kernel goes on to call `invariants_hold`
const TRAP_KEY: &str = "\
inline ulong ws_trap_key(thread const State& s) {
    ulong h = 0x9e3779b97f4a7c15ul;
    for (uint i = 0u; i < WS_W; i++) {
        h = (h ^ s[i]) * 0xff51afd7ed558ccdul;
        h ^= h >> 32;
    }
    return h;
}
";

/// Whether a call of `root` can reach one of `targets`
fn reaches(by_name: &HashMap<&str, &Func>, root: &str, targets: &HashSet<String>) -> bool {
    let mut seen = HashSet::new();
    let mut stack = vec![root];
    while let Some(name) = stack.pop() {
        if targets.contains(name) {
            return true;
        }
        let Some(f) = by_name.get(name).filter(|_| seen.insert(name)) else {
            continue;
        };
        visit_reachable(&f.body, &mut |e| {
            if let ExprKind::Call { func, .. } = &e.kind {
                stack.push(func);
            }
        });
    }
    false
}

/// Checks that the functions the kernels call have the signatures the wrappers assume
fn entry_points<P: Purpose>(m: &GpuModule<P>) -> R<BTreeSet<EntryPoint>> {
    let mut entries = BTreeSet::new();
    let state = Ty::Array(Box::new(Ty::Int(Int::U64)), m.meta.words);
    for (entry, sink, ret) in [
        (EntryPoint::Successors, true, Int::U32),
        (EntryPoint::Invariants, false, Int::U32),
        (EntryPoint::Fingerprint, false, FINGERPRINT),
    ] {
        let name = entry.name();
        let f = m
            .funcs
            .iter()
            .find(|f| f.name == name)
            .ok_or_else(|| format!("the model has no {name}"))?;
        let ok = f.sink == sink
            && f.ret == Ty::Int(ret)
            && matches!(f.params.as_slice(), [p] if p.pass == Pass::Ref
                && f.locals[p.local.0 as usize].ty == state);
        if !ok {
            return Err(format!("{name}: not the signature the kernels call"));
        }
        entries.insert(entry);
    }
    // the verifier synthesizes both walks from exactly this slot shape
    if m.shape().is_some() {
        entries.extend([EntryPoint::Trace, EntryPoint::Ordered]);
    }
    if let Liveness::Lowered(l) = &m.live {
        let words = |n: u64| Ty::Array(Box::new(Ty::Int(Int::U64)), n);
        for (entry, args) in [
            (
                EntryPoint::LiveState,
                vec![
                    (Pass::Ref, state.clone()),
                    (Pass::Value, Ty::Bool),
                    (Pass::RefMut, words(l.state_words())),
                ],
            ),
            (
                EntryPoint::LiveStep,
                vec![
                    (Pass::Ref, state.clone()),
                    (Pass::Ref, state.clone()),
                    (Pass::Value, Ty::Bool),
                    (Pass::RefMut, words(l.step_words())),
                ],
            ),
        ] {
            let name = entry.name();
            entries.insert(entry);
            let f = l
                .funcs
                .iter()
                .find(|f| f.name == name)
                .ok_or_else(|| format!("the model has no {name}"))?;
            let params: Vec<(Pass, Ty)> = f
                .params
                .iter()
                .map(|p| (p.pass, f.locals[p.local.0 as usize].ty.clone()))
                .collect();
            if f.sink || f.ret != Ty::Int(Int::U32) || params != args {
                return Err(format!(
                    "{name}: not the signature the liveness kernels call"
                ));
            }
        }
    }
    if let Some(c) = m.consts.iter().find(|c| c.name == "CHECK_DEADLOCK")
        && c.value != ConstVal::Bool(m.meta.check_deadlock)
    {
        return Err("CHECK_DEADLOCK constant disagrees with meta.check_deadlock".into());
    }
    Ok(entries)
}

struct Emitter {
    d: Cxx,
    emits_pruned: bool,
    /// The tuple types met so far, each one's own fields before it
    tuples: Vec<Vec<Ty>>,
    /// The checked helpers the bodies call
    guards: BTreeSet<Guard>,
    /// The functions whose own body can trap
    trapping: HashSet<String>,
}

/// MSL's trap flag, and CUDA's function that traps
const TRAP: &str = "ws_trap";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Division {
    Div,
    Rem,
    DivEuclid,
    RemEuclid,
}

/// An operation undefined in C++ for some operands, emitted as a helper function that traps on
/// those and does the operation on the rest
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Guard {
    /// `i` as a 64-bit index into an array of `n`, for `i` of this type
    Index(Int),
    Divide(Division, Int),
}

impl Guard {
    fn name(self) -> String {
        match self {
            Self::Index(i) => format!("ws_index_{}", i.rust_name()),
            Self::Divide(op, i) => {
                let op = match op {
                    Division::Div => "div",
                    Division::Rem => "rem",
                    Division::DivEuclid => "div_euclid",
                    Division::RemEuclid => "rem_euclid",
                };
                format!("ws_checked_{op}_{}", i.rust_name())
            }
        }
    }

    fn call(self, d: Cxx, args: &[&str]) -> String {
        let mut args: Vec<String> = args.iter().map(|a| a.to_string()).collect();
        args.extend(d.trap_arg());
        format!("{}({})", self.name(), args.join(", "))
    }

    fn define(self, d: Cxx) -> R<String> {
        let u64_ = d.int(Int::U64)?;
        let (ret, params, bad, value) = match self {
            Self::Index(i) => {
                // sign extension puts a negative index past every length
                let wide = if i.bits() == 128 { Int::U128 } else { Int::U64 };
                let (at, len) = (
                    if i == wide {
                        "i".into()
                    } else {
                        d.int_cast(i, wide, "i")?
                    },
                    if wide == Int::U64 {
                        "n".into()
                    } else {
                        d.int_cast(Int::U64, wide, "n")?
                    },
                );
                let value = if i == Int::U64 {
                    "i".into()
                } else {
                    d.int_cast(i, Int::U64, "i")?
                };
                let params = format!("{} i, {u64_} n", d.int(i)?);
                (Int::U64, params, format!("{at} >= {len}"), value)
            }
            Self::Divide(op, i) => {
                let t = d.int(i)?;
                let ty = Ty::Int(i);
                let mut bad = d.equal(&ty, "b", &d.lit(i, 0)?);
                if i.signed() {
                    let minus_one = d.equal(&ty, "b", &d.lit(i, -1)?);
                    let min = d.equal(&ty, "a", &d.lit(i, i.min())?);
                    bad = format!("{bad} || ({minus_one} && {min})");
                }
                let value = match op {
                    Division::Div => "a / b",
                    Division::Rem => "a % b",
                    Division::DivEuclid => "ws_div_euclid(a, b)",
                    Division::RemEuclid => "ws_rem_euclid(a, b)",
                };
                // C++ promotes an 8- or 16-bit operand to int
                let value = if i.bits() < 32 {
                    d.cast(t, value)
                } else {
                    value.into()
                };
                (i, format!("{t} a, {t} b"), bad, value)
            }
        };
        let params = std::iter::once(params)
            .chain(d.trap_param())
            .collect::<Vec<_>>()
            .join(", ");
        Ok(format!(
            "{} {} {}({params}) {{\n    if ({bad}) {{ {} return {}; }}\n    return {value};\n}}\n",
            d.func(),
            d.int(ret)?,
            self.name(),
            d.trap(),
            d.lit(ret, 0)?,
        ))
    }
}

impl Emitter {
    fn ty(&mut self, t: &Ty) -> R<String> {
        Ok(match t {
            Ty::Bool => "bool".into(),
            Ty::Int(i) => self.d.int(*i)?.into(),
            Ty::Array(e, n) => {
                let e = self.ty(e)?;
                self.d.array(&e, *n)
            }
            Ty::Tuple(ts) => {
                // a field's own tuple type is declared before the tuple
                for t in ts {
                    self.ty(t)?;
                }
                let i = match self.tuples.iter().position(|x| x == ts) {
                    Some(i) => i,
                    None => {
                        self.tuples.push(ts.clone());
                        self.tuples.len() - 1
                    }
                };
                format!("ws_tup{i}")
            }
            Ty::Unit => "void".into(),
        })
    }

    fn constant(&mut self, c: &Const, out: &mut String) -> R<()> {
        let k = self.d.constant();
        let name = &c.name;
        match &c.ty {
            Ty::Int(_) | Ty::Bool => {
                let t = self.ty(&c.ty)?;
                let v = self.const_init(&c.value, &c.ty)?;
                writeln!(out, "{k} {t} m_{name} = {v};").unwrap();
            }
            Ty::Array(..) => {
                // a C array, indexed like the Rust one
                let mut dims = String::new();
                let mut t = &c.ty;
                while let Ty::Array(e, n) = t {
                    write!(dims, "[{}]", (*n).max(1)).unwrap();
                    t = e;
                }
                let elem = self.ty(t)?;
                let init = self.const_init(&c.value, &c.ty)?;
                writeln!(out, "{k} {elem} m_{name}{dims} = {init};").unwrap();
            }
            other => return Err(format!("unsupported type {other:?}")),
        }
        Ok(())
    }

    /// The brace initializer of a constant of type `t`
    fn const_init(&mut self, v: &ConstVal, t: &Ty) -> R<String> {
        Ok(match (v, t) {
            (ConstVal::Int(v), Ty::Int(i)) => self.d.lit(*i, *v)?,
            (ConstVal::Bool(b), Ty::Bool) => b.to_string(),
            (ConstVal::Array(vs), Ty::Array(e, _)) => {
                let parts = vs
                    .iter()
                    .map(|v| self.const_init(v, e))
                    .collect::<R<Vec<_>>>()?;
                format!("{{{}}}", parts.join(", "))
            }
            (ConstVal::Tuple(vs), Ty::Tuple(ts)) => {
                self.ty(t)?;
                let parts = vs
                    .iter()
                    .zip(ts)
                    .map(|(v, t)| self.const_init(v, t))
                    .collect::<R<Vec<_>>>()?;
                format!("{{{}}}", parts.join(", "))
            }
            _ => return Err(format!("a constant value that is not a {t:?}")),
        })
    }

    fn head(&mut self, f: &Func) -> R<String> {
        let th = self.d.thread();
        let mut ps = Vec::new();
        for p in &f.params {
            let l = &f.locals[p.local.0 as usize];
            let t = self.ty(&l.ty)?;
            ps.push(match p.pass {
                Pass::Value => format!("{t} {}", l.name),
                Pass::Ref => format!("{th}const {t}& {}", l.name),
                Pass::RefMut => format!("{th}{t}& {}", l.name),
            });
        }
        if f.sink {
            ps.push(format!("{th}S& {SINK}"));
        }
        ps.extend(self.d.trap_param());
        let tmpl = if f.sink { "template <typename S> " } else { "" };
        Ok(format!(
            "{tmpl}{} {} m_{}({})",
            self.d.func(),
            self.ty(&f.ret)?,
            f.name,
            ps.join(", ")
        ))
    }
}

/// The name of a function's sink parameter
const SINK: &str = "ws_sink";

/// Target of a labeled block on [`FnEmitter::labels`].
#[derive(Clone)]
enum BlockResult {
    /// `Stmt::Labeled`: exits must carry no value (`Exit { value: None }`).
    Stmt,
    /// Unit-typed `ExprKind::Block`: exits may carry no value or a `Ty::Unit` expression.
    UnitExpr,
    /// Value-producing `ExprKind::Block`: exits must assign a value into this hoisted temp.
    Value(String),
}

/// Active labeled block context on [`FnEmitter::labels`].
struct LabelFrame {
    label: Label,
    /// Kind of labeled block and optional hoisted result variable (`ws_blk<n>`).
    result: BlockResult,
    /// Exit flag (`ws_ex<n>`) when an `Exit` targeting `label` occurs inside a nested loop
    /// or native C++ `switch` within this block.
    exit_flag: Option<String>,
    /// Enclosing C++ `break`-capturing constructs (`while`, `loop`, native `switch`) inside
    /// this labeled block.
    break_depth: usize,
    /// Enclosing loops (`while`, `loop`) inside this labeled block.
    loop_depth: usize,
}

/// A comparison whose operands must be visited field by field
fn composite(t: &Ty) -> bool {
    matches!(t, Ty::Tuple(_) | Ty::Array(_, 0))
        || t.array()
            .is_some_and(|(e, _)| matches!(e, Ty::Array(..) | Ty::Tuple(_)))
}

/// An operand that can have effects or require statements in its evaluation scope
fn staged(e: &Expr) -> bool {
    e.has_call()
        || e.any(&|x| match &x.kind {
            ExprKind::Binary(op, l, _) => op.is_cmp() && composite(&l.ty),
            ExprKind::Index(a, _) => x.ty.array().is_some() && const_rooted(a),
            _ => false,
        })
}

fn staged_arg(a: &Arg) -> bool {
    match a {
        Arg::Value(x) => staged(x),
        Arg::Place(p) => p.any(&staged),
    }
}

/// Whether `e` is a side-effect-free constant expression whose value cannot change across
/// subsequent hoisted statements.
fn is_trivial(e: &Expr) -> bool {
    // an array constant expands into a literal that must be built only once
    matches!(e.kind, ExprKind::Int(_) | ExprKind::Bool(_))
        || matches!(e.kind, ExprKind::Const(_)) && e.ty.array().is_none()
}

/// Whether `b` contains a `Stmt::Exit` targeting `target` inside a nested loop or native C++
/// `switch` (not descending into inner labeled/expression blocks, which cannot be crossed).
fn has_nested_exit(target: Label, b: &Block, d: Cxx, in_break_scope: bool) -> bool {
    reachable_stmts(b)
        .iter()
        .any(|s| stmt_has_nested_exit(target, s, d, in_break_scope))
}

fn stmt_has_nested_exit(target: Label, s: &Stmt, d: Cxx, in_break_scope: bool) -> bool {
    match s {
        Stmt::Exit { label, .. } => *label == target && in_break_scope,
        Stmt::If { then, els, .. } => {
            has_nested_exit(target, then, d, in_break_scope)
                || els
                    .as_ref()
                    .is_some_and(|e| has_nested_exit(target, e, d, in_break_scope))
        }
        Stmt::While { body, .. } | Stmt::Loop { body } => has_nested_exit(target, body, d, true),
        Stmt::Block(b) => has_nested_exit(target, b, d, in_break_scope),
        Stmt::Switch { scrutinee, arms } => {
            // MSL's if chain in place of a switch captures no `break`
            let inner = in_break_scope || !d.by_halves(&scrutinee.ty);
            arms.iter()
                .any(|a| has_nested_exit(target, &a.body, d, inner))
        }
        // Inner labeled/expression blocks own their own exits and cannot be crossed.
        Stmt::Labeled { .. }
        | Stmt::Let { .. }
        | Stmt::LetRef { .. }
        | Stmt::Assign { .. }
        | Stmt::Expr(_)
        | Stmt::Break
        | Stmt::Continue
        | Stmt::Return(_) => false,
    }
}

/// Whether `b` directly contains any `Stmt::Exit` targeting `target` (outside inner labeled blocks).
fn block_exits_label(target: Label, b: &Block) -> bool {
    reachable_stmts(b)
        .iter()
        .any(|s| stmt_exits_label(target, s))
}

fn stmt_exits_label(target: Label, s: &Stmt) -> bool {
    match s {
        Stmt::Exit { label, .. } => *label == target,
        Stmt::If { then, els, .. } => {
            block_exits_label(target, then)
                || els.as_ref().is_some_and(|e| block_exits_label(target, e))
        }
        Stmt::While { body, .. } | Stmt::Loop { body } | Stmt::Block(body) => {
            block_exits_label(target, body)
        }
        Stmt::Switch { arms, .. } => arms.iter().any(|a| block_exits_label(target, &a.body)),
        Stmt::Labeled { .. }
        | Stmt::Let { .. }
        | Stmt::LetRef { .. }
        | Stmt::Assign { .. }
        | Stmt::Expr(_)
        | Stmt::Break
        | Stmt::Continue
        | Stmt::Return(_) => false,
    }
}

/// Emits one function's body
struct FnEmitter<'a> {
    e: &'a mut Emitter,
    m: &'a Module,
    f: &'a Func,
    d: Cxx,
    out: String,
    ind: usize,
    /// Active labeled blocks, innermost last.
    labels: Vec<LabelFrame>,
    /// Counter for unique hoisted temporary and exit-flag names.
    tmp: u32,
}

impl<'a> FnEmitter<'a> {
    fn new(e: &'a mut Emitter, m: &'a Module, f: &'a Func) -> Self {
        let d = e.d;
        FnEmitter {
            e,
            m,
            f,
            d,
            out: String::new(),
            ind: 1,
            labels: Vec::new(),
            tmp: 0,
        }
    }

    fn fresh(&mut self, prefix: &str) -> String {
        loop {
            let name = format!("{prefix}{}", self.tmp);
            self.tmp += 1;
            if !self.f.locals.iter().any(|l| l.name == name) {
                return name;
            }
        }
    }

    fn run(mut self) -> R<String> {
        self.block(&self.f.body)?;
        if self.f.ret != Ty::Unit && !block_diverges(&self.f.body) {
            self.trap()?;
        }
        Ok(self.out)
    }

    /// Traps where control cannot go on, as it would fall off a function, a switch or a block
    /// that owes a value
    fn trap(&mut self) -> R<()> {
        self.e.trapping.insert(self.f.name.clone());
        self.line(&self.d.trap());
        self.return_nothing()
    }

    /// Leaves the function after a trap, with a value nothing reads
    fn return_nothing(&mut self) -> R<()> {
        let ret = match &self.f.ret {
            Ty::Unit => "return;".into(),
            t => format!("return {}{{}};", self.e.ty(t)?),
        };
        self.line(&ret);
        Ok(())
    }

    /// A call of the checked helper `g`
    fn guarded(&mut self, g: Guard, args: &[&str]) -> String {
        self.e.guards.insert(g);
        self.e.trapping.insert(self.f.name.clone());
        g.call(self.d, args)
    }

    /// Index `i` into an array of `n`, checked unless it is a literal in range, and kept in a
    /// local when `need_temp`
    fn index(&mut self, i: &Expr, n: u64, need_temp: bool) -> R<String> {
        if index_below(i, n) {
            // MSL cannot subscript with its 128-bit struct
            return match i.kind {
                ExprKind::Int(k) if wide(&i.ty) => self.d.lit(Int::U64, k),
                _ => self.expr(i),
            };
        }
        let int = i.ty.int().ok_or("an index that is not an integer")?;
        let c = self.expr(i)?;
        let n = self.d.lit(Int::U64, n.into())?;
        let at = self.guarded(Guard::Index(int), &[&c, &n]);
        if !need_temp {
            return Ok(at);
        }
        let tmp = self.fresh("ws_op");
        self.line(&format!("{} {tmp} = {at};", self.d.int(Int::U64)?));
        Ok(tmp)
    }

    /// The condition for another turn of a loop, `c` or none: after a trap in MSL nothing it
    /// tests can be trusted to end it
    fn turn(&self, c: Option<&str>) -> String {
        match (self.d, c) {
            (Cxx::Msl, None) => format!("{TRAP} == 0u"),
            (Cxx::Msl, Some(c)) => format!("{TRAP} == 0u && ({c})"),
            (Cxx::Cuda, c) => c.unwrap_or("true").into(),
        }
    }

    /// A call of the sink that gives nothing back. In MSL a trap before it suppresses it
    fn sink_stmt(&mut self, s: &SinkCall) -> R<()> {
        let arg = match s {
            SinkCall::Emit(x) | SinkCall::Pruned(x) => {
                let local = matches!(x.kind, ExprKind::Local(_));
                Some(self.expr_maybe_temp(x, self.d == Cxx::Msl && !local)?)
            }
            _ => None,
        };
        if matches!(s, SinkCall::Pruned(_)) {
            self.e.emits_pruned = true;
        }
        let method = match s {
            SinkCall::Generated => "generated",
            SinkCall::Overflow => "overflow",
            SinkCall::Emit(_) => "emit",
            SinkCall::Pruned(_) => "pruned",
            SinkCall::ChecksPruned | SinkCall::Trace(_) => {
                return Err("a sink call that gives a value back, as a unit".into());
            }
        };
        let call = format!("{SINK}.{method}({})", arg.unwrap_or_default());
        self.line(&match self.d {
            Cxx::Msl => format!("if ({TRAP} == 0u) {{ {call}; }}"),
            Cxx::Cuda => format!("{call};"),
        });
        Ok(())
    }

    fn line(&mut self, s: &str) {
        for _ in 0..self.ind {
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn name(&self, l: crate::ir::Local) -> R<&'a str> {
        self.f
            .locals
            .get(l.0 as usize)
            .map(|d| d.name.as_str())
            .ok_or_else(|| format!("unknown local {}", l.0))
    }

    fn local_ty(&self, l: crate::ir::Local) -> R<&'a Ty> {
        self.f
            .locals
            .get(l.0 as usize)
            .map(|d| &d.ty)
            .ok_or_else(|| format!("unknown local {}", l.0))
    }

    fn block(&mut self, b: &Block) -> R<()> {
        reachable_stmts(b).iter().try_for_each(|s| self.stmt(s))
    }

    fn nested(&mut self, open: &str, b: &Block, close: &str) -> R<()> {
        self.line(open);
        self.ind += 1;
        self.block(b)?;
        self.ind -= 1;
        self.line(close);
        Ok(())
    }

    /// Emits a labeled block (statement or expression block) as structured `do { ... } while (false);`
    /// control flow, introducing a `bool` exit flag when an exit originates inside a nested loop
    /// or native `switch`.
    fn labeled_block(&mut self, label: Label, result: BlockResult, body: &Block) -> R<()> {
        let exit_flag = if has_nested_exit(label, body, self.d, false) {
            let flag = self.fresh("ws_ex");
            self.line(&format!("bool {flag} = false;"));
            Some(flag)
        } else {
            None
        };
        self.labels.push(LabelFrame {
            label,
            result,
            exit_flag,
            break_depth: 0,
            loop_depth: 0,
        });
        let owes_value =
            matches!(self.labels.last(), Some(f) if matches!(f.result, BlockResult::Value(_)));
        self.line("do {");
        self.ind += 1;
        self.block(body)?;
        if owes_value && !block_diverges(body) {
            self.trap()?;
        }
        self.ind -= 1;
        self.line("} while (false);");
        self.labels.pop();
        Ok(())
    }

    /// If inside a labeled block with an exit flag and `body_exits` is true, propagates the
    /// exit out of the enclosing loop or `do { ... } while (false);` block.
    fn maybe_propagate_exit(&mut self, body_exits: bool) {
        if body_exits && let Some(flag) = self.labels.last().and_then(|f| f.exit_flag.clone()) {
            self.line(&format!("if ({flag}) {{ break; }}"));
        }
    }

    /// Evaluates a unit-typed expression statement without producing a `(void)(...)` wrapper.
    fn unit_expr_stmt(&mut self, e: &Expr) -> R<()> {
        match &e.kind {
            ExprKind::Block { label, body } => {
                self.labeled_block(*label, BlockResult::UnitExpr, body)
            }
            ExprKind::Select(c, x, y) if staged(x) || staged(y) => {
                let cc = self.expr(c)?;
                self.line(&format!("if ({cc}) {{"));
                self.ind += 1;
                self.unit_expr_stmt(x)?;
                self.ind -= 1;
                self.line("} else {");
                self.ind += 1;
                self.unit_expr_stmt(y)?;
                self.ind -= 1;
                self.line("}");
                Ok(())
            }
            ExprKind::Sink(s) => self.sink_stmt(s),
            ExprKind::Call { .. } => {
                let c = self.expr(e)?;
                self.line(&format!("{c};"));
                Ok(())
            }
            ExprKind::Tuple(parts) if parts.is_empty() => Ok(()),
            _ => {
                let c = self.expr(e)?;
                self.line(&format!("(void)({c});"));
                Ok(())
            }
        }
    }

    fn stmt(&mut self, s: &Stmt) -> R<()> {
        match s {
            Stmt::Let { local, init } => {
                let t = self.e.ty(self.local_ty(*local)?)?;
                let v = self.expr(init)?;
                let n = self.name(*local)?;
                self.line(&format!("{t} {n} = {v};"));
            }
            Stmt::LetRef {
                local,
                place,
                mutable,
            } => {
                let t = self.e.ty(self.local_ty(*local)?)?;
                let p = self.place(place)?;
                let n = self.name(*local)?;
                let q = if *mutable { "" } else { "const " };
                self.line(&format!("{}{q}{t}& {n} = {p};", self.d.thread()));
            }
            Stmt::Assign { place, value } => {
                // Rust evaluates the value before computing any destination indices
                let v = self.expr_maybe_temp(value, value.has_call() || place.any(&staged))?;
                let p = self.place(place)?;
                self.line(&format!("{p} = {v};"));
            }
            Stmt::Expr(e) => {
                if e.ty == Ty::Unit {
                    self.unit_expr_stmt(e)?;
                } else {
                    let c = self.expr(e)?;
                    if matches!(e.kind, ExprKind::Call { .. }) {
                        self.line(&format!("{c};"));
                    } else {
                        self.line(&format!("(void)({c});"));
                    }
                }
            }
            Stmt::If { cond, then, els } => {
                let c = self.expr(cond)?;
                match els {
                    None => self.nested(&format!("if ({c}) {{"), then, "}")?,
                    Some(els) => {
                        self.nested(&format!("if ({c}) {{"), then, "} else {")?;
                        self.ind += 1;
                        self.block(els)?;
                        self.ind -= 1;
                        self.line("}");
                    }
                }
            }
            Stmt::While { cond, body } => {
                let exits = self
                    .labels
                    .last()
                    .is_some_and(|f| block_exits_label(f.label, body));
                if staged(cond) {
                    self.line(&format!("while ({}) {{", self.turn(None)));
                    self.ind += 1;
                    let c = self.expr(cond)?;
                    self.line(&format!("if (!({c})) {{ break; }}"));
                    if let Some(f) = self.labels.last_mut() {
                        f.break_depth += 1;
                        f.loop_depth += 1;
                    }
                    let res = self.block(body);
                    if let Some(f) = self.labels.last_mut() {
                        f.break_depth -= 1;
                        f.loop_depth -= 1;
                    }
                    res?;
                    self.ind -= 1;
                    self.line("}");
                } else {
                    let c = self.expr(cond)?;
                    if let Some(f) = self.labels.last_mut() {
                        f.break_depth += 1;
                        f.loop_depth += 1;
                    }
                    let turn = self.turn(Some(&c));
                    let res = self.nested(&format!("while ({turn}) {{"), body, "}");
                    if let Some(f) = self.labels.last_mut() {
                        f.break_depth -= 1;
                        f.loop_depth -= 1;
                    }
                    res?;
                }
                self.maybe_propagate_exit(exits);
            }
            Stmt::Loop { body } => {
                let exits = self
                    .labels
                    .last()
                    .is_some_and(|f| block_exits_label(f.label, body));
                if let Some(f) = self.labels.last_mut() {
                    f.break_depth += 1;
                    f.loop_depth += 1;
                }
                let res = self.nested(&format!("while ({}) {{", self.turn(None)), body, "}");
                if let Some(f) = self.labels.last_mut() {
                    f.break_depth -= 1;
                    f.loop_depth -= 1;
                }
                res?;
                if self.d == Cxx::Msl {
                    // what follows may count on the loop having no other way out
                    self.line(&format!("if ({TRAP} != 0u) {{"));
                    self.ind += 1;
                    self.return_nothing()?;
                    self.ind -= 1;
                    self.line("}");
                }
                self.maybe_propagate_exit(exits);
            }
            Stmt::Break => {
                if self.labels.last().is_some_and(|f| f.loop_depth == 0) {
                    return Err("a break or continue crosses a labeled block".into());
                }
                self.line("break;");
            }
            Stmt::Continue => {
                if self.labels.last().is_some_and(|f| f.loop_depth == 0) {
                    return Err("a break or continue crosses a labeled block".into());
                }
                self.line("continue;");
            }
            Stmt::Return(v) => {
                if !self.labels.is_empty() {
                    return Err("a return inside an expression block".into());
                }
                match v {
                    Some(v) if v.ty == Ty::Unit => {
                        self.unit_expr_stmt(v)?;
                        self.line("return;");
                    }
                    Some(v) => {
                        let c = self.expr(v)?;
                        self.line(&format!("return {c};"));
                    }
                    None => self.line("return;"),
                }
            }
            Stmt::Labeled { label, body } => {
                self.labeled_block(*label, BlockResult::Stmt, body)?;
            }
            Stmt::Exit { label, value } => {
                let (result, exit_flag, break_depth) = match self.labels.last() {
                    Some(f) if f.label == *label => {
                        (f.result.clone(), f.exit_flag.clone(), f.break_depth)
                    }
                    _ => return Err("an exit past the innermost labeled block".into()),
                };
                match (result, value) {
                    (BlockResult::Value(res), Some(v)) => {
                        let c = self.expr(v)?;
                        self.line(&format!("{res} = {c};"));
                    }
                    (BlockResult::Stmt, None) => {}
                    (BlockResult::UnitExpr, Some(v)) if v.ty == Ty::Unit => {
                        self.unit_expr_stmt(v)?;
                    }
                    (BlockResult::UnitExpr, Some(_)) => {
                        return Err("an exit with a non-unit value from a unit block".into());
                    }
                    (BlockResult::Value(_) | BlockResult::UnitExpr, None) => {
                        return Err("an exit without a value from a value block".into());
                    }
                    (BlockResult::Stmt, Some(_)) => {
                        return Err("an exit with a value from a statement block".into());
                    }
                }
                if let Some(flag) = exit_flag
                    && break_depth > 0
                {
                    self.line(&format!("{flag} = true;"));
                }
                self.line("break;");
            }
            Stmt::Block(b) => self.nested("{", b, "}")?,
            Stmt::Switch { scrutinee, arms } => {
                let it = scrutinee.ty.int().ok_or("switch on a non-integer")?;
                let c = self.expr(scrutinee)?;
                if self.d.by_halves(&scrutinee.ty) {
                    return self.word_switch(it, c, arms);
                }
                let exits = self
                    .labels
                    .last()
                    .is_some_and(|f| arms.iter().any(|a| block_exits_label(f.label, &a.body)));
                if let Some(f) = self.labels.last_mut() {
                    f.break_depth += 1;
                }
                let res = (|| -> R<()> {
                    self.line(&format!("switch ({c}) {{"));
                    for arm in arms {
                        for v in &arm.cases {
                            let l = self.d.lit(it, *v)?;
                            self.line(&format!("case {l}:"));
                        }
                        if arm.default {
                            self.line("default:");
                        }
                        self.ind += 1;
                        self.nested("{", &arm.body, "}")?;
                        self.ind -= 1;
                    }
                    if !arms.iter().any(|a| a.default) {
                        self.line("default:");
                        self.ind += 1;
                        self.trap()?;
                        self.ind -= 1;
                    }
                    self.line("}");
                    Ok(())
                })();
                if let Some(f) = self.labels.last_mut() {
                    f.break_depth -= 1;
                }
                res?;
                self.maybe_propagate_exit(exits);
            }
        }
        Ok(())
    }

    /// A switch on `c`, an integer MSL compares by halves: C++ cannot switch on the 128-bit
    /// struct, and Apple's compiler can abort on a 64-bit switch ([`word_equality`]). An if chain
    /// over the value read once is the same since no arm falls through, with the default arm last
    fn word_switch(&mut self, it: Int, c: String, arms: &[Arm]) -> R<()> {
        let t = self.d.int(it)?;
        let v = format!("ws_sw{}", self.ind);
        self.line("{");
        self.ind += 1;
        self.line(&format!("{t} {v} = {c};"));
        let mut open = "if";
        for arm in arms.iter().filter(|a| !a.default) {
            let tests = arm
                .cases
                .iter()
                .map(|k| Ok(self.d.equal(&Ty::Int(it), &v, &self.d.lit(it, *k)?)))
                .collect::<R<Vec<_>>>()?;
            if tests.is_empty() {
                continue;
            }
            self.nested(
                &format!("{open} ({}) {{", tests.join(" || ")),
                &arm.body,
                "}",
            )?;
            open = "else if";
        }
        if let Some(arm) = arms.iter().find(|a| a.default) {
            if open == "if" {
                self.nested("{", &arm.body, "}")?;
            } else {
                self.nested("else {", &arm.body, "}")?;
            }
        } else {
            self.line(if open == "if" { "{" } else { "else {" });
            self.ind += 1;
            self.trap()?;
            self.ind -= 1;
            self.line("}");
        }
        self.ind -= 1;
        self.line("}");
        Ok(())
    }

    /// Evaluates `e`, materializing it into a local temporary when `need_temp` is true and
    /// `e` is not a compile-time trivial constant, so subsequent hoisted block statements
    /// cannot observe or perturb earlier operands.
    fn expr_maybe_temp(&mut self, e: &Expr, need_temp: bool) -> R<String> {
        let val = self.expr(e)?;
        if need_temp && !is_trivial(e) {
            let t = self.e.ty(&e.ty)?;
            let tmp = self.fresh("ws_op");
            self.line(&format!("{t} {tmp} = {val};"));
            Ok(tmp)
        } else {
            Ok(val)
        }
    }

    /// Save earlier values before a call can change a later read or vice versa
    fn expr_list(&mut self, xs: &[Expr]) -> R<Vec<String>> {
        let sequence = xs.iter().any(staged);
        xs.iter()
            .enumerate()
            .map(|(k, x)| self.expr_maybe_temp(x, sequence && k + 1 < xs.len()))
            .collect()
    }

    fn place(&mut self, p: &Place) -> R<String> {
        self.place_with(p, false)
    }

    fn place_with(&mut self, p: &Place, materialize_indices: bool) -> R<String> {
        Ok(match p {
            Place::Local(l) => self.name(*l)?.to_string(),
            Place::Index(b, i) => {
                let base = self.place_with(b, materialize_indices || staged(i))?;
                let (_, n) = self
                    .f
                    .place_ty(b)
                    .and_then(Ty::array)
                    .ok_or("an index into a non-array")?;
                let idx = self.index(i, n, materialize_indices || i.has_call())?;
                format!("{base}[{idx}]")
            }
            Place::Field(b, j) => format!("{}.f{j}", self.place_with(b, materialize_indices)?),
        })
    }

    /// `code`, of integer type `i`, cast back to `i` when C++ would have promoted it
    fn narrow(&self, i: Option<Int>, code: String) -> R<String> {
        match i {
            Some(i) if i.bits() < 32 => Ok(self.d.cast(self.d.int(i)?, &code)),
            _ => Ok(code),
        }
    }

    /// A shift of `l` (type `i`) by `n`, masked to the width as Rust's release builds do
    fn shift(&mut self, right: bool, i: Int, l: &Expr, n: &Expr) -> R<String> {
        let lc = self.expr_maybe_temp(l, l.has_call() || staged(n))?;
        let in_range = matches!(n.kind, ExprKind::Int(a) if (0..i128::from(i.bits())).contains(&a));
        // a constant amount in range shifts directly, except a signed value left, whose
        // overflow C++ leaves undefined
        if in_range && (right || !i.signed()) {
            let ExprKind::Int(a) = n.kind else {
                unreachable!("checked above")
            };
            let op = if right { ">>" } else { "<<" };
            return self.narrow(Some(i), format!("({lc} {op} {a})"));
        }
        let u32_ = self.d.int(Int::U32)?;
        let nc = self.expr(n)?;
        let mut amount = if n.ty == Ty::Int(Int::U32) {
            nc
        } else if self.d == Cxx::Msl && wide(&n.ty) {
            self.wide_cast(&n.ty, &Ty::Int(Int::U32), nc)?
        } else {
            self.d.cast(u32_, &nc)
        };
        if i.bits() < 32 {
            // the helpers take a promoted operand, so mask to the narrow width here
            amount = format!("({amount} & {}u)", i.bits() - 1);
        }
        let h = if right { "ws_shr" } else { "ws_shl" };
        self.narrow(Some(i), format!("{h}({lc}, {amount})"))
    }

    fn expr(&mut self, e: &Expr) -> R<String> {
        let int = e.ty.int();
        Ok(match &e.kind {
            ExprKind::Int(v) => self
                .d
                .lit(int.ok_or("an integer literal of no integer type")?, *v)?,
            ExprKind::Bool(b) => b.to_string(),
            ExprKind::Local(l) => self.name(*l)?.to_string(),
            // an array constant is a C array, so a whole one is copied out element by element
            ExprKind::Const(n) if e.ty.array().is_some() => {
                self.const_array(&format!("m_{n}"), &e.ty)?
            }
            ExprKind::Const(n) => format!("m_{n}"),
            ExprKind::Unary(op, x) => {
                let c = self.expr(x)?;
                match op {
                    UnOp::Not => format!("(!{c})"),
                    UnOp::BitNot => self.narrow(int, format!("(~{c})"))?,
                    UnOp::Neg => {
                        let i = int.ok_or("negation of a non-integer")?;
                        if !i.signed() {
                            let zero = self.d.lit(i, 0)?;
                            self.narrow(int, format!("({zero} - {c})"))?
                        } else if self.d == Cxx::Msl && i.bits() < 64 {
                            // MSL's prelude negates longs only
                            let long = self.d.cast("long", &c);
                            self.d.cast(self.d.int(i)?, &format!("ws_wneg({long})"))
                        } else {
                            // an 8- or 16-bit operand promotes to int, whose negation of
                            // MIN does not wrap back
                            self.narrow(int, format!("ws_wneg({c})"))?
                        }
                    }
                }
            }
            ExprKind::Binary(op, l, r) => self.binary(*op, l, r, e)?,
            ExprKind::Intrinsic(k, args) => self.intrinsic(*k, args, e)?,
            ExprKind::Cast(x) => {
                let c = self.expr(x)?;
                if x.ty == e.ty {
                    c
                } else if self.d == Cxx::Msl && (wide(&x.ty) || wide(&e.ty)) {
                    self.wide_cast(&x.ty, &e.ty, c)?
                } else {
                    let t = self.e.ty(&e.ty)?;
                    self.d.cast(&t, &c)
                }
            }
            ExprKind::Index(a, i) if e.ty.array().is_some() && const_rooted(a) => {
                // the row copy repeats its indices, so evaluate each once
                let c = self.indexed_with(e, true)?;
                self.const_array(&c, &e.ty)?
            }
            ExprKind::Index(a, i) => {
                let base = self.indexed_with(a, staged(i))?;
                let (_, n) = a.ty.array().ok_or("an index into a non-array")?;
                format!("{base}[{}]", self.index(i, n, false)?)
            }
            ExprKind::Field(b, j) => format!("{}.f{j}", self.expr(b)?),
            ExprKind::Call { func, args, sink } => {
                let sequence = args.iter().any(staged_arg);
                let params = self
                    .m
                    .func(func)
                    .map(|f| f.params.as_slice())
                    .unwrap_or(&[]);
                let mut cs = Vec::new();
                for (k, a) in args.iter().enumerate() {
                    let snapshot = sequence && k + 1 < args.len();
                    let pass = params.get(k).map(|p| p.pass).unwrap_or(Pass::Value);
                    cs.push(match a {
                        // `Arg::Value` passed to `Pass::Ref` (`const T&`) must bind to a snapshot
                        // temporary rather than aliasing any lvalue (including `cond ? x : y`)
                        // if another argument mutates it.
                        Arg::Value(x) if pass == Pass::Ref => {
                            let ty = self.e.ty(&x.ty)?;
                            let val = self.expr_maybe_temp(x, snapshot)?;
                            format!("{ty}({val})")
                        }
                        Arg::Value(x) => self.expr_maybe_temp(x, snapshot)?,
                        Arg::Place(p) if pass == Pass::Value && snapshot => {
                            let place = self.place(p)?;
                            let tmp = self.fresh("ws_arg");
                            self.line(&format!("auto {tmp} = {place};"));
                            tmp
                        }
                        Arg::Place(p) => self.place_with(p, snapshot)?,
                    });
                }
                if *sink {
                    if !self.f.sink {
                        return Err(format!("{func}: a sink call from a function without one"));
                    }
                    cs.push(SINK.into());
                }
                cs.extend(self.d.trap_arg());
                format!("m_{func}({})", cs.join(", "))
            }
            // the generator refuses such a model with an InternedHandle blocker before lowering
            ExprKind::Arena(f, _) => {
                return Err(format!(
                    "gm::{} calls the model's interned-value arena, which only the CPU keeps",
                    f.name()
                ));
            }
            // the generator refuses such a model with a CpuOnlyBuiltin blocker before lowering
            ExprKind::Host(f, _) => {
                return Err(format!(
                    "rt::{} calls the checker's runtime, which only the CPU backends provide",
                    f.name()
                ));
            }
            ExprKind::Sink(s) => {
                if !self.f.sink {
                    return Err("a sink call from a function without one".into());
                }
                match s {
                    SinkCall::Generated
                    | SinkCall::Overflow
                    | SinkCall::Emit(_)
                    | SinkCall::Pruned(_) => return Err("a unit value".into()),
                    // these kernels always check pruned successors
                    SinkCall::ChecksPruned => "true".to_string(),
                    SinkCall::Trace(ev) => {
                        let xs = ev
                            .operands()
                            .into_iter()
                            .map(|x| self.expr(x))
                            .collect::<R<Vec<_>>>()?;
                        let call = format!("{SINK}.{}({})", ev.name(), xs.join(", "));
                        match self.d {
                            Cxx::Msl => format!("({TRAP} == 0u && {call})"),
                            Cxx::Cuda => call,
                        }
                    }
                }
            }
            ExprKind::Select(c, x, y) => {
                if staged(x) || staged(y) {
                    if e.ty == Ty::Unit {
                        return Err("a unit value".into());
                    }
                    let cc = self.expr(c)?;
                    let t = self.e.ty(&e.ty)?;
                    let tmp = self.fresh("ws_sel");
                    self.line(&format!("{t} {tmp};"));
                    self.line(&format!("if ({cc}) {{"));
                    self.ind += 1;
                    let xc = self.expr(x)?;
                    self.line(&format!("{tmp} = {xc};"));
                    self.ind -= 1;
                    self.line("} else {");
                    self.ind += 1;
                    let yc = self.expr(y)?;
                    self.line(&format!("{tmp} = {yc};"));
                    self.ind -= 1;
                    self.line("}");
                    tmp
                } else {
                    format!(
                        "({} ? {} : {})",
                        self.expr(c)?,
                        self.expr(x)?,
                        self.expr(y)?
                    )
                }
            }
            ExprKind::Array(parts) => {
                let t = self.e.ty(&e.ty)?;
                let cs = self.expr_list(parts)?;
                self.d.array_lit(&t, &cs)
            }
            ExprKind::Fill(v) => {
                let (et, n) = e.ty.array().ok_or("a fill of a non-array")?;
                let et = self.e.ty(et)?;
                format!("ws_fill<{et}, {}>({})", n.max(1), self.expr(v)?)
            }
            ExprKind::Tuple(parts) => {
                if parts.is_empty() {
                    return Err("a unit value".into());
                }
                let t = self.e.ty(&e.ty)?;
                let cs = self.expr_list(parts)?;
                format!("{t}{{{}}}", cs.join(", "))
            }
            ExprKind::Block { label, body } => {
                if e.ty == Ty::Unit {
                    return Err("a unit value".into());
                }
                let t = self.e.ty(&e.ty)?;
                let tmp = self.fresh("ws_blk");
                self.line(&format!("{t} {tmp};"));
                self.labeled_block(*label, BlockResult::Value(tmp.clone()), body)?;
                tmp
            }
        })
    }

    /// `c`, an integer or bool of type `from`, cast to the integer type `to`
    fn wide_cast(&self, from: &Ty, to: &Ty, c: String) -> R<String> {
        let to = to.int().ok_or("a cast to a non-integer")?;
        self.d.int_cast(from.int().unwrap_or(Int::U64), to, &c)
    }

    /// `a` as the base of an index: an element of an array constant is read from its C array
    /// in place, checking operand order and materializing inner indices before any later hoisted
    /// block runs.
    fn indexed_with(&mut self, a: &Expr, materialize_indices: bool) -> R<String> {
        match &a.kind {
            ExprKind::Const(n) => Ok(format!("m_{n}")),
            ExprKind::Index(b, i) => {
                let base = self.indexed_with(b, materialize_indices || staged(i))?;
                let (_, n) = b.ty.array().ok_or("an index into a non-array")?;
                let idx = self.index(i, n, materialize_indices || i.has_call())?;
                Ok(format!("{base}[{idx}]"))
            }
            ExprKind::Local(_) => self.expr(a),
            ExprKind::Field(b, j) => Ok(format!(
                "{}.f{j}",
                self.indexed_with(b, materialize_indices)?
            )),
            _ => self.expr_maybe_temp(a, materialize_indices || a.has_call()),
        }
    }

    /// The array value of `c`, an array constant's C array or an element of one, of type `t`
    fn const_array(&mut self, c: &str, t: &Ty) -> R<String> {
        let Some((et, n)) = t.array() else {
            return Ok(c.to_string());
        };
        let parts = (0..n)
            .map(|k| self.const_array(&format!("{c}[{k}]"), et))
            .collect::<R<Vec<_>>>()?;
        let ty = self.e.ty(t)?;
        Ok(self.d.array_lit(&ty, &parts))
    }

    /// The first unequal scalar determines the order, including inside an array of tuples
    fn compare_fields(&mut self, ty: &Ty, a: &str, b: &str, cmp: &str) -> R<()> {
        match ty {
            Ty::Tuple(ts) => {
                for (j, t) in ts.iter().enumerate() {
                    self.compare_fields(t, &format!("{a}.f{j}"), &format!("{b}.f{j}"), cmp)?;
                }
            }
            Ty::Array(_, 0) | Ty::Unit => {}
            Ty::Array(t, n) => {
                let i = self.fresh("ws_i");
                let index = self.d.int(Int::U64)?;
                self.line(&format!(
                    "for ({index} {i} = 0; {cmp} == 0 && {i} < {n}; ++{i}) {{"
                ));
                self.ind += 1;
                self.compare_fields(t, &format!("{a}[{i}]"), &format!("{b}[{i}]"), cmp)?;
                self.ind -= 1;
                self.line("}");
            }
            Ty::Bool | Ty::Int(_) => {
                let differ = self.d.unequal(ty, a, b);
                self.line(&format!(
                    "if ({cmp} == 0 && {differ}) {{ {cmp} = {a} < {b} ? -1 : 1; }}"
                ));
            }
        }
        Ok(())
    }

    fn binary(&mut self, op: BinOp, l: &Expr, r: &Expr, e: &Expr) -> R<String> {
        let int = e.ty.int();
        if matches!(op, BinOp::And | BinOp::Or) && staged(r) {
            let lc = self.expr(l)?;
            let tmp = self.fresh("ws_sc");
            self.line(&format!("bool {tmp} = {lc};"));
            let cond = if op == BinOp::And {
                tmp.clone()
            } else {
                format!("(!{tmp})")
            };
            self.line(&format!("if ({cond}) {{"));
            self.ind += 1;
            let rc = self.expr(r)?;
            self.line(&format!("{tmp} = {rc};"));
            self.ind -= 1;
            self.line("}");
            return Ok(tmp);
        }
        if matches!(op, BinOp::Shl | BinOp::Shr) {
            let i = int.ok_or("a shift of a non-integer")?;
            return self.shift(op == BinOp::Shr, i, l, r);
        }
        let fields = op.is_cmp() && composite(&l.ty);
        let lc = self.expr_maybe_temp(l, fields || l.has_call() || staged(r))?;
        let rc = self.expr_maybe_temp(r, fields)?;
        if fields {
            let cmp = self.fresh("ws_cmp");
            self.line(&format!("int {cmp} = 0;"));
            self.compare_fields(&l.ty, &lc, &rc, &cmp)?;
            let test = match op {
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Gt => ">",
                BinOp::Le => "<=",
                BinOp::Ge => ">=",
                _ => unreachable!(),
            };
            return Ok(format!("({cmp} {test} 0)"));
        }
        if op.is_cmp() && l.ty.array().is_some() {
            // arrays compare lexicographically, as Rust's do
            return Ok(match op {
                BinOp::Eq => format!("ws_eq({lc}, {rc})"),
                BinOp::Ne => format!("(!ws_eq({lc}, {rc}))"),
                BinOp::Lt => format!("ws_lt({lc}, {rc})"),
                BinOp::Gt => format!("ws_lt({rc}, {lc})"),
                BinOp::Le => format!("(!ws_lt({rc}, {lc}))"),
                _ => format!("(!ws_lt({lc}, {rc}))"),
            });
        }
        if let (BinOp::Div | BinOp::Rem, Some(i)) = (op, int)
            && !safe_divisor(r, int)
        {
            let op = if op == BinOp::Div {
                Division::Div
            } else {
                Division::Rem
            };
            return Ok(self.guarded(Guard::Divide(op, i), &[&lc, &rc]));
        }
        match op {
            BinOp::Eq => return Ok(self.d.equal(&l.ty, &lc, &rc)),
            BinOp::Ne => return Ok(self.d.unequal(&l.ty, &lc, &rc)),
            _ => {}
        }
        let signed = int.is_some_and(Int::signed);
        let sym = match op {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::And => "&&",
            BinOp::Or => "||",
            BinOp::Eq | BinOp::Ne | BinOp::Shl | BinOp::Shr => unreachable!("handled above"),
        };
        Ok(match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul if signed => {
                let h = match op {
                    BinOp::Add => "ws_wadd",
                    BinOp::Sub => "ws_wsub",
                    _ => "ws_wmul",
                };
                self.narrow(int, format!("{h}({lc}, {rc})"))?
            }
            // the operands promote to a signed int, which 0xffff * 0xffff overflows, so the
            // product is taken unsigned
            BinOp::Mul if int.is_some_and(|i| i.bits() < 32) => {
                let u = self.d.int(Int::U32)?;
                let (lu, ru) = (self.d.cast(u, &lc), self.d.cast(u, &rc));
                self.narrow(int, format!("({lu} * {ru})"))?
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor if e.ty == Ty::Bool => {
                self.d.cast("bool", &format!("{lc} {sym} {rc}"))
            }
            _ if op.is_cmp() || matches!(op, BinOp::And | BinOp::Or) => {
                format!("({lc} {sym} {rc})")
            }
            _ => self.narrow(int, format!("({lc} {sym} {rc})"))?,
        })
    }

    fn intrinsic(&mut self, k: Intrinsic, args: &[Expr], e: &Expr) -> R<String> {
        let int = e.ty.int();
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
        let arg_int = args[0]
            .ty
            .int()
            .ok_or("an integer method of a non-integer")?;
        match k {
            Intrinsic::WrappingShl | Intrinsic::WrappingShr => {
                return self.shift(k == Intrinsic::WrappingShr, arg_int, &args[0], &args[1]);
            }
            Intrinsic::ReverseBits if arg_int.bits() < 32 => {
                // reverse a narrow value's own bits, zero-extended to 32, which leaves them on top
                let x = self.expr(&args[0])?;
                let unsigned = match arg_int.bits() {
                    8 => Int::U8,
                    _ => Int::U16,
                };
                let wide = self.d.cast(
                    self.d.int(Int::U32)?,
                    &self.d.cast(self.d.int(unsigned)?, &x),
                );
                let bits = arg_int.bits();
                return self.narrow(int, format!("(ws_reverse_bits({wide}) >> {}u)", 32 - bits));
            }
            Intrinsic::CountOnes | Intrinsic::TrailingZeros | Intrinsic::LeadingZeros
                if arg_int.bits() < 32 =>
            {
                // count a narrow value's own bits, zero-extended to 32
                let x = self.expr(&args[0])?;
                let unsigned = match arg_int.bits() {
                    8 => Int::U8,
                    _ => Int::U16,
                };
                let wide = self.d.cast(
                    self.d.int(Int::U32)?,
                    &self.d.cast(self.d.int(unsigned)?, &x),
                );
                let bits = arg_int.bits();
                return Ok(match k {
                    Intrinsic::CountOnes => format!("ws_count_ones({wide})"),
                    Intrinsic::TrailingZeros => {
                        format!(
                            "{}(ws_trailing_zeros({wide}), {bits}u)",
                            self.d.min_max(false)
                        )
                    }
                    _ => format!("(ws_leading_zeros({wide}) - {}u)", 32 - bits),
                });
            }
            _ => {}
        }
        let cs = self.expr_list(args)?;
        if let Intrinsic::DivEuclid | Intrinsic::RemEuclid = k
            && !safe_divisor(&args[1], int)
        {
            let op = if k == Intrinsic::DivEuclid {
                Division::DivEuclid
            } else {
                Division::RemEuclid
            };
            return Ok(self.guarded(Guard::Divide(op, arg_int), &[&cs[0], &cs[1]]));
        }
        let call = |h: &str| format!("{h}({})", cs.join(", "));
        match k {
            Intrinsic::DivEuclid => self.narrow(int, call("ws_div_euclid")),
            Intrinsic::RemEuclid => self.narrow(int, call("ws_rem_euclid")),
            Intrinsic::Min => Ok(call(self.d.min_max(false))),
            Intrinsic::Max => Ok(call(self.d.min_max(true))),
            Intrinsic::Abs => self.narrow(int, call("ws_abs")),
            Intrinsic::CountOnes => Ok(call("ws_count_ones")),
            Intrinsic::TrailingZeros => Ok(call("ws_trailing_zeros")),
            Intrinsic::LeadingZeros => Ok(call("ws_leading_zeros")),
            Intrinsic::ReverseBits => Ok(call("ws_reverse_bits")),
            Intrinsic::WrappingShl | Intrinsic::WrappingShr => unreachable!("handled above"),
        }
    }
}

/// Whether `t` is a 128-bit integer, a struct in MSL
fn wide(t: &Ty) -> bool {
    t.int().is_some_and(|i| i.bits() == 128)
}

/// Whether `e` reads a module constant through indices only, which the emitter keeps as a
/// C array
fn const_rooted(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Const(_) => true,
        ExprKind::Index(b, _) => const_rooted(b),
        _ => false,
    }
}
