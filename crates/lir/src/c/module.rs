//! A whole module: constants, prototypes, functions and the entry points a backend calls

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

use super::R;
use super::dialect::Dialect;
use super::function::{FnEmitter, SINK};
use super::guard::{Guard, TRAP};
use crate::gpu::EntryPoint;
use crate::ir::{Const, ConstVal, ExprKind, Func, Int, Liveness, Module, Pass, Ty};
use crate::meta::{LIVE_TRAPPED, LiveEntry};
use crate::verify::{CPU_ONLY_FNS, GpuModule, Purpose};
use crate::walk::Walk;

pub(super) const FINGERPRINT: Int = Int::U64;

pub(super) fn emit_text(
    m: &Module,
    d: Dialect,
    entries: &BTreeSet<EntryPoint>,
) -> R<(String, bool)> {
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
            Walk::Reachable.expressions(&cur.body, |expr| {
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
    if d == Dialect::Msl {
        out.push_str(&word_equality());
    }
    if d == Dialect::Cuda && !e.trapping.is_empty() {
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
    let (property, truncated) =
        (m.meta.checks.pruned_codes()).map_or((0, 0), |codes| (codes.property, codes.truncated));
    writeln!(
        out,
        "{k} {u32_} PRUNED_PROPERTY = {}u;\n{k} {u32_} PRUNED_TRUNCATED = {}u;",
        property, truncated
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
    let live_trapped = format!("return {LIVE_TRAPPED:#x}u;");
    for &entry in entries {
        let name = entry.name();
        // MSL's wrappers own the trap flag and turn it into the entry point's own refusal
        let wrap = |out: &mut String, ret: &str, params: &str, args: &str, trapped: &str| match d {
            Dialect::Cuda => writeln!(
                out,
                "{f} {ret} {name}({params}) {{ return m_{name}({args}); }}"
            ),
            Dialect::Msl => writeln!(
                out,
                "{f} {ret} {name}({params}) {{\n    uint {TRAP} = 0u;\n    {ret} ws_ret = m_{name}({args}, {TRAP});\n    if ({TRAP} != 0u) {{ {trapped} }}\n    return ws_ret;\n}}"
            ),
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
            EntryPoint::Invariants => {
                // names no invariant, which every host refuses
                let trapped = format!("return {}u;", warpspec_abi::INV_OVERFLOW);
                wrap(&mut out, u32_, &format!("{t}const State& s"), "s", &trapped).unwrap();
            }
            EntryPoint::Fingerprint => {
                let key = d.int(FINGERPRINT)?;
                match d {
                    Dialect::Cuda => wrap(&mut out, key, &format!("{t}const State& s"), "s", ""),
                    // false once the key trapped: every key is a state's, so none can stand for
                    // a trap, and a caller has to stop before it looks one up
                    Dialect::Msl => writeln!(
                        out,
                        "{f} bool {name}({t}const State& s, {t}{key}& key) {{\n    uint {TRAP} = 0u;\n    key = m_{name}(s, {TRAP});\n    return {TRAP} == 0u;\n}}"
                    ),
                }
                .unwrap();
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

/// Checks that the functions the kernels call have the signatures the wrappers assume
pub(super) fn entry_points<P: Purpose>(m: &GpuModule<P>) -> R<BTreeSet<EntryPoint>> {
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
    // verification checked the signature of each atom entry the pass has
    if let Liveness::Lowered(live) = &m.live {
        for (entry, atoms) in [
            (EntryPoint::LiveState, LiveEntry::State),
            (EntryPoint::LiveStep, LiveEntry::Step),
        ] {
            if atoms.of(live).is_none() {
                return Err(format!("the model has no {}", atoms.name()));
            }
            entries.insert(entry);
        }
    }
    if let Some(c) = m.consts.iter().find(|c| c.name == "CHECK_DEADLOCK")
        && c.value != ConstVal::Bool(m.meta.check_deadlock)
    {
        return Err("CHECK_DEADLOCK constant disagrees with meta.check_deadlock".into());
    }
    Ok(entries)
}

pub(super) struct Emitter {
    pub(super) d: Dialect,
    pub(super) emits_pruned: bool,
    /// The tuple types met so far, each one's own fields before it
    tuples: Vec<Vec<Ty>>,
    /// The checked helpers the bodies call
    pub(super) guards: BTreeSet<Guard>,
    /// The functions whose own body can trap
    pub(super) trapping: HashSet<String>,
}

impl Emitter {
    pub(super) fn ty(&mut self, t: &Ty) -> R<String> {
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
