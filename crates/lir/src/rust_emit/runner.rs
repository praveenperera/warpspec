//! The generated model file a `--cpu-backend rustc` runner compiles and `--out` writes: a
//! verdict module emitted as Rust under the API the host's `models!` macro compiles against
//!
//! The module's own items sit in a private `lir` module, emitted as [`super::emit_rust_with`]
//! emits any module, and are re-exported whole. Beside them the file adds what the runner
//! reads that is no part of the module's code: the `Params` its entry points take, the
//! metadata it reports from, the model's arena (`gm`) seeded as the generator seeded its own,
//! a `live` module of the host's shape, and a `trace` module that decodes states by the
//! model's layout and walks a state's builds through the module's trace walks
//! ([`crate::traced`])

use std::collections::HashSet;
use std::fmt::Write as _;

use warpspec_trace::Layout;

use super::literal::{fmt_ty, rust_str_lit};
use super::metadata::{RunnerMeta, emit_meta_consts};
use super::module::emit_module;
use super::{EmittedRust, PrunedDecoders, R, RustOptions};
use crate::gpu::Blocker;
use crate::ir::{ArenaFn, Func, Intern, LayoutId, LazySet, Live, Liveness, Module, Pass, Ty};
use crate::traced::SlotShape;
use crate::verify::VerifiedModule;

/// What the runner file says beside the module: its doc header and how its states decode
pub struct RunnerSource<'a> {
    /// The lines of the file's doc comment, such as the spec and cfg it came from and its
    /// types, layout and slots; non-ASCII and control characters (including bidi controls and
    /// line breaks) are escaped so untrusted spec text cannot escape the comment or trip rustc
    pub header: &'a [String],
    /// How the model's states decode, which also names its variables and its slots' actions:
    /// the layout the module was lowered with ([`crate::ir::Meta::layout`]), or the runner
    /// refuses it
    pub layout: &'a Layout,
}

/// The generated model file of `m`, or the blocker that keeps the Rust runner from it
pub fn emit_runner(m: &VerifiedModule, src: &RunnerSource<'_>) -> Result<EmittedRust, Blocker> {
    runner(m.module(), m.runner_shape()?, src).map_err(|why| Blocker::construct("Rust", why))
}

/// Escapes any character outside printable ASCII so a `//!` doc-comment line cannot contain
/// line breaks, text-direction controls, or other characters rustc rejects
fn sanitize_header_line(line: &str) -> String {
    let mut out = String::with_capacity(line.len());
    for c in line.chars() {
        if (' '..='~').contains(&c) {
            out.push(c);
        } else {
            match c {
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\t' => out.push_str("\\t"),
                _ => write!(out, "\\u{{{:x}}}", c as u32).unwrap(),
            }
        }
    }
    out
}

fn runner(m: &Module, shape: &SlotShape, src: &RunnerSource<'_>) -> R<EmittedRust> {
    // the decoder names the variables, slots and constants a trace prints, so only the layout
    // the module was lowered with may decode its states, whatever another one's width
    let lowered = (m.meta.layout)
        .ok_or("the module names no state layout for a trace to decode its states by")?;
    if (src.layout.uses_intern() && m.intern.is_none())
        || LayoutId::for_model(src.layout, m.intern.as_ref()) != lowered
    {
        return Err("the state layout is not the one the module was lowered with".into());
    }
    if src.layout.slot_names().len() != m.meta.tlc_action_ids.len() {
        return Err("the layout and action map disagree on the slot count".into());
    }
    if let Some(Ok(trace)) = &m.pruned_trace {
        let expected = (0..m
            .meta
            .checks
            .pruned_codes()
            .map_or(0, |codes| codes.init.len()))
            .flat_map(|j| (0..src.layout.var_names().count()).map(move |i| (j, i)));
        if !trace.init.iter().map(|(key, _)| *key).eq(expected) {
            return Err("incomplete pruned initial state decoding table".into());
        }
    }
    // the identity names the layout, not that the module's states are as wide as it
    if src.layout.words() as u64 != m.meta.words {
        return Err(format!(
            "a {}-word state layout for {}-word states",
            src.layout.words(),
            m.meta.words
        ));
    }
    let opts = RustOptions {
        crate_attrs: false,
        emit_meta_consts: false,
        emit_sink_trait: true,
        emit_live_module: true,
        emit_pruned_trace: matches!(m.pruned_trace, Some(Ok(_))),
        detach_pruned_trace: true,
        allow_omitted_intern: true,
        emit_abi_helpers: true,
        host_module: "rt".into(),
        arena_module: "gm".into(),
        visit_module: None,
    };
    let lir = emit_module(m, &opts)?;
    let handles = m.intern.is_some();
    if lir.pruned_trace.as_ref().is_some_and(|p| p.uses_handle) && !handles {
        return Err(
            "a pruned trace decoder visits an interned value, in a model with no arena".into(),
        );
    }

    let mut o = String::new();
    for line in src.header {
        let line = sanitize_header_line(line);
        let line = line.trim_end();
        if line.is_empty() {
            o.push_str("//!\n");
        } else {
            writeln!(o, "//! {line}").unwrap();
        }
    }
    o.push_str(
        "#![allow(dead_code, unused_parens, unused_variables, unused_labels, unused_mut, unused_assignments, unused_imports, unreachable_code, unused_comparisons, non_upper_case_globals, non_snake_case, clippy::all)]\n\n",
    );
    let mut uses = Vec::new();
    if m.meta.runtime {
        // the runner's `models!` puts the checker's runtime beside the model
        o.push_str("use super::ws_rt as rt;\n\n");
        uses.push("rt");
    }
    if let Some(intern) = &m.intern {
        arena(intern, &lir.features.arena_fns, &mut o)?;
        uses.push("gm");
    }
    o.push_str(
        "/// The model's own code, as the module the generator lowered it to holds it\nmod lir {\n",
    );
    if !uses.is_empty() {
        writeln!(o, "    use super::{{{}}};", uses.join(", ")).unwrap();
    }
    indent(&lir.code, &mut o);
    o.push_str("}\n\npub use lir::*;\n\n");
    entry_points(&mut o);
    meta(m, src.layout, &mut o)?;
    live(&m.live, &mut o)?;
    trace(
        m,
        shape,
        src.layout,
        lir.pruned_trace.as_ref(),
        handles,
        &mut o,
    )?;
    Ok(EmittedRust {
        code: o,
        features: lir.features,
        pruned_trace: None,
    })
}

/// Writes `code` into `out` a level deeper
fn indent(code: &str, out: &mut String) {
    for line in code.lines() {
        if line.is_empty() {
            out.push('\n');
        } else {
            writeln!(out, "    {line}").unwrap();
        }
    }
}

/// The entry points the host and kernels call with the cfg's `Params`
fn entry_points(o: &mut String) {
    o.push_str(
        r#"/// The cfg's constants are compiled in
#[derive(Clone, Copy)]
pub struct Params;

/// Every successor of `s` that Next builds, emitted to `sink`; the copies TLC counts generated
#[inline(always)]
pub fn successors<S: Sink>(s: &State, _: &Params, sink: &mut S) -> u32 {
    lir::successors(s, sink)
}

/// `successors`: the model has one copy of its slots, which `--inline` runs too
#[inline(always)]
pub fn successors_inline<S: Sink>(s: &State, p: &Params, sink: &mut S) -> u32 {
    successors(s, p, sink)
}

/// The cfg's INVARIANTs in order: 0 when every one holds, else the 1-based index into
/// `INVARIANT_NAMES` of the first that fails, with `INV_OVERFLOW` or `INV_EVAL_ERROR` set when a
/// check its evaluation raised failed
#[inline(always)]
pub fn invariants_hold(s: &State, _: &Params) -> u32 {
    lir::invariants_hold(s)
}

/// Invariant `k` (1-based) alone: 0 when it holds, else its code as `invariants_hold` gives it
pub fn invariant_failed(s: &State, _: &Params, k: u32) -> u32 {
    lir::invariant_failed(s, k)
}

"#,
    );
}

/// The model's interned-value arena, as the free functions the module's code calls, and the
/// hooks a checkpoint saves and restores it through
fn arena(intern: &Intern, used: &std::collections::BTreeSet<ArenaFn>, o: &mut String) -> R<()> {
    o.push_str(
        r#"/// The model's interned values, seeded as the generator seeded its own, so each handle the
/// code names as a constant is the value it names there
pub mod gm {
    use ::std::sync::OnceLock;
    use ::warpspec_intern::compiled::{CompiledArena, Seed};
    use ::warpspec_intern::gm::Lazy;

    static ARENA: OnceLock<CompiledArena> = OnceLock::new();

    /// The arena, seeded on first use
    #[inline]
    pub fn arena() -> &'static CompiledArena {
        ARENA.get_or_init(|| CompiledArena::new(seed()))
    }

    /// The arena's contents, for a checkpoint, refused where they cannot stand for the run
    pub fn checkpoint() -> Result<Vec<u8>, ::warpspec_intern::CheckpointError> {
        arena().checkpoint().map(|saved| saved.to_bytes())
    }

    /// Restores a checkpoint's arena before the model first uses its own
    pub fn install(bytes: &[u8]) -> Result<(), String> {
        arena().install(bytes)
    }

    /// The first operation the model asked of its arena that got neither a value nor TLC's
    /// error, which leaves the run with no verdict
    pub fn unanswered() -> Option<::warpspec_intern::Unanswered> {
        arena().unanswered().cloned()
    }

"#,
    );
    let order: Vec<String> = intern.order.iter().map(|s| rust_str_lit(s)).collect();
    let steps: Vec<String> = intern.seed.iter().map(u32::to_string).collect();
    let strs: Vec<String> = intern.seed_strs.iter().map(|s| rust_str_lit(s)).collect();
    let lazies: Vec<String> = intern.lazies.iter().map(lazy).collect();
    let perms: Vec<String> = intern
        .perms
        .iter()
        .map(|p| {
            let pairs: Vec<String> = p
                .iter()
                .map(|(a, b)| format!("({}.into(), {}.into())", rust_str_lit(a), rust_str_lit(b)))
                .collect();
            format!("vec![{}]", pairs.join(", "))
        })
        .collect();
    writeln!(
        o,
        "    /// The names TLC interns, in its order, which orders the arena's strings and model values\n    const ORDER: [&str; {}] = [{}];\n    /// The seed's steps (`gm::encode_seed`)\n    const STEPS: [u32; {}] = [{}];\n    /// The strings the seed's steps name by index\n    const STRS: [&str; {}] = [{}];\n",
        order.len(),
        order.join(", "),
        steps.len(),
        steps.join(", "),
        strs.len(),
        strs.join(", ")
    )
    .unwrap();
    writeln!(
        o,
        "    fn seed() -> Seed {{\n        Seed {{\n            order: ORDER.iter().map(|s| s.to_string()).collect(),\n            steps: STEPS.to_vec(),\n            strs: STRS.iter().map(|s| s.to_string()).collect(),\n            lazies: vec![{}],\n            perms: vec![{}],\n        }}\n    }}\n",
        lazies.join(", "),
        perms.join(", ")
    )
    .unwrap();
    for f in used {
        let (params, ret) = f.sig();
        let names: Vec<String> = (0..params.len()).map(|i| format!("a{i}")).collect();
        let decl: Vec<String> = params
            .iter()
            .zip(&names)
            .map(|(t, n)| format!("{n}: {}", fmt_ty(t)))
            .collect();
        let ret = match ret {
            Ty::Unit => String::new(),
            t => format!(" -> {}", fmt_ty(&t)),
        };
        writeln!(
            o,
            "    #[inline]\n    pub fn {name}({}){ret} {{\n        arena().{name}({})\n    }}\n",
            decl.join(", "),
            names.join(", "),
            name = f.name()
        )
        .unwrap();
    }
    o.push_str(
        r#"}

/// The state holds handles into the model's arena, so a checkpoint saves the arena along with
/// the states, and a run reads what the arena could not answer once it ends
pub const INTERN_HOOKS: Option<(
    fn() -> Result<Vec<u8>, ::warpspec_intern::CheckpointError>,
    fn(&[u8]) -> Result<(), String>,
    fn() -> Option<::warpspec_intern::Unanswered>,
)> = Some((gm::checkpoint, gm::install, gm::unanswered));

"#,
    );
    Ok(())
}

/// The `gm::Lazy` a lazily tested set builds
fn lazy(l: &LazySet) -> String {
    let all = |xs: &[LazySet]| xs.iter().map(lazy).collect::<Vec<_>>().join(", ");
    match l {
        LazySet::Fin(h) => format!("Lazy::Fin({h})"),
        LazySet::Int => "Lazy::Int".into(),
        LazySet::Nat => "Lazy::Nat".into(),
        LazySet::Str => "Lazy::Str".into(),
        LazySet::Any => "Lazy::Any".into(),
        LazySet::Subset(x) => format!("Lazy::Subset(Box::new({}))", lazy(x)),
        LazySet::Seq(x) => format!("Lazy::Seq(Box::new({}))", lazy(x)),
        LazySet::FuncSet(d, r) => {
            format!(
                "Lazy::FuncSet(Box::new({}), Box::new({}))",
                lazy(d),
                lazy(r)
            )
        }
        LazySet::RecSet(fs) => {
            let fs: Vec<String> = fs
                .iter()
                .map(|(n, x)| format!("({n}, {})", lazy(x)))
                .collect();
            format!("Lazy::RecSet(vec![{}])", fs.join(", "))
        }
        LazySet::Product(xs) => format!("Lazy::Product(vec![{}])", all(xs)),
        LazySet::Cup(a, b) => format!("Lazy::Cup(Box::new({}), Box::new({}))", lazy(a), lazy(b)),
    }
}

/// The metadata the runner reports from, emitted through the shared metadata owner
fn meta(m: &Module, layout: &Layout, o: &mut String) -> R<()> {
    let have: HashSet<&str> = m.consts.iter().map(|c| c.name.as_str()).collect();
    let runner = RunnerMeta {
        var_names: layout.var_names().collect(),
        slot_names: layout.slot_names(),
    };
    emit_meta_consts(m, &have, Some(&runner), o)?;
    if let Some(crate::ir::InitStop::Generation { fault, .. }) = &m.meta.init_stop {
        writeln!(o, "pub const INIT_GENERATION: Option<warpspec_abi::wire::claim::InitGeneration> = Some(warpspec_abi::wire::claim::InitGeneration {{ fault: warpspec_abi::wire::claim::Fault {{ site: {}, raised: warpspec_abi::RaisedKind::{:?} }}, stage: warpspec_abi::wire::claim::InitGenerationStage::{:?} }});", fault.fault.site, fault.fault.raised, fault.stage).unwrap();
    }
    if !m.meta.unkeyed_init.is_empty() {
        use warpspec_abi::wire::claim::UnkeyedInit;
        // keep the allocation loop independent of the number of rows: rustc
        // otherwise optimizes a separate allocation and cleanup path per state
        o.push_str(
            r#"pub const UNKEYED_INIT: fn() -> Vec<warpspec_abi::wire::claim::UnkeyedInit> = || {
    use warpspec_abi::wire::claim::UnkeyedInit;
    const ROWS: &[(u32, State)] = &[
"#,
        );
        let mut terminal = None;
        for row in &m.meta.unkeyed_init {
            let (at, state) = match row {
                UnkeyedInit::Pruned { at, state } => (at, state),
                UnkeyedInit::View { at, state, fault } => {
                    terminal = Some((at, fault, None));
                    (at, state)
                }
                UnkeyedInit::Constraint {
                    at,
                    state,
                    which,
                    fault,
                } => {
                    terminal = Some((at, fault, Some(which)));
                    (at, state)
                }
            };
            writeln!(o, "        ({at}, {state:?}),").unwrap();
        }
        o.push_str(
            r#"    ];
    ROWS.iter().map(|&(at, ref words)| {
        let state = words.to_vec();
"#,
        );
        if let Some((at, fault, which)) = terminal {
            let row = match which {
                None => "View { at, state, fault }".to_owned(),
                Some(which) => format!(
                    "Constraint {{ at, state, fault, which: warpspec_abi::wire::claim::Check {{ index: {}, name: {}.to_owned().try_into().unwrap() }} }}",
                    which.index,
                    rust_str_lit(which.name.as_str())
                ),
            };
            writeln!(
                o,
                "        if at == {at} {{
            use warpspec_abi::{{RaisedKind, wire::claim::Fault}};
            let fault = Fault {{ site: {}, raised: RaisedKind::{:?} }};
            return UnkeyedInit::{row};
        }}",
                fault.site, fault.raised
            )
            .unwrap();
        }
        o.push_str("        UnkeyedInit::Pruned { at, state }\n    }).collect()\n};\n");
    }
    o.push('\n');
    Ok(())
}

/// The hooks the host's liveness pass calls, by their names in `live`
const LIVE_HOOKS: [(&str, &str); 6] = [
    ("live_state", "state"),
    ("live_init", "init"),
    ("live_step", "step"),
    ("live_step_fault", "step_fault"),
    ("live_atom_fault", "atom_fault"),
    ("live_tableau", "tableau"),
];

/// The host's signature of each hook in [`LIVE_HOOKS`], whose output buffers are slices
fn live_hook_sig(name: &str) -> &'static str {
    match name {
        "state" => "s: &State, init: bool, out: &mut [u64]",
        "init" | "tableau" => "s: &State, out: &mut [u64]",
        "step" => "s: &State, t: &State, real: bool, out: &mut [u64]",
        "step_fault" => "s: &State, t: &State",
        _ => "s: &State, t: &State, k: u32",
    }
}

/// The `live` module of the host's shape: the module's liveness tables and hooks, with each
/// output buffer the host passes as a slice, and a hook the module lacks answering 0
fn live(l: &Liveness, o: &mut String) -> R<()> {
    let lowered = match l {
        Liveness::Off => None,
        Liveness::Lowered(live) => Some(live),
        // the runner would check safety only, and so miss what a PROPERTY finds
        Liveness::Unsupported(why) => {
            return Err(format!("the liveness checks cannot be emitted: {why}"));
        }
    };
    o.push_str("/// The liveness checks: the atoms each state and step is tested against, and the tableaux\npub mod live {\n    use super::State;\n\n    /// `hook` on the first `N` words of a buffer the host passes, which holds the module's\n    /// width, through an array of them: a copy in and out, so no length check can panic in a\n    /// kernel\n    #[inline(always)]\n    fn ws_words<const N: usize>(out: &mut [u64], hook: impl FnOnce(&mut [u64; N]) -> u32) -> u32 {\n        let mut words = [0u64; N];\n        for (w, o) in words.iter_mut().zip(out.iter()) {\n            *w = *o;\n        }\n        let r = hook(&mut words);\n        for (o, w) in out.iter_mut().zip(words) {\n            *o = w;\n        }\n        r\n    }\n\n");
    match lowered {
        None => o.push_str(
            r#"    pub const ON: bool = false;
    pub const STATE_ATOMS: usize = 0;
    pub const STEP_ATOMS: usize = 0;
    pub const ATOM_NAMES: &[&str] = &[];
    pub const FAIR: &[(bool, u32, u32)] = &[];
    pub const TABLEAU_ATOMS: &[u32] = &[];
    pub const INIT: &[(&str, u32)] = &[];
    pub const ACTION: &[(&str, u32)] = &[];
    pub const SOLUTIONS: &[(&[u32], &[u32], usize, &[&[u32]])] = &[];
    pub const CHECKS: &[(&str, &[(bool, &[u32], &[u32])], &[&[u32]])] = &[];
    pub const SAFETY_SINKS: &[u32] = &[];
    pub const ACTION_ATOMS: [u32; 0] = [];
"#,
        ),
        Some(live) => lowered_live(live, o)?,
    }
    for (ir, name) in LIVE_HOOKS {
        let sig = live_hook_sig(name);
        match lowered.and_then(|live| live.funcs.iter().find(|f| f.name == ir)) {
            Some(f) => {
                let call = live_call(f, name)?;
                writeln!(
                    o,
                    "    #[inline(always)]\n    pub fn {name}({sig}) -> u32 {{\n        {call}\n    }}"
                )
                .unwrap();
            }
            None => writeln!(
                o,
                "    #[inline(always)]\n    pub fn {name}({sig}) -> u32 {{\n        0\n    }}"
            )
            .unwrap(),
        }
    }
    o.push_str("}\n\n");
    Ok(())
}

/// The tables of a lowered liveness module, re-exported, with the two the host always reads
/// written out where the module leaves them empty
fn lowered_live(live: &Live, o: &mut String) -> R<()> {
    let lm = live.meta()?;
    let action_atoms: Vec<u32> = lm.action.iter().map(|&(_, a)| a).collect();
    o.push_str("    pub use super::lir::live::{ACTION, ATOM_NAMES, CHECKS, FAIR, INIT, ON, SOLUTIONS, STATE_ATOMS, STEP_ATOMS};\n");
    let u32s = |xs: &[u32]| {
        xs.iter()
            .map(|x| format!("{x}u32"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    writeln!(
        o,
        "    pub const TABLEAU_ATOMS: &[u32] = &[{}];\n    pub const SAFETY_SINKS: &[u32] = &[{}];\n    /// The step atoms of `ACTION`, in order, which the GPU kernels read as they take no\n    /// constant holding a string\n    pub const ACTION_ATOMS: [u32; {}] = [{}];",
        u32s(&lm.tableau_atoms),
        u32s(&lm.safety_sinks),
        lm.action.len(),
        u32s(&action_atoms)
    )
    .unwrap();
    Ok(())
}

/// The call of the module's own hook a `live` hook makes: a state as it is, an output buffer
/// through `ws_words`'s array of the width the module's hook takes
fn live_call(f: &Func, name: &str) -> R<String> {
    let host: Vec<&str> = live_hook_sig(name)
        .split(", ")
        .map(|p| p.split(':').next().unwrap_or(""))
        .collect();
    if host.len() != f.params.len() {
        return Err(format!(
            "liveness hook {} takes {} parameters, not the host's {}",
            f.name,
            f.params.len(),
            host.len()
        ));
    }
    let mut args = Vec::new();
    let mut buffer = None;
    for (p, h) in f.params.iter().zip(host) {
        let ty = &f.locals[p.local.0 as usize].ty;
        args.push(match (p.pass, ty) {
            (Pass::RefMut, Ty::Array(_, n)) => {
                if buffer.replace((h, *n)).is_some() {
                    return Err(format!("liveness hook {} takes two output buffers", f.name));
                }
                "ws_out"
            }
            _ => h,
        });
    }
    let call = format!("super::lir::live::{name}({})", args.join(", "));
    Ok(match buffer {
        Some((h, n)) => format!("ws_words::<{n}>({h}, |ws_out| {call})"),
        None => call,
    })
}

/// The `trace` module: kept states decoded by the layout, pruned successors by the module's
/// decoders, and a state's builds walked by the module's trace walks
fn trace(
    m: &Module,
    shape: &SlotShape,
    layout: &Layout,
    pruned: Option<&PrunedDecoders>,
    handles: bool,
    o: &mut String,
) -> R<()> {
    o.push_str(
        "/// State decoding and slot-tagged successors for counterexample traces\npub mod trace {\n",
    );
    let (visitor, pruned_body, init_body) = if pruned.is_some_and(|p| p.uses_handle) {
        (
            "PrunedVisit as Visit",
            "collect(v, |p| ws_pruned::pruned_var(s, k, &ws_cursor(it), i as u64, p))",
            "collect(v, |p| ws_pruned::init_pruned_var(j, i, p))",
        )
    } else {
        (
            "Visit",
            "ws_pruned::pruned_var(s, k, &ws_cursor(it), i as u64, v); Ok(())",
            "ws_pruned::init_pruned_var(j, i, v); Ok(())",
        )
    };
    let body = TRACE
        .replace("@PRUNED_BODY@", pruned_body)
        .replace("@INIT_BODY@", init_body)
        .replace("@FAMW@", &shape.famw.to_string())
        .replace("@FAMILY@", &shape.family.to_string())
        .replace("@PRUNED_WALK@", &shape.pruned.to_string())
        .replace(
            "@PRUNED_TRUNCATED@",
            &(m.meta.checks.pruned_codes())
                .map_or(0, |codes| codes.truncated)
                .to_string(),
        )
        .replace(
            "@FAULT_OVERFLOW@",
            &warpspec_abi::FAULT_OVERFLOW.to_string(),
        )
        .replace(
            "@TRUNCATED_SITE@",
            &warpspec_abi::TRUNCATED_SITE.to_string(),
        );
    indent(&body, o);
    if handles {
        indent(ARENA_VISIT, o);
    }
    indent(&super::decode::decoders(layout, handles)?, o);
    writeln!(o, "\n    /// The module's decoders of pruned successors\n    mod ws_pruned {{\n        use super::{{Kind, {visitor}}};\n        use super::super::*;\n").unwrap();
    match pruned {
        Some(d) => {
            let mut inner = String::new();
            indent(&d.code, &mut inner);
            indent(&inner, o);
        }
        // a value the decoders cannot print visits nothing, which the host reports as such
        None => o.push_str(&format!(
            "        pub fn pruned_var<V: Visit>(s: &State, k: u32, it: &[u64; {}], i: u64, v: &mut V) {{}}\n\n        pub fn init_pruned_var<V: Visit>(j: usize, i: usize, v: &mut V) {{}}\n",
            shape.famw
        )),
    }
    o.push_str("    }\n}\n");
    Ok(())
}

/// The fixed part of the `trace` module, around the decoders
const TRACE: &str = r#"#[allow(unused_imports)]
use super::State;
use core::fmt::{self, Write};

/// The kind of a compound TLA+ value
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Set,
    Seq,
    Rec,
    Fun,
}

/// Receives a decoded TLA+ value, depth first
pub trait Visit {
    fn int(&mut self, v: i64);
    fn boolean(&mut self, v: bool);
    fn string(&mut self, s: &'static str);
    fn model_value(&mut self, name: &'static str);
    /// Starts a compound value; a function's members follow as key, then value
    fn open(&mut self, k: Kind);
    /// Names the record field whose value follows
    fn field(&mut self, name: &'static str);
    /// Ends the innermost compound value
    fn close(&mut self);
}

/// Writes a decoded value as TLA+ text, the way TLC prints it
pub struct Text<'a, W: Write> {
    w: &'a mut W,
    /// Each open compound value's kind and the members written so far
    stack: Vec<(Kind, u32)>,
    res: fmt::Result,
}

impl<'a, W: Write> Text<'a, W> {
    pub fn new(w: &'a mut W) -> Self {
        Text { w, stack: Vec::new(), res: Ok(()) }
    }

    /// The first write error, if any
    pub fn finish(self) -> fmt::Result {
        self.res
    }

    fn put(&mut self, s: &str) {
        if self.res.is_ok() {
            self.res = self.w.write_str(s);
        }
    }

    /// The separator before the next member of the innermost compound value
    fn item(&mut self) {
        let Some(&(k, n)) = self.stack.last() else {
            return;
        };
        match k {
            Kind::Set | Kind::Seq if n > 0 => self.put(", "),
            Kind::Fun if n % 2 == 1 => self.put(" :> "),
            Kind::Fun if n > 0 => self.put(" @@ "),
            _ => {}
        }
        // a record counts its fields as they are named
        if k != Kind::Rec
            && let Some(top) = self.stack.last_mut()
        {
            top.1 = n + 1;
        }
    }
}

impl<W: Write> Visit for Text<'_, W> {
    fn int(&mut self, v: i64) {
        self.item();
        if self.res.is_ok() {
            self.res = write!(self.w, "{v}");
        }
    }

    fn boolean(&mut self, v: bool) {
        self.item();
        self.put(if v { "TRUE" } else { "FALSE" });
    }

    fn string(&mut self, s: &'static str) {
        self.item();
        self.put("\"");
        // TLC escapes a string's quotes, backslashes and control characters
        for c in s.chars() {
            match c {
                '"' => self.put("\\\""),
                '\\' => self.put("\\\\"),
                '\n' => self.put("\\n"),
                '\r' => self.put("\\r"),
                '\t' => self.put("\\t"),
                '\x0c' => self.put("\\f"),
                c => {
                    let mut b = [0u8; 4];
                    self.put(c.encode_utf8(&mut b));
                }
            }
        }
        self.put("\"");
    }

    fn model_value(&mut self, name: &'static str) {
        self.item();
        self.put(name);
    }

    fn open(&mut self, k: Kind) {
        self.item();
        self.put(match k {
            Kind::Set => "{",
            Kind::Seq => "<<",
            Kind::Rec => "[",
            Kind::Fun => "(",
        });
        self.stack.push((k, 0));
    }

    fn field(&mut self, name: &'static str) {
        let n = self.stack.last().map_or(0, |t| t.1);
        if n > 0 {
            self.put(", ");
        }
        self.put(name);
        self.put(" |-> ");
        if let Some(top) = self.stack.last_mut() {
            top.1 = n + 1;
        }
    }

    fn close(&mut self) {
        let Some((k, _)) = self.stack.pop() else {
            return;
        };
        self.put(match k {
            Kind::Set => "}",
            Kind::Seq => ">>",
            Kind::Rec => "]",
            Kind::Fun => ")",
        });
    }
}

/// Visit a complete value or return its decode error without calling the visitor
pub fn try_var<V: Visit>(s: &State, i: usize, v: &mut V) -> Result<(), DecodeError> {
    packed::read(s, i, v)
}

/// The host's entry point for a kept value
pub use try_var as var;

/// Writes variable `i` of `s` as TLA+ text
pub fn fmt_var<W: Write>(s: &State, i: usize, w: &mut W) -> fmt::Result {
    let mut t = Text::new(w);
    try_var(s, i, &mut t).map_err(|_| fmt::Error)?;
    t.finish()
}

/// The cursor words a trace event carries, as the module's functions take them
const FAMW: usize = @FAMW@;

/// Whether the slots build one successor per value a cursor walks
pub const FAMILY: bool = @FAMILY@;

/// `it` as a cursor of the module's width, zero past its end
fn ws_cursor(it: &[u64]) -> [u64; FAMW] {
    let mut c = [0u64; FAMW];
    let n = it.len().min(FAMW);
    c[..n].copy_from_slice(&it[..n]);
    c
}

/// The cursor an event names to the host: a family's, none for a model without families
fn ws_named(cursor: &[u64]) -> &[u64] {
    if FAMILY { cursor } else { &[] }
}

/// Decodes variable `i` (an index into `VAR_NAMES`) of the successor slot `k` builds from `s`
/// with its cursor at `it`, from the values the slot computes before encoding them, so a
/// successor past a CONSTRAINT bound decodes too
pub fn pruned_var<V: Visit>(s: &State, k: u32, it: &[u64], i: usize, v: &mut V) -> Result<(), DecodeError> {
    @PRUNED_BODY@
}

/// Decodes variable `i` of the initial state at index `j` of `INIT_PRUNED`
pub fn init_pruned_var<V: Visit>(j: usize, i: usize, v: &mut V) -> Result<(), DecodeError> {
    @INIT_BODY@
}

/// Writes `pruned_var` as TLA+ text
pub fn fmt_pruned_var<W: Write>(s: &State, k: u32, it: &[u64], i: usize, w: &mut W) -> fmt::Result {
    let mut t = Text::new(w);
    pruned_var(s, k, it, i, &mut t).map_err(|_| fmt::Error)?;
    t.finish()
}

/// Writes `init_pruned_var` as TLA+ text
pub fn fmt_init_pruned_var<W: Write>(j: usize, i: usize, w: &mut W) -> fmt::Result {
    let mut t = Text::new(w);
    init_pruned_var(j, i, &mut t).map_err(|_| fmt::Error)?;
    t.finish()
}

/// Calls its closure with each kept successor, once per copy
struct WsKept<'f, F>(&'f mut F);

impl<F: FnMut(u32, &State)> super::TraceSink for WsKept<'_, F> {
    fn trace_kept(&mut self, slot: u32, copies: u32, state: &State) -> bool {
        for _ in 0..copies {
            (self.0)(slot, state);
        }
        false
    }

    fn trace_overflow(&mut self, _: u32, _: u64, _: bool, _: &[u64]) -> bool {
        false
    }

    fn trace_pruned(&mut self, _: u32, _: u32, _: &[u64]) -> bool {
        false
    }
    fn trace_build(&mut self, _: u32, _: u32, _: u32, _: u32, _: u64, _: &[u64], _: &State) -> bool {
        false
    }
}

/// Every successor of `s` that Next builds and the CONSTRAINT keeps, each with the slot that
/// built it (an index into `SLOT_NAMES`), in the order `successors` emits them and as many
/// times
pub fn successors<F: FnMut(u32, &State)>(s: &State, mut f: F) {
    super::traced_builds(s, &mut WsKept(&mut f));
}

/// Calls its closure with each pruned successor that fails a check TLC still makes on it
struct WsPruned<'f, F>(&'f mut F);

impl<F: FnMut(u32, u32, &[u64])> super::TraceSink for WsPruned<'_, F> {
    fn trace_kept(&mut self, _: u32, _: u32, _: &State) -> bool {
        false
    }

    fn trace_overflow(&mut self, _: u32, _: u64, _: bool, _: &[u64]) -> bool {
        false
    }

    fn trace_pruned(&mut self, slot: u32, code: u32, cursor: &[u64]) -> bool {
        (self.0)(slot, code, ws_named(cursor));
        false
    }
    fn trace_build(&mut self, _: u32, _: u32, _: u32, _: u32, _: u64, _: &[u64], _: &State) -> bool {
        false
    }
}

/// Every successor of `s` that CONSTRAINT or ACTION_CONSTRAINT prunes and that fails a check
/// TLC still makes on it: its slot, the failure's code as `Sink::pruned` takes it and the
/// cursor its slot started from, in the order `successors` reaches them
pub fn pruned<F: FnMut(u32, u32, &[u64])>(s: &State, mut f: F) {
    if @PRUNED_WALK@ {
        super::traced_successors(s, &mut WsPruned(&mut f));
    }
}

/// Calls its closure with each build that stops the search
struct WsOverflows<'a, F> {
    s: &'a State,
    cuts: bool,
    f: &'a mut F,
}

impl<F: FnMut(u32, u32, u64, &[u64])> super::TraceSink for WsOverflows<'_, F> {
    fn trace_kept(&mut self, _: u32, _: u32, _: &State) -> bool {
        false
    }

    fn trace_overflow(&mut self, slot: u32, site: u64, check: bool, cursor: &[u64]) -> bool {
        // a failed check names its fault; a count past MULT_MAX overflows at FORK_SITE
        let code = if check {
            super::trace_fault(self.s, slot, &ws_cursor(cursor))
        } else {
            @FAULT_OVERFLOW@
        };
        (self.f)(slot, code, site, ws_named(cursor));
        false
    }

    fn trace_pruned(&mut self, slot: u32, code: u32, cursor: &[u64]) -> bool {
        if self.cuts && code == @PRUNED_TRUNCATED@ {
            (self.f)(slot, @FAULT_OVERFLOW@, @TRUNCATED_SITE@, ws_named(cursor));
        }
        false
    }

    fn trace_build(&mut self, _: u32, _: u32, _: u32, _: u32, _: u64, _: &[u64], _: &State) -> bool {
        false
    }
}

/// Every build whose action, from `s`, gives a value outside the state encoding or raises an
/// evaluation error, in the order `successors` makes them, a family's copy by copy, with its
/// slot, the `FAULT_*` code of the check that failed, the overflow site it left (0 for an
/// error TLC raises, NO_SITE for one that names none, FORK_SITE for a branch count past
/// MULT_MAX) and the cursor its slot started from, which `pruned_var` decodes the successor of
/// when the code is flagged FAULT_ON_SUCCESSOR; with `cuts`, also each pruned successor whose
/// sequence its slot cut short, as FAULT_OVERFLOW at TRUNCATED_SITE
pub fn overflows<F: FnMut(u32, u32, u64, &[u64])>(s: &State, cuts: bool, mut f: F) {
    let mut sink = WsOverflows { s, cuts, f: &mut f };
    if cuts && @PRUNED_WALK@ {
        super::traced_successors(s, &mut sink);
    } else {
        super::traced_builds(s, &mut sink);
    }
}
"#;

/// Forwards the arena's walk of an interned value to a trace visitor
const ARENA_VISIT: &str = r#"
// a pruned decoder can encounter a bad handle after opening a record or sequence
#[derive(Clone, Debug, PartialEq, Eq)]
enum Op {
    Int(i64), Bool(bool), String(&'static str), Model(&'static str),
    Open(Kind), Field(&'static str), Close,
}

fn replay(ops: Vec<Op>, v: &mut impl Visit) {
    for op in ops {
        match op {
            Op::Int(x) => v.int(x),
            Op::Bool(x) => v.boolean(x),
            Op::String(x) => v.string(x),
            Op::Model(x) => v.model_value(x),
            Op::Open(k) => v.open(k),
            Op::Field(n) => v.field(n),
            Op::Close => v.close(),
        }
    }
}

struct Pending(Result<Vec<Op>, DecodeError>);

impl Pending {
    fn push(&mut self, op: Op) {
        if let Ok(ops) = &mut self.0 {
            ops.push(op);
        }
    }
}

impl Visit for Pending {
    fn int(&mut self, x: i64) { self.push(Op::Int(x)); }
    fn boolean(&mut self, x: bool) { self.push(Op::Bool(x)); }
    fn string(&mut self, x: &'static str) { self.push(Op::String(x)); }
    fn model_value(&mut self, x: &'static str) { self.push(Op::Model(x)); }
    fn open(&mut self, k: Kind) { self.push(Op::Open(k)); }
    fn field(&mut self, n: &'static str) { self.push(Op::Field(n)); }
    fn close(&mut self) { self.push(Op::Close); }
}

trait PrunedVisit: Visit {
    fn handle(&mut self, id: u32);
}

impl PrunedVisit for Pending {
    fn handle(&mut self, id: u32) {
        if self.0.is_ok() && super::gm::arena().try_visit(id, &mut ArenaVisit(self)).is_err() {
            self.0 = Err(DecodeError::InvalidHandle(id));
        }
    }
}


fn collect(v: &mut impl Visit, decode: impl FnOnce(&mut Pending)) -> Result<(), DecodeError> {
    let mut pending = Pending(Ok(Vec::new()));
    decode(&mut pending);
    replay(pending.0?, v);
    Ok(())
}

/// Forwards the arena's walk of an interned value to a trace visitor
struct ArenaVisit<'v, V: Visit>(&'v mut V);

impl<V: Visit> ::warpspec_intern::compiled::Visit<'static> for ArenaVisit<'_, V> {
    fn int(&mut self, v: i64) {
        self.0.int(v);
    }

    fn boolean(&mut self, v: bool) {
        self.0.boolean(v);
    }

    fn string(&mut self, s: &'static str) {
        self.0.string(s);
    }

    fn model_value(&mut self, name: &'static str) {
        self.0.model_value(name);
    }

    fn open(&mut self, k: ::warpspec_intern::compiled::Kind) {
        use ::warpspec_intern::compiled::Kind as A;
        self.0.open(match k {
            A::Set => Kind::Set,
            A::Seq => Kind::Seq,
            A::Rec => Kind::Rec,
            A::Fun => Kind::Fun,
        });
    }

    fn field(&mut self, name: &'static str) {
        self.0.field(name);
    }

    fn close(&mut self) {
        self.0.close();
    }
}
"#;

#[cfg(test)]
mod tests {
    use super::sanitize_header_line;

    #[test]
    fn header_neutralizes_line_breaks_and_bidi_controls() {
        assert_eq!(sanitize_header_line("Send(p1, \"ok\")"), "Send(p1, \"ok\")");
        assert_eq!(
            sanitize_header_line("x\u{2028}pub fn evil(){}\u{202e}\n\r\t"),
            "x\\u{2028}pub fn evil(){}\\u{202e}\\n\\r\\t"
        );
    }
}
