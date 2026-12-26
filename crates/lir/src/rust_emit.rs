//! Rust source emitter from a verified [`crate::ir::Module`], mirroring [`crate::c`].
//!
//! Emits clean, warning-free Rust (`rustc --edition 2024 -D warnings`) whose integer
//! operations always use explicit wrapping methods (`wrapping_add`, `wrapping_sub`,
//! `wrapping_mul`, `wrapping_neg`, `wrapping_shl`, `wrapping_shr`, `wrapping_abs`), so the
//! emitted code matches [`crate::interp`] and [`crate::c`] identically under both debug and
//! release compiler flags.
//!
//! All emitted features (sink usage, liveness, runtime host calls, interned-arena calls,
//! visitor calls, widest integer width) are recorded in typed sets ([`EmittedFeatures`]) as
//! nodes are emitted rather than by scanning emitted text.

use std::collections::{BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

use crate::build::{
    const_val_matches_ty, is_reserved_meta_item, is_rust_keyword, is_valid_ident,
    validate_meta_consts,
};
use crate::gpu::Blocker;
use crate::ir::{
    ArenaFn, Arg, Arm, BinOp, Block, ConstVal, Expr, ExprKind, Func, HostFn, Int, Intrinsic, Label,
    Live, Liveness, Local, Module, Pass, Place, PrunedTrace, SinkCall, SinkProtocol, Stmt, Ty,
    UnOp, VisitOp,
};
use crate::verify::{Purpose, Verified};

#[cfg(feature = "runner")]
mod decode;
#[cfg(feature = "runner")]
mod runner;

#[cfg(feature = "runner")]
pub use runner::{RunnerSource, emit_runner};

type R<T> = Result<T, String>;

/// Name of the sink parameter in emitted functions that take a sink.
const SINK_PARAM: &str = "ws_sink";

/// Name of the visitor parameter in emitted pruned-state trace decoder functions.
const VISIT_PARAM: &str = "ws_v";

/// Configuration controlling what surrounding module items [`emit_rust_with`] emits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RustOptions {
    /// Emit crate-level `#![allow(...)]` attributes for generated code.
    pub crate_attrs: bool,
    /// Emit `State` alias and metadata constants (`W`, `INIT`, `INIT_GENERATED`,
    /// `CHECK_DEADLOCK`, `INVARIANT_NAMES`, etc.) when not already present in `Module::consts`.
    pub emit_meta_consts: bool,
    /// Emit `pub trait Sink` when any emitted function takes a sink.
    pub emit_sink_trait: bool,
    /// Emit `pub mod live { ... }` when `Module::live` is [`Liveness::Lowered`], and refuse
    /// [`Liveness::Unsupported`] unless disabled for intentional safety-only emission.
    pub emit_live_module: bool,
    /// Emit `pub mod trace { ... }` when `Module::pruned_trace` is `Some(Ok(..))`, and refuse
    /// `Some(Err(..))` unless disabled.
    pub emit_pruned_trace: bool,
    /// With `emit_pruned_trace`, return the pruned trace decoders apart, in
    /// [`EmittedRust::pruned_trace`], for a caller that writes the `trace` module around them
    pub detach_pruned_trace: bool,
    /// Allow emitting a module carrying `Module::intern` seed/lazy/permutation data without
    /// serializing that arena initializer. Defaults to `false` so interned arena data is never
    /// silently dropped.
    pub allow_omitted_intern: bool,
    /// Emit raw-pointer `load` / `store` and `slot_of` runner helpers when `meta.words > 0`.
    pub emit_abi_helpers: bool,
    /// Module path prefix for runtime [`HostFn`] calls (default `"rt"`).
    pub host_module: String,
    /// Module path prefix for [`ArenaFn`] calls (default `"gm"`).
    pub arena_module: String,
    /// Optional module path prefix for trace-decoder visitor [`HostFn`] calls (`HostFn::is_visit`)
    /// outside `pub mod trace`. When `None`, standalone visitor calls are rejected with an error.
    pub visit_module: Option<String>,
}

impl Default for RustOptions {
    fn default() -> Self {
        Self {
            crate_attrs: true,
            emit_meta_consts: true,
            emit_sink_trait: true,
            emit_live_module: true,
            emit_pruned_trace: true,
            detach_pruned_trace: false,
            allow_omitted_intern: false,
            emit_abi_helpers: false,
            host_module: "rt".into(),
            arena_module: "gm".into(),
            visit_module: None,
        }
    }
}

/// Typed summary of every feature used by an emitted module (recorded during AST emission).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EmittedFeatures {
    pub uses_sink: bool,
    /// Whether a function takes a trace walk's sink, the emitted `TraceSink`
    pub uses_trace_sink: bool,
    pub uses_live: bool,
    pub uses_pruned_trace: bool,
    pub host_fns: BTreeSet<HostFn>,
    pub arena_fns: BTreeSet<ArenaFn>,
    pub visit_fns: BTreeSet<HostFn>,
    pub widest_int: u32,
}

/// Result of [`emit_rust_with`]: emitted Rust text and its typed feature summary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EmittedRust {
    pub code: String,
    pub features: EmittedFeatures,
    /// The pruned trace decoders, when [`RustOptions::detach_pruned_trace`] asked for them apart
    pub pruned_trace: Option<PrunedDecoders>,
}

/// A model's pruned-state trace decoders written apart from the `trace` module: functions
/// `pruned_var` and `init_pruned_var` and the helpers they call, which name `Kind` and `Visit`
/// and the model's items as the module around them brings them into scope
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrunedDecoders {
    pub code: String,
    /// Whether a decoder visits an interned value by its handle (`Visit::handle`)
    pub uses_handle: bool,
}

/// Emits `m` as standalone Rust source with default [`RustOptions`]: its trace walks too. A
/// verdict module that checks pruned states comes lowered with those checks; a probe may not
pub fn emit_rust<P: Purpose>(m: &Verified<P>) -> Result<String, Blocker> {
    emit_rust_with(m, &RustOptions::default()).map(|emitted| emitted.code)
}

/// Emits `m` as Rust source under `opts`, returning both the source and typed [`EmittedFeatures`].
pub fn emit_rust_with<P: Purpose>(
    m: &Verified<P>,
    opts: &RustOptions,
) -> Result<EmittedRust, Blocker> {
    emit_module(m.module(), opts).map_err(|why| Blocker::construct("Rust", why))
}

/// Formats a Rust string literal safely (escaping quotes, backslashes, and control characters).
pub fn rust_str_lit(s: &str) -> String {
    format!("{s:?}")
}

/// Maps a liveness IR function name (`live_state`, etc.) to its name inside `pub mod live`.
fn live_fn_name(name: &str) -> &str {
    match name {
        "live_state" => "state",
        "live_step" => "step",
        "live_init" => "init",
        "live_step_fault" => "step_fault",
        "live_atom_fault" => "atom_fault",
        "live_tableau" => "tableau",
        other => other,
    }
}

fn emit_module(m: &Module, opts: &RustOptions) -> R<EmittedRust> {
    if m.meta.dropped_checks {
        return Err(crate::VerifyError::DroppedChecks.to_string());
    }
    if !is_valid_module_path(&opts.host_module) {
        return Err(format!("invalid host_module path `{}`", opts.host_module));
    }
    if !is_valid_module_path(&opts.arena_module) {
        return Err(format!("invalid arena_module path `{}`", opts.arena_module));
    }
    if let Some(vm) = &opts.visit_module
        && !is_valid_module_path(vm)
    {
        return Err(format!("invalid visit_module path `{vm}`"));
    }

    if m.intern.is_some() && !opts.allow_omitted_intern {
        return Err(
            "module carries interned arena seed data (Module::intern) which rust_emit does not serialize (set allow_omitted_intern=true only when supplying an external gm module)"
                .into(),
        );
    }
    if let Err((name, _)) = validate_meta_consts(&m.consts, &m.meta) {
        return Err(format!(
            "constant `{name}` disagrees with Module::meta; keep constants and Meta in sync"
        ));
    }

    let mut features = EmittedFeatures {
        widest_int: m.widest_int(),
        ..EmittedFeatures::default()
    };

    let has_canon = m.funcs.iter().any(|f| f.name == "canon");
    if m.meta.symmetry != has_canon {
        return Err(if m.meta.symmetry {
            "meta.symmetry is true, but the module defines no `canon` function; emitted Rust would lose symmetry metadata on re-lowering".into()
        } else {
            "meta.symmetry is false, but the module defines a `canon` function; emitted Rust would enable symmetry metadata on re-lowering".into()
        });
    }
    let has_rt_start = m.funcs.iter().any(|f| f.name == "rt_start");
    if m.meta.runtime != has_rt_start {
        return Err(if m.meta.runtime {
            "meta.runtime is true, but the module defines no `rt_start` function; emitted Rust would lose runtime metadata on re-lowering".into()
        } else {
            "meta.runtime is false, but the module defines an `rt_start` function; emitted Rust would enable runtime metadata on re-lowering".into()
        });
    }
    let any_sink_pruned = m.funcs.iter().any(func_has_sink_pruned);
    let any_pruned_slot = m.funcs.iter().any(|f| {
        f.name == "pruned"
            || f.name
                .strip_prefix("pruned_")
                .is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()))
    });
    if (any_sink_pruned || any_pruned_slot) && !(m.meta.pruned_checks && m.meta.pruned_lowered) {
        return Err(
            "module contains sink.pruned(...) or pruned/pruned_<k> helpers without meta.pruned_checks && meta.pruned_lowered; emitted Rust would flip pruned checks on re-lowering"
                .into(),
        );
    }
    if m.meta.pruned_checks && m.meta.pruned_lowered {
        let has_pruned_marker =
            !m.meta.init_pruned.is_empty() || any_sink_pruned || any_pruned_slot;
        if !has_pruned_marker {
            return Err(
                "meta.pruned_checks is true, but the module has no INIT_PRUNED, pruned_<k>, or sink.pruned(...) calls; emitted Rust would lose pruned_checks metadata on re-lowering"
                    .into(),
            );
        }
    }

    // Index function signatures (params' Pass modes) so call sites know & / &mut / value.
    // Keep top-level functions separate from liveness functions so top-level/trace code cannot
    // emit unresolved bare calls to helpers emitted inside `mod live`.
    let mut top_fn_passes: HashMap<&str, Vec<Pass>> = HashMap::new();
    let mut fn_passes: HashMap<&str, Vec<Pass>> = HashMap::new();
    let mut reserved_globals: HashSet<String> = HashSet::new();
    for meta_name in [
        "W",
        "State",
        "Sink",
        "INIT",
        "INIT_GENERATED",
        "CHECK_DEADLOCK",
        "INVARIANT_NAMES",
        "INV_EVAL_ERROR",
        "INV_OVERFLOW",
        "VIEW",
        "INIT_ERROR",
        "INV_ONE_CODE",
        "DENSE_KEY_BITS",
        "INIT_EVAL_ERROR",
        "INIT_CONSTRAINT_ERROR",
        "INIT_PRUNED",
        "INIT_AT",
        "HAS_PRUNED_CHECKS",
        "PRUNED_PROPERTY",
        "PRUNED_TRUNCATED",
        "RT_ONE_WORKER",
        "RT_PRINTS",
    ] {
        reserved_globals.insert(meta_name.to_string());
    }
    for f in &m.funcs {
        if is_reserved_meta_item(&f.name) {
            return Err(format!(
                "function `{}` collides with a reserved model metadata item",
                f.name
            ));
        }
        top_fn_passes.insert(f.name.as_str(), f.params.iter().map(|p| p.pass).collect());
    }
    for f in m.all_funcs() {
        if !is_valid_ident(&f.name) {
            return Err(format!("invalid function identifier `{}`", f.name));
        }
        if fn_passes
            .insert(f.name.as_str(), f.params.iter().map(|p| p.pass).collect())
            .is_some()
        {
            return Err(format!("duplicate function `{}`", f.name));
        }
        reserved_globals.insert(f.name.clone());
    }
    if let Liveness::Lowered(live) = &m.live {
        for f in &live.funcs {
            if crate::build::is_non_live_model_hook(&f.name) {
                return Err(format!(
                    "liveness function `{}` may not use a safety/model hook name",
                    f.name
                ));
            }
            reserved_globals.insert(live_fn_name(&f.name).to_string());
        }
    }

    // Emit constants first, validating names and values.
    let mut const_names: HashSet<&str> = HashSet::new();
    let mut consts_out = String::new();
    for c in &m.consts {
        if !is_valid_ident(&c.name) {
            return Err(format!("invalid constant identifier `{}`", c.name));
        }
        if fn_passes.contains_key(c.name.as_str()) {
            return Err(format!(
                "constant `{}` collides with a function of the same name",
                c.name
            ));
        }
        if !const_names.insert(c.name.as_str()) {
            return Err(format!("duplicate constant `{}`", c.name));
        }
        reserved_globals.insert(c.name.clone());
        if !const_val_matches_ty(&c.value, &c.ty) {
            return Err(format!(
                "constant {}: value does not match type {:?}",
                c.name, c.ty
            ));
        }
        if c.name == "W" && m.meta.words > 0 {
            let w = usize::try_from(m.meta.words).map_err(|_| "meta.words does not fit usize")?;
            writeln!(consts_out, "pub const W: usize = {w}usize;").unwrap();
        } else {
            let ty = fmt_ty(&c.ty);
            let val = fmt_const_val(&c.value, &c.ty)?;
            if c.name.bytes().any(|b| b.is_ascii_lowercase()) {
                writeln!(consts_out, "#[allow(non_upper_case_globals)]").unwrap();
            }
            writeln!(consts_out, "pub const {}: {ty} = {val};", c.name).unwrap();
        }
    }

    if opts.emit_abi_helpers && m.meta.words > 0 {
        for helper in ["load", "store", "slot_of"] {
            if m.funcs.iter().any(|f| f.name == helper) || const_names.contains(helper) {
                return Err(format!(
                    "emit_abi_helpers collides with existing top-level item `{helper}`"
                ));
            }
            reserved_globals.insert(helper.to_string());
        }
    }

    let inline = inline_policy(m);
    // Emit top-level functions; a trace walk takes the trace's sink, not the search's
    let mut fns_out = String::new();
    let mut sink_state_words: Option<u64> = None;
    for f in &m.funcs {
        let trace_sink = f.sink && crate::verify::sink_protocol(&f.name) == SinkProtocol::Trace;
        if f.sink && !trace_sink {
            features.uses_sink = true;
        }
        features.uses_trace_sink |= trace_sink;
        if sink_state_words.is_none() {
            sink_state_words = find_sink_emit_words(&f.body);
        }
        let mut fe = FnEmitter::new(
            f,
            &f.name,
            Scope::TopLevel,
            &top_fn_passes,
            &const_names,
            m.meta.words > 0,
            &reserved_globals,
            opts,
            &mut features,
        )?;
        fe.trace_sink = trace_sink;
        fe.inline = inline[f.name.as_str()];
        fe.emit(&mut fns_out)
            .map_err(|e| format!("{}: {e}", f.name))?;
        fns_out.push('\n');
    }

    // Emit liveness module if present and enabled; refuse silently dropping unsupported liveness.
    let mut live_out = String::new();
    if opts.emit_live_module {
        match &m.live {
            Liveness::Off => {}
            Liveness::Lowered(live) => {
                features.uses_live = true;
                emit_live_module(
                    live,
                    &fn_passes,
                    &const_names,
                    m.meta.words > 0,
                    m.meta.view,
                    &reserved_globals,
                    &inline,
                    opts,
                    &mut features,
                    &mut live_out,
                )?;
            }
            Liveness::Unsupported(why) => {
                return Err(format!(
                    "cannot emit unsupported liveness module (set emit_live_module=false for safety-only emission): {why}"
                ));
            }
        }
    }

    // Emit pruned-state trace decoders if present and enabled; refuse silently dropping errors.
    let mut trace_out = String::new();
    let mut detached = None;
    if opts.emit_pruned_trace
        && let Some(pt_res) = &m.pruned_trace
    {
        match pt_res {
            Ok(pt) => {
                features.uses_pruned_trace = true;
                features.widest_int = features.widest_int.max(widest_int_in_funcs(&pt.funcs));
                let decoders = pruned_decoders(
                    pt,
                    &top_fn_passes,
                    &const_names,
                    &reserved_globals,
                    opts,
                    &mut features,
                )?;
                if opts.detach_pruned_trace {
                    detached = Some(decoders);
                } else {
                    pruned_trace_module(&decoders, &mut trace_out);
                }
            }
            Err(why) => {
                return Err(format!(
                    "cannot emit unsupported pruned trace decoders (set emit_pruned_trace=false to omit them): {why}"
                ));
            }
        }
    }

    // Assemble final output.
    let mut out = String::from("// emitted from warpspec-lir\n");
    if opts.crate_attrs {
        out.push_str(
            "#![allow(dead_code, unused_variables, unused_assignments, unreachable_code, unused_comparisons)]\n",
        );
    }
    out.push('\n');

    let state_words = if m.meta.words > 0 {
        Some(m.meta.words)
    } else {
        sink_state_words
    };
    if let Some(expected_words) = state_words {
        for f in m.all_funcs() {
            check_sink_emit_words(&f.body, expected_words)
                .map_err(|e| format!("{}: {e}", f.name))?;
        }
        if let Some(Ok(pt)) = &m.pruned_trace {
            for f in &pt.funcs {
                check_sink_emit_words(&f.body, expected_words)
                    .map_err(|e| format!("trace::{}: {e}", f.name))?;
            }
        }
    }

    if let Some(w) = state_words
        && (opts.emit_meta_consts
            || (opts.emit_sink_trait && (features.uses_sink || features.uses_trace_sink)))
    {
        writeln!(out, "pub type State = [u64; {w}];").unwrap();
    }

    if opts.emit_sink_trait && features.uses_sink {
        if state_words.is_none() {
            return Err("a function takes a sink, but no State width is defined".into());
        }
        out.push_str(
            "\npub trait Sink {\n    const PRUNED: bool = true;\n    fn generated(&mut self);\n    fn emit(&mut self, s: &State);\n    fn overflow(&mut self);\n    fn pruned(&mut self, code: u32);\n}\n\n",
        );
    }
    if opts.emit_sink_trait && features.uses_trace_sink {
        if state_words.is_none() {
            return Err("a trace walk takes a sink, but no State width is defined".into());
        }
        out.push_str(
            "\npub trait TraceSink {\n    fn trace_kept(&mut self, slot: u32, copies: u32, state: &State) -> bool;\n    fn trace_overflow(&mut self, slot: u32, site: u64, check: bool, cursor: &[u64]) -> bool;\n    fn trace_pruned(&mut self, slot: u32, code: u32, cursor: &[u64]) -> bool;\n    fn trace_build(&mut self, slot: u32, copies: u32, outcome: u32, code: u32, site: u64, cursor: &[u64], state: &State) -> bool;\n}\n\n",
        );
    }

    if opts.emit_meta_consts && m.meta.words > 0 {
        emit_meta_consts(m, &const_names, None, &mut out)?;
        out.push('\n');
    }

    if opts.emit_abi_helpers && m.meta.words > 0 {
        emit_abi_helpers(m.meta.words, &reserved_globals, &mut out);
        out.push('\n');
    }

    if !consts_out.is_empty() {
        out.push_str(&consts_out);
        out.push('\n');
    }

    out.push_str(&fns_out);

    if !live_out.is_empty() {
        out.push_str(&live_out);
    }

    if !trace_out.is_empty() {
        if !live_out.is_empty() {
            out.push('\n');
        }
        out.push_str(&trace_out);
    }

    Ok(EmittedRust {
        code: out,
        features,
        pruned_trace: detached,
    })
}

fn is_valid_module_path(path: &str) -> bool {
    !path.is_empty()
        && path
            .split("::")
            .all(|seg| matches!(seg, "crate" | "super" | "self") || is_valid_ident(seg))
}

fn check_sink_emit_words(b: &Block, expected: u64) -> R<()> {
    fn in_expr(e: &Expr, expected: u64) -> R<()> {
        match &e.kind {
            ExprKind::Sink(SinkCall::Emit(s)) => {
                if !matches!(s.ty.array(), Some((Ty::Int(Int::U64), n)) if n == expected) {
                    return Err(format!(
                        "sink.emit expects [u64; {expected}], found {:?}",
                        s.ty
                    ));
                }
                in_expr(s, expected)
            }
            ExprKind::Block { body, .. } => check_sink_emit_words(body, expected),
            ExprKind::Sink(s) => s
                .operands()
                .into_iter()
                .try_for_each(|x| in_expr(x, expected)),
            ExprKind::Unary(_, x)
            | ExprKind::Cast(x)
            | ExprKind::Field(x, _)
            | ExprKind::Fill(x) => in_expr(x, expected),
            ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
                in_expr(a, expected)?;
                in_expr(b, expected)
            }
            ExprKind::Select(c, a, b) => {
                in_expr(c, expected)?;
                in_expr(a, expected)?;
                in_expr(b, expected)
            }
            ExprKind::Intrinsic(_, xs)
            | ExprKind::Array(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Host(_, xs)
            | ExprKind::Arena(_, xs) => xs.iter().try_for_each(|x| in_expr(x, expected)),
            ExprKind::Call { args, .. } => args.iter().try_for_each(|a| match a {
                Arg::Value(x) => in_expr(x, expected),
                Arg::Place(p) => in_place(p, expected),
            }),
            _ => Ok(()),
        }
    }
    fn in_place(p: &Place, expected: u64) -> R<()> {
        match p {
            Place::Local(_) => Ok(()),
            Place::Index(b, i) => {
                in_place(b, expected)?;
                in_expr(i, expected)
            }
            Place::Field(b, _) => in_place(b, expected),
        }
    }
    for s in &b.stmts {
        match s {
            Stmt::Let { init: e, .. }
            | Stmt::Expr(e)
            | Stmt::Return(Some(e))
            | Stmt::Exit { value: Some(e), .. } => in_expr(e, expected)?,
            Stmt::Assign { place, value } => {
                in_place(place, expected)?;
                in_expr(value, expected)?;
            }
            Stmt::LetRef { place, .. } => in_place(place, expected)?,
            Stmt::If { cond, then, els } => {
                in_expr(cond, expected)?;
                check_sink_emit_words(then, expected)?;
                if let Some(els) = els {
                    check_sink_emit_words(els, expected)?;
                }
            }
            Stmt::While { cond, body } => {
                in_expr(cond, expected)?;
                check_sink_emit_words(body, expected)?;
            }
            Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
                check_sink_emit_words(body, expected)?;
            }
            Stmt::Switch { scrutinee, arms } => {
                in_expr(scrutinee, expected)?;
                for a in arms {
                    check_sink_emit_words(&a.body, expected)?;
                }
            }
            Stmt::Break | Stmt::Continue | Stmt::Return(None) | Stmt::Exit { value: None, .. } => {}
        }
    }
    Ok(())
}

fn find_sink_emit_words(b: &Block) -> Option<u64> {
    for s in &b.stmts {
        if let Some(w) = find_sink_emit_words_stmt(s) {
            return Some(w);
        }
    }
    None
}

fn find_sink_emit_words_place(p: &Place) -> Option<u64> {
    match p {
        Place::Local(_) => None,
        Place::Index(b, i) => {
            find_sink_emit_words_place(b).or_else(|| find_sink_emit_words_expr(i))
        }
        Place::Field(b, _) => find_sink_emit_words_place(b),
    }
}

fn find_sink_emit_words_stmt(s: &Stmt) -> Option<u64> {
    match s {
        Stmt::Let { init: e, .. }
        | Stmt::Expr(e)
        | Stmt::Return(Some(e))
        | Stmt::Exit { value: Some(e), .. } => find_sink_emit_words_expr(e),
        Stmt::Assign { place, value } => {
            find_sink_emit_words_place(place).or_else(|| find_sink_emit_words_expr(value))
        }
        Stmt::LetRef { place, .. } => find_sink_emit_words_place(place),
        Stmt::If { cond, then, els } => find_sink_emit_words_expr(cond)
            .or_else(|| find_sink_emit_words(then))
            .or_else(|| els.as_ref().and_then(find_sink_emit_words)),
        Stmt::While { cond, body } => {
            find_sink_emit_words_expr(cond).or_else(|| find_sink_emit_words(body))
        }
        Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
            find_sink_emit_words(body)
        }
        Stmt::Switch { scrutinee, arms } => find_sink_emit_words_expr(scrutinee)
            .or_else(|| arms.iter().find_map(|a| find_sink_emit_words(&a.body))),
        Stmt::Break | Stmt::Continue | Stmt::Return(None) | Stmt::Exit { value: None, .. } => None,
    }
}

fn find_sink_emit_words_expr(e: &Expr) -> Option<u64> {
    match &e.kind {
        ExprKind::Sink(SinkCall::Emit(x)) => x.ty.array().map(|(_, n)| n),
        ExprKind::Sink(s) => s.operands().into_iter().find_map(find_sink_emit_words_expr),
        ExprKind::Block { body, .. } => find_sink_emit_words(body),
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Field(x, _) | ExprKind::Fill(x) => {
            find_sink_emit_words_expr(x)
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
            find_sink_emit_words_expr(a).or_else(|| find_sink_emit_words_expr(b))
        }
        ExprKind::Select(c, a, b) => find_sink_emit_words_expr(c)
            .or_else(|| find_sink_emit_words_expr(a))
            .or_else(|| find_sink_emit_words_expr(b)),
        ExprKind::Intrinsic(_, xs)
        | ExprKind::Array(xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Host(_, xs)
        | ExprKind::Arena(_, xs) => xs.iter().find_map(find_sink_emit_words_expr),
        ExprKind::Call { args, .. } => args.iter().find_map(|a| match a {
            Arg::Value(x) => find_sink_emit_words_expr(x),
            Arg::Place(p) => find_sink_emit_words_place(p),
        }),
        _ => None,
    }
}

/// The most initial states `INIT` lists one by one; past this it is written as runs
const INIT_LISTED: usize = 1 << 16;

/// Extra runner-only metadata slices emitted beside the shared module metadata constants
#[cfg(feature = "runner")]
pub(super) struct RunnerMeta<'a> {
    pub(super) var_names: Vec<&'a str>,
    pub(super) slot_names: &'a [String],
}

#[cfg(not(feature = "runner"))]
pub(super) struct RunnerMeta<'a> {
    _phantom: std::marker::PhantomData<&'a ()>,
}

/// `states` as runs `(first, step, n)`, in order: the `n` states from `first` on, each `step`
/// past the one before it, word by word with wrapping
fn init_runs(states: &[Vec<u64>]) -> Vec<(&[u64], Vec<u64>, u64)> {
    let mut runs = Vec::new();
    let mut i = 0;
    while i < states.len() {
        let first = &states[i];
        let step: Vec<u64> = match states.get(i + 1) {
            Some(next) => next
                .iter()
                .zip(first)
                .map(|(b, a)| b.wrapping_sub(*a))
                .collect(),
            None => vec![0; first.len()],
        };
        let mut n = 1;
        while let Some(s) = states.get(i + n)
            && s.iter()
                .zip(&states[i + n - 1])
                .zip(&step)
                .all(|((b, a), d)| b.wrapping_sub(*a) == *d)
        {
            n += 1;
        }
        runs.push((first.as_slice(), step, n as u64));
        i += n;
    }
    runs
}

/// `INIT`: Init's states that satisfy the CONSTRAINT, listed, or as runs past [`INIT_LISTED`]
fn emit_init(m: &Module, out: &mut String) -> R<()> {
    let w = usize::try_from(m.meta.words).map_err(|_| "meta.words does not fit usize")?;
    if w == 0 || !m.meta.init.len().is_multiple_of(w) {
        return Err(format!(
            "meta.init length {} is not a multiple of meta.words {}",
            m.meta.init.len(),
            m.meta.words
        ));
    }
    let words = |s: &[u64]| {
        s.iter()
            .map(|x| format!("{x:#x}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let states: Vec<Vec<u64>> = m.meta.init.chunks(w).map(<[u64]>::to_vec).collect();
    // millions of initial states listed one per line would be too much code to compile, while
    // the states a product of ranges lists step through its last range a word at a time
    if states.len() > INIT_LISTED {
        out.push_str("/// Init's states that satisfy the CONSTRAINT, too many to list: each run `(first, step, n)`\n/// stands for the `n` states `first + i * step`, word by word with wrapping, for `i` in `0..n`\npub const INIT: &[(State, State, u64)] = &[\n");
        for (first, step, n) in init_runs(&states) {
            writeln!(out, "    ([{}], [{}], {n}),", words(first), words(&step)).unwrap();
        }
    } else {
        writeln!(
            out,
            "/// Init's states that satisfy the CONSTRAINT\npub const INIT: [State; {}] = [",
            states.len()
        )
        .unwrap();
        for s in &states {
            writeln!(out, "    [{}],", words(s)).unwrap();
        }
    }
    out.push_str("];\n");
    Ok(())
}

/// Single owner of the metadata constants emitted from `m.meta` for both standalone modules and
/// runner files, skipping any constant already defined in `existing`
pub(super) fn emit_meta_consts(
    m: &Module,
    existing: &HashSet<&str>,
    runner: Option<&RunnerMeta<'_>>,
    out: &mut String,
) -> R<()> {
    let meta = &m.meta;
    let w = usize::try_from(meta.words).map_err(|_| "meta.words does not fit usize")?;
    let mut put = |name: &str, doc: &str, ty: &str, val: String| {
        if !existing.contains(name) {
            writeln!(out, "/// {doc}\npub const {name}: {ty} = {val};").unwrap();
        }
    };
    let strs = |xs: &mut dyn Iterator<Item = &str>| {
        format!("&[{}]", xs.map(rust_str_lit).collect::<Vec<_>>().join(", "))
    };
    let nums = |xs: &[u32]| {
        format!(
            "&[{}]",
            xs.iter().map(u32::to_string).collect::<Vec<_>>().join(", ")
        )
    };
    if runner.is_none() {
        put("W", "State width in 64-bit words", "usize", w.to_string());
    }
    put(
        "INIT_GENERATED",
        "Init's states as TLC counts them generated, before the CONSTRAINT",
        "u64",
        meta.init_generated.to_string(),
    );
    put(
        "CHECK_DEADLOCK",
        "The cfg's CHECK_DEADLOCK",
        "bool",
        meta.check_deadlock.to_string(),
    );
    put(
        "SYMMETRY",
        "Whether `fingerprint` reduces by the cfg's SYMMETRY",
        "bool",
        meta.symmetry.to_string(),
    );
    put(
        "VIEW",
        "Whether the cfg's VIEW fingerprints the states, so one fingerprint can stand for several",
        "bool",
        meta.view.to_string(),
    );
    put(
        "INIT_ERROR",
        "Whether TLC stops with an error evaluating the VIEW of the initial state after the last of `INIT`",
        "bool",
        meta.view_init_error().to_string(),
    );
    put(
        "INV_EVAL_ERROR",
        "The flag an invariant code carries when evaluating it raised TLC's error",
        "u32",
        meta.inv_eval_error.to_string(),
    );
    put(
        "INV_OVERFLOW",
        "The flag an invariant code carries when it gave a value outside the encoding",
        "u32",
        meta.inv_overflow.to_string(),
    );
    put(
        "INV_ONE_CODE",
        "Whether `invariants_hold` fails with one code only",
        "bool",
        meta.inv_one_code.to_string(),
    );
    put(
        "HAS_PRUNED_CHECKS",
        "Whether CONSTRAINT or ACTION_CONSTRAINT prunes states TLC still checks",
        "bool",
        meta.pruned_checks.to_string(),
    );
    if meta.dense_key_bits != 0 {
        put(
            "DENSE_KEY_BITS",
            "Used bits of the one packed word that is each state's own key",
            "u32",
            meta.dense_key_bits.to_string(),
        );
    }
    let (eval, constraint) = match &meta.init_stop {
        Some(crate::ir::InitStop::Eval(why)) => (why.to_string(), None),
        Some(crate::ir::InitStop::Constraint(why)) => (String::new(), Some(why.to_string())),
        Some(crate::ir::InitStop::View) | None => (String::new(), None),
    };
    put(
        "INIT_EVAL_ERROR",
        "TLC's error the branch of Init after the last of `INIT` raises, or empty where none does",
        "&str",
        rust_str_lit(&eval),
    );
    if let Some(why) = constraint {
        put(
            "INIT_CONSTRAINT_ERROR",
            "TLC's error evaluating a CONSTRAINT on the initial state after the last of `INIT`",
            "&str",
            rust_str_lit(&why),
        );
    }
    put(
        "INVARIANT_NAMES",
        "The cfg's INVARIANTs, then its `[]P` PROPERTIES, in the order `invariants_hold` checks them",
        "&[&str]",
        strs(&mut meta.invariant_names.iter().map(String::as_str)),
    );
    #[cfg(feature = "runner")]
    if let Some(r) = runner {
        put(
            "VAR_NAMES",
            "The state variables, in the order `trace::var` numbers them",
            "&[&str]",
            strs(&mut r.var_names.iter().copied()),
        );
        put(
            "SLOT_NAMES",
            "The TLC action each slot belongs to, which a counterexample prints as its operator",
            "&[&str]",
            strs(&mut r.slot_names.iter().map(String::as_str)),
        );
        put(
            "TLC_ACTION_IDS",
            "Ordered TLC action index of each slot",
            "&[u32]",
            nums(&meta.tlc_action_ids),
        );
    }
    put(
        "INIT_PRUNED",
        "Init's states the CONSTRAINT prunes that fail a check TLC still makes on them, one code each",
        "&[u32]",
        nums(&meta.init_pruned),
    );
    put(
        "INIT_AT",
        "The place in Init's order of each of `INIT`'s states, then of each `INIT_PRUNED` entry; empty when the places are the states' own indices",
        "&[u32]",
        nums(&meta.init_at),
    );
    if runner.is_none() {
        if meta.pruned_property != 0 {
            put(
                "PRUNED_PROPERTY",
                "Pruned-state code flag for a temporal property check",
                "u32",
                meta.pruned_property.to_string(),
            );
        }
        if meta.pruned_truncated != 0 {
            put(
                "PRUNED_TRUNCATED",
                "Pruned-state code sentinel when too many pruned failures occurred",
                "u32",
                meta.pruned_truncated.to_string(),
            );
        }
    }
    if meta.runtime || (runner.is_none() && (meta.one_worker || meta.prints)) {
        put(
            "RT_ONE_WORKER",
            "Whether the search runs on one worker, as the model writes TLC's registers or draws as it searches",
            "bool",
            meta.one_worker.to_string(),
        );
        put(
            "RT_PRINTS",
            "Whether the model prints as it searches, so one worker checks in TLC's order",
            "bool",
            meta.prints.to_string(),
        );
        if runner.is_some() {
            let recovery = match &meta.recovery {
                Some(r) => format!(
                    "Some(({}, {}, {}))",
                    r.seeds,
                    r.init_reads,
                    nums(&r.through)
                ),
                None => "None".into(),
            };
            put(
                "RT_RECOVERY",
                "Effects evaluated again when TLC recovers a behavior",
                "Option<(usize, bool, &[u32])>",
                recovery,
            );
        }
    }
    if !existing.contains("INIT") {
        emit_init(m, out)?;
    }
    Ok(())
}

fn fresh_param(base: &str, reserved: &HashSet<String>, used: &mut HashSet<String>) -> String {
    if !reserved.contains(base) && used.insert(base.to_string()) {
        return base.to_string();
    }
    let sep = if base.ends_with('_') { "" } else { "_" };
    let mut k: u64 = 1;
    loop {
        let cand = format!("{base}{sep}{k}");
        if !reserved.contains(&cand) && used.insert(cand.clone()) {
            return cand;
        }
        k += 1;
    }
}

/// How rustc may compile an emitted function. Every function the search's hot loop reaches is
/// inlined into it; `pruned`, with what only it reaches, stays cold and out of line
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Inline {
    Always,
    Free,
}

impl Inline {
    /// The attribute written before the function, if any
    fn attr(self) -> &'static str {
        match self {
            Inline::Always => "#[inline(always)]\n",
            Inline::Free => "",
        }
    }
}

/// The module's functions the search calls, besides every liveness function
const SEARCH_ENTRIES: [&str; 6] = [
    "successors",
    "invariants_hold",
    "fingerprint",
    "fingerprint_hi",
    "canon",
    "enabled",
];

/// The check of a successor the CONSTRAINT or ACTION_CONSTRAINT prunes
const PRUNED_CHECK: &str = "pruned";

/// Each function's [`Inline`] from the call graph: what a search entry reaches without passing
/// through [`PRUNED_CHECK`] is inlined always, and the rest is left to rustc
fn inline_policy(m: &Module) -> HashMap<&str, Inline> {
    /// The functions `f` calls
    fn callees(f: &Func) -> Vec<&str> {
        let mut out = Vec::new();
        crate::verify::visit_block(&f.body, &mut |e: &Expr| {
            if let ExprKind::Call { func, .. } = &e.kind {
                out.push(func.as_str());
            }
        });
        out
    }
    /// The functions of `funcs` that `roots` reach, without passing through `skip`
    fn reach<'m>(
        funcs: &HashMap<&'m str, &'m Func>,
        roots: Vec<&'m str>,
        skip: &HashSet<&'m str>,
    ) -> HashSet<&'m str> {
        let mut seen = HashSet::new();
        let mut todo = roots;
        while let Some(n) = todo.pop() {
            let Some(f) = funcs.get(n) else { continue };
            if skip.contains(n) || !seen.insert(n) {
                continue;
            }
            todo.extend(callees(f));
        }
        seen
    }
    let funcs: HashMap<&str, &Func> = m.all_funcs().map(|f| (f.name.as_str(), f)).collect();
    let live = match &m.live {
        Liveness::Lowered(l) => l.funcs.iter().map(|f| f.name.as_str()).collect(),
        _ => Vec::new(),
    };
    let always = reach(
        &funcs,
        SEARCH_ENTRIES.into_iter().chain(live).collect(),
        &HashSet::from([PRUNED_CHECK]),
    );
    funcs
        .into_keys()
        .map(|n| {
            let how = if always.contains(n) {
                Inline::Always
            } else {
                Inline::Free
            };
            (n, how)
        })
        .collect()
}

fn emit_abi_helpers(words: u64, reserved_globals: &HashSet<String>, out: &mut String) {
    let mut load_used = HashSet::new();
    let lp = fresh_param("ws_p", reserved_globals, &mut load_used);
    let loads: Vec<String> = (0..words).map(|i| format!("*{lp}.add({i})")).collect();
    writeln!(
        out,
        "/// # Safety\n/// `{lp}` must point to {words} readable `u64` words.\n#[inline(always)]\npub unsafe fn load({lp}: *const u64) -> State {{\n    unsafe {{ [{}] }}\n}}\n",
        loads.join(", ")
    )
    .unwrap();
    let mut store_used = HashSet::new();
    let sp = fresh_param("ws_p", reserved_globals, &mut store_used);
    let ss = fresh_param("ws_s", reserved_globals, &mut store_used);
    writeln!(
        out,
        "/// # Safety\n/// `{sp}` must point to {words} writable `u64` words.\n#[inline(always)]\npub unsafe fn store({sp}: *mut u64, {ss}: &State) {{\n    unsafe {{"
    )
    .unwrap();
    for i in 0..words {
        writeln!(out, "        *{sp}.add({i}) = {ss}[{i}];").unwrap();
    }
    writeln!(out, "    }}\n}}\n").unwrap();
    let mut slot_used = HashSet::new();
    let fp = fresh_param("ws_fp", reserved_globals, &mut slot_used);
    let cap = fresh_param("ws_cap", reserved_globals, &mut slot_used);
    writeln!(
        out,
        "#[inline(always)]\npub fn slot_of({fp}: u64, {cap}: u64) -> u64 {{\n    (({fp} >> 32) * {cap}) >> 32\n}}"
    )
    .unwrap();
}

#[allow(clippy::too_many_arguments)]
fn emit_live_module(
    live: &Live,
    fn_passes: &HashMap<&str, Vec<Pass>>,
    const_names: &HashSet<&str>,
    w_is_usize: bool,
    has_view: bool,
    reserved_globals: &HashSet<String>,
    inline: &HashMap<&str, Inline>,
    opts: &RustOptions,
    features: &mut EmittedFeatures,
    out: &mut String,
) -> R<()> {
    if live.funcs.iter().any(|f| f.name == "live_tableau")
        && (!has_view || !live.tables.contains_key("tableau_atoms"))
    {
        return Err(
            "live_tableau requires meta.view = true and TABLEAU_ATOMS so re-lowering retains it"
                .into(),
        );
    }
    let lm = live.meta()?;
    let live_names: HashSet<&str> = live.funcs.iter().map(|f| f.name.as_str()).collect();
    let live_const_names: HashSet<&str> = HashSet::from([
        "ON",
        "STATE_ATOMS",
        "STEP_ATOMS",
        "ATOM_NAMES",
        "FAIR",
        "INIT",
        "ACTION",
        "CHECKS",
        "SOLUTIONS",
        "TABLEAU_ATOMS",
        "SAFETY_SINKS",
    ]);
    let mut live_mapped_names: HashSet<&str> = HashSet::with_capacity(live.funcs.len());
    for f in &live.funcs {
        if matches!(
            f.name.as_str(),
            "state" | "step" | "init" | "step_fault" | "atom_fault" | "tableau"
        ) {
            return Err(format!(
                "liveness function `{}` uses a bare hook name; use its canonical `live_*` name",
                f.name
            ));
        }
        let mapped = live_fn_name(&f.name);
        if live_const_names.contains(mapped) {
            return Err(format!(
                "liveness function `live::{mapped}` collides with liveness constant `{mapped}`"
            ));
        }
        if !live_mapped_names.insert(mapped) {
            return Err(format!(
                "duplicate emitted liveness function name `live::{mapped}`"
            ));
        }
    }
    let mut live_reserved = reserved_globals.clone();
    for &cn in &live_const_names {
        live_reserved.insert(cn.to_string());
    }

    writeln!(out, "pub mod live {{").unwrap();
    writeln!(out, "    #[allow(unused_imports)]").unwrap();
    writeln!(out, "    use super::*;").unwrap();
    writeln!(out, "    pub const ON: bool = true;").unwrap();
    writeln!(
        out,
        "    pub const STATE_ATOMS: usize = {};",
        lm.state_atoms
    )
    .unwrap();
    writeln!(out, "    pub const STEP_ATOMS: usize = {};", lm.step_atoms).unwrap();

    let atom_names: Vec<String> = lm.atom_names.iter().map(|s| rust_str_lit(s)).collect();
    writeln!(
        out,
        "    pub const ATOM_NAMES: &[&str] = &[{}];",
        atom_names.join(", ")
    )
    .unwrap();

    let fair: Vec<String> = lm
        .fair
        .iter()
        .map(|f| format!("({}, {}u32, {}u32)", f.strong, f.enabled, f.step))
        .collect();
    writeln!(
        out,
        "    pub const FAIR: &[(bool, u32, u32)] = &[{}];",
        fair.join(", ")
    )
    .unwrap();

    let init: Vec<String> = lm
        .init
        .iter()
        .map(|(p, a)| format!("({}, {a}u32)", rust_str_lit(p)))
        .collect();
    writeln!(
        out,
        "    pub const INIT: &[(&str, u32)] = &[{}];",
        init.join(", ")
    )
    .unwrap();

    let action: Vec<String> = lm
        .action
        .iter()
        .map(|(p, a)| format!("({}, {a}u32)", rust_str_lit(p)))
        .collect();
    writeln!(
        out,
        "    pub const ACTION: &[(&str, u32)] = &[{}];",
        action.join(", ")
    )
    .unwrap();

    let fmt_u32_slice = |xs: &[u32]| -> String {
        let items: Vec<String> = xs.iter().map(|x| format!("{x}u32")).collect();
        format!("&[{}]", items.join(", "))
    };

    writeln!(
        out,
        "    pub const CHECKS: &[(&str, &[(bool, &[u32], &[u32])], &[&[u32]])] = &["
    )
    .unwrap();
    for ch in &lm.checks {
        let nodes: Vec<String> = ch
            .nodes
            .iter()
            .map(|nd| {
                format!(
                    "({}, {}, {})",
                    nd.init,
                    fmt_u32_slice(&nd.lits),
                    fmt_u32_slice(&nd.succ)
                )
            })
            .collect();
        let accepts: Vec<String> = ch.accept.iter().map(|a| fmt_u32_slice(a)).collect();
        writeln!(
            out,
            "        ({}, &[{}], &[{}]),",
            rust_str_lit(&ch.property),
            nodes.join(", "),
            accepts.join(", ")
        )
        .unwrap();
    }
    writeln!(out, "    ];").unwrap();

    writeln!(
        out,
        "    pub const SOLUTIONS: &[(&[u32], &[u32], usize, &[&[u32]])] = &["
    )
    .unwrap();
    for sol in &lm.solutions {
        let nodes: Vec<String> = sol.nodes.iter().map(|nd| fmt_u32_slice(nd)).collect();
        writeln!(
            out,
            "        ({}, {}, {}, &[{}]),",
            fmt_u32_slice(&sol.action),
            fmt_u32_slice(&sol.state),
            sol.init_nodes,
            nodes.join(", ")
        )
        .unwrap();
    }
    writeln!(out, "    ];").unwrap();

    if !lm.tableau_atoms.is_empty() || live.tables.contains_key("tableau_atoms") {
        writeln!(
            out,
            "    pub const TABLEAU_ATOMS: &[u32] = {};",
            fmt_u32_slice(&lm.tableau_atoms)
        )
        .unwrap();
    }
    if !lm.safety_sinks.is_empty() || live.tables.contains_key("safety_sinks") {
        writeln!(
            out,
            "    pub const SAFETY_SINKS: &[u32] = {};",
            fmt_u32_slice(&lm.safety_sinks)
        )
        .unwrap();
    }
    out.push('\n');

    for f in &live.funcs {
        let emitted_name = live_fn_name(&f.name);
        let mut fe = FnEmitter::new(
            f,
            emitted_name,
            Scope::LiveSubmod {
                live_names: &live_names,
                live_mapped_names: &live_mapped_names,
                live_const_names: &live_const_names,
            },
            fn_passes,
            const_names,
            w_is_usize,
            &live_reserved,
            opts,
            features,
        )?;
        fe.inline = inline[f.name.as_str()];
        let mut buf = String::new();
        fe.emit(&mut buf).map_err(|e| format!("{}: {e}", f.name))?;
        for line in buf.lines() {
            if line.is_empty() {
                out.push('\n');
            } else {
                writeln!(out, "    {line}").unwrap();
            }
        }
        out.push('\n');
    }

    writeln!(out, "}}").unwrap();
    Ok(())
}

/// The pruned trace decoders of `pt`, written to sit in a module that brings `Kind`, `Visit`
/// and the model's items into scope
fn pruned_decoders(
    pt: &PrunedTrace,
    base_fn_passes: &HashMap<&str, Vec<Pass>>,
    const_names: &HashSet<&str>,
    reserved_globals: &HashSet<String>,
    opts: &RustOptions,
    features: &mut EmittedFeatures,
) -> R<PrunedDecoders> {
    let mut fn_passes = base_fn_passes.clone();
    let mut trace_names: HashSet<&str> = HashSet::new();
    let mut trace_reserved = reserved_globals.clone();
    trace_reserved.insert("Kind".to_string());
    trace_reserved.insert("Visit".to_string());
    trace_reserved.insert("init_pruned_var".to_string());
    for f in &pt.funcs {
        let valid_decoder = matches!(f.name.as_str(), "pruned_var" | "pruned_build")
            || f.name
                .strip_prefix('u')
                .is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()));
        if !valid_decoder {
            return Err(format!("unknown pruned trace helper `{}`", f.name));
        }
        if !trace_names.insert(f.name.as_str()) || base_fn_passes.contains_key(f.name.as_str()) {
            return Err(format!(
                "trace::{} shares an existing function name",
                f.name
            ));
        }
        fn_passes.insert(f.name.as_str(), f.params.iter().map(|p| p.pass).collect());
        trace_reserved.insert(f.name.clone());
    }
    if !trace_names.contains("pruned_var") {
        return Err("pruned trace module has no `pruned_var` decoder".into());
    }

    // Emit the body of each trace decoder first so we know whether `VisitHandle` is required
    // on `Visit` (without defaulting `handle` to a silent no-op).
    let mut decoders_out = String::new();
    let mut trace_uses_handle = false;
    for f in &pt.funcs {
        let mut fe = FnEmitter::new(
            f,
            &f.name,
            Scope::TraceSubmod {
                trace_names: &trace_names,
                strings: &pt.strings,
            },
            &fn_passes,
            const_names,
            true,
            &trace_reserved,
            opts,
            features,
        )?;
        fe.emit(&mut decoders_out)
            .map_err(|e| format!("trace::{}: {e}", f.name))?;
        trace_uses_handle |= func_uses_visit_handle(f);
        decoders_out.push('\n');
    }

    let mut init_used = HashSet::new();
    let pj = fresh_param("ws_j", &trace_reserved, &mut init_used);
    let pi = fresh_param("ws_i", &trace_reserved, &mut init_used);
    let pv = fresh_param("ws_v", &trace_reserved, &mut init_used);
    let out = &mut decoders_out;
    writeln!(
        out,
        "pub fn init_pruned_var<V: Visit>({pj}: usize, {pi}: usize, {pv}: &mut V) {{\n    match ({pj}, {pi}) {{"
    )
    .unwrap();
    for ((j, i), ops) in &pt.init {
        write!(out, "        ({j}, {i}) => {{").unwrap();
        for op in ops {
            match op {
                VisitOp::Int(n) => write!(out, " {pv}.int({n}i64);").unwrap(),
                VisitOp::Bool(b) => write!(out, " {pv}.boolean({b});").unwrap(),
                VisitOp::String(s) => write!(out, " {pv}.string({});", rust_str_lit(s)).unwrap(),
                VisitOp::ModelValue(s) => {
                    write!(out, " {pv}.model_value({});", rust_str_lit(s)).unwrap()
                }
                VisitOp::Open(k) => {
                    let kind = visit_kind_ident(*k)?;
                    write!(out, " {pv}.open(Kind::{kind});").unwrap();
                }
                VisitOp::Field(s) => write!(out, " {pv}.field({});", rust_str_lit(s)).unwrap(),
                VisitOp::Close => write!(out, " {pv}.close();").unwrap(),
            }
        }
        writeln!(out, " }}").unwrap();
    }
    writeln!(out, "        _ => {{}}\n    }}\n}}").unwrap();
    Ok(PrunedDecoders {
        code: decoders_out,
        uses_handle: trace_uses_handle,
    })
}

/// The standalone `trace` module around `d`, whose `Visit` requires `handle` only where a
/// decoder calls it, so a visitor never silently drops an interned value
fn pruned_trace_module(d: &PrunedDecoders, out: &mut String) {
    writeln!(out, "pub mod trace {{").unwrap();
    writeln!(out, "    #[allow(unused_imports)]").unwrap();
    writeln!(out, "    use super::*;").unwrap();
    writeln!(
        out,
        "\n    #[derive(Clone, Copy, Debug, PartialEq, Eq)]\n    pub enum Kind {{\n        Set,\n        Seq,\n        Rec,\n        Fun,\n    }}\n"
    )
    .unwrap();
    let handle_method = if d.uses_handle {
        "        fn handle(&mut self, h: u32);\n"
    } else {
        ""
    };
    writeln!(
        out,
        "    pub trait Visit {{\n        fn int(&mut self, v: i64);\n        fn boolean(&mut self, v: bool);\n        fn string(&mut self, s: &'static str);\n        fn model_value(&mut self, name: &'static str);\n        fn open(&mut self, k: Kind);\n        fn field(&mut self, name: &'static str);\n        fn close(&mut self);\n{handle_method}    }}\n"
    )
    .unwrap();
    for line in d.code.lines() {
        if line.is_empty() {
            out.push('\n');
        } else {
            writeln!(out, "    {line}").unwrap();
        }
    }
    writeln!(out, "}}").unwrap();
}

fn visit_kind_ident(code: u32) -> R<&'static str> {
    match code {
        0 => Ok("Set"),
        1 => Ok("Seq"),
        2 => Ok("Rec"),
        3 => Ok("Fun"),
        other => Err(format!("unknown VisitOp::Open kind code {other}")),
    }
}

// ---------------------------------------------------------------------------
// Type, constant, and literal formatters
// ---------------------------------------------------------------------------

fn fmt_ty(t: &Ty) -> String {
    match t {
        Ty::Bool => "bool".into(),
        Ty::Int(i) => i.rust_name().into(),
        Ty::Array(elem, n) => format!("[{}; {n}]", fmt_ty(elem)),
        Ty::Tuple(ts) => match ts.as_slice() {
            [] => "()".into(),
            [only] => format!("({},)", fmt_ty(only)),
            many => {
                let parts: Vec<String> = many.iter().map(fmt_ty).collect();
                format!("({})", parts.join(", "))
            }
        },
        Ty::Unit => "()".into(),
    }
}

/// Formats an integer literal for use inside a `match` arm pattern (always a literal, never
/// a path like `i32::MIN`, so pattern matching never depends on path name resolution).
fn fmt_int_pat(i: Int, v: i128) -> R<String> {
    if i.wrap(v) != v {
        return Err(format!("literal {v} is out of range for {i:?}"));
    }
    let suffix = i.rust_name();
    Ok(if i == Int::U128 {
        format!("{}u128", v as u128)
    } else {
        format!("{v}{suffix}")
    })
}

/// Formats an integer literal as an expression (`is_tight` indicates whether it needs no parens
/// as a method receiver or operand; negative literals are not tight because `.` binds tighter
/// than unary `-`).
fn fmt_int_expr(i: Int, v: i128) -> R<(String, bool)> {
    if i.wrap(v) != v {
        return Err(format!("literal {v} is out of range for {i:?}"));
    }
    let suffix = i.rust_name();
    let lit = if i == Int::U128 {
        format!("{}u128", v as u128)
    } else if i.signed() && v == i.min() {
        format!("{suffix}::MIN")
    } else {
        format!("{v}{suffix}")
    };
    let tight = !lit.starts_with('-');
    Ok((lit, tight))
}

fn fmt_const_val(v: &ConstVal, t: &Ty) -> R<String> {
    Ok(match (v, t) {
        (ConstVal::Int(x), Ty::Int(i)) => fmt_int_expr(*i, *x)?.0,
        (ConstVal::Bool(b), Ty::Bool) => b.to_string(),
        (ConstVal::Array(vs), Ty::Array(elem, _)) => {
            let parts = vs
                .iter()
                .map(|x| fmt_const_val(x, elem))
                .collect::<R<Vec<_>>>()?;
            format!("[{}]", parts.join(", "))
        }
        (ConstVal::Tuple(vs), Ty::Tuple(ts)) => {
            let parts = vs
                .iter()
                .zip(ts)
                .map(|(x, ty)| fmt_const_val(x, ty))
                .collect::<R<Vec<_>>>()?;
            match parts.as_slice() {
                [] => "()".into(),
                [only] => format!("({only},)"),
                many => format!("({})", many.join(", ")),
            }
        }
        _ => return Err(format!("constant value {v:?} does not match {t:?}")),
    })
}

// ---------------------------------------------------------------------------
// Per-function analysis & emission
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum BindingKind {
    Owned,
    Ref,
    RefMut,
}

#[derive(Clone, Copy)]
enum Scope<'a> {
    TopLevel,
    LiveSubmod {
        live_names: &'a HashSet<&'a str>,
        live_mapped_names: &'a HashSet<&'a str>,
        live_const_names: &'a HashSet<&'a str>,
    },
    TraceSubmod {
        trace_names: &'a HashSet<&'a str>,
        strings: &'a [String],
    },
}

impl Scope<'_> {
    fn const_path(self, name: &str) -> String {
        match self {
            Scope::LiveSubmod {
                live_const_names,
                live_mapped_names,
                ..
            } if live_const_names.contains(name) || live_mapped_names.contains(name) => {
                format!("super::{name}")
            }
            Scope::TraceSubmod { trace_names, .. }
                if trace_names.contains(name) || name == "init_pruned_var" =>
            {
                format!("super::{name}")
            }
            _ => name.to_string(),
        }
    }

    fn func_path(self, name: &str) -> String {
        match self {
            Scope::TopLevel => name.to_string(),
            Scope::LiveSubmod {
                live_names,
                live_mapped_names,
                live_const_names,
            } => {
                if live_names.contains(name) {
                    live_fn_name(name).to_string()
                } else if live_mapped_names.contains(name) || live_const_names.contains(name) {
                    format!("super::{name}")
                } else {
                    name.to_string()
                }
            }
            Scope::TraceSubmod { trace_names, .. } => {
                if trace_names.contains(name) || name != "init_pruned_var" {
                    name.to_string()
                } else {
                    format!("super::{name}")
                }
            }
        }
    }

    fn is_trace_callee(self, name: &str) -> bool {
        matches!(self, Scope::TraceSubmod { trace_names, .. } if trace_names.contains(name))
    }

    fn is_trace(self) -> bool {
        matches!(self, Scope::TraceSubmod { .. })
    }

    fn sink_trait(self) -> &'static str {
        "Sink"
    }

    fn external_mod(self, path: &str) -> String {
        path.to_string()
    }
}

struct FnEmitter<'a> {
    f: &'a Func,
    emitted_name: &'a str,
    scope: Scope<'a>,
    fn_passes: &'a HashMap<&'a str, Vec<Pass>>,
    const_names: &'a HashSet<&'a str>,
    w_is_usize: bool,
    opts: &'a RustOptions,
    features: &'a mut EmittedFeatures,
    /// Hygienic sink parameter identifier (disambiguated against all constants/globals).
    sink_param: String,
    /// Hygienic trace visitor parameter identifier (disambiguated against all constants/globals).
    visit_param: String,
    /// Valid, unique Rust identifier per local slot.
    names: Vec<String>,
    /// All identifiers already in use in this function (locals, globals, temporaries).
    used_names: HashSet<String>,
    /// Whether each local is owned, `&T`, or `&mut T`.
    kinds: Vec<BindingKind>,
    /// Target place of each `Stmt::LetRef` local for alias-aware borrow conflict detection.
    ref_aliases: HashMap<u32, Place>,
    /// Whether each `Owned` local requires `mut`.
    needs_mut: Vec<bool>,
    out: String,
    ind: usize,
    temp_counter: u32,
    /// Whether the function takes a trace walk's sink ([`SinkProtocol::Trace`])
    trace_sink: bool,
    /// The inlining attribute written before it
    inline: Inline,
}

impl<'a> FnEmitter<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        f: &'a Func,
        emitted_name: &'a str,
        scope: Scope<'a>,
        fn_passes: &'a HashMap<&'a str, Vec<Pass>>,
        const_names: &'a HashSet<&'a str>,
        w_is_usize: bool,
        reserved_globals: &HashSet<String>,
        opts: &'a RustOptions,
        features: &'a mut EmittedFeatures,
    ) -> R<Self> {
        let n = f.locals.len();
        let mut names = Vec::with_capacity(n);
        let mut used: HashSet<String> = HashSet::new();
        for g in reserved_globals {
            used.insert(g.clone());
        }
        let alloc_unique = |base: &str, used: &mut HashSet<String>| -> String {
            if used.insert(base.to_string()) {
                base.to_string()
            } else {
                let sep = if base.ends_with('_') { "" } else { "_" };
                let mut k: u64 = 1;
                loop {
                    let cand = format!("{base}{sep}{k}");
                    if used.insert(cand.clone()) {
                        return cand;
                    }
                    k += 1;
                }
            }
        };
        let sink_param = alloc_unique(SINK_PARAM, &mut used);
        let visit_param = alloc_unique(VISIT_PARAM, &mut used);
        for decl in &f.locals {
            let base = sanitize_ident(&decl.name);
            names.push(alloc_unique(&base, &mut used));
        }

        let mut kinds = vec![BindingKind::Owned; n];
        for p in &f.params {
            let idx = p.local.0 as usize;
            if idx >= n {
                return Err(format!("parameter local {} out of range", p.local.0));
            }
            kinds[idx] = match p.pass {
                Pass::Value => BindingKind::Owned,
                Pass::Ref => BindingKind::Ref,
                Pass::RefMut => BindingKind::RefMut,
            };
        }
        let mut ref_aliases = HashMap::new();
        collect_let_ref_kinds(&f.body, &mut kinds, &mut ref_aliases)?;

        let mut needs_mut = vec![false; n];
        collect_mutability(&f.body, fn_passes, &mut needs_mut);
        for (idx, kind) in kinds.iter().enumerate() {
            if *kind != BindingKind::Owned {
                needs_mut[idx] = false;
            }
        }

        Ok(Self {
            f,
            emitted_name,
            scope,
            fn_passes,
            const_names,
            w_is_usize,
            opts,
            features,
            sink_param,
            visit_param,
            names,
            used_names: used,
            kinds,
            ref_aliases,
            needs_mut,
            out: String::new(),
            ind: 1,
            temp_counter: 0,
            trace_sink: false,
            inline: Inline::Free,
        })
    }

    fn fresh_temp(&mut self, prefix: &str) -> R<String> {
        loop {
            let id = self.temp_counter;
            self.temp_counter = self
                .temp_counter
                .checked_add(1)
                .ok_or("temporary counter overflow")?;
            let cand = format!("{prefix}{id}");
            if self.used_names.insert(cand.clone()) {
                return Ok(cand);
            }
        }
    }

    fn emit(&mut self, dst: &mut String) -> R<()> {
        let mut params = Vec::new();
        for p in &self.f.params {
            let idx = p.local.0 as usize;
            let name = &self.names[idx];
            let ty = fmt_ty(&self.f.locals[idx].ty);
            let decl = match p.pass {
                Pass::Value => {
                    let m = if self.needs_mut[idx] { "mut " } else { "" };
                    format!("{m}{name}: {ty}")
                }
                Pass::Ref => format!("{name}: &{ty}"),
                Pass::RefMut => format!("{name}: &mut {ty}"),
            };
            params.push(decl);
        }
        let mut generic_params = Vec::new();
        if self.f.sink {
            params.push(format!("{}: &mut S", self.sink_param));
            let bound = if self.trace_sink {
                "TraceSink"
            } else {
                self.scope.sink_trait()
            };
            generic_params.push(format!("S: {bound}"));
        }
        if self.scope.is_trace() {
            params.push(format!("{}: &mut V", self.visit_param));
            generic_params.push("V: Visit".into());
        }
        let generics = if generic_params.is_empty() {
            String::new()
        } else {
            format!("<{}>", generic_params.join(", "))
        };
        let ret = if self.f.ret.is_unit() {
            String::new()
        } else {
            format!(" -> {}", fmt_ty(&self.f.ret))
        };
        self.block(&self.f.body)?;
        if self.emitted_name.bytes().any(|b| b.is_ascii_uppercase())
            || self.emitted_name.contains("__")
        {
            writeln!(dst, "#[allow(non_snake_case)]").unwrap();
        }
        dst.push_str(self.inline.attr());
        writeln!(
            dst,
            "pub fn {}{generics}({}){ret} {{\n{}}}",
            self.emitted_name,
            params.join(", "),
            self.out
        )
        .unwrap();
        Ok(())
    }

    fn local_name(&self, l: Local) -> R<&str> {
        self.names
            .get(l.0 as usize)
            .map(String::as_str)
            .ok_or_else(|| format!("unknown local {}", l.0))
    }

    fn local_kind(&self, l: Local) -> R<BindingKind> {
        self.kinds
            .get(l.0 as usize)
            .copied()
            .ok_or_else(|| format!("unknown local {}", l.0))
    }

    fn local_ty(&self, l: Local) -> R<&'a Ty> {
        self.f
            .locals
            .get(l.0 as usize)
            .map(|d| &d.ty)
            .ok_or_else(|| format!("unknown local {}", l.0))
    }

    fn line(&mut self, s: &str) {
        for _ in 0..self.ind {
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn nested(&mut self, open: &str, b: &Block, close: &str) -> R<()> {
        self.line(open);
        self.ind += 1;
        self.block(b)?;
        self.ind -= 1;
        self.line(close);
        Ok(())
    }

    fn block(&mut self, b: &Block) -> R<()> {
        for s in reachable_stmts(b) {
            self.stmt(s)?;
        }
        Ok(())
    }

    fn stmt(&mut self, s: &Stmt) -> R<()> {
        match s {
            Stmt::Let { local, init } => {
                let idx = local.0 as usize;
                let name = self.local_name(*local)?.to_string();
                let ty = fmt_ty(self.local_ty(*local)?);
                let m = if self.needs_mut[idx] { "mut " } else { "" };
                let val = self.expr(init)?;
                self.line(&format!("let {m}{name}: {ty} = {val};"));
            }
            Stmt::LetRef {
                local,
                place,
                mutable,
            } => {
                let name = self.local_name(*local)?.to_string();
                let ty = fmt_ty(self.local_ty(*local)?);
                let rhs = self.place_ref(place, *mutable)?;
                let q = if *mutable { "&mut " } else { "&" };
                self.line(&format!("let {name}: {q}{ty} = {rhs};"));
            }
            Stmt::Assign { place, value } => {
                let lhs = self.place_lhs(place)?;
                let rhs = self.expr(value)?;
                self.line(&format!("{lhs} = {rhs};"));
            }
            Stmt::Expr(e) => {
                let code = self.expr(e)?;
                let is_path_or_lit = matches!(
                    e.kind,
                    ExprKind::Local(_) | ExprKind::Const(_) | ExprKind::Int(_) | ExprKind::Bool(_)
                );
                if e.ty.is_unit() && !is_path_or_lit {
                    self.line(&format!("{code};"));
                } else {
                    // `let _ = ...;` avoids `unused_must_use` and `path_statements` warnings
                    // while still evaluating side effects and panics.
                    self.line(&format!("let _ = {code};"));
                }
            }
            Stmt::If { cond, then, els } => {
                let c = self.expr(cond)?;
                match els {
                    None => self.nested(&format!("if {c} {{"), then, "}")?,
                    Some(els) => {
                        self.nested(&format!("if {c} {{"), then, "} else {")?;
                        self.ind += 1;
                        self.block(els)?;
                        self.ind -= 1;
                        self.line("}");
                    }
                }
            }
            Stmt::While { cond, body } => {
                let c = self.expr(cond)?;
                self.nested(&format!("while {c} {{"), body, "}")?;
            }
            Stmt::Loop { body } => self.nested("loop {", body, "}")?,
            Stmt::Break => self.line("break;"),
            Stmt::Continue => self.line("continue;"),
            Stmt::Return(v) => match v {
                Some(e) if !self.f.ret.is_unit() => {
                    let val = self.expr(e)?;
                    self.line(&format!("return {val};"));
                }
                Some(e) => {
                    let val = self.expr(e)?;
                    self.line(&format!("let _ = {val};"));
                    self.line("return;");
                }
                None => self.line("return;"),
            },
            Stmt::Labeled { label, body } => {
                // When a labeled block wraps a single `Switch` whose only exits to `label`
                // are trailing unit exits at the end of each arm (the shape `unit_switch`
                // produces), emit a plain Rust `match` directly so it stays idiomatic and
                // round-trips cleanly without nested synthetic labels.
                if let [Stmt::Switch { scrutinee, arms }] = body.stmts.as_slice()
                    && arms.iter().all(|a| {
                        let tail = match a.body.stmts.last() {
                            Some(Stmt::Exit {
                                label: l,
                                value: None,
                            }) if l == label => &a.body.stmts[..a.body.stmts.len() - 1],
                            _ => a.body.stmts.as_slice(),
                        };
                        !tail.iter().any(|s| label_used_in_stmt(*label, s))
                    })
                {
                    let stripped: Vec<Arm> = arms
                        .iter()
                        .map(|a| {
                            let stmts = match a.body.stmts.last() {
                                Some(Stmt::Exit {
                                    label: l,
                                    value: None,
                                }) if l == label => a.body.stmts[..a.body.stmts.len() - 1].to_vec(),
                                _ => a.body.stmts.clone(),
                            };
                            Arm {
                                cases: a.cases.clone(),
                                default: a.default,
                                body: Block { stmts },
                            }
                        })
                        .collect();
                    return self.switch(scrutinee, &stripped);
                }
                let open = if label_used_in_block(*label, body) {
                    format!("'l{}: {{", label.0)
                } else {
                    "{".into()
                };
                self.nested(&open, body, "}")?;
            }
            Stmt::Exit { label, value } => match value {
                Some(e) => {
                    let val = self.expr(e)?;
                    // Wrap block-starting expressions in parens to avoid rustc's
                    // `break_with_label_and_loop` lint (`break 'l { ... }`).
                    if val.starts_with('{') || val.starts_with('\'') {
                        self.line(&format!("break 'l{} ({val});", label.0));
                    } else {
                        self.line(&format!("break 'l{} {val};", label.0));
                    }
                }
                None => self.line(&format!("break 'l{};", label.0)),
            },
            Stmt::Block(b) => self.nested("{", b, "}")?,
            Stmt::Switch { scrutinee, arms } => self.switch(scrutinee, arms)?,
        }
        Ok(())
    }

    fn switch(&mut self, scrutinee: &Expr, arms: &[Arm]) -> R<()> {
        let it = scrutinee.ty.int().ok_or("switch on a non-integer")?;
        if arms.iter().filter(|a| a.default).count() > 1 {
            return Err("switch has more than one default arm".into());
        }
        let mut seen = HashSet::new();
        for c in arms.iter().flat_map(|a| &a.cases) {
            if !seen.insert(*c) {
                return Err(format!("duplicate switch case {c}"));
            }
        }
        let sc = self.expr(scrutinee)?;
        self.line(&format!("match {sc} {{"));
        self.ind += 1;
        // Specific case arms always precede the default arm, matching `interp` and `c`.
        for arm in arms.iter().filter(|a| !a.default) {
            if arm.cases.is_empty() {
                continue;
            }
            let pats = arm
                .cases
                .iter()
                .map(|&v| fmt_int_pat(it, v))
                .collect::<R<Vec<_>>>()?;
            self.nested(&format!("{} => {{", pats.join(" | ")), &arm.body, "}")?;
        }
        if let Some(def) = arms.iter().find(|a| a.default) {
            self.nested("_ => {", &def.body, "}")?;
        } else {
            self.line("_ => unreachable!(),");
        }
        self.ind -= 1;
        self.line("}");
        Ok(())
    }

    /// Formats `p` as a value/place target for LHS assignment (`*r = v;` or `r[i] = v;`).
    fn place_lhs(&mut self, p: &Place) -> R<String> {
        match p {
            Place::Local(l) => {
                let name = self.local_name(*l)?;
                Ok(match self.local_kind(*l)? {
                    BindingKind::Owned => name.to_string(),
                    BindingKind::Ref | BindingKind::RefMut => format!("*{name}"),
                })
            }
            Place::Index(base, idx) => {
                let b = self.place_base(base)?;
                let i = self.expr_atom(idx)?;
                Ok(format!("{b}[{i} as usize]"))
            }
            Place::Field(base, j) => {
                let b = self.place_field_base(base)?;
                Ok(format!("{b}.{j}"))
            }
        }
    }

    /// Formats `p` as the base of an index projection (Rust auto-derefs `&`/`&mut` locals).
    fn place_base(&mut self, p: &Place) -> R<String> {
        match p {
            Place::Local(l) => Ok(self.local_name(*l)?.to_string()),
            Place::Index(base, idx) => {
                let b = self.place_base(base)?;
                let i = self.expr_atom(idx)?;
                Ok(format!("{b}[{i} as usize]"))
            }
            Place::Field(base, j) => {
                let b = self.place_field_base(base)?;
                Ok(format!("{b}.{j}"))
            }
        }
    }

    /// Formats `p` as the base of a `.j` tuple field projection, parenthesizing a nested field
    /// projection so Rust never lexes `.0.1` as a float literal.
    fn place_field_base(&mut self, p: &Place) -> R<String> {
        match p {
            Place::Field(..) => Ok(format!("({})", self.place_base(p)?)),
            _ => self.place_base(p),
        }
    }

    /// Formats `&p` or `&mut p` cleanly, reborrowing `&mut *r` / `&*r` for reference locals.
    fn place_ref(&mut self, p: &Place, mutable: bool) -> R<String> {
        let prefix = if mutable { "&mut " } else { "&" };
        match p {
            Place::Local(l) => {
                let name = self.local_name(*l)?;
                Ok(match (self.local_kind(*l)?, mutable) {
                    (BindingKind::Owned, _) => format!("{prefix}{name}"),
                    (BindingKind::Ref, false) => name.to_string(),
                    (BindingKind::RefMut, false) => format!("&*{name}"),
                    (BindingKind::RefMut, true) => format!("&mut *{name}"),
                    (BindingKind::Ref, true) => {
                        return Err(format!("cannot mutably borrow shared reference `{name}`"));
                    }
                })
            }
            Place::Index(..) | Place::Field(..) => {
                let target = self.place_lhs(p)?;
                Ok(format!("{prefix}{target}"))
            }
        }
    }

    /// Formats `e` as an expression, adding parentheses only when `e` is not postfix-tight.
    fn expr_atom(&mut self, e: &Expr) -> R<String> {
        let (code, tight) = self.expr_inner(e)?;
        if tight {
            Ok(code)
        } else {
            Ok(format!("({code})"))
        }
    }

    /// Formats `e` at top level (no redundant outer parentheses).
    fn expr(&mut self, e: &Expr) -> R<String> {
        Ok(self.expr_inner(e)?.0)
    }

    /// Formats `e` returning `(code, is_tight)` where `is_tight` is true iff `code` can be used
    /// directly as a method receiver, cast operand, or index base without outer parentheses.
    fn expr_inner(&mut self, e: &Expr) -> R<(String, bool)> {
        Ok(match &e.kind {
            ExprKind::Int(v) => {
                let i = e.ty.int().ok_or("integer literal without integer type")?;
                fmt_int_expr(i, *v)?
            }
            ExprKind::Bool(b) => (b.to_string(), true),
            ExprKind::Local(l) => {
                let name = self.local_name(*l)?;
                match self.local_kind(*l)? {
                    BindingKind::Owned => (name.to_string(), true),
                    BindingKind::Ref | BindingKind::RefMut => (format!("*{name}"), false),
                }
            }
            ExprKind::Const(n) => {
                if !self.const_names.contains(n.as_str()) {
                    return Err(format!("unknown constant `{n}`"));
                }
                let path = self.scope.const_path(n);
                if n == "W" && self.w_is_usize {
                    (format!("{path} as u64"), false)
                } else {
                    (path, true)
                }
            }
            ExprKind::Unary(op, x) => {
                let code = match op {
                    UnOp::Not => {
                        if e.ty != Ty::Bool {
                            return Err(format!("UnOp::Not on non-bool {:?}", e.ty));
                        }
                        let c = self.expr_atom(x)?;
                        format!("!{c}")
                    }
                    UnOp::BitNot => {
                        if e.ty.int().is_none() {
                            return Err(format!("UnOp::BitNot on non-integer {:?}", e.ty));
                        }
                        let c = self.expr_atom(x)?;
                        format!("!{c}")
                    }
                    UnOp::Neg => {
                        if e.ty.int().is_none() {
                            return Err(format!("UnOp::Neg on non-integer {:?}", e.ty));
                        }
                        let c = self.expr_atom(x)?;
                        return Ok((format!("{c}.wrapping_neg()"), true));
                    }
                };
                (code, false)
            }
            ExprKind::Binary(op, l, r) => self.binary(*op, l, r, e)?,
            ExprKind::Intrinsic(k, args) => (self.intrinsic(*k, args)?, true),
            ExprKind::Cast(x) => {
                if x.ty == e.ty {
                    self.expr_inner(x)?
                } else {
                    let to = e.ty.int().ok_or("cast to non-integer type")?;
                    let c = self.expr_atom(x)?;
                    (format!("{c} as {}", to.rust_name()), false)
                }
            }
            ExprKind::Index(a, i) => {
                let base = match &a.kind {
                    // Rust auto-derefs `&[T; N]` / `&mut [T; N]` on indexing without copying.
                    ExprKind::Local(l) => self.local_name(*l)?.to_string(),
                    _ => self.expr_atom(a)?,
                };
                let idx = self.expr_atom(i)?;
                (format!("{base}[{idx} as usize]"), true)
            }
            ExprKind::Field(base, j) => {
                let b = match &base.kind {
                    ExprKind::Local(l) => self.local_name(*l)?.to_string(),
                    // Nested tuple field access `(t.0).1` must be parenthesized so Rust does
                    // not lex `.0.1` as a floating-point literal.
                    ExprKind::Field(..) => format!("({})", self.expr(base)?),
                    _ => self.expr_atom(base)?,
                };
                (format!("{b}.{j}"), true)
            }
            ExprKind::Call { func, args, sink } => {
                let Some(passes) = self.fn_passes.get(func.as_str()) else {
                    return Err(format!("call of unknown function `{func}`"));
                };
                if args.len() != passes.len() {
                    return Err(format!(
                        "{func}: expected {} argument(s), found {}",
                        passes.len(),
                        args.len()
                    ));
                }
                // Reject overlapping borrows across call arguments that Rust's borrow checker
                // refuses (e.g. `f(&mut a[0], &mut a[1])`, `f(&a[0], &mut a[1])`, or
                // `f(&mut x, &{ x })` where an earlier `&mut` borrow is still live while a later
                // argument reads or borrows `x`), while permitting disjoint tuple fields
                // (`f(&mut t.0, &mut t.1)` and `f(&mut a[i].0, &mut a[j].1)`).
                if let Err((_, detail)) =
                    check_call_arg_borrows(args, passes, self.fn_passes, &self.ref_aliases)
                {
                    return Err(format!("{func}: {detail}"));
                }
                let mut rendered = Vec::with_capacity(args.len() + usize::from(*sink));
                for (k, (arg, &pass)) in args.iter().zip(passes).enumerate() {
                    rendered.push(match (arg, pass) {
                        (Arg::Value(x), Pass::Value) => self.expr(x)?,
                        (Arg::Value(x), Pass::Ref) => {
                            // Evaluate a snapshot copy into a temporary so passing an `Arg::Value`
                            // by `&T` never borrows the original local across later arguments.
                            let c = self.expr(x)?;
                            format!("&{{ {c} }}")
                        }
                        (Arg::Value(_), Pass::RefMut) => {
                            return Err(format!("{func}: value passed to &mut parameter {k}"));
                        }
                        (Arg::Place(p), Pass::Value) => self.place_lhs(p)?,
                        (Arg::Place(p), Pass::Ref) => self.place_ref(p, false)?,
                        (Arg::Place(p), Pass::RefMut) => self.place_ref(p, true)?,
                    });
                }
                if *sink {
                    if !self.f.sink {
                        return Err(format!("{func}: sink call from function without sink"));
                    }
                    rendered.push(self.sink_param.clone());
                }
                if self.scope.is_trace_callee(func) {
                    rendered.push(self.visit_param.clone());
                }
                let path = self.scope.func_path(func);
                (format!("{path}({})", rendered.join(", ")), true)
            }
            ExprKind::Sink(call) => {
                if !self.f.sink {
                    return Err("sink call from function without sink".into());
                }
                let sp = self.sink_param.clone();
                let code = match call {
                    SinkCall::Generated => format!("{sp}.generated()"),
                    SinkCall::Overflow => format!("{sp}.overflow()"),
                    // an associated const, so a sink without the checks compiles them out
                    SinkCall::ChecksPruned => "S::PRUNED".to_string(),
                    SinkCall::Emit(x) => {
                        let c = self.expr(x)?;
                        if expr_may_have_effects(x) {
                            let t = self.fresh_temp("emit")?;
                            let ty = fmt_ty(&x.ty);
                            format!("{{ let {t}: {ty} = {c}; {sp}.emit(&{t}); }}")
                        } else {
                            format!("{sp}.emit(&{{ {c} }})")
                        }
                    }
                    // the module guards the whole check on `SinkCall::ChecksPruned`, so
                    // this call reports what that check found
                    SinkCall::Pruned(x) => {
                        let c = self.expr(x)?;
                        if expr_may_have_effects(x) {
                            let t = self.fresh_temp("pruned")?;
                            format!("{{ let {t}: u32 = {c}; {sp}.pruned({t}); }}")
                        } else {
                            format!("{sp}.pruned({c})")
                        }
                    }
                    // each operand into a temporary first, in the event's order; arrays go to
                    // the sink by reference
                    SinkCall::Trace(ev) => {
                        let mut lets = String::new();
                        let mut args = Vec::new();
                        for x in ev.operands() {
                            let c = self.expr(x)?;
                            let t = self.fresh_temp("ev")?;
                            write!(lets, "let {t}: {} = {c}; ", fmt_ty(&x.ty)).unwrap();
                            args.push(if x.ty.array().is_some() {
                                format!("&{t}")
                            } else {
                                t
                            });
                        }
                        format!("{{ {lets}{sp}.{}({}) }}", ev.name(), args.join(", "))
                    }
                };
                (code, true)
            }
            ExprKind::Host(f, args) => {
                if f.is_visit() {
                    self.features.visit_fns.insert(*f);
                    if let Scope::TraceSubmod { strings, .. } = self.scope {
                        (self.emit_trace_visit(*f, args, strings)?, true)
                    } else {
                        let Some(vm) = &self.opts.visit_module else {
                            return Err(format!(
                                "visitor call {} has no visit_module configured",
                                f.name()
                            ));
                        };
                        let rendered = args.iter().map(|x| self.expr(x)).collect::<R<Vec<_>>>()?;
                        let path = self.scope.external_mod(vm);
                        (
                            format!("{path}::{}({})", f.name(), rendered.join(", ")),
                            true,
                        )
                    }
                } else {
                    self.features.host_fns.insert(*f);
                    let rendered = args.iter().map(|x| self.expr(x)).collect::<R<Vec<_>>>()?;
                    let path = self.scope.external_mod(&self.opts.host_module);
                    (
                        format!("{path}::{}({})", f.name(), rendered.join(", ")),
                        true,
                    )
                }
            }
            ExprKind::Arena(f, args) => {
                self.features.arena_fns.insert(*f);
                let rendered = args.iter().map(|x| self.expr(x)).collect::<R<Vec<_>>>()?;
                let path = self.scope.external_mod(&self.opts.arena_module);
                (
                    format!("{path}::{}({})", f.name(), rendered.join(", ")),
                    true,
                )
            }
            ExprKind::Select(c, a, b) => {
                let cc = self.expr(c)?;
                let ac = self.expr(a)?;
                let bc = self.expr(b)?;
                (format!("if {cc} {{ {ac} }} else {{ {bc} }}"), false)
            }
            ExprKind::Array(parts) => {
                if parts.is_empty() {
                    let ty = fmt_ty(&e.ty);
                    let tmp = self.fresh_temp("ws_empty")?;
                    // Bind with explicit type so empty array literals never fail type inference.
                    (format!("{{ let {tmp}: {ty} = []; {tmp} }}"), true)
                } else {
                    let cs = parts.iter().map(|x| self.expr(x)).collect::<R<Vec<_>>>()?;
                    (format!("[{}]", cs.join(", ")), true)
                }
            }
            ExprKind::Fill(v) => {
                let (_, n) = e.ty.array().ok_or("array fill of non-array type")?;
                let vc = self.expr(v)?;
                (format!("[{vc}; {n}]"), true)
            }
            ExprKind::Tuple(parts) => {
                let cs = parts.iter().map(|x| self.expr(x)).collect::<R<Vec<_>>>()?;
                let code = match cs.as_slice() {
                    [] => "()".into(),
                    [only] => format!("({only},)"),
                    many => format!("({})", many.join(", ")),
                };
                (code, true)
            }
            ExprKind::Block { label, body } => {
                let saved = std::mem::take(&mut self.out);
                let saved_ind = self.ind;
                self.ind = saved_ind + 1;
                let res = self.block(body);
                self.ind = saved_ind;
                let inner = std::mem::replace(&mut self.out, saved);
                res?;
                let pad = "    ".repeat(saved_ind);
                let prefix = if label_used_in_block(*label, body) {
                    format!("'l{}: ", label.0)
                } else {
                    String::new()
                };
                (format!("{prefix}{{\n{inner}{pad}}}"), false)
            }
        })
    }

    fn binary(&mut self, op: BinOp, l: &Expr, r: &Expr, _e: &Expr) -> R<(String, bool)> {
        // Rust std implements PartialEq/PartialOrd for tuples only up to arity 12.
        if op.is_cmp() && has_wide_tuple(&l.ty) {
            return self.wide_tuple_cmp(op, l, r);
        }
        match op {
            BinOp::Add => {
                let lc = self.expr_atom(l)?;
                let rc = self.expr(r)?;
                Ok((format!("{lc}.wrapping_add({rc})"), true))
            }
            BinOp::Sub => {
                let lc = self.expr_atom(l)?;
                let rc = self.expr(r)?;
                Ok((format!("{lc}.wrapping_sub({rc})"), true))
            }
            BinOp::Mul => {
                let lc = self.expr_atom(l)?;
                let rc = self.expr(r)?;
                Ok((format!("{lc}.wrapping_mul({rc})"), true))
            }
            BinOp::Shl => {
                let lc = self.expr_atom(l)?;
                let rc = self.shift_amount_u32(r)?;
                Ok((format!("{lc}.wrapping_shl({rc})"), true))
            }
            BinOp::Shr => {
                let lc = self.expr_atom(l)?;
                let rc = self.shift_amount_u32(r)?;
                Ok((format!("{lc}.wrapping_shr({rc})"), true))
            }
            BinOp::Div
            | BinOp::Rem
            | BinOp::BitAnd
            | BinOp::BitOr
            | BinOp::BitXor
            | BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
            | BinOp::And
            | BinOp::Or => {
                let sym = match op {
                    BinOp::Div => "/",
                    BinOp::Rem => "%",
                    BinOp::BitAnd => "&",
                    BinOp::BitOr => "|",
                    BinOp::BitXor => "^",
                    BinOp::Eq => "==",
                    BinOp::Ne => "!=",
                    BinOp::Lt => "<",
                    BinOp::Le => "<=",
                    BinOp::Gt => ">",
                    BinOp::Ge => ">=",
                    BinOp::And => "&&",
                    BinOp::Or => "||",
                    _ => unreachable!("handled above"),
                };
                // Rust lowers aggregate `==`/`!=`/`<`/etc. to `PartialEq`/`PartialOrd` taking
                // `&lhs`, which holds a shared borrow of `lhs` while evaluating `rhs`. When `rhs`
                // can mutate locals (via a block or call), bind `lhs` by value first so we match
                // LIR's value-snapshot semantics without triggering E0506.
                if op.is_cmp() && !l.ty.is_scalar() && expr_may_have_effects(r) {
                    let tl = self.fresh_temp("cmp_l")?;
                    let tr = self.fresh_temp("cmp_r")?;
                    let ty = fmt_ty(&l.ty);
                    let l_raw = self.expr(l)?;
                    let r_raw = self.expr(r)?;
                    return Ok((
                        format!(
                            "{{ let {tl}: {ty} = {l_raw}; let {tr}: {ty} = {r_raw}; {tl} {sym} {tr} }}"
                        ),
                        true,
                    ));
                }
                let lc = self.expr_atom(l)?;
                let rc = self.expr_atom(r)?;
                Ok((format!("{lc} {sym} {rc}"), false))
            }
        }
    }

    fn shift_amount_u32(&mut self, r: &Expr) -> R<String> {
        if r.ty == Ty::Int(Int::U32) {
            self.expr(r)
        } else {
            let rc = self.expr_atom(r)?;
            Ok(format!("{rc} as u32"))
        }
    }

    fn emit_trace_visit(&mut self, f: HostFn, args: &[Expr], strings: &[String]) -> R<String> {
        let str_arg = |arg: Option<&Expr>| -> R<String> {
            let Some(Expr {
                kind: ExprKind::Int(idx),
                ..
            }) = arg
            else {
                return Err(format!("{}: expected string index literal", f.name()));
            };
            let i = usize::try_from(*idx)
                .map_err(|_| format!("{}: invalid string index {idx}", f.name()))?;
            let s = strings
                .get(i)
                .ok_or_else(|| format!("{}: string index {i} out of range", f.name()))?;
            Ok(rust_str_lit(s))
        };
        let vp = self.visit_param.clone();
        match (f, args) {
            (HostFn::VisitInt, [x]) => Ok(format!("{vp}.int({})", self.expr(x)?)),
            (HostFn::VisitBool, [x]) => Ok(format!("{vp}.boolean({})", self.expr(x)?)),
            // the decoder reserves this index for a slot that did not rebuild a pruned state
            (HostFn::VisitString, [x])
                if x.kind == ExprKind::Int(crate::build::INVALID_VISIT.into()) =>
            {
                Ok("panic!(\"invalid pruned state reconstruction\")".into())
            }
            (HostFn::VisitString, [x]) => Ok(format!("{vp}.string({})", str_arg(Some(x))?)),
            (HostFn::VisitModelValue, [x]) => {
                Ok(format!("{vp}.model_value({})", str_arg(Some(x))?))
            }
            (HostFn::VisitField, [x]) => Ok(format!("{vp}.field({})", str_arg(Some(x))?)),
            (
                HostFn::VisitOpen,
                [
                    Expr {
                        kind: ExprKind::Int(code),
                        ..
                    },
                ],
            ) => {
                let code = u32::try_from(*code)
                    .map_err(|_| format!("visit_open: invalid kind code {code}"))?;
                Ok(format!("{vp}.open(Kind::{})", visit_kind_ident(code)?))
            }
            (HostFn::VisitClose, []) => Ok(format!("{vp}.close()")),
            (HostFn::VisitHandle, [x]) => Ok(format!("{vp}.handle({})", self.expr(x)?)),
            _ => Err(format!("malformed trace visitor call {}", f.name())),
        }
    }

    fn wide_tuple_cmp(&mut self, op: BinOp, l: &Expr, r: &Expr) -> R<(String, bool)> {
        let lc = self.expr(l)?;
        let rc = self.expr(r)?;
        let la = self.fresh_temp("ws_ca")?;
        let lb = self.fresh_temp("ws_cb")?;
        let cmp = self.emit_lex_cmp(&l.ty, &la, &lb, op)?;
        // Evaluate both operands in a tuple before binding `la`/`lb` so neither binding can
        // shadow a local referenced by the other operand.
        Ok((
            format!("{{ let ({la}, {lb}) = ({lc}, {rc}); {cmp} }}"),
            true,
        ))
    }

    /// Generates a lexicographic comparison expression over two bound identifiers `a` and `b`
    /// whose type contains a tuple wider than Rust std's 12-tuple trait limit.
    fn emit_lex_cmp(&mut self, ty: &Ty, a: &str, b: &str, op: BinOp) -> R<String> {
        if !has_wide_tuple(ty) {
            let sym = match op {
                BinOp::Eq => "==",
                BinOp::Ne => "!=",
                BinOp::Lt => "<",
                BinOp::Le => "<=",
                BinOp::Gt => ">",
                BinOp::Ge => ">=",
                _ => unreachable!("not a comparison"),
            };
            return Ok(format!("{a} {sym} {b}"));
        }
        match ty {
            Ty::Tuple(ts) => match op {
                BinOp::Eq => {
                    let mut checks = Vec::with_capacity(ts.len());
                    for (i, t) in ts.iter().enumerate() {
                        let c =
                            self.emit_lex_cmp(t, &field_proj(a, i), &field_proj(b, i), BinOp::Eq)?;
                        checks.push(format!("({c})"));
                    }
                    if checks.is_empty() {
                        Ok("true".into())
                    } else {
                        Ok(checks.join(" && "))
                    }
                }
                BinOp::Ne => Ok(format!("!({})", self.emit_lex_cmp(ty, a, b, BinOp::Eq)?)),
                BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                    let strict = if matches!(op, BinOp::Lt | BinOp::Le) {
                        BinOp::Lt
                    } else {
                        BinOp::Gt
                    };
                    let mut acc = matches!(op, BinOp::Le | BinOp::Ge).to_string();
                    for (i, t) in ts.iter().enumerate().rev() {
                        let ai = field_proj(a, i);
                        let bi = field_proj(b, i);
                        let eq = self.emit_lex_cmp(t, &ai, &bi, BinOp::Eq)?;
                        let st = self.emit_lex_cmp(t, &ai, &bi, strict)?;
                        acc = format!("if {eq} {{ {acc} }} else {{ {st} }}");
                    }
                    Ok(acc)
                }
                _ => unreachable!("not a comparison"),
            },
            Ty::Array(elem, n) => {
                // Every nested array level gets its own fresh loop index and block label so
                // nested arrays over wide tuples (`[[T; M]; N]`) never shadow outer indices.
                let idx_var = self.fresh_temp("ws_i")?;
                let lbl = self.fresh_temp("ws_arr")?;
                let end_val = match op {
                    BinOp::Eq | BinOp::Le | BinOp::Ge => "true",
                    BinOp::Ne | BinOp::Lt | BinOp::Gt => "false",
                    _ => unreachable!("not a comparison"),
                };
                let elem_a = format!("{a}[{idx_var}]");
                let elem_b = format!("{b}[{idx_var}]");
                let ne_val = match op {
                    BinOp::Eq => "false".into(),
                    BinOp::Ne => "true".into(),
                    BinOp::Lt | BinOp::Le => {
                        self.emit_lex_cmp(elem, &elem_a, &elem_b, BinOp::Lt)?
                    }
                    BinOp::Gt | BinOp::Ge => {
                        self.emit_lex_cmp(elem, &elem_a, &elem_b, BinOp::Gt)?
                    }
                    _ => unreachable!("not a comparison"),
                };
                let eq = self.emit_lex_cmp(elem, &elem_a, &elem_b, BinOp::Eq)?;
                let brk_val = if ne_val.starts_with('{') {
                    format!("({ne_val})")
                } else {
                    ne_val
                };
                Ok(format!(
                    "{{ let mut {idx_var}: usize = 0; '{lbl}: {{ while {idx_var} < {n} {{ if !({eq}) {{ break '{lbl} {brk_val}; }} {idx_var} += 1; }} {end_val} }} }}"
                ))
            }
            _ => unreachable!("has_wide_tuple was true"),
        }
    }

    fn intrinsic(&mut self, k: Intrinsic, args: &[Expr]) -> R<String> {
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
        let recv = self.expr_atom(&args[0])?;
        Ok(match k {
            Intrinsic::WrappingShl => format!("{recv}.wrapping_shl({})", self.expr(&args[1])?),
            Intrinsic::WrappingShr => format!("{recv}.wrapping_shr({})", self.expr(&args[1])?),
            Intrinsic::DivEuclid => format!("{recv}.div_euclid({})", self.expr(&args[1])?),
            Intrinsic::RemEuclid => format!("{recv}.rem_euclid({})", self.expr(&args[1])?),
            Intrinsic::Min => format!("{recv}.min({})", self.expr(&args[1])?),
            Intrinsic::Max => format!("{recv}.max({})", self.expr(&args[1])?),
            Intrinsic::Abs => format!("{recv}.wrapping_abs()"),
            Intrinsic::CountOnes => format!("{recv}.count_ones()"),
            Intrinsic::TrailingZeros => format!("{recv}.trailing_zeros()"),
            Intrinsic::LeadingZeros => format!("{recv}.leading_zeros()"),
            Intrinsic::ReverseBits => format!("{recv}.reverse_bits()"),
        })
    }
}

fn has_wide_tuple(ty: &Ty) -> bool {
    match ty {
        Ty::Tuple(ts) => ts.len() > 12 || ts.iter().any(has_wide_tuple),
        Ty::Array(e, _) => has_wide_tuple(e),
        Ty::Bool | Ty::Int(_) | Ty::Unit => false,
    }
}

fn field_proj(base: &str, idx: usize) -> String {
    if base.contains('.') {
        format!("({base}).{idx}")
    } else {
        format!("{base}.{idx}")
    }
}

/// Checks that call arguments obey Rust's non-aliasing borrow rules (rejecting overlapping
/// `&mut`/`&` or `&mut`/`&mut` borrows across arguments and reads/mut-borrows of earlier
/// borrowed places while evaluating later arguments). Shared by both `build` and `rust_emit`.
pub(crate) fn check_call_arg_borrows(
    args: &[Arg],
    passes: &[Pass],
    fn_passes: &HashMap<&str, Vec<Pass>>,
    ref_aliases: &HashMap<u32, Place>,
) -> Result<(), (usize, &'static str)> {
    let mut active_borrows: Vec<(&Place, bool)> = Vec::new();
    for (idx, (arg, &pass)) in args.iter().zip(passes).enumerate() {
        match (arg, pass) {
            (Arg::Place(p), Pass::Ref | Pass::RefMut) => {
                let is_mut = pass == Pass::RefMut;
                for &(prev, prev_mut) in &active_borrows {
                    if (is_mut || prev_mut) && places_conflict_in_rust(prev, p, ref_aliases) {
                        return Err((
                            idx,
                            "overlapping borrows across call arguments violate non-aliasing rules",
                        ));
                    }
                    if prev_mut && place_indices_conflict(p, prev, ref_aliases) {
                        return Err((
                            idx,
                            "reading a mutably borrowed place inside a later argument index",
                        ));
                    }
                    if !prev_mut && place_indices_mutably_borrow(p, prev, fn_passes, ref_aliases) {
                        return Err((
                            idx,
                            "mutably borrowing a borrowed place inside a later argument index",
                        ));
                    }
                }
                active_borrows.push((p, is_mut));
            }
            (Arg::Place(p), Pass::Value) => {
                for &(prev, prev_mut) in &active_borrows {
                    if prev_mut
                        && (places_conflict_in_rust(prev, p, ref_aliases)
                            || place_indices_conflict(p, prev, ref_aliases))
                    {
                        return Err((
                            idx,
                            "reading a place while mutably borrowed by an earlier argument",
                        ));
                    }
                    if !prev_mut && place_indices_mutably_borrow(p, prev, fn_passes, ref_aliases) {
                        return Err((
                            idx,
                            "mutably borrowing a borrowed place inside a later argument index",
                        ));
                    }
                }
            }
            (Arg::Value(x), Pass::Value | Pass::Ref) => {
                for &(prev, prev_mut) in &active_borrows {
                    if prev_mut && expr_reads_conflicting_place(x, prev, ref_aliases) {
                        return Err((
                            idx,
                            "evaluating a place while mutably borrowed by an earlier argument",
                        ));
                    }
                    if !prev_mut && expr_mutably_borrows_conflict(x, prev, fn_passes, ref_aliases) {
                        return Err((
                            idx,
                            "mutably borrowing a place while borrowed by an earlier argument",
                        ));
                    }
                }
            }
            (Arg::Value(_), Pass::RefMut) => {}
        }
    }
    Ok(())
}

/// Whether two borrowed places may conflict under Rust's MIR borrow checker.
///
/// Walks each place's `LetRef` alias chain to find the lowest common ancestor local:
/// - `let r = &mut x; let a = &mut r.0; take(&mut *a, &mut r.1)` has common ancestor `r` with
///   paths `[Field(0)]` vs `[Field(1)]` -> disjoint (valid Rust).
/// - `let r = &mut x; take(&mut x.0, &mut r.1)` has common ancestor `x` with paths `[Field(0)]`
///   vs `[]` (`r` borrows all of `x`) -> conflict (rejected).
fn places_conflict_in_rust(a: &Place, b: &Place, aliases: &HashMap<u32, Place>) -> bool {
    #[derive(PartialEq, Eq)]
    enum Step {
        Field(u32),
        Index,
    }
    fn own_path(p: &Place, out: &mut Vec<Step>) -> Local {
        match p {
            Place::Local(l) => *l,
            Place::Field(base, j) => {
                let root = own_path(base, out);
                out.push(Step::Field(*j));
                root
            }
            Place::Index(base, _) => {
                let root = own_path(base, out);
                out.push(Step::Index);
                root
            }
        }
    }
    fn alias_chain(p: &Place, aliases: &HashMap<u32, Place>) -> Vec<(Local, Vec<Step>)> {
        let mut chain = Vec::new();
        let mut seen = HashSet::new();
        let mut cur = p;
        loop {
            let mut steps = Vec::new();
            let root = own_path(cur, &mut steps);
            chain.push((root, steps));
            if let Some(target) = aliases.get(&root.0)
                && seen.insert(root.0)
            {
                cur = target;
            } else {
                break;
            }
        }
        chain
    }
    let ca = alias_chain(a, aliases);
    let cb = alias_chain(b, aliases);
    for (la, pa) in &ca {
        if let Some((_, pb)) = cb.iter().find(|(lb, _)| lb == la) {
            for (sa, sb) in pa.iter().zip(pb) {
                match (sa, sb) {
                    (Step::Field(x), Step::Field(y)) if x != y => return false,
                    (Step::Field(_), Step::Field(_)) | (Step::Index, Step::Index) => continue,
                    _ => return true,
                }
            }
            return true;
        }
    }
    false
}

fn place_indices_conflict(p: &Place, borrowed: &Place, aliases: &HashMap<u32, Place>) -> bool {
    match p {
        Place::Local(_) => false,
        Place::Index(b, i) => {
            place_indices_conflict(b, borrowed, aliases)
                || expr_reads_conflicting_place(i, borrowed, aliases)
        }
        Place::Field(b, _) => place_indices_conflict(b, borrowed, aliases),
    }
}

fn try_expr_place(e: &Expr) -> Option<Place> {
    match &e.kind {
        ExprKind::Local(l) => Some(Place::Local(*l)),
        ExprKind::Index(a, i) => Some(Place::Index(Box::new(try_expr_place(a)?), i.clone())),
        ExprKind::Field(b, j) => Some(Place::Field(Box::new(try_expr_place(b)?), *j)),
        _ => None,
    }
}

fn expr_reads_conflicting_place(e: &Expr, borrowed: &Place, aliases: &HashMap<u32, Place>) -> bool {
    if let Some(p) = try_expr_place(e) {
        return places_conflict_in_rust(borrowed, &p, aliases)
            || place_indices_conflict(&p, borrowed, aliases);
    }
    match &e.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Const(_) => false,
        ExprKind::Sink(s) => s
            .operands()
            .into_iter()
            .any(|x| expr_reads_conflicting_place(x, borrowed, aliases)),
        ExprKind::Local(l) => places_conflict_in_rust(borrowed, &Place::Local(*l), aliases),
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Field(x, _) | ExprKind::Fill(x) => {
            expr_reads_conflicting_place(x, borrowed, aliases)
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
            expr_reads_conflicting_place(a, borrowed, aliases)
                || expr_reads_conflicting_place(b, borrowed, aliases)
        }
        ExprKind::Select(c, a, b) => {
            expr_reads_conflicting_place(c, borrowed, aliases)
                || expr_reads_conflicting_place(a, borrowed, aliases)
                || expr_reads_conflicting_place(b, borrowed, aliases)
        }
        ExprKind::Intrinsic(_, xs)
        | ExprKind::Array(xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Host(_, xs)
        | ExprKind::Arena(_, xs) => xs
            .iter()
            .any(|x| expr_reads_conflicting_place(x, borrowed, aliases)),
        ExprKind::Call { args, .. } => args.iter().any(|a| match a {
            Arg::Value(x) => expr_reads_conflicting_place(x, borrowed, aliases),
            Arg::Place(p) => {
                places_conflict_in_rust(borrowed, p, aliases)
                    || place_indices_conflict(p, borrowed, aliases)
            }
        }),
        ExprKind::Block { body, .. } => block_reads_conflicting_place(body, borrowed, aliases),
    }
}

fn block_reads_conflicting_place(
    b: &Block,
    borrowed: &Place,
    aliases: &HashMap<u32, Place>,
) -> bool {
    b.stmts.iter().any(|s| match s {
        Stmt::Let { init: e, .. }
        | Stmt::Expr(e)
        | Stmt::Return(Some(e))
        | Stmt::Exit { value: Some(e), .. } => expr_reads_conflicting_place(e, borrowed, aliases),
        Stmt::Assign { place, value } => {
            places_conflict_in_rust(borrowed, place, aliases)
                || place_indices_conflict(place, borrowed, aliases)
                || expr_reads_conflicting_place(value, borrowed, aliases)
        }
        Stmt::LetRef { place, .. } => {
            places_conflict_in_rust(borrowed, place, aliases)
                || place_indices_conflict(place, borrowed, aliases)
        }
        Stmt::If { cond, then, els } => {
            expr_reads_conflicting_place(cond, borrowed, aliases)
                || block_reads_conflicting_place(then, borrowed, aliases)
                || els
                    .as_ref()
                    .is_some_and(|e| block_reads_conflicting_place(e, borrowed, aliases))
        }
        Stmt::While { cond, body } => {
            expr_reads_conflicting_place(cond, borrowed, aliases)
                || block_reads_conflicting_place(body, borrowed, aliases)
        }
        Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
            block_reads_conflicting_place(body, borrowed, aliases)
        }
        Stmt::Switch { scrutinee, arms } => {
            expr_reads_conflicting_place(scrutinee, borrowed, aliases)
                || arms
                    .iter()
                    .any(|a| block_reads_conflicting_place(&a.body, borrowed, aliases))
        }
        Stmt::Break | Stmt::Continue | Stmt::Return(None) | Stmt::Exit { value: None, .. } => false,
    })
}

fn expr_mutably_borrows_conflict(
    e: &Expr,
    borrowed: &Place,
    fn_passes: &HashMap<&str, Vec<Pass>>,
    aliases: &HashMap<u32, Place>,
) -> bool {
    match &e.kind {
        ExprKind::Call { func, args, .. } => {
            let passes = fn_passes.get(func.as_str());
            args.iter().enumerate().any(|(k, a)| match a {
                Arg::Value(x) => expr_mutably_borrows_conflict(x, borrowed, fn_passes, aliases),
                Arg::Place(p) => {
                    let is_mut = passes
                        .and_then(|ps| ps.get(k))
                        .is_none_or(|&pass| pass == Pass::RefMut);
                    (is_mut && places_conflict_in_rust(borrowed, p, aliases))
                        || place_indices_mutably_borrow(p, borrowed, fn_passes, aliases)
                }
            })
        }
        ExprKind::Block { body, .. } => {
            block_mutably_borrows_conflict(body, borrowed, fn_passes, aliases)
        }
        ExprKind::Sink(s) => s
            .operands()
            .into_iter()
            .any(|x| expr_mutably_borrows_conflict(x, borrowed, fn_passes, aliases)),
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Field(x, _) | ExprKind::Fill(x) => {
            expr_mutably_borrows_conflict(x, borrowed, fn_passes, aliases)
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
            expr_mutably_borrows_conflict(a, borrowed, fn_passes, aliases)
                || expr_mutably_borrows_conflict(b, borrowed, fn_passes, aliases)
        }
        ExprKind::Select(c, a, b) => {
            expr_mutably_borrows_conflict(c, borrowed, fn_passes, aliases)
                || expr_mutably_borrows_conflict(a, borrowed, fn_passes, aliases)
                || expr_mutably_borrows_conflict(b, borrowed, fn_passes, aliases)
        }
        ExprKind::Intrinsic(_, xs)
        | ExprKind::Array(xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Host(_, xs)
        | ExprKind::Arena(_, xs) => xs
            .iter()
            .any(|x| expr_mutably_borrows_conflict(x, borrowed, fn_passes, aliases)),
        _ => false,
    }
}

fn place_indices_mutably_borrow(
    p: &Place,
    borrowed: &Place,
    fn_passes: &HashMap<&str, Vec<Pass>>,
    aliases: &HashMap<u32, Place>,
) -> bool {
    match p {
        Place::Local(_) => false,
        Place::Index(b, i) => {
            place_indices_mutably_borrow(b, borrowed, fn_passes, aliases)
                || expr_mutably_borrows_conflict(i, borrowed, fn_passes, aliases)
        }
        Place::Field(b, _) => place_indices_mutably_borrow(b, borrowed, fn_passes, aliases),
    }
}

fn block_mutably_borrows_conflict(
    b: &Block,
    borrowed: &Place,
    fn_passes: &HashMap<&str, Vec<Pass>>,
    aliases: &HashMap<u32, Place>,
) -> bool {
    b.stmts.iter().any(|s| match s {
        Stmt::Assign { place, value } => {
            places_conflict_in_rust(borrowed, place, aliases)
                || place_indices_mutably_borrow(place, borrowed, fn_passes, aliases)
                || expr_mutably_borrows_conflict(value, borrowed, fn_passes, aliases)
        }
        Stmt::LetRef { place, mutable, .. } => {
            (*mutable && places_conflict_in_rust(borrowed, place, aliases))
                || place_indices_mutably_borrow(place, borrowed, fn_passes, aliases)
        }
        Stmt::Let { init: e, .. }
        | Stmt::Expr(e)
        | Stmt::Return(Some(e))
        | Stmt::Exit { value: Some(e), .. } => {
            expr_mutably_borrows_conflict(e, borrowed, fn_passes, aliases)
        }
        Stmt::If { cond, then, els } => {
            expr_mutably_borrows_conflict(cond, borrowed, fn_passes, aliases)
                || block_mutably_borrows_conflict(then, borrowed, fn_passes, aliases)
                || els.as_ref().is_some_and(|e| {
                    block_mutably_borrows_conflict(e, borrowed, fn_passes, aliases)
                })
        }
        Stmt::While { cond, body } => {
            expr_mutably_borrows_conflict(cond, borrowed, fn_passes, aliases)
                || block_mutably_borrows_conflict(body, borrowed, fn_passes, aliases)
        }
        Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
            block_mutably_borrows_conflict(body, borrowed, fn_passes, aliases)
        }
        Stmt::Switch { scrutinee, arms } => {
            expr_mutably_borrows_conflict(scrutinee, borrowed, fn_passes, aliases)
                || arms
                    .iter()
                    .any(|a| block_mutably_borrows_conflict(&a.body, borrowed, fn_passes, aliases))
        }
        Stmt::Break | Stmt::Continue | Stmt::Return(None) | Stmt::Exit { value: None, .. } => false,
    })
}

fn sanitize_ident(name: &str) -> String {
    let mut cleaned = String::with_capacity(name.len());
    let mut prev_underscore = false;
    for c in name.chars() {
        let ch = if c.is_ascii_alphanumeric() {
            prev_underscore = false;
            c.to_ascii_lowercase()
        } else {
            // Collapse consecutive underscores so rustc's `non_snake_case` lint stays clean.
            if prev_underscore {
                continue;
            }
            prev_underscore = true;
            '_'
        };
        cleaned.push(ch);
    }
    if cleaned.is_empty()
        || !cleaned
            .bytes()
            .next()
            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        || is_rust_keyword(&cleaned)
    {
        format!("ws_{cleaned}")
    } else {
        cleaned
    }
}

fn collect_let_ref_kinds(
    b: &Block,
    kinds: &mut [BindingKind],
    aliases: &mut HashMap<u32, Place>,
) -> R<()> {
    for s in &b.stmts {
        match s {
            Stmt::LetRef {
                local,
                mutable,
                place,
            } => {
                let idx = local.0 as usize;
                let slot = kinds
                    .get_mut(idx)
                    .ok_or_else(|| format!("unknown local {}", local.0))?;
                *slot = if *mutable {
                    BindingKind::RefMut
                } else {
                    BindingKind::Ref
                };
                aliases.insert(local.0, place.clone());
                collect_let_ref_place(place, kinds, aliases)?;
            }
            Stmt::Let { init: e, .. }
            | Stmt::Expr(e)
            | Stmt::Return(Some(e))
            | Stmt::Exit { value: Some(e), .. } => collect_let_ref_expr(e, kinds, aliases)?,
            Stmt::Assign { place, value } => {
                collect_let_ref_place(place, kinds, aliases)?;
                collect_let_ref_expr(value, kinds, aliases)?;
            }
            Stmt::If { cond, then, els } => {
                collect_let_ref_expr(cond, kinds, aliases)?;
                collect_let_ref_kinds(then, kinds, aliases)?;
                if let Some(e) = els {
                    collect_let_ref_kinds(e, kinds, aliases)?;
                }
            }
            Stmt::While { cond, body } => {
                collect_let_ref_expr(cond, kinds, aliases)?;
                collect_let_ref_kinds(body, kinds, aliases)?;
            }
            Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
                collect_let_ref_kinds(body, kinds, aliases)?;
            }
            Stmt::Switch { scrutinee, arms } => {
                collect_let_ref_expr(scrutinee, kinds, aliases)?;
                for a in arms {
                    collect_let_ref_kinds(&a.body, kinds, aliases)?;
                }
            }
            Stmt::Break | Stmt::Continue | Stmt::Return(None) | Stmt::Exit { value: None, .. } => {}
        }
    }
    Ok(())
}

fn collect_let_ref_place(
    p: &Place,
    kinds: &mut [BindingKind],
    aliases: &mut HashMap<u32, Place>,
) -> R<()> {
    match p {
        Place::Local(_) => Ok(()),
        Place::Index(b, i) => {
            collect_let_ref_place(b, kinds, aliases)?;
            collect_let_ref_expr(i, kinds, aliases)
        }
        Place::Field(b, _) => collect_let_ref_place(b, kinds, aliases),
    }
}

fn collect_let_ref_expr(
    e: &Expr,
    kinds: &mut [BindingKind],
    aliases: &mut HashMap<u32, Place>,
) -> R<()> {
    match &e.kind {
        ExprKind::Block { body, .. } => collect_let_ref_kinds(body, kinds, aliases),
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Field(x, _) | ExprKind::Fill(x) => {
            collect_let_ref_expr(x, kinds, aliases)
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
            collect_let_ref_expr(a, kinds, aliases)?;
            collect_let_ref_expr(b, kinds, aliases)
        }
        ExprKind::Select(c, a, b) => {
            collect_let_ref_expr(c, kinds, aliases)?;
            collect_let_ref_expr(a, kinds, aliases)?;
            collect_let_ref_expr(b, kinds, aliases)
        }
        ExprKind::Intrinsic(_, xs)
        | ExprKind::Array(xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Host(_, xs)
        | ExprKind::Arena(_, xs) => xs
            .iter()
            .try_for_each(|x| collect_let_ref_expr(x, kinds, aliases)),
        ExprKind::Call { args, .. } => args.iter().try_for_each(|a| match a {
            Arg::Value(x) => collect_let_ref_expr(x, kinds, aliases),
            Arg::Place(p) => collect_let_ref_place(p, kinds, aliases),
        }),
        ExprKind::Sink(s) => s
            .operands()
            .into_iter()
            .try_for_each(|x| collect_let_ref_expr(x, kinds, aliases)),
        _ => Ok(()),
    }
}

/// A direct exit, including one inside an unconditional block, leaves no live suffix.
fn exits_block(s: &Stmt) -> bool {
    match s {
        Stmt::Return(_) | Stmt::Exit { .. } | Stmt::Break | Stmt::Continue => true,
        Stmt::Block(b) => b.stmts.iter().any(exits_block),
        _ => false,
    }
}

fn reachable_stmts(b: &Block) -> &[Stmt] {
    match b.stmts.iter().position(exits_block) {
        Some(last) => &b.stmts[..=last],
        None => &b.stmts,
    }
}

fn collect_mutability(b: &Block, fn_passes: &HashMap<&str, Vec<Pass>>, needs_mut: &mut [bool]) {
    for s in reachable_stmts(b) {
        match s {
            Stmt::Assign { place, value } => {
                if let Some(m) = needs_mut.get_mut(place.root().0 as usize) {
                    *m = true;
                }
                collect_mut_place(place, fn_passes, needs_mut);
                collect_mut_expr(value, fn_passes, needs_mut);
            }
            Stmt::LetRef { place, mutable, .. } => {
                if *mutable && let Some(m) = needs_mut.get_mut(place.root().0 as usize) {
                    *m = true;
                }
                collect_mut_place(place, fn_passes, needs_mut);
            }
            Stmt::Let { init: e, .. }
            | Stmt::Expr(e)
            | Stmt::Return(Some(e))
            | Stmt::Exit { value: Some(e), .. } => collect_mut_expr(e, fn_passes, needs_mut),
            Stmt::If { cond, then, els } => {
                collect_mut_expr(cond, fn_passes, needs_mut);
                collect_mutability(then, fn_passes, needs_mut);
                if let Some(e) = els {
                    collect_mutability(e, fn_passes, needs_mut);
                }
            }
            Stmt::While { cond, body } => {
                collect_mut_expr(cond, fn_passes, needs_mut);
                collect_mutability(body, fn_passes, needs_mut);
            }
            Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
                collect_mutability(body, fn_passes, needs_mut);
            }
            Stmt::Switch { scrutinee, arms } => {
                collect_mut_expr(scrutinee, fn_passes, needs_mut);
                for a in arms {
                    collect_mutability(&a.body, fn_passes, needs_mut);
                }
            }
            Stmt::Break | Stmt::Continue | Stmt::Return(None) | Stmt::Exit { value: None, .. } => {}
        }
    }
}

fn collect_mut_place(p: &Place, fn_passes: &HashMap<&str, Vec<Pass>>, needs_mut: &mut [bool]) {
    match p {
        Place::Local(_) => {}
        Place::Index(b, i) => {
            collect_mut_place(b, fn_passes, needs_mut);
            collect_mut_expr(i, fn_passes, needs_mut);
        }
        Place::Field(b, _) => collect_mut_place(b, fn_passes, needs_mut),
    }
}

fn collect_mut_expr(e: &Expr, fn_passes: &HashMap<&str, Vec<Pass>>, needs_mut: &mut [bool]) {
    match &e.kind {
        ExprKind::Block { body, .. } => collect_mutability(body, fn_passes, needs_mut),
        ExprKind::Call { func, args, .. } => {
            let passes = fn_passes.get(func.as_str());
            for (k, arg) in args.iter().enumerate() {
                match arg {
                    Arg::Value(x) => collect_mut_expr(x, fn_passes, needs_mut),
                    Arg::Place(p) => {
                        let pass = passes
                            .and_then(|ps| ps.get(k))
                            .copied()
                            .unwrap_or(Pass::RefMut);
                        if pass == Pass::RefMut
                            && let Some(m) = needs_mut.get_mut(p.root().0 as usize)
                        {
                            *m = true;
                        }
                        collect_mut_place(p, fn_passes, needs_mut);
                    }
                }
            }
        }
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Field(x, _) | ExprKind::Fill(x) => {
            collect_mut_expr(x, fn_passes, needs_mut);
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
            collect_mut_expr(a, fn_passes, needs_mut);
            collect_mut_expr(b, fn_passes, needs_mut);
        }
        ExprKind::Select(c, a, b) => {
            collect_mut_expr(c, fn_passes, needs_mut);
            collect_mut_expr(a, fn_passes, needs_mut);
            collect_mut_expr(b, fn_passes, needs_mut);
        }
        ExprKind::Intrinsic(_, xs)
        | ExprKind::Array(xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Host(_, xs)
        | ExprKind::Arena(_, xs) => {
            for x in xs {
                collect_mut_expr(x, fn_passes, needs_mut);
            }
        }
        ExprKind::Sink(s) => {
            for x in s.operands() {
                collect_mut_expr(x, fn_passes, needs_mut);
            }
        }
        _ => {}
    }
}

fn label_used_in_block(label: Label, b: &Block) -> bool {
    reachable_stmts(b)
        .iter()
        .any(|s| label_used_in_stmt(label, s))
}

fn label_used_in_stmt(label: Label, s: &Stmt) -> bool {
    match s {
        Stmt::Exit { label: l, value } => {
            *l == label || value.as_ref().is_some_and(|e| label_used_in_expr(label, e))
        }
        Stmt::Let { init: e, .. } | Stmt::Expr(e) | Stmt::Return(Some(e)) => {
            label_used_in_expr(label, e)
        }
        Stmt::Assign { place, value } => {
            label_used_in_place(label, place) || label_used_in_expr(label, value)
        }
        Stmt::LetRef { place, .. } => label_used_in_place(label, place),
        Stmt::If { cond, then, els } => {
            label_used_in_expr(label, cond)
                || label_used_in_block(label, then)
                || els.as_ref().is_some_and(|e| label_used_in_block(label, e))
        }
        Stmt::While { cond, body } => {
            label_used_in_expr(label, cond) || label_used_in_block(label, body)
        }
        Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
            label_used_in_block(label, body)
        }
        Stmt::Switch { scrutinee, arms } => {
            label_used_in_expr(label, scrutinee)
                || arms.iter().any(|a| label_used_in_block(label, &a.body))
        }
        Stmt::Break | Stmt::Continue | Stmt::Return(None) => false,
    }
}

fn label_used_in_place(label: Label, p: &Place) -> bool {
    match p {
        Place::Local(_) => false,
        Place::Index(b, i) => label_used_in_place(label, b) || label_used_in_expr(label, i),
        Place::Field(b, _) => label_used_in_place(label, b),
    }
}

fn label_used_in_expr(label: Label, e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Block { body, .. } => label_used_in_block(label, body),
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Field(x, _) | ExprKind::Fill(x) => {
            label_used_in_expr(label, x)
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
            label_used_in_expr(label, a) || label_used_in_expr(label, b)
        }
        ExprKind::Select(c, a, b) => {
            label_used_in_expr(label, c)
                || label_used_in_expr(label, a)
                || label_used_in_expr(label, b)
        }
        ExprKind::Intrinsic(_, xs)
        | ExprKind::Array(xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Host(_, xs)
        | ExprKind::Arena(_, xs) => xs.iter().any(|x| label_used_in_expr(label, x)),
        ExprKind::Call { args, .. } => args.iter().any(|a| match a {
            Arg::Value(x) => label_used_in_expr(label, x),
            Arg::Place(p) => label_used_in_place(label, p),
        }),
        ExprKind::Sink(s) => s
            .operands()
            .into_iter()
            .any(|x| label_used_in_expr(label, x)),
        _ => false,
    }
}

fn widest_int_in_funcs(funcs: &[Func]) -> u32 {
    fn ty_bits(t: &Ty) -> u32 {
        match t {
            Ty::Int(i) => i.bits(),
            Ty::Array(e, _) => ty_bits(e),
            Ty::Tuple(ts) => ts.iter().map(ty_bits).max().unwrap_or(0),
            Ty::Bool | Ty::Unit => 0,
        }
    }
    fn block_bits(b: &Block) -> u32 {
        b.stmts.iter().map(stmt_bits).max().unwrap_or(0)
    }
    fn stmt_bits(s: &Stmt) -> u32 {
        match s {
            Stmt::Let { init: e, .. }
            | Stmt::Expr(e)
            | Stmt::Return(Some(e))
            | Stmt::Exit { value: Some(e), .. } => expr_bits(e),
            Stmt::Assign { place, value } => place_bits(place).max(expr_bits(value)),
            Stmt::LetRef { place, .. } => place_bits(place),
            Stmt::If { cond, then, els } => expr_bits(cond)
                .max(block_bits(then))
                .max(els.as_ref().map_or(0, block_bits)),
            Stmt::While { cond, body } => expr_bits(cond).max(block_bits(body)),
            Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
                block_bits(body)
            }
            Stmt::Switch { scrutinee, arms } => expr_bits(scrutinee)
                .max(arms.iter().map(|a| block_bits(&a.body)).max().unwrap_or(0)),
            Stmt::Break | Stmt::Continue | Stmt::Return(None) | Stmt::Exit { value: None, .. } => 0,
        }
    }
    fn place_bits(p: &Place) -> u32 {
        match p {
            Place::Local(_) => 0,
            Place::Index(b, i) => place_bits(b).max(expr_bits(i)),
            Place::Field(b, _) => place_bits(b),
        }
    }
    fn expr_bits(e: &Expr) -> u32 {
        let inner = match &e.kind {
            ExprKind::Block { body, .. } => block_bits(body),
            ExprKind::Sink(s) => s.operands().into_iter().map(expr_bits).max().unwrap_or(0),
            ExprKind::Unary(_, x)
            | ExprKind::Cast(x)
            | ExprKind::Field(x, _)
            | ExprKind::Fill(x) => expr_bits(x),
            ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => expr_bits(a).max(expr_bits(b)),
            ExprKind::Select(c, a, b) => expr_bits(c).max(expr_bits(a)).max(expr_bits(b)),
            ExprKind::Intrinsic(_, xs)
            | ExprKind::Array(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Host(_, xs)
            | ExprKind::Arena(_, xs) => xs.iter().map(expr_bits).max().unwrap_or(0),
            ExprKind::Call { args, .. } => args
                .iter()
                .map(|a| match a {
                    Arg::Value(x) => expr_bits(x),
                    Arg::Place(p) => place_bits(p),
                })
                .max()
                .unwrap_or(0),
            _ => 0,
        };
        ty_bits(&e.ty).max(inner)
    }
    funcs
        .iter()
        .map(|f| {
            let locals = f.locals.iter().map(|l| ty_bits(&l.ty)).max().unwrap_or(0);
            ty_bits(&f.ret).max(locals).max(block_bits(&f.body))
        })
        .max()
        .unwrap_or(0)
}

fn func_uses_visit_handle(f: &Func) -> bool {
    fn in_block(b: &Block) -> bool {
        b.stmts.iter().any(in_stmt)
    }
    fn in_stmt(s: &Stmt) -> bool {
        match s {
            Stmt::Let { init: e, .. }
            | Stmt::Expr(e)
            | Stmt::Return(Some(e))
            | Stmt::Exit { value: Some(e), .. } => in_expr(e),
            Stmt::Assign { place, value } => in_place(place) || in_expr(value),
            Stmt::LetRef { place, .. } => in_place(place),
            Stmt::If { cond, then, els } => {
                in_expr(cond) || in_block(then) || els.as_ref().is_some_and(in_block)
            }
            Stmt::While { cond, body } => in_expr(cond) || in_block(body),
            Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => in_block(body),
            Stmt::Switch { scrutinee, arms } => {
                in_expr(scrutinee) || arms.iter().any(|a| in_block(&a.body))
            }
            Stmt::Break | Stmt::Continue | Stmt::Return(None) | Stmt::Exit { value: None, .. } => {
                false
            }
        }
    }
    fn in_place(p: &Place) -> bool {
        match p {
            Place::Local(_) => false,
            Place::Index(b, i) => in_place(b) || in_expr(i),
            Place::Field(b, _) => in_place(b),
        }
    }
    fn in_expr(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Host(HostFn::VisitHandle, _) => true,
            ExprKind::Block { body, .. } => in_block(body),
            ExprKind::Sink(s) => s.operands().into_iter().any(in_expr),
            ExprKind::Unary(_, x)
            | ExprKind::Cast(x)
            | ExprKind::Field(x, _)
            | ExprKind::Fill(x) => in_expr(x),
            ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => in_expr(a) || in_expr(b),
            ExprKind::Select(c, a, b) => in_expr(c) || in_expr(a) || in_expr(b),
            ExprKind::Intrinsic(_, xs)
            | ExprKind::Array(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Host(_, xs)
            | ExprKind::Arena(_, xs) => xs.iter().any(in_expr),
            ExprKind::Call { args, .. } => args.iter().any(|a| match a {
                Arg::Value(x) => in_expr(x),
                Arg::Place(p) => in_place(p),
            }),
            _ => false,
        }
    }
    in_block(&f.body)
}

/// Whether evaluating `e` can mutate locals or invoke side effects (via an expression block,
/// function call, host/arena call, or sink call).
fn expr_may_have_effects(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Block { .. }
        | ExprKind::Call { .. }
        | ExprKind::Host(_, _)
        | ExprKind::Arena(_, _)
        | ExprKind::Sink(_) => true,
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Field(x, _) | ExprKind::Fill(x) => {
            expr_may_have_effects(x)
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
            expr_may_have_effects(a) || expr_may_have_effects(b)
        }
        ExprKind::Select(c, a, b) => {
            expr_may_have_effects(c) || expr_may_have_effects(a) || expr_may_have_effects(b)
        }
        ExprKind::Intrinsic(_, xs) | ExprKind::Array(xs) | ExprKind::Tuple(xs) => {
            xs.iter().any(expr_may_have_effects)
        }
        ExprKind::Bool(_) | ExprKind::Int(_) | ExprKind::Local(_) | ExprKind::Const(_) => false,
    }
}

pub(crate) fn func_has_sink_pruned(f: &Func) -> bool {
    fn in_block(b: &Block) -> bool {
        b.stmts.iter().any(in_stmt)
    }
    fn in_stmt(s: &Stmt) -> bool {
        match s {
            Stmt::Let { init: e, .. }
            | Stmt::Expr(e)
            | Stmt::Return(Some(e))
            | Stmt::Exit { value: Some(e), .. } => in_expr(e),
            Stmt::Assign { place, value } => in_place(place) || in_expr(value),
            Stmt::LetRef { place, .. } => in_place(place),
            Stmt::If { cond, then, els } => {
                in_expr(cond) || in_block(then) || els.as_ref().is_some_and(in_block)
            }
            Stmt::While { cond, body } => in_expr(cond) || in_block(body),
            Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => in_block(body),
            Stmt::Switch { scrutinee, arms } => {
                in_expr(scrutinee) || arms.iter().any(|a| in_block(&a.body))
            }
            Stmt::Break | Stmt::Continue | Stmt::Return(None) | Stmt::Exit { value: None, .. } => {
                false
            }
        }
    }
    fn in_place(p: &Place) -> bool {
        match p {
            Place::Local(_) => false,
            Place::Index(b, i) => in_place(b) || in_expr(i),
            Place::Field(b, _) => in_place(b),
        }
    }
    fn in_expr(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Sink(SinkCall::Pruned(_)) => true,
            ExprKind::Block { body, .. } => in_block(body),
            ExprKind::Sink(s) => s.operands().into_iter().any(in_expr),
            ExprKind::Unary(_, x)
            | ExprKind::Cast(x)
            | ExprKind::Field(x, _)
            | ExprKind::Fill(x) => in_expr(x),
            ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => in_expr(a) || in_expr(b),
            ExprKind::Select(c, a, b) => in_expr(c) || in_expr(a) || in_expr(b),
            ExprKind::Intrinsic(_, xs)
            | ExprKind::Array(xs)
            | ExprKind::Tuple(xs)
            | ExprKind::Host(_, xs)
            | ExprKind::Arena(_, xs) => xs.iter().any(in_expr),
            ExprKind::Call { args, .. } => args.iter().any(|a| match a {
                Arg::Value(x) => in_expr(x),
                Arg::Place(p) => in_place(p),
            }),
            _ => false,
        }
    }
    in_block(&f.body)
}
