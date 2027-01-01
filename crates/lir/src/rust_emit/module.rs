//! A whole module: its items in order, the helpers it calls and its sink's word count

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use super::function::FnEmitter;
use super::inline::inline_policy;
use super::literal::{fmt_const_val, fmt_ty};
use super::liveness::emit_live_module;
use super::metadata::emit_meta_consts;
use super::pruned::{pruned_decoders, pruned_trace_module};
use super::scope::Scope;
use super::{EmittedFeatures, EmittedRust, PrunedTraceMode, R, RustOptions};
use crate::build::{
    const_val_matches_ty, func_has_sink_pruned, is_reserved_meta_item, is_valid_ident,
    validate_meta_consts,
};
use crate::coverage::MissingChecks;
use crate::ir::{
    Block, ExprKind, Int, Liveness, Module, Pass, PrunedTrace, SinkCall, SinkProtocol, Ty,
};
use crate::walk::Walk;

/// Maps a liveness IR function name (`live_state`, etc.) to its name inside `pub mod live`.
pub(super) fn live_fn_name(name: &str) -> &str {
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

pub(super) fn emit_module(m: &Module, opts: &RustOptions) -> R<EmittedRust> {
    match m.meta.checks.verdict() {
        Ok(_) | Err(MissingChecks::Pruned) => {}
        Err(MissingChecks::Configured(_) | MissingChecks::ConfiguredAndPruned) => {
            return Err(crate::VerifyError::DroppedChecks.to_string());
        }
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
    match m.meta.checks.pruned_codes() {
        None if any_sink_pruned || any_pruned_slot => {
            return Err(
                "module contains sink.pruned(...) or pruned/pruned_<k> helpers without lowered checks on pruned states; emitted Rust would flip pruned checks on re-lowering"
                    .into(),
            );
        }
        Some(codes) if codes.init.is_empty() && !any_sink_pruned && !any_pruned_slot => {
            return Err(
                "the module has checks on pruned states, but no INIT_PRUNED, pruned_<k>, or sink.pruned(...) calls; emitted Rust would lose them on re-lowering"
                    .into(),
            );
        }
        None | Some(_) => {}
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
        "INIT_GENERATION",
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

    let mut trace_out = String::new();
    let decoders = |pt: &PrunedTrace, features: &mut EmittedFeatures| {
        features.uses_pruned_trace = true;
        for f in &pt.funcs {
            features.widest_int = features.widest_int.max(f.widest_int());
        }
        pruned_decoders(
            pt,
            &top_fn_passes,
            &const_names,
            &reserved_globals,
            opts,
            features,
        )
    };
    let detached = match (opts.pruned_trace_mode(), &m.pruned_trace) {
        (PrunedTraceMode::Omit, _) | (_, None) => None,
        (PrunedTraceMode::Inline, Some(Ok(pt))) => {
            pruned_trace_module(&decoders(pt, &mut features)?, &mut trace_out);
            None
        }
        (PrunedTraceMode::Detached, Some(Ok(pt))) => Some(decoders(pt, &mut features)?),
        (PrunedTraceMode::Inline | PrunedTraceMode::Detached, Some(Err(why))) => {
            return Err(format!(
                "cannot emit unsupported pruned trace decoders (set emit_pruned_trace=false to omit them): {why}"
            ));
        }
    };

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
    let mut result = Ok(());
    Walk::Reachable.expressions(b, |e| {
        if let ExprKind::Sink(SinkCall::Emit(s)) = &e.kind
            && !matches!(s.ty.array(), Some((Ty::Int(Int::U64), n)) if n == expected)
            && result.is_ok()
        {
            result = Err(format!(
                "sink.emit expects [u64; {expected}], found {:?}",
                s.ty
            ));
        }
    });
    result
}

fn find_sink_emit_words(b: &Block) -> Option<u64> {
    let mut words = None;
    Walk::Reachable.expressions(b, |e| {
        if words.is_none()
            && let ExprKind::Sink(SinkCall::Emit(s)) = &e.kind
        {
            words = s.ty.array().map(|(_, n)| n);
        }
    });
    words
}

pub(super) fn fresh_param(
    base: &str,
    reserved: &HashSet<String>,
    used: &mut HashSet<String>,
) -> String {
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

pub(super) fn emit_abi_helpers(words: u64, reserved_globals: &HashSet<String>, out: &mut String) {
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
