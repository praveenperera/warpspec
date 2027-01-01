//! The decoders that read a pruned successor's variables for its trace

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use super::function::{FnEmitter, func_uses_visit_handle};
use super::literal::rust_str_lit;
use super::module::fresh_param;
use super::scope::Scope;
use super::{EmittedFeatures, PrunedDecoders, R, RustOptions};
use crate::ir::{Pass, PrunedTrace, VisitOp};

/// The pruned trace decoders of `pt`, written to sit in a module that brings `Kind`, `Visit`
/// and the model's items into scope
pub(super) fn pruned_decoders(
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
        let valid_decoder = f.name == "pruned_var"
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
pub(super) fn pruned_trace_module(d: &PrunedDecoders, out: &mut String) {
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

pub(super) fn visit_kind_ident(code: u32) -> R<&'static str> {
    match code {
        0 => Ok("Set"),
        1 => Ok("Seq"),
        2 => Ok("Rec"),
        3 => Ok("Fun"),
        other => Err(format!("unknown VisitOp::Open kind code {other}")),
    }
}
