//! The `live` module: a model's temporal tables and the functions that read them

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use super::function::FnEmitter;
use super::inline::Inline;
use super::literal::rust_str_lit;
use super::module::live_fn_name;
use super::scope::Scope;
use super::{EmittedFeatures, R, RustOptions};
use crate::ir::{Live, Pass};

#[allow(clippy::too_many_arguments)]
pub(super) fn emit_live_module(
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
