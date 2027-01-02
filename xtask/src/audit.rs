//! Map both sides of a change to the audit modules declared by the integration test

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use color_eyre::eyre::{Result, WrapErr, bail, ensure, eyre};
use proc_macro2::{TokenStream, TokenTree};
use syn::{Item, LitStr};

use crate::verify::release_record::SuiteEngines;

const SUITE: &str = "tests/soundness_audit.rs";
const FIXTURES: &[&str] = &[
    "tests/soundness_audit/fixtures/",
    "tests/specs/",
    "specs/",
    "crates/interp/tests/specs/",
    "crates/ptx/fixtures/",
];

#[derive(Clone, Copy)]
enum Change<'a> {
    Present(&'a str),
    Deleted(&'a str),
}

fn changes(diff: &str) -> Result<Vec<Change<'_>>> {
    let mut fields = diff.split_terminator('\0');
    let mut changes = Vec::new();
    while let Some(status) = fields.next() {
        let path = fields
            .next()
            .ok_or_else(|| eyre!("missing path after {status}"))?;
        changes.push(match status {
            "D" => Change::Deleted(path),
            "A" | "M" | "T" => Change::Present(path),
            _ => bail!("unexpected git diff status {status:?}"),
        });
    }
    Ok(changes)
}

// includes can be nested inside other macros whose arguments are not Rust expressions
fn check_fixtures(root: &Path, source: &Path, tokens: TokenStream) -> Result<()> {
    let mut tokens = tokens.into_iter().peekable();
    while let Some(token) = tokens.next() {
        match token {
            TokenTree::Group(group) => check_fixtures(root, source, group.stream())?,
            TokenTree::Ident(id)
                if (id == "include_str" || id == "include_bytes")
                    && matches!(tokens.peek(), Some(TokenTree::Punct(p)) if p.as_char() == '!') =>
            {
                tokens.next();
                let Some(TokenTree::Group(args)) = tokens.next() else {
                    bail!("invalid {id}! in {}", source.display());
                };
                let path = syn::parse2::<LitStr>(args.stream())?.value();
                let fixture = source.parent().unwrap().join(path);
                ensure!(
                    fixture.is_file(),
                    "missing audit fixture {}",
                    fixture.display()
                );
            }
            TokenTree::Literal(lit) => {
                let Ok(path) = syn::parse2::<LitStr>(TokenTree::Literal(lit).into()) else {
                    continue;
                };
                let path = path.value();
                if FIXTURES.iter().any(|prefix| path.starts_with(prefix)) && !path.contains('{') {
                    let fixture = root.join(&path);
                    if fixture.extension().is_some() {
                        ensure!(fixture.is_file(), "missing audit fixture {path}");
                    } else if !fixture.is_dir() {
                        for ext in ["tla", "cfg"] {
                            ensure!(
                                fixture.with_extension(ext).is_file(),
                                "missing audit fixture {path}.{ext}"
                            );
                        }
                    }
                }
            }
            _ => {}
        }
    }
    Ok(())
}

// exercise fixture loading, tier selection and storage modes when the harness changes
const SHARED_TESTS: &[&str] = &[
    "let_effects",
    "symmetry_storage",
    "unfiltered_guard",
    "warm_cache",
];

// these owners share value evaluation, ordering and printable representations
const RECORDS: &[&str] = &["hostile_text", "trace_validation"];
const VALUES: &[&str] = &[
    "evaluation_order",
    "value_order",
    "membership",
    "membership_eval",
    "membership_kinds",
    "stored_sets",
    "trace_validation",
    "quantifier_bounds",
    "sorted_domains",
    "hostile_text",
    "lazy_filter_errors",
];

const ENGINE_TESTS: &[&str] = &["trace_rebuild", "emitted_stop"];
const GUARD_WITNESSES: &[&str] = &["multiplicity", "liveness_atoms", "enabled_overflow"];
// the CLI resolves a check and picks who answers it, before and beside the search
const DISPATCH: &[&str] = &[
    "skipped_liveness",
    "continue_invariants",
    "property_setup",
    "startup_effects",
    "runtime_effects",
    "init_effects",
    "effect_order",
    "speculative",
    "print_order",
    "let_effects",
    "generator_record",
    "startup_errors",
    "tier0_race",
    "tier0_values",
    "symmetry_liveness",
];
// a prefix names a module without its extension, so it also covers the module's directory
const RULES: &[(&str, &[&str])] = &[
    ("crates/abi/src/wire/observe", &["conformance"]),
    ("crates/host/src/conform", &["conformance"]),
    ("crates/interp/src/conform", &["conformance"]),
    ("src/conform", &["conformance"]),
    ("tests/conform", &["conformance"]),
    ("Cargo.", &["startup"]),
    ("build.rs", &["startup"]),
    (
        "crates/abi/",
        &[
            "widths",
            "emitted_stop",
            "trace_rebuild",
            "startup_effects",
            "first_stop",
            "replay_raise",
            "check_order",
            "check_order_table",
        ],
    ),
    (
        "crates/abi/src/effect",
        &["startup_effects", "speculative", "runtime_effects"],
    ),
    (
        "crates/abi/src/fault",
        &["gen_error_class", "op_error_class", "pruned_invariant"],
    ),
    (
        "crates/abi/src/finalization",
        &[
            "after_run",
            "interacting_failures",
            "possible_dump",
            "stop_order_totals",
            "trace_end",
        ],
    ),
    (
        "crates/abi/src/search_counts",
        &["stop_counts", "stop_totals", "stop_order_totals"],
    ),
    ("crates/abi/src/walk", &["tlc_seed", "sim_order"]),
    ("crates/abi/src/dfid", &["dfid"]),
    ("crates/abi/src/fp", &["fingerprint"]),
    (
        "crates/abi/src/wire/claim",
        &["stop_cause", "stop_counts", "stop_totals"],
    ),
    (
        "crates/abi/src/wire/stop",
        &["stop_cause", "stop_totals", "op_error_class"],
    ),
    ("crates/abi/src/lib", &["trace_validation", "hostile_text"]),
    (
        "crates/abi/src/stop",
        &["first_stop", "stop_cause", "stop_totals"],
    ),
    ("crates/cachefile/", &["tier0_race"]),
    ("crates/cranelift/", ENGINE_TESTS),
    ("crates/cuda/", ENGINE_TESTS),
    ("crates/gen/src/pipeline/specialize/guard", GUARD_WITNESSES),
    ("crates/gen/src/pipeline/lower/walk", GUARD_WITNESSES),
    ("crates/gen/", &["invariant_order", "gen_error_class"]),
    (
        "crates/gen/src/pipeline/analysis",
        &[
            "continue_invariants",
            "evaluation_order",
            "let_effects",
            "runtime_effects",
            "pruned_invariant",
            "property_setup",
            "lazy_filter_errors",
            "record_order",
            "value_order",
        ],
    ),
    (
        "crates/gen/src/pipeline/schema",
        &[
            "stored_sets",
            "interval_set_rep",
            "symmetry_storage",
            "value_order",
            "record_order",
            "symmetry_sets",
            "view_symmetry_cmp",
            "intern_order",
        ],
    ),
    (
        "crates/gen/src/pipeline/specialize",
        &[
            "evaluation_order",
            "known_sets",
            "let_effects",
            "runtime_effects",
            "runtime_kinds",
            "successor_order",
            "pruned_invariant",
            "argument_order",
            "unlike_values",
            "lazy_filter_errors",
        ],
    ),
    (
        "crates/gen/src/pipeline/core_ir",
        &[
            "evaluation_order",
            "let_effects",
            "runtime_effects",
            "pruned_invariant",
        ],
    ),
    (
        "crates/gen/src/pipeline/lower",
        &[
            "evaluation_order",
            "known_sets",
            "pruned_invariant",
            "successor_order",
            "check_order",
            "first_stop",
            "runtime_effects",
            "interval_set_rep",
        ],
    ),
    (
        "crates/gen/src/pipeline/lower/rep",
        &["layout_register_forms"],
    ),
    (
        "crates/gen/src/pipeline/specialize/action",
        &[
            "assigned",
            "composition",
            "composition_places",
            "filtered_init",
            "lazy_filter_errors",
            "multiplicity",
            "primed_split",
            "successor_order",
        ],
    ),
    (
        "crates/gen/src/pipeline/analysis/callgraph",
        &[
            "config_props",
            "property_setup",
            "temporal_shape",
            "shadowing",
            "standard_replacement",
            "startup",
            "startup_scope",
            "fresh_constants",
        ],
    ),
    (
        "crates/gen/src/pipeline/mod",
        &[
            "let_effects",
            "view_symmetry_cmp",
            "intern_order",
            "emitted_stop",
            "trace_rebuild",
            "pruned_invariant",
            "constraint_errors",
            "quantifier_bounds",
            "empty_forms",
            "domain_forms",
            "liveness_atoms",
        ],
    ),
    (
        "crates/gen/src/pipeline/specialize/unlisted",
        &["unlistable_successor", "lazy_fingerprint"],
    ),
    (
        "crates/gen/src/pipeline/specialize/env",
        &[
            "startup_effects",
            "let_effects",
            "runtime_effects",
            "value_order",
        ],
    ),
    (
        "crates/gen/src/pipeline/analysis/shape",
        &[
            "fresh_constants",
            "argument_order",
            "lazy_filter_errors",
            "lazy_apply",
            "hostile_text",
        ],
    ),
    (
        "crates/gen/src/pipeline/schema/repr",
        &[
            "record_order",
            "widths",
            "pruned_encoding",
            "interval_sizes",
            "observed_sizes",
            "interval_set_rep",
            "lazy_fingerprint",
        ],
    ),
    (
        "crates/gen/src/pipeline/lower/walk/effect",
        &["membership_eval", "stored_sets", "sorted_domains"],
    ),
    (
        "crates/lir/src/rust_emit",
        &[
            "emitted_stop",
            "generator_record",
            "hostile_text",
            "trace_rebuild",
        ],
    ),
    (
        "crates/gen/src/pipeline/lower/state",
        &["fingerprint", "lazy_fingerprint", "view"],
    ),
    (
        "crates/gen/src/pipeline/analysis/infer",
        &["composition_places", "level_bounds", "possible_dump"],
    ),
    (
        "crates/gen/src/pipeline/symmetry",
        &[
            "symmetry_factors",
            "symmetry_liveness",
            "symmetry_sets",
            "symmetry_storage",
            "view_symmetry_cmp",
        ],
    ),
    (
        "crates/gen/src/pipeline/lower/symmetry",
        &["symmetry_factors", "symmetry_sets", "symmetry_storage"],
    ),
    ("crates/gen/src/lib", &["let_effects"]),
    (
        "crates/gen/src/pipeline/core_ir/verify",
        &["fuzztla", "enabled_overflow"],
    ),
    (
        "crates/gen/src/pipeline/types",
        &[
            "evaluation_order",
            "value_order",
            "connected_components",
            "union_staging",
            "lazy_sets",
            "membership",
            "membership_eval",
            "membership_kinds",
            "stored_sets",
            "trace_validation",
            "quantifier_bounds",
            "sorted_domains",
            "hostile_text",
            "lazy_filter_errors",
        ],
    ),
    (
        "crates/gen/src/pipeline/specialize/value",
        &[
            "composition_places",
            "lazy_apply",
            "argument_order",
            "lazy_filter_errors",
            "isfiniteset_order",
            "seq_emptiness",
        ],
    ),
    (
        "crates/gen/src/pipeline/specialize/builtin",
        &[
            "tlcget_keys",
            "assert_error_text",
            "tlc_module_errors",
            "maps",
            "bag_dispatch",
            "op_error_class",
        ],
    ),
    (
        "crates/gen/src/pipeline/specialize/varying",
        &["op_error_class"],
    ),
    (
        "crates/gen/src/pipeline/specialize/apply",
        &["op_error_class"],
    ),
    (
        "crates/gen/src/pipeline/lower/walk/varying",
        &["op_error_class"],
    ),
    (
        "crates/gen/src/pipeline/specialize/sets",
        &[
            "function_sets",
            "record_order",
            "lazy_subset_nonset",
            "quantifier_bounds",
            "sorted_domains",
            "filtered_init",
            "lazy_union",
            "lazy_filter_errors",
            "runtime_class_sets",
        ],
    ),
    (
        "crates/gen/src/pipeline/lower/decode",
        &["hostile_text", "strict_text", "trace_validation"],
    ),
    ("crates/gpu/", ENGINE_TESTS),
    ("crates/host/", &["stop_counts", "symmetry_storage"]),
    (
        "crates/host/src/dfid",
        &["dfid", "tlcget_modes", "check_order", "stop_totals"],
    ),
    (
        "crates/host/src/rt",
        &["runtime_effects", "print_order", "tlcget_keys"],
    ),
    (
        "crates/host/src/generated",
        &["emitted_stop", "trace_rebuild", "replay_raise"],
    ),
    (
        "crates/host/src/fair",
        &["liveness_atoms", "view_liveness", "symmetry_liveness"],
    ),
    (
        "crates/host/src/lib",
        &["first_stop", "invariant_replay", "stop_totals"],
    ),
    (
        "crates/host/src/check_order",
        &["init_check_order", "check_order", "check_order_table"],
    ),
    (
        "crates/host/src/search",
        &[
            "allocation",
            "check_order",
            "continue_invariants",
            "dense_bitmap",
            "effect_order",
            "first_failure",
            "first_stop",
            "full_table",
            "invariant_replay",
            "print_order",
            "pruned_invariant",
            "same_level",
            "stop_totals",
            "table_growth_order",
        ],
    ),
    (
        "crates/host/src/init_order",
        &["init_tlc_order", "init_check_order", "init_order"],
    ),
    (
        "crates/host/src/liveness",
        &["liveness_atoms", "liveness_after_stop"],
    ),
    (
        "crates/host/src/simulate",
        &[
            "tlc_seed",
            "sim_effects",
            "tlcget_modes",
            "sim_order",
            "sim_stats",
        ],
    ),
    (
        "crates/host/src/trace",
        &["trace_validation", "invariant_replay", "trace_rebuild"],
    ),
    (
        "crates/host/src/compiled",
        &["emitted_stop", "trace_rebuild", "replay_raise"],
    ),
    (
        "crates/host/src/storage",
        &[
            "allocation",
            "dense_bitmap",
            "fixed_table",
            "full_table",
            "table_growth_order",
        ],
    ),
    ("crates/host/src/spill", &["full_table"]),
    ("crates/intern/", &["intern_order"]),
    ("crates/intern/src/gm", &["op_error_class"]),
    ("crates/intern/src/arena", &["intern_unlift", "allocation"]),
    // the arena's side of the value crate's canonical operators and printing
    (
        "crates/intern/src/canon",
        &[
            "intern_unlift",
            "maps",
            "bag_dispatch",
            "record_order",
            "sorted_domains",
            "trace_validation",
        ],
    ),
    ("crates/intern/src/value", VALUES),
    ("crates/interp/", &["tier0_values", "interp_recursion_ops"]),
    (
        "crates/interp/src/action",
        &[
            "assigned",
            "composition",
            "composition_places",
            "multiplicity",
            "let_effects",
            "startup",
        ],
    ),
    (
        "crates/interp/src/builtins",
        &[
            "bag_dispatch",
            "startup",
            "tlcget_keys",
            "tlc_module_errors",
            "assert_error_text",
            "lazy_set_ops",
        ],
    ),
    ("crates/interp/src/cbor", &["cbor"]),
    (
        "crates/interp/src/check",
        &[
            "first_failure",
            "dfid",
            "lazy_filter_errors",
            "lasso_recovery",
            "tool_answers",
        ],
    ),
    (
        "crates/tlc-value/src/diagnostic",
        &["assert_error_text", "tlc_module_errors"],
    ),
    (
        "crates/interp/src/eval",
        &[
            "bag_dispatch",
            "evaluation_order",
            "value_order",
            "lazy_apply",
            "membership",
            "membership_eval",
            "membership_kinds",
            "stored_sets",
            "trace_validation",
            "quantifier_bounds",
            "sorted_domains",
            "hostile_text",
            "lazy_filter_errors",
            "lazy_set_ops",
            "let_effects",
        ],
    ),
    (
        "crates/interp/src/check/recovery",
        &["init_error_totals", "trace_end"],
    ),
    ("crates/abi/src/trace_recovery", &["trace_end"]),
    ("crates/interp/src/eval/lazy", &["init_error_totals"]),
    ("crates/interp/src/eval/made", &["init_error_totals"]),
    (
        "crates/interp/src/finalize",
        &[
            "startup_effects",
            "interacting_failures",
            "record_order",
            "trace_end",
        ],
    ),
    (
        "crates/interp/src/fingerprint",
        &["record_order", "fingerprint", "value_fingerprints"],
    ),
    ("crates/tlc-value/src/formats", VALUES),
    (
        "crates/tlc-value/src/file",
        &["startup_effects", "runtime_effects", "speculative"],
    ),
    (
        "crates/tlc-value/src/tlc_ext",
        &["fingerprint", "lazy_fingerprint"],
    ),
    ("crates/interp/src/java", RECORDS),
    ("crates/interp/src/java", &["startup_effects"]),
    ("src/report/dump", &["startup_effects"]),
    ("src/cache", &["continue_invariants", "warm_cache"]),
    ("crates/interp/src/level", &["level_bounds", "tlc_eval"]),
    (
        "crates/interp/src/live",
        &[
            "skipped_liveness",
            "property_instances",
            "lasso_recovery",
            "liveness_schedule",
        ],
    ),
    (
        "crates/interp/src/load",
        &[
            "fresh_constants",
            "startup_scope",
            "property_setup",
            "copied_operators",
        ],
    ),
    (
        "crates/interp/src/startup",
        &[
            "config_props",
            "property_setup",
            "startup",
            "startup_checks",
            "startup_effects",
            "startup_errors",
            "startup_scope",
        ],
    ),
    (
        "crates/interp/src/snapshot",
        &["startup", "startup_effects"],
    ),
    (
        "crates/interp/src/constraints",
        &["check_order", "constraint_errors"],
    ),
    (
        "crates/interp/src/early",
        &["check_order", "constraint_errors", "evaluation_order"],
    ),
    (
        "crates/interp/src/diag",
        &["continue_invariants", "possible_dump"],
    ),
    (
        "crates/interp/src/diagnostic",
        &[
            "assert_error_text",
            "init_error_totals",
            "tlc_module_errors",
        ],
    ),
    ("crates/interp/src/render", RECORDS),
    (
        "crates/interp/src/execution",
        &["tlcget_keys", "tlcget_modes"],
    ),
    ("crates/interp/src/memory", &["allocation"]),
    ("crates/interp/src/par", &["lazy_filter_errors", "startup"]),
    (
        "crates/interp/src/simulate",
        &["sim_effects", "tlc_seed", "tlcget_modes", "tool_answers"],
    ),
    ("crates/interp/src/tlc_bin", RECORDS),
    ("crates/interp/src/tlc_eval", &["tlc_eval"]),
    (
        "crates/interp/src/uses",
        &["liveness_schedule", "init_effects", "lasso_recovery"],
    ),
    ("crates/interp/src/value", VALUES),
    ("crates/interp/tests/specs/", VALUES),
    ("crates/lir/", ENGINE_TESTS),
    (
        "crates/lir/src/pruned",
        &["pruned_invariant", "pruned_encoding"],
    ),
    ("crates/metal/", ENGINE_TESTS),
    (
        "crates/modules/",
        &[
            "chi_square_boundary",
            "config_props",
            "connected_components",
            "bag_dispatch",
            "standard_replacement",
            "java_folds",
        ],
    ),
    ("crates/pcal/", &["startup_errors"]),
    ("crates/ptx/", ENGINE_TESTS),
    ("crates/ptx/fixtures/", &["liveness_atoms"]),
    (
        "crates/sema/",
        &["operator_scope", "instance_refs", "copied_operators"],
    ),
    ("crates/sema/src/actions", &["action_split", "primed_split"]),
    ("crates/sema/src/cfg", &["config_props", "property_setup"]),
    (
        "crates/sema/src/evaluation",
        &["argument_order", "isfiniteset_order"],
    ),
    ("crates/sema/src/jvm", &["jvm_properties"]),
    (
        "crates/sema/src/let_instance",
        &[
            "let_instance_params",
            "local_instance",
            "let_instance_java",
            "copied_operators",
        ],
    ),
    (
        "crates/sema/src/level",
        &["level_bounds", "constant_subscript", "tlc_eval"],
    ),
    (
        "crates/sema/src/liveness",
        &["temporal_shape", "property_names"],
    ),
    ("crates/sema/src/order", &["startup_scope", "hostile_text"]),
    (
        "crates/sema/src/overrides",
        &["overrides", "local_instance", "copied_operators"],
    ),
    (
        "crates/sema/src/symmetry",
        &["symmetry_factors", "symmetry_sets"],
    ),
    (
        "crates/interp/src/check/symmetry",
        &["symmetry_factors", "symmetry_sets", "view_symmetry_cmp"],
    ),
    (
        "crates/sema/src/binding",
        &[
            "spec_conjuncts",
            "property_instances",
            "instance_enabled",
            "parameterized_enabled",
            "overrides",
            "standard_replacement",
            "startup_scope",
        ],
    ),
    (
        "crates/sema/src/resolve/fresh",
        &["instance_enabled", "parameterized_enabled"],
    ),
    ("crates/store/", &["symmetry_storage", "full_table"]),
    ("crates/store/src/dense", &["dense_bitmap"]),
    (
        "crates/store/src/fp",
        &["fixed_table", "table_growth_order", "fingerprint"],
    ),
    ("crates/store/src/memory", &["allocation"]),
    (
        "crates/syntax/",
        &[
            "surrogates",
            "shadowing",
            "strict_text",
            "cfg_reading",
            "copied_operators",
        ],
    ),
    (
        "crates/tableau/",
        &["tableau_constants", "temporal_shape", "liveness_schedule"],
    ),
    (
        "crates/tableau/src/product",
        &[
            "liveness_atoms",
            "liveness_after_stop",
            "view_liveness",
            "symmetry_liveness",
        ],
    ),
    ("crates/trace/", &["trace_validation", "trace_rebuild"]),
    ("crates/trace/src/row", &["emitted_stop", "replay_raise"]),
    (
        "crates/tlc-value/",
        &[
            "value_fingerprints",
            "membership",
            "membership_eval",
            "membership_kinds",
        ],
    ),
    // the object model's admission into the canonical core
    (
        "crates/tlc-value/src/canon",
        &["value_order", "intern_order", "intern_unlift"],
    ),
    (
        "crates/tlc-value/src/lib",
        &["hostile_text", "trace_validation"],
    ),
    (
        "crates/value/",
        &[
            "value_order",
            "intern_order",
            "membership",
            "membership_kinds",
        ],
    ),
    ("crates/value/src/bmp", RECORDS),
    (
        "crates/value/src/canon",
        &[
            "intern_order",
            "made_strings",
            "intern_unlift",
            "value_order",
            "record_order",
            "sorted_domains",
            "maps",
            "bag_dispatch",
            "op_error_class",
        ],
    ),
    ("crates/value/src/canon/fmt", RECORDS),
    ("crates/value/src/text", RECORDS),
    ("crates/tlc-value/src/cbor", &["cbor"]),
    ("crates/tlc-value/src/draw", &["shared_draws", "tlc_seed"]),
    ("crates/value/src/error", &["lazy_filter_errors"]),
    (
        "crates/value/src/kind",
        &["membership_kinds", "runtime_class_sets"],
    ),
    (
        "crates/value/src/lib",
        &["hostile_text", "trace_validation"],
    ),
    (
        "crates/tlc-value/src/list",
        &["record_order", "interval_sizes", "observed_sizes"],
    ),
    ("crates/tlc-value/src/memory", &["allocation"]),
    (
        "crates/tlc-value/src/obligation",
        &["lazy_filter_errors", "lazy_fingerprint", "lazy_union"],
    ),
    (
        "crates/tlc-value/src/order",
        &["record_order", "value_order"],
    ),
    (
        "crates/tlc-value/src/bags",
        &["bag_dispatch", "evaluation_order"],
    ),
    (
        "crates/tlc-value/src/stdlib",
        &[
            "evaluation_order",
            "lazy_apply",
            "overrides",
            "sorted_domains",
        ],
    ),
    ("crates/tlc-value/src/runtime", VALUES),
    ("crates/tlc-value/src/runtime", &["lazy_state_text"]),
    ("crates/tlc-value/src/val", VALUES),
    ("crates/tlc-value/src/val", &["lazy_set_ops"]),
    ("specs/", &["first_failure"]),
    (
        "specs/regress/",
        &[
            "first_failure",
            "stop_counts",
            "successor_order",
            "liveness_atoms",
            "primed_split",
            "symmetry_liveness",
            "view_liveness",
        ],
    ),
    ("specs/regress/Lift", &["intern_unlift"]),
    ("specs/regress/RuntimeErrorPrint", &["trace_rebuild"]),
    ("specs/regress/SameLevel", &["same_level"]),
    ("specs/regress/Sym", &["view_symmetry_cmp", "bag_dispatch"]),
    ("specs/regress/Unlift", &["intern_unlift"]),
    ("src/", &["startup_checks", "exit_codes"]),
    (
        "src/report",
        &[
            "hostile_text",
            "record_order",
            "trace_validation",
            "runtime_effects",
            "first_stop",
            "stop_cause",
            "stop_totals",
            "stop_order_totals",
            "replay_raise",
            "after_run",
            "interacting_failures",
            "possible_dump",
            "tool_answers",
        ],
    ),
    ("src/main", DISPATCH),
    ("src/dispatch", DISPATCH),
    (
        "src/tier0",
        &["print_order", "speculative", "tier0_race", "tier0_values"],
    ),
    (
        "src/request",
        &["possible_dump", "property_setup", "startup_errors"],
    ),
    (
        "src/device",
        &["emitted_stop", "speculative", "trace_rebuild"],
    ),
    ("src/gen", &["generator_record"]),
    ("src/tlc", &["tlcget_keys", "tlcget_modes", "tlc_seed"]),
    (
        "src/runner",
        &[
            "emitted_stop",
            "trace_rebuild",
            "tier0_race",
            "view_symmetry_cmp",
            "intern_order",
            "pruned_invariant",
        ],
    ),
    (SUITE, SHARED_TESTS),
    ("tests/soundness_audit/fixtures/", &["hostile_text"]),
    ("tests/soundness_audit/support.rs", SHARED_TESTS),
    (
        "tests/specs/",
        &[
            "effect_order",
            "lazy_sets",
            "first_stop",
            "emitted_stop",
            "tier0_race",
        ],
    ),
    ("tests/specs/FamilyCut", &["trace_rebuild"]),
    ("tests/specs/Quant", &["quantifier_bounds"]),
    ("tests/specs/review/StartupEffects", &["let_instance_java"]),
    ("tests/specs/tlc_ints/", &["multiplicity"]),
    ("tests/support/", SHARED_TESTS),
];

struct Inventory {
    root: PathBuf,
    modules: BTreeMap<String, String>,
}

impl Inventory {
    fn load(root: &Path) -> Result<Self> {
        let mut modules = BTreeMap::new();
        let source = fs::read_to_string(root.join(SUITE))?;
        for item in syn::parse_file(&source)?.items {
            let Item::Mod(module) = item else { continue };
            let name = module.ident.to_string();
            let path = module
                .attrs
                .iter()
                .find(|attr| attr.path().is_ident("path"))
                .ok_or_else(|| eyre!("missing audit path for {name}"))?;
            let syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(path),
                ..
            }) = &path.meta.require_name_value()?.value
            else {
                bail!("invalid audit path for {name}");
            };
            let path = format!("tests/{}", path.value());
            let file = root.join(&path);
            let text = fs::read_to_string(&file)
                .wrap_err_with(|| format!("cannot read audit module {name} at {path}"))?;
            let tokens = text
                .parse()
                .map_err(|e| eyre!("cannot tokenize {path}: {e}"))?;
            check_fixtures(root, &file, tokens)?;
            if !matches!(name.as_str(), "support" | "harness") {
                ensure!(
                    modules.insert(path.clone(), name).is_none(),
                    "duplicate audit path {path}"
                );
            }
        }
        ensure!(!modules.is_empty(), "empty soundness audit inventory");
        let declared: BTreeSet<_> = modules.values().map(String::as_str).collect();
        ensure!(declared.len() == modules.len(), "duplicate audit module");
        // deleting only a declaration must not silently remove coverage
        for entry in fs::read_dir(root.join("tests/soundness_audit"))? {
            let path = entry?.path();
            if path.extension().is_some_and(|ext| ext == "rs") && !path.ends_with("support.rs") {
                let name = path.file_stem().unwrap().to_string_lossy();
                let relative = format!("tests/soundness_audit/{name}.rs");
                ensure!(
                    modules
                        .get(&relative)
                        .is_some_and(|declared| declared == &name),
                    "missing or mismatched audit declaration for {relative}"
                );
            }
        }
        let mapped = RULES
            .iter()
            .flat_map(|(_, names)| names.iter().copied())
            .collect::<BTreeSet<_>>();
        ensure!(
            mapped == declared,
            "unknown audit modules {:?}, unmapped audit modules {:?}",
            mapped.difference(&declared),
            declared.difference(&mapped)
        );
        Ok(Self {
            root: root.to_owned(),
            modules,
        })
    }

    /// The audit module `path` is a source of, either its own file or one in its directory
    fn module_of(&self, path: &str) -> Option<&str> {
        Path::new(path)
            .ancestors()
            .filter(|_| path.ends_with(".rs"))
            .find_map(|p| self.modules.get(p.with_extension("rs").to_str()?))
            .map(String::as_str)
    }

    fn select<'a>(&self, paths: impl IntoIterator<Item = Change<'a>>) -> Result<BTreeSet<&str>> {
        let mut selected = BTreeSet::new();
        for change in paths {
            let (Change::Present(path) | Change::Deleted(path)) = change;
            if let Some(name) = self.module_of(path) {
                selected.insert(name);
                continue;
            }
            if path.ends_with(".md") {
                continue;
            }
            if matches!(change, Change::Present(_))
                && FIXTURES.iter().any(|prefix| path.starts_with(prefix))
            {
                ensure!(
                    self.root.join(path).is_file(),
                    "missing audit fixture {path}"
                );
            }
            // a file can affect both its subsystem and a more specific operation
            let mut matched = false;
            for &(prefix, names) in RULES {
                if path.starts_with(prefix) {
                    selected.extend(names.iter().copied());
                    matched = true;
                }
            }
            // standalone models and proofs do not change the runtime
            if path.starts_with("formal/") && !path.ends_with(".rs") {
                continue;
            }
            if matched || matches!(change, Change::Deleted(_)) {
                continue;
            }
            if path.starts_with("tests/soundness_audit/") {
                bail!("unknown audit path {path:?}");
            } else if ![
                ".github/",
                "docs/",
                "xtask/",
                "scripts/",
                "npm/",
                "packaging/",
                "assets/",
                "results/",
                "skills/",
                "model/",
                "tests/",
            ]
            .iter()
            .any(|prefix| path.starts_with(prefix))
                && !matches!(
                    path,
                    ".gitignore"
                        | ".gitattributes"
                        | "action.yml"
                        | "LICENSE"
                        | "clippy.toml"
                        | "justfile"
                        | ".cargo/config.toml"
                )
            {
                bail!("unmapped audit path {path:?}");
            }
        }
        Ok(selected)
    }
}

fn needs_parity(change: &Change<'_>) -> bool {
    let (Change::Present(path) | Change::Deleted(path)) = change;
    ["crates/lir/src/rust_emit", "crates/gen/src/pipeline/"]
        .iter()
        .any(|prefix| path.starts_with(prefix))
}

pub(crate) fn run(root: &Path, base: &str, run_parity: bool) -> Result<()> {
    let inventory = Inventory::load(root)?;
    let output = Command::new("git")
        .current_dir(root)
        .args([
            "diff",
            "--name-status",
            "--no-renames",
            "-z",
            "--end-of-options",
            base,
            "HEAD",
            "--",
        ])
        .output()?;
    ensure!(
        output.status.success(),
        "git diff failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let paths = String::from_utf8(output.stdout)?;
    let changes = changes(&paths)?;
    let selected = inventory.select(changes.iter().copied())?;
    if run_parity && changes.iter().any(needs_parity) {
        eprintln!("note: the parity suites {}", SuiteEngines::NOT_REQUIRED);
        for (package, test) in [
            ("warpspec-gen", "pipeline_specialize"),
            ("warpspec-gen", "pipeline_e2e"),
            ("warpspec", "pipeline_cli"),
        ] {
            let mut cmd = Command::new("cargo");
            cmd.current_dir(root).args(["test", "--locked"]);
            if let Ok(profile) = std::env::var("WARPSPEC_CARGO_PROFILE") {
                let profile = profile.trim();
                if !profile.is_empty() {
                    cmd.args(["--profile", profile]);
                }
            }
            let status = cmd
                .args(["-p", package, "--test", test])
                .args(SuiteEngines::without_require(SuiteEngines::asks_for_rustc()))
                .stdout(std::process::Stdio::from(std::io::stderr()))
                .status()?;
            ensure!(status.success(), "{test} failed");
        }
    }
    for name in selected {
        println!("{name}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    // evaluation spans the shared value regressions as well as function and bag dispatch
    const MAX_OWNER_MODULES: usize = 17;

    #[test]
    fn shared_owners_select_their_regressions() {
        let inventory = inventory();
        for (path, module) in [
            ("crates/abi/src/packed.rs", "trace_rebuild"),
            ("crates/abi/src/trace_recovery.rs", "replay_raise"),
            ("crates/abi/src/effect_gate.rs", "startup_effects"),
            ("crates/abi/src/check_order.rs", "first_stop"),
            ("crates/modules/tlapm/TLAPS.tla", "config_props"),
            ("crates/gen/src/pipeline/mod.rs", "intern_order"),
            ("crates/gen/src/pipeline/schema.rs", "view_symmetry_cmp"),
            ("crates/sema/src/actions.rs", "action_split"),
            ("crates/sema/src/overrides.rs", "overrides"),
            ("crates/sema/src/let_instance.rs", "let_instance_params"),
            ("crates/sema/src/liveness.rs", "temporal_shape"),
            ("crates/tlc-value/src/cbor.rs", "cbor"),
            ("crates/tlc-value/src/cbor/runtime.rs", "cbor"),
            ("crates/tableau/src/product.rs", "liveness_atoms"),
            ("crates/gen/src/pipeline/mod.rs", "let_effects"),
            (
                "crates/gen/src/pipeline/analysis/shape.rs",
                "lazy_filter_errors",
            ),
            ("crates/gen/src/pipeline/analysis/shape.rs", "lazy_apply"),
            ("crates/gen/src/pipeline/analysis/shape.rs", "hostile_text"),
            ("crates/sema/src/order.rs", "hostile_text"),
            ("crates/gen/src/lib.rs", "let_effects"),
            (
                "crates/gen/src/pipeline/specialize/action.rs",
                "lazy_filter_errors",
            ),
            ("crates/interp/src/action.rs", "let_effects"),
            ("crates/interp/src/check.rs", "lazy_filter_errors"),
            ("crates/interp/src/eval.rs", "let_effects"),
            ("crates/interp/src/par.rs", "lazy_filter_errors"),
            ("crates/value/src/error.rs", "lazy_filter_errors"),
            ("src/main.rs", "let_effects"),
            ("crates/host/src/dfid.rs", "tlcget_modes"),
            ("crates/host/src/rt.rs", "runtime_effects"),
            ("crates/host/src/generated.rs", "emitted_stop"),
            ("crates/host/src/fair.rs", "liveness_atoms"),
            ("crates/host/src/lib.rs", "first_stop"),
            ("crates/host/src/search/row.rs", "first_stop"),
            ("src/report.rs", "hostile_text"),
            ("src/main.rs", "runtime_effects"),
            ("src/report.rs", "stop_totals"),
            ("src/runner/jit.rs", "trace_rebuild"),
        ] {
            let selected = inventory.select([Change::Present(path)]).unwrap();
            assert!(selected.contains(module), "{path}: {selected:?}");
            assert!(selected.len() <= MAX_OWNER_MODULES, "{path}: {selected:?}");
        }
    }

    #[test]
    fn shared_search_and_evaluation_paths_reach_their_regressions() {
        let inventory = inventory();
        for (path, expected) in [
            ("crates/interp/src/action.rs", &["startup"][..]),
            ("crates/interp/src/par.rs", &["startup"]),
            (
                "crates/interp/src/java.rs",
                &["startup_effects", "hostile_text", "trace_validation"],
            ),
            (
                "crates/interp/src/java/values.rs",
                &["startup_effects", "hostile_text", "trace_validation"],
            ),
            (
                "crates/interp/src/java/tlc_ext.rs",
                &["startup_effects", "hostile_text", "trace_validation"],
            ),
            ("src/report/dump.rs", &["startup_effects"]),
            (
                "crates/interp/src/builtins.rs",
                &["startup", "bag_dispatch"],
            ),
            ("crates/interp/src/eval/function.rs", &["bag_dispatch"]),
            ("crates/interp/src/eval.rs", &["bag_dispatch"]),
            (
                "crates/gen/src/pipeline/analysis/infer.rs",
                &["continue_invariants"],
            ),
            (
                "crates/gen/src/pipeline/analysis/shape.rs",
                &["continue_invariants"],
            ),
            ("src/cache/key.rs", &["continue_invariants", "warm_cache"]),
            ("crates/interp/src/check/store.rs", &["first_failure"]),
            (
                "crates/interp/src/check/recovery/init.rs",
                &["init_error_totals"],
            ),
            ("crates/interp/src/diagnostic.rs", &["init_error_totals"]),
            ("crates/interp/src/eval/lazy.rs", &["init_error_totals"]),
            ("crates/interp/src/eval/made.rs", &["init_error_totals"]),
            (
                "crates/interp/src/check/witness/path.rs",
                &["first_failure"],
            ),
            ("crates/interp/src/check/expand.rs", &["first_failure"]),
            ("crates/interp/src/check/dfid.rs", &["first_failure"]),
            ("crates/interp/src/check/judge.rs", &["first_failure"]),
            (
                "crates/gen/src/pipeline/specialize/guard.rs",
                &["multiplicity", "liveness_atoms", "enabled_overflow"],
            ),
            (
                "crates/gen/src/pipeline/lower/walk.rs",
                &["multiplicity", "liveness_atoms", "enabled_overflow"],
            ),
        ] {
            for change in [Change::Present(path), Change::Deleted(path)] {
                let selected = inventory.select([change]).unwrap();
                for module in expected {
                    assert!(
                        selected.contains(module),
                        "{path} missing {module}: {selected:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn split_directories_keep_their_regressions() {
        let inventory = inventory();
        for (path, expected) in [
            (
                "crates/interp/src/java/file_write.rs",
                &["startup_effects", "hostile_text"][..],
            ),
            (
                "crates/interp/src/builtins/tlc_get.rs",
                &["tlcget_keys", "tlc_module_errors"],
            ),
            (
                "crates/interp/src/startup/checks.rs",
                &["property_setup", "startup_checks", "startup_errors"],
            ),
            (
                "crates/interp/src/simulate/evidence.rs",
                &["sim_effects", "tlc_seed"],
            ),
            (
                "crates/lir/src/rust_emit/literal.rs",
                &["hostile_text", "generator_record"],
            ),
            (
                "crates/lir/src/build/switch.rs",
                &["trace_rebuild", "emitted_stop"],
            ),
            (
                "crates/abi/src/wire/claim/admission.rs",
                &["stop_counts", "stop_totals"],
            ),
            ("crates/abi/src/wire/stop.rs", &["stop_cause", "first_stop"]),
            (
                "crates/trace/src/row/replay.rs",
                &["replay_raise", "trace_rebuild"],
            ),
            (
                "crates/trace/src/search/ordered.rs",
                &["trace_validation", "trace_rebuild"],
            ),
            (
                "crates/host/src/trace/recovery.rs",
                &["invariant_replay", "trace_rebuild"],
            ),
            (
                "crates/host/src/generated/claims.rs",
                &["emitted_stop", "replay_raise"],
            ),
            (
                "crates/host/src/storage.rs",
                &["allocation", "fixed_table", "full_table"],
            ),
            ("crates/cuda/src/search/compact.rs", ENGINE_TESTS),
            ("crates/metal/src/bfs/device.rs", ENGINE_TESTS),
            ("crates/ptx/src/live/product/lasso.rs", ENGINE_TESTS),
            (
                "crates/gen/src/pipeline/lower/symmetry/packed.rs",
                &["successor_order"],
            ),
            (
                "crates/gen/src/pipeline/symmetry.rs",
                &["symmetry_factors", "symmetry_sets", "view_symmetry_cmp"],
            ),
            (
                "crates/gen/src/pipeline/lower/symmetry/guard.rs",
                &["symmetry_factors", "symmetry_storage"],
            ),
            ("crates/sema/src/symmetry.rs", &["symmetry_factors"]),
            (
                "crates/interp/src/check/symmetry.rs",
                &["symmetry_factors", "view_symmetry_cmp"],
            ),
            (
                "src/dispatch/policy.rs",
                &["tier0_race", "speculative", "startup_effects"],
            ),
            ("src/dispatch/warm.rs", &["print_order", "let_effects"]),
            (
                "src/report/render/tlc.rs",
                &["hostile_text", "stop_order_totals"],
            ),
            ("src/cache/lease.rs", &["warm_cache"]),
            ("src/tier0.rs", &["tier0_race", "tier0_values"]),
        ] {
            assert!(root().join(path).is_file(), "{path} moved");
            for change in [Change::Present(path), Change::Deleted(path)] {
                let selected = inventory.select([change]).unwrap();
                for module in expected {
                    assert!(
                        selected.contains(module),
                        "{path} missing {module}: {selected:?}"
                    );
                }
                assert!(selected.len() <= MAX_OWNER_MODULES, "{path}: {selected:?}");
            }
        }
    }

    /// Every Rust file below `dir`, relative to the checkout
    fn sources(dir: &str, out: &mut Vec<String>) {
        for entry in fs::read_dir(root().join(dir)).unwrap() {
            let entry = entry.unwrap();
            let path = format!("{dir}/{}", entry.file_name().into_string().unwrap());
            if entry.file_type().unwrap().is_dir() {
                sources(&path, out);
            } else if path.ends_with(".rs") {
                out.push(path);
            }
        }
    }

    #[test]
    fn a_submodule_selects_all_its_parent_does() {
        let inventory = inventory();
        let mut files = Vec::new();
        sources("src", &mut files);
        for entry in fs::read_dir(root().join("crates")).unwrap() {
            let src = format!(
                "crates/{}/src",
                entry.unwrap().file_name().into_string().unwrap()
            );
            if root().join(&src).is_dir() {
                sources(&src, &mut files);
            }
        }
        let select = |path: &str| inventory.select([Change::Present(path)]).unwrap();
        let mut submodules = 0;
        for file in &files {
            let parent = format!("{}.rs", file.rsplit_once('/').unwrap().0);
            if !root().join(&parent).is_file() {
                continue;
            }
            submodules += 1;
            let (parent_set, own) = (select(&parent), select(file));
            assert!(
                parent_set.is_subset(&own),
                "{file} misses {:?} of {parent}",
                parent_set.difference(&own)
            );
        }
        assert!(submodules > 300, "only {submodules} submodules read");
    }

    #[test]
    fn a_nested_audit_source_selects_its_module() {
        let inventory = inventory();
        let path = "tests/soundness_audit/lazy_apply/stored.rs";
        for change in [Change::Present(path), Change::Deleted(path)] {
            assert_eq!(inventory.select([change]).unwrap(), ["lazy_apply"].into());
        }
        let orphan = "tests/soundness_audit/bogus/stored.rs";
        let error = inventory.select([Change::Present(orphan)]).unwrap_err();
        assert!(error.to_string().contains(orphan));
    }

    #[test]
    fn no_source_rule_stops_at_a_file_extension() {
        for (prefix, _) in RULES {
            let source = prefix.starts_with("src/") || prefix.contains("/src/");
            assert!(
                !(source && prefix.ends_with(".rs")),
                "{prefix} would miss its directory once the module is split"
            );
        }
    }

    #[test]
    fn every_selected_prefix_has_a_runnable_test() {
        let inventory = inventory();
        let emitted = inventory
            .select(RULES.iter().map(|(path, _)| Change::Deleted(path)))
            .unwrap();
        for (path, name) in &inventory.modules {
            assert!(emitted.contains(name.as_str()), "no selector for {name}::");
            let file = syn::parse_file(&fs::read_to_string(root().join(path)).unwrap()).unwrap();
            assert!(
                file.items.iter().any(|item| matches!(item, Item::Fn(f)
                if f.attrs.iter().any(|a| a.path().is_ident("test"))
                && !f.attrs.iter().any(|a| a.path().is_ident("ignore")))),
                "no runnable test for {name}:: in {path}"
            );
        }
    }

    #[test]
    fn generator_changes_require_both_parity_suites() {
        for path in [
            "crates/lir/src/rust_emit.rs",
            "crates/lir/src/rust_emit/runner.rs",
            "crates/gen/src/pipeline/types.rs",
            "crates/gen/src/pipeline/schema.rs",
            "crates/gen/src/pipeline/mod.rs",
            "crates/gen/src/pipeline/lower/walk.rs",
            "crates/gen/src/pipeline/analysis/infer.rs",
            "crates/gen/src/pipeline/specialize/guard.rs",
            "crates/gen/src/pipeline/core_ir/verify.rs",
            "crates/gen/src/pipeline/symmetry.rs",
        ] {
            assert!(needs_parity(&Change::Present(path)));
            assert!(needs_parity(&Change::Deleted(path)));
        }
        for path in [
            "README.md",
            "crates/lir/src/opt.rs",
            "crates/gen/src/lib.rs",
        ] {
            assert!(!needs_parity(&Change::Present(path)), "{path}");
        }
    }

    #[test]
    fn every_declared_module_has_a_rule_and_an_exact_file_match() {
        let inventory = inventory();
        let mut reached = BTreeSet::new();
        let mut reached_from_source = BTreeSet::new();
        for &(prefix, names) in RULES {
            let (dir, stem) = prefix.rsplit_once('/').unwrap_or(("", prefix));
            let example = fs::read_dir(root().join(dir))
                .unwrap()
                .map(|entry| entry.unwrap().file_name().into_string().unwrap())
                .find(|file| file.starts_with(stem) && !file.ends_with(".md"))
                .unwrap_or_else(|| panic!("no file for {prefix}"));
            let relative = format!("{prefix}{}", &example[stem.len()..]);
            let selected = inventory.select([Change::Deleted(&relative)]).unwrap();
            let is_source = (prefix.starts_with("src/")
                || prefix.starts_with("crates/")
                || prefix == "Cargo."
                || prefix == "build.rs")
                && !prefix.contains("/tests/")
                && !prefix.contains("/fixtures/");
            for &name in names {
                assert!(selected.contains(name), "{prefix} did not select {name}");
                reached.insert(name);
                if is_source {
                    reached_from_source.insert(name);
                }
            }
        }
        let all_declared: BTreeSet<&str> = inventory.modules.values().map(String::as_str).collect();
        assert_eq!(reached, all_declared);
        let mut expected_from_source = all_declared;
        expected_from_source.remove("unfiltered_guard");
        assert_eq!(reached_from_source, expected_from_source);
        // the generator and interpreter share value and record semantics
        for path in [
            "crates/gen/src/pipeline/types.rs",
            "crates/interp/src/eval.rs",
        ] {
            let selected = inventory.select([Change::Present(path)]).unwrap();
            for &name in VALUES {
                assert!(selected.contains(name), "{path} missing {name}");
            }
        }
        for (file, name) in &inventory.modules {
            assert_eq!(
                inventory.select([Change::Present(file)]).unwrap(),
                BTreeSet::from([name.as_str()])
            );
        }
    }

    #[test]
    fn shared_inputs_select_focused_regressions_on_both_sides_of_a_rename() {
        let inventory = inventory();
        for (path, name) in [
            ("tests/support/harness.rs", "symmetry_storage"),
            ("tests/soundness_audit/support.rs", "let_effects"),
            (SUITE, "unfiltered_guard"),
            ("tests/specs/tlc/LaterFalse.tla", "emitted_stop"),
            ("specs/regress/SplitPrime.cfg", "primed_split"),
            (
                "tests/soundness_audit/fixtures/non_name_fields.vos",
                "hostile_text",
            ),
            ("crates/value/src/bmp.rs", "hostile_text"),
            ("crates/value/src/text.rs", "trace_validation"),
            ("crates/value/src/canon/fmt.rs", "trace_validation"),
            ("crates/value/src/canon/order.rs", "intern_order"),
            ("crates/value/src/canon/ops.rs", "intern_unlift"),
            ("crates/value/src/canon/ops.rs", "bag_dispatch"),
            ("crates/intern/src/canon.rs", "trace_validation"),
            ("crates/interp/src/tlc_bin.rs", "trace_validation"),
            ("crates/interp/src/java.rs", "hostile_text"),
            ("crates/gen/src/pipeline/lower/decode.rs", "hostile_text"),
            (
                "crates/gen/src/pipeline/lower/decode.rs",
                "trace_validation",
            ),
            ("crates/gen/src/pipeline/types.rs", "trace_validation"),
            ("src/report.rs", "hostile_text"),
            ("crates/interp/src/eval.rs", "lazy_apply"),
            ("crates/gen/src/pipeline/types.rs", "connected_components"),
            ("crates/sema/src/order.rs", "startup_scope"),
            ("crates/tlc-value/src/val.rs", "membership_eval"),
            ("crates/interp/src/eval.rs", "stored_sets"),
            ("crates/tlc-value/src/formats.rs", "hostile_text"),
            ("crates/gen/src/pipeline/schema/repr.rs", "record_order"),
            ("crates/gen/src/pipeline/types.rs", "quantifier_bounds"),
            ("crates/host/src/trace.rs", "trace_validation"),
        ] {
            for change in [Change::Present(path), Change::Deleted(path)] {
                let selected = inventory.select([change]).unwrap();
                assert!(selected.contains(name), "{path}: {selected:?}");
                assert!(selected.len() <= MAX_OWNER_MODULES, "{path}: {selected:?}");
            }
        }
    }

    #[test]
    fn quantifier_changes_select_expression_and_filtered_init_regressions() {
        let inventory = inventory();
        let path = "crates/gen/src/pipeline/specialize/sets.rs";
        let expected = BTreeSet::from([
            "argument_order",
            "evaluation_order",
            "filtered_init",
            "function_sets",
            "gen_error_class",
            "invariant_order",
            "lazy_filter_errors",
            "lazy_subset_nonset",
            "lazy_union",
            "let_effects",
            "pruned_invariant",
            "quantifier_bounds",
            "record_order",
            "runtime_class_sets",
            "runtime_effects",
            "sorted_domains",
            "successor_order",
        ]);
        for change in [Change::Present(path), Change::Deleted(path)] {
            assert_eq!(inventory.select([change]).unwrap(), expected);
        }
    }

    fn root() -> &'static Path {
        Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap()
    }

    fn inventory() -> Inventory {
        Inventory::load(root()).unwrap()
    }

    #[test]
    fn mixed_runtime_changes_include_all_membership_modules() {
        let inventory = inventory();
        let selected = inventory
            .select(
                [
                    "crates/tlc-value/src/val.rs",
                    "crates/intern/src/value.rs",
                    "crates/interp/src/eval.rs",
                    "crates/tlc-value/src/formats.rs",
                    "crates/gen/src/pipeline/types.rs",
                ]
                .map(Change::Present),
            )
            .unwrap();
        assert_eq!(
            selected,
            BTreeSet::from([
                "bag_dispatch",
                "connected_components",
                "evaluation_order",
                "gen_error_class",
                "hostile_text",
                "intern_order",
                "interp_recursion_ops",
                "invariant_order",
                "lazy_apply",
                "lazy_filter_errors",
                "lazy_set_ops",
                "lazy_sets",
                "let_effects",
                "membership",
                "membership_eval",
                "membership_kinds",
                "quantifier_bounds",
                "sorted_domains",
                "stored_sets",
                "tier0_values",
                "trace_validation",
                "union_staging",
                "value_fingerprints",
                "value_order",
            ])
        );
    }

    #[test]
    fn docs_and_retired_modules_add_no_tests() {
        let inventory = inventory();
        let diff = "D\0old/lib.rs\0D\0tests/soundness_audit/old.rs\0M\0docs/releasing.md\0M\0crates/gen/README.md\0";
        let diff = format!(
            "{diff}A\0formal/example.tla\0A\0formal/example.cfg\0A\0formal/example.lean\0A\0formal/vectors/packed-abi.json\0A\0formal/receipts.tsv\0A\0formal/check-proofs.sh\0"
        );
        assert!(
            inventory
                .select(changes(&diff).unwrap())
                .unwrap()
                .is_empty()
        );
        let diff = format!("{diff}A\0tests/soundness_audit/membership.rs\0");
        assert_eq!(
            inventory.select(changes(&diff).unwrap()).unwrap(),
            BTreeSet::from(["membership"])
        );
        assert!(changes("D\0").is_err());
    }

    #[test]
    fn shared_changes_do_not_hide_unknown_paths() {
        let inventory = inventory();
        for path in [
            "new/lib.rs",
            "formal/lib.rs",
            "crates/new/src/lib.rs",
            "tests/soundness_audit/bogus.rs",
            "tests/soundness_audit/fixtures/missing.vos",
        ] {
            let error = inventory
                .select([Change::Present("src/report.rs"), Change::Present(path)])
                .unwrap_err();
            assert!(error.to_string().contains(path));
        }
    }

    #[test]
    fn a_removed_declaration_cannot_leave_an_unselected_test_file() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        fs::create_dir_all(root.join("tests/soundness_audit")).unwrap();
        fs::write(
            root.join(SUITE),
            r#"#[path = "soundness_audit/sample.rs"] mod sample;"#,
        )
        .unwrap();
        fs::write(root.join("tests/soundness_audit/sample.rs"), "").unwrap();
        fs::write(root.join("tests/soundness_audit/sample_extra.rs"), "").unwrap();
        assert!(
            Inventory::load(root)
                .err()
                .unwrap()
                .to_string()
                .contains("sample_extra.rs")
        );
    }

    #[test]
    fn missing_module_or_fixture_stops_selection() {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path();
        fs::create_dir_all(root.join("tests/soundness_audit")).unwrap();
        fs::write(
            root.join(SUITE),
            r#"#[path = "soundness_audit/sample.rs"] mod sample;"#,
        )
        .unwrap();
        let module = root.join("tests/soundness_audit/sample.rs");
        assert!(
            Inventory::load(root)
                .err()
                .unwrap()
                .to_string()
                .contains("sample.rs")
        );
        for (text, missing) in [
            (
                r#"fn test() { assert_eq!(include_bytes!("fixtures/missing.vos"), b""); }"#,
                "missing.vos",
            ),
            (
                r#"const SPEC: &str = include_str!("../specs/Lost.tla");"#,
                "Lost.tla",
            ),
            (
                r#"const SPEC: &str = "specs/regress/Lost.cfg";"#,
                "Lost.cfg",
            ),
        ] {
            fs::write(&module, text).unwrap();
            assert!(
                Inventory::load(root)
                    .err()
                    .unwrap()
                    .to_string()
                    .contains(missing)
            );
        }
    }

    #[test]
    fn pipeline_and_binding_changes_select_their_audits_and_parity() {
        let inventory = inventory();

        let binding = inventory
            .select([Change::Present("crates/sema/src/binding.rs")])
            .unwrap();
        assert!(binding.contains("standard_replacement"), "{binding:?}");
        assert!(binding.contains("startup_scope"), "{binding:?}");
        assert!(binding.contains("overrides"), "{binding:?}");

        let analysis = inventory
            .select([Change::Present("crates/gen/src/pipeline/analysis/infer.rs")])
            .unwrap();
        assert!(analysis.contains("pruned_invariant"), "{analysis:?}");
        assert!(analysis.contains("runtime_effects"), "{analysis:?}");
        assert!(analysis.contains("property_setup"), "{analysis:?}");

        let lower = inventory
            .select([Change::Present("crates/gen/src/pipeline/lower.rs")])
            .unwrap();
        assert!(lower.contains("successor_order"), "{lower:?}");
        assert!(lower.contains("interval_set_rep"), "{lower:?}");
        assert!(needs_parity(&Change::Present(
            "crates/gen/src/pipeline/lower.rs"
        )));
        assert!(needs_parity(&Change::Present(
            "crates/gen/src/pipeline/schema.rs"
        )));
    }
}
