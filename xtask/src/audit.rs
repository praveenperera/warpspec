//! Map both sides of a change to the audit modules declared by the integration test

use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::process::Command;

use color_eyre::eyre::{Result, bail, ensure, eyre};

// exercise fixture loading, tier selection and storage modes when the harness changes
const SHARED_TESTS: &[&str] = &["let_effects", "symmetry_storage", "unfiltered_guard"];

const RULES: &[(&str, &[&str])] = &[
    (
        "crates/gen/src/shadow",
        &["shadowing", "standard_replacement"],
    ),
    ("crates/gen/src/cbor", &["cbor"]),
    ("crates/gen/src/text", &["hostile_text", "strict_text"]),
    ("crates/gen/src/emit", &["emitted_stop", "trace_rebuild"]),
    ("crates/gen/src/stage", &["union_staging", "lazy_sets"]),
    ("crates/gen/src/act", &["primed_split", "successor_order"]),
    ("crates/gen/src/layout", &["widths", "pruned_encoding"]),
    ("crates/gen/src/view", &["view"]),
    (
        "crates/gen/src/sym",
        &[
            "symmetry_sets",
            "view_symmetry_cmp",
            "intern_order",
            "symmetry_storage",
        ],
    ),
    (
        "crates/gen/src/direct_lir",
        &[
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
    ("crates/gen/src/liveness", &["temporal_shape"]),
    ("crates/gen/", &["invariant_order", "gen_error_class"]),
    (
        "crates/host/src/liveness",
        &["liveness_atoms", "liveness_after_stop"],
    ),
    ("crates/host/src/simulate", &["sim_order", "sim_stats"]),
    ("crates/host/src/trace", &["trace_rebuild"]),
    ("crates/host/src/init_order", &["init_order"]),
    (
        "crates/host/src/explore",
        &["first_failure", "pruned_invariant"],
    ),
    ("crates/host/", &["stop_counts", "symmetry_storage"]),
    ("crates/store/", &["symmetry_storage", "full_table"]),
    ("crates/trace/", &["trace_validation", "trace_rebuild"]),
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
    ("crates/cachefile/", &["tier0_race"]),
    ("crates/interp/", &["tier0_values", "interp_recursion_ops"]),
    ("crates/intern/", &["intern_order"]),
    ("crates/value/src/cbor", &["cbor"]),
    (
        "crates/tableau/src/product",
        &[
            "liveness_atoms",
            "liveness_after_stop",
            "view_liveness",
            "symmetry_liveness",
        ],
    ),
    ("crates/value/", &["value_fingerprints", "membership"]),
    (
        "crates/syntax/",
        &["shadowing", "strict_text", "cfg_reading"],
    ),
    ("crates/modules/", &["standard_replacement", "java_folds"]),
    ("crates/pcal/", &["startup_errors"]),
    ("crates/sema/src/actions", &["action_split", "primed_split"]),
    (
        "crates/sema/src/overrides",
        &["overrides", "local_instance"],
    ),
    (
        "crates/sema/src/liveness",
        &["temporal_shape", "property_names"],
    ),
    (
        "crates/sema/src/let_instance",
        &["let_instance_params", "local_instance", "let_instance_java"],
    ),
    ("crates/sema/", &["operator_scope", "instance_refs"]),
    ("crates/tableau/", &["tableau_constants", "temporal_shape"]),
    ("src/interp", &["tier0_values"]),
    ("src/symmetry", &["symmetry_liveness"]),
    (
        "src/effects",
        &[
            "startup_effects",
            "runtime_effects",
            "init_effects",
            "effect_order",
            "speculative",
            "print_order",
        ],
    ),
    (
        "src/outcome",
        &[
            "first_stop",
            "stop_cause",
            "stop_totals",
            "stop_order_totals",
            "replay_raise",
            "after_run",
            "interacting_failures",
        ],
    ),
    (
        "src/zero_rustc",
        &[
            "emitted_stop",
            "trace_rebuild",
            "tier0_race",
            "view_symmetry_cmp",
            "intern_order",
            "pruned_invariant",
        ],
    ),
    ("src/", &["startup_checks", "exit_codes"]),
    ("tests/support/", SHARED_TESTS),
    ("tests/soundness_audit/support.rs", SHARED_TESTS),
    ("tests/soundness_audit.rs", &["unfiltered_guard"]),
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
    ("specs/", &["first_failure"]),
    ("build.rs", &["startup"]),
    ("Cargo.", &["startup"]),
];

const ENGINES: &[&str] = &["cranelift", "lir", "ptx", "cuda", "metal", "gpu", "kernels"];
const ENGINE_TESTS: &[&str] = &["trace_rebuild", "emitted_stop"];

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

struct Inventory(BTreeSet<String>);

impl Inventory {
    fn parse(source: &str) -> Result<Self> {
        let mut names = BTreeSet::new();
        for item in syn::parse_file(source)?.items {
            if let syn::Item::Mod(module) = item {
                let name = module.ident.to_string();
                if !matches!(name.as_str(), "support" | "harness") {
                    ensure!(names.insert(name.clone()), "duplicate audit module {name}");
                }
            }
        }
        ensure!(!names.is_empty(), "empty soundness audit inventory");
        Ok(Self(names))
    }

    fn module(&self, name: &str) -> Result<&str> {
        self.0
            .get(name)
            .map(String::as_str)
            .ok_or_else(|| eyre!("unknown audit module {name}"))
    }

    fn select<'a>(
        &'a self,
        paths: impl IntoIterator<Item = Change<'a>>,
    ) -> Result<BTreeSet<&'a str>> {
        let mut selected = BTreeSet::new();
        for name in RULES
            .iter()
            .flat_map(|(_, names)| *names)
            .chain(ENGINE_TESTS)
        {
            self.module(name)?;
        }
        for change in paths {
            let (Change::Present(path) | Change::Deleted(path)) = change;
            let mut mapped = false;
            for &(prefix, names) in RULES {
                if path.starts_with(prefix) {
                    mapped = true;
                    selected.extend(names.iter().copied());
                }
            }
            if mapped {
                continue;
            }
            if let Some(name) = path
                .strip_prefix("tests/soundness_audit/")
                .and_then(|p| p.strip_suffix(".rs"))
            {
                // a removed module has no tests at HEAD; its replacement is an addition
                if matches!(change, Change::Present(_)) {
                    selected.insert(self.module(name)?);
                }
            } else if path
                .strip_prefix("crates/")
                .and_then(|p| p.split_once('/'))
                .is_some_and(|(name, _)| ENGINES.contains(&name))
            {
                selected.extend(ENGINE_TESTS);
            } else if matches!(change, Change::Present(_))
                && !path.ends_with(".md")
                && ![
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
    [
        "crates/gen/src/emit",
        "crates/gen/src/plan",
        "crates/gen/src/sym",
        "crates/gen/src/direct_lir",
    ]
    .iter()
    .any(|prefix| path.starts_with(prefix))
}

pub(crate) fn run(root: &Path, base: &str, run_parity: bool) -> Result<()> {
    let inventory = Inventory::parse(&fs::read_to_string(root.join("tests/soundness_audit.rs"))?)?;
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
    if run_parity && changes.iter().any(needs_parity) {
        for (package, test) in [
            ("warpspec-cranelift", "differential"),
            ("warpspec-gen", "direct_lir_parity"),
        ] {
            let status = Command::new("cargo")
                .current_dir(root)
                .args(["test", "--locked", "-p", package, "--test", test])
                .stdout(std::process::Stdio::from(std::io::stderr()))
                .status()?;
            ensure!(status.success(), "{test} failed");
        }
    }
    for name in inventory.select(changes)? {
        println!("{name}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_owners_select_their_regressions() {
        let inventory = Inventory::parse(include_str!("../../tests/soundness_audit.rs")).unwrap();
        for (path, module) in [
            ("crates/abi/src/trace_recovery.rs", "replay_raise"),
            ("crates/abi/src/effect_gate.rs", "startup_effects"),
            ("crates/abi/src/check_order.rs", "first_stop"),
            ("crates/gen/src/direct_lir/hashes.rs", "intern_order"),
            ("crates/gen/src/sym/direct.rs", "view_symmetry_cmp"),
            ("crates/sema/src/actions.rs", "action_split"),
            ("crates/sema/src/overrides.rs", "overrides"),
            ("crates/sema/src/let_instance.rs", "let_instance_params"),
            ("crates/sema/src/liveness.rs", "temporal_shape"),
            ("crates/gen/src/cbor.rs", "cbor"),
            ("crates/value/src/cbor.rs", "cbor"),
            ("crates/value/src/cbor/runtime.rs", "cbor"),
            ("crates/tableau/src/product.rs", "liveness_atoms"),
            ("src/effects.rs", "runtime_effects"),
            ("src/outcome.rs", "stop_totals"),
            ("src/zero_rustc/jit.rs", "trace_rebuild"),
        ] {
            assert!(
                inventory
                    .select([Change::Present(path)])
                    .unwrap()
                    .contains(module),
                "{path}"
            );
        }
    }

    #[test]
    fn generator_changes_require_both_parity_suites() {
        for path in [
            "emit.rs",
            "plan.rs",
            "sym/direct.rs",
            "direct_lir.rs",
            "direct_lir/live.rs",
        ] {
            let path = format!("crates/gen/src/{path}");
            assert!(needs_parity(&Change::Present(&path)));
            assert!(needs_parity(&Change::Deleted(&path)));
        }
        assert!(!needs_parity(&Change::Present("README.md")));
    }

    #[test]
    fn select_declared_modules_once_in_order() {
        let inventory = Inventory::parse(include_str!("../../tests/soundness_audit.rs")).unwrap();
        let selected = inventory
            .select(
                [
                    "crates/gen/src/shadow.rs",
                    "tests/soundness_audit/shadowing.rs",
                    "README.md",
                ]
                .map(Change::Present),
            )
            .unwrap();
        assert_eq!(
            selected.into_iter().collect::<Vec<_>>(),
            [
                "gen_error_class",
                "invariant_order",
                "shadowing",
                "standard_replacement"
            ]
        );
        assert!(
            inventory
                .select([Change::Present("docs/releasing.md")])
                .unwrap()
                .is_empty()
        );
    }

    #[test]
    fn fixtures_and_shared_helpers_select_their_consumers() {
        let inventory = Inventory::parse(include_str!("../../tests/soundness_audit.rs")).unwrap();
        for (path, module) in [
            ("tests/specs/tlc/LaterFalse.tla", "emitted_stop"),
            ("specs/regress/SplitPrime.cfg", "primed_split"),
            ("tests/support/harness.rs", "symmetry_storage"),
            ("tests/soundness_audit/support.rs", "let_effects"),
        ] {
            let selected = inventory.select([Change::Present(path)]).unwrap();
            assert!(selected.contains(module), "{path}: {selected:?}");
        }
    }

    #[test]
    fn deleted_sources_keep_coverage_and_retired_modules_drop_out() {
        let inventory = Inventory::parse(include_str!("../../tests/soundness_audit.rs")).unwrap();
        let diff = "D\0old/lib.rs\0D\0crates/intern/src/lib.rs\0D\0tests/soundness_audit/old.rs\0A\0tests/soundness_audit/view.rs\0";
        let selected = inventory.select(changes(diff).unwrap()).unwrap();
        assert_eq!(
            selected.into_iter().collect::<Vec<_>>(),
            ["intern_order", "view"]
        );
        assert!(changes("D\0").is_err());
    }

    #[test]
    fn reject_unknown_paths_and_stale_rules() {
        let inventory = Inventory::parse(include_str!("../../tests/soundness_audit.rs")).unwrap();
        for (path, error) in [
            ("crates/new/src/lib.rs", "unmapped audit path"),
            (
                "tests/soundness_audit/bogus.rs",
                "unknown audit module bogus",
            ),
        ] {
            assert!(
                inventory
                    .select([Change::Present(path)])
                    .unwrap_err()
                    .to_string()
                    .contains(error)
            );
        }
        let stale = Inventory::parse("// mod shadowing;\nmod other;").unwrap();
        assert!(
            stale
                .select(std::iter::empty())
                .unwrap_err()
                .to_string()
                .contains("unknown audit module shadowing")
        );
    }
}
