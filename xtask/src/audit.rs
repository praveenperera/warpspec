//! Map both sides of a change to the audit modules declared by the integration test

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use color_eyre::eyre::{Result, WrapErr, bail, ensure, eyre};
use proc_macro2::{TokenStream, TokenTree};
use syn::{Item, LitStr};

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
        let names: BTreeSet<_> = modules.values().collect();
        ensure!(names.len() == modules.len(), "duplicate audit module");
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
        Ok(Self {
            root: root.to_owned(),
            modules,
        })
    }

    fn select<'a>(&self, paths: impl IntoIterator<Item = Change<'a>>) -> Result<BTreeSet<&str>> {
        let mut selected = BTreeSet::new();
        let mut shared = false;
        for change in paths {
            let (Change::Present(path) | Change::Deleted(path)) = change;
            if let Some(name) = self.modules.get(path) {
                selected.insert(name.as_str());
            } else if path.ends_with(".md") {
                continue;
            } else if FIXTURES.iter().any(|prefix| path.starts_with(prefix)) {
                if matches!(change, Change::Present(_)) {
                    ensure!(
                        self.root.join(path).is_file(),
                        "missing audit fixture {path}"
                    );
                }
                // tests also construct fixture paths at run time
                shared = true;
            } else if let Some(crate_path) = path.strip_prefix("crates/") {
                if matches!(change, Change::Present(_)) {
                    let name = crate_path.split('/').next().unwrap();
                    ensure!(
                        self.root
                            .join("crates")
                            .join(name)
                            .join("Cargo.toml")
                            .is_file(),
                        "unmapped audit path {path:?}"
                    );
                }
                shared = true;
            } else if matches!(
                path,
                SUITE
                    | "tests/soundness_audit/support.rs"
                    | "build.rs"
                    | "Cargo.toml"
                    | "Cargo.lock"
            ) || path.starts_with("src/")
                || path.starts_with("tests/support/")
            {
                shared = true;
            } else if matches!(change, Change::Deleted(_)) {
                // retired modules have no tests at HEAD; a rename also has an addition
                continue;
            } else if path.starts_with("tests/soundness_audit/") {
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
                        | ".cargo/config.toml"
                )
            {
                bail!("unmapped audit path {path:?}");
            }
        }
        if shared {
            selected.extend(self.modules.values().map(String::as_str));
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
    for name in selected {
        println!("{name}");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_owners_select_their_regressions() {
        let inventory = inventory();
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
    fn shared_changes_cover_every_audit_file_and_each_file_selects_only_itself() {
        let inventory = inventory();
        let mut expected = BTreeSet::new();
        for entry in fs::read_dir(root().join("tests/soundness_audit")).unwrap() {
            let path = entry.unwrap().path();
            if path.extension().is_some_and(|ext| ext == "rs") && !path.ends_with("support.rs") {
                let name = path.file_stem().unwrap().to_str().unwrap();
                let relative = format!("tests/soundness_audit/{name}.rs");
                assert_eq!(
                    inventory.select([Change::Present(&relative)]).unwrap(),
                    BTreeSet::from([name])
                );
                expected.insert(name.to_owned());
            }
        }
        let expected = expected.iter().map(String::as_str).collect::<BTreeSet<_>>();
        assert!(expected.contains("membership_eval"));
        for path in [
            "crates/value/src/val.rs",
            "crates/interp/src/eval.rs",
            "crates/gen/src/stage.rs",
            "crates/intern/src/fmt.rs",
            "crates/abi/src/lib.rs",
            "crates/host/src/lib.rs",
            "src/outcome.rs",
            "tests/support/harness.rs",
            "tests/soundness_audit/support.rs",
            "tests/specs/tlc/LaterFalse.tla",
            "specs/regress/SplitPrime.cfg",
            "tests/soundness_audit/fixtures/non_name_fields.vos",
        ] {
            for change in [Change::Present(path), Change::Deleted(path)] {
                assert_eq!(inventory.select([change]).unwrap(), expected, "{path}");
            }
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
                    "crates/value/src/val.rs",
                    "crates/intern/src/fmt.rs",
                    "crates/interp/src/eval.rs",
                    "crates/interp/src/formats.rs",
                    "crates/gen/src/stage.rs",
                ]
                .map(Change::Present),
            )
            .unwrap();
        for name in [
            "membership",
            "membership_eval",
            "membership_kinds",
            "stored_sets",
            "trace_validation",
            "quantifier_bounds",
            "sorted_domains",
            "hostile_text",
        ] {
            assert!(selected.contains(name), "{name}");
        }
    }

    #[test]
    fn docs_and_retired_modules_add_no_tests() {
        let inventory = inventory();
        let diff = "D\0old/lib.rs\0D\0tests/soundness_audit/old.rs\0M\0docs/releasing.md\0M\0crates/gen/README.md\0";
        assert!(inventory.select(changes(diff).unwrap()).unwrap().is_empty());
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
            "crates/new/src/lib.rs",
            "tests/soundness_audit/bogus.rs",
            "tests/soundness_audit/fixtures/missing.vos",
        ] {
            let error = inventory
                .select([Change::Present("src/outcome.rs"), Change::Present(path)])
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
}
