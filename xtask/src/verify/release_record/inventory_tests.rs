//! Negative controls: the inventory goes stale with each way the release audits' tests change

use std::collections::BTreeSet;

use super::*;

/// The release audits' sources in a repository of their own, with an inventory written from them
struct Suites {
    dir: tempfile::TempDir,
}

impl Suites {
    fn new() -> Self {
        let dir = tempfile::tempdir().unwrap();
        let root = util::repo_root(None).unwrap();
        let files = git(
            &root,
            &[
                "ls-files",
                "--",
                "Cargo.toml",
                "tests/cross_product.rs",
                "tests/soundness_audit.rs",
                "tests/soundness_audit/*.rs",
                "tests/support/*.rs",
            ],
        )
        .unwrap();
        for file in files.lines() {
            let to = dir.path().join(file);
            fs::create_dir_all(to.parent().unwrap()).unwrap();
            fs::copy(root.join(file), to).unwrap();
        }
        fs::create_dir(dir.path().join("results")).unwrap();
        git(dir.path(), &["init", "--quiet"]).unwrap();
        let suites = Self { dir };
        assert!(check_inventory(suites.root(), true).unwrap());
        suites
    }

    fn root(&self) -> &Path {
        self.dir.path()
    }

    /// What is stale while `from` is `to` in a file of `tests`
    fn with(&self, file: &str, from: &str, to: &str) -> Vec<String> {
        let path = self.root().join("tests").join(file);
        let text = fs::read_to_string(&path).unwrap();
        assert!(text.contains(from), "{file}: {from}");
        fs::write(&path, text.replacen(from, to, 1)).unwrap();
        let found = stale(
            &read(&self.root().join(INVENTORY)).unwrap(),
            &inventory_from_source(self.root()).unwrap(),
        );
        fs::write(&path, text).unwrap();
        assert!(!found.is_empty(), "{file}: {to}");
        found
    }

    fn audit_total(&self) -> u64 {
        let inventory: TestInventory = read(&self.root().join(INVENTORY)).unwrap();
        inventory
            .audits
            .linux
            .iter()
            .map(|shard| shard.passed)
            .sum()
    }
}

/// How the lines for both platforms end when each has `change` more tests
fn on_both(found: &[String], change: i64) -> bool {
    let platforms = ["Linux", "macOS"];
    found.len() == platforms.len()
        && found.iter().zip(platforms).all(|(line, platform)| {
            line.strip_prefix(&format!("soundness_audit on {platform}: "))
                .is_some_and(|rest| gained(rest) == Some(change))
        })
}

fn gained(rest: &str) -> Option<i64> {
    if rest.ends_with(" tests, with other names or shards") {
        return Some(0);
    }
    let (new, old) = rest
        .strip_suffix(" in the inventory")?
        .split_once(" tests, and ")?;
    Some(new.parse::<i64>().ok()? - old.parse::<i64>().ok()?)
}

#[test]
fn an_added_removed_or_renamed_test_makes_the_inventory_stale() {
    let suites = Suites::new();
    assert!(check_inventory(suites.root(), false).unwrap());
    let file = "soundness_audit/first_failure.rs";
    let text = fs::read_to_string(suites.root().join("tests").join(file)).unwrap();
    let (_, rest) = text.split_once("\n#[test]\nfn ").unwrap();
    let (name, _) = rest.split_once('(').unwrap();
    let written = format!("\n#[test]\nfn {name}(");

    let added = format!("\n#[test]\nfn a_new_test() {{}}\n{written}");
    assert!(on_both(&suites.with(file, &written, &added), 1));
    let removed = format!("\nfn {name}(");
    assert!(on_both(&suites.with(file, &written, &removed), -1));
    let renamed = format!("\n#[test]\nfn {name}_renamed(");
    assert!(on_both(&suites.with(file, &written, &renamed), 0));
    let path = suites.root().join("tests").join(file);
    fs::write(&path, text.replacen(&written, &renamed, 1)).unwrap();
    assert!(!check_inventory(suites.root(), false).unwrap());
    fs::write(&path, &text).unwrap();

    let file = "cross_product.rs";
    let name = "recorded_lassos_cover_every_rep";
    assert_eq!(
        suites.with(file, &format!("fn {name}("), "fn lassos_are_recorded("),
        [
            "cross_product::lassos_are_recorded is not in the inventory".to_owned(),
            format!("cross_product::{name} is not in the source"),
        ]
    );
}

#[test]
fn a_case_of_each_macro_that_writes_tests_is_in_the_inventory() {
    let suites = Suites::new();
    let mut macros = BTreeSet::new();
    let sources = git(suites.root(), &["ls-files", "--others", "tests"]).unwrap();
    for file in sources.lines() {
        let text = fs::read_to_string(suites.root().join(file)).unwrap();
        macros.extend(
            text.split("macro_rules! ")
                .skip(1)
                .filter_map(|rest| rest.split_whitespace().next())
                .map(str::to_owned),
        );
    }
    assert_eq!(
        macros,
        ["case_tests", "cell_tests", "products", "successor_cases"]
            .map(str::to_owned)
            .into(),
        "add a case of a new macro below"
    );

    let case = suites.with(
        "soundness_audit/evaluation_order.rs",
        "    power_set => (",
        "    the_power_set => (",
    );
    assert!(on_both(&case, 0), "{case:?}");
    // a case of this one is a test of the exit code and one of the storage modes
    let successor = suites.with(
        "soundness_audit/exit_codes.rs",
        "successor_cases! {\n",
        "successor_cases! {\n    a_new_case => Case {\n        site: Site::Next,\n        raise: Raise::Core,\n        tlc: [75, 255, 255],\n    },\n",
    );
    assert!(on_both(&successor, 2), "{successor:?}");
    let product = suites.with(
        "soundness_audit/symmetry_factors.rs",
        "products! {\n",
        "products! {\n    sets_of_2_and_2: \"Sets22\", [2, 2],\n        r\"Permutations(S1) \\cup Permutations(S2)\" => (9, 25, 5);\n",
    );
    assert!(on_both(&product, 1), "{product:?}");
    let cell = suites.with(
        "cross_product.rs",
        "    packed_on_jit: ",
        "    packed_on_cranelift: ",
    );
    assert_eq!(
        cell,
        [
            "cross_product::packed_on_cranelift is not in the inventory",
            "cross_product::packed_on_jit is not in the source",
        ]
    );
}

#[test]
fn a_test_of_one_platform_is_in_that_platforms_list_only() {
    let suites = Suites::new();
    let total = suites.audit_total();
    let (file, test) = ("soundness_audit/first_failure.rs", "\n#[test]\nfn ");
    for (os, platform) in [("linux", "macOS"), ("macos", "Linux")] {
        let only = format!("\n#[cfg(target_os = \"{os}\")]{test}");
        let found = suites.with(file, test, &only);
        assert_eq!(found.len(), 1, "{found:?}");
        let line = format!("soundness_audit on {platform}: ");
        let rest = found[0].strip_prefix(&line).expect("the other platform's");
        assert_eq!(gained(rest), Some(-1), "{found:?}");
    }
    // both platforms have the unix tests
    let unix = format!("\n#[cfg(unix)]{test}");
    let path = suites.root().join("tests").join(file);
    let text = fs::read_to_string(&path).unwrap();
    fs::write(&path, text.replacen(test, &unix, 1)).unwrap();
    assert!(check_inventory(suites.root(), false).unwrap());
    assert_eq!(suites.audit_total(), total);

    // no list can settle a feature, so the check stops instead of guessing
    let feature = format!("\n#[cfg(feature = \"extra\")]{test}");
    fs::write(&path, text.replacen(test, &feature, 1)).unwrap();
    let error = check_inventory(suites.root(), false).unwrap_err();
    assert!(
        format!("{error:#}").contains("does not settle"),
        "{error:#}"
    );
}
