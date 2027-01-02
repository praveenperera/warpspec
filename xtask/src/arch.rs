//! Architecture guardrails, run as `cargo xtask check-arch`
//!
//! The compiler's layering is a set of typed rules checked against a checkout, so a change
//! that brings back a retired owner fails CI rather than waiting for a reviewer to notice:
//!
//! - crate edges ([`LAYERS`](rules::LAYERS), [`FORBIDDEN_EDGES`](rules::FORBIDDEN_EDGES), [`REQUIRED_EDGES`](rules::REQUIRED_EDGES)), read from `cargo metadata` for
//!   each of [`MANIFESTS`](rules::MANIFESTS). A forbidden edge counts direct and transitive production
//!   dependencies (normal and build, on every target platform, optional or not); direct
//!   dev-dependencies from `warpspec-gen` and `warpspec-intern` to `warpspec-tlc-value` are
//!   also forbidden, while other dev-dependencies build only a crate's own tests and are not
//!   part of its dependency graph
//! - retired modules ([`RETIRED_MODULES`](rules::RETIRED_MODULES)): a module whose job moved to another owner, found by
//!   its file, its directory or a `mod` declaration of its name at the crate root
//! - compiled trace walking ([`BACKEND_CRATES`](rules::BACKEND_CRATES)): a compiled backend runs the traced
//!   successors lowered once in `warpspec-lir`. It never names a slot function
//!   ([`SLOT_FUNCTIONS`](rules::SLOT_FUNCTIONS)), which is how a walker finds one to drive, or decodes `build`'s packed
//!   result ([`BUILD_DECODERS`](rules::BUILD_DECODERS)) itself. This is checked by symbol over the backend's non-test
//!   modules and the files they `include!`, so a thin adapter may keep its file name. A slot
//!   name counts in any string, byte string or C string literal (a trailing NUL aside) and
//!   in attributes such as `link_name`, but not in doc comments or `cfg` attributes
//! - legacy staging mechanisms ([`Legacy`](rules::Legacy)) anywhere in [`GEN_SRC`](rules::GEN_SRC), tests included
//! - single owners ([`SINGLE_OWNERS`](rules::SINGLE_OWNERS)): a job one module does, such as normalizing record
//!   order, settling kept states, calling the finalizers, reaching the host, or starting a
//!   compiled CPU model's search and reading its runner's answer, matched by token shape in
//!   the production code of the crates a rule reads, so a second owner fails
//! - decisions ([`DECISION_SURFACES`](rules::DECISION_SURFACES)): a `match` on a type that decides an answer, a fallback,
//!   a trap class, a row end or a completion grade names every variant, so a new variant has
//!   to choose. The rule covers a listed module and every submodule it is split into, under
//!   any import name. Each type names the file that defines it, so a renamed type fails
//! - cited paths: an owner a rule names exists, and so does every source path `AGENTS.md`,
//!   `docs/architecture.md`, `README.md` and the crate READMEs cite
//! - test binaries ([`TEST_BINARIES`](rules::TEST_BINARIES)): an integration test takes the binary it runs from
//!   `env!("CARGO_BIN_EXE_..")`, which Cargo builds first. A test that looks for one at run
//!   time ([`OptionalBinary`](rules::OptionalBinary)) passes without checking anything when it finds none, or checks a
//!   stale build. Every file under `tests/` and `crates/*/tests/` is read, helpers included
//! - test runs: a test under `crates/*/tests/` does not build or start the command line
//!   ([`CLI`](rules::CLI)), whose tests are in `tests/`. A test there that runs `rustc` goes
//!   through [`TEST_HARNESS`](rules::TEST_HARNESS), which keeps `rustc` for
//!   `WARPSPEC_TEST_RUSTC=1`. The rule follows a list of backends written in the loop, or bound
//!   to a constant, a variable, a struct field or a column of a table in the same file. Any other
//!   `"rustc"` is a run, whatever holds it (a tuple, a nested slice, an argument of a function or
//!   macro), unless it stands where only a name can: a pattern, a comparison, an assertion, a key
//!   or a tool. [`RUSTC_TESTS`](rules::RUSTC_TESTS) names the tests about the `rustc` backend
//!   itself, each with its reason, and one that no longer needs its entry fails. So does a test
//!   that returns where `rustc` is left out, since it would pass and check nothing
//! - reachable rules ([`REACHABLE_CRATES`](rules::REACHABLE_CRATES)): every `pub fn` of a crate that states rules for the
//!   others is reached from production code. One that only tests, proofs or other unreached
//!   functions call is a second copy of a rule production decides elsewhere, and its tests
//!   check nothing that runs. [`TEST_HELPERS`](rules::TEST_HELPERS) names the few that exist for other crates' tests
//!
//! [`rules`] holds every table. Each check beside it has one module: [`deps`] for crate edges,
//! [`owners`] for retired modules and single owners, [`decisions`] for wildcard arms,
//! [`citations`] for cited paths, [`backends`], [`generator`], [`reachable`], [`binaries`] and
//! [`test_runs`].
//! They read sources through [`scan`] and report through [`report`]
//!
//! Source rules read Rust tokens and syntax trees, never raw text, so comments and doc
//! comments never match, and only the slot-name,
//! test-binary and test-run rules read string literals. A rule whose subject is missing (a crate that was renamed,
//! a source root that is gone, a file that does not parse) is a violation, never a silent pass

mod backends;
mod binaries;
mod capabilities;
mod citations;
mod decisions;
mod deps;
mod generator;
mod owners;
mod policy;
mod reachable;
mod report;
mod rules;
pub(crate) mod scan;
mod test_runs;
#[cfg(test)]
mod tests;

use std::path::Path;
use std::process::ExitCode;

use backends::check_backends;
use binaries::check_test_binaries;
use capabilities::check_capabilities;
use citations::navigation;
use color_eyre::eyre::Result;
use deps::{WorkspaceDeps, check_edges, check_layers};
use generator::check_gen;
use owners::{check_retired, check_single_owners};
use policy::{check_env_owners, check_forbidden_defaults};
use rayon::prelude::*;
use reachable::check_reachable;
use report::{ArchReport, Found};
use test_runs::{check_test_runs, check_unit_test_builds};

/// Checks the checkout at `root`, whose dependency graph is `deps`, against every rule
pub fn check_workspace(root: &Path, deps: &WorkspaceDeps) -> ArchReport {
    let mut found = Found::default();
    navigation(root, &mut found);
    check_sources(root, deps, found)
}

fn check_sources(root: &Path, deps: &WorkspaceDeps, mut found: Found) -> ArchReport {
    type Check = fn(&Path, &WorkspaceDeps, &mut Found);
    let checks: &[Check] = &[
        |_, deps, out| check_layers(deps, out),
        |_, deps, out| check_edges(deps, out),
        |root, _, out| check_retired(root, out),
        |root, _, out| check_backends(root, out),
        |root, _, out| check_gen(root, out),
        |root, _, out| check_single_owners(root, out),
        |root, _, out| check_reachable(root, out),
        |root, _, out| check_test_binaries(root, out),
        |root, _, out| check_test_runs(root, out),
        |root, _, out| check_unit_test_builds(root, out),
        |root, _, out| check_capabilities(root, out),
        |root, _, out| check_env_owners(root, out),
        |root, _, out| check_forbidden_defaults(root, out),
    ];
    let partials: Vec<Found> = checks
        .par_iter()
        .map(|check| {
            let mut local = Found::default();
            check(root, deps, &mut local);
            local
        })
        .collect();
    for part in partials {
        found.0.extend(part.0);
    }
    found.into_report()
}

pub fn run(root: &Path) -> Result<ExitCode> {
    let mut paths = Found::default();
    navigation(root, &mut paths);
    if !paths.0.is_empty() {
        eprint!("{}", paths.into_report());
        return Ok(ExitCode::FAILURE);
    }
    let deps = WorkspaceDeps::load(root)?;
    let report = check_sources(root, &deps, paths);
    if report.is_clean() {
        print!("{report}");
        return Ok(ExitCode::SUCCESS);
    }
    eprint!("{report}");
    Ok(ExitCode::FAILURE)
}
