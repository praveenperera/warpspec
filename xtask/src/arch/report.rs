//! What a check reports: the broken rule, where, and why

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::path::{Path, PathBuf};

use super::rules::{Legacy, OptionalBinary};

/// Which rule a violation breaks, with the rule's subject
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, strum_macros::IntoStaticStr)]
#[strum(serialize_all = "kebab-case")]
pub enum RuleKind {
    /// A catch-all arm could silently accept a new decision variant
    WildcardDecision,
    /// A workspace package has no dependency policy
    UnclassifiedLayer,
    /// A direct normal or build dependency is absent from the layer policy
    UnlistedDependency,
    /// `from` reaches `to` through forbidden dependencies (production edges, plus direct
    /// dev-dependencies from `warpspec-gen` and `warpspec-intern` to `warpspec-tlc-value`)
    ForbiddenDependency {
        /// The constrained crate
        from: &'static str,
        /// The crate it must not reach
        to: &'static str,
    },
    /// `from` has no direct normal dependency on `to`
    MissingDependency {
        /// The crate that needs the edge
        from: &'static str,
        /// The crate it must depend on
        to: &'static str,
    },
    /// A crate a rule names is in none of [`MANIFESTS`]
    UnknownCrate {
        /// The crate's package name
        name: &'static str,
    },
    /// A retired module is back
    RetiredModule {
        /// Its crate's directory
        crate_dir: &'static str,
        /// Its name
        module: &'static str,
    },
    /// A compiled backend names one of [`SLOT_FUNCTIONS`] in production code
    BackendSlotWalk {
        /// The slot function
        slot: &'static str,
    },
    /// A compiled backend decodes `build`'s packed result with one of [`BUILD_DECODERS`]
    BackendBuildDecode {
        /// The decoder
        symbol: &'static str,
    },
    /// A legacy staging mechanism in [`GEN_SRC`]
    LegacyMechanism(Legacy),
    /// An earlier compiler pipeline stage imports or references a later stage
    PipelineStageInversion {
        /// The earlier stage
        stage: &'static str,
        /// The later stage it must not reach
        target: &'static str,
    },
    /// A file other than the owners of a [`SingleOwner`] job does it
    SingleOwner {
        /// The job
        job: &'static str,
    },
    /// An entry of [`TEST_HELPERS`] excuses a function that needs no excuse or has none
    StaleTestHelper {
        /// The entry's function
        function: &'static str,
    },
    /// Production code reaches no use of a `pub fn` in one of [`REACHABLE_CRATES`]
    UnreachedFunction {
        /// The function's crate directory
        crate_dir: &'static str,
    },
    /// An integration test can pass without the binary it is meant to run
    OptionalTestBinary(OptionalBinary),
    /// A test of another package builds or starts [`CLI`]
    CliRunOutsidePackage,
    /// A test runs the `rustc` backend, in a list or alone, or builds its runner, past
    /// [`TEST_GATE`]
    UngatedRustcRun,
    /// A test returns, and so passes, where `rustc` is left out
    RustcTestReturns,
    /// A test of [`RUSTC_TESTS`](super::rules::RUSTC_TESTS) is gone or names no run of its own
    StaleRustcTest {
        /// The function the exception names
        test: &'static str,
    },
    /// A required product capability or mandatory regression suite is missing
    MissingCapability {
        /// The capability or suite name
        name: &'static str,
    },
    /// Production code reads environment variables through `std::env` outside [`ENV_VAR_OWNERS`]
    UnownedEnvRead,
    /// A soundness, dispatch, or admission policy type derives `Default` silently
    ForbiddenDefaultDerive {
        /// The struct or enum name
        type_name: &'static str,
    },
    /// A source root or module file a rule reads is missing or unreadable
    MissingSource,
    /// A source file a rule reads does not parse as Rust
    UnparsableSource,
}

impl RuleKind {
    /// A short stable name for the report
    pub fn slug(&self) -> &'static str {
        self.into()
    }
}

/// Where a violation is
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Location {
    /// A crate, by package name
    Crate(String),
    /// A file or directory, relative to the checkout
    Path(PathBuf),
}

impl fmt::Display for Location {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Location::Crate(name) => write!(f, "crate {name}"),
            Location::Path(path) => write!(f, "{}", path.display()),
        }
    }
}

/// One broken rule at one place
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArchViolation {
    /// The rule
    pub rule: RuleKind,
    /// Where it is broken
    pub at: Location,
    /// The deduplicated 1-based lines of occurrences in a file, in order; empty for a crate or a path
    pub lines: Vec<usize>,
    /// What is wrong and what owns the job instead
    pub reason: String,
}

impl fmt::Display for ArchViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}", self.rule.slug(), self.at)?;
        if let Some(first) = self.lines.first() {
            write!(f, ":{first}")?;
            if self.lines.len() > 1 {
                write!(f, " (+{} more)", self.lines.len() - 1)?;
            }
        }
        write!(f, ": {}", self.reason)
    }
}

/// Every violation found in a checkout, sorted by rule and place
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ArchReport {
    pub(super) violations: Vec<ArchViolation>,
}

impl ArchReport {
    /// Whether the checkout breaks no rule
    pub fn is_clean(&self) -> bool {
        self.violations.is_empty()
    }

    /// The violations
    pub fn violations(&self) -> &[ArchViolation] {
        &self.violations
    }

    /// The distinct rules broken
    pub fn kinds(&self) -> BTreeSet<RuleKind> {
        self.violations.iter().map(|v| v.rule).collect()
    }
}

impl fmt::Display for ArchReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_clean() {
            return writeln!(f, "check-arch: no violations");
        }
        writeln!(f, "check-arch: {} violation(s)", self.violations.len())?;
        for v in &self.violations {
            writeln!(f, "  {v}")?;
        }
        Ok(())
    }
}

/// Violations as they are found, one entry per rule and place, each occurrence with its
/// own reason
#[derive(Default)]
pub(super) struct Found(pub(super) BTreeMap<(RuleKind, Location), Vec<Hit>>);

/// One occurrence: its line in a file, if any, and why it breaks the rule
pub(super) type Hit = (Option<usize>, String);

impl Found {
    pub(super) fn add(
        &mut self,
        rule: RuleKind,
        at: Location,
        line: Option<usize>,
        reason: String,
    ) {
        self.0.entry((rule, at)).or_default().push((line, reason));
    }

    pub(super) fn at_path(
        &mut self,
        rule: RuleKind,
        path: &Path,
        line: Option<usize>,
        reason: String,
    ) {
        self.add(rule, Location::Path(path.to_path_buf()), line, reason)
    }

    pub(super) fn into_report(self) -> ArchReport {
        let violations = self
            .0
            .into_iter()
            .map(|((rule, at), mut hits)| {
                // the reason shown is the first line's, which the report prints beside it
                hits.sort_by_key(|(line, _)| *line);
                let reason = match at {
                    Location::Crate(_) => hits
                        .iter()
                        .map(|(_, reason)| reason.as_str())
                        .collect::<Vec<_>>()
                        .join("\n    "),
                    Location::Path(_) => hits[0].1.clone(),
                };
                let mut lines: Vec<usize> = hits.iter().filter_map(|(line, _)| *line).collect();
                lines.dedup();
                ArchViolation {
                    rule,
                    at,
                    lines,
                    reason,
                }
            })
            .collect();
        ArchReport { violations }
    }
}
