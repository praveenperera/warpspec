//! The names libtest lists for a target, read from the checkout without building it

use std::collections::BTreeSet;
use std::path::Path;

use color_eyre::eyre::{Result, WrapErr, ensure};

use super::inventory::{Inventory, Platform, Tree};
use crate::verify::release_record;

/// The tests of some of warpspec's suites
pub(crate) struct Listing(Inventory);

impl From<release_record::Platform> for Platform {
    fn from(platform: release_record::Platform) -> Self {
        match platform {
            release_record::Platform::Macos => Self::Macos,
            release_record::Platform::Linux => Self::Linux,
        }
    }
}

impl Listing {
    /// Reads `suites` from the checkout as it is on disk
    pub(crate) fn of_checkout(root: &Path, suites: &[&str]) -> Result<Self> {
        Self::of(&Tree::checkout(root)?, suites)
    }

    fn of(tree: &Tree, suites: &[&str]) -> Result<Self> {
        let wanted: BTreeSet<_> = suites.iter().map(|suite| target(suite)).collect();
        Inventory::of_targets(tree, |id| wanted.contains(id)).map(Self)
    }

    /// What `--list` prints of `suite` built for `platform`, in order
    pub(crate) fn names(
        &self,
        suite: &str,
        platform: release_record::Platform,
    ) -> Result<Vec<String>> {
        let prefix = format!("{}::", target(suite));
        let mut names = Vec::new();
        for (id, test) in &self.0.tests {
            let id = id.to_string();
            if let Some(name) = id.strip_prefix(&prefix)
                && (test.runs)
                    .is_built_on(platform.into())
                    .wrap_err_with(|| id.clone())?
            {
                names.push(name.to_owned());
            }
        }
        ensure!(!names.is_empty(), "{suite} has no test");
        names.sort_unstable();
        Ok(names)
    }
}

fn target(suite: &str) -> String {
    format!("warpspec/{suite}")
}
