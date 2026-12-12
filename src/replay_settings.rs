//! The settings of a check that change what its interpreter computes, which a report records
//! so that the debug adapter replays the check's trace as the check computed it

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use serde::{Deserialize, Serialize};

use crate::check::CheckOptions;
use crate::generator::JvmProfile;

/// The check settings that `TLCGet`, module lookup, string order and successor enumeration
/// read
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct ReplaySettings {
    /// Whether TLC's trace module was loaded at startup, which changes the order of strings;
    /// unknown for a TLC dump
    #[serde(skip_serializing_if = "Option::is_none")]
    pub generate_spec_te: Option<bool>,
    /// Module directories searched before the spec's own
    pub lib_first: Vec<PathBuf>,
    /// Module directories searched after the spec's own
    pub libs: Vec<PathBuf>,
    /// The seed the command line gave, which `TLCGet("config").seed` reports; without one,
    /// random choices differ from run to run
    pub seed: Option<u64>,
    /// TLC's `-fp` index, which `TLCGet("config").fingerprint` reports
    pub fp: Option<u8>,
    /// TLC's workers, which `TLCGet("config").worker` reports
    pub workers: u32,
    /// Whether `TLCGet("config").deadlock` is FALSE whatever the cfg says
    pub no_deadlock: bool,
    /// Whether `TLCGet("config").mode` is `"simulate"`
    pub simulate: bool,
    /// TLC's `-maxSetSize`
    pub max_set_size: Option<u64>,
    /// Whether Next keeps walking the conjuncts after every variable is assigned, as under
    /// TLC's `-nowarning`
    pub no_warning: bool,
    /// Whether `\cdot` and `TLCGet("-D...")` follow plain `java` rather than warpspec
    pub java_profile: bool,
    /// The Java system properties, which `TLCGet("-D...")` reads
    pub jvm_properties: BTreeMap<String, String>,
}

impl Default for ReplaySettings {
    fn default() -> Self {
        Self {
            generate_spec_te: None,
            lib_first: Vec::new(),
            libs: Vec::new(),
            seed: None,
            fp: None,
            workers: 1,
            no_deadlock: false,
            simulate: false,
            max_set_size: None,
            no_warning: false,
            java_profile: false,
            jvm_properties: BTreeMap::new(),
        }
    }
}

// a report may be read from another directory than the check ran in
fn absolute(dirs: &[PathBuf]) -> Vec<PathBuf> {
    dirs.iter()
        .map(|d| std::path::absolute(d).unwrap_or_else(|_| d.clone()))
        .collect()
}

impl ReplaySettings {
    /// The settings of the check `opts` runs, after it resolves its trace module setting
    pub fn of(opts: &CheckOptions) -> Self {
        let g = &opts.generator;
        Self {
            generate_spec_te: Some(g.generate_spec_te),
            lib_first: absolute(&g.lib_first),
            libs: absolute(&g.libs),
            seed: opts.seed,
            fp: g.fp.map(crate::generator::FpIndex::get),
            workers: g.workers.get(),
            no_deadlock: opts.no_deadlock,
            simulate: opts.simulate.is_some(),
            max_set_size: g.max_set_size,
            no_warning: g.after_assigned == warpspec_interp::AfterAssigned::Walk,
            java_profile: g.jvm_properties.profile() == JvmProfile::Java,
            jvm_properties: g
                .jvm_properties
                .iter()
                .map(|(k, v)| (k.to_owned(), v.to_owned()))
                .collect(),
        }
    }

    /// The interpreter's options for `spec`, defaulting the trace module setting as a check
    /// of `spec` would
    pub fn options(&self, spec: &Path) -> warpspec_interp::Options {
        let profile = if self.java_profile {
            warpspec_interp::JvmProfile::Java
        } else {
            warpspec_interp::JvmProfile::Native
        };
        warpspec_interp::Options {
            lib_first: self.lib_first.clone(),
            libs: self.libs.clone(),
            no_deadlock: self.no_deadlock,
            after_assigned: if self.no_warning {
                warpspec_interp::AfterAssigned::Walk
            } else {
                warpspec_interp::AfterAssigned::Test
            },
            max_set_size: self
                .max_set_size
                .unwrap_or(warpspec_interp::DEFAULT_MAX_SET_SIZE),
            fp: self.fp,
            seed: self.seed,
            workers: self.workers.max(1),
            simulate_mode: self.simulate,
            jvm: warpspec_interp::JvmProperties::from_parts(profile, self.jvm_properties.clone()),
            generate_spec_te: self
                .generate_spec_te
                .unwrap_or_else(|| !warpspec_interp::is_te_spec_file(spec)),
            ..warpspec_interp::Options::default()
        }
    }
}
