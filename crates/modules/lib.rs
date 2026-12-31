#![warn(
    clippy::fn_params_excessive_bools,
    clippy::match_wildcard_for_single_variants,
    clippy::wildcard_in_or_patterns,
    clippy::unneeded_field_pattern
)]

//! The TLA+ modules warpspec builds in, so specs that extend CommunityModules, TLC's extra
//! modules or the TLAPS proof modules check without `--lib`. The generator (`warpspec-gen`)
//! and `warpspec sany` add them to their search path with [`add_to`], so both find the same
//! ones
//!
//! A module is looked up on the search path first, and only then here, so a copy on disk
//! always wins
//!
//! [`causal_order`] holds the order TLC's Java gives VectorClocks' `CausalOrder`, which both
//! the interpreter and the generator compute, and [`fp64`] the fingerprints and hash codes of
//! TLC's values it orders hosts by

use warpspec_syntax::{Library, is_standard_module};

pub mod causal_order;
pub mod fp64;

macro_rules! bundle {
    ($($dir:literal / $name:literal),* $(,)?) => {
        &[$(($name, include_str!(concat!($dir, $name, ".tla")))),*]
    };
}

/// (module name, source): CommunityModules at `cbf7a66`, TLC's `TLCExt` and `Randomization`
/// from tla2tools.jar v1.8.0 (`40a7882`), TLC's `Bags` with `EXTENDS TLC`, as tla-mc vendored
/// it, and the TLAPS proof modules from tlapm (`8759f9c`); the proof modules are loaded only so
/// a spec that extends one checks, since no model evaluates them
const SOURCES: &[(&str, &str)] = bundle![
    "" / "Bags",
    "tlapm/" / "TLAPS",
    "tlapm/" / "BagsTheorems",
    "tlapm/" / "BagsTheorems_proofs",
    "tlapm/" / "NaturalsInduction",
    "tlapm/" / "NaturalsInduction_proofs",
    "tlapm/" / "WellFoundedInduction",
    "tlapm/" / "WellFoundedInduction_proofs",
    "tlapm/" / "FiniteSetTheorems",
    "tlapm/" / "FiniteSetTheorems_proofs",
    "tlapm/" / "SequenceTheorems",
    "tlapm/" / "SequenceTheorems_proofs",
    "CommunityModules/" / "FiniteSetsExtTheorems",
    "CommunityModules/" / "FiniteSetsExtTheorems_proofs",
    "CommunityModules/" / "FoldsTheorems",
    "CommunityModules/" / "FoldsTheorems_proofs",
    "CommunityModules/" / "FunctionTheorems",
    "CommunityModules/" / "FunctionTheorems_proofs",
    "CommunityModules/" / "GraphTheorems",
    "CommunityModules/" / "GraphTheorems_proofs",
    "CommunityModules/" / "QuorumTheorems",
    "CommunityModules/" / "QuorumTheorems_proofs",
    "CommunityModules/" / "SequencesExtTheorems",
    "CommunityModules/" / "SequencesExtTheorems_proofs",
    "tla2tools/" / "TLCExt",
    "tla2tools/" / "Randomization",
    "CommunityModules/" / "BagsExt",
    "CommunityModules/" / "Bitwise",
    "CommunityModules/" / "CBOR",
    "CommunityModules/" / "CSV",
    "CommunityModules/" / "Combinatorics",
    "CommunityModules/" / "DifferentialEquations",
    "CommunityModules/" / "DyadicRationals",
    "CommunityModules/" / "FiniteSetsExt",
    "CommunityModules/" / "Folds",
    "CommunityModules/" / "Functions",
    "CommunityModules/" / "GraphViz",
    "CommunityModules/" / "Graphs",
    "CommunityModules/" / "HTML",
    "CommunityModules/" / "IOUtils",
    "CommunityModules/" / "Json",
    "CommunityModules/" / "Quorum",
    "CommunityModules/" / "Relation",
    "CommunityModules/" / "SVG",
    "CommunityModules/" / "SequencesExt",
    "CommunityModules/" / "ShiViz",
    "CommunityModules/" / "Statistics",
    "CommunityModules/" / "UndirectedGraphs",
    "CommunityModules/" / "VectorClocks",
];

/// Every built-in module, as (name, source)
pub fn all() -> impl Iterator<Item = (&'static str, &'static str)> {
    SOURCES.iter().copied()
}

/// The built-in source of module `name`
pub fn source(name: &str) -> Option<&'static str> {
    all().find_map(|(n, source)| (n == name).then_some(source))
}

/// Which text a standard module that is also built in here takes: `Bags`, which the
/// generator's copy extends with `TLC`, `Json`, which is CommunityModules' here, and `TLCExt`
/// and `Randomization`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Standard {
    /// SANY's own, as `tla2tools.jar` ships it, so a spec checks as SANY checks it: under
    /// SANY's `Bags`, `Assert` is not in scope
    Sany,
    /// The copies built in here, which the generator evaluates
    Generator,
}

/// `library` with the built-in modules after its search path, the standard modules among
/// them as `standard` says
pub fn add_to(library: Library, standard: Standard) -> Library {
    all()
        .filter(|(name, _)| standard == Standard::Generator || !is_standard_module(name))
        .fold(library, |lib, (name, src)| lib.with_module(name, src))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_bundled_module_names_itself() {
        for (name, src) in SOURCES {
            // the name follows MODULE, possibly with the dashes right after it
            let named = src
                .lines()
                .find_map(|l| l.split_once("MODULE "))
                .map(|(_, rest)| {
                    rest.trim_start()
                        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                        .next()
                        .unwrap_or_default()
                });
            assert_eq!(named, Some(*name));
        }
    }

    /// A spec that extends `Bags` and calls `Assert` is rejected under SANY's `Bags`, which
    /// does not extend `TLC`, and accepted under the generator's, which does
    #[test]
    fn standard_modules_stay_sanys() {
        let dir = std::env::temp_dir().join(format!("warpspec-modules-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a temporary directory");
        let spec = dir.join("UsesBags.tla");
        std::fs::write(
            &spec,
            "---- MODULE UsesBags ----\nEXTENDS Bags\nA == Assert(TRUE, \"msg\")\n====\n",
        )
        .expect("write the spec");
        let check =
            |standard| warpspec_syntax::check_file(&spec, &add_to(Library::default(), standard));
        let sany = check(Standard::Sany);
        let generator = check(Standard::Generator);
        let _ = std::fs::remove_dir_all(&dir);
        assert_eq!(
            sany.errors()
                .iter()
                .map(|e| e.message.as_str())
                .collect::<Vec<_>>(),
            ["Unknown operator: `Assert'."]
        );
        assert!(generator.accepted(), "{:?}", generator.errors());
        // the CommunityModules are built in either way
        assert!(
            add_to(Library::default(), Standard::Sany)
                .modules()
                .any(|(name, _)| name == "SequencesExt")
        );
    }

    #[test]
    fn bundled_theorem_and_proof_modules_are_present_and_check() {
        let theorem_and_proofs = [
            "BagsTheorems",
            "BagsTheorems_proofs",
            "FiniteSetTheorems_proofs",
            "NaturalsInduction_proofs",
            "SequenceTheorems_proofs",
            "WellFoundedInduction_proofs",
            "FiniteSetsExtTheorems",
            "FiniteSetsExtTheorems_proofs",
            "FoldsTheorems",
            "FoldsTheorems_proofs",
            "FunctionTheorems_proofs",
            "GraphTheorems",
            "GraphTheorems_proofs",
            "QuorumTheorems",
            "QuorumTheorems_proofs",
            "SequencesExtTheorems_proofs",
        ];
        // No duplicate names across SOURCES
        let unique: std::collections::BTreeSet<&str> = all().map(|(n, _)| n).collect();
        assert_eq!(
            unique.len(),
            SOURCES.len(),
            "duplicate module name in SOURCES"
        );

        let dir =
            std::env::temp_dir().join(format!("warpspec-modules-theorems-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a temporary directory");
        let lib = add_to(Library::default(), Standard::Sany);

        for name in theorem_and_proofs {
            let src = source(name).unwrap_or_else(|| panic!("{name} is not bundled"));
            assert!(
                lib.modules().any(|(n, _)| n == name),
                "{name} missing from Sany library"
            );
            assert!(
                add_to(Library::default(), Standard::Generator)
                    .modules()
                    .any(|(n, _)| n == name),
                "{name} missing from Generator library"
            );
            // `same_module_text` ignores comments and CRLF, but rejects token changes
            let crlf_comment = format!("\\* local comment\r\n{}", src.replace('\n', "\r\n"));
            assert!(
                warpspec_syntax::same_module_text(src, &crlf_comment),
                "{name} failed same_module_text on CRLF/comment diff"
            );
            assert!(
                !warpspec_syntax::same_module_text(
                    src,
                    &format!("---- MODULE {name} ----\nExtra == TRUE\n====\n")
                ),
                "{name} accepted modified module text"
            );

            // Upstream tlapm's BagsTheorems(_proofs) reference `Range`/`Seq` without
            // EXTENDS Functions/Sequences, so SANY itself rejects them standalone.
            if matches!(name, "BagsTheorems" | "BagsTheorems_proofs") {
                continue;
            }
            let spec = dir.join(format!("Uses_{name}.tla"));
            std::fs::write(
                &spec,
                format!("---- MODULE Uses_{name} ----\nEXTENDS {name}\n====\n"),
            )
            .expect("write spec");
            let checked = warpspec_syntax::check_file(&spec, &lib);
            assert!(
                checked.accepted(),
                "EXTENDS {name} failed SANY check: {:?}",
                checked.errors()
            );
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
