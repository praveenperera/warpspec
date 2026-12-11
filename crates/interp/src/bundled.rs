//! The modules TLC builds in beyond the standard ones, from the table tla-gpu-gen bundles
//! (`warpspec-modules`): Bags, TLC's TLCExt and Randomization, the CommunityModules and the
//! TLAPS proof modules. A module in the spec's directory or a `--lib` directory wins over
//! these

/// Every bundled module's name and text, and the bundled text of a module by name
pub use warpspec_modules::{all, source};

/// The operators TLC computes in Java from I/O, randomness, the trace or its own value order,
/// or otherwise than their definition (IsABag is FALSE for a value that is no function,
/// where its definition fails on `DOMAIN`), which the interpreter does not reproduce, by
/// module; those it computes as the Java does are in [`crate::java`]
const REFUSED: &[(&str, &[&str])] = &[
    ("TLCExt", &["TLCEvalDefinition"]),
    ("Graphs", &["IsStronglyConnected", "SimplePath"]),
    ("UndirectedGraphs", &["AreConnectedIn", "SimplePath"]),
    // a Java layout library's coordinates
    ("SVG", &["NodesOfDirectedMultiGraph"]),
    ("ShiViz", &["Host", "Clock"]),
];

/// Whether TLC computes operator `op` of module `module` in a way the interpreter does not
/// reproduce
pub fn refused(module: &str, op: &str) -> bool {
    REFUSED
        .iter()
        .any(|(m, ops)| *m == module && ops.contains(&op))
}
