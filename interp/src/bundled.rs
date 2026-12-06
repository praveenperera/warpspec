//! The modules TLC builds in beyond the standard ones, from the table tla-gpu-gen bundles
//! (`warpspec-modules`): Bags, TLC's TLCExt and Randomization, the CommunityModules and the
//! TLAPS proof modules. A module in the spec's directory or a `--lib` directory wins over
//! these

/// Every bundled module's name and text, and the bundled text of a module by name
pub use warpspec_modules::{all, source};

/// The operators TLC computes in Java from I/O, randomness, the trace or its own value order,
/// or otherwise than their definition (IsABag is FALSE for a value that is no function,
/// where its definition fails on `DOMAIN`), which the interpreter does not reproduce, by
/// module
const REFUSED: &[(&str, &[&str])] = &[
    ("Bags", &["IsABag"]),
    (
        "TLCExt",
        &[
            "AssertError",
            "TLCGetOrDefault",
            "TLCGetAndSet",
            "Trace",
            "CounterExample",
            "ToTrace",
            "TLCModelValue",
            "TLCDefer",
            "TLCCache",
            "PickSuccessor",
            "TLCFP",
            "TLCEvalDefinition",
            "TLCNoOp",
        ],
    ),
    (
        "Randomization",
        &[
            "RandomSubset",
            "RandomSetOfSubsets",
            "TestRandomSetOfSubsets",
            "RandomSubsetSet",
            "RandomSetOfSubsetsSet",
        ],
    ),
    (
        "IOUtils",
        &[
            "IOSerialize",
            "IODeserialize",
            "Serialize",
            "Deserialize",
            "IOExec",
            "IOEnvExec",
            "IOExecTemplate",
            "IOEnvExecTemplate",
            "IOEnv",
            "atoi",
            "zeroPadN",
        ],
    ),
    (
        "CSV",
        &["CSVWrite", "CSVWriteRecord", "CSVRead", "CSVRecords"],
    ),
    (
        "Json",
        &[
            "ToJson",
            "ToJsonArray",
            "ToJsonObject",
            "JsonSerialize",
            "JsonDeserialize",
            "ndJsonSerialize",
            "ndJsonDeserialize",
        ],
    ),
    (
        "CBOR",
        &["ToCBOR", "FromCBOR", "CBORSerialize", "CBORDeserialize"],
    ),
    ("Statistics", &["ChiSquare"]),
    (
        "SVG",
        &[
            "NodeOfRingNetwork",
            "NodesOfDirectedMultiGraph",
            "PointOnLine",
            "SVGElemToString",
            "SVGSerialize",
        ],
    ),
    ("GraphViz", &["DotDiGraph"]),
    ("VectorClocks", &["CausalOrder"]),
    ("ShiViz", &["Host", "Clock"]),
    ("SequencesExt", &["SetToSeq", "SetToSeqs"]),
    // TLC's FoldBag folds over a bag's keys in the order the function was built in, which
    // the interpreter does not keep
    ("BagsExt", &["FoldBag"]),
];

/// Whether TLC computes operator `op` of module `module` in a way the interpreter does not
/// reproduce
pub fn refused(module: &str, op: &str) -> bool {
    REFUSED
        .iter()
        .any(|(m, ops)| *m == module && ops.contains(&op))
}
