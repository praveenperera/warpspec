//! What a GPU build answers where TLC may not have built a value yet, or compares two sets whose
//! members are of kinds that never compare
//!
//! Each model compiles for the GPU target, and the LIR interpreter and Cranelift search that
//! package. The verdict, the counts and the trace are TLC's, from the pinned jar. No GPU runs here

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, Counts, End, invariant_error};

/// A module in a directory of the repository, its cfg and TLC's answer
type Model = (&'static str, &'static str, &'static str, End, Counts);

fn answers(models: impl IntoIterator<Item = Model>) {
    for (dir, spec, cfg, end, counts) in models {
        Case::repo(dir, spec, cfg).answers_on_gpus(end, counts);
    }
}

#[test]
fn values_tlc_may_not_have_built() {
    answers([
        (
            "specs/regress",
            "LazyAlias",
            "LazyAlias",
            End::Pass,
            (1, 2, 1),
        ),
        (
            "specs/regress",
            "LazyApply",
            "LazyApply",
            End::Pass,
            (4, 10, 2),
        ),
        (
            "specs/regress",
            "MapLazy",
            "MapLazyHolds",
            End::Pass,
            (4, 8, 1),
        ),
        (
            "specs/regress",
            "SubsetFilter",
            "SubsetFilter",
            End::Pass,
            (8, 20, 1),
        ),
        (
            "specs/regress",
            "SubsetFilterEqual",
            "SubsetFilterEqual",
            End::Pass,
            (1, 2, 1),
        ),
        (
            "specs/regress",
            "SubsetFilterForms",
            "SubsetFilterForms",
            End::Pass,
            (1, 2, 1),
        ),
        (
            "specs/regress",
            "SubstScope",
            "SubstScope",
            End::Pass,
            (18, 76, 5),
        ),
        (
            "tests/specs",
            "ListedSeqOps",
            "ListedSeqOps",
            End::Pass,
            (1802, 3213, 13),
        ),
        (
            "tests/specs",
            "ListedSubSeqAlwaysError",
            "ListedSubSeqAlwaysError",
            End::NextError,
            (1, 1, 1),
        ),
        (
            "tests/specs",
            "ListedSubSeqEdgeCases",
            "ListedSubSeqEdgeCases",
            End::Pass,
            (10, 44, 4),
        ),
        (
            "tests/specs/tier0",
            "StandardReplace",
            "StandardReplace",
            End::Pass,
            (13, 22, 3),
        ),
    ]);
}

/// TLC tests a member against the first one of the set, and compares two sets by size first
#[test]
fn sets_of_kinds_that_never_compare() {
    answers([
        (
            "specs/regress",
            "SparseDiffKind",
            "SparseDiffKind",
            invariant_error("Inv"),
            (2, 2, 2),
        ),
        (
            "specs/regress",
            "SparseEmptyEq",
            "SparseEmptyEq",
            End::Pass,
            (2, 3, 2),
        ),
        (
            "specs/regress",
            "SparseEqClash",
            "SparseEqClash",
            invariant_error("Inv"),
            (2, 2, 2),
        ),
        (
            "specs/regress",
            "SparseEqClass",
            "SparseEqClass",
            invariant_error("Inv"),
            (2, 2, 2),
        ),
        (
            "specs/regress",
            "SparseEqSizeKind",
            "SparseEqSizeKind",
            invariant_error("Inv"),
            (2, 2, 2),
        ),
        (
            "specs/regress",
            "SparseMemClass",
            "SparseMemClass",
            invariant_error("Inv"),
            (2, 2, 2),
        ),
        (
            "specs/regress",
            "SparseMemKind",
            "SparseMemKind",
            invariant_error("Inv"),
            (2, 2, 2),
        ),
        (
            "specs/regress",
            "SparseSubsetCap",
            "SparseSubsetCap",
            invariant_error("Inv"),
            (2, 2, 2),
        ),
        (
            "specs/regress",
            "SparseSubsetKind",
            "SparseSubsetKind",
            invariant_error("Inv"),
            (2, 2, 2),
        ),
        (
            "tests/specs/tlc/cases/runtime_set_kind_clash",
            "M",
            "M",
            invariant_error("Inv"),
            (2, 2, 2),
        ),
    ]);
}

/// Whether the invariant can be evaluated in every state
#[derive(Clone, Copy)]
enum Ends {
    Pass(u64, u64, u64),
    Fails(u64, u64, u64),
}

/// An empty side decides each operation before a comparison, and so do two sizes that differ
#[test]
fn an_empty_side_or_another_size_settles_sets_of_two_kinds() {
    use Ends::{Fails, Pass};

    const STARTS: [(&str, &str, &str); 4] = [
        ("Empty", "{}", "{}"),
        ("Full", "{TRUE}", "{}"),
        ("Two", "BOOLEAN", "{1}"),
        ("Second", "{}", "{1}"),
    ];
    let tests = [
        (
            r"TRUE \in b",
            [
                Fails(2, 2, 2),
                Fails(2, 2, 2),
                Fails(1, 1, 1),
                Fails(1, 1, 1),
            ],
        ),
        (
            r"<<n, 1>> \notin b",
            [
                Fails(2, 2, 2),
                Fails(2, 2, 2),
                Fails(1, 1, 1),
                Fails(1, 1, 1),
            ],
        ),
        (
            r"n \in a",
            [
                Fails(2, 2, 2),
                Fails(1, 1, 1),
                Fails(1, 1, 1),
                Fails(2, 2, 2),
            ],
        ),
        (
            r"n \in {b}",
            [
                Fails(1, 1, 1),
                Fails(1, 1, 1),
                Fails(1, 1, 1),
                Fails(1, 1, 1),
            ],
        ),
        (
            r"a \subseteq b",
            [
                Fails(2, 2, 2),
                Fails(2, 2, 2),
                Fails(1, 1, 1),
                Fails(2, 2, 2),
            ],
        ),
        (
            r"b \subseteq a",
            [
                Fails(2, 2, 2),
                Fails(2, 2, 2),
                Fails(1, 1, 1),
                Fails(2, 2, 2),
            ],
        ),
        (
            r"a = b",
            [
                Fails(2, 2, 2),
                Fails(2, 2, 2),
                Fails(2, 2, 2),
                Fails(2, 2, 2),
            ],
        ),
        (
            r"b # a",
            [
                Fails(2, 2, 2),
                Fails(2, 2, 2),
                Fails(2, 2, 2),
                Fails(2, 2, 2),
            ],
        ),
        (
            r"a \ b = a",
            [
                Fails(2, 2, 2),
                Fails(2, 2, 2),
                Fails(1, 1, 1),
                Fails(2, 2, 2),
            ],
        ),
        (
            r"b \ a = b",
            [
                Fails(2, 2, 2),
                Fails(2, 2, 2),
                Fails(1, 1, 1),
                Fails(2, 2, 2),
            ],
        ),
        (
            r"a \cap b = {}",
            [
                Fails(2, 2, 2),
                Fails(2, 2, 2),
                Fails(1, 1, 1),
                Fails(2, 2, 2),
            ],
        ),
        (
            r"b \cap a = {}",
            [
                Fails(2, 2, 2),
                Fails(2, 2, 2),
                Fails(1, 1, 1),
                Fails(2, 2, 2),
            ],
        ),
        (
            r"a = {} \/ b = {} \/ n < 9",
            [Pass(3, 3, 3), Pass(3, 3, 3), Pass(3, 3, 3), Pass(3, 3, 3)],
        ),
        (
            r"[x |-> a = b].x \in BOOLEAN",
            [
                Fails(2, 2, 2),
                Fails(2, 2, 2),
                Fails(2, 2, 2),
                Fails(2, 2, 2),
            ],
        ),
        (
            r"Cardinality(a) = Cardinality(b) \/ a # b",
            [Pass(3, 3, 3), Pass(3, 3, 3), Pass(3, 3, 3), Pass(3, 3, 3)],
        ),
    ];
    for (i, (test, ends)) in tests.into_iter().enumerate() {
        for ((start, a, b), end) in STARTS.into_iter().zip(ends) {
            let body = format!(
                "EXTENDS Naturals, FiniteSets\nVARIABLES a, b, n\n\
                 Init == a = {a} /\\ b = {b} /\\ n = 1\n\
                 Next == n < 3 /\\ n' = n + 1 /\\ a' = {{x \\in BOOLEAN : x}} /\\ b' = b \\cup {{n}}\n\
                 TypeOK == a \\subseteq BOOLEAN /\\ b \\subseteq 0..9999 /\\ n \\in 0..3\n\
                 Inv == ({test}) \\in BOOLEAN"
            );
            let cfg =
                "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
            let (end, counts) = match end {
                Pass(d, g, depth) => (End::Pass, (d, g, depth)),
                Fails(d, g, depth) => (invariant_error("Inv"), (d, g, depth)),
            };
            Case::new(&format!("Kinds{i}{start}"), &body, cfg).answers_on_gpus(end, counts);
        }
    }
}
