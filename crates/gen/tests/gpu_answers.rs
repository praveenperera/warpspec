//! What a GPU build answers on functions whose domain or value forms vary, against TLC
//!
//! Each model compiles for the GPU target, and the LIR interpreter and Cranelift search that
//! package: the verdict, the counts and the trace are TLC's, so a GPU reads the same states

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, Counts, End, invariant_error, violated};

/// A module of `specs/regress`, its cfg and what TLC answers
type Model = (&'static str, &'static str, End, Counts);

fn answers(models: impl IntoIterator<Item = Model>) {
    let wrong: Vec<String> = (models.into_iter())
        .filter_map(|(spec, cfg, end, counts)| {
            let run = std::panic::AssertUnwindSafe(|| {
                Case::regress(spec, cfg).answers_on_gpus(end, counts);
            });
            let e = std::panic::catch_unwind(run).err()?;
            let why = match e.downcast_ref::<String>() {
                Some(s) => s.as_str(),
                None => e.downcast_ref::<&str>().copied().unwrap_or("panicked"),
            };
            Some(format!("{cfg}: {why}"))
        })
        .collect();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn functions_that_gain_and_lose_keys() {
    let pass = |spec, counts| (spec, spec, End::Pass, counts);
    answers([
        ("BagRuntime", "BagRuntimeRtFun", End::Pass, (2, 4, 1)),
        pass("BagSparse", (2, 4, 1)),
        pass("CopyBagRoom", (7, 11, 3)),
        pass("CopySelect", (24, 32, 5)),
        pass("FunMerge", (41, 41, 4)),
        pass("FunMergeOver", (10, 16, 3)),
        pass("MapEmptyBag", (16, 41, 7)),
        pass("MapZeroBit", (3, 5, 2)),
        ("MapBound", "MapBound", violated("TypeOK"), (9, 12, 4)),
    ]);
}

#[test]
fn functions_built_in_an_invariant() {
    let holds = |spec, cfg, counts| (spec, cfg, End::Pass, counts);
    answers([
        holds("MapExceptSetKey", "MapExceptSetKey", (4, 8, 1)),
        holds("MapLiteralFirst", "MapLiteralFirstHolds", (2, 4, 1)),
        holds("MapLiteralNested", "MapLiteralNestedHolds", (2, 4, 1)),
        holds("MapSortInterval", "MapSortIntervalInt", (3, 5, 2)),
        holds("MapSortShapes", "MapSortShapesTuple", (4, 6, 2)),
        holds("MapStoreMixed", "MapStoreMixedHolds", (4, 6, 2)),
        holds("RecordKeyExcept", "RecordKeyExcept", (2, 4, 1)),
        holds(
            "RecordPackedSequenceKey",
            "RecordPackedSequenceKey",
            (2, 3, 2),
        ),
    ]);
}

#[test]
fn functions_tlc_fails_on() {
    let fails = |spec, cfg, inv: &str, counts| (spec, cfg, invariant_error(inv), counts);
    answers([
        ("MapApplyErr", "MapApplyErr", End::NextError, (4, 4, 2)),
        fails("MapApplyInv", "MapApplyInv", "Inv", (1, 1, 1)),
        fails("MapClash", "MapClashCmpBool", "CmpBool", (1, 4, 1)),
        fails("MapClash", "MapClashInInt", "InInt", (1, 4, 1)),
        fails("MapClash", "MapClashInValues", "InValues", (3, 4, 1)),
        fails("MapCmpErr", "MapCmpErrCmpInt", "CmpInt", (1, 2, 1)),
        fails("MapCmpErr", "MapCmpErrInNat", "InNat", (1, 1, 1)),
        fails("MapCmpErr", "MapCmpErrInRec", "InRec", (2, 2, 1)),
        fails("MapDomRange", "MapDomRange", "Inv", (2, 2, 2)),
    ]);
}

#[test]
fn a_network_of_functions_with_a_long_search() {
    answers([(
        "RuntimeFcn",
        "RuntimeFcnTrace",
        violated("Calm"),
        (24, 24, 3),
    )]);
}

/// A shared field whose sets raise an error is compared before a later name that differs, whichever
/// side has it, and no field is compared past a name that differs
#[test]
fn record_sets_that_share_a_field() {
    let cases = [
        ("RecordSetsSharedLeft", invariant_error("Left"), (2, 2, 2)),
        ("RecordSetsSharedRight", invariant_error("Right"), (2, 2, 2)),
        ("RecordSetsSharedSooner", End::Pass, (2, 3, 2)),
        ("RecordSetsSharedLater", End::Pass, (2, 3, 2)),
        ("RecordSetsSharedSame", End::Pass, (2, 3, 2)),
    ];
    for (cfg, end, counts) in cases {
        Case::regress("RecordSetsShared", cfg).compiles(end, counts);
    }
}

/// Two functions merged with `@@`, one built by `:>` at a key known only at run time
#[test]
fn a_merge_of_functions_on_keys_of_the_moment() {
    Case::repo("crates/ptx/fixtures", "SwapKeys", "SwapKeys")
        .answers_on_gpus(End::Pass, (7, 33, 5));
}
