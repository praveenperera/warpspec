//! Compact known small value representations: order independence, finite-domain sequences,
//! mixed-length tuple enumerations, backend/storage parity, and runtime encoding traps

#[path = "support/parity.rs"]
mod parity;
#[path = "support/tlc.rs"]
mod tlc;

use std::path::Path;

use parity::{Case, Decline, End, on_checker_stack, repo_root};
use tlc::{run_tlc, write_case};
use warpspec_gen::pipeline::{
    CompileRequest, CompileTarget, DeclineReason, Sort, VarRepr, compile, lower::LowerError,
};

#[test]
fn homogeneous_mixed_length_tuples_compile_for_gpu_without_interning() {
    on_checker_stack(|| {
        let homo = Case::new(
            "HomoSeq",
            r#"EXTENDS Naturals, Sequences
VARIABLE x
Init == x = <<1>>
Next ==
    \/ x' = <<1>>
    \/ x' = <<1, 2>>
    \/ x' = <<>>
Inv == Len(x) <= 2"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        homo.compiles(End::Pass, (3, 10, 2));
        homo.with_input(CompileRequest::verdict(CompileTarget::Gpu), |input| {
            let pkg = compile(input, Default::default()).expect("homogeneous seq compiles on GPU");
            assert!(!pkg.plan().schema.uses_intern);
            assert_eq!(
                pkg.plan().schema.vars[0].sort,
                Sort::Seq(Box::new(Sort::Int))
            );
        });

        let hetero = Case::new(
            "HeteroSeq",
            r#"EXTENDS Naturals, Sequences
CONSTANT NIL, k1
VARIABLE x
Init == x = NIL
Next == x' \in {NIL, <<k1>>, <<k1, 1>>}"#,
            "CONSTANT NIL = NIL\nCONSTANT k1 = k1\nINIT Init\nNEXT Next\n",
        );
        hetero.with_input(CompileRequest::verdict(CompileTarget::Gpu), |input| {
            let err = compile(input, Default::default())
                .expect_err("heterogeneous Dynamic enum must decline on GPU");
            assert!(
                matches!(
                    err,
                    LowerError::Declined(DeclineReason::InternedHandle { .. })
                ),
                "expected InternedHandle decline on GPU, got {err:?}"
            );
        });
    });
}

/// Builds a record-tag chain `[tag |-> "s1"]`..`[tag |-> "s{count}"]` that outruns analysis's
/// 48-round fixpoint cap, so the late transition only fires at runtime after layout selection has
/// already closed `args`/`q`
fn check_corpus_models_at(root: &Path) -> bool {
    let required = [
        "corpus/examples/specifications/btree/MCbtree.cfg",
        "corpus/examples/specifications/btree/kvstore.cfg",
        "corpus/examples/specifications/SpecifyingSystems/CachingMemory/MCInternalMemory.cfg",
        "corpus/examples/specifications/SpecifyingSystems/CachingMemory/MCWriteThroughCache.cfg",
        "corpus/examples/specifications/SpecifyingSystems/Liveness/MCLiveInternalMemory.cfg",
        "corpus/examples/specifications/SpecifyingSystems/Liveness/MCLiveWriteThroughCache.cfg",
        "corpus/examples/specifications/Disruptor/MCDisruptor_MPMC.cfg",
        "corpus/examples/specifications/Disruptor/MCDisruptor_SPMC.cfg",
        "corpus/examples/specifications/Bakery-Boulangerie/MCBoulanger.cfg",
    ];
    if !required.iter().all(|rel| root.join(rel).is_file()) {
        eprintln!("skipped: no corpus/examples checkout");
        return false;
    }

    let cpu = parity::CPU;

    Case::repo("corpus/examples/specifications/btree", "MCbtree", "MCbtree").with_input(
        cpu,
        |input| {
            let btree = compile(input, Default::default()).expect("MCbtree compiles");
            let btree_schema = &btree.plan().schema;
            assert_eq!(
                btree_schema.state_words, 6,
                "MCbtree regressed from 6 state words: {:#?}",
                btree_schema.vars
            );
            assert!(
                !btree_schema.uses_intern,
                "MCbtree should not require heap interning: {:#?}",
                btree_schema.vars
            );
        },
    );

    Case::repo(
        "corpus/examples/specifications/SpecifyingSystems/CachingMemory",
        "MCInternalMemory",
        "MCInternalMemory",
    )
    .with_input(cpu, |input| {
        let imem = compile(input, Default::default()).expect("MCInternalMemory compiles");
        assert!(
            !imem.plan().schema.uses_intern,
            "MCInternalMemory should stay packed: {:#?}",
            imem.plan().schema.vars
        );
        assert_eq!(
            imem.plan().schema.state_words,
            1,
            "MCInternalMemory state words regressed: {}",
            imem.plan().schema.state_words
        );
    });

    Case::repo(
        "corpus/examples/specifications/SpecifyingSystems/CachingMemory",
        "MCWriteThroughCache",
        "MCWriteThroughCache",
    )
    .with_input(cpu, |input| {
        let wtc = compile(input, Default::default()).expect("MCWriteThroughCache compiles");
        assert!(
            !wtc.plan().schema.uses_intern,
            "MCWriteThroughCache should stay packed: {:#?}",
            wtc.plan().schema.vars
        );
        assert_eq!(
            wtc.plan().schema.state_words,
            1,
            "MCWriteThroughCache state words regressed: {}",
            wtc.plan().schema.state_words
        );
    });

    for (dir, name, max_words) in [
        (
            "corpus/examples/specifications/SpecifyingSystems/Liveness",
            "MCLiveInternalMemory",
            1u64,
        ),
        (
            "corpus/examples/specifications/SpecifyingSystems/Liveness",
            "MCLiveWriteThroughCache",
            1u64,
        ),
        ("corpus/examples/specifications/btree", "kvstore", 1u64),
        (
            "corpus/examples/specifications/Disruptor",
            "MCDisruptor_MPMC",
            3u64,
        ),
        (
            "corpus/examples/specifications/Disruptor",
            "MCDisruptor_SPMC",
            3u64,
        ),
    ] {
        Case::repo(dir, name, name).with_input(cpu, |input| {
            let compiled =
                compile(input, Default::default()).unwrap_or_else(|e| panic!("{name}: {e:?}"));
            let schema = &compiled.plan().schema;
            assert!(
                schema.state_words <= max_words,
                "{name} state words regressed to {} (expected <= {max_words}): {:#?}",
                schema.state_words,
                schema.vars
            );
        });
    }

    Case::repo(
        "corpus/examples/specifications/Bakery-Boulangerie",
        "MCBoulanger",
        "MCBoulanger",
    )
    .with_input(cpu, |input| {
        let boulanger = compile(input, Default::default()).expect("MCBoulanger compiles");
        let schema = &boulanger.plan().schema;
        assert_eq!(
            schema.state_words,
            1,
            "MCBoulanger regressed from 1 state word (total_bits={}): {:#?}",
            schema.total_bits.bits(),
            schema.vars
        );
        assert!(
            schema.total_bits.bits() <= 62,
            "MCBoulanger regressed past 62 bits ({}): {:#?}",
            schema.total_bits.bits(),
            schema.vars
        );
    });
    true
}

#[test]
fn corpus_models_keep_compact_state_words() {
    on_checker_stack(|| {
        let _ = check_corpus_models_at(&repo_root());
    });
}

#[test]
fn corpus_guard_skips_cleanly_without_corpus_checkout() {
    let empty = tempfile::tempdir().expect("empty tempdir");
    assert!(!check_corpus_models_at(empty.path()));
}

#[test]
fn synthetic_btree_and_caching_memory_keep_compact_state_words() {
    on_checker_stack(|| {
        let cpu = parity::CPU;

        // Tracked btree-shaped model: NIL | <<k>> | <<k, v>> mixed-length tuple argument register
        let btree_cfg = "INIT Init
NEXT Next
CONSTANT NIL = NIL
CONSTANT Keys = {k1, k2}
CONSTANT Vals = {v1, v2}
CHECK_DEADLOCK FALSE
";
        let btree_body = r#"EXTENDS Naturals, Sequences
CONSTANTS NIL, Keys, Vals
VARIABLES pc, args, ret
Init == pc = "idle" /\ args = NIL /\ ret = NIL
Next ==
    \/ /\ pc = "idle" /\ \E k \in Keys : pc' = "get" /\ args' = <<k>> /\ UNCHANGED ret
    \/ /\ pc = "idle" /\ \E k \in Keys, v \in Vals : pc' = "put" /\ args' = <<k, v>> /\ UNCHANGED ret
    \/ /\ pc = "get" /\ pc' = "idle" /\ ret' = args[1] /\ args' = NIL
    \/ /\ pc = "put" /\ pc' = "idle" /\ ret' = args[2] /\ args' = NIL
"#;
        Case::new("SynthBtree", btree_body, btree_cfg).with_input(cpu, |input| {
            let compiled = compile(input, Default::default()).expect("SynthBtree compiles");
            let schema = &compiled.plan().schema;
            assert!(
                !schema.uses_intern,
                "SynthBtree should stay packed without interning: {:#?}",
                schema.vars
            );
            assert!(
                schema.state_words <= 2,
                "SynthBtree state_words regressed: {} ({:#?})",
                schema.state_words,
                schema.vars
            );
        });

        // Tracked caching-memory-shaped model:
        // - memInt holds <<p, NoVal | RdRec | WrRec>> (uniform tuple with mixed FiniteDomain column)
        // - buf holds [Proc -> NoVal | Val | RdRec | WrRec]
        // - memQ holds bounded Seq(NoVal | RdRec | WrRec)
        let cache_cfg = "INIT Init
NEXT Next
CONSTANT NoVal = NoVal
CONSTANT Proc = {p1, p2}
CONSTANT Adr = {a1, a2}
CONSTANT Val = {v1, v2}
CHECK_DEADLOCK FALSE
";
        let cache_body = r#"EXTENDS Naturals, Sequences
CONSTANTS NoVal, Proc, Adr, Val
VARIABLES ctl, buf, mem, memInt, memQ
RdReq(a) == [op |-> "Rd", adr |-> a]
WrReq(a, v) == [op |-> "Wr", adr |-> a, val |-> v]
Init ==
    /\ ctl = [p \in Proc |-> "rdy"]
    /\ buf = [p \in Proc |-> NoVal]
    /\ mem = [a \in Adr |-> NoVal]
    /\ \E p \in Proc : memInt = <<p, NoVal>>
    /\ memQ = <<>>
Next ==
    \/ \E p \in Proc, a \in Adr :
        /\ ctl[p] = "rdy"
        /\ buf' = [buf EXCEPT ![p] = RdReq(a)]
        /\ ctl' = [ctl EXCEPT ![p] = "busy"]
        /\ memInt' = <<p, RdReq(a)>>
        /\ UNCHANGED <<mem, memQ>>
    \/ \E p \in Proc, a \in Adr, v \in Val :
        /\ ctl[p] = "rdy"
        /\ buf' = [buf EXCEPT ![p] = WrReq(a, v)]
        /\ ctl' = [ctl EXCEPT ![p] = "busy"]
        /\ memInt' = <<p, WrReq(a, v)>>
        /\ UNCHANGED <<mem, memQ>>
    \/ \E p \in Proc :
        /\ ctl[p] = "busy" /\ Len(memQ) < 2
        /\ memQ' = Append(memQ, buf[p])
        /\ buf' = [buf EXCEPT ![p] = NoVal]
        /\ ctl' = [ctl EXCEPT ![p] = "rdy"]
        /\ UNCHANGED <<mem, memInt>>
    \/ /\ Len(memQ) > 0
       /\ IF Head(memQ) /= NoVal /\ Head(memQ).op = "Wr"
          THEN mem' = [mem EXCEPT ![Head(memQ).adr] = Head(memQ).val]
          ELSE UNCHANGED mem
       /\ memQ' = Tail(memQ)
       /\ UNCHANGED <<ctl, buf, memInt>>
"#;
        Case::new("SynthCache", cache_body, cache_cfg).with_input(cpu, |input| {
            let compiled = compile(input, Default::default()).expect("SynthCache compiles");
            let schema = &compiled.plan().schema;
            assert!(
                !schema.uses_intern,
                "SynthCache should stay packed without interning: {:#?}",
                schema.vars
            );
            assert!(
                schema.state_words <= 2,
                "SynthCache state_words regressed: {} ({:#?})",
                schema.state_words,
                schema.vars
            );
        });
    });
}

#[test]
fn late_record_tags_do_not_mix_during_widening() {
    on_checker_stack(|| {
        let cfg = "INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
";
        let body = r#"EXTENDS Naturals
VARIABLES step, msgs
Init == step = 0 /\ msgs = {[type |-> "z", v |-> 1]}
Next ==
    \/ /\ step = 0 /\ step' = 1 /\ msgs' = msgs \cup {[type |-> "z", v |-> k] : k \in 1..3}
    \/ /\ step = 1 /\ step' = 2 /\ msgs' = msgs \cup {[type |-> "y", v |-> k] : k \in 11..13}
    \/ /\ step = 2 /\ step' = 3 /\ UNCHANGED msgs
    \/ /\ step = 3 /\ step' = 4 /\ UNCHANGED msgs
    \/ /\ step = 4 /\ step' = 5 /\ UNCHANGED msgs
    \/ /\ step = 5 /\ step' = 6 /\ msgs' = msgs \cup {[type |-> "m", v |-> k] : k \in 21..23}
    \/ /\ step = 6 /\ step' = 7 /\ UNCHANGED msgs
    \/ /\ step = 7 /\ step' = 8 /\ msgs' = msgs \cup {[type |-> "a", v |-> k] : k \in 31..33}
"#;
        let dir = write_case("LateTag", body, cfg);
        let tlc = run_tlc(dir.path(), "LateTag", "LateTag.cfg");
        let case = Case::new("LateTag", body, cfg);
        let ran = case.run();
        assert_eq!(ran.reference.end, End::Pass);
        let expected = ran.reference.counts.expect("LateTag counts");
        if let Some(tlc) = tlc {
            assert_eq!(tlc.exit, 0);
            assert_eq!((tlc.distinct, tlc.generated, tlc.depth), expected);
        }
        let compiled = case.compiles(End::Pass, expected);
        let schema = &compiled.package.plan().schema;
        assert_eq!(
            schema.state_words, 1,
            "LateTag regressed past 1 state word: {:#?}",
            schema.vars
        );
        let msgs = schema
            .vars
            .iter()
            .find(|v| v.name == "msgs")
            .expect("msgs variable");
        assert_eq!(
            msgs.bit_width().bits(),
            12,
            "LateTag msgs widened unrelated tags: {msgs:#?}"
        );
    });
}
