//! Per-type sequence capacities and bit-packed temporary queues across CPU and GPU backends

#[path = "support/parity.rs"]
mod parity;

use std::path::{Path, PathBuf};
use std::process::Command;

use parity::{Case, Compiled, End, rustc_agrees};
use warpspec_abi::FaultCause;
use warpspec_cranelift::{FirstFailure, TracedModel};
use warpspec_lir::ir::{Int, Ty};

fn first_fault(model: &Compiled, cause: FaultCause) {
    for m in model.modules() {
        let traced = TracedModel::compile(m).expect("compile traced model");
        if let Some(FirstFailure::Overflow { fault, .. }) = traced.first_failure(&m.meta.init, None)
        {
            assert_eq!(fault.cause(), cause);
            continue;
        }
        // some tests trigger the eval error one step after Init (after Tail empties the queue)
        let mut found = None;
        let mut nexts: Vec<Vec<u64>> = Vec::new();
        traced.traced_successors(&m.meta.init, &mut |_, s| nexts.push(s.to_vec()));
        for s in nexts {
            if let Some(FirstFailure::Overflow { fault, .. }) = traced.first_failure(&s, None) {
                found = Some(fault.cause());
                break;
            }
        }
        assert_eq!(found, Some(cause), "expected a successor fault");
    }
}

/// Checks that the compiled module contains no large unpacked sequence array for packed queues
fn assert_no_large_seq_array(model: &Compiled, min_len: u64) {
    fn has_large_array(ty: &Ty, min_len: u64) -> bool {
        match ty {
            Ty::Array(elem, len) => *len >= min_len || has_large_array(elem, min_len),
            Ty::Tuple(xs) => xs.iter().any(|x| has_large_array(x, min_len)),
            Ty::Bool | Ty::Int(_) | Ty::Unit => false,
        }
    }
    let m = model.package.lir().expect("verdict LIR");
    for f in &m.funcs {
        for local in &f.locals {
            assert!(
                !has_large_array(&local.ty, min_len),
                "unexpected large array local {} : {:?} in {}",
                local.name,
                local.ty,
                f.name
            );
        }
    }
}

#[test]
fn packed_queue_inline_word_and_multiword_tail_canonical_zero_padding() {
    // Inline layout: 5-bit records (3-bit clock 0..7 + 2-bit tag), len <= 6 -> single u64
    let inline_case = Case::new(
        "PackedInline",
        r#"EXTENDS Naturals, Sequences
VARIABLES q, seen
Init == q = <<>> /\ seen = FALSE
Push == /\ \/ /\ Len(q) < 2
              /\ \E t \in {"req", "ack", "rel"} :
                 \E c \in 0..1 :
                   q' = Append(q, [clock |-> c, type |-> t])
           \/ /\ Len(q) = 2
              /\ q' = Append(q, [clock |-> 2, type |-> "rel"])
        /\ seen' = seen
Pop == /\ Len(q) > 0
       /\ q' = Tail(q)
       /\ seen' = (Head(q).clock = 1 \/ seen)
\* Verify Tail clears vacated high bits so equal logical queues match bit-for-bit
RoundTrip ==
    /\ Len(q) = 2
    /\ Tail(Append(q, [clock |-> 2, type |-> "rel"])) = <<q[2], [clock |-> 2, type |-> "rel"]>>
    /\ q' = Tail(q)
    /\ seen' = TRUE
Next == Push \/ Pop \/ RoundTrip
Inv == /\ Len(q) <= 3
       /\ (Len(q) > 0 => Head(q) = q[1])
       /\ (Len(q) = 2 => Tail(Append(q, [clock |-> 0, type |-> "req"])) = <<q[2], [clock |-> 0, type |-> "req"]>>)
       \* Comparing against a tuple whose element is outside packed bounds must return FALSE, never trap
       /\ q /= <<[clock |-> 999, type |-> "req"]>>"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let inline = inline_case.run();
    let inline_ref = inline.reference.counts.expect("inline counts");
    assert_eq!(inline.reference.end, End::Pass);
    let inline_model = inline_case.compiles(End::Pass, inline_ref);
    assert_no_large_seq_array(&inline_model, 4);

    // Word layout: 3-bit tuple ({"read","write"} x 1..3), max_len = 21 -> (u64, u64)
    let word_case = Case::new(
        "PackedWord",
        r#"EXTENDS Naturals, Sequences
VARIABLES q, mode, v
Init == q = <<>> /\ mode = "fill" /\ v = 1
Fill == /\ mode = "fill"
        /\ Len(q) < 21
        /\ q' = Append(q, <<"read", v>>)
        /\ v' = (v % 3) + 1
        /\ mode' = IF Len(q) + 1 = 21 THEN "shift" ELSE "fill"
Shift == /\ mode = "shift"
         /\ q' = Append(Tail(q), <<"write", 2>>)
         /\ UNCHANGED v
         /\ mode' = "drain"
Drain == /\ mode = "drain"
         /\ Len(q) > 0
         /\ q' = Tail(q)
         /\ UNCHANGED <<mode, v>>
Next == Fill \/ Shift \/ Drain
Inv == /\ Len(q) <= 21
       /\ (Len(q) >= 2 => Tail(q)[1] = q[2])
       /\ (Len(q) = 21 => Head(Tail(q)) = q[2] /\ Tail(q)[20] = q[21])
       /\ (Len(q) = 1 => Tail(q) = <<>>)"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let word = word_case.run();
    let word_ref = word.reference.counts.expect("word counts");
    assert_eq!(word.reference.end, End::Pass);
    let word_model = word_case.compiles(End::Pass, word_ref);
    // Word layout uses (u64, u64), never a 21-element tuple array
    assert_no_large_seq_array(&word_model, 10);

    // Multi-word layout: 6-bit record (0..15 x {"a","b","c"}), per_word = 10, max_len = 13 -> Words(2)
    let multi_case = Case::new(
        "PackedMultiWord",
        r#"EXTENDS Naturals, Sequences
VARIABLES q, mode
Init == q = <<>> /\ mode = "fill"
Fill == /\ mode = "fill"
        /\ Len(q) < 13
        /\ q' = Append(q, [k |-> Len(q), tag |-> IF Len(q) % 3 = 0 THEN "a" ELSE IF Len(q) % 3 = 1 THEN "b" ELSE "c"])
        /\ mode' = IF Len(q) + 1 = 13 THEN "shift" ELSE "fill"
Shift == /\ mode = "shift"
         /\ q' = Append(Tail(q), [k |-> 15, tag |-> "b"])
         /\ mode' = "drain"
Drain == /\ mode = "drain"
         /\ Len(q) > 0
         /\ q' = Tail(q)
         /\ UNCHANGED mode
Next == Fill \/ Shift \/ Drain
Inv == /\ Len(q) <= 13
       /\ (Len(q) = 11 => Head(Tail(q)) = q[2] /\ Tail(q)[10] = q[11])
       /\ (Len(q) = 12 => Tail(q)[10] = q[11] /\ Tail(q)[11] = q[12])
       /\ (Len(q) = 13 => Tail(q)[10] = q[11] /\ Tail(q)[12] = q[13])
       /\ (Len(q) = 1 => Tail(q) = <<>>)"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let multi = multi_case.run();
    let multi_ref = multi.reference.counts.expect("multi counts");
    assert_eq!(multi.reference.end, End::Pass);
    let multi_model = multi_case.compiles(End::Pass, multi_ref);
    // Words(2) uses (u64, [u64; 2]), never a 13-element array
    assert_no_large_seq_array(&multi_model, 10);

    rustc_agrees(&[
        inline_model.runs_on_gpus(),
        word_model.runs_on_gpus(),
        multi_model.runs_on_gpus(),
    ]);
}

#[test]
fn packed_queue_at_capacity_overflow_stops_cleanly() {
    // Open queue growing past default 1-word open_seq_len must stop with EncodingLimit, never wrap
    let case = Case::new(
        "PackedCapOverflow",
        r#"EXTENDS Naturals, Sequences
VARIABLES q, step, k
Init == q = <<>> /\ step = 0 /\ k = 0
Next == /\ step < 20
        /\ step' = step + 1
        /\ k' = (k + 1) % 8
        /\ q' = Append(q, [k |-> k, tag |-> IF k < 4 THEN "a" ELSE "b"])"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    // 21 distinct states (step 0..=20), 21 generated, depth 21
    case.stops(End::Pass, Some((21, 21, 21)), None);
}

#[test]
fn tail_of_tuple_without_stored_sequence_matches_tlc() {
    // No stored sequence exists: Tail(<<a, b, c>>) must reserve capacity >= 2 and never read 0.
    let head_viol = Case::new(
        "TailTupleHeadViol",
        r#"EXTENDS Naturals, Sequences
VARIABLES a, b, c
Init == a = 0 /\ b = 0 /\ c = 0
Next == a' \in 0..2 /\ b' \in 0..2 /\ c' = a
Inv == Head(Tail(<<a, b, c>>)) /= 2"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let head_ran = head_viol.run();
    let head_counts = head_ran.reference.counts.expect("tail tuple head counts");
    assert_eq!(head_ran.reference.end, End::Violated("Inv".into()));
    let head_model = head_viol.compiles(End::Violated("Inv".into()), head_counts);

    let idx1_viol = Case::new(
        "TailTupleIdx1Viol",
        r#"EXTENDS Naturals, Sequences
VARIABLES a, b, c
Init == a = 0 /\ b = 0 /\ c = 0
Next == a' \in 0..2 /\ b' \in 0..2 /\ c' = a
Inv == Tail(<<a, b, c>>)[1] /= 2"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let idx1_ran = idx1_viol.run();
    let idx1_counts = idx1_ran.reference.counts.expect("tail tuple idx1 counts");
    assert_eq!(idx1_ran.reference.end, End::Violated("Inv".into()));
    let idx1_model = idx1_viol.compiles(End::Violated("Inv".into()), idx1_counts);

    let idx2_viol = Case::new(
        "TailTupleIdx2Viol",
        r#"EXTENDS Naturals, Sequences
VARIABLES a, b, c
Init == a = 0 /\ b = 0 /\ c = 0
Next == a' \in 0..2 /\ b' \in 0..2 /\ c' = a
Inv == Tail(<<a, b, c>>)[2] /= 2"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let idx2_ran = idx2_viol.run();
    let idx2_counts = idx2_ran.reference.counts.expect("tail tuple idx2 counts");
    assert_eq!(idx2_ran.reference.end, End::Violated("Inv".into()));
    let idx2_model = idx2_viol.compiles(End::Violated("Inv".into()), idx2_counts);

    // Branch joining a 1-tuple and Tail of a 3-tuple, plus direct Head=b and recursive Sum.
    let branch_and_sum = Case::new(
        "TailTupleBranchAndSum",
        r#"EXTENDS Naturals, Sequences
VARIABLES a, b, c
RECURSIVE Sum(_)
Sum(s) == IF s = <<>> THEN 0 ELSE Head(s) + Sum(Tail(s))
Init == a = 0 /\ b = 0 /\ c = 0
Next == a' \in 0..2 /\ b' \in 0..2 /\ c' = a
Inv == /\ (LET t == IF a = 1 THEN <<a>> ELSE Tail(<<a, b, c>>) IN Len(t) \in 1..2)
       /\ Head(Tail(<<a, b, c>>)) = b
       /\ Sum(<<a, b, c>>) = a + b + c"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let bs_model = branch_and_sum.compiles(End::Pass, (27, 244, 3));

    rustc_agrees(&[
        &head_model,
        &idx1_model,
        &idx2_model,
        bs_model.runs_on_gpus(),
    ]);
}

#[test]
fn temporary_elements_outside_state_range_do_not_overflow() {
    let base = r#"EXTENDS Naturals, Sequences
VARIABLES q, x
Init == q = <<>> /\ x = 0
Push == Len(q) < 3 /\ \E v \in 0..2 : q' = Append(q, v) /\ x' = v
Pop  == Len(q) > 0 /\ q' = Tail(q) /\ x' = Head(q)
Next == Push \/ Pop"#;
    let invs = [
        (
            "TempAppendOor",
            "Inv == Append(q, x + 100)[Len(q) + 1] = x + 100",
        ),
        (
            "TempExceptOor",
            "Inv == Len(q) > 0 => [q EXCEPT ![1] = @ + 50][1] = q[1] + 50",
        ),
        (
            "TempConcatOor",
            "Inv == (q \\o <<x + 7, x + 9>>)[Len(q) + 2] = x + 9",
        ),
        (
            "TempFnCtorOor",
            "Inv == LET f == [i \\in 1..Len(q) |-> q[i] + 10] IN Len(q) > 0 => f[1] = q[1] + 10",
        ),
        (
            "TempTailTupleOor",
            "Inv == Head(Tail(<<x, x + 5, x + 6>>)) = x + 5",
        ),
        (
            "TempSetMapOor",
            "Inv == \\A r \\in {Append(s, x + 3) : s \\in {q, <<x>>}} : r[Len(r)] = x + 3",
        ),
    ];
    let mut models = Vec::new();
    for (name, inv) in invs {
        let case = Case::new(
            name,
            &format!("{base}\n{inv}"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        models.push(case.compiles(End::Pass, (66, 181, 5)));
    }

    // Queue of {"a", "b"} to which a variable holding "y" or "z" is appended
    let str_case = Case::new(
        "TempExtraStrAtoms",
        r#"EXTENDS Naturals, Sequences
VARIABLES q, extra
Init == q = <<>> /\ extra = "y"
Push == Len(q) < 2 /\ \E s \in {"a", "b"} : q' = Append(q, s) /\ extra' = IF extra = "y" THEN "z" ELSE "y"
Pop  == Len(q) > 0 /\ q' = Tail(q) /\ UNCHANGED extra
Next == Push \/ Pop
Inv  == Append(q, extra)[Len(q) + 1] = extra"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let str_ran = str_case.run();
    let str_counts = str_ran.reference.counts.expect("str counts");
    assert_eq!(str_ran.reference.end, End::Pass);
    let str_model = str_case.compiles(End::Pass, str_counts);
    models.push(str_model);

    let refs: Vec<&Compiled> = models.iter().collect();
    rustc_agrees(&refs);
}

#[test]
fn unknown_length_temporaries_reserve_full_capacity() {
    let base = r#"EXTENDS Naturals, Sequences
VARIABLES q, x
Init == q = <<>> /\ x = 0
Push == Len(q) < 3 /\ \E v \in 0..2 : q' = Append(q, v) /\ x' = v
Pop  == Len(q) > 0 /\ q' = Tail(q) /\ x' = Head(q)
Next == Push \/ Pop"#;
    let cases = [
        (
            "UnknownLenQuant",
            r#"Inv == \A s \in {q \o q, q} : Len(Append(s, 1)) \in {Len(q) + 1, 2 * Len(q) + 1}"#,
        ),
        (
            "UnknownLenRecExcept",
            r#"Inv == LET r == [a |-> q \o q, b |-> x] IN Len(Append([r EXCEPT !.b = 1].a, 1)) = 2 * Len(q) + 1"#,
        ),
        (
            "UnknownLenChoose",
            r#"Inv == LET s == CHOOSE t \in {q \o q, q \o q \o q} : Len(t) = 3 * Len(q) IN Len(Append(s, 2)) = 3 * Len(q) + 1"#,
        ),
        (
            "UnknownLenSubSeq",
            r#"Inv == \A s \in {SubSeq(q \o q, 1, n) : n \in 0..(2 * Len(q))} : Len(Append(s, 1)) = Len(s) + 1"#,
        ),
        (
            "UnknownLenRecAcc",
            r#"RECURSIVE Grow(_, _)
Grow(n, s) == IF n = 0 THEN s ELSE Grow(n - 1, Append(s, 1))
Inv == Len(Grow(4, q)) = Len(q) + 4"#,
        ),
    ];
    let mut models = Vec::new();
    for (name, inv) in cases {
        let case = Case::new(
            name,
            &format!("{base}\n{inv}"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        models.push(case.compiles(End::Pass, (66, 181, 5)));
    }
    let refs: Vec<&Compiled> = models.iter().collect();
    rustc_agrees(&refs);
}

#[test]
fn packed_queue_empty_head_tail_and_oob_indexing_raise_eval_error() {
    let head_empty = Case::new(
        "EmptyHead",
        r#"EXTENDS Naturals, Sequences
VARIABLES q, x
Init == q = <<[a |-> 1, b |-> "x"]>> /\ x = 0
Next == \/ /\ Len(q) > 0 /\ q' = Tail(q) /\ x' = Head(q).a
        \/ /\ Len(q) = 0 /\ x' = Head(q).a /\ UNCHANGED q"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let head_ran = head_empty.run();
    let head_counts = head_ran.reference.counts.expect("empty head counts");
    assert_eq!(head_ran.reference.end, End::NextError);
    let head_model = head_empty.compiles(End::NextError, head_counts);
    first_fault(&head_model, FaultCause::ModuleError);

    let tail_empty = Case::new(
        "EmptyTail",
        r#"EXTENDS Naturals, Sequences
VARIABLE q
Init == q = <<[a |-> 1, b |-> "x"]>>
Next == q' = Tail(q)"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let tail_ran = tail_empty.run();
    let tail_counts = tail_ran.reference.counts.expect("empty tail counts");
    assert_eq!(tail_ran.reference.end, End::NextError);
    let tail_model = tail_empty.compiles(End::NextError, tail_counts);
    first_fault(&tail_model, FaultCause::ModuleError);

    let oob_zero = Case::new(
        "OobZero",
        r#"EXTENDS Naturals, Sequences
VARIABLES q, x
Init == q = <<[a |-> 1, b |-> "x"]>> /\ x = 0
Next == x' = q[0].a /\ UNCHANGED q"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let oob_zero_ran = oob_zero.run();
    let oob_zero_counts = oob_zero_ran.reference.counts.expect("oob zero counts");
    assert_eq!(oob_zero_ran.reference.end, End::NextError);
    let oob_zero_model = oob_zero.compiles(End::NextError, oob_zero_counts);
    first_fault(&oob_zero_model, FaultCause::EvalError);

    let oob_hi = Case::new(
        "OobHigh",
        r#"EXTENDS Naturals, Sequences
VARIABLES q, x
Init == q = <<[a |-> 1, b |-> "x"]>> /\ x = 0
Next == x' = q[Len(q) + 1].a /\ UNCHANGED q"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let oob_hi_ran = oob_hi.run();
    let oob_hi_counts = oob_hi_ran.reference.counts.expect("oob high counts");
    assert_eq!(oob_hi_ran.reference.end, End::NextError);
    let oob_hi_model = oob_hi.compiles(End::NextError, oob_hi_counts);
    first_fault(&oob_hi_model, FaultCause::EvalError);

    rustc_agrees(&[&head_model, &tail_model, &oob_zero_model, &oob_hi_model]);
}

#[test]
fn packed_queue_subseq_and_except_edge_cases() {
    let subseq_ok = Case::new(
        "SubSeqOk",
        r#"EXTENDS Naturals, Sequences
VARIABLE q
Init == q = <<1, 2, 3>>
Next == \/ /\ Len(q) = 3 /\ q' = SubSeq(q, 2, 3)
        \/ /\ Len(q) = 2 /\ q' = SubSeq(q, 3, 2)
        \/ /\ Len(q) = 0 /\ q' = SubSeq(q, 1, 0)
Inv == /\ Len(q) <= 3
       /\ SubSeq(q, 2, 1) = <<>>"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let subseq_ran = subseq_ok.run();
    let subseq_counts = subseq_ran.reference.counts.expect("subseq counts");
    assert_eq!(subseq_ran.reference.end, End::Pass);
    let subseq_model = subseq_ok.compiles(End::Pass, subseq_counts);

    let subseq_oob = Case::new(
        "SubSeqOob",
        r#"EXTENDS Naturals, Sequences
VARIABLE q
Init == q = <<1, 2>>
Next == q' = SubSeq(q, 1, 3)"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let subseq_oob_ran = subseq_oob.run();
    let subseq_oob_counts = subseq_oob_ran.reference.counts.expect("subseq oob counts");
    assert_eq!(subseq_oob_ran.reference.end, End::NextError);
    let subseq_oob_model = subseq_oob.compiles(End::NextError, subseq_oob_counts);

    // EXCEPT in-bounds updates slot; OOB EXCEPT with out-of-range integer leaves queue unchanged
    let except_case = Case::new(
        "PackedExcept",
        r#"EXTENDS Naturals, Sequences
VARIABLES q, step
Init == q = <<1, 2, 3>> /\ step = 0
Next == \/ /\ step = 0 /\ q' = [q EXCEPT ![2] = 3] /\ step' = 1
        \/ /\ step = 1 /\ q' = [q EXCEPT ![0] = 999] /\ step' = 2
        \/ /\ step = 2 /\ q' = [q EXCEPT ![4] = 999] /\ step' = 3
        \/ /\ step = 3 /\ q' = Tail(q) /\ step' = 4
        \/ /\ step = 4 /\ q' = [q EXCEPT ![3] = 999] /\ step' = 5
Inv == /\ (step = 0 => q = <<1, 2, 3>>)
       /\ (step \in {1, 2, 3} => q = <<1, 3, 3>>)
       /\ (step \in {4, 5} => q = <<3, 3>>)"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let except_ran = except_case.run();
    let except_counts = except_ran.reference.counts.expect("except counts");
    assert_eq!(except_ran.reference.end, End::Pass);
    let except_model = except_case.compiles(End::Pass, except_counts);

    rustc_agrees(&[
        subseq_model.runs_on_gpus(),
        &subseq_oob_model,
        except_model.runs_on_gpus(),
    ]);
}

#[test]
fn packed_queue_concat_boundary_and_mixed_capacities() {
    // Mixed capacities in one spec: tiny Bool queue alongside wider Int sequence, plus Concat at full cap
    let mixed = Case::new(
        "MixedCapConcat",
        r#"EXTENDS Naturals, Sequences
VARIABLES small, big
Init == small = <<>> /\ big = <<>>
StepSmall == /\ Len(small) < 3
             /\ small' = Append(small, Len(small) % 2 = 0)
             /\ UNCHANGED big
ConcatEdge == /\ Len(small) = 3
              /\ small' = (small \o <<>>)
              /\ UNCHANGED big
PopSmall == /\ Len(small) > 0
            /\ small' = Tail(small)
            /\ UNCHANGED big
StepBig == /\ Len(big) < 12
           /\ big' = Append(big, Len(big))
           /\ UNCHANGED small
Next == StepSmall \/ ConcatEdge \/ PopSmall \/ StepBig
Inv == /\ Len(small) <= 3
       /\ Len(big) <= 12
       /\ (small \o <<>>) = small
       /\ (<<>> \o small) = small"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let mixed_ran = mixed.run();
    let mixed_counts = mixed_ran.reference.counts.expect("mixed counts");
    assert_eq!(mixed_ran.reference.end, End::Pass);
    let mixed_model = mixed.compiles(End::Pass, mixed_counts);
    // Neither packed sequence should materialize a 12-slot unpacked array
    assert_no_large_seq_array(&mixed_model, 12);

    // Check LIR registers actually contain u64 packed form for `small`
    let lir = mixed_model.package.lir().expect("verdict LIR");
    assert!(
        lir.funcs
            .iter()
            .any(|f| { f.locals.iter().any(|l| matches!(l.ty, Ty::Int(Int::U64))) }),
        "expected scalar u64 packed locals"
    );

    rustc_agrees(&[mixed_model.runs_on_gpus()]);
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("repo root")
}

fn warpspec_bin() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("CARGO_BIN_EXE_warpspec") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    let root = repo_root();
    for rel in ["target/release/warpspec", "target/debug/warpspec"] {
        let pb = root.join(rel);
        if pb.is_file() {
            return Some(pb);
        }
    }
    None
}

fn tla2tools_jar() -> Option<PathBuf> {
    let root = repo_root();
    let jar = root.join("tools/tla2tools.jar");
    jar.is_file().then_some(jar)
}

#[derive(Debug, PartialEq, Eq)]
struct TlcResult {
    exit: i32,
    generated: u64,
    distinct: u64,
}

fn run_tlc(jar: &Path, spec: &Path, cfg: &Path) -> Option<TlcResult> {
    let community = jar.parent()?.join("CommunityModules-deps.jar");
    let cp = if community.is_file() {
        format!("{}:{}", jar.to_str()?, community.to_str()?)
    } else {
        jar.to_str()?.to_owned()
    };
    let out = Command::new("timeout")
        .args([
            "-k",
            "3",
            "30",
            "java",
            "-XX:+UseParallelGC",
            "-cp",
            &cp,
            "tlc2.TLC",
            "-cleanup",
            "-noGenerateSpecTE",
            "-workers",
            "1",
            "-config",
            cfg.to_str()?,
            spec.to_str()?,
        ])
        .current_dir(spec.parent()?)
        .output()
        .ok()?;
    let text = String::from_utf8_lossy(&out.stdout);
    let mut generated = None;
    let mut distinct = None;
    for line in text.lines() {
        if let Some(rest) = line.split("states generated, ").nth(1) {
            if let Some(g) = line
                .split(" states generated")
                .next()
                .and_then(|s| s.split_whitespace().last())
                .and_then(|s| s.parse::<u64>().ok())
            {
                generated = Some(g);
            }
            if let Some(d) = rest
                .split(" distinct states found")
                .next()
                .and_then(|s| s.split_whitespace().last())
                .and_then(|s| s.parse::<u64>().ok())
            {
                distinct = Some(d);
            }
        }
    }
    Some(TlcResult {
        exit: out.status.code().unwrap_or(-1),
        generated: generated?,
        distinct: distinct?,
    })
}

#[test]
fn packed_queue_cli_modes_match_pinned_tlc() {
    let Some(bin) = warpspec_bin() else {
        eprintln!("skipped CLI parity: warpspec binary not built");
        return;
    };
    let jar = tla2tools_jar();
    let dir = tempfile::tempdir().expect("tempdir");

    let cases: [(&str, &str, &str, bool); 4] = [
        (
            "CliPackedRoundTrip",
            r#"EXTENDS Naturals, Sequences
VARIABLES q, log
Init == q = <<>> /\ log = 0
Push == /\ Len(q) < 4
        /\ \E t \in {"req", "ack"} :
           \E c \in 0..2 :
             q' = Append(q, [clock |-> c, type |-> t])
        /\ UNCHANGED log
Pop == /\ Len(q) > 0
       /\ q' = Tail(q)
       /\ log' = Head(q).clock
Edit == /\ Len(q) >= 2
        /\ q' = [q EXCEPT ![2] = [clock |-> 2, type |-> "ack"]]
        /\ UNCHANGED log
OobEdit == /\ Len(q) >= 1
           /\ q' = [q EXCEPT ![Len(q) + 1] = [clock |-> 999, type |-> "ack"]]
           /\ UNCHANGED log
Next == Push \/ Pop \/ Edit \/ OobEdit
Inv == /\ Len(q) <= 4
       /\ (Len(q) >= 2 => SubSeq(q, 2, Len(q)) = Tail(q))
       /\ SubSeq(q, 3, 1) = <<>>"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            false,
        ),
        (
            "CliEmptyHead",
            r#"EXTENDS Naturals, Sequences
VARIABLES q, x
Init == q = <<[a |-> 1, b |-> "x"]>> /\ x = 0
Next == \/ /\ Len(q) > 0 /\ q' = Tail(q) /\ x' = Head(q).a
        \/ /\ Len(q) = 0 /\ x' = Head(q).a /\ UNCHANGED q"#,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            false,
        ),
        (
            "CliCapOverflow",
            r#"EXTENDS Naturals, Sequences
VARIABLES q, step
Init == q = <<>> /\ step = 0
Next == /\ step < 20
        /\ step' = step + 1
        /\ q' = Append(q, [k |-> step % 8, tag |-> IF step % 2 = 0 THEN "a" ELSE "b"])"#,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            true,
        ),
        (
            "CliMixedCap",
            r#"EXTENDS Naturals, Sequences
VARIABLES small, big
Init == small = <<>> /\ big = <<>>
Next == \/ /\ Len(small) < 3 /\ small' = Append(small, Len(small) % 2 = 0) /\ UNCHANGED big
        \/ /\ Len(small) > 0 /\ small' = Tail(small) /\ UNCHANGED big
        \/ /\ Len(big) < 10 /\ big' = Append(big, Len(big)) /\ UNCHANGED small
Inv == (small \o <<>>) = small /\ Len(big) <= 10"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            false,
        ),
    ];

    let cache = dir.path().join("cache");
    std::fs::create_dir_all(&cache).expect("cache dir");

    for (name, body, cfg, overflows_compiled) in cases {
        let spec_path = dir.path().join(format!("{name}.tla"));
        let cfg_path = dir.path().join(format!("{name}.cfg"));
        std::fs::write(
            &spec_path,
            format!("---- MODULE {name} ----\n{body}\n====\n"),
        )
        .expect("write spec");
        std::fs::write(&cfg_path, cfg).expect("write cfg");

        let tlc = jar
            .as_deref()
            .and_then(|j| run_tlc(j, &spec_path, &cfg_path));

        let spill_dir = dir.path().join(format!("spill_{name}"));
        std::fs::create_dir_all(&spill_dir).expect("spill dir");
        let spill_str = spill_dir.to_str().expect("spill str").to_owned();
        let modes: [(&str, Vec<&str>); 5] = [
            ("auto", vec!["--cpu", "--threads", "1"]),
            (
                "jit",
                vec!["--cpu", "--cpu-backend", "jit", "--threads", "1"],
            ),
            (
                "rustc",
                vec!["--cpu", "--cpu-backend", "rustc", "--threads", "1"],
            ),
            (
                "compact",
                vec![
                    "--cpu",
                    "--cpu-backend",
                    "jit",
                    "--compact",
                    "4096",
                    "--threads",
                    "1",
                ],
            ),
            (
                "spill",
                vec![
                    "--cpu",
                    "--cpu-backend",
                    "jit",
                    "--compact",
                    "4096",
                    "--spill",
                    &spill_str,
                    "--spill-ram",
                    "1M",
                    "--threads",
                    "1",
                ],
            ),
        ];

        let mut auto_summary: Option<(i32, String, u64, u64)> = None;
        for (label, extra) in modes {
            let mut cmd = Command::new(&bin);
            cmd.env("CUDA_VISIBLE_DEVICES", "")
                .env("WARPSPEC_NO_GPU", "1")
                .env("WARPSPEC_CACHE_DIR", &cache)
                .arg("check")
                .arg(&spec_path)
                .arg(&cfg_path)
                .args(&extra)
                .arg("--json");
            if overflows_compiled && label != "auto" {
                cmd.arg("--no-auto-widen");
            }
            let out = cmd.output().expect("run warpspec");
            let exit = out.status.code().unwrap_or(-1);
            let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
                panic!(
                    "{name} [{label}] invalid json ({e}): stdout={} stderr={}",
                    String::from_utf8_lossy(&out.stdout),
                    String::from_utf8_lossy(&out.stderr)
                )
            });

            if overflows_compiled && label != "auto" {
                assert_eq!(
                    exit, 1,
                    "{name} [{label}] must stop cleanly with exit 1 on capacity overflow: {json}"
                );
                assert_eq!(
                    json["result"].as_str(),
                    Some("stopped"),
                    "{name} [{label}] expected stopped report: {json}"
                );
                continue;
            }

            let status = json["result"].as_str().unwrap_or("").to_owned();
            let counts = json["stats"]
                .as_object()
                .or_else(|| json["stopped_bfs"].as_object())
                .or_else(|| json["compiled_bfs"].as_object());
            let distinct = counts
                .and_then(|c| c.get("distinct"))
                .and_then(|v| v.as_u64())
                .unwrap_or(0);
            let generated = counts
                .and_then(|c| c.get("generated"))
                .and_then(|v| v.as_u64())
                .unwrap_or(0);
            if let Some(ref want) = tlc {
                assert_eq!(
                    exit, want.exit,
                    "{name} [{label}] exit mismatch vs TLC ({want:?}): {json}"
                );
                assert_eq!(
                    (distinct, generated),
                    (want.distinct, want.generated),
                    "{name} [{label}] counts mismatch vs TLC ({want:?}): {json}"
                );
            }
            if let Some(ref first) = auto_summary {
                assert_eq!(
                    &(exit, status.clone(), distinct, generated),
                    first,
                    "{name} [{label}] disagreed with auto ({first:?}): {json}"
                );
            } else {
                auto_summary = Some((exit, status, distinct, generated));
            }
        }
    }
}

#[test]
fn tuple_view_compiles_and_matches_tlc() {
    let body = r#"EXTENDS Naturals, Sequences
VARIABLES x, y, clock
Init == x = 0 /\ y = 0 /\ clock = 0
Next == x' \in 0..3 /\ y' = (x + y) % 5 /\ clock' = (clock + 1) % 10
V == <<x, y>>"#;
    let cfg = "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n";

    let case = Case::new("TupleViewInts", body, cfg);
    let ran = case.run();
    let counts = ran.reference.counts.expect("tuple view counts");
    assert_eq!(ran.reference.end, End::Pass);
    assert_eq!((counts.0, counts.1), (20, 81));
    let model = case.compiles(End::Pass, counts);
    rustc_agrees(&[&model]);

    let Some(bin) = warpspec_bin() else {
        eprintln!("skipped CLI tuple VIEW check: warpspec binary not built");
        return;
    };
    let jar = tla2tools_jar();
    let dir = tempfile::tempdir().expect("tempdir");
    let spec_path = dir.path().join("TupleViewInts.tla");
    let cfg_path = dir.path().join("TupleViewInts.cfg");
    std::fs::write(
        &spec_path,
        format!("---- MODULE TupleViewInts ----\n{body}\n====\n"),
    )
    .expect("write spec");
    std::fs::write(&cfg_path, cfg).expect("write cfg");

    let tlc = jar
        .as_deref()
        .and_then(|j| run_tlc(j, &spec_path, &cfg_path));
    if let Some(ref want) = tlc {
        assert_eq!(want.exit, 0);
        assert_eq!((want.distinct, want.generated), (20, 81));
    }

    let cache = dir.path().join("cache");
    let spill_dir = dir.path().join("spill");
    std::fs::create_dir_all(&cache).expect("cache dir");
    std::fs::create_dir_all(&spill_dir).expect("spill dir");
    let spill_str = spill_dir.to_str().expect("spill str").to_owned();

    let modes: [(&str, Vec<&str>); 5] = [
        (
            "jit",
            vec!["--cpu", "--cpu-backend", "jit", "--threads", "1"],
        ),
        ("auto", vec!["--cpu", "--threads", "1"]),
        (
            "rustc",
            vec!["--cpu", "--cpu-backend", "rustc", "--threads", "1"],
        ),
        (
            "compact",
            vec![
                "--cpu",
                "--cpu-backend",
                "jit",
                "--compact",
                "4096",
                "--threads",
                "1",
            ],
        ),
        (
            "spill",
            vec![
                "--cpu",
                "--cpu-backend",
                "jit",
                "--compact",
                "4096",
                "--spill",
                &spill_str,
                "--spill-ram",
                "1M",
                "--threads",
                "1",
            ],
        ),
    ];

    for (label, extra) in modes {
        let out = Command::new(&bin)
            .env("CUDA_VISIBLE_DEVICES", "")
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_CACHE_DIR", &cache)
            .arg("check")
            .arg(&spec_path)
            .arg(&cfg_path)
            .args(&extra)
            .arg("--json")
            .output()
            .expect("run warpspec");
        let exit = out.status.code().unwrap_or(-1);
        let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
            panic!(
                "TupleViewInts [{label}] invalid json ({e}): stdout={} stderr={}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            )
        });
        if matches!(label, "compact" | "spill") {
            assert_eq!(
                exit, 1,
                "TupleViewInts [{label}] must refuse --compact/--spill under VIEW: {json}"
            );
            assert_eq!(json["result"], "stopped", "TupleViewInts [{label}]: {json}");
            assert_eq!(
                json["error"]["reason"], "unsupported",
                "TupleViewInts [{label}]: {json}"
            );
            assert!(
                json["stats"].is_null(),
                "TupleViewInts [{label}] stopped report must carry no stats: {json}"
            );
            continue;
        }
        assert_eq!(exit, 0, "TupleViewInts [{label}] failed: {json}");
        assert_eq!(json["result"], "ok", "TupleViewInts [{label}]: {json}");
        assert_eq!(
            (
                json["stats"]["distinct"].as_u64(),
                json["stats"]["generated"].as_u64()
            ),
            (Some(20), Some(81)),
            "TupleViewInts [{label}] counts: {json}"
        );
        if matches!(label, "auto" | "jit") {
            assert_eq!(
                json["cpu_backend"], "jit",
                "TupleViewInts [{label}] should compile on JIT, not fall back: {json}"
            );
        }
    }
}

#[test]
fn non_converging_folds_widen_and_match_tlc() {
    let cases: [(&str, &str, &str); 4] = [
        (
            "FoldSetSum",
            r#"EXTENDS Naturals, Sequences, FiniteSetsExt
VARIABLES q, x
Init == q = <<>> /\ x = 0
Next == /\ x' \in 0..2
        /\ IF Len(q) < 3 THEN q' = Append(q, x) ELSE q' = Tail(q)
Inv == /\ Append(q, FoldSet(LAMBDA a, b : a + b, x, 1..5))[Len(q) + 1] = x + 15
       /\ Append(q, SumSet(1..5))[Len(q) + 1] = 15"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "FoldLeftSum",
            r#"EXTENDS Naturals, Sequences, SequencesExt
VARIABLES q, x
Init == q = <<>> /\ x = 0
Next == /\ x' \in 0..2
        /\ IF Len(q) < 3 THEN q' = Append(q, x) ELSE q' = Tail(q)
Inv == LET total == FoldLeft(LAMBDA a, b : a + b, 0, q) IN
       /\ Append(q, total)[Len(q) + 1] = total
       /\ total <= 6"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "FoldLeftPrefixSums",
            r#"EXTENDS Naturals, Sequences, SequencesExt
VARIABLES q, x
Init == q = <<>> /\ x = 0
Next == /\ x' \in 0..2
        /\ IF Len(q) < 3 THEN q' = Append(q, x) ELSE q' = Tail(q)
Prefix(s) == FoldLeft(LAMBDA acc, b : Append(acc, IF acc = <<>> THEN b ELSE acc[Len(acc)] + b), <<>>, s)
Inv == LET p == Prefix(q) IN
       /\ Len(p) = Len(q)
       /\ (Len(q) > 0 => p[Len(p)] = FoldLeft(LAMBDA a, b : a + b, 0, q))"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "FoldRecordCounter",
            r#"EXTENDS Naturals, Sequences, FiniteSetsExt
VARIABLES q, x
Init == q = <<>> /\ x = 0
Next == /\ x' \in 0..2
        /\ IF Len(q) < 3 THEN q' = Append(q, x) ELSE q' = Tail(q)
Accum == FoldSet(
           LAMBDA e, r : [r EXCEPT !.sum = r.sum + e, !.cnt = r.cnt + 1],
           [sum |-> x, cnt |-> 0],
           1..5
         )
Inv == /\ Append(q, Accum.sum)[Len(q) + 1] = x + 15
       /\ Append(q, Accum.cnt)[Len(q) + 1] = 5"#,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
    ];

    let mut compiled = Vec::new();
    let mut expected_counts = Vec::new();
    for (name, body, cfg) in cases {
        let case = Case::new(name, body, cfg);
        let ran = case.run();
        let counts = ran.reference.counts.expect("fold counts");
        assert_eq!(ran.reference.end, End::Pass, "{name}");
        compiled.push(case.compiles(End::Pass, counts));
        expected_counts.push((counts.0, counts.1));
    }
    let refs: Vec<&_> = compiled.iter().collect();
    rustc_agrees(&refs);

    let Some(bin) = warpspec_bin() else {
        eprintln!("skipped CLI fold checks: warpspec binary not built");
        return;
    };
    let jar = tla2tools_jar();
    let dir = tempfile::tempdir().expect("tempdir");
    let cache = dir.path().join("cache");
    std::fs::create_dir_all(&cache).expect("cache dir");

    for ((name, body, cfg), (want_distinct, want_generated)) in
        cases.into_iter().zip(expected_counts)
    {
        let spec_path = dir.path().join(format!("{name}.tla"));
        let cfg_path = dir.path().join(format!("{name}.cfg"));
        std::fs::write(
            &spec_path,
            format!("---- MODULE {name} ----\n{body}\n====\n"),
        )
        .expect("write spec");
        std::fs::write(&cfg_path, cfg).expect("write cfg");

        if let Some(tlc) = jar
            .as_deref()
            .and_then(|j| run_tlc(j, &spec_path, &cfg_path))
        {
            assert_eq!(tlc.exit, 0, "{name} TLC exit");
            assert_eq!(
                (tlc.distinct, tlc.generated),
                (want_distinct, want_generated),
                "{name} TLC counts"
            );
        }

        for (label, extra) in [
            (
                "jit",
                vec!["--cpu", "--cpu-backend", "jit", "--threads", "1"],
            ),
            (
                "rustc",
                vec!["--cpu", "--cpu-backend", "rustc", "--threads", "1"],
            ),
            ("auto", vec!["--cpu", "--threads", "1"]),
        ] {
            let out = Command::new(&bin)
                .env("CUDA_VISIBLE_DEVICES", "")
                .env("WARPSPEC_NO_GPU", "1")
                .env("WARPSPEC_CACHE_DIR", &cache)
                .arg("check")
                .arg(&spec_path)
                .arg(&cfg_path)
                .args(&extra)
                .arg("--json")
                .output()
                .expect("run warpspec");
            let exit = out.status.code().unwrap_or(-1);
            let json: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
                panic!(
                    "{name} [{label}] invalid json ({e}): stdout={} stderr={}",
                    String::from_utf8_lossy(&out.stdout),
                    String::from_utf8_lossy(&out.stderr)
                )
            });
            assert_eq!(exit, 0, "{name} [{label}] failed: {json}");
            assert_eq!(json["result"], "ok", "{name} [{label}]: {json}");
            assert_eq!(
                (
                    json["stats"]["distinct"].as_u64(),
                    json["stats"]["generated"].as_u64()
                ),
                (Some(want_distinct), Some(want_generated)),
                "{name} [{label}] counts: {json}"
            );
            if matches!(label, "jit" | "auto") {
                assert_eq!(
                    json["cpu_backend"], "jit",
                    "{name} [{label}] should run on JIT, not fall back: {json}"
                );
            }
        }
    }
}
