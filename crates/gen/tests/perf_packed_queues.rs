//! Per-type sequence capacities and bit-packed temporary queues across CPU and GPU backends

#[path = "support/parity.rs"]
mod parity;

#[path = "support/packed_queues.rs"]
mod fixtures;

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

#[test]
fn tuple_view_compiles_and_matches_tlc() {
    let (name, body, cfg) = fixtures::VIEW;
    let case = Case::new(name, body, cfg);
    let ran = case.run();
    let counts = ran.reference.counts.expect("tuple view counts");
    assert_eq!(ran.reference.end, End::Pass);
    assert_eq!((counts.0, counts.1), (20, 81));
    let model = case.compiles(End::Pass, counts);
    rustc_agrees(&[&model]);
}

#[test]
fn non_converging_folds_widen_and_match_tlc() {
    let mut compiled = Vec::new();
    for (name, body, cfg) in fixtures::FOLDS {
        let case = Case::new(name, body, cfg);
        let ran = case.run();
        let counts = ran.reference.counts.expect("fold counts");
        assert_eq!(ran.reference.end, End::Pass, "{name}");
        assert_eq!((counts.0, counts.1), (112, 337), "{name}");
        compiled.push(case.compiles(End::Pass, counts));
    }
    let refs: Vec<_> = compiled.iter().collect();
    rustc_agrees(&refs);
}
