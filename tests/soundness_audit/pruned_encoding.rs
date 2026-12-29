//! Each check must see the full sequence, including an appended or replaced element
//! outside the invariant's range. A narrower encoding once changed what a constraint,
//! guard or invariant read before packing a successor

use serde_json::{Value, json};

use crate::evaluation_order::{Answer, Decline, assert_answer, assert_declined};
use crate::gen_error_class::{check_every_mode, forced_run};
use crate::support::{check, check_all_modes, write_spec};

/// Compare every storage mode with the complete witness, including pruned successors
fn check_sequence(name: &str, body: &str, cfg: &str, want: Answer, decline: Option<Decline>) {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = format!("---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\n{body}\n====\n");
    let cfg = format!("INIT Init\nNEXT Next\n{cfg}\nCHECK_DEADLOCK FALSE\n");
    check_every_mode(dir.path(), name, &tla, &cfg, |at, code, v| {
        if let Some(why) = decline
            && forced_run(at)
        {
            assert_declined(at, code, v, why);
        } else {
            assert_answer(at, code, v, &want);
        }
    });
}

/// The state hints the packed layout takes `s`'s element range and cap from
const SEQ_TYPE: &str = "TypeOK == (s \\in Seq(0..1)) /\\ (Len(s) <= 2)";

/// An ACTION_CONSTRAINT that prunes the successor, read or not: TLC 2026.11.28 checks
/// `TypeOK` on the pruned successor and finds it violated (exit 12), where warpspec passed
#[test]
fn an_action_constraint_prunes_no_value_past_its_encoding() {
    let cases = [
        // the pruned successor's invariant reads the wrapped element
        (
            "PrunedAppend",
            format!(
                "VARIABLE s\n{SEQ_TYPE}\nInit == s = <<>>\nNext == s' = Append(s, 2)\nAC == (s' = s') /\\ (Len(s) > 5)"
            ),
            "INVARIANT TypeOK\nACTION_CONSTRAINT AC",
            "TypeOK",
            (1, 2, 1),
            vec![json!({"s":"<<>>"}), json!({"s":"<<2>>"})],
        ),
        // a sequence EXCEPT past the element range, the constraint reading none of it
        (
            "PrunedExcept",
            format!(
                "VARIABLE s, z\n{SEQ_TYPE}\nInit == z = 0 /\\ s = <<0>>\nNext == z' = z /\\ s' = [s EXCEPT ![1] = 2]\nAC == z > 5"
            ),
            "INVARIANT TypeOK\nACTION_CONSTRAINT AC",
            "TypeOK",
            (1, 2, 1),
            vec![json!({"s":"<<0>>","z":"0"}), json!({"s":"<<2>>","z":"0"})],
        ),
        // the constraint reads a value only it stages
        (
            "ConstraintAppend",
            format!(
                "VARIABLE s, x\n{SEQ_TYPE} /\\ x \\in 0..3\nInv == x < 2\nInit == s = <<>> /\\ x = 0\nNext == x' = x + 1 /\\ s' = s\nAC == Append(s, 2)[1] # 1"
            ),
            "INVARIANT TypeOK\nINVARIANT Inv\nACTION_CONSTRAINT AC",
            "Inv",
            (3, 3, 3),
            vec![
                json!({"s":"<<>>","x":"0"}),
                json!({"s":"<<>>","x":"1"}),
                json!({"s":"<<>>","x":"2"}),
            ],
        ),
        // the constraint reads the successor's wrapped element
        (
            "ReadExcept",
            format!(
                "VARIABLE s, x\n{SEQ_TYPE} /\\ x \\in 0..3\nInv == x < 2\nInit == s = <<0>> /\\ x = 0\nAC == s'[1] = 0\nNext == s' = [s EXCEPT ![1] = 2] /\\ x' = x + 1"
            ),
            "INVARIANT TypeOK\nINVARIANT Inv\nACTION_CONSTRAINT AC",
            "TypeOK",
            (1, 2, 1),
            vec![json!({"s":"<<0>>","x":"0"}), json!({"s":"<<2>>","x":"1"})],
        ),
    ];
    for (name, body, cfg, inv, counts, trace) in &cases {
        check_sequence(name, body, cfg, Answer::violated(inv, *counts, trace), None);
    }
}

/// A CONSTRAINT that prunes the successor: TLC 2026.11.28 checks `TypeOK` on it (exit 12)
#[test]
fn a_constraint_prunes_no_value_past_its_encoding() {
    let cases = [
        // the constraint reads none of the wrapped element
        (
            "KeepCount",
            format!(
                "VARIABLE s, z\n{SEQ_TYPE}\nInit == z = 0 /\\ s = <<>>\nNext == z' = z + 1 /\\ s' = Append(s, 2)\nKeep == z < 1"
            ),
            "INVARIANT TypeOK\nCONSTRAINT Keep",
            (1, 2, 1),
            vec![json!({"s":"<<>>","z":"0"}), json!({"s":"<<2>>","z":"1"})],
        ),
        // the constraint reads the wrapped element
        (
            "KeepElem",
            format!(
                "VARIABLE s, z\n{SEQ_TYPE}\nInit == z = 0 /\\ s = <<>>\nNext == z' = z + 1 /\\ s' = Append(s, 2)\nKeep == s = <<>> \\/ s[1] # 1"
            ),
            "INVARIANT TypeOK\nCONSTRAINT Keep",
            (2, 2, 2),
            vec![json!({"s":"<<>>","z":"0"}), json!({"s":"<<2>>","z":"1"})],
        ),
        // a CONSTRAINT bound on the elements, past which the carrier holds no element either
        (
            "KeepBound",
            format!(
                "VARIABLE s, x\n{SEQ_TYPE} /\\ x \\in 0..3\nInit == s = <<>> /\\ x = 0\nElems == \\A i \\in DOMAIN s : s[i] # 2\nC == \\A i \\in DOMAIN s : s[i] <= 1\nNext == s' = Append(s, 2) /\\ x' = x"
            ),
            "INVARIANT TypeOK\nINVARIANT Elems\nCONSTRAINT C",
            (1, 2, 1),
            vec![json!({"s":"<<>>","x":"0"}), json!({"s":"<<2>>","x":"0"})],
        ),
    ];
    for (name, body, cfg, counts, trace) in &cases {
        check_sequence(
            name,
            body,
            cfg,
            Answer::violated("TypeOK", *counts, trace),
            None,
        );
    }
}

/// A guard of Next that reads a value it stages past its encoding: TLC 2026.11.28 takes the
/// branch the true value picks and finds the invariant violated (exit 12)
#[test]
fn a_guard_reads_no_value_past_its_encoding() {
    let vars = format!("VARIABLE s, x\n{SEQ_TYPE} /\\ x \\in 0..3\nInv == x < 2");
    let cases = [
        // a guard that the wrapped element falsifies
        (
            "GuardElem",
            format!(
                "{vars}\nInit == s = <<>> /\\ x = 0\nNext == LET t == Append(s, 2) IN t[1] # 1 /\\ x' = x + 1 /\\ s' = s"
            ),
            "Inv",
            (3, 3, 3),
            vec![
                json!({"s":"<<>>","x":"0"}),
                json!({"s":"<<>>","x":"1"}),
                json!({"s":"<<>>","x":"2"}),
            ],
        ),
        // an IF the wrapped element sends down the other branch
        (
            "IfElem",
            format!(
                "{vars}\nInit == s = <<>> /\\ x = 0\nNext == LET t == Append(s, 2) IN IF t[1] = 2 THEN x' = x + 1 /\\ s' = s ELSE x' = x /\\ s' = s"
            ),
            "Inv",
            (3, 3, 3),
            vec![
                json!({"s":"<<>>","x":"0"}),
                json!({"s":"<<>>","x":"1"}),
                json!({"s":"<<>>","x":"2"}),
            ],
        ),
        // an IF inside the value assigned, not a guard
        (
            "IfValue",
            format!(
                "{vars}\nInit == s = <<>> /\\ x = 0\nNext == LET t == Append(s, 2) IN /\\ x' = (IF t[1] = 0 THEN 0 ELSE x + 1) /\\ s' = s"
            ),
            "Inv",
            (3, 3, 3),
            vec![
                json!({"s":"<<>>","x":"0"}),
                json!({"s":"<<>>","x":"1"}),
                json!({"s":"<<>>","x":"2"}),
            ],
        ),
        // an IF whose arms the wrapped element picks between, one a sequence past the cap
        (
            "IfCap",
            format!(
                "VARIABLE s\n{SEQ_TYPE}\nInit == s = <<>>\nNext == LET t == Append(s, 2) IN IF t[1] = 1 THEN s' = <<>> ELSE s' = <<0,0,0>>"
            ),
            "TypeOK",
            (2, 2, 2),
            vec![json!({"s":"<<>>"}), json!({"s":"<<0, 0, 0>>"})],
        ),
    ];
    for (name, body, inv, counts, trace) in &cases {
        let cfg = if *inv == "Inv" {
            "INVARIANT TypeOK\nINVARIANT Inv"
        } else {
            "INVARIANT TypeOK"
        };
        check_sequence(name, body, cfg, Answer::violated(inv, *counts, trace), None);
    }
}

/// An error a constraint raises on the successor ends TLC's trace at that successor, which it
/// prints unpacked: TLC 2026.11.28 prints `s = <<2>>`, where warpspec printed the wrapped
/// `<<1>>` under TLC's exit code
#[test]
fn a_trace_prints_no_value_past_its_encoding() {
    let vars = format!("VARIABLE s, z\n{SEQ_TYPE}\nInit == z = 0 /\\ s = <<0>>");
    let except = "s' = [s EXCEPT ![1] = 2]";
    let cases = [
        // an ACTION_CONSTRAINT that divides by zero: exit 255
        (
            "ActionDiv",
            format!("{vars}\nNext == z' = z /\\ {except}\nAC == (1 \\div z) > 0"),
            "INVARIANT TypeOK\nACTION_CONSTRAINT AC",
            255,
            "next_evaluation",
            (1, 2, 1),
            vec![json!({"s":"<<0>>","z":"0"}), json!({"s":"<<2>>","z":"0"})],
        ),
        // an ACTION_CONSTRAINT whose Assert fails: exit 14
        (
            "ActionAssert",
            format!(
                "{vars}\nNext == z' = z /\\ {except}\nAC == z' = 0 /\\ Assert(FALSE, \"stop\")"
            ),
            "INVARIANT TypeOK\nACTION_CONSTRAINT AC",
            14,
            "assert",
            (1, 2, 1),
            vec![json!({"s":"<<0>>","z":"0"}), json!({"s":"<<2>>","z":"0"})],
        ),
        // a CONSTRAINT that divides by zero on the successor: exit 255
        (
            "ConstraintDiv",
            format!(
                "{vars}\nNext == z' = z + 1 /\\ {except}\nCC == z = 0 \\/ (1 \\div (z - 1)) > 0"
            ),
            "INVARIANT TypeOK\nCONSTRAINT CC",
            255,
            "next_evaluation",
            (1, 2, 1),
            vec![json!({"s":"<<0>>","z":"0"}), json!({"s":"<<2>>","z":"1"})],
        ),
        // a CONSTRAINT that never prunes but whose Assert fails on the successor: exit 14
        (
            "ConstraintAssert",
            format!("{vars}\nNext == z' = z + 1 /\\ {except}\nCC == Assert(z # 1, \"stop\")"),
            "INVARIANT TypeOK\nCONSTRAINT CC",
            14,
            "assert",
            (1, 2, 1),
            vec![json!({"s":"<<0>>","z":"0"}), json!({"s":"<<2>>","z":"1"})],
        ),
    ];
    for (name, body, cfg, exit, kind, counts, trace) in &cases {
        check_sequence(
            name,
            body,
            cfg,
            Answer::error(*exit, kind, *counts, trace),
            None,
        );
    }
}

/// The replacement element is 2. Dividing by its difference from 2 fails before
/// the guard. Dividing by its difference from 1 leaves only the missing assignment
#[test]
fn an_error_checked_on_its_own_reads_no_value_past_its_encoding() {
    let vars = format!("VARIABLE s, z\n{SEQ_TYPE} /\\ z \\in 0..3\nInit == z = 0 /\\ s = <<0>>");
    let except = "s' = [s EXCEPT ![1] = 2]";
    for (name, body) in [
        // the division before a false guard
        (
            "ProbeDiv",
            format!("{vars}\nNext == {except} /\\ z' = 1 \\div (s'[1] - 2) /\\ z > 0"),
        ),
        // the same inside an `\E`, whose guard over the bound variable is later
        (
            "FamilyDiv",
            format!(
                "{vars}\nNext == \\E i \\in 1..2 : {except} /\\ z' = i \\div (s'[1] - 2) /\\ i > 5"
            ),
        ),
    ] {
        check_sequence(
            name,
            &body,
            "INVARIANT TypeOK",
            Answer::error(
                255,
                "next_evaluation",
                (1, 1, 1),
                &[json!({"s":"<<0>>","z":"0"})],
            ),
            None,
        );
    }
    let dir = tempfile::tempdir().unwrap();
    let tla = format!(
        "---- MODULE MissingVar ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE s, z, w\n{SEQ_TYPE} /\\ z \\in 0..3\nInit == z = 0 /\\ w = 0 /\\ s = <<0>>\nNext == {except} /\\ z' = 1 \\div (s'[1] - 1)\n====\n"
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    check_every_mode(dir.path(), "MissingVar", &tla, cfg, |at, code, v| {
        if forced_run(at) {
            assert_declined(
                at,
                code,
                v,
                Decline::Runner("missing unassigned successor evidence"),
            );
            assert!(v["compiled_bfs"].is_null(), "{at}: {v}");
        } else {
            let trace = [
                json!({"s":"<<0>>", "w":"0", "z":"0"}),
                json!({"s":"<<2>>", "w":"null", "z":"1"}),
            ];
            assert_answer(
                at,
                code,
                v,
                &Answer::error(75, "incomplete_successor", (1, 2, 1), &trace),
            );
            assert_eq!(
                v["trace"][1]["vars"],
                json!({"s":[2], "w":null, "z":1}),
                "{at}: {v}"
            );
        }
    });
}

/// A print in Next ran on the wrapped value before the encoding check stopped the run: TLC
/// 2026.11.28 prints 2 and passes, where warpspec printed 1
#[test]
fn an_effect_reads_no_value_past_its_encoding() {
    let body = format!(
        "VARIABLE s, z\n{SEQ_TYPE}\nInit == z = 0 /\\ s = <<0>>\nNext == s' = [s EXCEPT ![1] = 2] /\\ PrintT(s'[1]) /\\ FALSE"
    );
    check_sequence(
        "EffectPrint",
        &body,
        "INVARIANT TypeOK",
        Answer::passed((1, 1, 1)).printing(&["2"]),
        Some(Decline::Effects),
    );
}

/// An effect's own condition, and an error in the other arm of the IF the effect sits in,
/// read the value too: TLC 2026.11.28 sets the register where the wrapped value said not to
/// and fails `Inv` (exit 12), and divides by zero where the wrapped value did not (exit 255),
/// where warpspec passed both
#[test]
fn an_effects_condition_reads_no_value_past_its_encoding() {
    let set = format!(
        "VARIABLE s, x, b\n{SEQ_TYPE} /\\ x \\in 0..2\nInv == TLCGet(1) = 0\n\
         Init == s = <<0>> /\\ x = 0 /\\ b = TRUE /\\ TLCSet(1, 0)\n\
         Next == \\/ /\\ x = 0 /\\ s' = [s EXCEPT ![1] = x + 2]\n\
         \x20          /\\ b' = (IF s'[1] = 2 - x THEN TLCSet(1, 1) ELSE TRUE) /\\ FALSE\n\
         \x20       \\/ /\\ x = 0 /\\ s' = s /\\ x' = 1 /\\ b' = b"
    );
    let trace = ["0", "1"].map(|x| json!({"s":"<<0>>", "x":x, "b":"TRUE"}));
    check_sequence(
        "SetUnderIf",
        &set,
        "INVARIANT TypeOK\nINVARIANT Inv",
        Answer::violated("Inv", (2, 2, 2), &trace),
        Some(Decline::Effects),
    );
    let div = format!(
        "VARIABLE s, z, b\n{SEQ_TYPE} /\\ z \\in 0..3\nInit == s = <<0>> /\\ z = 0 /\\ b = TRUE\n\
         Next == s' = [s EXCEPT ![1] = z + 2]\n\
         \x20   /\\ b' = (IF z = 0 THEN (1 \\div (s'[1] - (2 - z))) = 0 ELSE PrintT(s'[1]))\n\
         \x20   /\\ z' = z /\\ FALSE"
    );
    check_sequence(
        "DivBesidePrint",
        &div,
        "INVARIANT TypeOK",
        Answer::error(
            255,
            "next_evaluation",
            (1, 1, 1),
            &[json!({"s":"<<0>>","z":"0","b":"TRUE"})],
        ),
        None,
    );
}

/// The length of a sequence an `Append` stages past the capacity its CONSTRAINT gives: the
/// four-bit length field wrapped 16 to 0, so the generator took `Len(s') - 16` for never zero
/// and dropped the division's check. TLC 2026.11.28 divides by zero on the full sequence
/// (exit 255) before the later guard `z > 0` disables the step or the CONSTRAINT prunes it,
/// where the compiled checks passed. They now read the length the `Append` gives, so every
/// run stops with TLC's error on its one-state trace. A membership in `[1..16 -> 0..15]`
/// folded false by the capacity alike, and now stops on the cut, which widens to TLC's error
#[test]
fn a_length_past_its_field_folds_no_check() {
    let head = "VARIABLES s, z\nTypeOK == s \\in Seq(0..15) /\\ z \\in 0..3\nKeep == Len(s) <= 15\n\
                Init == s = [i \\in 1..15 |-> 0] /\\ z = 0";
    let step = "Next == s' = Append(s, 1) /\\ z' = 1 \\div (Len(s') - 16)";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCONSTRAINT Keep\nCHECK_DEADLOCK FALSE\n";
    let tested = "Next == LET a == Append(s, 1) IN s' = a\n    \
                  /\\ z' = (IF a \\in [1..16 -> 0..15] THEN 1 \\div 0 ELSE 0) /\\ z > 0";
    for (name, next) in [
        ("LenGuarded", format!("{step} /\\ z > 0")),
        ("LenStored", step.to_string()),
        ("LenTested", tested.to_string()),
    ] {
        let dir = tempfile::tempdir().expect("a temp dir");
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\n{head}\n{next}\n====\n"
        );
        let assert_tlc = |at: &str, code: Option<i32>, v: &Value| {
            assert_eq!(code, Some(255), "{at}: {v}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{at}: {v}");
            let trace = v["trace"].as_array().unwrap_or_else(|| panic!("{at}: {v}"));
            assert_eq!(trace.len(), 1, "{at}: {v}");
            assert_eq!(trace[0]["vars"]["s"], Value::from(vec![0; 15]), "{at}: {v}");
        };
        check_all_modes(dir.path(), name, &tla, cfg, assert_tlc);
        let (spec, conf) = write_spec(dir.path(), name, &tla, cfg);
        let (code, v) = check(&spec, &conf, "interp", &[]);
        assert_tlc(&format!("{name} interp"), code, &v);
    }
}

/// A guard over the length of an `Append` past the cap a CONSTRAINT gives, whose value no
/// variable stores: TLC 2026.11.28 finds `Len(Append(s, 1)) = 13` and steps to `x = 1`,
/// which `Bound` keeps (2 distinct of 3 generated states) or prunes (1 of 2). The cap once
/// folded the guard false, which the generator refused; the length the `Append` gives now
/// decides it on every run
#[test]
fn a_guard_reads_the_full_length_of_a_cut_append() {
    let checked = "INIT Init\nNEXT Next\nCONSTRAINT Bound\nINVARIANT TypeOK\n";
    // with no invariant to check, nothing widens a step the cut's own check might prune
    let unchecked = "INIT Init\nNEXT Next\nCONSTRAINT Bound\n";
    for (name, x_cap, want, cfg) in [
        ("GuardKept", 1, (2, 3, 2), checked),
        ("GuardPruned", 0, (1, 2, 1), checked),
        ("GuardKeptBare", 1, (2, 3, 2), unchecked),
    ] {
        let dir = tempfile::tempdir().expect("a temp dir");
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, Sequences\nVARIABLES s, x\n\
             Init == s = <<0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0>> /\\ x = 0\n\
             Next == Len(Append(s, 1)) > 12 /\\ UNCHANGED s /\\ x' = 1\n\
             Bound == Len(s) <= 12 /\\ x <= {x_cap}\nTypeOK == s \\in Seq(Int)\n====\n"
        );
        let assert_tlc = |at: &str, code: Option<i32>, v: &Value| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(crate::harness::counts(v), want, "{at}: {v}");
        };
        check_all_modes(dir.path(), name, &tla, cfg, assert_tlc);
        let (spec, conf) = write_spec(dir.path(), name, &tla, cfg);
        let (code, v) = check(&spec, &conf, "interp", &[]);
        assert_tlc(&format!("{name} interp"), code, &v);
    }
}
