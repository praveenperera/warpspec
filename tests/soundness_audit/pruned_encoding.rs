//! A value Next stages past its encoding, such as an `Append` of an element its packed
//! sequence cannot hold or a sequence `EXCEPT` past its element range, holds another value
//! in the compiled model, and the check that says so ran only when the successor was packed.
//! Whatever read the value before that saw the wrong one: an ACTION_CONSTRAINT or
//! CONSTRAINT that pruned the successor, the invariants TLC checks on a pruned successor, or
//! a guard of Next itself. warpspec then passed specs whose invariant TLC finds violated.
//! The compiled checks now stop on the value before any of them reads it, and tier 0, which
//! has no encoding to outgrow, gives TLC's verdict

use crate::harness::AUTO_COLD;
use crate::support::check_all_modes;

/// Checks module `name` of `body` (after `EXTENDS Integers, Sequences, TLC`) with the cfg
/// lines `cfg` after `INIT Init`/`NEXT Next`, wanting the compiled checks to stop on the
/// encoding and tier 0 to report TLC's violation of `inv` (exit 12)
fn assert_stops_before_reading(name: &str, body: &str, cfg: &str, inv: &str) {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = format!("---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\n{body}\n====\n");
    let cfg = format!("INIT Init\nNEXT Next\n{cfg}\nCHECK_DEADLOCK FALSE\n");
    check_all_modes(dir.path(), name, &tla, &cfg, |at, code, v| {
        if at.split(' ').any(|w| w == AUTO_COLD) {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], inv, "{at}: {v}");
            return;
        }
        assert_eq!(code, Some(1), "{at}: {v}");
        assert_eq!(v["result"], "stopped", "{at}: {v}");
        assert_eq!(v["error"]["kind"], "encoding_overflow", "{at}: {v}");
    });
}

/// Checks module `name` as [`assert_stops_before_reading`] does, wanting tier 0 to stop
/// with TLC's exit `exit` and error `kind`, its trace ending at the successor whose `s` TLC
/// prints, unpacked, as `<<2>>`
fn assert_stops_before_printing(name: &str, body: &str, cfg: &str, exit: i32, kind: &str) {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = format!("---- MODULE {name} ----\nEXTENDS Integers, Sequences, TLC\n{body}\n====\n");
    let cfg = format!("INIT Init\nNEXT Next\n{cfg}\nCHECK_DEADLOCK FALSE\n");
    check_all_modes(dir.path(), name, &tla, &cfg, |at, code, v| {
        if at.split(' ').any(|w| w == AUTO_COLD) {
            assert_eq!(code, Some(exit), "{at}: {v}");
            assert_eq!(v["error"]["kind"], kind, "{at}: {v}");
            let trace: Vec<&str> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("{at}: no trace: {v}"))
                .iter()
                .map(|s| s["tla"]["s"].as_str().unwrap_or_default())
                .collect();
            assert_eq!(trace, ["<<0>>", "<<2>>"], "{at}: {v}");
            return;
        }
        assert_eq!(code, Some(1), "{at}: {v}");
        assert_eq!(v["result"], "stopped", "{at}: {v}");
        assert_eq!(v["error"]["kind"], "encoding_overflow", "{at}: {v}");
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
        ),
        // a sequence EXCEPT past the element range, the constraint reading none of it
        (
            "PrunedExcept",
            format!(
                "VARIABLE s, z\n{SEQ_TYPE}\nInit == z = 0 /\\ s = <<0>>\nNext == z' = z /\\ s' = [s EXCEPT ![1] = 2]\nAC == z > 5"
            ),
            "INVARIANT TypeOK\nACTION_CONSTRAINT AC",
            "TypeOK",
        ),
        // the constraint reads a value only it stages
        (
            "ConstraintAppend",
            format!(
                "VARIABLE s, x\n{SEQ_TYPE} /\\ x \\in 0..3\nInv == x < 2\nInit == s = <<>> /\\ x = 0\nNext == x' = x + 1 /\\ s' = s\nAC == Append(s, 2)[1] # 1"
            ),
            "INVARIANT TypeOK\nINVARIANT Inv\nACTION_CONSTRAINT AC",
            "Inv",
        ),
        // the constraint reads the successor's wrapped element
        (
            "ReadExcept",
            format!(
                "VARIABLE s, x\n{SEQ_TYPE} /\\ x \\in 0..3\nInv == x < 2\nInit == s = <<0>> /\\ x = 0\nAC == s'[1] = 0\nNext == s' = [s EXCEPT ![1] = 2] /\\ x' = x + 1"
            ),
            "INVARIANT TypeOK\nINVARIANT Inv\nACTION_CONSTRAINT AC",
            "TypeOK",
        ),
    ];
    for (name, body, cfg, inv) in &cases {
        assert_stops_before_reading(name, body, cfg, inv);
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
        ),
        // the constraint reads the wrapped element
        (
            "KeepElem",
            format!(
                "VARIABLE s, z\n{SEQ_TYPE}\nInit == z = 0 /\\ s = <<>>\nNext == z' = z + 1 /\\ s' = Append(s, 2)\nKeep == s = <<>> \\/ s[1] # 1"
            ),
            "INVARIANT TypeOK\nCONSTRAINT Keep",
        ),
        // a CONSTRAINT bound on the elements, past which the carrier holds no element either
        (
            "KeepBound",
            format!(
                "VARIABLE s, x\n{SEQ_TYPE} /\\ x \\in 0..3\nInit == s = <<>> /\\ x = 0\nElems == \\A i \\in DOMAIN s : s[i] # 2\nC == \\A i \\in DOMAIN s : s[i] <= 1\nNext == s' = Append(s, 2) /\\ x' = x"
            ),
            "INVARIANT TypeOK\nINVARIANT Elems\nCONSTRAINT C",
        ),
    ];
    for (name, body, cfg) in &cases {
        assert_stops_before_reading(name, body, cfg, "TypeOK");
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
        ),
        // an IF the wrapped element sends down the other branch
        (
            "IfElem",
            format!(
                "{vars}\nInit == s = <<>> /\\ x = 0\nNext == LET t == Append(s, 2) IN IF t[1] = 2 THEN x' = x + 1 /\\ s' = s ELSE x' = x /\\ s' = s"
            ),
            "Inv",
        ),
        // an IF inside the value assigned, not a guard
        (
            "IfValue",
            format!(
                "{vars}\nInit == s = <<>> /\\ x = 0\nNext == LET t == Append(s, 2) IN /\\ x' = (IF t[1] = 0 THEN 0 ELSE x + 1) /\\ s' = s"
            ),
            "Inv",
        ),
        // an IF whose arms the wrapped element picks between, one a sequence past the cap
        (
            "IfCap",
            format!(
                "VARIABLE s\n{SEQ_TYPE}\nInit == s = <<>>\nNext == LET t == Append(s, 2) IN IF t[1] = 1 THEN s' = <<>> ELSE s' = <<0,0,0>>"
            ),
            "TypeOK",
        ),
    ];
    for (name, body, inv) in &cases {
        let cfg = if *inv == "Inv" {
            "INVARIANT TypeOK\nINVARIANT Inv"
        } else {
            "INVARIANT TypeOK"
        };
        assert_stops_before_reading(name, body, cfg, inv);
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
        ),
    ];
    for (name, body, cfg, exit, kind) in &cases {
        assert_stops_before_printing(name, body, cfg, *exit, kind);
    }
}
