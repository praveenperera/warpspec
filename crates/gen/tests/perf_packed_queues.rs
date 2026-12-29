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
VARIABLES q, mode
Init == q = <<>> /\ mode = "fill"
Fill == /\ mode = "fill"
        /\ Len(q) < 21
        /\ q' = Append(q, <<"read", (Len(q) % 3) + 1>>)
        /\ mode' = IF Len(q) + 1 = 21 THEN "shift" ELSE "fill"
Shift == /\ mode = "shift"
         /\ q' = Append(Tail(q), <<"write", 2>>)
         /\ mode' = "drain"
Drain == /\ mode = "drain"
         /\ Len(q) > 0
         /\ q' = Tail(q)
         /\ UNCHANGED mode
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
VARIABLES q, step
Init == q = <<>> /\ step = 0
Next == /\ step < 20
        /\ step' = step + 1
        /\ q' = Append(q, [k |-> step % 8, tag |-> IF step % 2 = 0 THEN "a" ELSE "b"])"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    // 21 distinct states (step 0..=20), 21 generated, depth 21
    case.stops(End::Pass, Some((21, 21, 21)), None);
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
    let out = Command::new("timeout")
        .args([
            "-k",
            "3",
            "30",
            "java",
            "-XX:+UseParallelGC",
            "-cp",
            jar.to_str()?,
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
