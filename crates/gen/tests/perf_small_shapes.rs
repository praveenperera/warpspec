//! Compact known small value representations: order independence, finite-domain sequences,
//! mixed-length tuple enumerations, backend/storage parity, and runtime encoding traps

#[path = "../../../tests/support/reference.rs"]
mod reference;

#[path = "support/parity.rs"]
mod parity;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;
use std::time::{Duration, Instant};

use parity::{Case, Decline, End, on_checker_stack};
use serde_json::Value;
use warpspec_gen::pipeline::{
    CompileRequest, CompileTarget, DeclineReason, Sort, VarRepr, compile, lower::LowerError,
};

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("repository root")
}

fn cli_binary() -> &'static Path {
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        let build = Command::new(env!("CARGO"))
            .args([
                "build",
                "--locked",
                "--bin",
                "warpspec",
                "--message-format=json",
            ])
            .current_dir(repo_root())
            .output()
            .expect("build warpspec CLI");
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        String::from_utf8(build.stdout)
            .expect("cargo json output")
            .lines()
            .filter_map(|line| serde_json::from_str::<Value>(line).ok())
            .find_map(|msg| msg["executable"].as_str().map(PathBuf::from))
            .expect("compiled warpspec executable")
    })
}

fn tlc_jar() -> Option<PathBuf> {
    let jar = std::env::var_os("TLA2TOOLS_JAR")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo_root().join("tools/tla2tools.jar"));
    let java = Command::new("java").arg("-version").output();
    (jar.is_file() && java.is_ok_and(|o| o.status.success())).then_some(jar)
}

#[derive(Debug, PartialEq, Eq)]
struct TlcAnswer {
    exit: i32,
    distinct: u64,
    generated: u64,
    depth: u64,
}

fn run_tlc(dir: &Path, module: &str, cfg: &str) -> Option<TlcAnswer> {
    let jar = tlc_jar()?;
    let meta = dir.join(format!("tlc-meta-{module}"));
    let log = tempfile::NamedTempFile::new().expect("tlc log file");
    let mut child = Command::new("java")
        .args(["-XX:+UseSerialGC", "-Xmx1g", "-cp"])
        .arg(&jar)
        .args([
            "tlc2.TLC",
            "-workers",
            "1",
            "-cleanup",
            "-noGenerateSpecTE",
            "-metadir",
        ])
        .arg(&meta)
        .args(["-config", cfg, module])
        .current_dir(dir)
        .stdout(log.reopen().expect("reopen tlc log"))
        .spawn()
        .expect("spawn TLC");
    let deadline = Instant::now() + Duration::from_secs(60);
    loop {
        if child.try_wait().expect("poll TLC").is_some() {
            break;
        }
        assert!(Instant::now() < deadline, "TLC timed out on {module}");
        std::thread::sleep(Duration::from_millis(25));
    }
    let out: Output = child.wait_with_output().expect("collect TLC output");
    let text = fs::read_to_string(log.path()).expect("read TLC log");
    assert!(
        text.lines()
            .any(|line| line.starts_with("TLC2 Version ") && line.ends_with("(rev: faafd17)")),
        "expected pinned TLC faafd17, got:\n{text}"
    );
    let exit = out.status.code().expect("TLC exit code");
    let (generated, distinct) = text
        .lines()
        .rev()
        .find_map(|line| {
            let (g, rest) = line.split_once(" states generated, ")?;
            let (d, _) = rest.split_once(" distinct states found")?;
            Some((g.trim().parse::<u64>().ok()?, d.trim().parse::<u64>().ok()?))
        })
        .unwrap_or_else(|| panic!("missing TLC state counts for {module}:\n{text}"));
    let depth = text
        .lines()
        .rev()
        .find_map(|line| {
            let rest = line.strip_prefix("The depth of the complete state graph search is ")?;
            rest.trim_end_matches('.').parse::<u64>().ok()
        })
        .unwrap_or(0);
    Some(TlcAnswer {
        exit,
        distinct,
        generated,
        depth,
    })
}

fn write_case(module: &str, body: &str, cfg: &str) -> tempfile::TempDir {
    let dir = tempfile::tempdir().expect("tempdir");
    fs::write(
        dir.path().join(format!("{module}.tla")),
        format!("---- MODULE {module} ----\n{body}\n====\n"),
    )
    .expect("write spec");
    fs::write(dir.path().join(format!("{module}.cfg")), cfg).expect("write cfg");
    fs::create_dir(dir.path().join("spill")).expect("create spill dir");
    dir
}

fn run_cli(dir: &Path, module: &str, backend: &str, extra: &[&str]) -> (i32, Value) {
    let out = Command::new(reference::checker(backend, cli_binary()))
        .current_dir(dir)
        .args([
            "check",
            &format!("{module}.tla"),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            backend,
            "--json",
        ])
        .args(extra)
        .env("WARPSPEC_NO_GPU", "1")
        .env("CUDA_VISIBLE_DEVICES", "")
        .output()
        .expect("run warpspec CLI");
    let code = out.status.code().expect("CLI exit code");
    let report: Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid CLI JSON ({backend} {extra:?}, exit {code}): {e}\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    });
    (code, report)
}

fn assert_cli_matches_counts(
    code: i32,
    report: &Value,
    expected: (i32, u64, u64, u64),
    label: &str,
) {
    let (exit, distinct, generated, depth) = expected;
    assert_eq!(code, exit, "{label}: {report}");
    assert_eq!(report["exit_code"], exit, "{label}: {report}");
    if exit == 0 {
        assert_eq!(report["result"], "ok", "{label}: {report}");
    }
    assert_eq!(report["stats"]["distinct"], distinct, "{label}: {report}");
    assert_eq!(report["stats"]["generated"], generated, "{label}: {report}");
    if depth > 0 {
        assert_eq!(report["stats"]["depth"], depth, "{label}: {report}");
    }
}

fn assert_clean_stop(code: i32, report: &Value, label: &str) {
    assert_eq!(code, 1, "{label}: expected exit 1 stop, got {report}");
    assert_eq!(report["result"], "stopped", "{label}: {report}");
    assert_eq!(report["exit_code"], 1, "{label}: {report}");
    for key in ["stats", "violation", "trace", "lasso_trace", "simulation"] {
        assert!(
            report[key].is_null(),
            "{label}: stopped report leaked `{key}`: {report}"
        );
    }
}

#[test]
fn branch_order_independence_preserves_compact_layout() {
    on_checker_stack(|| {
        let cfg = "\
CONSTANT NIL = NIL
CONSTANT Keys = {k1, k2}
CONSTANT Vals = {1, 2}
INIT Init
NEXT Next
INVARIANT Inv
";
        let order_a = r#"EXTENDS Naturals, Sequences
CONSTANTS NIL, Keys, Vals
VARIABLES args, last
Init == args = NIL /\ last = 0
Next ==
    \/ /\ args' = NIL /\ last' = 0
    \/ \E k \in Keys : args' = <<k>> /\ last' = 1
    \/ \E k \in Keys, v \in Vals : args' = <<k, v>> /\ last' = v
Inv ==
    /\ args = NIL \/ Len(args) \in {1, 2}
    /\ args /= NIL => args[1] \in Keys
    /\ (args /= NIL /\ Len(args) = 2) => args[2] \in Vals
"#;
        let order_b = r#"EXTENDS Naturals, Sequences
CONSTANTS NIL, Keys, Vals
VARIABLES args, last
Init == args = NIL /\ last = 0
Next ==
    \/ \E k \in Keys, v \in Vals : args' = <<k, v>> /\ last' = v
    \/ \E k \in Keys : args' = <<k>> /\ last' = 1
    \/ /\ args' = NIL /\ last' = 0
Inv ==
    /\ args = NIL \/ Len(args) \in {1, 2}
    /\ args /= NIL => args[1] \in Keys
    /\ (args /= NIL /\ Len(args) = 2) => args[2] \in Vals
"#;

        let dir_a = write_case("OrderA", order_a, cfg);
        let expected = if let Some(tlc) = run_tlc(dir_a.path(), "OrderA", "OrderA.cfg") {
            assert_eq!(tlc.exit, 0);
            (tlc.distinct, tlc.generated, tlc.depth)
        } else {
            (7, 50, 2)
        };

        let compiled_a = Case::new("OrderA", order_a, cfg).compiles(End::Pass, expected);
        let compiled_b = Case::new("OrderB", order_b, cfg).compiles(End::Pass, expected);
        let schema_a = &compiled_a.package.plan().schema;
        let schema_b = &compiled_b.package.plan().schema;
        assert_eq!(schema_a.state_words, schema_b.state_words);
        assert_eq!(schema_a.state_words, 1);
        assert!(!schema_a.uses_intern);
        assert!(!schema_b.uses_intern);
        assert_eq!(
            format!("{:?}", schema_a.vars[0].repr),
            format!("{:?}", schema_b.vars[0].repr)
        );
        assert!(
            matches!(&schema_a.vars[0].repr, VarRepr::Enum { values, .. } if values.len() == 7),
            "expected compact 7-value Enum for args, got {:?}",
            schema_a.vars[0].repr
        );

        for (backend, extra) in [
            ("auto", &[][..]),
            ("jit", &[]),
            ("rustc", &[]),
            ("jit", &["--compact", "1024"]),
            ("jit", &["--spill", "spill", "--spill-ram", "256M"]),
        ] {
            let (code, report) = run_cli(dir_a.path(), "OrderA", backend, extra);
            assert_cli_matches_counts(
                code,
                &report,
                (0, expected.0, expected.1, expected.2),
                &format!("OrderA {backend} {extra:?}"),
            );
        }
    });
}

#[test]
fn mixed_length_tuples_and_finite_domain_seqs_match_tlc_across_all_ops() {
    on_checker_stack(|| {
        let cfg = "\
CONSTANT NIL = NIL
CONSTANT Keys = {k1, k2}
CONSTANT Procs = {p1, p2}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
";
        let body = r#"EXTENDS Naturals, Sequences
CONSTANTS NIL, Keys, Procs
VARIABLES args, q
Msg == {NIL} \cup {<<k>> : k \in Keys} \cup {<<k, n>> : k \in Keys, n \in 1..2}
Init ==
    /\ args = NIL
    /\ q = [p \in Procs |-> <<>>]
Next ==
    \/ /\ args = NIL
       /\ \E k \in Keys : args' = <<k>>
       /\ UNCHANGED q
    \/ /\ args /= NIL /\ Len(args) = 1
       /\ args' = <<args[1], 1>>
       /\ UNCHANGED q
    \/ /\ args /= NIL /\ Len(args) = 2 /\ args[2] = 1
       /\ args' = [args EXCEPT ![2] = 2]
       /\ UNCHANGED q
    \/ /\ args /= NIL /\ Len(args) = 2 /\ args[2] = 2
       /\ args' = SubSeq(args, 1, 1)
       /\ UNCHANGED q
    \/ /\ args /= NIL /\ Len(args) = 2
       /\ UNCHANGED q
       /\ args' = Tail(args)
       /\ FALSE
    \/ \E p \in Procs :
       /\ Len(q[p]) < 2
       /\ q' = [q EXCEPT ![p] = Append(@, args)]
       /\ UNCHANGED args
    \/ \E p \in Procs :
       /\ Len(q[p]) > 0
       /\ args' = Head(q[p])
       /\ q' = [q EXCEPT ![p] = Tail(@)]
Inv ==
    /\ args \in Msg
    /\ (args /= NIL) => (1 \in DOMAIN args /\ args[1] \in Keys)
    /\ (args /= NIL /\ Len(args) = 2) => (DOMAIN args = 1..2 /\ args[2] \in 1..2)
    /\ \A p \in Procs :
         /\ Len(q[p]) <= 2
         /\ \A i \in 1..Len(q[p]) : q[p][i] \in Msg
         /\ (Len(q[p]) > 0) => (Head(q[p]) = q[p][1] /\ Len(Tail(q[p])) = Len(q[p]) - 1)
"#;
        let dir = write_case("SmallOps", body, cfg);
        let tlc = run_tlc(dir.path(), "SmallOps", "SmallOps.cfg");
        let case = Case::new("SmallOps", body, cfg);
        let ran = case.run();
        assert_eq!(ran.reference.end, End::Pass);
        let expected = ran.reference.counts.expect("reference counts");
        if let Some(tlc) = tlc {
            assert_eq!(tlc.exit, 0);
            assert_eq!((tlc.distinct, tlc.generated, tlc.depth), expected);
        }
        let compiled = case.compiles(End::Pass, expected);
        let schema = &compiled.package.plan().schema;
        assert!(
            !schema.uses_intern,
            "SmallOps should stay packed without interning: {:#?}",
            schema.vars
        );
        assert!(
            matches!(&schema.vars[0].repr, VarRepr::Enum { values, .. } if values.len() == 7),
            "expected Enum for args, got {:?}",
            schema.vars[0].repr
        );
        assert!(
            matches!(
                &schema.vars[1].repr,
                VarRepr::Function { range, .. }
                    if matches!(
                        range.as_ref(),
                        VarRepr::Seq { elem, .. } if matches!(elem.as_ref(), VarRepr::Enum { .. })
                    )
            ),
            "expected Function -> packed Seq(Enum) for q, got {:?}",
            schema.vars[1].repr
        );

        for (backend, extra) in [
            ("auto", &[][..]),
            ("jit", &[]),
            ("rustc", &[]),
            ("jit", &["--compact", "4096"]),
            ("jit", &["--spill", "spill", "--spill-ram", "256M"]),
        ] {
            let (code, report) = run_cli(dir.path(), "SmallOps", backend, extra);
            assert_cli_matches_counts(
                code,
                &report,
                (0, expected.0, expected.1, expected.2),
                &format!("SmallOps {backend} {extra:?}"),
            );
        }
    });
}

#[test]
fn mixed_length_tuples_under_symmetry_and_view_match_tlc() {
    on_checker_stack(|| {
        let sym_cfg = "\
CONSTANT NIL = NIL
CONSTANT Keys = {k1, k2}
SYMMETRY Sym
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
";
        let sym_body = r#"EXTENDS Naturals, Sequences, TLC
CONSTANTS NIL, Keys
VARIABLES args, q
Sym == Permutations(Keys)
Init == args = NIL /\ q = <<>>
Next ==
    \/ \E k \in Keys : args' = <<k>> /\ UNCHANGED q
    \/ \E k \in Keys : args' = <<k, 1>> /\ UNCHANGED q
    \/ /\ Len(q) < 2 /\ q' = Append(q, args) /\ UNCHANGED args
    \/ /\ Len(q) > 0 /\ args' = Head(q) /\ q' = Tail(q)
Inv ==
    /\ (args /= NIL) => args[1] \in Keys
    /\ Len(q) <= 2
"#;
        let sym_dir = write_case("SmallSym", sym_body, sym_cfg);
        let sym_tlc = run_tlc(sym_dir.path(), "SmallSym", "SmallSym.cfg");
        let sym_case = Case::new("SmallSym", sym_body, sym_cfg);
        let sym_ran = sym_case.run();
        assert_eq!(sym_ran.reference.end, End::Pass);
        let sym_expected = sym_ran.reference.counts.expect("sym counts");
        if let Some(tlc) = sym_tlc {
            assert_eq!(tlc.exit, 0);
            assert_eq!((tlc.distinct, tlc.generated, tlc.depth), sym_expected);
        }
        let sym_compiled = sym_case.compiles(End::Pass, sym_expected);
        assert!(
            matches!(
                sym_compiled.package.plan().schema.vars[0].repr,
                VarRepr::Enum { .. }
            ),
            "expected Enum under SYMMETRY, got {:?}",
            sym_compiled.package.plan().schema.vars[0].repr
        );
        for (backend, extra) in [
            ("auto", &[][..]),
            ("jit", &[]),
            ("rustc", &[]),
            ("jit", &["--compact", "1024"]),
            ("jit", &["--spill", "spill", "--spill-ram", "256M"]),
        ] {
            let (code, report) = run_cli(sym_dir.path(), "SmallSym", backend, extra);
            assert_cli_matches_counts(
                code,
                &report,
                (0, sym_expected.0, sym_expected.1, sym_expected.2),
                &format!("SmallSym {backend} {extra:?}"),
            );
        }

        let view_cfg = "\
CONSTANT NIL = NIL
CONSTANT Keys = {k1, k2}
CONSTANT p1 = p1
CONSTANT Procs = {p1}
VIEW View
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
";
        let view_body = r#"EXTENDS Naturals, Sequences
CONSTANTS NIL, Keys, p1, Procs
VARIABLES args, q, tick
View == <<args, q>>
Init == args = NIL /\ q = [p \in Procs |-> <<>>] /\ tick = 0
Next ==
    /\ tick' = (tick + 1) % 3
    /\ \/ /\ \E k \in Keys : args' = <<k>> /\ UNCHANGED q
       \/ /\ \E k \in Keys : args' = <<k, 1>> /\ UNCHANGED q
       \/ /\ Len(q[p1]) < 2 /\ q' = [q EXCEPT ![p1] = Append(@, args)] /\ UNCHANGED args
Inv == (args /= NIL) => args[1] \in Keys
"#;
        let view_dir = write_case("SmallView", view_body, view_cfg);
        let view_tlc = run_tlc(view_dir.path(), "SmallView", "SmallView.cfg");
        let view_case = Case::new("SmallView", view_body, view_cfg);
        let view_ran = view_case.run();
        assert_eq!(view_ran.reference.end, End::Pass);
        let view_expected = view_ran.reference.counts.expect("view counts");
        if let Some(tlc) = view_tlc {
            assert_eq!(tlc.exit, 0);
            assert_eq!((tlc.distinct, tlc.generated, tlc.depth), view_expected);
        }
        view_case.declines(End::Pass, view_expected, Decline::Interned);
        let (auto_code, auto_report) = run_cli(view_dir.path(), "SmallView", "auto", &[]);
        assert_cli_matches_counts(
            auto_code,
            &auto_report,
            (0, view_expected.0, view_expected.1, view_expected.2),
            "SmallView auto",
        );
        for (backend, extra) in [
            ("jit", &[][..]),
            ("rustc", &[]),
            ("jit", &["--compact", "1024"]),
            ("jit", &["--spill", "spill", "--spill-ram", "256M"]),
        ] {
            let (code, report) = run_cli(view_dir.path(), "SmallView", backend, extra);
            assert_clean_stop(code, &report, &format!("SmallView {backend} {extra:?}"));
        }

        // homogeneous mixed-length sequences under VIEW compile packed and match TLC everywhere
        let view_homo_cfg = "\
CONSTANT Keys = {k1, k2}
VIEW View
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
";
        let view_homo_body = r#"EXTENDS Naturals, Sequences
CONSTANT Keys
VARIABLES args, tick
View == <<args>>
Init == args = <<>> /\ tick = 0
Next ==
    /\ tick' = (tick + 1) % 3
    /\ \/ \E k \in Keys : args' = <<k>>
       \/ \E k \in Keys : args' = <<k, k>>
       \/ args' = <<>>
Inv == Len(args) <= 2
"#;
        let view_homo_dir = write_case("SmallViewHomo", view_homo_body, view_homo_cfg);
        let view_homo_tlc = run_tlc(view_homo_dir.path(), "SmallViewHomo", "SmallViewHomo.cfg");
        let view_homo_case = Case::new("SmallViewHomo", view_homo_body, view_homo_cfg);
        let view_homo_ran = view_homo_case.run();
        assert_eq!(view_homo_ran.reference.end, End::Pass);
        let view_homo_expected = view_homo_ran.reference.counts.expect("view homo counts");
        if let Some(tlc) = view_homo_tlc {
            assert_eq!(tlc.exit, 0);
            assert_eq!((tlc.distinct, tlc.generated, tlc.depth), view_homo_expected);
        }
        view_homo_case.compiles(End::Pass, view_homo_expected);
        for (backend, extra) in [
            ("auto", &[][..]),
            ("jit", &[]),
            ("rustc", &[]),
            ("jit", &["--spill", "spill", "--spill-ram", "256M"]),
        ] {
            let (code, report) = run_cli(view_homo_dir.path(), "SmallViewHomo", backend, extra);
            assert_cli_matches_counts(
                code,
                &report,
                (
                    0,
                    view_homo_expected.0,
                    view_homo_expected.1,
                    view_homo_expected.2,
                ),
                &format!("SmallViewHomo {backend} {extra:?}"),
            );
        }
        // `--compact` under VIEW is intentionally refused cleanly
        let (code, report) = run_cli(
            view_homo_dir.path(),
            "SmallViewHomo",
            "jit",
            &["--compact", "1024"],
        );
        assert_clean_stop(code, &report, "SmallViewHomo jit --compact");
    });
}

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
fn late_chain_clauses(count: usize) -> String {
    let mut out = String::new();
    for i in 1..count {
        out.push_str(&format!(
            "    \\/ /\\ pc = [tag |-> \"s{i}\"] /\\ pc' = [tag |-> \"s{next}\"] /\\ UNCHANGED <<args, q>>\n",
            next = i + 1
        ));
    }
    out
}

#[test]
fn adversarial_late_tuple_length_and_atom_trap_cleanly_across_backends() {
    on_checker_stack(|| {
        let chain = late_chain_clauses(49);
        let cfg = "\
CONSTANT NIL = NIL
CONSTANT Late = Late
CONSTANT p1 = p1
CONSTANT Procs = {p1}
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
";

        // 1) Late 3-tuple produced via Append at depth 50 after only NIL, <<1>>, <<1, 2>> were
        //    seen statically; analysis omits <<1, 2, 3>> from `args`'s Enum domain.
        let late_len_body = format!(
            r#"EXTENDS Naturals, Sequences
CONSTANTS NIL, Late, p1, Procs
VARIABLES pc, args, q
Init == pc = [tag |-> "s0"] /\ args = NIL /\ q = [p \in Procs |-> <<>>]
Next ==
    \/ /\ pc = [tag |-> "s0"] /\ args = NIL /\ args' = <<1>> /\ UNCHANGED <<pc, q>>
    \/ /\ pc = [tag |-> "s0"] /\ args = <<1>> /\ args' = <<1, 2>> /\ UNCHANGED <<pc, q>>
    \/ /\ pc = [tag |-> "s0"] /\ args = <<1, 2>> /\ pc' = [tag |-> "s1"] /\ UNCHANGED <<args, q>>
{chain}    \/ /\ pc = [tag |-> "s49"] /\ pc' = [tag |-> "s50"] /\ args' = Append(args, 3) /\ UNCHANGED q
Inv ==
    /\ (pc = [tag |-> "s50"]) => (Len(args) = 3 /\ args[3] = 3)
    /\ (pc /= [tag |-> "s50"]) => (args = NIL \/ Len(args) \in {{1, 2}})
"#
        );

        let dir1 = write_case("LateLen", &late_len_body, cfg);
        let tlc1 = run_tlc(dir1.path(), "LateLen", "LateLen.cfg");
        let case1 = Case::new("LateLen", &late_len_body, cfg);
        let ran1 = case1.run();
        assert_eq!(ran1.reference.end, End::Pass);
        let expected1 = ran1.reference.counts.expect("LateLen counts");
        if let Some(tlc) = tlc1 {
            assert_eq!(tlc.exit, 0);
            assert_eq!((tlc.distinct, tlc.generated, tlc.depth), expected1);
        }
        // confirm the compiled layout really omitted the late 3-tuple from `args`'s Enum
        let compiled1 = case1.compile_only().expect("LateLen compiles");
        let args_var = &compiled1.package.plan().schema.vars[1];
        assert!(
            matches!(&args_var.repr, VarRepr::Enum { values, .. } if values.len() == 3),
            "expected narrow 3-value Enum missing <<1, 2, 3>>, got {:?}",
            args_var.repr
        );
        // LIR interpreter and Cranelift must stop cleanly rather than corrupting bits or passing
        case1.stops(End::Pass, Some(expected1), None);

        // auto must fall back cleanly and match TLC; forced jit/rustc/compact/spill must stop cleanly
        let (auto_code, auto_report) = run_cli(dir1.path(), "LateLen", "auto", &[]);
        assert_cli_matches_counts(
            auto_code,
            &auto_report,
            (0, expected1.0, expected1.1, expected1.2),
            "LateLen auto",
        );
        for (backend, extra) in [
            ("jit", &[][..]),
            ("rustc", &[]),
            ("jit", &["--compact", "1024"]),
            ("jit", &["--spill", "spill", "--spill-ram", "256M"]),
        ] {
            let (code, report) = run_cli(dir1.path(), "LateLen", backend, extra);
            assert_clean_stop(code, &report, &format!("LateLen {backend} {extra:?}"));
        }

        // 2) Late unseen atom appended into a bounded Seq(FiniteDomain) at depth 50
        let late_atom_body = format!(
            r#"EXTENDS Naturals, Sequences
CONSTANTS NIL, Late, p1, Procs
VARIABLES pc, args, q
Init == pc = [tag |-> "s0"] /\ args = NIL /\ q = <<>>
Next ==
    \/ /\ pc = [tag |-> "s0"] /\ args = NIL /\ args' = <<1>> /\ q' = Append(q, NIL) /\ UNCHANGED pc
    \/ /\ pc = [tag |-> "s0"] /\ args = <<1>> /\ args' = <<1, 2>> /\ q' = Append(q, <<1>>) /\ UNCHANGED pc
    \/ /\ pc = [tag |-> "s0"] /\ args = <<1, 2>> /\ pc' = [tag |-> "s1"] /\ UNCHANGED <<args, q>>
{chain}    \/ /\ pc = [tag |-> "s49"] /\ pc' = [tag |-> "s50"] /\ q' = Append(q, Late) /\ UNCHANGED args
Inv == (pc = [tag |-> "s50"]) => (Len(q) = 3 /\ q[3] = Late)
"#
        );

        let dir2 = write_case("LateAtom", &late_atom_body, cfg);
        let tlc2 = run_tlc(dir2.path(), "LateAtom", "LateAtom.cfg");
        let case2 = Case::new("LateAtom", &late_atom_body, cfg);
        let ran2 = case2.run();
        assert_eq!(ran2.reference.end, End::Pass);
        let expected2 = ran2.reference.counts.expect("LateAtom counts");
        if let Some(tlc) = tlc2 {
            assert_eq!(tlc.exit, 0);
            assert_eq!((tlc.distinct, tlc.generated, tlc.depth), expected2);
        }
        let compiled2 = case2.compile_only().expect("LateAtom compiles");
        let q_var = &compiled2.package.plan().schema.vars[2];
        assert!(
            matches!(
                &q_var.repr,
                VarRepr::Seq { elem, .. }
                    if matches!(elem.as_ref(), VarRepr::Enum { values, .. } if values.len() == 2)
            ),
            "expected narrow Seq(Enum(2)) missing Late, got {:?}",
            q_var.repr
        );
        case2.stops(End::Pass, Some(expected2), None);

        let (auto_code, auto_report) = run_cli(dir2.path(), "LateAtom", "auto", &[]);
        assert_cli_matches_counts(
            auto_code,
            &auto_report,
            (0, expected2.0, expected2.1, expected2.2),
            "LateAtom auto",
        );
        for (backend, extra) in [
            ("jit", &[][..]),
            ("rustc", &[]),
            ("jit", &["--compact", "1024"]),
            ("jit", &["--spill", "spill", "--spill-ram", "256M"]),
        ] {
            let (code, report) = run_cli(dir2.path(), "LateAtom", backend, extra);
            assert_clean_stop(code, &report, &format!("LateAtom {backend} {extra:?}"));
        }

        // 3) Late unseen tuple produced via EXCEPT and SubSeq, and under SYMMETRY
        let sym_cfg = "\
CONSTANT NIL = NIL
CONSTANT Keys = {k1, k2}
SYMMETRY Sym
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
";
        let sym_chain = late_chain_clauses(49);
        let late_sym_body = format!(
            r#"EXTENDS Naturals, Sequences, TLC
CONSTANTS NIL, Keys
VARIABLES pc, args, q
Sym == Permutations(Keys)
Init == pc = [tag |-> "s0"] /\ args = NIL /\ q = <<>>
Next ==
    \/ /\ pc = [tag |-> "s0"] /\ args = NIL /\ \E k \in Keys : args' = <<k>> /\ UNCHANGED <<pc, q>>
    \/ /\ pc = [tag |-> "s0"] /\ args /= NIL /\ Len(args) = 1 /\ args' = Append(args, 1) /\ UNCHANGED <<pc, q>>
    \/ /\ pc = [tag |-> "s0"] /\ args /= NIL /\ Len(args) = 2 /\ pc' = [tag |-> "s1"] /\ UNCHANGED <<args, q>>
{sym_chain}    \/ /\ pc = [tag |-> "s49"] /\ pc' = [tag |-> "s50"] /\ args' = [Append(args, 2) EXCEPT ![2] = 9] /\ q' = SubSeq(args, 1, 1)
Inv == (pc = [tag |-> "s50"]) => (Len(args) = 3 /\ args[2] = 9 /\ Len(q) = 1)
"#
        );
        let dir3 = write_case("LateSym", &late_sym_body, sym_cfg);
        let tlc3 = run_tlc(dir3.path(), "LateSym", "LateSym.cfg");
        let case3 = Case::new("LateSym", &late_sym_body, sym_cfg);
        let ran3 = case3.run();
        assert_eq!(ran3.reference.end, End::Pass);
        let expected3 = ran3.reference.counts.expect("LateSym counts");
        if let Some(tlc) = tlc3 {
            assert_eq!(tlc.exit, 0);
            assert_eq!((tlc.distinct, tlc.generated, tlc.depth), expected3);
        }
        let (auto_code, auto_report) = run_cli(dir3.path(), "LateSym", "auto", &[]);
        assert_cli_matches_counts(
            auto_code,
            &auto_report,
            (0, expected3.0, expected3.1, expected3.2),
            "LateSym auto",
        );
        for (backend, extra) in [
            ("jit", &[][..]),
            ("rustc", &[]),
            ("jit", &["--compact", "1024"]),
            ("jit", &["--spill", "spill", "--spill-ram", "256M"]),
        ] {
            let (code, report) = run_cli(dir3.path(), "LateSym", backend, extra);
            if code == 0 {
                assert_cli_matches_counts(
                    code,
                    &report,
                    (0, expected3.0, expected3.1, expected3.2),
                    &format!("LateSym {backend} {extra:?}"),
                );
            } else {
                assert_clean_stop(code, &report, &format!("LateSym {backend} {extra:?}"));
            }
        }
    });
}

#[test]
fn depth_three_late_branch_and_misguessed_hints_never_misencode() {
    on_checker_stack(|| {
        let cfg = "\
CONSTANT NIL = NIL
CONSTANT Late = Late
INIT Init
NEXT Next
INVARIANT Inv
CHECK_DEADLOCK FALSE
";
        let body = r#"EXTENDS Naturals, Sequences
CONSTANTS NIL, Late
VARIABLES step, args
Init == step = 0 /\ args = NIL
Next ==
    \/ /\ step = 0 /\ step' = 1 /\ args' = <<1>>
    \/ /\ step = 1 /\ step' = 2 /\ args' = <<1, 2>>
    \/ /\ step = 2 /\ step' = 3 /\ args' = Append(args, 3)
    \/ /\ step = 3 /\ step' = 4 /\ args' = Late
Inv ==
    /\ (step = 3) => (Len(args) = 3 /\ args[3] = 3)
    /\ (step = 4) => (args = Late)
"#;
        let dir = write_case("DepthThree", body, cfg);
        let tlc = run_tlc(dir.path(), "DepthThree", "DepthThree.cfg");
        let case = Case::new("DepthThree", body, cfg);
        let (ran, verdict) = case.run_with_verdict();
        assert_eq!(ran.reference.end, End::Pass);
        let expected = ran.reference.counts.expect("DepthThree counts");
        if let Some(tlc) = tlc {
            assert_eq!(tlc.exit, 0);
            assert_eq!((tlc.distinct, tlc.generated, tlc.depth), expected);
        }
        let compiled = case.compiles(End::Pass, expected);
        for seed in 0..8 {
            let run = compiled.misguessed_strict(&ran.reference, verdict.as_ref(), seed);
            assert!(
                !matches!(run.outcome, parity::Outcome::Wrong(_)),
                "seed {seed} produced wrong outcome: {run:?}"
            );
        }
        for (backend, extra) in [
            ("auto", &[][..]),
            ("jit", &[]),
            ("rustc", &[]),
            ("jit", &["--compact", "1024"]),
            ("jit", &["--spill", "spill", "--spill-ram", "256M"]),
        ] {
            let (code, report) = run_cli(dir.path(), "DepthThree", backend, extra);
            assert_cli_matches_counts(
                code,
                &report,
                (0, expected.0, expected.1, expected.2),
                &format!("DepthThree {backend} {extra:?}"),
            );
        }
    });
}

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
fn missing_and_mixed_except_on_mixed_length_tuples_match_tlc() {
    on_checker_stack(|| {
        let cfg = "INIT Init
NEXT Next
CHECK_DEADLOCK FALSE
";
        let cases = [
            (
                "MissingExcept",
                r#"EXTENDS Naturals
VARIABLES x, y
Init == x \in {<<1>>, <<1, 2>>} /\ y = <<>>
Next == y' = [x EXCEPT ![3] = @] /\ UNCHANGED x
"#,
                (4u64, 6u64, 2u64),
            ),
            (
                "MixedPresentAbsentExcept",
                r#"EXTENDS Naturals
VARIABLES x, y
Init == x \in {<<1>>, <<1, 2>>} /\ y = <<>>
Next == y' = [x EXCEPT ![2] = @ + 1] /\ UNCHANGED x
"#,
                (4u64, 6u64, 2u64),
            ),
        ];

        for (name, body, expected_counts) in cases {
            let dir = write_case(name, body, cfg);
            let tlc = run_tlc(dir.path(), name, &format!("{name}.cfg"));
            let case = Case::new(name, body, cfg);
            let ran = case.run();
            assert_eq!(ran.reference.end, End::Pass, "{name} reference failed");
            let expected = ran.reference.counts.expect("reference counts");
            assert_eq!(expected, expected_counts, "{name} counts mismatch");
            if let Some(tlc) = tlc {
                assert_eq!(tlc.exit, 0, "{name} TLC exit");
                assert_eq!((tlc.distinct, tlc.generated, tlc.depth), expected);
            }
            let _compiled = case.compiles(End::Pass, expected);
            for (backend, extra) in [
                ("auto", &[][..]),
                ("jit", &[]),
                ("rustc", &[]),
                ("jit", &["--compact", "1024"]),
                ("jit", &["--spill", "spill", "--spill-ram", "256M"]),
            ] {
                let (code, report) = run_cli(dir.path(), name, backend, extra);
                assert_cli_matches_counts(
                    code,
                    &report,
                    (0, expected.0, expected.1, expected.2),
                    &format!("{name} {backend} {extra:?}"),
                );
            }
        }
    });
}

#[test]
fn action_order_with_wide_tuple_gap_keeps_identical_packed_enum() {
    on_checker_stack(|| {
        let cfg = "INIT Init
NEXT Next
CONSTANT NIL = NIL
CONSTANT K = K
CHECK_DEADLOCK FALSE
";
        let actions = ["x' = <<K, 1>>", "x' = <<K, 100>>", "x' = <<K>>"];
        let perms = [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ];
        let mut baseline_layout = None;

        for (idx, order) in perms.iter().enumerate() {
            let name = format!("WideGapOrder{idx}");
            let body = format!(
                "EXTENDS Naturals\nCONSTANTS NIL, K\nVARIABLES x\nInit == x = NIL\nNext ==\n    \\/ {}\n    \\/ {}\n    \\/ {}\n",
                actions[order[0]], actions[order[1]], actions[order[2]]
            );
            let case = Case::new(&name, &body, cfg);
            let ran = case.run();
            assert_eq!(ran.reference.end, End::Pass);
            assert_eq!(ran.reference.counts, Some((4, 13, 2)));
            let compiled = case.compiles(End::Pass, (4, 13, 2));
            let schema = &compiled.package.plan().schema;
            assert!(
                !schema.uses_intern,
                "{name} order {order:?} fell back to interning: {:#?}",
                schema.vars
            );
            assert_eq!(schema.state_words, 1, "{name} state_words");
            let VarRepr::Enum { ref values, .. } = schema.vars[0].repr else {
                panic!(
                    "{name} order {order:?} expected 4-value Enum, got {:?}",
                    schema.vars[0].repr
                );
            };
            assert_eq!(values.len(), 4, "{name} order {order:?} enum cardinality");
            assert_eq!(
                schema.vars[0].bit_width().bits(),
                2,
                "{name} order {order:?} bit width"
            );
            let layout = (
                schema.state_words,
                schema.vars[0].bit_width().bits(),
                values.len(),
                format!("{:?}", schema.vars[0].repr),
            );
            if let Some(ref prev) = baseline_layout {
                assert_eq!(&layout, prev, "{name} layout depended on action order");
            } else {
                baseline_layout = Some(layout);
            }

            if idx == 0 || idx == 5 {
                let dir = write_case(&name, &body, cfg);
                if let Some(tlc) = run_tlc(dir.path(), &name, &format!("{name}.cfg")) {
                    assert_eq!(tlc.exit, 0);
                    assert_eq!((tlc.distinct, tlc.generated, tlc.depth), (4, 13, 2));
                }
                let (code, report) = run_cli(dir.path(), &name, "jit", &[]);
                assert_cli_matches_counts(code, &report, (0, 4, 13, 2), &format!("{name} jit"));
            }
        }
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

#[test]
fn open_mixed_value_sequence_history_keeps_unlimited_length_on_jit() {
    on_checker_stack(|| {
        let cfg = "INIT Init
NEXT Next
CONSTANT NIL = NIL
CONSTANT p1 = p1
CHECK_DEADLOCK FALSE
";
        let body = r#"EXTENDS Naturals, Sequences
CONSTANTS NIL, p1
VARIABLES n, q
Init == n = 0 /\ q = [p \in {p1} |-> <<>>]
Next ==
    /\ n < 17
    /\ n' = n + 1
    /\ q' = [q EXCEPT ![p1] = Append(@, IF n % 2 = 0 THEN NIL ELSE n % 9)]
"#;
        let dir = write_case("OpenHist17", body, cfg);
        let tlc = run_tlc(dir.path(), "OpenHist17", "OpenHist17.cfg");
        let case = Case::new("OpenHist17", body, cfg);
        let ran = case.run();
        assert_eq!(ran.reference.end, End::Pass);
        let expected = ran.reference.counts.expect("OpenHist17 counts");
        assert_eq!(expected.0, 18, "expected 18 distinct states for 17 appends");
        if let Some(tlc) = tlc {
            assert_eq!(tlc.exit, 0);
            assert_eq!((tlc.distinct, tlc.generated, tlc.depth), expected);
        }
        let _compiled = case.compiles(End::Pass, expected);
        for backend in ["auto", "jit"] {
            let (code, report) = run_cli(dir.path(), "OpenHist17", backend, &[]);
            assert_cli_matches_counts(
                code,
                &report,
                (0, expected.0, expected.1, expected.2),
                &format!("OpenHist17 {backend}"),
            );
        }
    });
}

#[test]
fn view_over_changing_domain_map_with_mixed_values_compiles_on_jit() {
    on_checker_stack(|| {
        let cfg = "INIT Init
NEXT Next
VIEW View
CONSTANT NIL = NIL
CONSTANT Keys = {k1, k2}
CHECK_DEADLOCK FALSE
";
        let body = r#"EXTENDS Naturals, Sequences
CONSTANTS NIL, Keys
VARIABLES m, t
Vals == {NIL} \cup {<<k>> : k \in Keys} \cup {<<k, 1>> : k \in Keys}
Init == m = <<>> /\ t = 0
Next ==
    /\ t' = (t + 1) % 3
    /\ \/ \E k \in Keys, v \in Vals :
            m' = [x \in (DOMAIN m) \cup {k} |-> IF x = k THEN v ELSE m[x]]
       \/ \E k \in DOMAIN m :
            m' = [x \in (DOMAIN m) \ {k} |-> m[x]]
View == <<m, t>>
"#;
        let dir = write_case("ViewMixedMap", body, cfg);
        let expected = if let Some(tlc) = run_tlc(dir.path(), "ViewMixedMap", "ViewMixedMap.cfg") {
            assert_eq!(tlc.exit, 0);
            (tlc.distinct, tlc.generated, tlc.depth)
        } else {
            (108, 1261, 5)
        };
        let case = Case::new("ViewMixedMap", body, cfg);
        case.with_input(parity::CPU, |input| {
            compile(input, Default::default())
                .expect("VIEW over changing-domain map with mixed values must compile on CPU");
        });
        for (backend, extra) in [
            ("interp", &[][..]),
            ("auto", &[]),
            ("jit", &[]),
            ("rustc", &[]),
            ("jit", &["--spill", "spill", "--spill-ram", "256M"]),
        ] {
            let (code, report) = run_cli(dir.path(), "ViewMixedMap", backend, extra);
            assert_cli_matches_counts(
                code,
                &report,
                (0, expected.0, expected.1, expected.2),
                &format!("ViewMixedMap {backend} {extra:?}"),
            );
        }
    });
}

#[test]
fn growing_atoms_counters_widen_and_match_tlc_across_backends() {
    on_checker_stack(|| {
        let cli_modes: [(&str, &[&str]); 5] = [
            ("jit", &[]),
            ("rustc", &[]),
            ("auto", &[]),
            ("auto", &["--compact", "4096"]),
            ("auto", &["--spill", "spill", "--spill-ram", "256M"]),
        ];

        // 1) NilRec bound sweep (45, 49, 60, 64, 66, 100): none may overflow at MAX_ROUNDS
        let nil_cfg = "CONSTANT NIL = NIL\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        for bound in [45u64, 49, 60, 64, 66, 100] {
            let name = format!("NilRec{bound}");
            let body = format!(
                "EXTENDS Naturals\nCONSTANT NIL\nVARIABLE m\nInit == m = NIL\n\
                 Next == \\/ m = NIL /\\ m' = [ts |-> 0]\n        \
                 \\/ m /= NIL /\\ m.ts < {bound} /\\ m' = [ts |-> m.ts + 1]\n"
            );
            let expected = (bound + 2, bound + 2, bound + 2);
            let case = Case::new(&name, &body, nil_cfg);
            let _compiled = case.compiles(End::Pass, expected);
            let dir = write_case(&name, &body, nil_cfg);
            if let Some(tlc) = run_tlc(dir.path(), &name, &format!("{name}.cfg")) {
                assert_eq!(tlc.exit, 0, "{name} TLC exit");
                assert_eq!((tlc.distinct, tlc.generated, tlc.depth), expected);
            }
            let modes: &[(&str, &[&str])] = if bound == 60 || bound == 100 {
                &cli_modes
            } else {
                &[("jit", &[])]
            };
            for (backend, extra) in modes {
                let (code, report) = run_cli(dir.path(), &name, backend, extra);
                assert_cli_matches_counts(
                    code,
                    &report,
                    (0, expected.0, expected.1, expected.2),
                    &format!("{name} {backend} {extra:?}"),
                );
            }
        }

        // 2) CountEmpty, NilTup, NilInt, and CountFn across jit, rustc, default compact/spill
        let pass_cases = [
            (
                "CountEmpty",
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                r#"EXTENDS Naturals, Sequences
VARIABLE x
Init == x = <<>>
Next == \/ x = <<>> /\ x' = <<0>>
        \/ x /= <<>> /\ x[1] < 100 /\ x' = <<x[1] + 1>>
"#,
                (102, 102, 102),
            ),
            (
                "NilTup",
                nil_cfg,
                r#"EXTENDS Naturals, Sequences
CONSTANT NIL
VARIABLE m
Init == m = NIL
Next == \/ m = NIL /\ m' = <<"a", 0>>
        \/ m /= NIL /\ m[2] < 100 /\ m' = <<"a", m[2] + 1>>
"#,
                (102, 102, 102),
            ),
            (
                "NilInt",
                nil_cfg,
                r#"EXTENDS Naturals
CONSTANT NIL
VARIABLE m
Init == m = NIL
Next == \/ m = NIL /\ m' = 0
        \/ m /= NIL /\ m < 100 /\ m' = m + 1
"#,
                (102, 102, 102),
            ),
            (
                "CountFn",
                "CONSTANT P = {p1}\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                r#"EXTENDS Naturals, Sequences
CONSTANT P
VARIABLE f
Init == f = [p \in P |-> <<>>]
Next == \E p \in P :
    \/ f[p] = <<>> /\ f' = [f EXCEPT ![p] = <<0>>]
    \/ f[p] /= <<>> /\ f[p][1] < 70 /\ f' = [f EXCEPT ![p] = <<@[1] + 1>>]
"#,
                (72, 72, 72),
            ),
        ];

        for (name, cfg, body, expected) in pass_cases {
            let dir = write_case(name, body, cfg);
            if let Some(tlc) = run_tlc(dir.path(), name, &format!("{name}.cfg")) {
                assert_eq!(tlc.exit, 0, "{name} TLC exit");
                assert_eq!((tlc.distinct, tlc.generated, tlc.depth), expected);
            }
            let case = Case::new(name, body, cfg);
            let _compiled = case.compiles(End::Pass, expected);
            for (backend, extra) in cli_modes {
                let (code, report) = run_cli(dir.path(), name, backend, extra);
                assert_cli_matches_counts(
                    code,
                    &report,
                    (0, expected.0, expected.1, expected.2),
                    &format!("{name} {backend} {extra:?}"),
                );
            }
        }

        // 3) GDeepViol: NilRec counter with invariant failing at 80 must report exit 12 everywhere
        let viol_cfg =
            "CONSTANT NIL = NIL\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let viol_body = r#"EXTENDS Naturals
CONSTANT NIL
VARIABLE m
Init == m = NIL
Next == \/ m = NIL /\ m' = [ts |-> 0]
        \/ m /= NIL /\ m.ts < 100 /\ m' = [ts |-> m.ts + 1]
Inv == m = NIL \/ m.ts < 80
"#;
        let viol_dir = write_case("GDeepViol", viol_body, viol_cfg);
        if let Some(tlc) = run_tlc(viol_dir.path(), "GDeepViol", "GDeepViol.cfg") {
            assert_eq!(tlc.exit, 12, "GDeepViol TLC exit");
            assert_eq!((tlc.distinct, tlc.generated), (82, 82));
        }
        for (backend, extra) in cli_modes {
            let (code, report) = run_cli(viol_dir.path(), "GDeepViol", backend, extra);
            assert_eq!(code, 12, "GDeepViol {backend} {extra:?}: {report}");
            assert_eq!(
                report["exit_code"], 12,
                "GDeepViol {backend} {extra:?}: {report}"
            );
            assert_eq!(
                report["result"], "violation",
                "GDeepViol {backend} {extra:?}: {report}"
            );
            assert_eq!(
                report["violation"]["property"], "Inv",
                "GDeepViol {backend} {extra:?}: {report}"
            );
            let trace = report["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("GDeepViol missing trace {backend} {extra:?}: {report}"));
            assert_eq!(
                trace.len(),
                82,
                "GDeepViol trace length {backend} {extra:?}: {report}"
            );
            assert_eq!(
                trace.last().unwrap()["vars"]["m"]["ts"],
                80,
                "GDeepViol final state {backend} {extra:?}: {report}"
            );
            let bfs = if !report["stats"].is_null() {
                &report["stats"]
            } else {
                &report["runner"]["stopped_bfs"]
            };
            assert_eq!(
                (bfs["distinct"].as_u64(), bfs["generated"].as_u64()),
                (Some(82), Some(82)),
                "GDeepViol counts {backend} {extra:?}: {report}"
            );
        }
    });
}

#[test]
fn finite_scalar_and_fold_atoms_stay_packed_and_gpu_eligible() {
    on_checker_stack(|| {
        let cpu = parity::CPU;
        let gpu = CompileRequest::verdict(CompileTarget::Gpu);
        let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

        let scalar_chain: String = (0..20)
            .map(|i| {
                format!(
                    "    \\/ pc = \"s{i}\" /\\ pc' = \"s{next}\" /\\ y' = y\n",
                    next = i + 1
                )
            })
            .collect();

        // 1) 20-label scalar pc with UNCHANGED pc stays 5-bit Enum and GPU-eligible
        let scalar_body = format!(
            "EXTENDS Naturals\nVARIABLES pc, y\nInit == pc = \"s0\" /\\ y = 0\n\
             Next ==\n{scalar_chain}    \\/ y' = 1 - y /\\ UNCHANGED pc\n"
        );
        let scalar_case = Case::new("ScalarPc20", &scalar_body, cfg);
        scalar_case.with_input(cpu, |input| {
            let compiled = compile(input, Default::default()).expect("ScalarPc20 CPU compiles");
            let schema = &compiled.plan().schema;
            assert!(!schema.uses_intern, "ScalarPc20 must not intern");
            let pc = schema.vars.iter().find(|v| v.name == "pc").unwrap();
            assert_eq!(pc.bit_width().bits(), 5, "ScalarPc20 pc width: {pc:#?}");
            assert!(
                matches!(&pc.repr, VarRepr::Enum { values, .. } if values.len() == 21),
                "ScalarPc20 expected 21-value Enum, got {:?}",
                pc.repr
            );
        });
        scalar_case.with_input(gpu, |input| {
            let compiled = compile(input, Default::default()).expect("ScalarPc20 GPU compiles");
            assert!(!compiled.plan().schema.uses_intern);
        });

        // 2) 20-label 8-process pc stays 40 bits / 1 word and GPU-eligible
        let proc_cfg = "CONSTANT P = {p1, p2, p3, p4, p5, p6, p7, p8}\n\
                        INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
        let proc_chain: String = (0..20)
            .map(|i| {
                format!(
                    "        \\/ pc[p] = \"s{i}\" /\\ pc' = [pc EXCEPT ![p] = \"s{next}\"]\n",
                    next = i + 1
                )
            })
            .collect();
        let proc_body = format!(
            "EXTENDS Naturals\nCONSTANT P\nVARIABLE pc\nInit == pc = [p \\in P |-> \"s0\"]\n\
             Next == \\E p \\in P :\n{proc_chain}"
        );
        let proc_case = Case::new("ProcPc20", &proc_body, proc_cfg);
        proc_case.with_input(cpu, |input| {
            let compiled = compile(input, Default::default()).expect("ProcPc20 CPU compiles");
            let schema = &compiled.plan().schema;
            assert!(!schema.uses_intern, "ProcPc20 must not intern");
            assert_eq!(schema.state_words, 1, "ProcPc20 state_words: {schema:#?}");
            let pc = schema.vars.iter().find(|v| v.name == "pc").unwrap();
            assert_eq!(pc.bit_width().bits(), 40, "ProcPc20 pc width: {pc:#?}");
        });
        proc_case.with_input(gpu, |input| {
            let compiled = compile(input, Default::default()).expect("ProcPc20 GPU compiles");
            assert!(!compiled.plan().schema.uses_intern);
            assert_eq!(compiled.plan().schema.state_words, 1);
        });

        // 3) 20-label pc + UNCHANGED pc + VIEW V == <<pc, y>> matches TLC (42, 83, 22) everywhere
        let view_cfg = "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n";
        let view_body = format!(
            "EXTENDS Naturals\nVARIABLES pc, y\nInit == pc = \"s0\" /\\ y = 0\n\
             Next ==\n{scalar_chain}    \\/ y' = 1 - y /\\ UNCHANGED pc\nV == <<pc, y>>\n"
        );
        let view_dir = write_case("ViewPc20", &view_body, view_cfg);
        if let Some(tlc) = run_tlc(view_dir.path(), "ViewPc20", "ViewPc20.cfg") {
            assert_eq!(tlc.exit, 0);
            assert_eq!((tlc.distinct, tlc.generated, tlc.depth), (42, 83, 22));
        }
        let view_case = Case::new("ViewPc20", &view_body, view_cfg);
        view_case.with_input(cpu, |input| {
            let compiled = compile(input, Default::default()).expect("ViewPc20 CPU compiles");
            let schema = &compiled.plan().schema;
            assert!(!schema.uses_intern, "ViewPc20 must not intern");
            let pc = schema.vars.iter().find(|v| v.name == "pc").unwrap();
            assert_eq!(pc.bit_width().bits(), 5, "ViewPc20 pc width: {pc:#?}");
        });
        view_case.with_input(gpu, |input| {
            let compiled = compile(input, Default::default()).expect("ViewPc20 GPU compiles");
            assert!(!compiled.plan().schema.uses_intern);
        });
        for backend in ["jit", "rustc", "auto"] {
            let (code, report) = run_cli(view_dir.path(), "ViewPc20", backend, &[]);
            assert_cli_matches_counts(
                code,
                &report,
                (0, 42, 83, 22),
                &format!("ViewPc20 {backend}"),
            );
        }

        // 4) Boolean first set TRUE at step 20 stays 1 bit and GPU-eligible
        let bool_body = r#"EXTENDS Naturals
VARIABLES step, flag
Init == step = 0 /\ flag = FALSE
Next ==
    \/ /\ step < 20 /\ step' = step + 1 /\ UNCHANGED flag
    \/ /\ step = 20 /\ flag' = TRUE /\ UNCHANGED step
"#;
        let bool_case = Case::new("LateBool20", bool_body, cfg);
        bool_case.with_input(cpu, |input| {
            let compiled = compile(input, Default::default()).expect("LateBool20 CPU compiles");
            let schema = &compiled.plan().schema;
            assert!(!schema.uses_intern, "LateBool20 must not intern");
            let flag = schema.vars.iter().find(|v| v.name == "flag").unwrap();
            assert_eq!(
                flag.bit_width().bits(),
                1,
                "LateBool20 flag width: {flag:#?}"
            );
        });
        bool_case.with_input(gpu, |input| {
            let compiled = compile(input, Default::default()).expect("LateBool20 GPU compiles");
            assert!(!compiled.plan().schema.uses_intern);
        });

        // 5) FoldLeft through 6 string labels stays 3 bits and GPU-eligible
        let fold_body = r#"EXTENDS Naturals, Sequences, SequencesExt
VARIABLES st, k
Step(acc, e) ==
    IF acc = "s0" THEN "s1"
    ELSE IF acc = "s1" THEN "s2"
    ELSE IF acc = "s2" THEN "s3"
    ELSE IF acc = "s3" THEN "s4"
    ELSE IF acc = "s4" THEN "s5"
    ELSE "s5"
Init == st = "s0" /\ k = 0
Next ==
    \/ /\ k < 5 /\ k' = k + 1 /\ st' = FoldLeft(Step, "s0", [i \in 1..k' |-> i])
    \/ /\ k = 5 /\ UNCHANGED <<st, k>>
"#;
        let fold_case = Case::new("FoldLabels6", fold_body, cfg);
        let fold_ran = fold_case.run();
        assert_eq!(fold_ran.reference.end, End::Pass);
        let fold_expected = fold_ran.reference.counts.expect("FoldLabels6 counts");
        let fold_compiled = fold_case.compiles(End::Pass, fold_expected);
        let fold_schema = &fold_compiled.package.plan().schema;
        assert!(!fold_schema.uses_intern, "FoldLabels6 must not intern");
        let st = fold_schema.vars.iter().find(|v| v.name == "st").unwrap();
        assert_eq!(st.bit_width().bits(), 3, "FoldLabels6 st width: {st:#?}");
        fold_case.with_input(gpu, |input| {
            let compiled = compile(input, Default::default()).expect("FoldLabels6 GPU compiles");
            assert!(!compiled.plan().schema.uses_intern);
        });
    });
}
