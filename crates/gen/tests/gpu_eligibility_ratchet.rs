//! In-process GPU eligibility ratchet: guards against silent schema regressions that push
//! GPU-eligible TLA+ models onto CPU-only interned handles (no GPU hardware required)

use warpspec_gen::pipeline::{CompileOptions, CompileRequest, CompileTarget, compile};
use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};

fn compile_for_gpu(name: &str, tla: &str, cfg: &str) {
    let dir = tempfile::tempdir().expect("tempdir");
    let tla_path = dir.path().join(format!("{name}.tla"));
    let cfg_path = dir.path().join(format!("{name}.cfg"));
    std::fs::write(&tla_path, tla).expect("write tla");
    std::fs::write(&cfg_path, cfg).expect("write cfg");

    let name_owned = name.to_owned();
    startup(
        &tla_path,
        &cfg_path,
        RunConfig::recorded(Options::default(), Limits::default()),
        move |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("{name_owned}: expected searchable startup outcome");
            };
            let snapshot = ready.snapshot().expect("searchable snapshot");
            let input = snapshot
                .compiler_input(CompileRequest::verdict(CompileTarget::Gpu))
                .unwrap_or_else(|e| panic!("{name_owned}: GPU compiler_input declined: {e:?}"));
            compile(&input, CompileOptions::default())
                .unwrap_or_else(|e| panic!("{name_owned}: GPU compilation regressed: {e:?}"));
            Ok(())
        },
    )
    .unwrap_or_else(|e| panic!("{name}: startup failed: {e:?}"));
}

#[test]
fn representative_gpu_eligible_models_stay_gpu_eligible() {
    let panel: &[(&str, &str, &str)] = &[
        (
            "BoundedCounter",
            "---- MODULE BoundedCounter ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 8\nInv == x < 8\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "FixedDomainFunction",
            "---- MODULE FixedDomainFunction ----\nEXTENDS Integers\nVARIABLE f\nInit == f = [i \\in 1..4 |-> 0]\nNext == \\E i \\in 1..4 : f' = [f EXCEPT ![i] = (@ + 1) % 3]\nInv == f[1] <= 2\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "RecordAndTupleState",
            "---- MODULE RecordAndTupleState ----\nEXTENDS Integers\nVARIABLES r, p\nInit == r = [a |-> 0, b |-> FALSE] /\\ p = <<0, 1>>\nNext == r' = [r EXCEPT !.a = (@ + 1) % 4, !.b = ~@] /\\ p' = <<p[2], (p[1] + 1) % 4>>\nInv == r.a < 4\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "FiniteBitSetAndSequence",
            "---- MODULE FiniteBitSetAndSequence ----\nEXTENDS Integers, Sequences, FiniteSets\nVARIABLES s, q\nInit == s = {} /\\ q = <<>>\nNext == \\/ (\\E x \\in 1..4 : x \\notin s /\\ s' = s \\cup {x} /\\ q' = Append(q, x))\n        \\/ (Len(q) > 0 /\\ s' = s \\ {Head(q)} /\\ q' = Tail(q))\nInv == Cardinality(s) = Len(q)\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "SymmetryFixedFunction",
            "---- MODULE SymmetryFixedFunction ----\nEXTENDS Integers, TLC\nCONSTANT Nodes\nVARIABLE state\nSym == Permutations(Nodes)\nInit == state = [n \\in Nodes |-> 0]\nNext == \\E n \\in Nodes : state' = [state EXCEPT ![n] = (@ + 1) % 3]\nInv == \\A n \\in Nodes : state[n] < 3\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nSYMMETRY Sym\nCONSTANT Nodes = {n1, n2, n3}\n",
        ),
    ];

    for &(name, tla, cfg) in panel {
        compile_for_gpu(name, tla, cfg);
    }
}
