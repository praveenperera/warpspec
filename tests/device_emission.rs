//! Compile real scalar specs for a GPU target through the one compiler pipeline and emit their
//! kernels as MSL, CUDA C++ and PTX, with no GPU present; specs a GPU cannot run as compiled
//! are refused with a typed reason, never emitted with fewer checks

#[path = "support/pipeline.rs"]
mod pipeline;

use pipeline::{CompileError, Fixture};
use warpspec_gen::pipeline::lower::LowerError;
use warpspec_gen::pipeline::{
    CompileRequest, CompileTarget, CompiledPackage, DeclineReason, EffectGrant, ProbePlatform,
};
use warpspec_lir::meta::{CheckCoverage, ChecksRefusal, InitEmission, check_model_checks};
use warpspec_lir::{Dialect, RunnableGpu};

const GPU: CompileRequest = CompileRequest::verdict(CompileTarget::Gpu);

/// The cut ring of `pipeline_e2e`: TLC promotes `PROPERTY P` to an invariant, and the
/// CONSTRAINT discards the successor `x = 2`, on which TLC still checks it
const CUT: &str = "---- MODULE Cut ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
P == [](x < 2)
Keep == x < 2
Live == <>(x = 2)
====
";

const COUNTER: &str = "---- MODULE Counter ----
EXTENDS Naturals
VARIABLE n
Init == n = 0
Next == n < 5 /\\ n' = n + 1
Bound == n <= 5
====
";

fn package(name: &str, tla: &str, cfg: &str, request: CompileRequest) -> CompiledPackage {
    Fixture::load(name, tla, cfg)
        .unwrap()
        .compile(request, Default::default())
        .unwrap_or_else(|e| panic!("{name}: {e}"))
}

fn declined(name: &str, tla: &str, cfg: &str, request: CompileRequest) -> DeclineReason {
    match Fixture::load(name, tla, cfg)
        .unwrap()
        .compile(request, Default::default())
    {
        Err(CompileError::Compile(LowerError::Declined(d))) => d,
        Err(other) => panic!("{name}: expected a decline, got {other}"),
        Ok(_) => panic!("{name}: expected a decline, got a package"),
    }
}

/// The C-family function definitions every verdict kernel needs, under the dialect's prefix
const ENTRIES: [&str; 7] = [
    "m_check_invariant_1(",
    "m_invariants_hold(",
    "m_invariant_failed(",
    "m_build(",
    "m_successors(",
    "m_traced_successors(",
    "m_fingerprint(",
];

/// The search and counterexample kernels of a PTX module
const PTX_KERNELS: [&str; 11] = [
    "ws_seed",
    "ws_expand",
    "ws_tr_eval",
    "ws_tr_count",
    "ws_tr_emit",
    "ws_step",
    "ws_rehash",
    "ws_check",
    "ws_fingerprints",
    "ws_filter",
    "ws_vinsert",
];

fn emitted(pkg: &CompiledPackage, name: &str, dialect: Dialect) -> RunnableGpu {
    let run = pkg.runnable_gpu(dialect).unwrap();
    assert_eq!(run.dialect(), dialect);
    run.require_dialect(dialect).unwrap();
    assert_eq!(run.meta().name, name);
    assert!(
        run.code()
            .starts_with("// emitted from typed model IR by warpspec-lir"),
        "{dialect:?}"
    );
    for entry in ENTRIES {
        assert!(
            run.code().contains(entry),
            "{dialect:?} {name} lacks {entry}"
        );
    }
    // the host tables are the module's own, and keep every check
    assert_eq!(&run.meta().init, &pkg.lir().unwrap().meta.init);
    check_model_checks(run.meta()).unwrap();
    run
}

fn ptx(pkg: &CompiledPackage, sm: u32) -> String {
    let target = warpspec_ptx::Target::new(sm).unwrap();
    let code = warpspec_ptx::emit(&pkg.gpu_module().unwrap(), target).unwrap();
    assert!(code.contains(&format!(".target sm_{}", target.sm())));
    let (major, minor) = target.ptx_version();
    assert!(code.contains(&format!(".version {major}.{minor}")));
    for k in PTX_KERNELS {
        assert!(
            code.contains(&format!(".visible .entry {k}(")),
            "PTX lacks kernel {k}"
        );
    }
    code
}

#[test]
fn a_cut_ring_with_a_promoted_property_emits_every_dialect_with_its_pruned_checks() {
    let pkg = package(
        "Cut",
        CUT,
        "INIT Init\nNEXT Next\nPROPERTY P\nCONSTRAINT Keep\n",
        GPU,
    );
    assert_eq!(pkg.request(), GPU);
    let m = pkg.lir().unwrap();
    assert_eq!(m.meta.words, 1);
    assert_eq!(m.meta.init, [0]);
    assert_eq!(m.meta.init_generated, 1);
    assert_eq!(m.meta.invariant_names, ["P"]);
    assert_eq!(m.meta.tlc_action_ids, [0]);
    assert!(m.meta.checks.verdict().is_ok() && !m.meta.runtime);
    // `(x + 1) % 3` on `x \in 0..2` cannot overflow 64-bit arithmetic and divides by a
    // positive literal, so neither partial operation needs a dead fault site
    assert!(m.meta.sites.is_empty(), "{:?}", m.meta.sites);
    for dialect in [Dialect::Msl, Dialect::Cuda] {
        let run = emitted(&pkg, "Cut", dialect);
        // the successor the CONSTRAINT discards is rebuilt and checked, never dropped
        assert!(run.code().contains("m_pruned("), "{dialect:?}");
        let Some(codes) = run.meta().checks.pruned_codes() else {
            panic!("{dialect:?}: pruned checks {:?}", run.meta().checks)
        };
        assert_eq!(codes.property, warpspec_abi::PRUNED_PROPERTY);
        assert_eq!(codes.truncated, warpspec_abi::PRUNED_TRUNCATED);
        assert!(codes.init.is_empty());
        assert_eq!(
            run.meta().init_emission().unwrap(),
            InitEmission::of(1),
            "{dialect:?}"
        );
    }
    let code = ptx(&pkg, 89);
    assert!(code.contains(".func (.reg .b32 %ret) ws_invariants("));
    assert_ne!(code, ptx(&pkg, 120));
}

#[test]
fn a_composition_beside_an_action_constraint_emits_every_dialect() {
    for (name, tla, cfg) in [
        (
            "AcCdot",
            include_str!("../specs/regress/AcCdot.tla"),
            include_str!("../specs/regress/AcCdot.cfg"),
        ),
        (
            "AcCdotMemo",
            include_str!("../specs/regress/AcCdotMemo.tla"),
            include_str!("../specs/regress/AcCdotMemo.cfg"),
        ),
    ] {
        let pkg = package(name, tla, cfg, GPU);
        for dialect in [Dialect::Msl, Dialect::Cuda] {
            let run = pkg.runnable_gpu(dialect).unwrap();
            assert_eq!(run.meta().name, name);
            check_model_checks(run.meta()).unwrap();
            assert!(run.code().contains("m_successors("), "{dialect:?} {name}");
        }
        ptx(&pkg, 89);
    }
}

#[test]
fn a_scalar_counter_emits_every_dialect_without_pruned_checks() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Bound\nCHECK_DEADLOCK FALSE\n";
    let pkg = package("Counter", COUNTER, cfg, GPU);
    let m = pkg.lir().unwrap();
    assert_eq!((m.meta.words, m.meta.init_generated), (1, 1));
    assert_eq!(m.meta.invariant_names, ["Bound"]);
    assert!(!m.meta.check_deadlock);
    assert_eq!(m.meta.checks, CheckCoverage::UNPRUNED);
    for dialect in [Dialect::Msl, Dialect::Cuda] {
        let run = emitted(&pkg, "Counter", dialect);
        assert!(!run.code().contains("m_pruned("), "{dialect:?}");
        assert_eq!(run.meta().checks, CheckCoverage::UNPRUNED);
    }
    ptx(&pkg, 80);
    // the CPU compile of the same check is the same module, sealed for no GPU
    let cpu = package(
        "Counter",
        COUNTER,
        cfg,
        CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied)),
    );
    assert_eq!(cpu.lir().unwrap().meta.init, m.meta.init);
    assert!(cpu.gpu_module().is_none());
    let err = cpu.runnable_gpu(Dialect::Msl).unwrap_err();
    assert_eq!(err.kind, warpspec_lir::gpu::Kind::UnsupportedConstruct);
    assert!(
        err.reason
            .contains("the package was compiled for a CPU target"),
        "{err}"
    );
}

#[test]
fn a_gpu_target_refuses_what_it_cannot_run_rather_than_dropping_it() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Bound\nCHECK_DEADLOCK FALSE\n";
    // an effect the search reaches
    let printed = COUNTER.replace("n' = n + 1", "n' = n + 1 /\\ PrintT(n)");
    let printed = printed.replace("EXTENDS Naturals", "EXTENDS Naturals, TLC");
    let d = declined("Counter", &printed, cfg, GPU);
    assert!(
        matches!(&d, DeclineReason::UnsupportedEffect { why, .. }
            if why == "a GPU target performs no print, register or random effect"),
        "{d:?}"
    );
    // a liveness property beside an invariant TLC checks on the states the CONSTRAINT prunes,
    // which the liveness pass keeps no graph of
    let live = |constraint| format!("INIT Init\nNEXT Next\nPROPERTY P Live\n{constraint}");
    let d = declined("Cut", CUT, &live("CONSTRAINT Keep\n"), GPU);
    assert_eq!(
        d,
        DeclineReason::DeviceLiveness(ChecksRefusal::PrunedLiveness)
    );
    assert!(package("Cut", CUT, &live(""), GPU).checks_liveness());
    // a value with no packed shape needs the CPU's interned arena
    let mixed = COUNTER
        .replace("n' = n + 1", "n' = IF n = 0 THEN \"a\" ELSE 1")
        .replace("n < 5 /\\ ", "")
        .replace("Bound == n <= 5", "Bound == TRUE");
    let d = declined("Counter", &mixed, cfg, GPU);
    assert!(
        matches!(&d, DeclineReason::InternedHandle { variable: Some((_, name)) } if name == "n"),
        "{d:?}"
    );
    // a probe may leave checks out, so it never yields a kernel a verdict reads
    let probe = package(
        "Cut",
        CUT,
        "INIT Init\nNEXT Next\nPROPERTY P\nCONSTRAINT Keep\n",
        CompileRequest::probe(ProbePlatform::Gpu),
    );
    assert!(probe.lir().is_none() && probe.gpu_module().is_none());
    let err = probe.runnable_gpu(Dialect::Cuda).unwrap_err();
    assert!(
        err.reason.contains("a probe package carries no verdict"),
        "{err}"
    );
}

/// SYMMETRY needs no arena when the state is packed, so every dialect takes it: the least
/// image of each state is read from a table of permuted model values in the module
#[test]
fn a_packed_symmetry_emits_every_dialect() {
    let tla = "---- MODULE Swap ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
CONSTANTS p1, p2, p3, none
P == {p1, p2, p3}
VARIABLES leader, seen, order
Sym == Permutations(P)
Init == leader = none /\\ seen = {} /\\ order = <<>>
Next == \\E p \\in P \\ seen :
          leader' = p /\\ seen' = seen \\cup {p} /\\ order' = Append(order, p)
Inv == Len(order) = Cardinality(seen)
Whole == <<seen, leader, order>>
====
";
    let cfg = "CONSTANTS p1 = p1 p2 = p2 p3 = p3 none = none\n\
               INIT Init\nNEXT Next\nSYMMETRY Sym\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (cfg, view) in [
        (cfg.to_string(), false),
        (format!("{cfg}VIEW Whole\n"), true),
    ] {
        let pkg = package("Swap", tla, &cfg, GPU);
        let meta = &pkg.lir().unwrap().meta;
        assert!(meta.symmetry && !meta.runtime, "view: {view}");
        assert_eq!(meta.view, view);
        for dialect in [Dialect::Msl, Dialect::Cuda] {
            let run = emitted(&pkg, "Swap", dialect);
            assert!(run.meta().symmetry, "{dialect:?}, view: {view}");
        }
        for sm in [80, 89, 120] {
            ptx(&pkg, sm);
        }
    }
}

/// Sets kept as the keys of their members reach both shader languages and PTX: records, sets
/// of records that hold sets, strings startup makes, and a natural number Init puts past the
/// range an open bound starts from
#[test]
fn sparse_sets_lower_to_every_dialect() {
    let made = include_str!("../specs/regress/SparseMemberOrder.tla")
        .replace(
            "EXTENDS Naturals, FiniteSets",
            "EXTENDS Naturals, FiniteSets, Sequences",
        )
        .replace(
            "VARIABLES phase, x, s",
            "ZZ == \"z\" \\o \"z\"\nAA == \"a\" \\o \"a\"\nVARIABLES phase, x, s",
        )
        .replace("\"zz\"", "ZZ")
        .replace("\"aa\"", "AA");
    assert!(made.contains("{<<ZZ, 0>>, <<AA, 0>>}"), "{made}");
    for (name, tla, cfg) in [
        (
            "SparseSet",
            include_str!("../specs/regress/SparseSet.tla"),
            include_str!("../specs/regress/SparseSet.cfg"),
        ),
        (
            "SparseNested",
            include_str!("../specs/regress/SparseNested.tla"),
            include_str!("../specs/regress/SparseNested.cfg"),
        ),
        (
            "SparseMemberOrder",
            &made,
            include_str!("../specs/regress/SparseMemberOrderNoView.cfg"),
        ),
        (
            "SparseInitFit",
            "---- MODULE SparseInitFit ----
EXTENDS Naturals
VARIABLE s
TypeOK == s \\in SUBSET [k : {1, 2}, v : Nat]
Init == s = {[k |-> 1, v |-> 40]}
Next == s' = s
====
",
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
        ),
    ] {
        let pkg = package(name, tla, cfg, GPU);
        for dialect in [Dialect::Msl, Dialect::Cuda] {
            emitted(&pkg, name, dialect);
        }
        ptx(&pkg, 89);
    }
}

/// A step of more branches than a packed count holds reaches every dialect with its invariant,
/// whether the count is known when compiling, only at run time, or past 2^31
#[test]
fn wide_branch_counts_lower_to_every_dialect() {
    let fork = |n: u32, body: &str| {
        (0..3)
            .map(|i| {
                format!(
                    "/\\ \\E a{i} \\in 1..{n} : {}",
                    body.replace('@', &format!("a{i}"))
                )
            })
            .collect::<Vec<_>>()
            .join("\n    ")
    };
    for (name, forks) in [
        ("ForkWide", fork(1024, "TRUE")),
        ("ForkFits", fork(1023, "TRUE")),
        ("ForkRuntime", fork(1024, "@ > x")),
        (
            "ForkNested",
            "/\\ \\A i \\in 1..31 : (TRUE \\/ TRUE)".to_owned(),
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in 0..1\nNext ==\n    {forks}\n    /\\ x' = 1\nInv == x = 0\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
        let pkg = package(name, &tla, cfg, GPU);
        let m = pkg.lir().unwrap();
        assert_eq!((m.meta.words, m.meta.init_generated), (1, 2), "{name}");
        for dialect in [Dialect::Msl, Dialect::Cuda] {
            emitted(&pkg, name, dialect);
        }
        ptx(&pkg, 89);
    }
}
