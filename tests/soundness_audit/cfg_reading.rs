//! How TLC reads the cfg before the search: a constant conjunct of the SPECIFICATION by its
//! value, between the INVARIANTs' values and the PROPERTYs', a cfg value in place of the
//! definition it names, PROPERTIES in the cfg's order, and only names the root module can see
//! (TLC 2026.12.01)

use serde_json::json;

use crate::harness::AUTO_COLD;
use crate::support::{
    Expect, Tlc, assert_every_run, assert_report, check, check_every_run, write_spec,
};

#[test]
fn a_false_constant_conjunct_of_the_specification_is_tlcs_cfg_error() {
    // `CF /\ x = 0 /\ [][..]_x` with `CF == 1 = 2` and a typed invariant, which the compiled
    // model once read as an Init with no state and passed
    assert_every_run(
        "SpecFalseTyped",
        &[],
        &Expect::everywhere(Tlc::Config(
            "The spec is trivially false because CF is false.",
        )),
    );
    // TLC reads the SPECIFICATION before the FALSE PROPERTY's value
    assert_every_run(
        "SpecOrderProp",
        &[],
        &Expect::everywhere(Tlc::Config(
            "The spec is trivially false because FALSE is false.",
        )),
    );
}

#[test]
fn a_cfg_value_outranks_the_definition_it_names() {
    // `CONSTANT Inv = TRUE` over `Inv == x = 1` drops the invariant (TLC: exit 0)
    assert_every_run(
        "CfgValuedDef",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
}

#[test]
fn the_first_failed_property_is_the_cfgs_first() {
    // `PROPERTIES P Q` with `P == []A /\ x = 0` and `Q == []B`, both failing at x = 0
    let init = [json!({ "x": 0 })];
    let want = Expect {
        // the liveness pass checks `x = 0` on its own graph, which --compact does not keep
        compact: Tlc::Stopped("runner"),
        ..Expect::everywhere(Tlc::Violated("A", &init))
    };
    assert_every_run("PropOrderNamed", &[], &want);
}

#[test]
fn the_cfg_never_names_another_modules_local_definition() {
    assert_every_run(
        "LocalCfg",
        &[],
        &Expect::everywhere(Tlc::Config(
            "The invariant Hidden specified in the configuration file\nis not defined in the specification.",
        )),
    );
}

#[test]
fn rl_reward_is_validated_at_startup_and_not_evaluated_in_bfs() {
    let dir = tempfile::tempdir().expect("tempdir");

    // Valid 0-arity _RL_REWARD whose body would raise an error if evaluated during BFS:
    // TLC validates its existence and arity in SpecProcessor.processRLReward and never evaluates
    // it during exhaustive BFS (only in RLSimulationWorker).
    let (spec, cfg) = write_spec(
        dir.path(),
        "RlRewardOk",
        "---- MODULE RlRewardOk ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nReward == 1 \\div 0\n====\n",
        "INIT Init\nNEXT Next\n_RL_REWARD Reward\n",
    );
    for backend in ["interp", "jit", "rustc", AUTO_COLD] {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        assert_report(
            &format!("RlRewardOk on {backend}"),
            code,
            v,
            &Tlc::Passed((2, 3, 2)),
        );
    }

    // Undefined _RL_REWARD operator fails with TLC's config error (exit 151).
    let (spec, cfg) = write_spec(
        dir.path(),
        "RlRewardMissing",
        "---- MODULE RlRewardMissing ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n",
        "INIT Init\nNEXT Next\n_RL_REWARD Missing\n",
    );
    for backend in ["interp", "jit", "rustc", AUTO_COLD] {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        assert_eq!(code, Some(151), "RlRewardMissing on {backend}: {v}");
        assert_eq!(v["exit_code"], 151, "RlRewardMissing on {backend}: {v}");
        assert_eq!(
            v["error"]["kind"], "config",
            "RlRewardMissing on {backend}: {v}"
        );
    }

    // Nonzero-arity _RL_REWARD operator fails with TLC's config error (exit 151).
    let (spec, cfg) = write_spec(
        dir.path(),
        "RlRewardArity",
        "---- MODULE RlRewardArity ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nReward(a) == a\n====\n",
        "INIT Init\nNEXT Next\n_RL_REWARD Reward\n",
    );
    for backend in ["interp", "jit", "rustc", AUTO_COLD] {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        assert_eq!(code, Some(151), "RlRewardArity on {backend}: {v}");
        assert_eq!(v["exit_code"], 151, "RlRewardArity on {backend}: {v}");
        assert_eq!(
            v["error"]["kind"], "config",
            "RlRewardArity on {backend}: {v}"
        );
    }

    // Operator overridden by a cfg constant value (`CONSTANT Reward = TRUE`) fails with TLC's
    // config error (exit 151): `SpecProcessor.processRLReward` requires an OpDefNode.
    let (spec, cfg) = write_spec(
        dir.path(),
        "RlRewardConstOverride",
        "---- MODULE RlRewardConstOverride ----\nVARIABLE x\nReward == TRUE\nInit == x = 0\nNext == x' = x\n====\n",
        "CONSTANT Reward = TRUE\nINIT Init\nNEXT Next\n_RL_REWARD Reward\n",
    );
    for backend in ["interp", "jit", "rustc", AUTO_COLD] {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        assert_eq!(code, Some(151), "RlRewardConstOverride on {backend}: {v}");
        assert_eq!(
            v["exit_code"], 151,
            "RlRewardConstOverride on {backend}: {v}"
        );
        assert_eq!(
            v["error"]["kind"], "config",
            "RlRewardConstOverride on {backend}: {v}"
        );
    }

    // `CONSTANT A = TRUE` combined with `CONSTANT A <- B` binds `A` to operator `B`, which
    // TLC accepts for `_RL_REWARD A` without evaluating `B` during BFS.
    let (spec, cfg) = write_spec(
        dir.path(),
        "RlRewardConstReplacedByOp",
        "---- MODULE RlRewardConstReplacedByOp ----\nEXTENDS Integers\nVARIABLE x\nA == 0\nB == x \\div 0\nInit == x = 0\nNext == x' = 1 - x\n====\n",
        "CONSTANT A = TRUE\nCONSTANT A <- B\nINIT Init\nNEXT Next\n_RL_REWARD A\n",
    );
    for backend in ["interp", "jit", "rustc", AUTO_COLD] {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        assert_report(
            &format!("RlRewardConstReplacedByOp on {backend}"),
            code,
            v,
            &Tlc::Passed((2, 3, 2)),
        );
    }
}

/// `B <-[Inner] MCB` replaces the body of Inner's `B`, which the named instance `I!B` copies,
/// and `Nat <- [Z]Three` replaces the standard `Nat` wherever a module shares the body Z reads,
/// the root's own `Nat` included as it extends Naturals too (TLC 2026.11.28: exit 12 on
/// `x = <<2, 3, 3>>`)
#[test]
fn a_module_scoped_replacement_reaches_every_body_sharing_it() {
    let inner = "EXTENDS FiniteSets\nB == {1, 2, 3}\nCount == Cardinality(B)";
    let z = "LOCAL INSTANCE Naturals\nLOCAL INSTANCE FiniteSets\nSmall == Cardinality((0..5) \\cap Nat)";
    let tla = "---- MODULE M ----\nEXTENDS Naturals, FiniteSets, TLC, Z\nVARIABLE x\nI == INSTANCE Inner\nMCB == {1, 2}\nThree == 0..2\nInit == x = <<I!Count, Small, Cardinality((0..5) \\cap Nat)>>\nNext == UNCHANGED x\nInv == x = <<2, 3, 6>>\n====\n";
    let cfg =
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT B <-[Inner] MCB\nCONSTANT Nat <- [Z]Three\n";
    let init = [json!({ "x": [2, 3, 3] })];
    for (run, code, v) in check_every_run(tla, cfg, &[("Inner", inner), ("Z", z)], &[]) {
        assert_report(
            &format!("scoped replacement on {run:?}"),
            code,
            v,
            &Tlc::Violated("Inv", &init),
        );
    }
}
