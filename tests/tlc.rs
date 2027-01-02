//! `warpspec tlc` end to end: TLC's options, its `-tool` frames and plain messages, and TLC's
//! exit codes, shared with `warpspec check`, on the small models in `tests/specs/tlc`
//!
//! The exit codes in `CASES` are TLC's (2026.12.01, rev faafd17). With TLC's jar at hand
//! (`TLA2TOOLS_JAR`, or `tools/tla2tools.jar`) and `java` on the PATH,
//! `the_codes_are_tlcs` runs TLC on every case and checks them; TLC is a dev-time oracle only

#[path = "support/harness.rs"]
mod harness;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;

use harness::{cache_dir, json, repo, stdout};

const DIR: &str = "tests/specs/tlc";

/// One check: TLC's options and spec, run in the repository, and the exit code TLC gives
struct Case {
    args: &'static [&'static str],
    exit: i32,
}

const fn case(args: &'static [&'static str], exit: i32) -> Case {
    Case { args, exit }
}

/// Each `-config` names a file beside the spec, which TLC finds there when the working
/// directory holds no such file
const CASES: &[Case] = &[
    case(&["tests/specs/tlc/Counter"], 0),
    // TLC scans a set enumeration it cannot sort as written: it meets 1 before "a" here, and
    // stops on the member before the one it seeks in the next three
    case(&["tests/specs/tlc/MixedMember"], 0),
    case(&["tests/specs/tlc/MixedStartup"], 10),
    case(
        &["-config", "M.cfg", "tests/specs/tlc/cases/mixed_state/M"],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/typed_model_order/M",
        ],
        75,
    ),
    case(
        &["-config", "CounterAssume.cfg", "tests/specs/tlc/Counter"],
        10,
    ),
    case(
        &["-config", "CounterDeadlock.cfg", "tests/specs/tlc/Counter"],
        11,
    ),
    case(
        &[
            "-deadlock",
            "-config",
            "CounterDeadlock.cfg",
            "tests/specs/tlc/Counter",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "CounterInvariant.cfg",
            "tests/specs/tlc/Counter.tla",
        ],
        12,
    ),
    case(
        &[
            "-dfid",
            "4",
            "-config",
            "CounterInvariant.cfg",
            "tests/specs/tlc/Counter",
        ],
        12,
    ),
    case(
        &[
            "-simulate",
            "num=5",
            "-depth",
            "5",
            "-seed",
            "1",
            "-config",
            "CounterInvariant.cfg",
            "tests/specs/tlc/Counter",
        ],
        12,
    ),
    case(
        &[
            "-simulate",
            "num=5",
            "-depth",
            "5",
            "-seed",
            "1",
            "tests/specs/tlc/Counter",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "CounterBoxProperty.cfg",
            "tests/specs/tlc/Counter",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "CounterInitProperty.cfg",
            "tests/specs/tlc/Counter",
        ],
        13,
    ),
    case(
        &[
            "-config",
            "CounterActionProperty.cfg",
            "tests/specs/tlc/Counter",
        ],
        13,
    ),
    case(
        &["-config", "CounterLiveness.cfg", "tests/specs/tlc/Counter"],
        13,
    ),
    case(
        &["-config", "CounterNextError.cfg", "tests/specs/tlc/Counter"],
        75,
    ),
    case(
        &[
            "-config",
            "CounterInvariantError.cfg",
            "tests/specs/tlc/Counter",
        ],
        76,
    ),
    case(&["tests/specs/tlc/ParseError"], 150),
    case(&["tests/specs/tlc/SemanticError"], 150),
    // TLC reads the cfg first, so a missing spec with no cfg beside it is a cfg error
    case(&["-config", "Counter.cfg", "tests/specs/tlc/Missing"], 150),
    case(&["tests/specs/tlc/Missing"], 151),
    case(
        &["-config", "CounterUndefined.cfg", "tests/specs/tlc/Counter"],
        151,
    ),
    case(
        &["-config", "CounterNoValue.cfg", "tests/specs/tlc/Counter"],
        151,
    ),
    case(
        &["-config", "CounterMalformed.cfg", "tests/specs/tlc/Counter"],
        151,
    ),
    case(&["-config", "Nowhere.cfg", "tests/specs/tlc/Counter"], 151),
    case(&["tests/specs/tlc/Table"], 0),
    case(&["-config", "TableArity.cfg", "tests/specs/tlc/Table"], 151),
    case(
        &["-config", "TableReplaced.cfg", "tests/specs/tlc/Table"],
        0,
    ),
    case(&["tests/specs/tlc/AssertAssume"], 10),
    case(
        &["-config", "CounterSpecInit.cfg", "tests/specs/tlc/Counter"],
        151,
    ),
    case(
        &[
            "-config",
            "CounterReplaceTypo.cfg",
            "tests/specs/tlc/Counter",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "CounterReplaceVar.cfg",
            "tests/specs/tlc/Counter",
        ],
        151,
    ),
    // a malformed cfg is reported before a spec that fails to parse or is missing
    case(
        &[
            "-config",
            "CounterMalformed.cfg",
            "tests/specs/tlc/ParseError",
        ],
        151,
    ),
    case(
        &["-config", "CounterMalformed.cfg", "tests/specs/tlc/Missing"],
        151,
    ),
    // the cfg's own errors come before a false ASSUME
    case(
        &[
            "-config",
            "CounterSpecInitAssume.cfg",
            "tests/specs/tlc/Counter",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "CounterUndefinedAssume.cfg",
            "tests/specs/tlc/Counter",
        ],
        151,
    ),
    // and a spec that fails to parse comes before a POSTCONDITION it does not define
    case(
        &[
            "-config",
            "ParsePostcondition.cfg",
            "tests/specs/tlc/ParseError",
        ],
        150,
    ),
    case(&["tests/specs/tlc/SortSeqVariable"], 151),
    // a false Assert exits 14 wherever TLC evaluates it: in a [][A]_v conjunct on a step the
    // CONSTRAINT prunes and before an Append past the sequence's capacity (in a CONSTRAINT or
    // ACTION_CONSTRAINT, see `a_false_assert_in_a_constraint_traces_the_successor`)
    case(&["tests/specs/tlc/PrunedAssert"], 14),
    case(&["tests/specs/tlc/CutOrder"], 14),
    // and in a quantifier over a set held as interned handles
    case(&["tests/specs/tlc/InternAssert"], 14),
    // an Assert that reads a register its own action wrote fails in the trace's replay too
    case(&["tests/specs/tlc/RegisterFaultOrder"], 14),
    // an Assert guarding a tail call over a runtime value, in an invariant
    case(&["tests/specs/tlc/RecTailAssertSmall"], 76),
    // an initial state Init finds before a branch that raises is checked first
    case(&["tests/specs/tlc/InitFaultOrder"], 12),
    case(&["tests/specs/tlc/InitFaultPasses"], 75),
    // and one the CONSTRAINT prunes still counts as found before it
    case(&["tests/specs/tlc/InitPruned"], 12),
    // -dfid computes all of Init before it searches, so the error stops it first
    case(&["-dfid", "3", "tests/specs/tlc/InitFaultOrder"], 75),
    // in a recursive operator's loop, the Assert TLC evaluates before a division by zero is
    // the error it reports
    case(&["tests/specs/tlc/RecFaultOrder"], 14),
    // a step's error replays from the registers its expansion started with
    case(&["tests/specs/tlc/RegisterSimulation"], 14),
    case(&["tests/specs/tlc/SimRegisterPrefix"], 14),
    // an initial state that fails a PROPERTY's initial predicate before Init's error
    case(&["tests/specs/tlc/InitPropertyFault"], 13),
    // a temporal atom that fails on an initial state sends TLC through Init again to find
    // the expression that failed, and Init's own error stops that replay
    case(&["tests/specs/tlc/InitTemporalFault"], 75),
    case(&["tests/specs/tlc/AssumeNotBoolean"], 10),
    // every element of SUBSET (1..3) is a set, which TLC stops testing against 1..4
    case(
        &[
            "-config",
            "IntervalClash.cfg",
            "tests/specs/tlc/IntervalClash",
        ],
        75,
    ),
    // a cfg replaces the definitions of operator symbols, `++`, `\\ominus` and `^+`
    case(
        &["-config", "CfgSymbols.cfg", "tests/specs/tlc/CfgSymbols"],
        0,
    ),
    case(
        &[
            "-config",
            "CfgSymbolsKept.cfg",
            "tests/specs/tlc/CfgSymbols",
        ],
        12,
    ),
    // TLC looks a symbol up as written, and SANY names `(-)` `\\ominus`
    case(
        &[
            "-config",
            "CfgSymbolsSynonym.cfg",
            "tests/specs/tlc/CfgSymbols",
        ],
        151,
    ),
    // TLC checks the INVARIANTs' levels before any other name of the cfg
    case(
        &[
            "-config",
            "InvalidInvariant.cfg",
            "tests/specs/tlc/InvalidInvariant",
        ],
        76,
    ),
    case(
        &[
            "-config",
            "InvalidInvariantTemporal.cfg",
            "tests/specs/tlc/InvalidInvariant",
        ],
        76,
    ),
    // PROPERTYs TLC simplifies to TRUE, unless another temporal conjunct is left
    case(
        &["-config", "Tautology.cfg", "tests/specs/tlc/Tautology"],
        77,
    ),
    case(
        &[
            "-config",
            "TautologyEither.cfg",
            "tests/specs/tlc/Tautology",
        ],
        77,
    ),
    case(
        &["-config", "TautologyEmpty.cfg", "tests/specs/tlc/Tautology"],
        77,
    ),
    case(
        &["-config", "TautologyNot.cfg", "tests/specs/tlc/Tautology"],
        0,
    ),
    case(
        &["-config", "TautologyMixed.cfg", "tests/specs/tlc/Tautology"],
        0,
    ),
    // TLCGet of a search counter is undefined before TLC's checker exists, its level is not
    case(
        &[
            "-config",
            "TLCGetUndefined.cfg",
            "tests/specs/tlc/TLCGetUndefined",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "TLCGetUndefinedLevel.cfg",
            "tests/specs/tlc/TLCGetUndefined",
        ],
        0,
    ),
    // a successor holding a set TLC cannot list to fingerprint it
    case(
        &[
            "-config",
            "SubsetFingerprint.cfg",
            "tests/specs/tlc/SubsetFingerprint",
        ],
        75,
    ),
    // a state predicate is one atom of TLC's tableau, whatever it would short-circuit to
    case(
        &["-config", "TautologyState.cfg", "tests/specs/tlc/Tautology"],
        0,
    ),
    // an IF whose guard is constant is its chosen branch
    case(
        &["-config", "TautologyIf.cfg", "tests/specs/tlc/Tautology"],
        77,
    ),
    // a \A over no values, however deep TLC unrolls the PROPERTY to find it
    case(
        &[
            "-config",
            "TautologyNested.cfg",
            "tests/specs/tlc/Tautology",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "TautologyEmptyConjunct.cfg",
            "tests/specs/tlc/Tautology",
        ],
        77,
    ),
    // a symbol replaced by a symbol, and in its module's scope
    case(
        &["-config", "CfgSymbolsRhs.cfg", "tests/specs/tlc/CfgSymbols"],
        0,
    ),
    case(
        &[
            "-config",
            "CfgSymbolsScoped.cfg",
            "tests/specs/tlc/CfgSymbols",
        ],
        0,
    ),
    // a standard module's operator replaced wherever the spec applies it
    case(
        &[
            "-config",
            "StandardOverride.cfg",
            "tests/specs/tlc/StandardOverride",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "StandardOverrideStartup.cfg",
            "tests/specs/tlc/StandardOverride",
        ],
        151,
    ),
    // TLC fingerprints neither a successor the constraints prune nor, under a VIEW, the state
    case(
        &[
            "-config",
            "PrunedFingerprint.cfg",
            "tests/specs/tlc/PrunedFingerprint",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "PrunedFingerprintAction.cfg",
            "tests/specs/tlc/PrunedFingerprint",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "PrunedFingerprintView.cfg",
            "tests/specs/tlc/PrunedFingerprint",
        ],
        0,
    ),
    // an empty factor empties a set of functions, records or tuples, whatever the others hold
    case(
        &[
            "-config",
            "EmptyFactors.cfg",
            "tests/specs/tlc/EmptyFactors",
        ],
        0,
    ),
    // a spec's own TLCGet is no Java operator, so the substitution is constant level
    case(
        &[
            "-config",
            "ShadowTLCGet.cfg",
            "tests/specs/tlc/ShadowTLCGet",
        ],
        0,
    ),
    // the cfg's replacement of a standard operator reaches ASSUMEs and every module, and
    // a symbol is named as SANY spells it, with the arity the spec gives it
    case(
        &[
            "-config",
            "StandardAssume.cfg",
            "tests/specs/tlc/StandardAssume",
        ],
        10,
    ),
    case(
        &[
            "-config",
            "StandardOverrideScoped.cfg",
            "tests/specs/tlc/StandardOverride",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "StandardOverrideSynonym.cfg",
            "tests/specs/tlc/StandardOverride",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "StandardOverrideArity.cfg",
            "tests/specs/tlc/StandardOverride",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "CfgSymbolsScopedArity.cfg",
            "tests/specs/tlc/CfgSymbols",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "CfgSymbolsUndefined.cfg",
            "tests/specs/tlc/CfgSymbols",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "CfgSymbolsStandardRhs.cfg",
            "tests/specs/tlc/CfgSymbols",
        ],
        0,
    ),
    // TLC checks the value the cfg gives an invariant: TRUE drops it, anything else stops
    case(
        &[
            "-config",
            "InvariantValue.cfg",
            "tests/specs/tlc/InvariantValue",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "InvariantValueFalse.cfg",
            "tests/specs/tlc/InvariantValue",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "InvariantValueArity.cfg",
            "tests/specs/tlc/InvariantValue",
        ],
        151,
    ),
    // TLC computes an IF's guard on no state, which short-circuits past the state atom
    case(
        &["-config", "TautologyGuard.cfg", "tests/specs/tlc/Tautology"],
        77,
    ),
    // a LET's own TLCGet is no Java operator either
    case(
        &[
            "-config",
            "ShadowTLCGetLet.cfg",
            "tests/specs/tlc/ShadowTLCGetLet",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "TLCGetUndefinedSpec.cfg",
            "tests/specs/tlc/TLCGetUndefined",
        ],
        151,
    ),
    // TLC builds the PROPERTYs' tableau before it checks the ASSUMEs, evaluating each constant
    // part, inside `<>` and an IF's guard too, and stops on one that fails or is no Boolean
    case(
        &[
            "-config",
            "TautologyFailing.cfg",
            "tests/specs/tlc/Tautology",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "TautologyNotBool.cfg",
            "tests/specs/tlc/Tautology",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "TautologyIfError.cfg",
            "tests/specs/tlc/Tautology",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "TautologyAssume.cfg",
            "tests/specs/tlc/TautologyAssume",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "TautologyAssumeEither.cfg",
            "tests/specs/tlc/TautologyAssume",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "TautologyAssumeFailing.cfg",
            "tests/specs/tlc/TautologyAssume",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "TautologyAssumeChecked.cfg",
            "tests/specs/tlc/TautologyAssume",
        ],
        10,
    ),
    // review repros, one directory each: a cfg value replaces its definition everywhere, the
    // cfg's substitutions are checked against each module's scope as written, and membership
    // stops where TLC's comparison of the members does
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/cfg_param_false_pass/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/cfg_temporal_false_pass/M",
        ],
        13,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/constant_override_false_ref/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/constant_override_local_name/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/mixed_assume_nested/M",
        ],
        10,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/mixed_interval_runtime/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/nested_element_clash/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/operator_constant_arity/M",
        ],
        151,
    ),
    case(
        &["-config", "M.cfg", "tests/specs/tlc/cases/property_arity/M"],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/runtime_subset_kind/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scalar_constant_arity/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_both_standard/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_instance_lhs/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_missing_standard/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_other_standard/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_precedence_standard/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_standard_rhs/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_symbol_undefined_rhs/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_symbol_wrong_module/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_undefined_rhs_unused/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_unrelated_known_lhs/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_unrelated_known_rhs/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_variable_rhs/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/standard_named_lhs_arity/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/standard_named_rhs_arity/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/standard_rhs_chain/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/sub_eval_bad_key/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/subset_nested_kind/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/subset_right_product/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/tautology_cfg_value_checked/M",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/tautology_cfg_value_temporal/M",
        ],
        13,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/tautology_config_empty/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/tautology_constant_error/M",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/tautology_false_assume/M",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/tautology_if_error_cond/M",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/tautology_if_unreachable_form/M",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/tautology_non_bool/M",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/tautology_unreachable_error/M",
        ],
        255,
    ),
    case(
        &["-config", "M.cfg", "tests/specs/tlc/cases/view_infinite/M"],
        151,
    ),
    // a cfg value reaches only what the root module sees, a symbol takes one spelling on
    // both sides, a standard operator on the right is called wherever the name it replaces
    // is, levels and startup checks follow TLC's order once the cfg is applied, and a
    // membership TLC stops on in every order stops
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/cfg_value_foreign_local/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/cfg_value_foreign_local_action/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/symbol_user_synonym_lhs/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/symbol_user_synonym_scoped/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/standard_named_rhs_call/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/standard_named_rhs_argument/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/standard_named_rhs_argument_holds/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/level_after_cfg_value/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/level_scoped_value/M",
        ],
        76,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/typed_model_listed/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/runtime_set_kind_clash/M",
        ],
        76,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/order_invariant_before_tableau/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/order_substitution_before_tableau/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/order_property_before_assume/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_symbol_inherited/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_symbol_inherited_assume/M",
        ],
        10,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_inherited_assume_holds/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_local_instance_hidden/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_constant_lhs/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_standard_instance_copy/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/standard_scope_arity/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/cfg_value_standard/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/member_java_set_nested/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/product_runtime_subset_empty/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/product_untyped_model/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/any_listed_untyped/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/order_value_second_invariant/M",
        ],
        76,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/level_unreferenced_let/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/temporal_quant_domain_error/M",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/temporal_if_subscript/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/tautology_let_unused_state/M",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/temporal_let_used_state/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/subset_lone_left_empty/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/subset_lone_left_compared/M",
        ],
        76,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/cfg_value_local_param_used/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/cfg_value_local_same/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scope_separate_rhs/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/temporal_fairness_subscript/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/temporal_exists/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/temporal_lazy_quant_guard/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/temporal_action_subscript/M",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/subset_runtime_short/M",
        ],
        76,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/subset_runtime_short2/M",
        ],
        0,
    ),
    case(
        &["-config", "M.cfg", "tests/specs/tlc/cases/init_override/M"],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/temporal_if_only_branch/M",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/temporal_angle_plain/M",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/any_listed_hit_untyped/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/any_listed_hit_typed/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scoped_copy_nested_trace/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/two_scoped_standard_symbol_trace/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/same_name_other_scope_zero_init/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/same_name_other_scope_value/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/constant_empty_universal_property/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/subset_constant_first_clash/M",
        ],
        0,
    ),
    // -simulate checks an action property on each step, and a temporal one over each
    // behavior, its states stuttering
    case(
        &[
            "-simulate",
            "num=5",
            "-depth",
            "5",
            "-seed",
            "1",
            "-config",
            "CounterActionProperty.cfg",
            "tests/specs/tlc/Counter",
        ],
        13,
    ),
    case(
        &[
            "-simulate",
            "num=5",
            "-depth",
            "5",
            "-seed",
            "1",
            "-config",
            "CounterLiveness.cfg",
            "tests/specs/tlc/Counter",
        ],
        13,
    ),
    case(
        &[
            "-simulate",
            "num=20",
            "-depth",
            "10",
            "-seed",
            "1",
            "-config",
            "LiveCounterSingle.cfg",
            "tests/specs/tlc/LiveCounter",
        ],
        0,
    ),
    case(&["tests/specs/tlc/LiveCounter"], 0),
    // a successor the CONSTRAINT prunes fails the action property before the state is called
    // deadlocked
    case(
        &[
            "-simulate",
            "num=3",
            "-depth",
            "5",
            "-seed",
            "1",
            "tests/specs/tlc/DeadPruned",
        ],
        13,
    ),
    case(
        &[
            "-simulate",
            "num=2",
            "-depth",
            "6",
            "-seed",
            "1",
            "tests/specs/tlc/PostLasso",
        ],
        13,
    ),
    case(
        &[
            "-simulate",
            "num=2",
            "-depth",
            "6",
            "-seed",
            "1",
            "-config",
            "PostLassoUnfair.cfg",
            "tests/specs/tlc/PostLasso",
        ],
        13,
    ),
    // POSTCONDITION: TLC's exit 10 for one FALSE or failing to evaluate, and the violation's
    // code after a violation
    case(&["tests/specs/tlc/Post"], 0),
    case(&["-config", "PostFalse.cfg", "tests/specs/tlc/Post"], 10),
    case(&["-config", "PostFailed.cfg", "tests/specs/tlc/Post"], 10),
    case(&["-config", "PostViolated.cfg", "tests/specs/tlc/Post"], 12),
    case(
        &[
            "-simulate",
            "num=3",
            "-depth",
            "5",
            "-seed",
            "1",
            "tests/specs/tlc/Post",
        ],
        10,
    ),
    // _POSSIBLE: exit 10 for a predicate never witnessed when the search found nothing else,
    // the violation's code after one, and TLC's cfg and SANY codes for a name it cannot track
    case(
        &[
            "-config",
            "PossibleWitnessed.cfg",
            "tests/specs/tlc/Possible",
        ],
        0,
    ),
    case(
        &["-config", "PossibleState.cfg", "tests/specs/tlc/Possible"],
        10,
    ),
    case(
        &["-config", "PossibleMixed.cfg", "tests/specs/tlc/Possible"],
        10,
    ),
    case(
        &["-config", "PossibleNoSteps.cfg", "tests/specs/tlc/Possible"],
        11,
    ),
    case(
        &[
            "-deadlock",
            "-config",
            "PossibleNoSteps.cfg",
            "tests/specs/tlc/Possible",
        ],
        10,
    ),
    case(
        &[
            "-config",
            "PossibleConstraint.cfg",
            "tests/specs/tlc/Possible",
        ],
        10,
    ),
    case(
        &[
            "-config",
            "PossibleActionConstraint.cfg",
            "tests/specs/tlc/Possible",
        ],
        10,
    ),
    case(
        &[
            "-config",
            "PossibleViolated.cfg",
            "tests/specs/tlc/Possible",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "PossibleUndefined.cfg",
            "tests/specs/tlc/Possible",
        ],
        151,
    ),
    case(
        &["-config", "PossibleArgs.cfg", "tests/specs/tlc/Possible"],
        151,
    ),
    case(
        &[
            "-config",
            "PossibleTemporal.cfg",
            "tests/specs/tlc/Possible",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "PossibleDuplicate.cfg",
            "tests/specs/tlc/Possible",
        ],
        150,
    ),
    // TLC replaces a constant definition by its value at startup and rejects a value, but a
    // `<-` binds the name to the definition, and the module TLC generates for the predicates
    // does not see the root module's LOCAL definitions
    case(
        &[
            "-config",
            "PossibleConstant.cfg",
            "tests/specs/tlc/Possible",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "PossibleAssigned.cfg",
            "tests/specs/tlc/Possible",
        ],
        151,
    ),
    case(
        &["-config", "PossibleAliased.cfg", "tests/specs/tlc/Possible"],
        0,
    ),
    case(
        &["-config", "PossibleLocal.cfg", "tests/specs/tlc/Possible"],
        150,
    ),
    // a CONSTRAINT that keeps none of Init's states leaves the depth at 1, as TLC's
    // TLCGet("diameter") in the POSTCONDITION says (issue #35)
    case(&["tests/specs/tlc/AllPruned"], 0),
    // the evaluation errors TLC gives codes apart: a false Assert in Next or in a [][A]_v
    // conjunct exits 14, an error computing an initial state 75, any other error in a [][A]_v
    // conjunct 255
    case(
        &["-config", "ErrorsNextAssert.cfg", "tests/specs/tlc/Errors"],
        14,
    ),
    case(
        &["-config", "ErrorsInitAssert.cfg", "tests/specs/tlc/Errors"],
        75,
    ),
    case(
        &["-config", "ErrorsInitDiv.cfg", "tests/specs/tlc/Errors"],
        75,
    ),
    case(
        &[
            "-config",
            "ErrorsActionAssert.cfg",
            "tests/specs/tlc/Errors",
        ],
        14,
    ),
    case(
        &["-config", "ErrorsActionDiv.cfg", "tests/specs/tlc/Errors"],
        255,
    ),
    case(&["tests/specs/tlc/BeforeInitInv"], 75),
    case(&["tests/specs/tlc/MultiStop"], 12),
    // an unscoped value beats a module-scoped override of one declaration
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/cfg_value_shadows_scoped/M",
        ],
        12,
    ),
    // the override scoped to the module reading the other wins, in either cfg order
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/scoped_order_reader_wins/M",
        ],
        0,
    ),
    // an INVARIANT substituted by a constant equal to FALSE
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/invariant_substituted_constant/M",
        ],
        151,
    ),
    // a constant INVARIANT equal to 2
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/invariant_constant_nonbool/M",
        ],
        151,
    ),
    // a constant PROPERTY equal to 2
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/property_constant_nonbool/M",
        ],
        151,
    ),
    // an INIT the cfg gives a value
    case(
        &["-config", "M.cfg", "tests/specs/tlc/cases/init_value/M"],
        151,
    ),
    // a NEXT the cfg gives a value
    case(
        &["-config", "M.cfg", "tests/specs/tlc/cases/next_value/M"],
        151,
    ),
    // an INIT that takes an argument
    case(
        &["-config", "M.cfg", "tests/specs/tlc/cases/init_parameter/M"],
        151,
    ),
    // a NEXT that takes an argument, refused before the PROPERTY
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/next_parameter_before_property/M",
        ],
        151,
    ),
    // TLC sorts the left side of \\subseteq first
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/subseteq_sort_tuples/M",
        ],
        75,
    ),
    // TLC sorts a left side built on the state first
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/subseteq_sort_runtime/M",
        ],
        75,
    ),
    // two differently typed model values on the left side
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/subseteq_sort_typed/M",
        ],
        75,
    ),
    // cfg-named invariants keep their written bodies past module-scoped overrides
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/cfg_name_written_body/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/cfg_name_scoped_level/M",
        ],
        75,
    ),
    // a union through an operator call stays lazy
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/lazy_union_alias/M",
        ],
        0,
    ),
    // an intersection keeps its empty function's listed domain
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/empty_form_sets_cap/M",
        ],
        0,
    ),
    // with no temporal PROPERTY, TLC builds no tableau and never evaluates the
    // SPECIFICATION's temporal conjunct
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/spec_temporal_without_property/M",
        ],
        0,
    ),
];

/// TLC prints once while building the tableau, then reports a tautology for P alone
/// or checks Q successfully. WarpSpec refuses both before evaluating PrintT
const TABLEAU_PRINT_CASES: &[Case] = &[
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/tautology_print/M",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "tests/specs/tlc/cases/tableau_print_checked/M",
        ],
        0,
    ),
];

/// Cases under `-continue`, where TLC searches past a violated invariant only, so its exit
/// code leaves such violations out; `warpspec check --continue` exits with its first failure's
/// code instead, so only `warpspec tlc` runs these
const CONTINUE_CASES: &[Case] = &[
    case(
        &[
            "-continue",
            "-config",
            "ErrorsContinue.cfg",
            "tests/specs/tlc/Errors",
        ],
        0,
    ),
    case(
        &[
            "-continue",
            "-config",
            "ErrorsContinueDeadlock.cfg",
            "tests/specs/tlc/Errors",
        ],
        11,
    ),
    case(
        &[
            "-continue",
            "-config",
            "ErrorsContinueAssert.cfg",
            "tests/specs/tlc/Errors",
        ],
        14,
    ),
    // the deadlock TLC expands first stops it before the Assert at the same depth
    case(&["-continue", "tests/specs/tlc/StopOrder"], 11),
    // at one level, the Assert TLC meets expanding the first state stops it before the error
    // evaluating the invariant on a successor of the second
    case(&["-continue", "tests/specs/tlc/ContinueKinds"], 14),
    // the initial states before a branch of Init that raises are checked, and their
    // violations reported, before TLC stops on the error
    case(&["-continue", "tests/specs/tlc/InitFaultOrder"], 75),
    case(&["-continue", "tests/specs/tlc/InitPruned"], 75),
    // from one state, the Assert Next raises first stops TLC before a later successor breaks
    // the invariant or fails to evaluate it, and a successor queued before it still counts
    case(&["-continue", "tests/specs/tlc/LaterFalse"], 14),
    case(&["-continue", "tests/specs/tlc/LaterFatal"], 14),
    case(&["-continue", "tests/specs/tlc/TraceAfterFatal"], 14),
];

/// `[]Q` with Q a `[]` formula, which TLC checks through its tableau as it expands each state,
/// so a deadlock or an error there comes first, and warpspec refuses
const TABLEAU_CASES: &[Case] = &[
    case(
        &[
            "-config",
            "CounterBoxBoxProperty.cfg",
            "tests/specs/tlc/Counter",
        ],
        12,
    ),
    // []Q, with Q == []P, through Q's name
    case(
        &["-config", "CounterBoxName.cfg", "tests/specs/tlc/Counter"],
        12,
    ),
    // []Q, with Q == []P and P replaced in the cfg
    case(
        &[
            "-config",
            "CounterBoxReplaced.cfg",
            "tests/specs/tlc/Counter",
        ],
        12,
    ),
];

/// `warpspec tlc` with TLC's command line `args`, on the CPU, sharing the tests' cache
fn tlc(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .env("WARPSPEC_TIER0", "off")
        .arg("tlc")
        .args(args)
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_NO_GPU", "1")
        .current_dir(repo())
        .output()
        .expect("run warpspec tlc")
}

/// `warpspec check --cpu --json` on what the TLC command line `args` checks, on the compiled
/// pipeline
fn check(args: &[&str]) -> Output {
    check_command(args, Tier0::Off)
        .output()
        .expect("run warpspec check")
}

/// Whether a check may run tier 0
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Tier0 {
    /// The compiled pipeline alone
    Off,
    /// The default backend on a cold check, which gives tier 0's verdict wherever tier 0
    /// checks the spec
    Cold,
}

/// Translate a TLC invocation without changing the integer policy of ordinary checks
fn check_command(args: &[&str], tier0: Tier0) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.arg("check");
    match tier0 {
        Tier0::Off => {
            cmd.env("WARPSPEC_TIER0", "off");
        }
        Tier0::Cold => {
            cmd.env_remove("WARPSPEC_TIER0").arg("--no-cache");
        }
    }
    let mut args = args.iter();
    let mut spec_and_cfg: (Option<String>, Option<String>) = (None, None);
    while let Some(&a) = args.next() {
        match a {
            "-config" => spec_and_cfg.1 = args.next().map(|c| c.to_string()),
            "-deadlock" => {
                cmd.arg("--no-deadlock");
            }
            "-dfid" | "-depth" | "-seed" => {
                cmd.arg(format!("-{a}")).arg(args.next().expect("a value"));
            }
            "-simulate" => {
                let num = args.next().expect("num=N");
                cmd.arg("--simulate")
                    .arg("--num-traces")
                    .arg(num.trim_start_matches("num="));
            }
            spec => {
                let spec = spec.strip_suffix(".tla").unwrap_or(spec);
                spec_and_cfg.0 = Some(format!("{spec}.tla"));
            }
        }
    }
    let (spec, cfg) = spec_and_cfg;
    let spec = spec.expect("a spec");
    // TLC finds the cfg beside the spec
    let beside = Path::new(&spec).parent().map(Path::to_path_buf);
    cmd.arg(&spec);
    if let Some(cfg) = cfg {
        cmd.arg(beside.unwrap_or_default().join(cfg));
    }
    cmd.args(["--cpu", "--json", "--cache-dir"])
        .arg(cache_dir())
        .env_remove("WARPSPEC_CACHE_DIR")
        .current_dir(repo());
    cmd
}

/// Use TLC's integer limits when checking TLC's exit codes
fn check_with(args: &[&str], tier0: Tier0) -> Output {
    check_command(args, tier0)
        .arg("--tlc-ints")
        .output()
        .expect("run warpspec check")
}

/// `warpspec tlc -maxSetSize` takes TLC's positive Java `int` and, as TLC 2026.11.28 does,
/// exits 1 before checking on 0, a negative count, a count past `2147483647` or no integer
#[test]
fn tlc_max_set_size_takes_a_positive_int() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spec = dir.path().join("SetBound.tla");
    std::fs::write(
        &spec,
        "---- MODULE SetBound ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n",
    )
    .expect("write the spec");
    std::fs::write(dir.path().join("SetBound.cfg"), "INIT Init\nNEXT Next\n")
        .expect("write the cfg");
    let spec = spec.to_str().expect("a UTF-8 path");
    for (n, exit) in [
        ("0", 1),
        ("-1", 1),
        ("2147483648", 1),
        ("abc", 1),
        ("2147483647", 0),
        ("10", 0),
    ] {
        let out = tlc(&["-maxSetSize", n, spec]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(exit), "-maxSetSize {n}: {text}");
        // a rejected count stops before the check reports anything
        assert_eq!(
            text.contains("2 states generated, 1 distinct states found"),
            exit == 0,
            "-maxSetSize {n}: {text}"
        );
    }
}

#[test]
fn tlc_continue_exits_as_tlc_does() {
    for c in CONTINUE_CASES {
        let out = tlc(c.args);
        assert_eq!(
            out.status.code(),
            Some(c.exit),
            "warpspec tlc {:?}: {}\n{}",
            c.args,
            stdout(&out),
            String::from_utf8_lossy(&out.stderr)
        );
    }

    // TLC reports only the deadlock it stops at, not the Assert past it
    let text = stdout(&tlc(&["-continue", "tests/specs/tlc/StopOrder"]));
    assert_eq!(
        text.matches("Error: Deadlock reached.").count(),
        1,
        "{text}"
    );
    assert!(!text.contains("Assert"), "{text}");
}

/// A false Assert in a CONSTRAINT or ACTION_CONSTRAINT on a successor exits 14 with that
/// successor in the trace, as TLC traces it, on tier 0 and on the compiled tier alone
#[test]
fn a_false_assert_in_a_constraint_traces_the_successor() {
    const DIR: &str = "tests/specs/tlc";
    // (spec, cfg, TLC's trace of x)
    let cases: &[(&str, &str, &[&str])] = &[
        ("RuntimeAssert", "RuntimeAssert", &["0", "1"]),
        (
            "ConstraintAssert",
            "ConstraintAssertState",
            &["0", "1", "2"],
        ),
        ("ConstraintAssert", "ConstraintAssertStep", &["0", "1", "2"]),
    ];
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(args)
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .env("WARPSPEC_NO_GPU", "1")
            .env_remove("WARPSPEC_TIER0")
            .current_dir(repo())
            .output()
            .expect("run warpspec")
    };
    for &(spec, cfg, trace) in cases {
        let (s, c) = (format!("{DIR}/{spec}"), format!("{cfg}.cfg"));
        let out = run(&["tlc", "-config", &c, &s]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(14), "{cfg}: {text}");
        let last = trace.last().expect("a state");
        assert!(
            text.contains(&format!(
                "State {}: <Next line 7, col 9 to line 7, col 27 of module {spec}>\nx = {last}",
                trace.len()
            )),
            "{cfg}: {text}"
        );

        let (s, c) = (format!("{s}.tla"), format!("{DIR}/{c}"));
        let out = run(&["check", &s, &c, "--cpu", "--no-cache", "--json"]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(14), "{cfg}: {v}");
        let xs: Vec<&str> = v["trace"]
            .as_array()
            .expect("a trace")
            .iter()
            .map(|t| t["tla"]["x"].as_str().expect("x"))
            .collect();
        assert_eq!(xs, trace, "{cfg}: {v}");

        // the compiled tier alone traces the successor too
        let c = format!("{cfg}.cfg");
        let out = check(&["-config", &c, &format!("{DIR}/{spec}")]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(14), "{cfg}: {v}");
        let xs: Vec<&str> = v["trace"]
            .as_array()
            .expect("a trace")
            .iter()
            .map(|t| t["tla"]["x"].as_str().expect("x"))
            .collect();
        assert_eq!(xs, trace, "{cfg}: {v}");
    }
}

#[test]
fn continue_reports_violations_before_an_init_error() {
    let text = stdout(&tlc(&["-continue", "tests/specs/tlc/InitFaultOrder"]));
    let inv = text.find("Invariant Inv is violated").expect(&text);
    let init = text.find("Evaluating Init failed").expect(&text);
    assert!(inv < init, "{text}");
}

/// A step that writes a register and then fails keeps the failure's own class. No compiled
/// search fixes the order TLC reads its registers in, so one asked for by name declines
/// (TLC 2026.11.28: exit 14 with 2 generated, 2 distinct and none left, at depth 2)
#[test]
fn a_register_write_does_not_reclassify_the_failing_expansion() {
    let check = |backend: &str| {
        let out = harness::run(&[
            "check",
            "tests/specs/tlc/RegisterSimulation.tla",
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        (out.status.code(), json(&out))
    };
    for backend in ["interp", harness::AUTO_COLD] {
        let (code, v) = check(backend);
        assert_eq!(code, Some(14), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "assert", "{backend}: {v}");
        let totals = harness::continued_stop(&v);
        assert_eq!(totals["generated"], 2, "{backend}: {v}");
        assert_eq!(totals["distinct"], 2, "{backend}: {v}");
        assert_eq!(totals["queue"], 0, "{backend}: {v}");
        assert_eq!(totals["depth"], 2, "{backend}: {v}");
        assert_eq!(v["prints"], serde_json::json!([]), "{backend}: {v}");
        let trace = v["trace"].as_array().unwrap();
        assert_eq!(trace.len(), 2, "{backend}: {v}");
        assert_eq!(trace[0]["vars"]["x"], 0, "{backend}: {v}");
        assert_eq!(trace[1]["vars"]["x"], 1, "{backend}: {v}");
    }
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, v) = check(backend);
        assert_eq!(code, Some(1), "{backend}: {v}");
        assert_eq!(v["result"], "stopped", "{backend}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "generation", "{backend}: {v}");
        assert_eq!(v["prints"], serde_json::json!([]), "{backend}: {v}");
        for part in ["stats", "violation", "trace"] {
            assert!(v[part].is_null(), "{backend} {part}: {v}");
        }
    }
}

/// A simulated step that writes a register and then fails replays its fault from the
/// registers the step read, and each step of its trace from the registers the walk read there,
/// with a trace and without one; TLC's simulator reports the same Assert, under its exit code
/// for any error there, 255, whatever its seed, as every step has one successor. `warpspec
/// tlc` walks without `-seed`, which it refuses where Next's two slots meet effects, as it
/// cannot tell TLC's actions apart within them
#[test]
fn simulation_replays_a_fault_from_the_registers_before_its_step() {
    for spec in [
        "tests/specs/tlc/RegisterSimulation",
        "tests/specs/tlc/SimRegisterPrefix",
    ] {
        let args = ["-simulate", "num=5", "-depth", "5", "-seed", "1", spec];
        let out = tlc(&args);
        assert_eq!(out.status.code(), Some(1), "{spec}: {}", stdout(&out));
        let out = tlc(&["-simulate", "num=5", "-depth", "5", spec]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(255), "{spec}: {text}");
        assert!(
            text.contains("TLC threw an unexpected exception.")
                && text.contains("The first argument of Assert evaluated to FALSE"),
            "{spec}: {text}"
        );

        let out = check(&args);
        assert_eq!(out.status.code(), Some(255), "{spec}: {}", stdout(&out));
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "check",
                &format!("{spec}.tla"),
                "--cpu",
                "--simulate",
                "--seed",
                "1",
                "--no-trace",
                "--cache-dir",
            ])
            .arg(cache_dir())
            .env_remove("WARPSPEC_CACHE_DIR")
            .current_dir(repo())
            .output()
            .expect("run warpspec check");
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(255), "{spec}: {text}");
        assert!(text.contains("Assert evaluated to FALSE"), "{spec}: {text}");
    }
}

/// How many cases run at once, each a JVM or a check: enough to keep the cores busy without
/// running out of file descriptors or memory
const AT_ONCE: usize = 8;

#[test]
fn tlc_and_check_exit_as_tlc_does() {
    for batch in CASES.chunks(AT_ONCE) {
        exit_as_tlc_does(batch);
    }
}

fn exit_as_tlc_does(cases: &[Case]) {
    std::thread::scope(|s| {
        let runs: Vec<_> = cases
            .iter()
            .map(|c| {
                s.spawn(move || {
                    let cold = check_with(c.args, Tier0::Cold);
                    (c, tlc(c.args), check_with(c.args, Tier0::Off), cold)
                })
            })
            .collect();
        for run in runs {
            let (c, tlc, check, cold) = run.join().expect("the run finished");
            let v = json(&cold);
            assert_eq!(
                cold.status.code(),
                Some(c.exit),
                "warpspec check {:?} cold with tier 0: {v}",
                c.args
            );
            assert_eq!(
                tlc.status.code(),
                Some(c.exit),
                "warpspec tlc {:?}: {}\n{}",
                c.args,
                stdout(&tlc),
                String::from_utf8_lossy(&tlc.stderr)
            );
            let v = json(&check);
            assert_eq!(
                check.status.code(),
                Some(c.exit),
                "warpspec check {:?}: {v}",
                c.args
            );
            assert_eq!(v["exit_code"], c.exit, "{:?}: {v}", c.args);
            let kind = match c.exit {
                150 => Some("spec"),
                151 => Some("config"),
                _ => None,
            };
            if let Some(kind) = kind {
                assert_eq!(v["result"], "stopped", "{:?}: {v}", c.args);
                assert_eq!(v["error"]["kind"], kind, "{:?}: {v}", c.args);
            }
        }
    });
}

#[test]
fn a_box_of_a_box_is_checked_through_its_tableau() {
    exit_as_tlc_does(TABLEAU_CASES);
}

/// Loading _TLCTrace brings in Naturals' \leq. Without it, R binds to
/// the user definition, which tests equality instead of ordering
#[test]
fn trace_module_changes_the_operator_a_cfg_replacement_binds() {
    let spec = "tests/specs/tlc/cases/symbol_user_synonym_rhs/M";
    let args = ["-config", "M.cfg", spec];
    for tier in [Tier0::Cold, Tier0::Off] {
        let out = check_with(&args, tier);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{tier:?}: {v}");
        assert_eq!(v["exit_code"], 0, "{v}");
        assert_eq!(v["stats"]["generated"], 2, "{v}");
        assert_eq!(v["stats"]["distinct"], 1, "{v}");
    }
    let out = tlc(&args);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    assert!(
        stdout(&out)
            .contains("2 states generated, 1 distinct states found, 0 states left on queue.")
    );
    for flag in ["-noGenerateSpecTE", "-tool"] {
        let out = tlc(&[flag, "-config", "M.cfg", spec]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(12), "{flag}: {text}");
        assert!(
            text.contains("Invariant Inv is violated by the initial state:\nx = 0\n"),
            "{text}"
        );
    }
    if let Some(jar) = tlc_jar() {
        let dir = tempfile::tempdir().unwrap();
        for ext in ["tla", "cfg"] {
            std::fs::copy(
                repo().join(spec).with_extension(ext),
                dir.path().join("M").with_extension(ext),
            )
            .unwrap();
        }
        for (flags, exit) in [
            (&[][..], 0),
            (&["-noGenerateSpecTE"][..], 12),
            (&["-tool"][..], 12),
        ] {
            let out = Command::new("java")
                .arg("-cp")
                .arg(jar.canonicalize().unwrap())
                .args(["tlc2.TLC", "-workers", "1", "-cleanup", "-metadir"])
                .arg(dir.path().join("meta"))
                .args(flags)
                .arg("M")
                .current_dir(dir.path())
                .output()
                .unwrap();
            assert_eq!(out.status.code(), Some(exit), "{flags:?}: {}", stdout(&out));
        }
    }
}

/// The text between `Computing initial states...` and `Finished in`, without the line that
/// ends Init, which carries the time
fn verdict_text(text: &str) -> String {
    let tail = text
        .split_once("Computing initial states...\n")
        .map_or(text, |(_, t)| t);
    let tail = tail.rsplit_once("Finished in ").map_or(tail, |(t, _)| t);
    tail.lines()
        .filter(|l| !l.starts_with("Finished computing initial states"))
        .map(|l| format!("{l}\n"))
        .collect()
}

/// The cfg's `_POSSIBLE` predicates: the counts and the error TLC prints for the first never
/// witnessed, after a deadlock or an invariant's counterexample too, as `java tlc2.TLC
/// -workers 1` prints them on each cfg
#[test]
fn possible_reads_as_tlcs() {
    let unwitnessed = |name: &str, at: &str| {
        format!(
            "Error: The _POSSIBLE predicate {name} at {at} of module Possible was never witnessed.\n\
             Others may be unwitnessed too; only witnessed predicates appear with a\n\
             non-zero count in the record printed above.\n\
             See https://explain.tlapl.us/possible-conditions for additional details.\n"
        )
    };
    let never = unwitnessed("Never", "line 14, col 10 to line 14, col 14");
    let cases = [
        (
            &["-config", "PossibleMixed.cfg"][..],
            10,
            format!(
                "[AtOne |-> 1, AtTwo |-> 1, Never |-> 0, Wrap |-> 1, Jump |-> 0]\n{never}\
                 4 states generated, 3 distinct states found, 0 states left on queue.\n\
                 The depth of the complete state graph search is 3.\n"
            ),
        ),
        // the CONSTRAINT prunes x = 2 before TLC evaluates AtTwo there
        (
            &["-config", "PossibleConstraint.cfg"][..],
            10,
            format!(
                "[AtOne |-> 1, AtTwo |-> 0]\n{}\
                 3 states generated, 2 distinct states found, 0 states left on queue.\n\
                 The depth of the complete state graph search is 2.\n",
                unwitnessed("AtTwo", "line 13, col 10 to line 13, col 14")
            ),
        ),
        // the ACTION_CONSTRAINT prunes the only step Wrap holds on
        (
            &["-config", "PossibleActionConstraint.cfg"][..],
            10,
            format!(
                "[Wrap |-> 0]\n{}\
                 4 states generated, 3 distinct states found, 0 states left on queue.\n\
                 The depth of the complete state graph search is 3.\n",
                unwitnessed("Wrap", "line 17, col 9 to line 17, col 23")
            ),
        ),
        // no step evaluates the action, so the record is empty
        (
            &["-deadlock", "-config", "PossibleNoSteps.cfg"][..],
            10,
            format!(
                "<<>>\n{}\
                 1 states generated, 1 distinct states found, 0 states left on queue.\n\
                 The depth of the complete state graph search is 1.\n",
                unwitnessed("Jump", "line 18, col 9 to line 18, col 18")
            ),
        ),
        (
            &["-config", "PossibleWitnessed.cfg"][..],
            0,
            "Model checking completed. No error has been found.\n\
             4 states generated, 3 distinct states found, 0 states left on queue.\n\
             The depth of the complete state graph search is 3.\n\
             The average outdegree of the complete state graph is 1 (minimum is 0, the maximum 1 and the 95th percentile is 1).\n"
                .to_string(),
        ),
    ];
    for (args, exit, want) in cases {
        let args = [&["-workers", "1"][..], args, &["tests/specs/tlc/Possible"]].concat();
        let out = tlc(&args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(exit), "{args:?}: {text}");
        assert_eq!(verdict_text(&text), want, "{args:?}");
    }

    // after an invariant's counterexample, the counts so far
    let out = tlc(&[
        "-workers",
        "1",
        "-config",
        "PossibleViolated.cfg",
        "tests/specs/tlc/Possible",
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(12), "{text}");
    assert!(
        text.contains(&format!("x = 2\n\n[AtOne |-> 1, Never |-> 0]\n{never}")),
        "{text}"
    );

    // the deadlock's trace, then the counts
    let out = tlc(&[
        "-workers",
        "1",
        "-config",
        "PossibleNoSteps.cfg",
        "tests/specs/tlc/Possible",
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(11), "{text}");
    assert!(
        text.contains("Error: Deadlock reached.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\n<<>>\nError: The _POSSIBLE predicate Jump"),
        "{text}"
    );
}

/// `_Possible!_Counts` never drops non-integer or interval-backed entries in `"s:_possible"`
/// (TLC exits 10) and sums main-thread finalizer writes across all workers (TLC prints `10`,
/// exit 0 with `-workers 2`), on the interpreter and the compiled backends alike
#[test]
fn possible_counts_rejects_non_integer_entries_and_sums_main_thread_writes() {
    let dir = tempfile::tempdir().expect("tempdir");
    let run_check = |backend: &str, threads: &str, tla: &Path, cfg: &Path| {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "check",
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                threads,
                "--no-cache",
                "--json",
                tla.to_str().unwrap(),
                cfg.to_str().unwrap(),
            ])
            .output()
            .expect("run warpspec check");
        let v: Value = serde_json::from_slice(&out.stdout).expect("check json");
        (out, v)
    };

    // TLC (tools/tla2tools.jar): exit 10 (BoolValue cannot be cast to IntValue)
    let bad_tla = dir.path().join("BadCounts.tla");
    let bad_cfg = dir.path().join("BadCounts.cfg");
    std::fs::write(
        &bad_tla,
        "---- MODULE BadCounts ----\n\
         EXTENDS TLC, _Possible\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x' = 0\n\
         Post == TLCSet(\"s:_possible\", \"P\" :> (TLCGet(\"distinct\") = 1)) /\\ DOMAIN _Counts = {}\n\
         ====\n",
    )
    .expect("write BadCounts.tla");
    std::fs::write(&bad_cfg, "INIT Init\nNEXT Next\nPOSTCONDITION Post\n")
        .expect("write BadCounts.cfg");
    for backend in crate::harness::active_backends(&["interp", "auto", "jit", "rustc"]) {
        let (out, v) = run_check(backend, "1", &bad_tla, &bad_cfg);
        assert_eq!(out.status.code(), Some(1), "BadCounts {backend}: {v}");
        assert_eq!(v["result"], "stopped", "BadCounts {backend}: {v}");
        assert_eq!(
            v["error"]["reason"], "unsupported",
            "BadCounts {backend}: {v}"
        );
        assert_eq!(
            v["postcondition"]["checked"][0]["outcome"], "refused",
            "BadCounts {backend}: {v}"
        );
    }

    // TLC (tools/tla2tools.jar): exit 10 (rec.domain is null for interval-backed FcnRcdValue)
    let iv_tla = dir.path().join("IntervalCounts.tla");
    let iv_cfg = dir.path().join("IntervalCounts.cfg");
    std::fs::write(
        &iv_tla,
        "---- MODULE IntervalCounts ----\n\
         EXTENDS Integers, TLC, _Possible\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x' = 0\n\
         Post == TLCSet(\"s:_possible\", [i \\in 2..3 |-> 1]) /\\ PrintT(_Counts)\n\
         ====\n",
    )
    .expect("write IntervalCounts.tla");
    std::fs::write(&iv_cfg, "INIT Init\nNEXT Next\nPOSTCONDITION Post\n")
        .expect("write IntervalCounts.cfg");
    for backend in crate::harness::active_backends(&["interp", "auto", "jit", "rustc"]) {
        let (out, v) = run_check(backend, "1", &iv_tla, &iv_cfg);
        assert_eq!(out.status.code(), Some(1), "IntervalCounts {backend}: {v}");
        assert_eq!(v["result"], "stopped", "IntervalCounts {backend}: {v}");
        assert_eq!(
            v["error"]["reason"], "unsupported",
            "IntervalCounts {backend}: {v}"
        );
    }

    // TLC (tools/tla2tools.jar, -workers 2): prints 10, exit 0, 2 generated / 1 distinct
    let two_tla = dir.path().join("TwoWorkersCounts.tla");
    let two_cfg = dir.path().join("TwoWorkersCounts.cfg");
    std::fs::write(
        &two_tla,
        "---- MODULE TwoWorkersCounts ----\n\
         EXTENDS Naturals, TLC, _Possible\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x' = 0\n\
         Post == TLCSet(\"s:_possible\", \"P\" :> 5) /\\ PrintT(_Counts[\"P\"]) /\\ _Counts[\"P\"] = 10\n\
         ====\n",
    )
    .expect("write TwoWorkersCounts.tla");
    std::fs::write(&two_cfg, "INIT Init\nNEXT Next\nPOSTCONDITION Post\n")
        .expect("write TwoWorkersCounts.cfg");
    for backend in crate::harness::active_backends(&["interp", "auto", "jit", "rustc"]) {
        let (out, v) = run_check(backend, "2", &two_tla, &two_cfg);
        assert_eq!(
            out.status.code(),
            Some(0),
            "TwoWorkersCounts {backend}: {v}"
        );
        assert_eq!(v["result"], "ok", "TwoWorkersCounts {backend}: {v}");
        assert_eq!(
            v["stats"]["generated"], 2,
            "TwoWorkersCounts {backend}: {v}"
        );
        assert_eq!(v["stats"]["distinct"], 1, "TwoWorkersCounts {backend}: {v}");
        assert_eq!(
            v["postcondition"]["printed"],
            serde_json::json!(["10"]),
            "TwoWorkersCounts {backend}: {v}"
        );
    }
}

/// `DOMAIN` of a tuple or interval function keeps TLC's interval representation when printed
/// or formatted with `ToString` (TLC prints `1..2`, `"1..3"`, and `{1, 2, 7}`, never `{1, 2}`);
/// compiled backends must either print TLC's exact form or refuse cleanly so `auto` falls back
/// to the interpreter
#[test]
fn domain_of_tuple_prints_as_interval() {
    let dir = tempfile::tempdir().expect("tempdir");
    let tla = dir.path().join("DomTuplePrint.tla");
    let cfg = dir.path().join("DomTuplePrint.cfg");
    std::fs::write(
        &tla,
        "---- MODULE DomTuplePrint ----\n\
         EXTENDS Integers, TLC\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x' = 1 - x /\\ PrintT(DOMAIN <<x, 2>>) /\\ PrintT(DOMAIN [i \\in 1..2 |-> x]) /\\ PrintT((DOMAIN <<x, 2>>) \\cup {7}) /\\ PrintT(ToString(DOMAIN <<x, 2, 3>>))\n\
         ====\n",
    )
    .expect("write DomTuplePrint.tla");
    std::fs::write(&cfg, "INIT Init\nNEXT Next\n").expect("write DomTuplePrint.cfg");
    let expected = serde_json::json!([
        "1..2",
        "1..2",
        "{1, 2, 7}",
        "\"1..3\"",
        "1..2",
        "1..2",
        "{1, 2, 7}",
        "\"1..3\""
    ]);
    let backends = crate::harness::active_rows(
        [
            ("interp", false, true),
            ("auto", false, true),
            ("auto", true, false),
            ("jit", true, false),
            ("rustc", true, false),
        ],
        |row| row.0,
    );
    for &(backend, tier0_off, must_answer) in &backends {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.args([
            "check",
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--no-cache",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ]);
        if tier0_off {
            cmd.env("WARPSPEC_TIER0", "off");
        }
        let out = cmd.output().expect("run DomTuplePrint");
        let v: Value = serde_json::from_slice(&out.stdout).expect("DomTuplePrint json");
        if must_answer {
            assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
            assert_eq!(v["result"], "ok", "{backend}: {v}");
            assert_eq!(v["prints"], expected, "{backend}: {v}");
        } else if v["result"] == "ok" {
            assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
            assert_eq!(v["prints"], expected, "{backend}: {v}");
        } else {
            assert_refused_generation(&out, &v, backend);
        }
    }
    // plain PrintT of DOMAIN <<x, 2>> without ToString must also never print {1, 2} on jit/rustc
    let plain_tla = dir.path().join("DomTuplePrintPlain.tla");
    let plain_cfg = dir.path().join("DomTuplePrintPlain.cfg");
    std::fs::write(
        &plain_tla,
        "---- MODULE DomTuplePrintPlain ----\n\
         EXTENDS Integers, TLC\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x' = 1 - x /\\ PrintT(DOMAIN <<x, 2>>) /\\ PrintT(DOMAIN [i \\in 1..2 |-> x]) /\\ PrintT((DOMAIN <<x, 2>>) \\cup {7})\n\
         ====\n",
    )
    .expect("write DomTuplePrintPlain.tla");
    std::fs::write(&plain_cfg, "INIT Init\nNEXT Next\n").expect("write DomTuplePrintPlain.cfg");
    let plain_expected =
        serde_json::json!(["1..2", "1..2", "{1, 2, 7}", "1..2", "1..2", "{1, 2, 7}"]);
    for &(backend, tier0_off, must_answer) in &backends {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.args([
            "check",
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--no-cache",
            "--json",
            plain_tla.to_str().unwrap(),
            plain_cfg.to_str().unwrap(),
        ]);
        if tier0_off {
            cmd.env("WARPSPEC_TIER0", "off");
        }
        let out = cmd.output().expect("run DomTuplePrintPlain");
        let v: Value = serde_json::from_slice(&out.stdout).expect("DomTuplePrintPlain json");
        if must_answer {
            assert_eq!(out.status.code(), Some(0), "plain {backend}: {v}");
            assert_eq!(v["result"], "ok", "plain {backend}: {v}");
            assert_eq!(v["prints"], plain_expected, "plain {backend}: {v}");
        } else if v["result"] == "ok" {
            assert_eq!(out.status.code(), Some(0), "plain {backend}: {v}");
            assert_eq!(v["prints"], plain_expected, "plain {backend}: {v}");
        } else {
            assert_refused_generation(&out, &v, &format!("plain {backend}"));
        }
    }
    // a locally defined operator named `TLCEval` returning an interval must not be treated
    // as TLC's builtin `TLCEval` (which materializes intervals to listed sets)
    let shadow_tla = dir.path().join("LocalTlcEvalShadow.tla");
    let shadow_cfg = dir.path().join("LocalTlcEvalShadow.cfg");
    std::fs::write(
        &shadow_tla,
        "---- MODULE LocalTlcEvalShadow ----\n\
         EXTENDS Integers\n\
         T == INSTANCE TLC\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == LET TLCEval(a) == 1..2\n\
                 IN x' = 1 - x /\\ T!PrintT(TLCEval(x)) /\\ T!ToString(TLCEval(x)) = \"1..2\"\n\
         ====\n",
    )
    .expect("write LocalTlcEvalShadow.tla");
    std::fs::write(&shadow_cfg, "INIT Init\nNEXT Next\n").expect("write LocalTlcEvalShadow.cfg");
    let shadow_expected = serde_json::json!(["1..2", "1..2"]);
    for (backend, tier0_off, must_answer) in backends {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.args([
            "check",
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--no-cache",
            "--json",
            shadow_tla.to_str().unwrap(),
            shadow_cfg.to_str().unwrap(),
        ]);
        if tier0_off {
            cmd.env("WARPSPEC_TIER0", "off");
        }
        let out = cmd.output().expect("run LocalTlcEvalShadow");
        let v: Value = serde_json::from_slice(&out.stdout).expect("LocalTlcEvalShadow json");
        if must_answer {
            assert_eq!(out.status.code(), Some(0), "shadow {backend}: {v}");
            assert_eq!(v["result"], "ok", "shadow {backend}: {v}");
            assert_eq!(v["prints"], shadow_expected, "shadow {backend}: {v}");
        } else if v["result"] == "ok" {
            assert_eq!(out.status.code(), Some(0), "shadow {backend}: {v}");
            assert_eq!(v["prints"], shadow_expected, "shadow {backend}: {v}");
        } else {
            assert_refused_generation(&out, &v, &format!("shadow {backend}"));
        }
    }
}

/// Asserts that a compiled backend refused cleanly with a typed unsupported generation stop
fn assert_refused_generation(out: &std::process::Output, v: &Value, ctx: &str) {
    assert_eq!(out.status.code(), Some(1), "{ctx}: {v}");
    assert_eq!(v["result"], "stopped", "{ctx}: {v}");
    assert_eq!(v["error"]["kind"], "generation", "{ctx}: {v}");
    assert_eq!(v["error"]["reason"], "unsupported", "{ctx}: {v}");
    assert!(v["stats"].is_null(), "{ctx}: {v}");
    assert_eq!(v["prints"], serde_json::json!([]), "{ctx}: {v}");
}

/// TLC's `RandomElement` on a `SetOfFcnsValue` lists its domain keys before building
/// `FcnRcdValue` (so `ToString(DOMAIN RandomElement([1..2 -> {0}])) = "{1, 2}"`, including
/// inside recursive record/tuple/function sets), whereas `RandomElement` over a set union or
/// filter enumerates the set and preserves interval domains (`"1..2"`)
#[test]
fn random_element_function_domain_is_listed() {
    let dir = tempfile::tempdir().expect("tempdir");
    let tla = dir.path().join("RandFunDom.tla");
    let cfg = dir.path().join("RandFunDom.cfg");
    std::fs::write(
        &tla,
        "---- MODULE RandFunDom ----\n\
         EXTENDS Integers, TLC\n\
         ASSUME\n\
           /\\ ToString(DOMAIN RandomElement([1..2 -> {0}])) = \"{1, 2}\"\n\
           /\\ ToString(DOMAIN RandomElement([1..0 -> {0}])) = \"{}\"\n\
           /\\ ToString(DOMAIN (RandomElement([1..2 -> [1..2 -> {0}]]))[1]) = \"{1, 2}\"\n\
           /\\ ToString(DOMAIN (RandomElement([a: [1..2 -> {0}]])).a) = \"{1, 2}\"\n\
           /\\ ToString(DOMAIN (RandomElement([1..2 -> {0}] \\X {1}))[1]) = \"{1, 2}\"\n\
           /\\ ToString(RandomElement([b: {1}, a: {2}])) = \"[a |-> 2, b |-> 1]\"\n\
           /\\ ToString(DOMAIN RandomElement({0} \\X {1})) = \"1..2\"\n\
           /\\ ToString(DOMAIN RandomElement([1..2 -> {0}] \\cup [1..2 -> {1}])) = \"1..2\"\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x' = x\n\
         ====\n",
    )
    .expect("write RandFunDom.tla");
    std::fs::write(&cfg, "INIT Init\nNEXT Next\n").expect("write RandFunDom.cfg");
    for (backend, tier0_off) in crate::harness::active_rows(
        [
            ("interp", false),
            ("auto", false),
            ("jit", true),
            ("rustc", true),
        ],
        |row| row.0,
    ) {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.args([
            "check",
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--no-cache",
            "--json",
            tla.to_str().unwrap(),
            cfg.to_str().unwrap(),
        ]);
        if tier0_off {
            cmd.env("WARPSPEC_TIER0", "off");
        }
        let out = cmd.output().expect("run RandFunDom");
        let v: Value = serde_json::from_slice(&out.stdout).expect("RandFunDom json");
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        assert_eq!(v["stats"]["generated"], 2, "{backend}: {v}");
        assert_eq!(v["stats"]["distinct"], 1, "{backend}: {v}");
    }
}

/// `-tool` frames the unwitnessed predicate, an undefined name and a name given twice under
/// TLC's codes, with TLC's text
#[test]
fn tool_frames_possible_as_tlc_does() {
    let run = |cfg: &str| {
        let out = tlc(&[
            "-tool",
            "-workers",
            "1",
            "-config",
            cfg,
            "tests/specs/tlc/Possible",
        ]);
        // the counts PrintT prints are outside any frame, as TLC's are
        framed(&stdout(&out))
    };
    let mixed = run("PossibleMixed.cfg");
    assert!(
        mixed.iter().any(|(c, k, t)| *c == 2780
            && *k == 1
            && t.starts_with("The _POSSIBLE predicate Never at line 14, col 10")),
        "{mixed:?}"
    );
    let undefined = run("PossibleUndefined.cfg");
    assert!(
        undefined.contains(&(
            2229,
            1,
            "The possible Nope specified in the configuration file\nis not defined in the specification.".to_string()
        )),
        "{undefined:?}"
    );
    for cfg in ["PossibleDuplicate.cfg", "PossibleLocal.cfg"] {
        let frames = run(cfg);
        assert!(
            frames.contains(&(
                2171,
                1,
                "Parsing or semantic analysis failed._POSSIBLE: semantic analysis of generated module failed".to_string()
            )),
            "{cfg}: {frames:?}"
        );
    }
    for (cfg, code, text) in [
        (
            "PossibleConstant.cfg",
            2233,
            "The possible Constant cannot be a constant.",
        ),
        (
            "PossibleArgs.cfg",
            2228,
            "TLC requires possible not to take any argument, but one was given: Twice",
        ),
        (
            "PossibleTemporal.cfg",
            2230,
            "The possible of Live is equal to a temporal formula; only state- and action-level predicates are supported",
        ),
    ] {
        let frames = run(cfg);
        assert!(
            frames.contains(&(code, 1, text.to_string())),
            "{cfg}: {frames:?}"
        );
    }
}

/// A search other than the CPU's breadth-first one is refused, naming the option that asked for it
#[test]
fn possible_refuses_what_it_cannot_count() {
    for (option, args) in [
        ("--simulate", &["-simulate", "num=2"][..]),
        ("--generate", &["-generate", "num=2"]),
        ("--continue", &["-continue"]),
        ("--dfid", &["-dfid", "3"]),
    ] {
        let spec = ["-config", "PossibleMixed.cfg", "tests/specs/tlc/Possible"];
        let args = [args, &spec].concat();
        let out = tlc(&args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(1), "{args:?}: {text}");
        let why = format!("does not combine with {option}\n");
        assert!(text.contains(&why), "{args:?}: {text}");
    }
    for (option, args) in [
        ("--simulate", &["--simulate", "--traces", "2"][..]),
        ("--generate", &["--generate", "--traces", "2"]),
        ("--continue", &["--continue"]),
        ("--dfid", &["--dfid", "3"]),
    ] {
        let spec = [
            "check",
            "tests/specs/tlc/Possible.tla",
            "tests/specs/tlc/PossibleMixed.cfg",
            "--json",
        ];
        let args = [&spec, args].concat();
        let out = harness::run(&args);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{args:?}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{args:?}: {v}");
        assert_eq!(
            v["error"]["hint"],
            format!("drop {option}, or the cfg's _POSSIBLE section"),
            "{args:?}: {v}"
        );
    }
}

/// Only breadth-first search counts these predicates. An action constraint can
/// prune a step without preventing the state predicate from being witnessed
#[test]
fn possible_counts_states_with_action_constraints_but_not_on_other_searches() {
    for mode in [&["-simulate", "num=2"][..], &["-continue"][..]] {
        let args = [
            mode,
            &["-config", "PossibleMixed.cfg", "tests/specs/tlc/Possible"],
        ]
        .concat();
        let out = tlc(&args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(1), "{args:?}: {text}");
        assert!(
            text.contains("Error: the cfg's _POSSIBLE predicates are counted by the CPU's"),
            "{args:?}: {text}"
        );
        assert!(
            !text.contains("states generated") && !text.contains("AtOne"),
            "{text}"
        );
    }
    let out = tlc(&[
        "-config",
        "PossibleStateAction.cfg",
        "tests/specs/tlc/Possible",
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(text.contains("Model checking completed. No error has been found.\n4 states generated, 3 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 3."), "{text}");
}

/// `_POSSIBLE` counts what TLC evaluates it on: each copy of every initial state, those a VIEW
/// merges and those Init repeats included, and each step between states a VIEW merges, as
/// `java tlc2.TLC -workers 1` counts them
#[test]
fn possible_counts_every_state_and_step_tlc_evaluates() {
    let run = |spec: &str| {
        let out = tlc(&["-workers", "1", &format!("tests/specs/tlc/{spec}")]);
        (out.status.code(), stdout(&out))
    };
    // VIEW V == 0 merges x = 0 and x = 1, but the step between them is no stutter
    let (code, text) = run("PossibleViewEdge");
    assert_eq!(code, Some(10), "{text}");
    assert_eq!(
        verdict_text(&text),
        "[Stay |-> 0]\n\
         Error: The _POSSIBLE predicate Stay at line 6, col 9 to line 6, col 14 of module PossibleViewEdge was never witnessed.\n\
         Others may be unwitnessed too; only witnessed predicates appear with a\n\
         non-zero count in the record printed above.\n\
         See https://explain.tlapl.us/possible-conditions for additional details.\n\
         2 states generated, 1 distinct states found, 0 states left on queue.\n\
         The depth of the complete state graph search is 1.\n"
    );
    // x = 1 is an initial state TLC evaluates One on before the VIEW merges it with x = 0
    let (code, text) = run("PossibleViewInit");
    assert_eq!(code, Some(0), "{text}");
    // Init gives x = 0 twice, and TLC counts Zero on both copies and the self-loop
    let (code, text) = run("PossibleInitCopies");
    assert_eq!(code, Some(10), "{text}");
    assert!(
        text.contains("Error: Postcondition Count at line 7, col 10 to line 7, col 28 of module PossibleInitCopies is false.\n"),
        "{text}"
    );
}

/// A `_POSSIBLE` predicate that fails to evaluate on a state the search meets stops the search
/// there, before that state's invariants (TLC exits 14 on PossibleBadWitness's false Assert,
/// not 12 on its invariant), and one that prints prints as the search explores (PossiblePrint
/// prints `0`, `1`, `0`)
#[test]
fn possible_predicates_fail_and_print_as_tlc_explores() {
    let run = |spec: &str| {
        let out = tlc(&["-workers", "1", &format!("tests/specs/tlc/{spec}")]);
        (out.status.code(), stdout(&out))
    };
    let (code, text) = run("PossibleBadWitness");
    assert_eq!(code, Some(14), "{text}");
    assert!(
        text.contains(
            "Error: The first argument of Assert evaluated to FALSE; the second argument was:\n\
             \"witness assert\"\n\
             Error: The behavior up to this point is:\n\
             State 1: <Initial predicate>\nx = 0\n\n\
             State 2: <Next line 5, col 9 to line 5, col 14 of module PossibleBadWitness>\nx = 1\n"
        ),
        "{text}"
    );
    assert!(!text.contains("is violated"), "{text}");

    let (code, text) = run("PossiblePrint");
    assert_eq!(code, Some(10), "{text}");
    let printed: Vec<&str> = text
        .lines()
        .filter(|l| ["0", "1"].contains(l) || l.starts_with("[PrintWitnessed"))
        .collect();
    assert_eq!(
        printed,
        ["0", "1", "0", "[PrintWitnessed |-> 3, Never |-> 0]"],
        "{text}"
    );
    assert!(
        text.contains("3 states generated, 2 distinct states found, 0 states left on queue."),
        "{text}"
    );
}

/// `_POSSIBLE` predicates read TLC's settings as the run has them, `_Counts` sums the
/// counts each of TLC's workers keeps (every worker holds each initial state's), and
/// `TLCGet("all:named")` holds `_POSSIBLE`'s register once a predicate was evaluated, as
/// `java tlc2.TLC` gives them
#[test]
fn possible_reads_the_run_as_tlc_does() {
    let run = |args: &[&str], spec: &str| {
        let spec = format!("tests/specs/tlc/{spec}");
        let args = [args, &[spec.as_str()][..]].concat();
        let out = tlc(&args);
        (out.status.code(), stdout(&out))
    };
    for (args, unwitnessed) in [
        (
            &[
                "-workers",
                "1",
                "-deadlock",
                "-config",
                "PossibleConfigDeadlock.cfg",
            ][..],
            "[Deadlock |-> 0]\nError: The _POSSIBLE predicate Deadlock at line 7, col 13 to line 7, col 46 of module PossibleConfig was never witnessed.\n",
        ),
        (
            &["-workers", "2", "-config", "PossibleConfigWorkers.cfg"][..],
            "[OneWorker |-> 0]\nError: The _POSSIBLE predicate OneWorker at line 8, col 14 to line 8, col 49 of module PossibleConfig was never witnessed.\n",
        ),
    ] {
        let (code, text) = run(args, "PossibleConfig");
        assert_eq!(code, Some(10), "{args:?}: {text}");
        assert!(text.contains(unwitnessed), "{args:?}: {text}");
    }
    for args in [
        &["-workers", "1", "-config", "PossibleConfigDeadlock.cfg"][..],
        &["-workers", "1", "-config", "PossibleConfigWorkers.cfg"][..],
    ] {
        let (code, text) = run(args, "PossibleConfig");
        assert_eq!(code, Some(0), "{args:?}: {text}");
    }
    for (workers, counts) in [
        ("1", "[Zero |-> 1, Step |-> 6]\n"),
        ("2", "[Zero |-> 2, Step |-> 6]\n"),
        ("3", "[Zero |-> 3, Step |-> 6]\n"),
    ] {
        let (code, text) = run(
            &["-workers", workers, "-config", "PossibleCountsSum.cfg"],
            "PossibleCounts",
        );
        assert_eq!(code, Some(0), "{workers}: {text}");
        assert!(text.contains(counts), "{workers}: {text}");
    }
    let named = |workers: &str, cfg: &str| {
        run(
            &[
                "-workers",
                workers,
                "-config",
                cfg,
                "-postCondition",
                "PossibleShow!Named",
            ],
            "PossibleCounts",
        )
    };
    let (code, text) = named("1", "PossibleCountsNamed.cfg");
    assert_eq!(code, Some(0), "{text}");
    assert!(
        text.contains("(\"s:_possible\" :> <<[Zero |-> 1, Step |-> 6]>>)\n"),
        "{text}"
    );
    // an action never evaluated leaves the register unset, and the counts empty
    let (code, text) = named("1", "PossibleCountsStuck.cfg");
    assert_eq!(code, Some(10), "{text}");
    assert!(
        text.contains("<<>>\n<<>>\nError: The _POSSIBLE predicate Step at line 10, col 9 to line 10, col 18 of module PossibleCounts was never witnessed.\n"),
        "{text}"
    );
    // TLC gives each worker's counts, which split the successors as the workers happened to
    // explore them; warpspec reports the schedule where the first worker took every step,
    // which TLC (2026.12.01, `-workers 2`) printed on some runs, the second holding only the
    // initial states its main thread counted on every worker
    let (code, text) = named("2", "PossibleCountsNamed.cfg");
    assert_eq!(code, Some(0), "{text}");
    assert!(
        text.contains("(\"s:_possible\" :> <<[Zero |-> 1, Step |-> 6], [Zero |-> 1]>>)\n"),
        "{text}"
    );
    // with no state predicate, the initial states leave the other workers' register unset
    let (code, text) = run(
        &[
            "-workers",
            "2",
            "-config",
            "PossibleCountsSteps.cfg",
            "-postCondition",
            "PossibleShow!Named",
        ],
        "PossibleCounts",
    );
    assert_eq!(code, Some(1), "{text}");
    assert!(
        text.contains("s:_possible is set only after Init's states, so it is unset on those of TLC's 2 workers that took no step"),
        "{text}"
    );
}

/// The _POSSIBLE predicates are evaluated on the states and steps of the INIT and NEXT the
/// cfg's overrides make, on the run's -seed, and on an initial state that fails an
/// invariant, as TLC evaluates them
#[test]
fn possible_reads_what_the_run_evaluated() {
    let run = |args: &[&str], spec: &str| {
        let spec = format!("tests/specs/tlc/{spec}");
        let args = [&["-workers", "1"][..], args, &[spec.as_str()][..]].concat();
        let out = tlc(&args);
        (out.status.code(), stdout(&out))
    };
    // Init <- OtherInit starts at x = 1, so Zero is never witnessed
    let (code, text) = run(&["-config", "PossibleOverrideInit.cfg"], "PossibleOverride");
    assert_eq!(code, Some(10), "{text}");
    assert!(
        text.contains("[Zero |-> 0]\nError: The _POSSIBLE predicate Zero at line 10, col 9 to line 10, col 13 of module PossibleOverride was never witnessed.\n"),
        "{text}"
    );
    // Next <- OtherNext reaches x = 2
    let (code, text) = run(&["-config", "PossibleOverrideNext.cfg"], "PossibleOverride");
    assert_eq!(code, Some(0), "{text}");
    assert!(!text.contains("never witnessed"), "{text}");

    // the seed a search was given, as the Java long TLC parsed
    let (code, text) = run(&["-seed", "123"], "PossibleSeed");
    assert_eq!(code, Some(10), "{text}");
    assert!(
        text.contains("[Unseeded |-> 0]\nError: The _POSSIBLE predicate Unseeded at line 7, col 13 to line 7, col 50 of module PossibleSeed was never witnessed.\n"),
        "{text}"
    );
    let (code, text) = run(&["-seed", "5"], "PossibleSeed");
    assert_eq!(code, Some(0), "{text}");
    for args in [
        &["-seed", "-7", "-config", "PossibleSeedShow.cfg"][..],
        &[
            "-simulate",
            "num=1",
            "-seed",
            "-7",
            "-config",
            "PossibleSeedShow.cfg",
        ],
    ] {
        let (code, text) = run(args, "PossibleSeed");
        assert_eq!(code, Some(0), "{args:?}: {text}");
        assert!(text.contains("\"-7\"\n"), "{args:?}: {text}");
    }

    // TLC evaluated One on the initial state before its invariant failed
    let (code, text) = run(&[], "PossibleInitInv");
    assert_eq!(code, Some(12), "{text}");
    assert!(
        text.contains("Error: Invariant Inv is violated by the initial state:\nx = 0\n\n[One |-> 0]\nError: The _POSSIBLE predicate One at line 8, col 8 to line 8, col 12 of module PossibleInitInv was never witnessed.\n"),
        "{text}"
    );
    // TLC stops computing the initial states with Fails's error, before the invariant
    let (code, text) = run(&["-config", "PossibleInitInvFails.cfg"], "PossibleInitInv");
    assert_eq!(code, Some(75), "{text}");
    assert!(
        text.contains("Error: The first argument of Assert evaluated to FALSE; the second argument was:\n\"witness\"\n"),
        "{text}"
    );
    assert!(text.contains("1 states generated, 0 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1."), "{text}");
    assert!(!text.contains("Invariant Inv is violated"), "{text}");
}

/// A `_POSSIBLE` predicate that fails on an initial state is TLC's error computing them
/// (exit 75), before the Assert a later successor fails (TLC 2026.11.28)
#[test]
fn possible_fails_on_an_initial_state_before_the_search_errs() {
    for backend in BACKENDS {
        let args = ["-workers", "1", "tests/specs/tlc/CompetingFaults"];
        let out = tlc_on(backend, &repo(), &args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(75), "{backend}: {text}");
        assert!(
            text.contains("Computing initial states...\nError: The first argument of Assert evaluated to FALSE; the second argument was:\n\"WITNESS ERROR\"\n"),
            "{backend}: {text}"
        );
        assert!(!text.contains("NEXT ERROR"), "{backend}: {text}");
        assert!(!text.contains("State 1:"), "{backend}: {text}");
    }
}

/// A CONSTRAINT that keeps none of Init's states still counts their level, as TLC does
/// (issue #35): depth 1 in the totals, the JSON report and TLCGet("diameter")
#[test]
fn init_states_the_constraint_prunes_count_a_level() {
    let out = tlc(&["-workers", "1", "tests/specs/tlc/AllPruned"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert_eq!(
        verdict_text(&text),
        "1\nModel checking completed. No error has been found.\n\
         4 states generated, 0 distinct states found, 0 states left on queue.\n\
         The depth of the complete state graph search is 1.\n"
    );
    let v = json(&check(&["tests/specs/tlc/AllPruned"]));
    assert_eq!(v["stats"]["depth"], 1, "{v}");
    assert_eq!(v["stats"]["distinct"], 0, "{v}");
}

/// `-postCondition Mod!Op` evaluates Op of module Mod, which TLC adds to the spec's EXTENDS,
/// before the cfg's `_POSSIBLE` predicates and POSTCONDITIONs, stopping at the first that
/// fails; a malformed one is a bad command line, with TLC's message. As `java tlc2.TLC
/// -workers 1` prints them
#[test]
fn command_line_postconditions_read_as_tlcs() {
    let run = |args: &[&str]| {
        let args = [&["-workers", "1"][..], args, &["tests/specs/tlc/PostOp"]].concat();
        let out = tlc(&args);
        (out.status.code(), stdout(&out))
    };
    // PostChecks's constant-level Says prints as TLC evaluates it at startup
    let (code, text) = run(&[
        "-postCondition",
        "PostChecks!Says",
        "-postCondition",
        "PostChecks!Fails",
    ]);
    assert_eq!(code, Some(10), "{text}");
    assert!(
        text.contains("\"checks\"\nComputing initial states...\n"),
        "{text}"
    );
    assert_eq!(
        verdict_text(&text),
        "\"checks\"\n3\n\
         Error: Postcondition Fails at line 4, col 10 to line 4, col 44 of module PostChecks is false.\n\
         3 states generated, 3 distinct states found, 0 states left on queue.\n\
         The depth of the complete state graph search is 3.\n"
    );
    // the command line's, then the cfg's _POSSIBLE Two, then its POSTCONDITION
    let (code, text) = run(&["-postCondition", "PostChecks!Says"]);
    assert_eq!(code, Some(0), "{text}");
    assert_eq!(
        verdict_text(&text),
        "\"checks\"\n\"cfg\"\nModel checking completed. No error has been found.\n\
         3 states generated, 3 distinct states found, 0 states left on queue.\n\
         The depth of the complete state graph search is 3.\n\
         The average outdegree of the complete state graph is 1 (minimum is 0, the maximum 1 and the 95th percentile is 1).\n"
    );
    for (value, message) in [
        (
            "PostChecks",
            "Module!Operator for postCondition required. Encountered: PostChecks",
        ),
        (
            "!Says",
            "Module name for postCondition required. Encountered: !Says",
        ),
        (
            "A.B!Says",
            "Module name for postCondition must not contain a dot. Encountered: A.B",
        ),
        (
            "PostChecks!A.b",
            "Operator name for postCondition must not contain a dot. Encountered: A.b",
        ),
    ] {
        let (code, text) = run(&["-postCondition", value]);
        assert_eq!(code, Some(1), "{value}: {text}");
        assert!(
            text.contains(&format!("Error: {message}\n")),
            "{value}: {text}"
        );
    }
    let out = tlc(&["-postCondition"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(
        stdout(&out).contains("Error: Error: Module!Operator for postCondition required.\n"),
        "{}",
        stdout(&out)
    );
    // TLC stops with a runtime error once the search is done, which warpspec says up front
    let (code, text) = run(&["-postCondition", "PostChecks!Nope"]);
    assert_eq!(code, Some(1), "{text}");
    assert!(
        text.contains("Could not find operator: Nope in module: PostChecks"),
        "{text}"
    );
}

/// TLC (2026.11.28) bounds a definition's level by the names it uses, so one that uses a
/// definition named as a state variable is no constant to compute at startup: a LOCAL `x`
/// under a root that declares `x`, and one a `-postCondition` module exports. A constant
/// such a module declares has no value whatever the cfg says, and one the spec declares too
/// is refused, since one namespace holds a single value
#[test]
fn names_a_module_shares_with_the_root_stay_its_own() {
    let work = tempfile::tempdir().expect("a temporary directory");
    let module = |name: &str, body: &str| {
        let text = format!("---- MODULE {name} ----\n{body}====\n");
        std::fs::write(work.path().join(format!("{name}.tla")), text).expect("write the module");
    };
    let spec = "VARIABLE x\nInit == x = 0\nNext == x' = 1 - x\n";
    module(
        "Lib",
        "EXTENDS TLC\nLOCAL x == 7\nA == PrintT(<<\"A\", x>>)\nB == PrintT(\"B\")\n",
    );
    module("WithLocal", &format!("EXTENDS Naturals, Lib\n{spec}"));
    module("Alone", &format!("EXTENDS Naturals\nCONSTANT K\n{spec}"));
    module(
        "Addon",
        "EXTENDS TLC\nCONSTANT Foo\nx == 7\nA == PrintT(<<\"A\", x>>)\nReads == Foo = 1\n",
    );
    module("Shares", "CONSTANT K\nReads == K = 1\n");
    std::fs::write(work.path().join("WithLocal.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    std::fs::write(
        work.path().join("Alone.cfg"),
        "INIT Init\nNEXT Next\nCONSTANT K = 1\n",
    )
    .unwrap();
    for backend in BACKENDS {
        let run = |args: &[&str]| {
            let out = tlc_on(
                backend,
                work.path(),
                &[&["-workers", "1"][..], args].concat(),
            );
            (out.status.code(), stdout(&out))
        };
        let (code, text) = run(&["WithLocal"]);
        assert_eq!(code, Some(0), "{backend}: {text}");
        assert!(
            text.contains("\"B\"\nComputing initial states...\n"),
            "{backend}: {text}"
        );
        assert!(!text.contains("\"A\""), "{backend}: {text}");

        let (code, text) = run(&["-postCondition", "Addon!A", "Alone"]);
        assert_eq!(code, Some(0), "{backend}: {text}");
        assert!(
            text.contains("<<\"A\", 7>>\nModel checking completed. No error has been found.\n"),
            "{backend}: {text}"
        );
        assert_eq!(text.matches("<<\"A\", 7>>").count(), 1, "{backend}: {text}");

        let (code, text) = run(&["-postCondition", "Addon!Reads", "Alone"]);
        assert_eq!(code, Some(10), "{backend}: {text}");
        assert!(
            text.contains(
                "Error: Evaluating postcondition Reads at line 6, col 10 to line 6, col 16 of module Addon failed.\n\
                 In evaluation, the identifier Foo is either undefined or not an operator.\n\
                 line 6, col 10 to line 6, col 12 of module Addon\n"
            ),
            "{backend}: {text}"
        );

        let (code, text) = run(&["-postCondition", "Shares!Reads", "Alone"]);
        assert_eq!(code, Some(1), "{backend}: {text}");
        assert!(
            text.contains("Error: the constant K of module Shares, which only -postCondition loads, beside the spec's own K\n"),
            "{backend}: {text}"
        );
        assert!(
            !text.contains("Computing initial states"),
            "{backend}: {text}"
        );
    }
}

/// TLC (2026.11.28) reads a constant only a `-postCondition` module declares as an undefined
/// identifier even where a standard operator has its name, in that module and one extending
/// it, while the spec and an INSTANCE that substitutes the constant still read the operator
#[test]
fn a_postcondition_modules_constant_is_never_the_standard_operator() {
    let work = tempfile::tempdir().expect("a temporary directory");
    let module = |name: &str, body: &str| {
        let text = format!("---- MODULE {name} ----\n{body}====\n");
        std::fs::write(work.path().join(format!("{name}.tla")), text).expect("write the module");
    };
    let spec = "VARIABLE x\nInit == x = 0\nNext == x' = x\n";
    module("Bare", spec);
    module(
        "Counts",
        &format!("EXTENDS FiniteSets\n{spec}Inv == Cardinality({{x}}) = 1\n"),
    );
    std::fs::write(work.path().join("Bare.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    std::fs::write(
        work.path().join("Counts.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    module(
        "Unbound",
        "CONSTANT Cardinality(_)\nCheck == Cardinality({}) = 0\n",
    );
    module("Extends", "EXTENDS Unbound\nMine == Cardinality({1}) = 1\n");
    module("Set", "CONSTANT Nat\nCheck == 1 \\in Nat\n");
    module("Infix", "CONSTANT _+_\nCheck == 1 + 2 = 3\n");
    module("Other", "CONSTANT Foo(_)\nCheck == Foo({}) = 0\n");
    module(
        "Standard",
        "EXTENDS FiniteSets\nCheck == Cardinality({}) = 0\n",
    );
    module(
        "Substitutes",
        "EXTENDS FiniteSets\nI == INSTANCE Unbound\nCheck == I!Check\n",
    );
    module(
        "Itself",
        "EXTENDS FiniteSets\nI == INSTANCE Unbound WITH Cardinality <- Cardinality\nCheck == I!Check\n",
    );
    let counts = "2 states generated, 1 distinct states found, 0 states left on queue.\n";
    for backend in BACKENDS {
        for root in ["Bare", "Counts"] {
            let run = |check: &str| {
                let args = ["-workers", "1", "-postCondition", check, root];
                let out = tlc_on(backend, work.path(), &args);
                (out.status.code(), stdout(&out))
            };
            for (check, identifier) in [
                ("Unbound!Check", "Cardinality"),
                ("Extends!Mine", "Cardinality"),
                ("Extends!Check", "Cardinality"),
                ("Set!Check", "Nat"),
                ("Infix!Check", "+"),
                ("Other!Check", "Foo"),
            ] {
                let (code, text) = run(check);
                assert_eq!(code, Some(10), "{backend} {root} {check}: {text}");
                assert!(
                    text.contains(&format!(
                        "In evaluation, the identifier {identifier} is either undefined or not an operator.\n"
                    )),
                    "{backend} {root} {check}: {text}"
                );
                assert!(text.contains(counts), "{backend} {root} {check}: {text}");
            }
            for check in ["Standard!Check", "Substitutes!Check", "Itself!Check"] {
                let (code, text) = run(check);
                assert_eq!(code, Some(0), "{backend} {root} {check}: {text}");
                assert!(text.contains(counts), "{backend} {root} {check}: {text}");
            }
        }
    }
}

/// TLC (2026.11.28) passes on an operator constant with no value and fails only where a callee
/// applies it, before the arguments, naming the parameter applied. An INSTANCE's constant that
/// one is substituted for is that same constant. One of TLC's Java methods fails on it by a
/// JVM cast even when it applies nothing, which is refused
#[test]
fn an_undefined_operator_argument_fails_only_where_it_is_applied() {
    let work = tempfile::tempdir().expect("a temporary directory");
    let module = |name: &str, body: &str| {
        let text = format!("---- MODULE {name} ----\n{body}====\n");
        std::fs::write(work.path().join(format!("{name}.tla")), text).expect("write the module");
    };
    module("Bare", "VARIABLE x\nInit == x = 0\nNext == x' = x\n");
    std::fs::write(work.path().join("Bare.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    module(
        "Passes",
        "EXTENDS TLC\n\
         CONSTANT Cardinality(_)\n\
         Ignore(f(_)) == TRUE\n\
         App(f(_)) == f(PrintT(\"argument\")) = 0\n\
         Either(f(_), g(_)) == IF TRUE THEN f({}) = 0 ELSE g({}) = 0\n\
         Zero(s) == 0\n\
         Unused == Ignore(Cardinality)\n\
         UnusedOnward(g(_)) == Ignore(g)\n\
         UnusedTwice == UnusedOnward(Cardinality)\n\
         UnusedBranch == Either(Zero, Cardinality)\n\
         UnusedLet == LET Skip(f(_)) == TRUE IN Skip(Cardinality)\n\
         Applied == App(Cardinality)\n\
         Onward(g(_)) == App(g)\n\
         AppliedOnward == Onward(Cardinality)\n\
         AppliedLet == LET Do(h(_)) == h({}) = 0 IN Do(Cardinality)\n",
    );
    module(
        "Inner",
        "EXTENDS Sequences\n\
         CONSTANT F(_)\n\
         Ignore(f(_)) == TRUE\n\
         Unused == Ignore(F)\n\
         Applied == F({}) = 0\n\
         Selected == SelectSeq(<<>>, F) = <<>>\n",
    );
    module(
        "Substitutes",
        "CONSTANT Foo(_)\n\
         Yes(a) == a = a\n\
         I == INSTANCE Inner WITH F <- Foo\n\
         J == INSTANCE Inner WITH F <- Yes\n\
         Unused == I!Unused\n\
         Applied == I!Applied\n\
         Selected == I!Selected\n\
         SelectedDefined == J!Selected\n",
    );
    module(
        "Reduces",
        "EXTENDS SequencesExt\n\
         CONSTANT Foo(_,_)\n\
         Fold(f(_,_)) == FoldLeft(f, 0, <<>>) = 0\n\
         First(a, b) == a\n\
         Undefined == Fold(Foo)\n\
         Defined == Fold(First)\n",
    );
    let counts = "2 states generated, 1 distinct states found, 0 states left on queue.\n\
                  The depth of the complete state graph search is 1.\n";
    for backend in BACKENDS {
        let run = |check: &str| {
            let args = ["-workers", "1", "-postCondition", check, "Bare"];
            let out = tlc_on(backend, work.path(), &args);
            (out.status.code(), stdout(&out))
        };
        for check in [
            "Passes!Unused",
            "Passes!UnusedTwice",
            "Passes!UnusedBranch",
            "Passes!UnusedLet",
            "Substitutes!Unused",
            "Substitutes!SelectedDefined",
            "Reduces!Defined",
        ] {
            let (code, text) = run(check);
            assert_eq!(code, Some(0), "{backend} {check}: {text}");
            assert!(text.contains(counts), "{backend} {check}: {text}");
        }
        for (check, identifier, at) in [
            (
                "Passes!Applied",
                "f",
                "line 5, col 14 to line 5, col 34 of module Passes",
            ),
            (
                "Passes!AppliedOnward",
                "f",
                "line 5, col 14 to line 5, col 34 of module Passes",
            ),
            (
                "Passes!AppliedLet",
                "h",
                "line 16, col 31 to line 16, col 35 of module Passes",
            ),
            (
                "Substitutes!Applied",
                "F",
                "line 6, col 12 to line 6, col 16 of module Inner",
            ),
        ] {
            let (code, text) = run(check);
            assert_eq!(code, Some(10), "{backend} {check}: {text}");
            assert!(
                text.contains(&format!(
                    "In evaluation, the identifier {identifier} is either undefined or not an operator.\n{at}\n{counts}"
                )),
                "{backend} {check}: {text}"
            );
            assert!(!text.contains("\"argument\""), "{backend} {check}: {text}");
        }
        for (check, name) in [
            ("Substitutes!Selected", "Selected"),
            ("Reduces!Undefined", "Undefined"),
        ] {
            let (code, text) = run(check);
            assert_eq!(code, Some(1), "{backend} {check}: {text}");
            assert!(
                text.contains(&format!(
                    "Error: POSTCONDITION {name}: a constant with no value passed as an operator to one TLC computes in Java, which fails on it by a Java cast\n"
                )),
                "{backend} {check}: {text}"
            );
            assert!(
                !text.contains("states generated"),
                "{backend} {check}: {text}"
            );
        }
    }
}

/// `-postCondition MOD!OP` evaluates the body module MOD gives OP, past a cfg substitution
/// for OP, and `TLCGet("all:named")` holds the named registers the ASSUMEs set and
/// `_POSSIBLE`'s, as `java tlc2.TLC -workers 1` gives them
#[test]
fn postconditions_read_what_tlc_reads() {
    let out = tlc(&[
        "-workers",
        "1",
        "-postCondition",
        "PostDefs!Good",
        "tests/specs/tlc/PostOverride",
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(10), "{text}");
    assert!(
        text.contains(
            "Error: Postcondition Good at line 2, col 9 to line 2, col 13 of module PostDefs is false.\n"
        ),
        "{text}"
    );

    let run = |cfg: &str| {
        let out = tlc(&["-workers", "1", "-config", cfg, "tests/specs/tlc/PostNamed"]);
        (out.status.code(), stdout(&out))
    };
    let (code, text) = run("PostNamed.cfg");
    assert_eq!(code, Some(10), "{text}");
    assert!(
        text.contains("Error: Postcondition NoRegisters at line 8, col 16 to line 8, col 46 of module PostNamed is false.\n"),
        "{text}"
    );
    let (code, text) = run("PostNamedPossible.cfg");
    assert_eq!(code, Some(0), "{text}");
    assert!(
        text.contains("(\"s:demo\" :> <<17>> @@ \"s:_possible\" :> <<[One |-> 1]>>)\n"),
        "{text}"
    );
    // with the register Step sets as TLC explores
    let (code, text) = run("PostNamedSearch.cfg");
    assert_eq!(code, Some(0), "{text}");
    assert!(
        text.contains("(\"s:demo\" :> <<17>> @@ \"s:step\" :> <<0>>)\n"),
        "{text}"
    );

    // the ASSUMEs' writes through a helper and an INSTANCE, on every worker, and none that a
    // constant definition made as TLC computed it at startup
    for (workers, named) in [
        ("1", "(\"s:helper\" :> <<17>> @@ \"s:instance\" :> <<2>>)\n"),
        (
            "2",
            "(\"s:helper\" :> <<17, 17>> @@ \"s:instance\" :> <<2, 2>>)\n",
        ),
    ] {
        let out = tlc(&["-workers", workers, "tests/specs/tlc/PostNamedHelper"]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{workers}: {text}");
        assert!(text.contains(named), "{workers}: {text}");
    }

    // an operator MOD inherits through EXTENDS, which TLC names where it is written
    let out = tlc(&[
        "-workers",
        "1",
        "-postCondition",
        "PostInherited!Good",
        "tests/specs/tlc/PostOverride",
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(10), "{text}");
    assert!(
        text.contains(
            "Error: Postcondition Good at line 2, col 9 to line 2, col 13 of module PostDefs is false.\n"
        ),
        "{text}"
    );
    // the root module named again extends itself, which SANY refuses
    let out = tlc(&[
        "-workers",
        "1",
        "-postCondition",
        "PostOverride!Next",
        "tests/specs/tlc/PostOverride",
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(150), "{text}");
    assert!(
        text.contains("Error: Parsing or semantic analysis failed.\n"),
        "{text}"
    );

    // TLC evaluates the body MOD wrote, past a module-scoped override of OP itself
    let out = tlc(&[
        "-workers",
        "1",
        "-config",
        "PostOverrideScoped.cfg",
        "-postCondition",
        "PostDefs!Good",
        "tests/specs/tlc/PostOverride",
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(10), "{text}");
    assert!(
        text.contains(
            "Error: Postcondition Good at line 2, col 9 to line 2, col 13 of module PostDefs is false.\n"
        ),
        "{text}"
    );

    // a constant definition that reads a register is computed at its use, where its named
    // write lands, and one that only writes at startup, where it goes nowhere
    let out = tlc(&["-workers", "1", "tests/specs/tlc/PostNamedRead"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(
        text.contains(
            "(\"s:w\" :> <<1>> @@ \"s:o\" :> <<1>> @@ \"s:l\" :> <<4>> @@ \"s:n\" :> <<2>>)\n"
        ),
        "{text}"
    );

    // TLC evaluates an operator's body with its parameters unbound, and finds MOD's own
    // LOCAL definition whatever another module defines LOCAL by the same name
    let post = |op: &str| {
        let out = tlc(&[
            "-workers",
            "1",
            "-postCondition",
            op,
            "tests/specs/tlc/PostArg",
        ]);
        (out.status.code(), stdout(&out))
    };
    for (op, code, error) in [
        ("PostArgDefs!WithArg", 0, None),
        (
            "PostArgDefs!FalseArg",
            10,
            Some(
                "Error: Postcondition FalseArg at line 4, col 19 to line 4, col 23 of module PostArgDefs is false.\n",
            ),
        ),
        (
            "PostArgDefs!Only",
            10,
            Some(
                "Error: Postcondition Only at line 6, col 15 to line 6, col 19 of module PostArgDefs is false.\n",
            ),
        ),
        ("PostArgOther!Only", 0, None),
        // TLC fails where the body reads a parameter, a place warpspec does not name
        (
            "PostArgDefs!UsesArg",
            1,
            Some("the postcondition UsesArg reads its parameter, which TLC evaluates unbound"),
        ),
    ] {
        let (got, text) = post(op);
        assert_eq!(got, Some(code), "{op}: {text}");
        match error {
            Some(e) => assert!(text.contains(e), "{op}: {text}"),
            None => assert!(!text.contains("Error:"), "{op}: {text}"),
        }
    }
}

/// An ASSUME's process runs once, as TLC runs it, though a POSTCONDITION reads the named
/// register it set
#[cfg(unix)]
#[test]
fn assumes_run_their_processes_once() {
    let work = tempfile::tempdir().expect("a temporary directory");
    for f in ["PostNamedExec.tla", "PostNamedExec.cfg"] {
        std::fs::copy(repo().join(DIR).join(f), work.path().join(f)).expect("copy the spec");
    }
    let out = tlc_in(work.path(), &["-workers", "1", "PostNamedExec"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert_eq!(
        std::fs::read_to_string(work.path().join("runs.txt")).expect("the process's file"),
        "ran\n"
    );
}

/// TLC writes each -dumpTrace file as a POSTCONDITION of its own, among the command line's
/// -postConditions, so one that fails before it leaves the file unwritten
#[test]
fn dumps_follow_the_postconditions_before_them() {
    let work = tempfile::tempdir().expect("a temporary directory");
    let (json, tla) = (work.path().join("t.json"), work.path().join("t.tla"));
    let (json_s, tla_s) = (json.to_str().expect("UTF-8"), tla.to_str().expect("UTF-8"));
    for (args, written) in [
        (
            &[
                "-postCondition",
                "PostDefs!Good",
                "-dumpTrace",
                "json",
                json_s,
            ][..],
            [false, false],
        ),
        (
            &[
                "-dumpTrace",
                "json",
                json_s,
                "-postCondition",
                "PostDefs!Good",
                "-dumpTrace",
                "tla",
                tla_s,
            ],
            [true, false],
        ),
        (
            &[
                "-postCondition",
                "PostDefs!Bad",
                "-dumpTrace",
                "json",
                json_s,
                "-dumpTrace",
                "tla",
                tla_s,
            ],
            [true, true],
        ),
    ] {
        let _ = std::fs::remove_file(&json);
        let _ = std::fs::remove_file(&tla);
        let args = [&["-workers", "1"][..], args, &["tests/specs/tlc/PostDump"]].concat();
        let out = tlc(&args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(12), "{args:?}: {text}");
        assert_eq!([json.exists(), tla.exists()], written, "{args:?}: {text}");
    }
}

/// The lines a `-noTE` run prints for its trace, without the places TLC writes in the headers
fn trace_lines(text: &str) -> Vec<String> {
    let of = |l: &str| match l.split_once(" line ") {
        Some((header, _)) if header.starts_with("State ") || header.starts_with("Back to") => {
            format!("{header}>")
        }
        _ => l.to_owned(),
    };
    text.lines()
        .skip_while(|l| !l.starts_with("State 1: "))
        .take_while(|l| !l.starts_with("The number of states") && !l.contains("states generated"))
        .filter(|l| !l.is_empty())
        .map(of)
        .collect()
}

/// A walk's failure reaches -dumpTrace and -difftrace as a search's does. TLC's simulator
/// diffs the last state too, where its breadth-first search prints it whole, and both show a
/// record's fields sorted. The exits, lines and JSON are those of TLC 2026.11.28 under
/// `-simulate num=1 -depth 6`, and `-generate` gives the same
#[test]
fn a_walk_dumps_and_diffs_its_trace_as_tlc() {
    let work = tempfile::tempdir().expect("a temporary directory");
    let spec = r#"---- MODULE W ----
EXTENDS Integers, TLC
CONSTANT M
VARIABLES a, f, w
vars == <<a, f, w>>
Interned == [za |-> 0, zb |-> 0]
Init == a = 0 /\ f = ("zb" :> 1 @@ "za" :> 2) /\ w = [zb |-> <<M, {}>>, za |-> 1]
Step == a < 3 /\ a' = a + 1 /\ UNCHANGED <<f, w>>
Back == a = 3 /\ a' = 1 /\ UNCHANGED <<f, w>>
Next == Step \/ Back
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Small == a < 2
Live == <>[](a = 1)
Show == [twice |-> a * 2, f |-> f]
====
"#;
    std::fs::write(work.path().join("W.tla"), spec).expect("write the spec");
    let whole = |a: u32| {
        let rows = [
            &format!("/\\ a = {a}"),
            r"/\ f = [za |-> 2, zb |-> 1]",
            r"/\ w = [za |-> 1, zb |-> <<M, {}>>]",
        ];
        rows.map(str::to_owned).to_vec()
    };
    let shown = |a: u32| {
        vec![
            format!("/\\ twice = {}", a * 2),
            r"/\ f = [za |-> 2, zb |-> 1]".to_owned(),
        ]
    };
    let record = |a: u32| serde_json::json!({"a": a, "f": {"zb": 1, "za": 2}, "w": {"zb": ["M", []], "za": 1}});
    let aliased = |a: u32| serde_json::json!({"twice": a * 2, "f": {"zb": 1, "za": 2}});
    // what fails, its exit, the values of `a` along the trace and where a lasso goes back to
    for (config, exit, walked, back) in [
        ("INVARIANT Small", 12, &[0, 1, 2][..], None),
        ("CONSTRAINT Small", 11, &[0, 1], None),
        ("INVARIANT Small\nALIAS Show", 12, &[0, 1, 2], None),
        ("PROPERTY Live", 13, &[0, 1, 2, 3], Some(2)),
    ] {
        let alias = config.contains("ALIAS");
        let cfg = format!("SPECIFICATION Spec\nCONSTANT M = M\n{config}\n");
        std::fs::write(work.path().join("W.cfg"), cfg).expect("write the config");
        for backend in ["interp", "jit", "auto"] {
            // compiled walks check no temporal property, which another test covers
            if backend == "jit" && back.is_some() {
                continue;
            }
            for (walk, diff) in [
                ("-simulate", false),
                ("-simulate", true),
                ("-generate", true),
            ] {
                let what = format!("{config} {backend} {walk} {diff}");
                let (json, tla) = (work.path().join("t.json"), work.path().join("t.tla"));
                let _ = (std::fs::remove_file(&json), std::fs::remove_file(&tla));
                let dumps = ["-dumpTrace", "json", "t.json", "-dumpTrace", "tla", "t.tla"];
                let mut args = vec![
                    "-noTE",
                    "--cpu-backend",
                    backend,
                    walk,
                    "num=1",
                    "-depth",
                    "6",
                ];
                args.extend(dumps);
                args.extend(diff.then_some("-difftrace"));
                args.push("W");
                let out = tlc_in(work.path(), &args);
                let text = stdout(&out);
                assert_eq!(out.status.code(), Some(exit), "{what}: {text}");

                let mut want = Vec::new();
                for (i, &a) in walked.iter().enumerate() {
                    let action = if i == 0 { "Init" } else { "Step" };
                    want.push(format!("State {}: <{action}>", i + 1));
                    let rows = if alias { shown(a) } else { whole(a) };
                    let kept = if diff && i > 0 { 1 } else { rows.len() };
                    want.extend(rows.into_iter().take(kept));
                }
                want.extend(back.map(|to| format!("Back to state {to}: <Back>")));
                let mut lines = trace_lines(&text);
                lines.iter_mut().for_each(|l| {
                    if l == "State 1: <Initial predicate>" {
                        *l = "State 1: <Init>".into();
                    }
                });
                lines.truncate(want.len());
                assert_eq!(lines, want, "{what}: {text}");

                let read = std::fs::read_to_string(&json).expect("the JSON dump");
                let read: serde_json::Value = serde_json::from_str(&read).expect("JSON");
                let states: Vec<_> = (walked.iter().enumerate())
                    .map(|(i, &a)| {
                        let fields = if alias { aliased(a) } else { record(a) };
                        serde_json::json!([i + 1, fields])
                    })
                    .collect();
                let dumped = &read["counterexample"];
                assert_eq!(dumped["state"], serde_json::json!(states), "{what}");
                let actions = dumped["action"].as_array().expect("the steps");
                let steps = walked.len() - 1 + usize::from(back.is_some());
                assert_eq!(actions.len(), steps, "{what}: {read}");
                if let Some(to) = back {
                    let last = &actions[steps - 1];
                    assert_eq!(last[1]["name"], "Back", "{what}");
                    assert_eq!(last[2], states[to - 1], "{what}");
                }
                let module = std::fs::read_to_string(&tla).expect("the TLA+ dump");
                assert!(
                    module.starts_with("---- MODULE t ----\n"),
                    "{what}: {module}"
                );
            }
        }
    }
    // no failure, no file
    let cfg = "SPECIFICATION Spec\nCONSTANT M = M\n";
    std::fs::write(work.path().join("W.cfg"), cfg).expect("write the config");
    let _ = std::fs::remove_file(work.path().join("t.json"));
    let args = [
        "-simulate",
        "num=1",
        "-depth",
        "3",
        "-dumpTrace",
        "json",
        "t.json",
        "W",
    ];
    let out = tlc_in(work.path(), &args);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    assert!(!work.path().join("t.json").exists());
}

/// A breadth-first search exits with the error's own code, where a walk and `-dfid` raise any
/// error computing a successor as the general one and file an action property's error with
/// liveness. Each exit is TLC 2026.11.28's
#[test]
fn error_exits_follow_the_search_mode() {
    let work = tempfile::tempdir().expect("a temporary directory");
    let spec = r#"---- MODULE E ----
EXTENDS Integers, Sequences, TLC
CONSTANT M
VARIABLE x
Init == x = 0
Go == x < 2 /\ x' = x + 1
Eval == <<1>>[x + 1] = 1 /\ Go
Apply == Go /\ (x = 1 => M[1] = 2)
Fails == x < 2 /\ Assert(x # 1, "no") /\ x' = x + 1
Divides == x < 2 /\ (x = 1 => 1 \div (x - 1) = 1) /\ x' = x + 1
InitEval == x = 0 /\ <<1>>[3] = 1
StepEval == [][<<1>>[x'] = 1]_x
StepDivides == [][1 \div (2 - x') > 0]_x
StepFails == [][Assert(x' # 2, "no")]_x
PrunedEval == x < 2 \/ <<1>>[3] = 1
Pruned == x < 2
====
"#;
    std::fs::write(work.path().join("E.tla"), spec).expect("write the spec");
    for (init, next, rest, exits) in [
        ("Init", "Eval", "", [75, 255, 255]),
        ("Init", "Apply", "", [75, 255, 255]),
        ("Init", "Fails", "", [14, 255, 255]),
        ("Init", "Divides", "", [255, 255, 255]),
        ("InitEval", "Go", "", [75, 255, 75]),
        ("Init", "Go", "PROPERTY StepEval", [75, 13, 13]),
        ("Init", "Go", "PROPERTY StepDivides", [255, 13, 13]),
        ("Init", "Go", "PROPERTY StepFails", [14, 13, 13]),
        (
            "Init",
            "Go",
            "INVARIANT PrunedEval\nCONSTRAINT Pruned",
            [75, 76, 76],
        ),
    ] {
        let cfg =
            format!("INIT {init}\nNEXT {next}\nCONSTANT M = M\nCHECK_DEADLOCK FALSE\n{rest}\n");
        std::fs::write(work.path().join("E.cfg"), cfg).expect("write the config");
        let modes = [&[][..], &["-simulate", "num=3"], &["-dfid", "5"]];
        for (mode, exit) in modes.into_iter().zip(exits) {
            for backend in ["interp", "auto"] {
                let args = [&["-noTE", "--cpu-backend", backend], mode, &["E"]].concat();
                let out = tlc_in(work.path(), &args);
                let what = format!("{init} {next} {rest} {mode:?} {backend}");
                assert_eq!(out.status.code(), Some(exit), "{what}: {}", stdout(&out));
            }
        }
    }
}

/// TLC's `_JsonTrace` of each kind of value a state can hold, and `-difftrace` of a lasso,
/// which diffs its last state too. All of it is TLC 2026.11.28's
#[test]
fn a_trace_dump_holds_every_value_as_tlcs_json() {
    let work = tempfile::tempdir().expect("a temporary directory");
    let spec = r#"---- MODULE V ----
EXTENDS Integers, TLC
CONSTANTS M, B
VARIABLES a, e, f, k, m, n, q, r, s, t
rest == <<e, f, k, m, n, q, r, s, t>>
vars == <<a, rest>>
Init ==
    /\ a = 0
    /\ e = <<{}, <<>>>>
    /\ f = (1 :> 1 @@ 3 :> 3)
    /\ k = {B, 12}
    /\ m = ("a" :> 1 @@ M :> 2)
    /\ n = -3
    /\ q = "x\"y"
    /\ r = [p |-> 1, q |-> <<TRUE, "a", M>>]
    /\ s = {{}, 1..3}
    /\ t = (<<1, 2>> :> -1)
Step == a < 3 /\ a' = a + 1 /\ UNCHANGED rest
Back == a = 3 /\ a' = 1 /\ UNCHANGED rest
Next == Step \/ Back
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
Live == <>[](a = 1)
====
"#;
    std::fs::write(work.path().join("V.tla"), spec).expect("write the spec");
    let cfg = "SPECIFICATION Spec\nCONSTANTS M = M B = 4B\nPROPERTY Live\n";
    std::fs::write(work.path().join("V.cfg"), cfg).expect("write the config");
    let state = |a: u32| {
        serde_json::json!([a + 1, {
            "a": a,
            "e": [[], []],
            "f": {"1": 1, "3": 3},
            "k": ["4B", 12],
            "m": {"a": 1, "M": 2},
            "n": -3,
            "q": "x\"y",
            "r": {"p": 1, "q": [true, "a", "M"]},
            "s": [[], [1, 2, 3]],
            "t": {"<<1, 2>>": -1},
        }])
    };
    for backend in ["interp", "auto"] {
        let dump = ["-dumpTrace", "json", "t.json", "--cpu-backend", backend];
        let args = [&["-noTE", "-difftrace"], &dump[..], &["V"]].concat();
        let out = tlc_in(work.path(), &args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(13), "{backend}: {text}");
        let lines = trace_lines(&text);
        let want = [
            "State 1: <Initial predicate>",
            "/\\ a = 0",
            "/\\ e = <<{}, <<>>>>",
            "/\\ f = (1 :> 1 @@ 3 :> 3)",
            "/\\ k = {4B, 12}",
            r#"/\ m = (M :> 2 @@ "a" :> 1)"#,
            "/\\ n = -3",
            r#"/\ q = "x\"y""#,
            r#"/\ r = [q |-> <<TRUE, "a", M>>, p |-> 1]"#,
            "/\\ s = {{}, 1..3}",
            "/\\ t = (<<1, 2>> :> -1)",
            "State 2: <Step>",
            "/\\ a = 1",
            "State 3: <Step>",
            "/\\ a = 2",
            "State 4: <Step>",
            "/\\ a = 3",
            "Back to state 2: <Back>",
        ];
        assert_eq!(lines[..want.len()], want, "{backend}: {text}");
        let read = std::fs::read_to_string(work.path().join("t.json")).expect("the JSON dump");
        let read: serde_json::Value = serde_json::from_str(&read).expect("JSON");
        assert_eq!(
            read["counterexample"]["state"],
            serde_json::json!([state(0), state(1), state(2), state(3)]),
            "{backend}"
        );
        std::fs::remove_file(work.path().join("t.json")).expect("remove the dump");
    }
}

/// -difftrace under -continue diffs the trace of every violation and keeps its last state
/// whole, as TLC 2026.11.28 does, and `check --continue --diff-trace` does the same with the
/// one it shows
#[test]
fn a_continued_check_diffs_every_trace_as_tlc() {
    let work = tempfile::tempdir().expect("a temporary directory");
    let spec = "---- MODULE C ----
EXTENDS Naturals
VARIABLES a, b
Init == a = 0 /\\ b = 7
Step == a < 3 /\\ a' = a + 1 /\\ UNCHANGED b
Small == a < 2
====
";
    std::fs::write(work.path().join("C.tla"), spec).expect("write the spec");
    let cfg = "INIT Init\nNEXT Step\nINVARIANT Small\nCHECK_DEADLOCK FALSE\n";
    std::fs::write(work.path().join("C.cfg"), cfg).expect("write the config");
    let to = |last: u32, diff: bool| {
        let mut lines = vec!["State 1: <Initial predicate>".to_owned()];
        lines.extend(["/\\ a = 0".to_owned(), "/\\ b = 7".to_owned()]);
        for a in 1..=last {
            lines.extend([format!("State {}: <Step>", a + 1), format!("/\\ a = {a}")]);
            if a == last || !diff {
                lines.push("/\\ b = 7".to_owned());
            }
        }
        lines
    };
    for backend in ["interp", "jit", "auto"] {
        for diff in [false, true] {
            let mut args = vec!["-noTE", "-continue", "--cpu-backend", backend];
            args.extend(diff.then_some("-difftrace"));
            args.push("C");
            let out = tlc_in(work.path(), &args);
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(0), "{backend} {diff}: {text}");
            let traces: Vec<Vec<String>> = text
                .split("Error: Invariant Small is violated.\n")
                .skip(1)
                .map(|t| t.split("Model checking completed").next().unwrap_or(t))
                .map(trace_lines)
                .collect();
            assert_eq!(
                traces,
                [to(2, diff), to(3, diff)],
                "{backend} {diff}: {text}"
            );

            let mut command = Command::new(env!("CARGO_BIN_EXE_warpspec"));
            command
                .args([
                    "check",
                    "C.tla",
                    "--cpu",
                    "--continue",
                    "--cpu-backend",
                    backend,
                ])
                .args(diff.then_some("--diff-trace"))
                .env("WARPSPEC_CACHE_DIR", cache_dir())
                .current_dir(work.path());
            let out = command.output().expect("run warpspec check");
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(12), "{backend} {diff}: {text}");
            assert!(
                text.contains("Error: Invariant Small is violated.\nError: The behavior up to this point is:\nState 1: "),
                "{backend} {diff}: {text}"
            );
            assert_eq!(trace_lines(&text), to(2, diff), "{backend} {diff}: {text}");
        }
    }
}

/// Under -continue, -dumpTrace writes its files where a deadlock ends the search, whether an
/// invariant failed before it or not, and none where the search ran to its end. The exits, the
/// printed lines and the JSON are those of TLC 2026.11.28 (`-workers 1`), as is its choice to
/// exit 0 after the violations of a finished -continue
#[test]
fn a_continued_check_writes_a_trace_dump_at_a_deadlock() {
    let work = tempfile::tempdir().expect("a temporary directory");
    let spec = "---- MODULE D ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\\ x' = x + 1
Hit == x # 1
Kept == x # 9
====
";
    std::fs::write(work.path().join("D.tla"), spec).expect("write the spec");
    let location = serde_json::json!({
        "beginLine": 5, "beginColumn": 9, "endLine": 5, "endColumn": 27, "module": "D",
    });
    let state = |x: u32| serde_json::json!([x + 1, {"x": x}]);
    let step = |x: u32| {
        let action = serde_json::json!({"name": "Next", "location": location});
        serde_json::json!([state(x), action, state(x + 1)])
    };
    let dumped = serde_json::json!({
        "counterexample": {"action": [step(0), step(1), step(2)], "state": ([0, 1, 2, 3].map(state))},
        "vars": ["x"],
    });
    for (invariant, hits) in [("Hit", 1), ("Kept", 0)] {
        for deadlock in [true, false] {
            let cfg = format!(
                "INIT Init\nNEXT Next\nINVARIANT {invariant}\nCHECK_DEADLOCK {}\n",
                if deadlock { "TRUE" } else { "FALSE" }
            );
            std::fs::write(work.path().join("D.cfg"), cfg).expect("write the config");
            for backend in ["interp", "jit", "auto"] {
                let what = format!("{invariant} {deadlock} {backend}");
                let (json, tla) = (work.path().join("t.json"), work.path().join("t.tla"));
                let _ = (std::fs::remove_file(&json), std::fs::remove_file(&tla));
                let out = tlc_in(
                    work.path(),
                    &[
                        "-continue",
                        "--cpu-backend",
                        backend,
                        "-dumpTrace",
                        "json",
                        "t.json",
                        "-dumpTrace",
                        "tla",
                        "t.tla",
                        "D",
                    ],
                );
                let text = stdout(&out);
                assert_eq!(
                    out.status.code(),
                    Some(if deadlock { 11 } else { 0 }),
                    "{what}: {text}"
                );
                let lines = |start: &str| text.lines().filter(|l| l.starts_with(start)).count();
                assert_eq!(
                    lines("Error: Invariant Hit is violated."),
                    hits,
                    "{what}: {text}"
                );
                assert_eq!(
                    lines("Error: Deadlock reached."),
                    usize::from(deadlock),
                    "{what}"
                );
                assert_eq!(
                    lines("\"CounterExample written: "),
                    2 * usize::from(deadlock),
                    "{what}"
                );
                assert!(
                    text.contains("4 states generated, 4 distinct states found"),
                    "{what}"
                );
                assert_eq!(
                    (json.exists(), tla.exists()),
                    (deadlock, deadlock),
                    "{what}: {text}"
                );
                if deadlock {
                    let read = std::fs::read_to_string(&json).expect("the JSON dump");
                    let read: serde_json::Value = serde_json::from_str(&read).expect("JSON");
                    assert_eq!(read, dumped, "{what}");
                    let module = std::fs::read_to_string(&tla).expect("the TLA+ dump");
                    assert!(
                        module.starts_with("---- MODULE t ----\n"),
                        "{what}: {module}"
                    );
                    assert!(module.contains("<<4, [x |-> 3]>>}]"), "{what}: {module}");
                }
            }
        }
    }
}

/// The CPU backends the regressions against TLC run on
const BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &["jit", "rustc"],
    fast: &["jit"],
};

/// `warpspec tlc` with `args` on the CPU backend `backend`, run in `dir`
fn tlc_on(backend: &str, dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .arg("tlc")
        .args(args)
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_CPU_BACKEND", backend)
        .current_dir(dir)
        .output()
        .expect("run warpspec tlc")
}

/// Seeded simulation with runtime reads or temporal properties must use the
/// interpreter. Forced compilation must decline before reporting a walk
fn assert_walk_declined(out: &Output, args: &[&str]) {
    let text = stdout(out);
    let reason =
        "this walk requires the interpreter for TLC runtime operations, properties or seeded draws";
    let hint = format!("hint: {}", warpspec_abi::GENERATION_STOP_HINT);
    assert_eq!(out.status.code(), Some(1), "{text}");
    if args.contains(&"-tool") {
        let f = frames(&text);
        assert_eq!(
            codes(&f),
            [2262, 2188, 2220, 2219, 2185, 1000, 2186],
            "{text}"
        );
        let reason = format!("{reason}\n{hint}");
        assert_eq!((f[5].1, f[5].2.as_str()), (1, &*reason), "{text}");
    } else {
        assert!(
            text.lines()
                .filter_map(|l| l.strip_prefix("Error: "))
                .eq([reason]),
            "{text}"
        );
        assert!(
            text.contains(&format!("Error: {reason}\n{hint}\n")),
            "{text}"
        );
        assert!(
            !text.contains("initial states") && !text.contains("states generated"),
            "{text}"
        );
    }
}

/// Run both paths that can answer, and check that neither forced compiler
/// substitutes a different simulation
fn runtime_walk(dir: &Path, args: &[&str], verify: impl Fn(Output)) {
    for backend in ["auto", "interp"] {
        verify(tlc_on(backend, dir, args));
    }
    for backend in BACKENDS {
        assert_walk_declined(&tlc_on(backend, dir, args), args);
    }
}

/// A working directory holding copies of the specs' `files`
fn workdir(files: &[&str]) -> tempfile::TempDir {
    let work = tempfile::tempdir().expect("a temporary directory");
    for f in files {
        std::fs::copy(repo().join(DIR).join(f), work.path().join(f)).expect("copy the spec");
    }
    work
}

/// TLC computes a constant definition once, at startup, so a `_POSSIBLE` predicate or a
/// POSTCONDITION reads the file it read then, before an ASSUME wrote it (TLC 2026.11.28)
#[test]
fn checks_after_the_run_read_the_startup_values() {
    for backend in BACKENDS {
        let work = workdir(&[
            "PossibleSnapshot.tla",
            "PossibleSnapshot.cfg",
            "PostSnapshot.tla",
            "PostSnapshot.cfg",
            "SnapshotOps.tla",
        ]);
        let value = work.path().join("value.json");
        std::fs::write(&value, "[false]\n").expect("write the startup value");
        let out = tlc_on(backend, work.path(), &["-workers", "1", "PossibleSnapshot"]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(10), "{backend}: {text}");
        assert!(
            text.contains("[P |-> 0]\nError: The _POSSIBLE predicate P at line 8, col 6 to line 8, col 25 of module PossibleSnapshot was never witnessed.\n"),
            "{backend}: {text}"
        );
        // the ASSUME wrote the file all the same
        assert_eq!(
            std::fs::read_to_string(&value).expect("the written value"),
            "[true]"
        );

        std::fs::write(&value, "[false]\n").expect("write the startup value");
        let args = ["-workers", "1", "-postCondition", "SnapshotOps!P"];
        let out = tlc_on(
            backend,
            work.path(),
            &[&args[..], &["PostSnapshot"]].concat(),
        );
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(10), "{backend}: {text}");
        assert!(
            text.contains("Error: Postcondition P at line 4, col 6 to line 4, col 43 of module SnapshotOps is false.\n"),
            "{backend}: {text}"
        );
    }
}

/// `TLCGet("config")` reports the run's `-seed` and `-fp` alike as the model is generated,
/// searched and checked after the run, as TLC does (TLC 2026.11.28)
#[test]
fn the_config_record_is_the_runs() {
    let spec = |s: &str| format!("{DIR}/{s}");
    for backend in BACKENDS {
        let run = |args: &[&str]| {
            let out = tlc_on(backend, &repo(), &[&["-workers", "1"][..], args].concat());
            (out.status.code(), stdout(&out))
        };
        // Init reads the seed, so x = 1 and P is never witnessed
        let (code, text) = run(&["-seed", "42", &spec("SearchSeed")]);
        assert_eq!(code, Some(10), "{backend}: {text}");
        assert!(
            text.contains("[P |-> 0]\nError: The _POSSIBLE predicate P at line 6, col 6 to line 6, col 10 of module SearchSeed was never witnessed.\n"),
            "{backend}: {text}"
        );
        // -fp 1's polynomial is no "0"
        let (code, text) = run(&["-fp", "1", &spec("Fingerprint")]);
        assert_eq!(code, Some(10), "{backend}: {text}");
        assert!(
            text.contains("[P |-> 0]\nError: The _POSSIBLE predicate P at line 6, col 6 to line 6, col 48 of module Fingerprint was never witnessed.\n"),
            "{backend}: {text}"
        );
        // Init reads -workers 2, so x = 2 and P is never witnessed
        let (code, text) = run(&["-workers", "2", &spec("WorkerInit")]);
        assert_eq!(code, Some(10), "{backend}: {text}");
        assert!(
            text.contains("[P |-> 0]\nError: The _POSSIBLE predicate P at line 8, col 6 to line 8, col 10 of module WorkerInit was never witnessed.\n"),
            "{backend}: {text}"
        );
        let (code, text) = run(&[&spec("WorkerInit")]);
        assert_eq!(code, Some(0), "{backend}: {text}");
        // without -workers TLC runs one worker, whatever threads warpspec runs
        let out = tlc_on(backend, &repo(), &[&spec("WorkerDefault")]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(10), "{backend}: {text}");
        assert!(
            text.contains("[P |-> 0]\nError: The _POSSIBLE predicate P at line 8, col 6 to line 8, col 41 of module WorkerDefault was never witnessed.\n"),
            "{backend}: {text}"
        );
        let (code, text) = run(&["-workers", "2", &spec("WorkerDefault")]);
        assert_eq!(code, Some(0), "{backend}: {text}");
        for (fp, poly) in [
            ("1", "-2699332217222594175"),
            ("130", "-7929249073132661339"),
        ] {
            let args = ["-fp", fp, "-config", "FingerprintShow.cfg"];
            let (code, text) = run(&[&args[..], &[spec("Fingerprint").as_str()]].concat());
            assert_eq!(code, Some(0), "{backend} -fp {fp}: {text}");
            assert!(
                text.contains(&format!("\"{poly}\"\n")),
                "{backend} -fp {fp}: {text}"
            );
        }
    }
}

/// `TLCFP` gives TLC's value under the run's `-fp` polynomial on the generator and on tier 0:
/// TlcfpValues holds under `-fp 3` and fails its first ASSUME under `-fp 0`, as in TLC
/// (TLC 2026.11.28)
#[test]
fn tlcfp_is_tlcs_under_the_runs_polynomial() {
    for backend in crate::harness::active_backends(&["jit", "rustc", "interp"]) {
        let (code, text) = one_worker(backend, "TlcfpValues", &["-fp", "3"]);
        assert_eq!(code, Some(0), "{backend} -fp 3: {text}");
        assert!(
            text.contains("2 states generated, 1 distinct states found, 0 states left on queue.\n"),
            "{backend} -fp 3: {text}"
        );
        let (code, text) = one_worker(backend, "TlcfpValues", &["-fp", "0"]);
        assert_eq!(code, Some(10), "{backend} -fp 0: {text}");
        assert!(
            text.contains(
                "Error: Assumption line 6, col 8 to line 6, col 45 of module TlcfpValues is false.\n"
            ),
            "{backend} -fp 0: {text}"
        );
    }
}

/// The POSTCONDITIONs' replay of the ASSUMEs reads the processes they ran with the run's
/// seed, which the generation that ran them had too (TLC 2026.11.28)
#[cfg(unix)]
#[test]
fn the_assumes_replay_reads_the_runs_seed() {
    for backend in BACKENDS {
        let work = workdir(&["SeedReplayExec.tla", "SeedReplayExec.cfg"]);
        let out = tlc_on(
            backend,
            work.path(),
            &["-workers", "1", "-seed", "42", "SeedReplayExec"],
        );
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {text}");
        assert!(text.contains("(\"s:run\" :> <<0>>)\n"), "{backend}: {text}");
    }
}

/// TLC's -continue searches past a violated invariant to the end, where a false
/// POSTCONDITION exits 10 (TLC 2026.11.28)
#[test]
fn continue_exits_as_its_postconditions() {
    for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
        let args = [
            "-workers",
            "1",
            "-continue",
            "-postCondition",
            "ContinueOps!Fail",
            "tests/specs/tlc/ContinuePost",
        ];
        let out = tlc_on(backend, &repo(), &args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(10), "{backend}: {text}");
        assert!(
            text.contains(
                "x = 1\n\nError: Postcondition Fail at line 2, col 9 to line 2, col 13 of module ContinueOps is false.\n\
                 3 states generated, 2 distinct states found, 0 states left on queue.\n\
                 The depth of the complete state graph search is 2.\n"
            ),
            "{backend}: {text}"
        );
        assert!(
            text.contains("Invariant Inv is violated."),
            "{backend}: {text}"
        );
        assert!(
            !text.contains("No error has been found"),
            "{backend}: {text}"
        );
    }
}

/// The record an ASSUME put in the register contributes no function entries
#[test]
fn possible_reports_an_empty_count_after_an_assume_sets_a_record() {
    for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
        let (code, text) = one_worker(backend, "ReservedCounts", &[]);
        assert_eq!(code, Some(10), "{backend}: {text}");
        assert!(
            text.contains("\n<<>>\nError: The _POSSIBLE predicate P at line 7, col 6 to line 7, col 10 of module ReservedCounts was never witnessed.\n")
                && text.contains("2 states generated, 1 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1."),
            "{backend}: {text}"
        );
    }
}

/// TLC writes a -dumpTrace file as a POSTCONDITION of its own, so one after it reads the
/// file and its line comes between theirs (TLC 2026.11.28)
#[test]
fn dumps_are_written_among_the_postconditions() {
    for backend in BACKENDS {
        let work = workdir(&["DumpRead.tla", "DumpRead.cfg", "DumpOps.tla"]);
        let args = [
            "-workers",
            "1",
            "-postCondition",
            "DumpOps!Pre",
            "-dumpTrace",
            "json",
            "trace.json",
            "-postCondition",
            "DumpOps!ReadDump",
            "-postCondition",
            "DumpOps!Post",
            "DumpRead",
        ];
        let out = tlc_on(backend, work.path(), &args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {text}");
        assert!(
            text.contains("x = 1\n\n\"BEFORE TRACE\"\n\"CounterExample written: trace.json\"\n<<\"x\">>\n\"AFTER TRACE\"\n"),
            "{backend}: {text}"
        );
        assert_eq!(
            text.matches("CounterExample written").count(),
            1,
            "{backend}: {text}"
        );
        assert!(work.path().join("trace.json").is_file(), "{backend}");
    }
}

/// A POSTCONDITION reads a file as the ASSUME that wrote it left it on disk, and a
/// `_POSSIBLE` predicate reads a definition TLC computed at startup without printing again
/// (TLC 2026.11.28)
#[test]
fn checks_after_the_run_read_the_disk_and_startup_as_tlc() {
    for backend in BACKENDS {
        let work = workdir(&["PostFresh.tla", "PostFresh.cfg"]);
        std::fs::write(work.path().join("value.json"), "[true]\n").expect("write the value");
        let out = tlc_on(backend, work.path(), &["-workers", "1", "PostFresh"]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(10), "{backend}: {text}");
        assert!(
            text.contains("Error: Postcondition Check at line 8, col 10 to line 8, col 68 of module PostFresh is false.\n"),
            "{backend}: {text}"
        );
        let args = ["-workers", "1", "tests/specs/tlc/PossibleStartupPrint"];
        let out = tlc_on(backend, &repo(), &args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {text}");
        assert_eq!(text.matches("\"once\"").count(), 1, "{backend}: {text}");
    }
}

/// A `_POSSIBLE` predicate that fails where TLC evaluates it stops the check before what the
/// search finds after it: on the initial state, before a PROPERTY that state breaks (TLC's
/// exit 75); on a successor, before Next fails expanding it (TLC 2026.11.28 stops with WITNESS
/// ERROR, exit 14)
#[test]
fn possible_failures_come_before_what_the_search_finds_after() {
    const FAILED: &str = "Error: The first argument of Assert evaluated to FALSE; the second argument was:\n\"WITNESS ERROR\"\n";
    for backend in BACKENDS {
        let run = |spec: &str| {
            let spec = format!("tests/specs/tlc/{spec}");
            let out = tlc_on(backend, &repo(), &["-workers", "1", &spec]);
            (out.status.code(), stdout(&out))
        };
        let (code, text) = run("BeforeProperty");
        assert_eq!(code, Some(75), "{backend}: {text}");
        assert!(text.contains(FAILED), "{backend}: {text}");
        assert!(
            !text.contains("Property P is violated"),
            "{backend}: {text}"
        );
        let (code, text) = run("BeforeNext");
        assert_eq!(code, Some(14), "{backend}: {text}");
        assert!(text.contains(FAILED), "{backend}: {text}");
        assert_eq!(
            text.matches("Error: The first argument").count(),
            1,
            "{backend}: {text}"
        );
    }
}

/// A `_POSSIBLE` predicate that fails on a state the search meets gives TLC's error and exit
/// code before anything the search would find after it. TLC 2026.11.28: HiddenWitness's W
/// fails on x = 1 before the pruned x = 2 (exit 14); UnknownNext's P fails on x = 1 before
/// Next's Assert (exit 75); EarlyInit's P fails on the initial x = 0 before Inv on x = 1
/// (exit 75)
#[test]
fn a_failing_possible_predicate_comes_before_the_search_verdict() {
    // (spec, exit, what it says, its closing totals, the later failure it hides)
    let cases = [
        (
            "HiddenWitness",
            14,
            &[
                "\"WITNESS\"\nError: The behavior up to this point is:\n",
                "x = 1\n",
            ][..],
            "2 states generated, 1 distinct states found, 0 states left on queue.",
            "Invariant Good is violated",
        ),
        (
            "UnknownNext",
            75,
            &["integer 1, which is not a set\n", "x = 1\n"],
            "2 states generated, 1 distinct states found, 0 states left on queue.",
            "LATE",
        ),
        (
            "EarlyInit",
            75,
            &["the second argument was:\n\"FIRST\"\n"],
            "1 states generated, 0 distinct states found, 0 states left on queue.",
            "Invariant Inv is violated",
        ),
    ];
    for backend in BACKENDS {
        for (spec, exit, says, totals, hidden) in cases {
            let spec = format!("{DIR}/{spec}");
            let out = tlc_on(backend, &repo(), &["-workers", "1", &spec]);
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(exit), "{backend} {spec}: {text}");
            for line in says {
                assert!(text.contains(line), "{backend} {spec}: {line}\n{text}");
            }
            assert!(text.contains(totals), "{backend} {spec}: {text}");
            assert!(!text.contains(hidden), "{backend} {spec}: {text}");
        }
    }
}

/// A `_POSSIBLE` predicate that fails as the search counts it stops the check before the
/// command line's postconditions and its -dumpTrace files. TLC 2026.12.01: ReplayMasked stops
/// on P's Assert at x = 1 (exit 14), with no postcondition evaluated and no dump written, and
/// InitOrdering stops on Inv at x = 0 (exit 12) before P fails on x = 1. Without -fp TLC picks
/// at random the fingerprint P reads, so ReplayMasked is refused
#[test]
fn a_failing_possible_predicate_comes_before_the_postconditions_and_dumps() {
    for backend in BACKENDS {
        let work = workdir(&["ReplayMasked.tla", "ReplayMasked.cfg", "AlwaysFalse.tla"]);
        for extra in [
            &["-postCondition", "AlwaysFalse!Fail"][..],
            &["-dumpTrace", "json", "trace.json"],
        ] {
            for (fp, exit, error) in [
                (
                    &[][..],
                    1,
                    "Error: TLCGet(\"config\").fingerprint: TLC picks its fingerprint polynomial at random",
                ),
                (
                    &["-fp", "0"],
                    14,
                    "Error: The first argument of Assert evaluated to FALSE; the second argument was:\n\
                     \"possible failed first\"\n",
                ),
            ] {
                let args = [&["-workers", "1"][..], fp, extra, &["ReplayMasked"]].concat();
                let out = tlc_on(backend, work.path(), &args);
                let text = stdout(&out);
                assert_eq!(out.status.code(), Some(exit), "{backend} {args:?}: {text}");
                assert!(text.contains(error), "{backend} {args:?}: {text}");
                for later in ["Postcondition Fail", "CounterExample written"] {
                    assert!(!text.contains(later), "{backend} {args:?}: {text}");
                }
                assert!(
                    !work.path().join("trace.json").exists(),
                    "{backend} {args:?}: {text}"
                );
            }
        }
        let out = tlc_on(
            backend,
            &repo(),
            &["-workers", "1", &format!("{DIR}/InitOrdering")],
        );
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {text}");
        assert!(
            text.contains("Error: Invariant Inv is violated by the initial state:\nx = 0\n"),
            "{backend}: {text}"
        );
    }
}

/// Without -seed a search's seed is TLC's random pick, so a spec that reads it is refused;
/// with -seed it reads as TLC's (TLC 2026.12.01: SeedUnset exits 0 under -seed 0, 10 under
/// -seed 5 and, its seed picked at random, 10 without)
#[test]
fn a_seed_tlc_picks_at_random_is_refused() {
    for backend in BACKENDS {
        let run = |args: &[&str]| {
            let spec = format!("{DIR}/SeedUnset");
            let out = tlc_on(
                backend,
                &repo(),
                &[&["-workers", "1"][..], args, &[spec.as_str()]].concat(),
            );
            (out.status.code(), stdout(&out))
        };
        let (code, text) = run(&[]);
        assert_eq!(code, Some(1), "{backend}: {text}");
        assert!(
            text.contains("TLCGet(\"config\").seed: TLC picks its seed at random unless the command line gives one, so the value it reports is not known; give warpspec tlc -seed N"),
            "{backend}: {text}"
        );
        let (code, text) = run(&["-seed", "0"]);
        assert_eq!(code, Some(0), "{backend}: {text}");
        let (code, text) = run(&["-seed", "5"]);
        assert_eq!(code, Some(10), "{backend}: {text}");
        assert!(
            text.contains("Error: The _POSSIBLE predicate P at line 8, col 6 to line 8, col 41 of module SeedUnset was never witnessed.\n"),
            "{backend}: {text}"
        );
    }
}

/// Without -fp TLC picks its fingerprint polynomial at random, so a spec that reads it is
/// refused, while the config record's other fields still read (TLC 2026.11.28: FpDefault
/// exits 0 under -fp 0, 12 under -fp 1 and either without; FpMode exits 0)
#[test]
fn a_fingerprint_tlc_picks_at_random_is_refused() {
    for backend in BACKENDS {
        let run = |args: &[&str], spec: &str| {
            let spec = format!("{DIR}/{spec}");
            let out = tlc_on(
                backend,
                &repo(),
                &[&["-workers", "1"][..], args, &[spec.as_str()]].concat(),
            );
            (out.status.code(), stdout(&out))
        };
        let (code, text) = run(&[], "FpDefault");
        assert_eq!(code, Some(1), "{backend}: {text}");
        assert!(
            text.contains("TLCGet(\"config\").fingerprint: TLC picks its fingerprint polynomial at random unless the command line gives one, so the value it reports is not known; give warpspec tlc -fp N\n"),
            "{backend}: {text}"
        );
        let (code, text) = run(&["-fp", "0"], "FpDefault");
        assert_eq!(code, Some(0), "{backend}: {text}");
        let (code, text) = run(&["-fp", "1"], "FpDefault");
        assert_eq!(code, Some(12), "{backend}: {text}");
        assert!(
            text.contains("Error: Invariant Inv is violated by the initial state:\nx = \"-2699332217222594175\"\n"),
            "{backend}: {text}"
        );
        let (code, text) = run(&[], "FpMode");
        assert_eq!(code, Some(0), "{backend}: {text}");
    }
}

/// -view stops printing the trace at the first state whose VIEW fails to evaluate, with that
/// error, and the violation's exit code stands (TLC 2026.11.28 prints state 1 as `1`, then
/// `The second argument of \div is 0.`, exit 12)
#[test]
fn view_printing_stops_at_a_state_whose_view_fails() {
    for backend in [None, Some("interp"), Some("jit")] {
        let spec = format!("{DIR}/BadView");
        for options in [&["-view"][..], &["-view", "-difftrace"]] {
            let args = [&["-workers", "1"][..], options, &[spec.as_str()]].concat();
            let out = match backend {
                Some(b) => tlc_on(b, &repo(), &args),
                None => tlc(&args),
            };
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(12), "{backend:?}: {text}");
            assert!(
                text.contains("Error: Invariant Inv is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n1\nError: TLC threw an unexpected exception.\nThis was probably caused by an error in the spec or model.\nSee the User Output or TLC Console for clues to what happened.\nThe exception was a tlc2.tool.EvalException\n: The second argument of \\div is 0.\n"),
                "{backend:?}: {text}"
            );
            assert!(
                text.contains(
                    "2 states generated, 1 distinct states found, 0 states left on queue.\n"
                ),
                "{backend:?}: {text}"
            );
            assert!(!text.contains("State 2:"), "{backend:?}: {text}");
            assert!(!text.contains("x = 0"), "{backend:?}: {text}");
        }
    }
}

/// A -dumpTrace whose file Java cannot open is TLC's POSTCONDITION that writes it failing,
/// which stops the dumps and POSTCONDITIONs after it; the json dump makes the directories
/// its path names, the tla one does not (TLC 2026.11.28)
#[test]
fn a_dump_that_cannot_be_written_stops_the_rest() {
    let json_failed = "\n\nError: Evaluating postcondition _JsonTrace at line 11, col 5 to line 15, col 63 of module _JsonTrace failed.\nAttempted to apply the operator overridden by the Java method\npublic static synchronized tlc2.value.impl.BoolValue tlc2.overrides.Json.serialize(tlc2.value.impl.StringValue,tlc2.value.impl.Value) throws java.io.IOException,\nbut it produced the following error:\n";
    let tla_false = "\n\nError: Postcondition _TLAPlusCounterExample at line 19, col 5 to line 28, col 75 of module _TLAPlusCounterExample is false.\n";
    for backend in BACKENDS {
        // the dumps, TLC's error for the first, and what is left unwritten
        let cases: [(&[&str], String, &[&str]); 4] = [
            (
                &["json", "blocked/trace.json", "tla", "next.tla"],
                format!("{json_failed}blocked/trace.json (Not a directory)\n"),
                &["next.tla"],
            ),
            (
                &["tla", "blocked/trace.tla", "json", "next.json"],
                tla_false.to_string(),
                &["next.json"],
            ),
            (
                &["json", "adir"],
                format!("{json_failed}adir (Is a directory)\n"),
                &[],
            ),
            (
                &["tla", "missing/trace.tla"],
                tla_false.to_string(),
                &["missing"],
            ),
        ];
        for (dumps, error, unwritten) in cases {
            let work = workdir(&["DumpStops.tla", "DumpStops.cfg", "DumpStopsOps.tla"]);
            std::fs::write(work.path().join("blocked"), "").expect("write a file");
            std::fs::create_dir(work.path().join("adir")).expect("make a directory");
            let mut args = vec!["-workers", "1"];
            for d in dumps.chunks(2) {
                args.extend(["-dumpTrace", d[0], d[1]]);
            }
            args.extend(["-postCondition", "DumpStopsOps!Later", "DumpStops"]);
            let out = tlc_on(backend, work.path(), &args);
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(12), "{backend} {dumps:?}: {text}");
            assert!(
                text.contains(&format!("x = 1{error}")),
                "{backend} {dumps:?}: {text}"
            );
            assert!(
                !text.contains("LATER POSTCONDITION"),
                "{backend} {dumps:?}: {text}"
            );
            assert!(
                !text.contains("CounterExample written"),
                "{backend} {dumps:?}: {text}"
            );
            for f in unwritten {
                assert!(!work.path().join(f).exists(), "{backend} {dumps:?}: {f}");
            }
        }
        // the json dump makes its directory
        let work = workdir(&["DumpStops.tla", "DumpStops.cfg", "DumpStopsOps.tla"]);
        let args = [
            "-workers",
            "1",
            "-dumpTrace",
            "json",
            "missing/trace.json",
            "-postCondition",
            "DumpStopsOps!Later",
            "DumpStops",
        ];
        let out = tlc_on(backend, work.path(), &args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {text}");
        assert!(
            text.contains(
                "x = 1\n\n\"CounterExample written: missing/trace.json\"\n\"LATER POSTCONDITION\"\n"
            ),
            "{backend}: {text}"
        );
        assert!(
            work.path().join("missing/trace.json").is_file(),
            "{backend}"
        );
    }
}

/// TLC holds each format's file in one CONSTANT, so a format given twice writes its last
/// file at each place, and announces it each time (TLC 2026.11.28)
#[test]
fn a_format_dumped_twice_writes_its_last_file_at_each_place() {
    for backend in BACKENDS {
        // the arguments, the lines announcing the files, and the files written and not
        type Case<'a> = (&'a [&'a str], &'a str, &'a [&'a str], &'a [&'a str]);
        let cases: [Case; 2] = [
            (
                &[
                    "-dumpTrace",
                    "json",
                    "first.json",
                    "-postCondition",
                    "DumpStopsOps!Later",
                    "-dumpTrace",
                    "json",
                    "last.json",
                ],
                "\"CounterExample written: last.json\"\n\"LATER POSTCONDITION\"\n\"CounterExample written: last.json\"\n",
                &["last.json"],
                &["first.json"],
            ),
            (
                &[
                    "-dumpTrace",
                    "json",
                    "a.json",
                    "-dumpTrace",
                    "tla",
                    "b.tla",
                    "-dumpTrace",
                    "json",
                    "c.json",
                ],
                "\"CounterExample written: c.json\"\n\"CounterExample written: b.tla\"\n\"CounterExample written: c.json\"\n",
                &["c.json", "b.tla"],
                &["a.json"],
            ),
        ];
        for (dumps, lines, written, unwritten) in cases {
            let work = workdir(&["DumpStops.tla", "DumpStops.cfg", "DumpStopsOps.tla"]);
            let args = [&["-workers", "1"][..], dumps, &["DumpStops"]].concat();
            let out = tlc_on(backend, work.path(), &args);
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(12), "{backend} {dumps:?}: {text}");
            assert!(
                text.contains(&format!("x = 1\n\n{lines}")),
                "{backend} {dumps:?}: {text}"
            );
            assert_eq!(
                text.matches("CounterExample written").count(),
                lines.matches("CounterExample written").count(),
                "{backend} {dumps:?}: {text}"
            );
            for f in written {
                assert!(work.path().join(f).is_file(), "{backend} {dumps:?}: {f}");
            }
            for f in unwritten {
                assert!(!work.path().join(f).exists(), "{backend} {dumps:?}: {f}");
            }
        }
    }
}

/// After a breadth-first search whose liveness check failed, the POSTCONDITIONs read the
/// finished search's counts (TLC 2026.11.28)
#[test]
fn postconditions_read_the_counts_after_a_liveness_violation() {
    for backend in BACKENDS {
        let args = ["-workers", "1", "tests/specs/tlc/PostLiveStats"];
        let out = tlc_on(backend, &repo(), &args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(13), "{backend}: {text}");
        let after = text.split_once("Back to state").map(|(_, t)| t);
        assert!(
            after.is_some_and(|t| t.contains("\n\n3\n2\n")),
            "{backend}: {text}"
        );
    }
}

/// `-view` prints a record built through an operator with parameters in the order the
/// operator builds it (TLC 2026.11.28)
#[test]
fn view_prints_through_operators_with_parameters() {
    let out = tlc(&["-workers", "1", "-view", "tests/specs/tlc/ParamView"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(12), "{text}");
    assert_eq!(
        behavior(&text),
        "State 1: <Initial predicate>\n[z |-> 0, a |-> 1]\n\
         State 2: <Next>\n[z |-> 1, a |-> 1]\n\
         State 3: <Next>\n[z |-> 2, a |-> 1]\n"
    );
}

/// `-view` prints each element of a VIEW's tuple as the IF, CASE or LET branch TLC evaluated
/// builds it, a record's fields in the order it lists them (TLC 2026.11.28)
#[test]
fn view_prints_the_branch_the_view_took() {
    for (cfg, states) in [
        (
            "ViewBranchesByIf.cfg",
            [
                "[z |-> 0, a |-> 0]",
                "[z |-> 1, a |-> 1]",
                "[z |-> 1, a |-> 2]",
            ],
        ),
        (
            "ViewBranchesByCase.cfg",
            [
                "[z |-> 0, a |-> 0]",
                "[y |-> 1, b |-> 1]",
                "[y |-> 2, b |-> 1]",
            ],
        ),
        (
            "ViewBranchesByLet.cfg",
            [
                "[q |-> 0, c |-> [z |-> 0, a |-> 0]]",
                "[z |-> 1, a |-> 1]",
                "[z |-> 2, a |-> 2]",
            ],
        ),
    ] {
        let args = [
            "-workers",
            "1",
            "-view",
            "-config",
            cfg,
            "tests/specs/tlc/ViewBranches",
        ];
        let out = tlc(&args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(12), "{cfg}: {text}");
        let expected = format!(
            "State 1: <Initial predicate>\n/\\ x = {}\n\nState 2: <Next>\n/\\ x = {}\n\nState 3: <Next>\n/\\ x = {}\n\n",
            states[0], states[1], states[2]
        );
        assert_eq!(behavior(&text), expected, "{cfg}: {text}");
    }
}

/// TLC evaluates a -postCondition operator with its parameters unbound, which fails only
/// where it reads one (TLC 2026.11.28)
#[test]
fn postcondition_parameters_fail_only_when_read() {
    for backend in BACKENDS {
        let args = [
            "-workers",
            "1",
            "-postCondition",
            "ArgOps!P",
            "tests/specs/tlc/ArgUnused",
        ];
        let out = tlc_on(backend, &repo(), &args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {text}");
    }
}

/// `-userFile` writes what Print and PrintT print to the file, startup's included, and
/// nothing of it to stdout, as TLC does
#[test]
fn user_file_takes_the_prints() {
    let work = tempfile::tempdir().expect("a temporary directory");
    let file = work.path().join("user.txt");
    std::fs::write(&file, "stale\n").expect("write the stale file");
    let out = tlc(&[
        "-workers",
        "1",
        "-userFile",
        file.to_str().expect("a UTF-8 path"),
        "-postCondition",
        "PostChecks!Says",
        "tests/specs/tlc/PostOp",
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(
        !text.contains("\"checks\"") && !text.contains("\"cfg\""),
        "{text}"
    );
    assert_eq!(
        std::fs::read_to_string(&file).expect("the user file"),
        "\"checks\"\n\"checks\"\n\"cfg\"\n"
    );
    let out = tlc(&["-userFile"]);
    assert_eq!(out.status.code(), Some(1));
    assert!(
        stdout(&out).contains("Error: Error: need to specify the full qualified file.\n"),
        "{}",
        stdout(&out)
    );
    // TLC creates, and so truncates, every -userFile, and prints to the last
    let (first, last) = (work.path().join("first.txt"), work.path().join("last.txt"));
    std::fs::write(&first, "stale\n").expect("write the stale file");
    std::fs::write(&last, "stale\n").expect("write the stale file");
    let out = tlc(&[
        "-workers",
        "1",
        "-userFile",
        first.to_str().expect("a UTF-8 path"),
        "-userFile",
        last.to_str().expect("a UTF-8 path"),
        "-postCondition",
        "PostChecks!Says",
        "tests/specs/tlc/PostOp",
    ]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    assert_eq!(std::fs::read_to_string(&first).expect("the first file"), "");
    assert_eq!(
        std::fs::read_to_string(&last).expect("the last file"),
        "\"checks\"\n\"checks\"\n\"cfg\"\n"
    );
    // a command that stops before it runs, on its options or on what warpspec refuses to
    // run, leaves the file untouched
    for (args, exit) in [
        (&["-userFile", "FILE", "-bogus"][..], 1),
        (&["-bogus", "-userFile", "FILE"][..], 1),
        (&["-userFile", "FILE", "-help"][..], 0),
        (&["-userFile", "FILE", "-continue", "-view"][..], 1),
    ] {
        std::fs::write(&first, "stale\n").expect("write the stale file");
        let path = first.to_str().expect("a UTF-8 path");
        let args: Vec<&str> = args
            .iter()
            .map(|a| if *a == "FILE" { path } else { a })
            .chain(["tests/specs/tlc/PostOp"])
            .collect();
        let out = tlc(&args);
        assert_eq!(out.status.code(), Some(exit), "{args:?}: {}", stdout(&out));
        assert_eq!(
            std::fs::read_to_string(&first).expect("the user file"),
            "stale\n",
            "{args:?}"
        );
    }
    let missing = work.path().join("no/such/dir/user.txt");
    let out = tlc(&[
        "-userFile",
        missing.to_str().expect("a UTF-8 path"),
        "tests/specs/tlc/PostOp",
    ]);
    assert_eq!(out.status.code(), Some(1));
    assert!(
        stdout(&out).contains("Error: Failed to create user output log file.\n"),
        "{}",
        stdout(&out)
    );
}

/// Startup can write to an earlier log or to the same file as the active log.
/// The active log starts at byte zero without truncating the model's write
#[test]
fn startup_writes_survive_the_first_user_file_print() {
    for (logs, model_bytes, log_bytes) in [
        (&["user.json"][..], "2\n]", "2\n]"),
        (&["user.json", "./user.json"][..], "2\n]", "2\n]"),
        (&["user.json", "out.log"][..], "[1]", "2\n"),
    ] {
        for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
            let work = workdir(&["LogOverwrite.tla", "LogOverwrite.cfg"]);
            let model = work.path().join("user.json");
            if logs.len() > 1 {
                std::fs::write(&model, "previous log").unwrap();
            }
            let mut args = vec!["-tool", "-workers", "1"];
            for log in logs {
                args.extend(["-userFile", log]);
            }
            args.push("LogOverwrite");
            let out = tlc_on(backend, work.path(), &args);
            let f = frames(&stdout(&out));
            assert_eq!(out.status.code(), Some(0), "{backend}: {f:#?}");
            assert!(
                f.contains(&(
                    2199,
                    0,
                    "2 states generated, 1 distinct states found, 0 states left on queue.".into()
                )),
                "{f:#?}"
            );
            assert_eq!(
                std::fs::read_to_string(model).unwrap(),
                model_bytes,
                "{backend}"
            );
            assert_eq!(
                std::fs::read_to_string(work.path().join(logs.last().unwrap())).unwrap(),
                log_bytes,
                "{backend}"
            );
        }
    }
}

/// A startup process sees empty logs and writes independently of the print cursor
#[cfg(unix)]
#[test]
fn a_startup_process_can_write_the_user_log_before_prints() {
    for (print, expected) in [("", "hello\n"), ("ASSUME PrintT(2)", "2\nllo\n")] {
        let work = tempfile::tempdir().unwrap();
        let dir = work.path();
        let module = format!(
            r#"---- MODULE M ----
EXTENDS TLC, IOUtils
VARIABLE x
ASSUME IOExec(<<"sh", "-c", "test ! -s first.log && echo hello > u.log">>).exitValue = 0
{print}
Init == x = 0
Next == UNCHANGED x
====
"#
        );
        std::fs::write(dir.join("M.tla"), module).unwrap();
        std::fs::write(dir.join("M.cfg"), "INIT Init\nNEXT Next\n").unwrap();
        let first = dir.join("first.log");
        let last = dir.join("u.log");
        let seed = || {
            std::fs::write(&first, "old first").unwrap();
            std::fs::write(&last, "old last").unwrap();
        };
        let args = ["-tool", "-userFile", "first.log", "-userFile", "u.log", "M"];
        let verify = |out: Output| {
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(0), "{text}");
            assert!(
                text.contains(
                    "2 states generated, 1 distinct states found, 0 states left on queue."
                ),
                "{text}"
            );
            assert_eq!(std::fs::read(&first).unwrap(), b"");
            assert_eq!(std::fs::read(&last).unwrap(), expected.as_bytes());
        };
        if let Some(cp) = tlc_with_community_modules() {
            seed();
            verify(tlc_from(&cp, dir, &dir.join("meta"), &args));
        }
        for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
            seed();
            let refused = tlc_on(backend, dir, &[&["-dfid", "1"][..], &args].concat());
            assert_tool_decline(&refused, "DFID needs a depth of at least two states");
            assert_eq!(std::fs::read(&first).unwrap(), b"old first");
            assert_eq!(std::fs::read(&last).unwrap(), b"old last");
            verify(tlc_on(backend, dir, &args));
        }
    }
}

/// The counterexample's states, from `The behavior up to this point is:` to the totals,
/// without the action's location TLC gives and warpspec does not
fn behavior(text: &str) -> String {
    let tail = text
        .split_once("The behavior up to this point is:\n")
        .map_or(text, |(_, t)| t);
    let states = tail.split(" states generated").next().unwrap_or(tail);
    // up to the line of the totals, keeping the newline that ends the states
    let states = states.rfind('\n').map_or("", |i| &states[..=i]);
    states
        .lines()
        .map(|l| match (l.find(" line "), l.rfind('>')) {
            (Some(at), Some(end)) if at < end => format!("{}{}\n", &l[..at], &l[end..]),
            _ => format!("{l}\n"),
        })
        .collect()
}

/// `-view` prints a record the VIEW builds with its fields in the VIEW's order, as `java
/// tlc2.TLC -workers 1` prints them, and stops rather than guess which constant TLC names
#[test]
fn view_prints_constants_and_records_as_tlc_does() {
    let args = |cfg: &str| {
        tlc(&[
            "-workers",
            "1",
            "-view",
            "-config",
            cfg,
            "tests/specs/tlc/ViewConsts",
        ])
    };
    let run = |cfg: &str| {
        let out = args(cfg);
        assert_eq!(out.status.code(), Some(12), "{cfg}: {}", stdout(&out));
        behavior(&stdout(&out))
    };
    // Tuple is <<B, A, y, x>>: TLC names one of B and A on its first line, picked by SANY's
    // internal node ids, so the counterexample is not printed
    let out = args("ViewConstsTuple.cfg");
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(
        text.contains("VIEW Tuple reads the constants B, A") && !text.contains("State 1:"),
        "{text}"
    );
    assert_eq!(
        run("ViewConstsRec.cfg"),
        "State 1: <Initial predicate>\n[yCopy |-> 17, xCopy |-> 0, const |-> 6, nested |-> [z |-> 1, a |-> 7]]\n\
         State 2: <Next>\n[yCopy |-> 17, xCopy |-> 1, const |-> 6, nested |-> [z |-> 1, a |-> 7]]\n\
         State 3: <Next>\n[yCopy |-> 17, xCopy |-> 2, const |-> 6, nested |-> [z |-> 1, a |-> 7]]\n"
    );
    // a LET's tuple prints as itself, and each record as the branch TLC took builds it
    assert_eq!(
        run("ViewConstsLet.cfg"),
        "State 1: <Initial predicate>\n<<7, 6, 17, 0>>\n\
         State 2: <Next>\n<<7, 6, 17, 1>>\n\
         State 3: <Next>\n<<7, 6, 17, 2>>\n"
    );
    assert_eq!(
        run("ViewConstsBranch.cfg"),
        "State 1: <Initial predicate>\n[z |-> 0, a |-> 7]\n\
         State 2: <Next>\n[q |-> 1, b |-> 17]\n\
         State 3: <Next>\n[q |-> 2, b |-> 17]\n"
    );
    assert_eq!(
        run("ViewConstsArms.cfg"),
        "State 1: <Initial predicate>\n[y |-> 0, b |-> 7]\n\
         State 2: <Next>\n[z |-> 1, a |-> 6]\n\
         State 3: <Next>\n[y |-> 2, b |-> 7]\n"
    );
}

/// `-view` prints each state of a counterexample as the cfg's VIEW of it: a tuple of as many
/// values as the VIEW names variables as those variables, in the order the spec declares
/// them, and any other value bare, with no blank line after it; an ALIAS prints them instead,
/// and `-difftrace` diffs the states it does not print whole over their variables. As `java
/// tlc2.TLC -workers 1` prints them
#[test]
fn view_prints_the_states_as_tlc_does() {
    let run = |args: &[&str]| {
        let args = [
            &["-workers", "1", "-view"][..],
            args,
            &["tests/specs/tlc/ViewTrace"],
        ]
        .concat();
        let out = tlc(&args);
        assert_eq!(out.status.code(), Some(12), "{args:?}: {}", stdout(&out));
        stdout(&out)
    };
    assert_eq!(
        behavior(&run(&["-config", "ViewTraceRec.cfg"])),
        "State 1: <Initial predicate>\n[a |-> 0, b |-> 1]\n\
         State 2: <Next>\n[a |-> 1, b |-> 1]\n\
         State 3: <Next>\n[a |-> 2, b |-> 1]\n"
    );
    // Swapped is <<y, x>>, whose values TLC names x and y in their declared order
    assert_eq!(
        behavior(&run(&["-config", "ViewTraceSwapped.cfg"])),
        "State 1: <Initial predicate>\n/\\ x = 1\n/\\ y = 0\n\n\
         State 2: <Next>\n/\\ x = 1\n/\\ y = 1\n\n\
         State 3: <Next>\n/\\ x = 1\n/\\ y = 2\n\n"
    );
    assert_eq!(
        behavior(&run(&["-config", "ViewTraceAlias.cfg"])),
        "State 1: <Initial predicate>\n/\\ x = 0\n/\\ sum = 1\n\n\
         State 2: <Next>\n/\\ x = 1\n/\\ sum = 2\n\n\
         State 3: <Next>\n/\\ x = 2\n/\\ sum = 3\n\n"
    );
    assert_eq!(
        behavior(&run(&["-difftrace", "-config", "ViewTraceRec.cfg"])),
        "State 1: <Initial predicate>\n[a |-> 0, b |-> 1]\n\
         State 2: <Next>\n/\\ x = 1\n\n\
         State 3: <Next>\n[a |-> 2, b |-> 1]\n"
    );
    let frames = framed(&run(&["-tool", "-config", "ViewTraceRec.cfg"]));
    assert_eq!(
        steps(&frames),
        [
            "1: <Initial predicate>\n[a |-> 0, b |-> 1]",
            "2: <Next>\n[a |-> 1, b |-> 1]",
            "3: <Next>\n[a |-> 2, b |-> 1]",
        ]
    );
    // a violating initial state prints inside TLC's message, as bare as in a trace
    let init = |args: &[&str]| {
        let args = [
            &["-workers", "1", "-view"][..],
            args,
            &["-config", "ViewTraceInit.cfg", "tests/specs/tlc/ViewTrace"],
        ]
        .concat();
        let out = tlc(&args);
        assert_eq!(out.status.code(), Some(12), "{args:?}: {}", stdout(&out));
        stdout(&out)
    };
    assert!(
        init(&[]).contains(
            "Error: Invariant Low is violated by the initial state:\n[a |-> 0, b |-> 1]\nFinished in "
        ),
        "{}",
        init(&[])
    );
    assert!(
        framed(&init(&["-tool"])).contains(&(
            2107,
            1,
            "Invariant Low is violated by the initial state:\n[a |-> 0, b |-> 1]".to_string()
        )),
        "{}",
        init(&["-tool"])
    );
    // without -view the trace prints the variables
    let out = tlc(&[
        "-workers",
        "1",
        "-config",
        "ViewTraceRec.cfg",
        "tests/specs/tlc/ViewTrace",
    ]);
    assert!(
        behavior(&stdout(&out))
            .starts_with("State 1: <Initial predicate>\n/\\ x = 0\n/\\ y = 1\n\n"),
        "{}",
        stdout(&out)
    );

    // a function constructor over `1..n` is not a TLC TupleValue, so `-view` prints it on
    // one line (`<<0, 1>>`) rather than per-variable lines (`/\ x = 0`); mixed IF branches
    // keep the distinction per state (TLC 2026.11.28, exit 12)
    let work = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        work.path().join("ViewBadHead.tla"),
        "---- MODULE ViewBadHead ----\n\
         EXTENDS Naturals\n\
         VARIABLES x, y\n\
         Init == /\\ x = 0 /\\ y = 1\n\
         Next == /\\ x' = x + 1 /\\ UNCHANGED y\n\
         Inv == x < 2\n\
         V == [k \\in {1, 2} |-> IF k = 1 THEN x ELSE y]\n\
         Mixed == IF x = 0 THEN <<x, y>> ELSE [k \\in {1, 2} |-> IF k = 1 THEN x ELSE y]\n\
         ====\n",
    )
    .unwrap();
    std::fs::write(
        work.path().join("ViewBadHead.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW V\n",
    )
    .unwrap();
    std::fs::write(
        work.path().join("Mixed.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nVIEW Mixed\n",
    )
    .unwrap();
    let out = tlc_in(
        work.path(),
        &["-workers", "1", "-coverage", "1", "-view", "ViewBadHead"],
    );
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(12), "{text}");
    assert!(
        behavior(&text).starts_with(
            "State 1: <Initial predicate>\n<<0, 1>>\n\
             State 2: <Next>\n<<1, 1>>\n\
             State 3: <Next>\n<<2, 1>>\n"
        ),
        "{text}"
    );
    assert!(!text.contains("/\\ x = 0"), "{text}");
    assert!(
        text.contains("3 states generated, 3 distinct states found, 0 states left on queue.\n"),
        "{text}"
    );
    let out = tlc_in(
        work.path(),
        &[
            "-workers",
            "1",
            "-view",
            "-config",
            "Mixed.cfg",
            "ViewBadHead",
        ],
    );
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(12), "{text}");
    assert_eq!(
        behavior(&text),
        "State 1: <Initial predicate>\n/\\ x = 0\n/\\ y = 1\n\n\
         State 2: <Next>\n<<1, 1>>\n\
         State 3: <Next>\n<<2, 1>>\n",
        "{text}"
    );
}

/// Specs TLC stops on, or checks, in a way warpspec cannot reproduce, which it refuses as
/// unsupported rather than check: a call the cfg's substitution makes endless, `AssertError`,
/// whose Java catches its argument's error and compares the words, and a `TLCGet` key warpspec
/// does not compute before checking
#[test]
fn refuses_errors_it_cannot_reproduce() {
    for (cfg, spec, want) in [
        (
            "CyclicRedefine",
            "CyclicRedefine",
            "evaluation recursed deeper than the interpreter allows",
        ),
        (
            "AssertErrorArg",
            "AssertErrorArg",
            "TLCExt!AssertError over an error the interpreter words as",
        ),
        (
            "TLCGetUndefinedRevision",
            "TLCGetUndefined",
            "TLCGet(\"revision\")",
        ),
    ] {
        let path = format!("tests/specs/tlc/{spec}");
        let out = check(&["-config", &format!("{cfg}.cfg"), &path]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{cfg}: {v}");
        assert_eq!(v["result"], "stopped", "{cfg}: {v}");
        let message = v["error"]["message"].as_str().unwrap_or_default();
        assert!(message.contains(want), "{cfg}: {v}");
    }
}

/// A cfg's substitutions do not chain: `K <- Len` calls the Sequences module's `Len` even where
/// the cfg replaces `Len` too, so the invariant, which holds only of the replacement, fails on
/// the initial state (TLC 2026.11.28: exit 12)
#[test]
fn a_substitute_the_cfg_replaces_too_keeps_its_own_definition() {
    for case in ["rhs_cfg_value", "rhs_scoped_override"] {
        let path = format!("tests/specs/tlc/cases/{case}/M");
        let out = check(&["-config", "M.cfg", &path]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{case}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{case}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 1, "{case}: {v}");
        assert_eq!(trace[0]["vars"], serde_json::json!({"x": 0}), "{case}: {v}");
    }
}

/// DFID evaluates Init before expanding a state, even for heterogeneous sets
#[test]
fn dfid_reports_the_initial_set_comparison_error() {
    let work = tempfile::tempdir().expect("a temporary directory");
    std::fs::write(
        work.path().join("GenStop.tla"),
        "---- MODULE GenStop ----\nEXTENDS Naturals, Sequences\nVARIABLE x\n\
         Init == x \\in {<<{1}, {1, 2}>>, <<{{1}}, {}>>}\nNext == x' = SubSeq(x, 1, 1)\n====\n",
    )
    .expect("write the spec");
    std::fs::write(work.path().join("GenStop.cfg"), "INIT Init\nNEXT Next\n")
        .expect("write the cfg");
    let out = tlc_in(work.path(), &["-dfid", "3", "GenStop.tla"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(75), "{text}");
    assert!(
        text.contains("Error: Attempted to compare set {1} with integer 1\n"),
        "{text}"
    );
    assert!(
        text.contains("\n0 states generated, 0 distinct states found.\n"),
        "{text}"
    );
    assert!(!text.contains("State 1:"), "{text}");
}

/// TLC says which level its depth-first search starts before anything it evaluates there prints,
/// with `-tool` too, and the prints of the states it checks again come after the next level's
/// start. The compilers refuse the prints before they show a level
#[test]
fn dfid_starts_each_level_before_its_prints() {
    let work = tempfile::tempdir().expect("a temporary directory");
    std::fs::write(
        work.path().join("Levels.tla"),
        "---- MODULE Levels ----\nEXTENDS Naturals, TLC\nVARIABLE x\n\
         Init == x = 0 /\\ PrintT(\"init\")\n\
         Next == x < 3 /\\ PrintT(<<\"next\", x>>) /\\ x' = x + 1\n\
         Below == PrintT(<<\"inv\", x>>) /\\ x < 2\n====\n",
    )
    .expect("write the spec");
    let steps = "INIT Init\nNEXT Next\n";
    for (cfg, checks) in [("Levels.cfg", ""), ("Below.cfg", "INVARIANT Below\n")] {
        std::fs::write(work.path().join(cfg), format!("{steps}{checks}")).expect("write the cfg");
    }
    let init = "Finished computing initial states: 1 states generated, with 1 of them distinct.";
    let two = "Starting level 2: 1 states generated, 1 distinct states found.";
    let three = "Starting level 3: 2 states generated, 2 distinct states found.";
    let totals = "4 states generated, 3 distinct states found.";
    let passes = [
        r#""init""#,
        init,
        two,
        r#"<<"next", 0>>"#,
        three,
        r#"<<"next", 0>>"#,
        r#"<<"next", 1>>"#,
        totals,
    ];
    let fails = [
        r#""init""#,
        r#"<<"inv", 0>>"#,
        init,
        two,
        r#"<<"next", 0>>"#,
        r#"<<"inv", 1>>"#,
        three,
        r#"<<"next", 0>>"#,
        r#"<<"next", 1>>"#,
        r#"<<"inv", 2>>"#,
        totals,
    ];
    let shown = |text: &str| -> Vec<String> {
        let told = |l: &&str| {
            l.starts_with(['"', '<'])
                || l.starts_with("Finished computing")
                || l.starts_with("Starting level")
                || l.ends_with("distinct states found.")
        };
        text.lines().filter(told).map(String::from).collect()
    };
    for (cfg, depth, exit, want) in [
        ("Levels.cfg", "3", 0, &passes[..]),
        ("Below.cfg", "9", 12, &fails[..]),
    ] {
        for form in [&[][..], &["-tool"]] {
            let args = [&["-config", cfg, "-dfid", depth], form, &["Levels"]].concat();
            for backend in ["interp", "auto"] {
                let out = tlc_on(backend, work.path(), &args);
                let text = stdout(&out);
                assert_eq!(
                    out.status.code(),
                    Some(exit),
                    "{args:?} on {backend}: {text}"
                );
                assert_eq!(shown(&text), want, "{args:?} on {backend}: {text}");
            }
            for backend in BACKENDS {
                let out = tlc_on(backend, work.path(), &args);
                let text = stdout(&out);
                assert_eq!(out.status.code(), Some(1), "{args:?} on {backend}: {text}");
                assert!(
                    text.contains("unsupported effect: the compilation is granted no effects"),
                    "{args:?} on {backend}: {text}"
                );
                assert!(shown(&text).is_empty(), "{args:?} on {backend}: {text}");
            }
        }
    }
}

/// Under the cfg's VIEW, `warpspec tlc` checks in one worker's queue order, as TLC's default of
/// one worker does, whether `-workers 1` is given or not: TLC 2026.11.28 passes
/// ViewSharedFrontier with 4 states generated and 3 distinct, reports ViewFrontierFail's Inv
/// violated (exit 12) with its totals where it stopped, after x = 1's successor (1, 1), and
/// stops on the error evaluating A on ViewInitRank's x = 0 (exit 75)
#[test]
fn a_view_checks_in_one_workers_order() {
    let cases: [(&str, i32, &[&str]); 3] = [
        (
            "ViewSharedFrontier",
            0,
            &["4 states generated, 3 distinct states found"],
        ),
        (
            "ViewFrontierFail",
            12,
            &[
                "Error: Invariant Inv is violated.",
                "3 states generated, 3 distinct states found, 1 states left on queue.",
                "The depth of the complete state graph search is 2.",
            ],
        ),
        (
            "ViewInitRank",
            75,
            &[
                "Error: The second argument of \\div is 0.",
                "1 states generated, 1 distinct states found, 1 states left on queue.",
            ],
        ),
    ];
    for (name, exit, lines) in cases {
        let spec = format!("tests/specs/{name}");
        for workers in [&[][..], &["-workers", "1"]] {
            let out = tlc(&[workers, &[spec.as_str()]].concat());
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(exit), "{name} {workers:?}:\n{text}");
            for line in lines {
                assert!(text.contains(line), "{name} {workers:?}: {line}\n{text}");
            }
            assert!(
                text.contains("with 1 worker on the CPU"),
                "{name} {workers:?}:\n{text}"
            );
        }
    }
}

/// TLC's jar, when it is at hand
fn tlc_jar() -> Option<PathBuf> {
    let jar = std::env::var_os("TLA2TOOLS_JAR")
        .map(PathBuf::from)
        .unwrap_or_else(|| repo().join("tools/tla2tools.jar"));
    let java = Command::new("java").arg("-version").output();
    (jar.is_file() && java.is_ok_and(|o| o.status.success())).then_some(jar)
}

#[test]
fn the_codes_are_tlcs() {
    let Some(jar) = tlc_jar() else {
        eprintln!("skipped: no TLC (set TLA2TOOLS_JAR, or put tla2tools.jar in tools/) or no java");
        return;
    };
    let meta = tempfile::tempdir().expect("a temporary directory");
    let cases: Vec<&Case> = CASES
        .iter()
        .chain(CONTINUE_CASES)
        .chain(TABLEAU_CASES)
        .chain(TABLEAU_PRINT_CASES)
        .collect();
    for batch in cases.chunks(AT_ONCE) {
        codes_are_tlcs(&jar, meta.path(), batch);
    }
}

fn codes_are_tlcs(jar: &Path, meta: &Path, cases: &[&Case]) {
    std::thread::scope(|s| {
        let runs: Vec<_> = cases
            .iter()
            .map(|&c| {
                s.spawn(move || {
                    let dir = meta.join(c.args.join("_").replace('/', "-"));
                    let out = Command::new("java")
                        .arg("-cp")
                        .arg(jar)
                        // without -noGenerateSpecTE TLC writes trace specs beside the fixtures
                        .args(["tlc2.TLC", "-noGenerateSpecTE", "-workers", "1", "-metadir"])
                        .arg(&dir)
                        .args(c.args)
                        .current_dir(repo())
                        .output()
                        .expect("run TLC");
                    (c, out)
                })
            })
            .collect();
        for run in runs {
            let (c, out) = run.join().expect("TLC finished");
            assert_eq!(
                out.status.code(),
                Some(c.exit),
                "TLC {:?}: {}",
                c.args,
                stdout(&out)
            );
        }
    });
}

/// A simulation that finds a failure closes with TLC's totals as one that passes does: under
/// -tool its progress report, then the states generated and the seed
#[test]
fn a_failed_simulation_closes_with_tlcs_totals() {
    let args = [
        "-tool",
        "-simulate",
        "num=5",
        "-depth",
        "5",
        "-seed",
        "1",
        "-config",
        "CounterInvariant.cfg",
        "tests/specs/tlc/Counter",
    ];
    let ours = tlc(&args);
    assert_eq!(ours.status.code(), Some(12));
    let f = frames(&stdout(&ours));
    let tail = &codes(&f)[f.len() - 6..];
    assert_eq!(tail, [2217, 2217, 2217, 2209, 2210, 2186], "{f:#?}");
    let totals = |f: &[(u16, u8, String)]| {
        f.iter()
            .find(|(c, ..)| *c == 2210)
            .map(|(.., t)| t.lines().nth(1).unwrap_or_default().to_string())
    };
    assert_eq!(
        totals(&f).as_deref(),
        Some("Simulation using seed 1 and aril 0")
    );

    let Some(jar) = tlc_jar() else {
        eprintln!(
            "skipped TLC's side: no TLC (set TLA2TOOLS_JAR, or put tla2tools.jar in tools/) or no java"
        );
        return;
    };
    let meta = tempfile::tempdir().expect("a temporary directory");
    let out = Command::new("java")
        .arg("-cp")
        .arg(jar)
        .args(["tlc2.TLC", "-noGenerateSpecTE", "-workers", "1", "-metadir"])
        .arg(meta.path())
        .args(args)
        .current_dir(repo())
        .output()
        .expect("run TLC");
    assert_eq!(out.status.code(), Some(12), "{}", stdout(&out));
    // TLC writes SANY's lines outside any frame, which only its own output may
    let mut inside = false;
    let framed: String = stdout(&out)
        .lines()
        .filter(|l| {
            if l.starts_with("@!@!@STARTMSG ") {
                inside = true;
            }
            let keep = inside;
            if l.starts_with("@!@!@ENDMSG ") {
                inside = false;
            }
            keep
        })
        .map(|l| format!("{l}\n"))
        .collect();
    let theirs = frames(&framed);
    // TLC's reporter thread may add one more progress report, so compare the totals in order
    let closing = |f: &[(u16, u8, String)]| -> Vec<u16> {
        codes(f)
            .into_iter()
            .skip_while(|c| *c != 2121)
            .filter(|c| [2209, 2210, 2186].contains(c))
            .collect()
    };
    let theirs_closing = closing(&theirs);
    assert!(
        theirs_closing.starts_with(&[2209, 2210]),
        "TLC closed with {theirs_closing:?}"
    );
    assert_eq!(closing(&f), [2209, 2210, 2186]);
    assert_eq!(totals(&theirs), totals(&f));
}

/// The frames of `-tool` output, as (code, class, text), checking each closes as it opened
fn frames(out: &str) -> Vec<(u16, u8, String)> {
    let mut frames = Vec::new();
    let mut lines = out.lines();
    while let Some(line) = lines.next() {
        let head = line
            .strip_prefix("@!@!@STARTMSG ")
            .and_then(|l| l.strip_suffix(" @!@!@"))
            .unwrap_or_else(|| panic!("a line outside a frame: {line:?}\n{out}"));
        let (code, class) = head.split_once(':').expect("code:class");
        let (code, class) = (
            code.parse().expect("a code"),
            class.parse().expect("a class"),
        );
        let mut text = Vec::new();
        let end = format!("@!@!@ENDMSG {code} @!@!@");
        loop {
            let l = lines
                .next()
                .unwrap_or_else(|| panic!("missing {end}:\n{out}"));
            if l == end {
                break;
            }
            assert!(!l.starts_with("@!@!@"), "frame {code} not closed:\n{out}");
            text.push(l);
        }
        frames.push((code, class, text.join("\n")));
    }
    frames
}

#[test]
fn tool_frames_every_message_as_tlc_does() {
    let inv = tlc(&[
        "-tool",
        "-config",
        "CounterInvariant.cfg",
        "tests/specs/tlc/Counter",
    ]);
    assert_eq!(inv.status.code(), Some(12));
    let f = frames(&stdout(&inv));
    // a slow runner may report progress on its timer before the search stops, which only
    // the progress report the search closes with is sure to give
    let last_progress = f.iter().rposition(|(c, ..)| *c == 2200);
    let ordered_codes: Vec<u16> = f
        .iter()
        .enumerate()
        .filter(|&(i, (c, ..))| *c != 2200 || Some(i) == last_progress)
        .map(|(_, (c, ..))| *c)
        .collect();
    // TLC closes a search a failure stopped with its counts too
    assert_eq!(
        ordered_codes,
        [
            2262, 2187, 2220, 2219, 2185, 2189, 2190, 2110, 2121, 2217, 2217, 2217, 2200, 2199,
            2194, 2186
        ],
        "{f:#?}"
    );
    let errors: Vec<&str> = f
        .iter()
        .filter(|(_, class, _)| *class == 1)
        .map(|(.., t)| t.as_str())
        .collect();
    assert_eq!(
        errors,
        [
            "Invariant Bounded is violated.",
            "The behavior up to this point is:"
        ]
    );
    let states: Vec<&str> = f
        .iter()
        .filter(|(_, class, _)| *class == 4)
        .map(|(.., t)| t.as_str())
        .collect();
    assert_eq!(
        states,
        [
            "1: <Initial predicate>\nx = 0\n",
            "2: <Next>\nx = 1\n",
            "3: <Next>\nx = 2\n",
        ]
    );

    let live = tlc(&[
        "-tool",
        "-config",
        "CounterLiveness.cfg",
        "tests/specs/tlc/Counter",
    ]);
    assert_eq!(live.status.code(), Some(13));
    let f = frames(&stdout(&live));
    let tail: Vec<(u16, u8, &str)> = f
        .iter()
        .skip_while(|(c, ..)| *c != 2116)
        .map(|(c, class, t)| (*c, *class, t.as_str()))
        .collect();
    assert_eq!(
        tail[..4],
        [
            (2116, 1, "Temporal property ReachesFive was violated.\n"),
            (
                2264,
                1,
                "The following behavior constitutes a counter-example:\n"
            ),
            (2217, 4, "1: <Initial predicate>\nx = 0\n"),
            (2218, 4, "2: Stuttering"),
        ],
        "{f:#?}"
    );
    assert!(
        tail.contains(&(
            2199,
            0,
            "4 states generated, 3 distinct states found, 0 states left on queue."
        )),
        "{f:#?}"
    );

    let parse = tlc(&["-tool", "tests/specs/tlc/ParseError"]);
    assert_eq!(parse.status.code(), Some(150));
    let f = frames(&stdout(&parse));
    assert_eq!(
        codes(&f),
        [2262, 2187, 2220, 2219, 2185, 3002, 2186],
        "{f:#?}"
    );
    assert_eq!(f[5].1, 1);
    assert_eq!(
        f[5].2.lines().next(),
        Some("Parsing or semantic analysis failed."),
        "{f:#?}"
    );
}

/// A SPECIFICATION with no `[][Next]_v`: TLC computes the initial states and stops on the
/// first it would expand with its TLC_STATES_AND_NO_NEXT_ACTION (2115, exit 75), under
/// -continue too, and frames neither a behavior nor the search's totals. warpspec once
/// framed a general error evaluating Next (1000) with the behavior and the counts
#[test]
fn tool_frames_a_spec_with_no_next_state_action() {
    for extra in [&[][..], &["-continue"]] {
        let mut args = vec!["-tool", "-config", "NoNextAction.cfg"];
        args.extend(extra);
        args.push("tests/specs/tlc/NoNextAction");
        let out = tlc(&args);
        assert_eq!(out.status.code(), Some(75), "{extra:?}");
        let f = frames(&stdout(&out));
        let tail: Vec<&(u16, u8, String)> = f.iter().skip_while(|(c, ..)| *c != 2189).collect();
        let tail_codes: Vec<u16> = tail.iter().map(|(c, ..)| *c).collect();
        assert_eq!(tail_codes, [2189, 2190, 2115, 2186], "{extra:?} {f:#?}");
        assert_eq!(
            (tail[2].1, tail[2].2.as_str()),
            (
                1,
                "No next state actions defined to generate successor states from."
            ),
            "{extra:?} {f:#?}"
        );
        assert!(
            tail[1]
                .2
                .starts_with("Finished computing initial states: 1 distinct state generated at "),
            "{extra:?} {f:#?}"
        );
    }
}

/// Duplicate initial disjuncts (`x = 0 \/ x = 0`) and pruned initial states (`x \in 0..2`
/// under `CONSTRAINT x > 0`) generate more states than stay distinct: TLC frames 2191 with
/// both counts before 2115, under `-continue` too, without synthetic Next errors inflating
/// `runner.generated_all`
#[test]
fn tool_frames_2191_for_no_next_action_when_init_generates_more_than_distinct() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        (
            "InitDuplicate",
            "---- MODULE InitDuplicate ----\nVARIABLE x\nSpec == x = 0 \\/ x = 0\n====\n",
            "SPECIFICATION Spec\n",
            "Finished computing initial states: 2 states generated, with 1 of them distinct at ",
        ),
        (
            "NoNextCount",
            "---- MODULE NoNextCount ----\nEXTENDS Integers\nVARIABLE x\nSpec == x \\in 0..2\nKeep == x > 0\n====\n",
            "SPECIFICATION Spec\nCONSTRAINT Keep\n",
            "Finished computing initial states: 3 states generated, with 2 of them distinct at ",
        ),
    ];
    for (name, tla, cfg, init_prefix) in cases {
        let spec = dir.path().join(format!("{name}.tla"));
        let conf = dir.path().join(format!("{name}.cfg"));
        std::fs::write(&spec, tla).expect("write spec");
        std::fs::write(&conf, cfg).expect("write cfg");
        let spec_s = spec.to_str().expect("utf8 path");
        let conf_s = conf.to_str().expect("utf8 path");
        for extra in [&[][..], &["-continue"]] {
            let mut args = vec!["-tool", "-workers", "1", "-config", conf_s];
            args.extend(extra);
            args.push(spec_s);
            let out = tlc(&args);
            assert_eq!(out.status.code(), Some(75), "{name} {extra:?}");
            let f = frames(&stdout(&out));
            let tail: Vec<&(u16, u8, String)> = f.iter().skip_while(|(c, ..)| *c != 2189).collect();
            let tail_codes: Vec<u16> = tail.iter().map(|(c, ..)| *c).collect();
            assert_eq!(
                tail_codes,
                [2189, 2191, 2115, 2186],
                "{name} {extra:?} {f:#?}"
            );
            assert!(
                tail[1].2.starts_with(init_prefix),
                "{name} {extra:?} {f:#?}"
            );
            assert_eq!(
                (tail[2].1, tail[2].2.as_str()),
                (
                    1,
                    "No next state actions defined to generate successor states from."
                ),
                "{name} {extra:?} {f:#?}"
            );
        }
        // only the initial counts above are available: there is no expansion or closing summary
        for backend in ["auto", "interp", "jit"] {
            let out = harness::run(&[
                "check",
                spec_s,
                conf_s,
                "--cpu",
                "--cpu-backend",
                backend,
                "--continue",
                "--json",
            ]);
            let v = json(&out);
            if backend == "jit" {
                // a missing action split cannot supply a compiled search claim
                assert_eq!(out.status.code(), Some(1), "{name}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{name}: {v}");
            } else {
                assert_eq!(out.status.code(), Some(75), "{name}: {v}");
                assert_eq!(v["error"]["kind"], "no_next_action", "{name}: {v}");
            }
            assert!(v["runner"].is_null() && v["stats"].is_null(), "{name}: {v}");
        }
    }
}

/// The codes of `frames`
fn codes(frames: &[(u16, u8, String)]) -> Vec<u16> {
    frames.iter().map(|(c, ..)| *c).collect()
}

#[test]
fn tool_frames_what_tlc_frames_past_the_verdict() {
    // an action property's counterexample, as TLC frames it
    let act = tlc(&[
        "-tool",
        "-config",
        "CounterActionProperty.cfg",
        "tests/specs/tlc/Counter",
    ]);
    assert_eq!(act.status.code(), Some(13));
    let f = frames(&stdout(&act));
    let tail: Vec<(u16, u8, &str)> = f
        .iter()
        .skip_while(|(c, ..)| *c != 2112)
        .take(6)
        .map(|(c, class, t)| (*c, *class, t.as_str()))
        .collect();
    assert_eq!(
        tail,
        [
            (2112, 1, "Action property Increases is violated."),
            (2121, 1, "The behavior up to this point is:"),
            (2217, 4, "1: <Initial predicate>\nx = 0\n"),
            (2217, 4, "2: <Next>\nx = 1\n"),
            (2217, 4, "3: <Next>\nx = 2\n"),
            (2217, 4, "4: <Next>\nx = 0\n"),
        ],
        "{f:#?}"
    );

    // a depth below two is outside the supported DFID range
    let short = tlc(&["-tool", "-dfid", "1", "tests/specs/tlc/Counter"]);
    assert_tool_decline(&short, "DFID needs a depth of at least two states");
    // TLC announces each iteration. Only the bound past the last iteration
    // gets a completion message
    for depth in ["4", "5"] {
        let out = tlc(&["-tool", "-dfid", depth, "tests/specs/tlc/Counter"]);
        let f = frames(&stdout(&out));
        assert_eq!(out.status.code(), Some(0), "{f:#?}");
        let mut expected = vec![2262, 2271, 2220, 2219, 2185, 2208, 2205, 2205, 2205];
        if depth == "5" {
            expected.push(2193);
        }
        expected.extend([2206, 2204, 2186]);
        assert_eq!(codes(&f), expected, "-dfid {depth}: {f:#?}");
        assert!(
            f.contains(&(
                2204,
                0,
                "7 states generated, 3 distinct states found.".into()
            )),
            "{f:#?}"
        );
    }
    let full = tlc(&["-tool", "-dfid", "10", "tests/specs/tlc/Counter"]);
    let f = frames(&stdout(&full));
    // generated counts every iteration's expansions, so only the distinct states are fixed
    assert!(
        f.iter()
            .any(|(c, _, t)| *c == 2204
                && t.ends_with(" states generated, 3 distinct states found.")),
        "{f:#?}"
    );

    // a failure stops -dfid with TLC's counts around it, and a deadlocked behavior's states
    // without their actions
    let invariant = tlc(&[
        "-tool",
        "-dfid",
        "6",
        "-config",
        "CounterInvariant.cfg",
        "tests/specs/tlc/Counter",
    ]);
    assert_eq!(invariant.status.code(), Some(12));
    let f = frames(&stdout(&invariant));
    assert_eq!(
        codes(&f),
        [
            2262, 2271, 2220, 2219, 2185, 2208, 2205, 2205, 2110, 2121, 2217, 2217, 2217, 2206,
            2204, 2186
        ],
        "{f:#?}"
    );
    let deadlock = tlc(&[
        "-tool",
        "-dfid",
        "6",
        "-config",
        "CounterDeadlock.cfg",
        "tests/specs/tlc/Counter",
    ]);
    assert_eq!(deadlock.status.code(), Some(11));
    let f = frames(&stdout(&deadlock));
    assert_eq!(
        codes(&f),
        [
            2262, 2271, 2220, 2219, 2185, 2208, 2205, 2205, 2205, 2114, 2121, 2216, 2216, 2216,
            2206, 2204, 2186
        ],
        "{f:#?}"
    );
    assert!(
        f.iter().any(|(c, _, t)| *c == 2216 && t == "2:\nx = 1\n"),
        "{f:#?}"
    );
    assert!(
        f.iter()
            .any(|(c, _, t)| *c == 2204 && t.ends_with(" 3 distinct states found.")),
        "{f:#?}"
    );
}

#[test]
fn tool_nests_the_cause_of_a_failed_assumption() {
    for (spec, nested) in [
        (
            "AssertAssume",
            "@!@!@STARTMSG 2132:0 @!@!@\nThe first argument of Assert evaluated to FALSE; the second argument was:\n\"Limit is too small\"\n@!@!@ENDMSG 2132 @!@!@",
        ),
        (
            "AssumeNotBoolean",
            "@!@!@STARTMSG 2215:0 @!@!@\nTLC expected a boolean value, but did not find one. 1\n@!@!@ENDMSG 2215 @!@!@",
        ),
    ] {
        let out = tlc(&["-tool", "-nowarning", &format!("{DIR}/{spec}")]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(10), "{text}");
        assert_eq!(text.matches(nested).count(), 1, "{text}");
        let f = frames(&text.replacen(nested, "cause", 1));
        assert_eq!(
            codes(&f),
            [2262, 2187, 2220, 2219, 2185, 2105, 2186],
            "{text}"
        );
        assert_eq!(f[5].1, 1, "{text}");
        assert!(f[5].2.ends_with(" failed.\ncause"), "{text}");
    }
}

/// TLC's own message for each PROPERTY whose tableau it cannot build, before it computes a
/// state: a constant part that is no Boolean (2215), `<><<A>>_v` under no `[]` (2214), and
/// a division by zero, whose 2179 TLC frames on the last line of the EvalException it
/// reports as its general error
#[test]
fn tool_frames_tableau_errors_as_tlc_does() {
    let run = |case: &str| {
        let out = tlc(&[
            "-tool",
            "-config",
            "M.cfg",
            &format!("tests/specs/tlc/cases/{case}/M"),
        ]);
        (out.status.code(), stdout(&out))
    };
    for (case, code, text) in [
        (
            "tautology_non_bool",
            2215,
            "TLC expected a boolean value, but did not find one. 42",
        ),
        (
            "constant_computed_guard",
            2215,
            "TLC expected a boolean value, but did not find one. line 8, col 10 to line 8, col 14 of module M",
        ),
        (
            "constant_numeric_guard",
            2215,
            "TLC expected a boolean value, but did not find one. line 8, col 9 to line 8, col 9 of module M",
        ),
        (
            "temporal_angle_plain",
            2214,
            "Temporal formulas containing actions must be of forms <>[]A or []<>A.",
        ),
    ] {
        let (exit, out) = run(case);
        assert_eq!(exit, Some(255), "{case}: {out}");
        let f = frames(&out);
        assert_eq!(
            codes(&f),
            [2262, 2187, 2220, 2219, 2185, code, 2186],
            "{case}: {f:#?}"
        );
        assert!(f.contains(&(code, 1, text.to_string())), "{case}: {f:#?}");
    }

    let (exit, out) = run("temporal_quant_domain_error");
    assert_eq!(exit, Some(255), "{out}");
    assert!(
        out.contains(concat!(
            "@!@!@ENDMSG 2185 @!@!@\n",
            "@!@!@STARTMSG 1000:1 @!@!@\n",
            "TLC threw an unexpected exception.\n",
            "This was probably caused by an error in the spec or model.\n",
            "See the User Output or TLC Console for clues to what happened.\n",
            "The exception was a tlc2.tool.EvalException\n",
            ": @!@!@STARTMSG 2179:0 @!@!@\n",
            "The second argument of \\div is 0.\n",
            "@!@!@ENDMSG 2179 @!@!@\n",
            "@!@!@ENDMSG 1000 @!@!@\n",
            "@!@!@STARTMSG 2186:0 @!@!@\n",
        )),
        "{out}"
    );
}

#[test]
fn tableau_classification_refuses_prints_without_running_them() {
    let reason = "liveness: PROPERTY P: PrintT in a liveness atom or temporal formula";
    for c in TABLEAU_PRINT_CASES {
        for tier in [Tier0::Cold, Tier0::Off] {
            let out = check_with(c.args, tier);
            let v = json(&out);
            assert_eq!(v["exit_code"], 1, "{v}");
            assert_refused_generation(&out, &v, &format!("{:?} {tier:?}", c.args));
            assert!(
                v["error"]["message"].as_str().unwrap().starts_with(reason),
                "{v}"
            );
        }
        let plain = tlc(c.args);
        let text = stdout(&plain);
        assert_eq!(plain.status.code(), Some(1), "{text}");
        assert!(text.contains(&format!("Error: {reason}")), "{text}");
        assert!(!text.contains("RUN-ONCE"), "{text}");

        let tool = tlc(&[&["-tool"], c.args].concat());
        let text = stdout(&tool);
        assert_eq!(tool.status.code(), Some(1), "{text}");
        assert!(!text.contains("RUN-ONCE"), "{text}");
        let f = frames(&text);
        assert_eq!(codes(&f), [2262, 1000, 2186], "{f:#?}");
        assert!(
            f.iter()
                .any(|(code, class, msg)| (*code, *class) == (1000, 1) && msg.starts_with(reason)),
            "{f:#?}"
        );
    }
}

#[test]
fn tool_prints_a_bounded_domain_once_before_a_successful_check() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("M.tla");
    std::fs::write(
        &spec,
        r#"---- MODULE M ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 2
P == \A a \in Print("RUN-ONCE", {0}) : <>(x = a)
===="#,
    )
    .unwrap();
    std::fs::write(
        dir.path().join("M.cfg"),
        "INIT Init\nNEXT Next\nPROPERTY P\n",
    )
    .unwrap();
    let run = tlc(&["-tool", spec.to_str().unwrap()]);
    let out = stdout(&run);
    assert_eq!(run.status.code(), Some(0), "{out}");
    assert!(
        out.contains("@!@!@ENDMSG 2185 @!@!@\n\"RUN-ONCE\"  {0}\n@!@!@STARTMSG 2212:0 @!@!@\n"),
        "{out}"
    );
    assert_eq!(out.matches("RUN-ONCE").count(), 1, "{out}");
    assert!(
        out.contains("3 states generated, 2 distinct states found, 0 states left on queue."),
        "{out}"
    );
}

#[test]
fn plain_output_reads_as_tlcs() {
    let out = tlc(&["-config", "CounterInvariant.cfg", "tests/specs/tlc/Counter"]);
    assert_eq!(out.status.code(), Some(12));
    let text = stdout(&out);
    assert!(
        text.contains(concat!(
            "Error: Invariant Bounded is violated.\n",
            "Error: The behavior up to this point is:\n",
            "State 1: <Initial predicate>\nx = 0\n\n",
            "State 2: <Next>\nx = 1\n\n",
        )),
        "{text}"
    );
    assert!(
        text.lines()
            .last()
            .is_some_and(|l| l.starts_with("Finished in ")),
        "{text}"
    );

    let ok = tlc(&["-workers", "2", "tests/specs/tlc/Counter"]);
    let text = stdout(&ok);
    assert_eq!(ok.status.code(), Some(0), "{text}");
    for line in [
        // the backend's name is warpspec's, not TLC's
        "Running breadth-first search Model-Checking with 2 workers on the CPU.\n",
        "Finished computing initial states: 1 distinct state generated at ",
        "Model checking completed. No error has been found.",
        "4 states generated, 3 distinct states found, 0 states left on queue.",
        "The depth of the complete state graph search is 3.",
    ] {
        assert!(text.contains(line), "{line:?} in:\n{text}");
    }
}

/// An initial state that breaks an INVARIANT or a PROPERTY stops TLC inside Init with the
/// state in its message and no totals, the first check the cfg declares failing first
/// (`java tlc2.TLC -workers 1` on each cfg)
#[test]
fn an_initial_state_failure_reads_as_tlcs() {
    for (cfg, exit, error) in [
        ("InitBadInv", 12, "Invariant Inv"),
        ("InitBadProp", 13, "Property Prop"),
        ("InitBadBox", 12, "Invariant Safe"),
        ("InitBadOrder", 12, "Invariant Inv2"),
        ("InitBadOrderSwapped", 12, "Invariant Inv"),
    ] {
        let cfg_file = format!("{cfg}.cfg");
        let out = tlc(&[
            "-workers",
            "1",
            "-config",
            &cfg_file,
            "tests/specs/tlc/InitBad",
        ]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(exit), "{cfg}: {text}");
        let tail = text
            .split_once("Computing initial states...\n")
            .map(|(_, t)| t)
            .unwrap_or_else(|| panic!("{cfg}: no Init in:\n{text}"));
        let tail = tail.rsplit_once("Finished in ").map_or(tail, |(t, _)| t);
        assert_eq!(
            tail,
            format!("Error: {error} is violated by the initial state:\nx = 5\n\n"),
            "{cfg}"
        );
    }

    // -continue reports the initial state as Init finds it, searches on and, as TLC's does,
    // ends claiming no error, with no overflow along the way
    let out = tlc(&[
        "-workers",
        "1",
        "-continue",
        "-config",
        "InitBadInv.cfg",
        "tests/specs/tlc/InitBad",
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    assert!(
        text.contains(concat!(
            "Computing initial states...\n",
            "Error: Invariant Inv is violated by the initial state:\nx = 5\n\n",
            "Finished computing initial states: 2 distinct states generated at ",
        )),
        "{text}"
    );
    assert!(
        text.contains(concat!(
            "Model checking completed. No error has been found.\n",
            "4 states generated, 2 distinct states found, 0 states left on queue.\n",
        )),
        "{text}"
    );
    assert!(!text.contains("overflow"), "{text}");
}

#[test]
fn ignores_tlc_tuning_and_refuses_what_it_cannot_honour() {
    let tuned = tlc(&["-cleanup", "-fpmem", "0.5", "tests/specs/tlc/Counter"]);
    let text = stdout(&tuned);
    assert_eq!(tuned.status.code(), Some(0), "{text}");
    assert!(text.contains("Warning: -fpmem is ignored: "), "{text}");
    let quiet = tlc(&["-nowarning", "-cleanup", "tests/specs/tlc/Counter"]);
    assert!(!stdout(&quiet).contains("Warning:"), "{}", stdout(&quiet));

    let dump = tlc(&[
        "-tool",
        "-dump",
        "dot,constrained",
        "states",
        "tests/specs/tlc/Counter",
    ]);
    assert_eq!(dump.status.code(), Some(1));
    let f = frames(&stdout(&dump));
    // TLC names its version before it reads the command line
    assert_eq!(f.len(), 2, "{f:#?}");
    assert_eq!((f[0].0, f[0].1), (2262, 0));
    let (code, class, text) = &f[1];
    assert_eq!((*code, *class), (1102, 1));
    assert!(
        text.starts_with(
            "Error: the TLC option -dump dot,constrained is not supported: warpspec does not write the states the CONSTRAINT prunes"
        ),
        "{text}"
    );
    assert!(!Path::new(&repo()).join("states.dot").exists());

    for (args, want) in [
        (
            &["-bogus", "tests/specs/tlc/Counter"][..],
            "Error: unrecognized option: -bogus",
        ),
        (&["-workers"], "Error: the option -workers needs a value"),
        (&[], "Error: missing input TLA+ module"),
        (
            &["-simulate", "-continue", "tests/specs/tlc/Counter"],
            "Error: warpspec does not run -simulate together with -continue",
        ),
    ] {
        let out = tlc(args);
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        let text = stdout(&out);
        let error = text.lines().nth(1).unwrap_or_default();
        assert!(error.starts_with(want), "{args:?}: {text}");
    }
    // the number -coverage takes is not the next option
    let coverage = tlc(&["-tool", "-coverage", "-deadlock", "tests/specs/tlc/Counter"]);
    assert_eq!(coverage.status.code(), Some(1));
    let f = frames(&stdout(&coverage));
    assert_eq!(f[1].0, 1102, "{f:#?}");
    assert!(
        f[1].2
            .starts_with("Error: bad value \"-deadlock\" for -coverage: expected an integer"),
        "{f:#?}"
    );
    // a text value may be anything, as in TLC
    let text = tlc(&["-lncheck", "-deadlock", "tests/specs/tlc/Counter"]);
    assert_eq!(text.status.code(), Some(0), "{}", stdout(&text));
    // -config adds the extension a bare name lacks, as TLC does
    let bare = tlc(&["-config", "CounterInvariant", "tests/specs/tlc/Counter"]);
    assert_eq!(bare.status.code(), Some(12), "{}", stdout(&bare));
    let help = tlc(&["-help"]);
    assert_eq!(help.status.code(), Some(0));
    assert!(stdout(&help).contains("Usage: warpspec tlc [-option] SPEC[.tla]"));
}

#[test]
fn help_lists_the_options_it_runs() {
    let help = tlc(&["-help"]);
    assert_eq!(help.status.code(), Some(0));
    let help = stdout(&help);
    for option in [
        "-checkpoint MIN",
        "-metadir DIR",
        "-recover DIR",
        "-lncheck final|seqfinal|off",
    ] {
        assert!(help.contains(option), "{option}: {help}");
    }
    assert!(!help.contains("not available"), "{help}");
}

/// TLC (2026.11.28) names an action by the definition it came from, or `UnnamedAction` for a
/// disjunct the SPECIFICATION writes out, and only where Next split. It lists the variables
/// left unassigned by name. Exit 75, one state distinct
#[test]
fn incomplete_successors_name_the_action_and_sort_the_variables() {
    const NEXT: &str = "INIT Init NEXT Next";
    const SPEC: &str = "SPECIFICATION Spec";
    let dir = tempfile::tempdir().unwrap();
    let one = "the next-state action";
    let split = |name: &str| format!("action {name} of the next-state relation");
    for (name, defs, cfg, subject, generated) in [
        (
            "Written",
            r"Spec == Init /\ [][A \/ z' = 1]_v",
            SPEC,
            split("UnnamedAction"),
            3,
        ),
        (
            "Bound",
            r"Spec == Init /\ [][A \/ \E i \in 1..2: z' = i]_v",
            SPEC,
            split("UnnamedAction"),
            3,
        ),
        (
            "Single",
            r"Spec == Init /\ [][z' = 1]_v",
            SPEC,
            one.to_owned(),
            2,
        ),
        (
            "Defined",
            r"Spec == Init /\ [][A \/ C]_v",
            SPEC,
            split("C"),
            3,
        ),
        (
            "SpecNext",
            "Next == A \\/ z' = 1\nSpec == Init /\\ [][Next]_v",
            SPEC,
            split("Next"),
            3,
        ),
        ("CfgNext", r"Next == A \/ z' = 1", NEXT, split("Next"), 3),
        ("CfgSingle", "Next == z' = 1", NEXT, one.to_owned(), 2),
    ] {
        let spec = dir.path().join(format!("{name}.tla"));
        std::fs::write(
            &spec,
            format!(
                "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLES z, b, a, B\nv == <<z, b, a, B>>\nInit == z = 0 /\\ b = 0 /\\ a = 0 /\\ B = 0\nA == UNCHANGED v\nC == z' = 1\n{defs}\n====\n"
            ),
        )
        .unwrap();
        std::fs::write(spec.with_extension("cfg"), format!("{cfg}\n")).unwrap();
        for backend in ["interp", "auto"] {
            for mode in [&[][..], &["-dfid", "3"]] {
                let args = [&["--cpu-backend", backend][..], mode].concat();
                let out = tlc(&[&args[..], &[spec.to_str().unwrap()]].concat());
                let text = stdout(&out);
                let at = format!("{name} {args:?}: {text}");
                assert_eq!(out.status.code(), Some(75), "{at}");
                assert!(
                    text.contains(&format!("Successor state is not completely specified by {subject}. The following variables are not defined: B, a, b.\n")),
                    "{at}"
                );
                assert!(
                    text.contains(&format!(
                        "{generated} states generated, 1 distinct states found"
                    )),
                    "{at}"
                );
            }
        }
    }
}

#[test]
fn cfg_values_beyond_tlcs() {
    // TLC's cfg parser rejects negative numbers and tuples; warpspec reads both
    let out = check(&["tests/specs/tlc/CfgValues"]);
    let v: Value = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["stats"]["distinct"], 3, "{v}");

    // the table takes x through 7 and 9; `F <- G` replaces it, so x stays 9, as in TLC
    let table = json(&check(&["tests/specs/tlc/Table"]));
    assert_eq!(table["stats"]["distinct"], 2, "{table}");
    let replaced = json(&check(&[
        "-config",
        "TableReplaced.cfg",
        "tests/specs/tlc/Table",
    ]));
    assert_eq!(replaced["stats"]["distinct"], 1, "{replaced}");
}

#[test]
fn prints_what_print_and_printt_print_unframed_as_tlc_does() {
    // TLC prints the ASSUMEs' lines as they are, between its frames, even under -tool
    let tool = tlc(&["-tool", "-nowarning", "tests/specs/tlc/Prints"]);
    let text = stdout(&tool);
    assert_eq!(tool.status.code(), Some(0), "{text}");
    assert!(
        text.contains(concat!(
            "@!@!@ENDMSG 2185 @!@!@\n",
            "\"hello\"\n",
            "<<1, \"a\">>  TRUE\n",
            "@!@!@STARTMSG 2189:0 @!@!@\n",
        )),
        "{text}"
    );
    let framed = text
        .replace("\"hello\"\n", "")
        .replace("<<1, \"a\">>  TRUE\n", "");
    assert_eq!(
        codes(&frames(&framed)),
        [
            2262, 2187, 2220, 2219, 2185, 2189, 2190, 2193, 2200, 2199, 2194, 2186
        ]
    );

    let plain = tlc(&["tests/specs/tlc/Prints"]);
    let text = stdout(&plain);
    assert_eq!(plain.status.code(), Some(0), "{text}");
    assert!(
        text.contains("\n\"hello\"\n<<1, \"a\">>  TRUE\nComputing initial states...\n"),
        "{text}"
    );
}

#[test]
fn tool_writes_nothing_outside_its_frames() {
    // the check's notes, such as the GPU probe's and the inferred types, stay off stderr
    let out = tlc(&["-tool", "tests/specs/tlc/Counter"]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    assert_eq!(String::from_utf8_lossy(&out.stderr), "");
    let f = frames(&stdout(&out));
    assert!(
        f.contains(&(
            2199,
            0,
            "4 states generated, 3 distinct states found, 0 states left on queue.".into()
        )),
        "{f:#?}"
    );
    let plain = tlc(&["tests/specs/tlc/Counter"]);
    assert_eq!(plain.status.code(), Some(0), "{}", stdout(&plain));
    assert!(plain.stderr.is_empty(), "{:?}", plain.stderr);
    assert!(stdout(&plain).contains("\nModel checking completed. No error has been found.\n4 states generated, 3 distinct states found, 0 states left on queue.\n"));
}

#[test]
fn a_cfg_tlc_cannot_read_stops_it_before_sany() {
    let missing = tlc(&["tests/specs/tlc/Missing"]);
    let text = stdout(&missing);
    assert_eq!(missing.status.code(), Some(151), "{text}");
    let lines: Vec<_> = text.lines().collect();
    assert_eq!(lines.len(), 3, "{text}");
    assert!(
        lines[1].starts_with("Running breadth-first search "),
        "{text}"
    );
    assert!(
        lines[2].starts_with("Error: cannot read tests/specs/tlc/Missing.cfg:"),
        "{text}"
    );

    let tool = tlc(&["-tool", "-config", "Nowhere.cfg", "tests/specs/tlc/Counter"]);
    assert_eq!(tool.status.code(), Some(151));
    let f = frames(&stdout(&tool));
    // TLC announces the search mode, but starts neither SANY nor the closing timer
    assert_eq!(codes(&f), [2262, 2187, 5001], "{f:#?}");
    assert_eq!(f[2].1, 1);
    assert!(f[2].2.starts_with("cannot read Nowhere.cfg:"), "{f:#?}");

    let malformed = tlc(&[
        "-tool",
        "-config",
        "CounterMalformed.cfg",
        "tests/specs/tlc/Missing",
    ]);
    assert_eq!(malformed.status.code(), Some(151));
    let f = frames(&stdout(&malformed));
    assert_eq!(codes(&f), [2262, 2187, 5006, 2186], "{f:#?}");

    // a missing spec with its cfg found is SANY's, as in TLC
    let spec = tlc(&["-tool", "-config", "Counter.cfg", "tests/specs/tlc/Missing"]);
    assert_eq!(spec.status.code(), Some(150));
    let c = codes(&frames(&stdout(&spec)));
    assert_eq!(c, [2262, 2187, 2220, 2219, 2185, 3002, 2186]);
}

#[test]
fn tool_shows_the_variables_without_warning_for_a_non_record_alias() {
    let out = tlc(&[
        "-tool",
        "-config",
        "tests/specs/AliasTraceNotRecord.cfg",
        "tests/specs/AliasTrace",
    ]);
    let f = frames(&stdout(&out));
    assert_eq!(out.status.code(), Some(12), "{f:#?}");
    assert_eq!(
        codes(&f),
        [
            2262, 2187, 2220, 2219, 2185, 2189, 2190, 2110, 2121, 2217, 2217, 2217, 2217, 2200,
            2199, 2194, 2186
        ],
        "{f:#?}"
    );
    assert_eq!(f[7].2, "Invariant Small is violated.");
    for (i, log) in ["<<>>", "<<0>>", "<<0, 1>>", "<<0, 1, 2>>"]
        .iter()
        .enumerate()
    {
        let pc = if i == 0 { "start" } else { "busy" };
        let action = if i == 0 {
            "Initial predicate"
        } else {
            "Bump line 8, col 9 to line 8, col 107 of module AliasTrace"
        };
        let (_, class, row) = &f[9 + i];
        assert_eq!(*class, 4);
        assert_eq!(
            row,
            &format!(
                "{}: <{action}>\n/\\ pc = \"{pc}\"\n/\\ count = {i}\n/\\ log = {log}\n/\\ secret = 7\n",
                i + 1
            )
        );
    }
    assert_eq!(
        f[14].2,
        "5 states generated, 5 distinct states found, 1 states left on queue."
    );
}

/// TLC's jar with the CommunityModules jar beside it (`CommunityModules-deps.jar`), which
/// `-dumpTrace` needs, as a classpath, when both are at hand
fn tlc_with_community_modules() -> Option<std::ffi::OsString> {
    let jar = tlc_jar()?;
    let modules = jar.with_file_name("CommunityModules-deps.jar");
    if !modules.is_file() {
        return None;
    }
    std::env::join_paths([jar, modules]).ok()
}

/// TLC from the classpath `cp` with `args`, run in `dir` with its metadata under `meta`
fn tlc_from(cp: &std::ffi::OsStr, dir: &Path, meta: &Path, args: &[&str]) -> Output {
    Command::new("java")
        .arg("-cp")
        .arg(cp)
        .args(["tlc2.TLC", "-noGenerateSpecTE", "-workers", "1", "-metadir"])
        .arg(meta)
        .args(args)
        .current_dir(dir)
        .output()
        .expect("run TLC")
}

/// `warpspec tlc` with `args`, run in `dir`
fn tlc_in(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .arg("tlc")
        .args(args)
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_NO_GPU", "1")
        .current_dir(dir)
        .output()
        .expect("run warpspec tlc")
}

/// The command lines of the dump tests, on `Dumps` at `spec`, each writing into its own
/// working directory
fn dump_runs(spec: &str) -> [Vec<&str>; 5] {
    [
        vec![
            "-tool",
            "-config",
            "DumpsInvariant.cfg",
            "-difftrace",
            "-dumpTrace",
            "json",
            "inv.json",
            "-dumpTrace",
            "tla",
            "inv.tla",
            spec,
        ],
        vec![
            "-tool",
            "-config",
            "DumpsLiveness.cfg",
            "-difftrace",
            "-dumpTrace",
            "json",
            "live.json",
            "-dumpTrace",
            "tla",
            "live.tla",
            spec,
        ],
        vec!["-tool", "-coverage", "1", "-dump", "states", spec],
        vec!["-dump", "dot,colorize,actionlabels", "graph", spec],
        vec!["-tool", "-coverage", "1", "-config", "DumpsSpec.cfg", spec],
    ]
}

/// The `-tool` frames of `out`, dropping the lines TLC and warpspec print outside them, such
/// as `-dumpTrace`'s and SANY's for the CommunityModules
fn framed(out: &str) -> Vec<(u16, u8, String)> {
    let mut kept = Vec::new();
    let mut inside = false;
    for line in out.lines() {
        if line.starts_with("@!@!@STARTMSG ") {
            inside = true;
        }
        if inside {
            kept.push(line);
        }
        if line.starts_with("@!@!@ENDMSG ") {
            inside = false;
        }
    }
    frames(&kept.join("\n"))
}

/// The steps of a trace's `-tool` frames, without the action's location TLC gives and
/// warpspec does not
fn steps(frames: &[(u16, u8, String)]) -> Vec<String> {
    frames
        .iter()
        .filter(|(c, ..)| [2217, 2122].contains(c))
        .map(|(_, _, t)| match (t.find(" line "), t.find('>')) {
            (Some(at), Some(end)) if at < end => format!("{}{}", &t[..at], &t[end..]),
            _ => t.clone(),
        })
        .collect()
}

/// The coverage frames of `frames` warpspec writes, without the timestamp
fn coverage(frames: &[(u16, u8, String)]) -> Vec<(u16, String)> {
    frames
        .iter()
        .filter(|(c, ..)| [2201, 2772, 2773, 2202].contains(c))
        .map(|(c, _, t)| match *c {
            2201 => (*c, t.split(" at ").next().unwrap_or_default().to_string()),
            _ => (*c, t.clone()),
        })
        .collect()
}

/// A DOT graph with its nodes numbered in the order they first appear and without its rank
/// groups, which TLC writes at the end and warpspec level by level
fn dot_shape(dot: &str) -> Vec<String> {
    let mut ids: Vec<String> = Vec::new();
    let mut number = |id: &str| match ids.iter().position(|i| i == id) {
        Some(n) => n,
        None => {
            ids.push(id.to_string());
            ids.len() - 1
        }
    };
    dot.lines()
        .filter(|l| !l.starts_with("{rank = same;"))
        .map(|l| {
            let is_id = |w: &str| w.parse::<i64>().is_ok();
            let mut words = l.splitn(2, ' ');
            let (head, rest) = (words.next().unwrap_or_default(), words.next());
            match rest {
                Some(rest) if is_id(head) => match rest.strip_prefix("-> ") {
                    Some(edge) => {
                        let (to, label) = edge.split_once(' ').unwrap_or((edge, ""));
                        format!("n{} -> n{} {label}", number(head), number(to))
                    }
                    None => format!("n{} {rest}", number(head)),
                },
                _ => l.to_string(),
            }
        })
        .collect()
}

const DUMPS_STATES: &str = "State 1:\n/\\ a = 0\n/\\ r = [k |-> \"p\"]\n/\\ s = {}\n/\\ w = <<>>\n\n\
State 2:\n/\\ a = 1\n/\\ r = [k |-> \"p\"]\n/\\ s = {0}\n/\\ w = <<0>>\n\n\
State 3:\n/\\ a = 2\n/\\ r = [k |-> \"p\"]\n/\\ s = {0, 1}\n/\\ w = <<0, 1>>\n\n\
State 4:\n/\\ a = 0\n/\\ r = [k |-> \"q\"]\n/\\ s = {0, 1}\n/\\ w = <<7>>\n\n\
State 5:\n/\\ a = 1\n/\\ r = [k |-> \"q\"]\n/\\ s = {0, 1}\n/\\ w = <<7, 0>>\n\n\
State 6:\n/\\ a = 2\n/\\ r = [k |-> \"q\"]\n/\\ s = {0, 1}\n/\\ w = <<7, 0, 1>>\n\n";

const DUMPS_TRACE_JSON: &str = r#"{"counterexample":{"action":[[[1,{"a":0,"r":{"k":"p"},"s":[],"w":[]}],{"name":"Step","location":{"beginLine":7,"beginColumn":9,"endLine":7,"endColumn":82,"module":"Dumps"}},[2,{"a":1,"r":{"k":"p"},"s":[0],"w":[0]}]],[[2,{"a":1,"r":{"k":"p"},"s":[0],"w":[0]}],{"name":"Step","location":{"beginLine":7,"beginColumn":9,"endLine":7,"endColumn":82,"module":"Dumps"}},[3,{"a":2,"r":{"k":"p"},"s":[0,1],"w":[0,1]}]]],"state":[[1,{"a":0,"r":{"k":"p"},"s":[],"w":[]}],[2,{"a":1,"r":{"k":"p"},"s":[0],"w":[0]}],[3,{"a":2,"r":{"k":"p"},"s":[0,1],"w":[0,1]}]]},"vars":["a","r","s","w"]}"#;

const DUMPS_TRACE_TLA: &str = "---- MODULE inv ----\nLOCAL INSTANCE TLC\n\nCounterExample == \n\t\
[action |-> {<<<<1, [a |-> 0, r |-> [k |-> \"p\"], s |-> {}, w |-> <<>>]>>, \
[name |-> \"Step\", location |-> [beginLine |-> 7, beginColumn |-> 9, endLine |-> 7, endColumn |-> 82, module |-> \"Dumps\"]], \
<<2, [a |-> 1, r |-> [k |-> \"p\"], s |-> {0}, w |-> <<0>>]>>>>, \
<<<<2, [a |-> 1, r |-> [k |-> \"p\"], s |-> {0}, w |-> <<0>>]>>, \
[name |-> \"Step\", location |-> [beginLine |-> 7, beginColumn |-> 9, endLine |-> 7, endColumn |-> 82, module |-> \"Dumps\"]], \
<<3, [a |-> 2, r |-> [k |-> \"p\"], s |-> {0, 1}, w |-> <<0, 1>>]>>>>}, \
state |-> {<<1, [a |-> 0, r |-> [k |-> \"p\"], s |-> {}, w |-> <<>>]>>, \
<<2, [a |-> 1, r |-> [k |-> \"p\"], s |-> {0}, w |-> <<0>>]>>, \
<<3, [a |-> 2, r |-> [k |-> \"p\"], s |-> {0, 1}, w |-> <<0, 1>>]>>}]\n\n====";

const DUMPS_CYCLE_TLA: &str = "---- MODULE t ----\nLOCAL INSTANCE TLC\n\nCounterExample == \n\t\
[action |-> {<<<<1, [a |-> 0, r |-> [k |-> \"p\"], s |-> {}, w |-> <<>>]>>, \
[name |-> \"Step\", location |-> [beginLine |-> 7, beginColumn |-> 9, endLine |-> 7, endColumn |-> 82, module |-> \"Dumps\"]], \
<<2, [a |-> 1, r |-> [k |-> \"p\"], s |-> {0}, w |-> <<0>>]>>>>, \
<<<<2, [a |-> 1, r |-> [k |-> \"p\"], s |-> {0}, w |-> <<0>>]>>, [name |-> \"Step\", location |-> [beginLine |-> 7, beginColumn |-> 9, endLine |-> 7, endColumn |-> 82, module |-> \"Dumps\"]], \
<<3, [a |-> 2, r |-> [k |-> \"p\"], s |-> {0, 1}, w |-> <<0, 1>>]>>>>, \
<<<<3, [a |-> 2, r |-> [k |-> \"p\"], s |-> {0, 1}, w |-> <<0, 1>>]>>, [name |-> \"Back\", location |-> [beginLine |-> 8, beginColumn |-> 9, endLine |-> 8, endColumn |-> 72, module |-> \"Dumps\"]], \
<<4, [a |-> 0, r |-> [k |-> \"q\"], s |-> {0, 1}, w |-> <<7>>]>>>>, \
<<<<4, [a |-> 0, r |-> [k |-> \"q\"], s |-> {0, 1}, w |-> <<7>>]>>, [name |-> \"Step\", location |-> [beginLine |-> 7, beginColumn |-> 9, endLine |-> 7, endColumn |-> 82, module |-> \"Dumps\"]], \
<<5, [a |-> 1, r |-> [k |-> \"q\"], s |-> {0, 1}, w |-> <<7, 0>>]>>>>, \
<<<<5, [a |-> 1, r |-> [k |-> \"q\"], s |-> {0, 1}, w |-> <<7, 0>>]>>, [name |-> \"Step\", location |-> [beginLine |-> 7, beginColumn |-> 9, endLine |-> 7, endColumn |-> 82, module |-> \"Dumps\"]], \
<<6, [a |-> 2, r |-> [k |-> \"q\"], s |-> {0, 1}, w |-> <<7, 0, 1>>]>>>>, \
<<<<6, [a |-> 2, r |-> [k |-> \"q\"], s |-> {0, 1}, w |-> <<7, 0, 1>>]>>, [name |-> \"Back\", location |-> [beginLine |-> 8, beginColumn |-> 9, endLine |-> 8, endColumn |-> 72, module |-> \"Dumps\"]], \
<<4, [a |-> 0, r |-> [k |-> \"q\"], s |-> {0, 1}, w |-> <<7>>]>>>>}, \
state |-> {<<1, [a |-> 0, r |-> [k |-> \"p\"], s |-> {}, w |-> <<>>]>>, <<2, [a |-> 1, r |-> [k |-> \"p\"], s |-> {0}, w |-> <<0>>]>>, <<3, [a |-> 2, r |-> [k |-> \"p\"], s |-> {0, 1}, w |-> <<0, 1>>]>>, <<4, [a |-> 0, r |-> [k |-> \"q\"], s |-> {0, 1}, w |-> <<7>>]>>, <<5, [a |-> 1, r |-> [k |-> \"q\"], s |-> {0, 1}, w |-> <<7, 0>>]>>, <<6, [a |-> 2, r |-> [k |-> \"q\"], s |-> {0, 1}, w |-> <<7, 0, 1>>]>>}]\n\n====";

#[test]
fn dumps_states_traces_and_coverage_as_tlc_does() {
    let spec = repo().join(DIR).join("Dumps");
    let spec = spec.to_str().expect("a UTF-8 path");
    let work = tempfile::tempdir().expect("a temporary directory");
    let dirs: Vec<PathBuf> = (0..5)
        .map(|i| {
            let dir = work.path().join(format!("w{i}"));
            std::fs::create_dir(&dir).expect("a run directory");
            dir
        })
        .collect();
    let runs = dump_runs(spec);
    let outs: Vec<String> = std::thread::scope(|s| {
        let handles: Vec<_> = runs
            .iter()
            .zip(&dirs)
            .map(|(args, dir)| s.spawn(move || stdout(&tlc_in(dir, args))))
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("the run finished"))
            .collect()
    });
    let read = |dir: &Path, file: &str| {
        std::fs::read_to_string(dir.join(file)).unwrap_or_else(|e| panic!("{file}: {e}"))
    };

    // -dumpTrace writes TLC's json and tla, and says so outside the frames, as TLC does
    assert_eq!(read(&dirs[0], "inv.json"), DUMPS_TRACE_JSON);
    assert_eq!(read(&dirs[0], "inv.tla"), DUMPS_TRACE_TLA);
    for file in ["inv.json", "inv.tla"] {
        let said = format!("\"CounterExample written: {file}\"");
        assert!(outs[0].lines().any(|l| l == said), "{}", outs[0]);
    }
    // the lasso's last step goes back to the state the loop starts at
    let live: Value = serde_json::from_str(&read(&dirs[1], "live.json")).expect("json");
    let actions = live["counterexample"]["action"]
        .as_array()
        .expect("actions");
    assert_eq!(actions.len(), 6, "{live}");
    assert_eq!(actions[5][1]["name"], "Back");
    assert_eq!(actions[5][2][0], 4);
    assert!(read(&dirs[1], "live.tla").starts_with("---- MODULE live ----\n"));

    // -difftrace prints the first state whole, then what each step changes, but the last
    // state of a safety trace whole
    let inv = framed(&outs[0]);
    assert_eq!(
        steps(&inv),
        [
            "1: <Initial predicate>\n/\\ a = 0\n/\\ r = [k |-> \"p\"]\n/\\ s = {}\n/\\ w = <<>>\n",
            "2: <Step>\n/\\ a = 1\n/\\ s = {0}\n/\\ w = <<0>>\n",
            "3: <Step>\n/\\ a = 2\n/\\ r = [k |-> \"p\"]\n/\\ s = {0, 1}\n/\\ w = <<0, 1>>\n",
        ],
        "{inv:#?}"
    );

    // -coverage reports the initial predicate by the cfg's name and each action, with where
    // the spec defines it
    let cov = framed(&outs[2]);
    assert_eq!(
        coverage(&cov),
        [
            (2201, "The coverage statistics".to_string()),
            (
                2773,
                "<Init line 6, col 1 to line 6, col 4 of module Dumps>: 1:1".to_string()
            ),
            (
                2772,
                "<Step line 7, col 1 to line 7, col 4 of module Dumps>: 4:4".to_string()
            ),
            (
                2772,
                "<Back line 8, col 1 to line 8, col 4 of module Dumps>: 1:2".to_string()
            ),
            (2202, "End of statistics.".to_string()),
        ],
        "{cov:#?}"
    );
    let at = |code| cov.iter().position(|(c, ..)| *c == code);
    assert!(at(2201) > at(2193) && at(2202) < at(2199), "{cov:#?}");
    // under a SPECIFICATION, the initial predicate is the one the formula opens with
    let spec_cov = coverage(&framed(&outs[4]));
    assert_eq!(
        spec_cov[1],
        (
            2773,
            "<Begin line 10, col 1 to line 10, col 5 of module Dumps>: 1:1".to_string()
        ),
        "{spec_cov:#?}"
    );

    // -dump adds TLC's extensions, and -dump dot colors each action's edges, with a legend
    assert_eq!(read(&dirs[2], "states.dump"), DUMPS_STATES);
    let dot = read(&dirs[3], "graph.dot");
    assert!(
        dot.contains("[label=\"Back\",color=\"3\",fontcolor=\"3\"];")
            && dot.trim_end().ends_with(
                "subgraph cluster_legend {graph[style=bold];label = \"Next State Actions\" style=\"solid\"\n\
                 node [ labeljust=\"l\",colorscheme=\"paired12\",style=filled,shape=record ]\n\
                 Back [label=\"Back\",fillcolor=3]\nStep [label=\"Step\",fillcolor=2]\n}}"
            ),
        "{dot}"
    );

    let Some(cp) = tlc_with_community_modules() else {
        eprintln!(
            "skipped TLC's side: no TLC (set TLA2TOOLS_JAR, or put tla2tools.jar in tools/), no CommunityModules-deps.jar beside it, or no java"
        );
        return;
    };
    let theirs: Vec<PathBuf> = (0..5)
        .map(|i| {
            let dir = work.path().join(format!("t{i}"));
            std::fs::create_dir(&dir).expect("a run directory");
            dir
        })
        .collect();
    let touts: Vec<String> = std::thread::scope(|s| {
        let handles: Vec<_> = runs
            .iter()
            .zip(&theirs)
            .map(|(args, dir)| {
                let (cp, meta) = (&cp, work.path().join(dir.file_name().expect("a name")));
                s.spawn(move || stdout(&tlc_from(cp, dir, &meta.with_extension("meta"), args)))
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("TLC finished"))
            .collect()
    });
    for (i, file) in [
        (0, "inv.json"),
        (0, "inv.tla"),
        (1, "live.json"),
        (1, "live.tla"),
        (2, "states.dump"),
    ] {
        assert_eq!(read(&dirs[i], file), read(&theirs[i], file), "{file}");
    }
    assert_eq!(
        dot_shape(&read(&dirs[3], "graph.dot")),
        dot_shape(&read(&theirs[3], "graph.dot"))
    );
    for i in [0, 1] {
        assert_eq!(
            steps(&framed(&outs[i])),
            steps(&framed(&touts[i])),
            "{}",
            touts[i]
        );
    }
    for i in [2, 4] {
        assert_eq!(
            coverage(&framed(&outs[i])),
            coverage(&framed(&touts[i])),
            "{}",
            touts[i]
        );
    }
}

#[test]
fn malformed_cfgs_get_tlcs_codes() {
    let cases: [(&str, u16); 6] = [
        // a keyword at the end of the file
        ("CONSTANT Limit = 3\nINIT", 5003),
        (
            "CONSTANT Limit = 3\nINIT Init\nINIT Init\nNEXT Next\n",
            5004,
        ),
        ("CONSTANT Limit 3\nINIT Init\nNEXT Next\n", 5006),
        // a string the line ends inside
        ("CONSTANT Limit = \"abc\nINIT Init\nNEXT Next\n", 5007),
        // TLC lexes as it parses, so the repeated section before the bad string is the error
        ("INIT Init\nINIT Init\nCONSTANT Limit = \"abc\n", 5004),
        // and reads a repeated section's value before it finds the section repeated
        ("CONSTANT Limit = 3\nINIT Init\nNEXT Next\nINIT", 5003),
    ];
    let work = tempfile::tempdir().expect("a temporary directory");
    let spec = repo().join(DIR).join("Counter");
    let spec = spec.to_str().expect("a UTF-8 path");
    let jar = tlc_jar().map(std::ffi::OsString::from);
    for (i, (text, code)) in cases.into_iter().enumerate() {
        let cfg = work.path().join(format!("c{i}.cfg"));
        std::fs::write(&cfg, text).expect("write the cfg");
        let args = [
            "-tool",
            "-config",
            cfg.to_str().expect("a UTF-8 path"),
            spec,
        ];
        let ours = tlc_in(work.path(), &args);
        assert_eq!(ours.status.code(), Some(151), "{text:?}");
        let f = frames(&stdout(&ours));
        let c = codes(&f);
        assert_eq!(c[c.len() - 2..], [code, 2186], "{text:?}: {f:#?}");
        assert_eq!(f[f.len() - 2].1, 1, "{text:?}: {f:#?}");
        if let Some(jar) = &jar {
            let meta = work.path().join(format!("m{i}"));
            let theirs = tlc_from(jar, work.path(), &meta, &args);
            assert_eq!(theirs.status.code(), Some(151), "{text:?}");
            let t = codes(&framed(&stdout(&theirs)));
            assert_eq!(t[t.len() - 2..], [code, 2186], "TLC on {text:?}");
        }
    }
}

/// The runs of `closing_steps_initial_states_aliases_and_parameters_dump_as_tlc_does`, each
/// in a working directory of its own
fn more_dump_runs(repo: &Path) -> [Vec<String>; 5] {
    let spec = |p: &str| repo.join(p).to_string_lossy().into_owned();
    let v = |args: &[&str]| args.iter().map(|a| a.to_string()).collect::<Vec<_>>();
    [
        // a liveness counterexample that stutters on its initial state
        [
            v(&[
                "-config",
                "CounterLiveness.cfg",
                "-dumpTrace",
                "json",
                "s.json",
                "-dumpTrace",
                "tla",
                "s.tla",
            ]),
            vec![spec("tests/specs/tlc/Counter")],
        ]
        .concat(),
        // a PROPERTY an initial state fails
        [
            v(&["-tool", "-dumpTrace", "json", "i.json"]),
            vec![spec("tests/specs/InitProp")],
        ]
        .concat(),
        // an ALIAS that formats each field
        [
            v(&[
                "-tool",
                "-difftrace",
                "-config",
                "AliasTraceFormatted.cfg",
                "-dumpTrace",
                "json",
                "a.json",
            ]),
            vec![spec("tests/specs/AliasTrace")],
        ]
        .concat(),
        [
            v(&["-tool", "-coverage", "1", "-config", "ParamsAll.cfg"]),
            vec![spec("tests/specs/tlc/Params")],
        ]
        .concat(),
        [
            v(&["-dumpTrace", "json", "p.json", "-dumpTrace", "tla", "p.tla"]),
            vec![spec("tests/specs/tlc/Params")],
        ]
        .concat(),
    ]
}

/// A trace dump holds values TLC's printed text makes ambiguous, a step called with values whose
/// text holds commas, a cycle that stutters on the state a step reached, and a whole cycle as
/// TLA+ text. Every expected text is TLC faafd17's, which writes a state's variables by name
#[test]
fn values_calls_and_cycles_dump_as_tlc_does() {
    let dumped = |name: &str, exit: i32, args: &[&str]| -> (Value, String) {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let spec = repo().join(DIR).join(name);
        let args = [
            args,
            &["-dumpTrace", "json", "t.json", "-dumpTrace", "tla", "t.tla"],
            &[spec.to_str().expect("a UTF-8 path")],
        ]
        .concat();
        let out = tlc_in(dir.path(), &args);
        assert_eq!(out.status.code(), Some(exit), "{name}: {}", stdout(&out));
        let read = |file| std::fs::read_to_string(dir.path().join(file)).expect("the dump");
        let json = serde_json::from_str(&read("t.json")).expect("json");
        (json, read("t.tla"))
    };

    let (values, _) = dumped("DumpValues", 12, &[]);
    assert_eq!(
        values["counterexample"]["state"][0][1]["v"],
        serde_json::json!({
            "neg": -3, "quote": "x\"y", "mv": "M", "set": [], "seq": [],
            "nested": [[], [1, 2, 3]], "pair": {"p": 1, "q": [true, "a"]},
            "ints": {"1": 1, "3": 3}, "tuples": {"<<1, 2>>": -1},
            "mixed": {"a": 1, "b": 2}, "models": {"M": 2}, "named": ["M", "4B"],
        }),
        "{values}"
    );

    let (calls, _) = dumped("DumpCalls", 12, &[]);
    let sent = &calls["counterexample"]["action"][0][1];
    assert_eq!(sent["name"], "Send", "{calls}");
    assert_eq!(sent["parameters"], serde_json::json!(["p", "t", "r", "f"]));
    assert_eq!(
        sent["context"],
        serde_json::json!({
            "p": "p1", "t": [0, "a,b"], "r": {"k": [1, 2]}, "f": {"1": 2, "3": 4},
        }),
        "{calls}"
    );

    let (stutter, _) = dumped("DumpStutter", 13, &[]);
    let actions = stutter["counterexample"]["action"]
        .as_array()
        .expect("actions");
    assert_eq!(actions.len(), 2, "{stutter}");
    let [from, step, to] = &actions[1].as_array().expect("a step")[..] else {
        panic!("{stutter}");
    };
    assert_eq!((&from[0], &to[0]), (&2.into(), &2.into()), "{stutter}");
    assert_eq!(step["name"], "Step", "{stutter}");
    assert_eq!(step["context"], serde_json::json!({"i": 1}), "{stutter}");

    let (_, cycle) = dumped("Dumps", 13, &["-config", "DumpsLiveness.cfg"]);
    assert_eq!(cycle, DUMPS_CYCLE_TLA);
}

#[test]
fn closing_steps_initial_states_aliases_and_parameters_dump_as_tlc_does() {
    let runs = more_dump_runs(&repo());
    let work = tempfile::tempdir().expect("a temporary directory");
    let dirs = |side: &str| -> Vec<PathBuf> {
        (0..runs.len())
            .map(|i| {
                let dir = work.path().join(format!("{side}{i}"));
                std::fs::create_dir(&dir).expect("a run directory");
                dir
            })
            .collect()
    };
    let ours = dirs("w");
    let outs: Vec<String> = std::thread::scope(|s| {
        let handles: Vec<_> = runs
            .iter()
            .zip(&ours)
            .map(|(args, dir)| {
                s.spawn(move || {
                    let args: Vec<&str> = args.iter().map(String::as_str).collect();
                    stdout(&tlc_in(dir, &args))
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("the run finished"))
            .collect()
    });
    let read = |dir: &Path, file: &str| {
        std::fs::read_to_string(dir.join(file)).unwrap_or_else(|e| panic!("{file}: {e}"))
    };

    // a lasso that stutters on its initial state closes with TLC's unnamed step
    assert_eq!(
        read(&ours[0], "s.json"),
        r#"{"counterexample":{"action":[[[1,{"x":0}],{"name":"UnnamedAction","location":{"beginLine":0,"beginColumn":0,"endLine":0,"endColumn":0,"module":"--TLA+ BUILTINS--"}},[1,{"x":0}]]],"state":[[1,{"x":0}]]},"vars":["x"]}"#
    );
    // the initial state a PROPERTY fails is in the message and the dump
    let init = framed(&outs[1]);
    assert!(
        init.iter().any(|(c, class, t)| (*c, *class) == (2108, 1)
            && t == "Property NoZero is violated by the initial state:\nx = 0\n"),
        "{init:#?}"
    );
    assert_eq!(
        read(&ours[1], "i.json"),
        r#"{"counterexample":{"action":[],"state":[[1,{"x":0}]]},"vars":["x"]}"#
    );
    // each line a `_format` writes is diffed apart, and the dump keeps the `_format` field
    let alias = framed(&outs[2]);
    assert_eq!(steps(&alias)[2], "3: <Bump>\n2 <- count\n", "{alias:#?}");
    let a: Value = serde_json::from_str(&read(&ours[2], "a.json")).expect("json");
    assert_eq!(a["vars"], serde_json::json!(["pc", "count", "_format"]));
    assert_eq!(
        a["counterexample"]["state"][0],
        serde_json::json!([1, {"_format": "%2$s <- %1$s%n", "count": 0, "pc": "start"}])
    );
    // an action with parameters is placed by its name and parameter list, and its steps
    // record the values it was called with
    assert_eq!(
        coverage(&framed(&outs[3]))[2],
        (
            2772,
            "<Step line 6, col 1 to line 6, col 7 of module Params>: 5:16".to_string()
        )
    );
    assert_eq!(
        read(&ours[4], "p.json"),
        r#"{"counterexample":{"action":[[[1,{"x":0}],{"name":"Step","location":{"beginLine":6,"beginColumn":12,"endLine":6,"endColumn":30,"module":"Params"},"context":{"i":1},"parameters":["i"]},[2,{"x":1}]],[[2,{"x":1}],{"name":"Step","location":{"beginLine":6,"beginColumn":12,"endLine":6,"endColumn":30,"module":"Params"},"context":{"i":2},"parameters":["i"]},[3,{"x":3}]]],"state":[[1,{"x":0}],[2,{"x":1}],[3,{"x":3}]]},"vars":["x"]}"#
    );
    assert!(
        read(&ours[4], "p.tla").contains(", context |-> [i |-> 2], parameters |-> <<\"i\">>]"),
        "{}",
        read(&ours[4], "p.tla")
    );

    let Some(cp) = tlc_with_community_modules() else {
        eprintln!(
            "skipped TLC's side: no TLC (set TLA2TOOLS_JAR, or put tla2tools.jar in tools/), no CommunityModules-deps.jar beside it, or no java"
        );
        return;
    };
    let theirs = dirs("t");
    let touts: Vec<String> = std::thread::scope(|s| {
        let handles: Vec<_> = runs
            .iter()
            .zip(&theirs)
            .map(|(args, dir)| {
                let (cp, meta) = (&cp, dir.with_extension("meta"));
                s.spawn(move || {
                    let args: Vec<&str> = args.iter().map(String::as_str).collect();
                    stdout(&tlc_from(cp, dir, &meta, &args))
                })
            })
            .collect();
        handles
            .into_iter()
            .map(|h| h.join().expect("TLC finished"))
            .collect()
    });
    for (i, file) in [(0, "s.json"), (1, "i.json"), (2, "a.json"), (4, "p.json")] {
        assert_eq!(read(&ours[i], file), read(&theirs[i], file), "{file}");
    }
    // the module is named by the path as given, so only the files' names differ
    assert_eq!(read(&ours[0], "s.tla"), read(&theirs[0], "s.tla"));
    assert_eq!(read(&ours[4], "p.tla"), read(&theirs[4], "p.tla"));
    assert_eq!(steps(&alias), steps(&framed(&touts[2])), "{}", touts[2]);
    let tinit = framed(&touts[1]);
    let message = |f: &[(u16, u8, String)]| f.iter().find(|(c, ..)| *c == 2108).cloned();
    assert_eq!(message(&init), message(&tinit), "{}", touts[1]);
    assert_eq!(
        coverage(&framed(&outs[3])),
        coverage(&framed(&touts[3])),
        "{}",
        touts[3]
    );
}

/// A successor a CONSTRAINT or an ACTION_CONSTRAINT prunes counts under the action that
/// generated it, so `Up`, whose every successor is pruned, still generated two states
#[test]
fn coverage_counts_pruned_successors_as_tlc_does() {
    let work = tempfile::tempdir().expect("a temporary directory");
    let dir = work.path();
    std::fs::write(
        dir.join("Prune.tla"),
        r"---- MODULE Prune ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y \in {0, 1}
Add(k) == x < 3 /\ x' = x + k /\ y' = y
Up == x = 0 /\ x' = 9 /\ y' = y
Swap == y' = 1 - y /\ x' = x
Never == FALSE /\ UNCHANGED <<x, y>>
Next == (\E k \in {1, 2} : Add(k)) \/ Up \/ Swap \/ Never
Small == x < 4
Step == ~(x = 2 /\ x' = 3)
====
",
    )
    .expect("the module");
    let actions = |out: &str| -> Vec<String> {
        coverage(&framed(out))
            .into_iter()
            .filter(|(c, _)| *c == 2772)
            .map(|(_, t)| t)
            .collect()
    };
    for (cfg, constraint) in [
        ("State.cfg", "CONSTRAINT Small"),
        ("Step.cfg", "CONSTRAINT Small\nACTION_CONSTRAINT Step"),
    ] {
        std::fs::write(
            dir.join(cfg),
            format!("INIT Init\nNEXT Next\n{constraint}\n"),
        )
        .expect("the cfg");
        let args = ["-tool", "-coverage", "1", "-config", cfg, "Prune"];
        for backend in crate::harness::active_backends(&["interp", "auto", "jit", "rustc"]) {
            let ours = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .arg("tlc")
                .args(args)
                .env("WARPSPEC_CPU_BACKEND", backend)
                .env("WARPSPEC_CACHE_DIR", cache_dir())
                .env("WARPSPEC_NO_GPU", "1")
                .current_dir(dir)
                .output()
                .expect("run warpspec tlc");
            let text = stdout(&ours);
            assert_eq!(ours.status.code(), Some(0), "{cfg} {backend}: {text}");
            assert_eq!(
                actions(&text),
                [
                    "<Add line 5, col 1 to line 5, col 6 of module Prune>: 6:12",
                    "<Up line 6, col 1 to line 6, col 2 of module Prune>: 0:2",
                    "<Swap line 7, col 1 to line 7, col 4 of module Prune>: 0:8",
                    "<Never line 8, col 1 to line 8, col 5 of module Prune>: 0:0",
                ],
                "{cfg} {backend}"
            );
            // with Init's two states, the rows add up to the total
            assert!(
                text.contains("24 states generated, 8 distinct states found"),
                "{cfg} {backend}: {text}"
            );
        }
        let Some(jar) = tlc_jar() else {
            eprintln!("skipped TLC's side: no TLC or no java");
            continue;
        };
        let theirs = stdout(&tlc_from(
            jar.as_os_str(),
            dir,
            &dir.join(cfg).with_extension("meta"),
            &args,
        ));
        let ours = stdout(&tlc_in(dir, &args));
        assert_eq!(actions(&ours), actions(&theirs), "{cfg}: {theirs}");
    }
}

#[test]
fn refuses_two_dumps_into_one_file() {
    let work = tempfile::tempdir().expect("a temporary directory");
    let spec = repo().join(DIR).join("Counter");
    let spec = spec.to_str().expect("a UTF-8 path");
    // TLC writes both and keeps the last, saying it wrote each
    for args in [
        &[
            "-tool",
            "-dumpTrace",
            "json",
            "both",
            "-dumpTrace",
            "tla",
            "both",
            spec,
        ][..],
        &[
            "-tool",
            "-dump",
            "s.dump",
            "-dumpTrace",
            "json",
            "s.dump",
            spec,
        ],
    ] {
        let out = tlc_in(work.path(), args);
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        let f = frames(&stdout(&out));
        assert_eq!(f[1].0, 1102, "{f:#?}");
        assert!(f[1].2.contains("would both be written to"), "{f:#?}");
    }
    assert_eq!(
        std::fs::read_dir(work.path())
            .expect("the directory")
            .count(),
        0
    );
}

/// TLCEval and ToString under -maxSetSize 11: TLC keeps an interval or an enumeration of 12
/// members as it is written, and lists a filter or an image, which is one member too many
#[test]
fn tlc_eval_and_to_string_refuse_sets_past_the_configured_bound() {
    let written = "{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12}";
    let filter = r"{n \in 1..12 : n > 0}";
    let image = r"{n * 2 : n \in 1..12}";
    let mut cases = vec![
        ("TLCEval(1..12) = 1..12".to_owned(), true),
        (r#"ToString(1..12) = "1..12""#.to_owned(), true),
        ("TLCEval(<<1..12>>) = <<1..12>>".to_owned(), true),
        (r#"ToString(<<1..12>>) = "<<1..12>>""#.to_owned(), true),
        (format!("TLCEval({written}) = 1..12"), true),
        (format!("TLCEval(<<{written}>>) = <<1..12>>"), true),
    ];
    for set in [filter, image] {
        for op in ["TLCEval", "ToString"] {
            cases.push((format!("{op}({set}) = {op}({set})"), false));
            cases.push((format!("{op}(<<{set}>>) = {op}(<<{set}>>)"), false));
        }
    }
    let dir = tempfile::tempdir().expect("a temporary directory");
    for (i, (assume, passes)) in cases.iter().enumerate() {
        let name = format!("Bound{i}");
        std::fs::write(
            dir.path().join(format!("{name}.tla")),
            format!("---- MODULE {name} ----\nEXTENDS Integers, TLC\nASSUME {assume}\n====\n"),
        )
        .expect("write the spec");
        std::fs::write(dir.path().join(format!("{name}.cfg")), "").expect("write the cfg");
        for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
            let out = tlc_on(
                backend,
                dir.path(),
                &["-workers", "1", "-maxSetSize", "11", &name],
            );
            let text = stdout(&out);
            let want = if *passes { 0 } else { 10 };
            assert_eq!(
                out.status.code(),
                Some(want),
                "{assume} ({backend}): {text}"
            );
            assert_eq!(
                text.contains("Attempted to construct a set with too many elements (>11)."),
                !passes,
                "{assume} ({backend}): {text}"
            );
        }
    }
}

/// The JIT decodes sets of integers, records, records of unlike fields and sets from the keys
/// it packs, so the states it dumps are the ones the interpreter holds as values. TLC dumps
/// the same states
#[test]
fn sparse_states_dump_alike_on_every_cpu_backend() {
    for (spec, states) in [
        ("SparseSet", 18_810),
        ("SparseInts", 11_396),
        ("SparseNested", 350),
        ("SparseMem", 2_292),
    ] {
        let dumped = |backend: &str| {
            let dir = tempfile::tempdir().expect("a temporary directory");
            let file = dir.path().join("states");
            let out = tlc_on(
                backend,
                &repo(),
                &[
                    "-workers",
                    "1",
                    "-dump",
                    file.to_str().expect("a UTF-8 path"),
                    &format!("specs/regress/{spec}"),
                ],
            );
            assert_eq!(
                out.status.code(),
                Some(0),
                "{spec} {backend}: {}",
                stdout(&out)
            );
            let text = std::fs::read_to_string(file.with_extension("dump")).expect("the dump");
            let mut bodies: Vec<String> = text
                .split("\n\n")
                .filter_map(|state| state.trim().split_once('\n'))
                .map(|(header, body)| {
                    assert!(header.starts_with("State "), "{spec} {backend}: {header}");
                    body.to_owned()
                })
                .collect();
            bodies.sort_unstable();
            bodies
        };
        let held = dumped("interp");
        assert_eq!(held.len(), states, "{spec}");
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            assert!(dumped(backend) == held, "{spec} {backend}");
        }
        if spec == "SparseMem" {
            assert!(
                held.iter()
                    .any(|s| s.contains("/\\ ss = {{1}}\n/\\ cur = {2}\n/\\ msgs = {[a |-> 1]}")),
                "{held:?}"
            );
        }
    }
}

/// TLC's warning for a SYMMETRY with temporal PROPERTIES, word for word
const SYMMETRY_WARNING: &str = "Declaring symmetry during liveness checking is dangerous. It might cause TLC to miss violations of the stated liveness properties. Please check liveness without symmetry defined.";

/// Under a SYMMETRY, `warpspec tlc` checks temporal PROPERTIES over every state, as
/// `warpspec check` does, rather than over the orbits as TLC does, where TLC's verdict is
/// unsound (SymFairExit reports a violation no behavior has, SymEdges misses one). TLC's
/// warning about the orbits does not apply, so it is never printed
#[test]
fn symmetry_liveness_is_checked_over_every_state() {
    for (spec, exit) in [
        ("specs/regress/SymFairExit", 0),
        ("specs/regress/SymEdges", 13),
    ] {
        for flags in [&["-tool"][..], &["-tool", "-nowarning"]] {
            let out = tlc(&[flags, &[spec]].concat());
            let f = frames(&stdout(&out));
            assert_eq!(out.status.code(), Some(exit), "{spec} {flags:?}: {f:#?}");
            assert!(f.iter().all(|(c, ..)| *c != 2279), "{spec}: {f:#?}");
        }
    }
    // without -tool, neither TLC's warning nor a note about the orbits is printed
    let plain = tlc(&["specs/regress/SymEdges"]);
    assert_eq!(plain.status.code(), Some(13));
    assert!(
        !stdout(&plain).contains(SYMMETRY_WARNING),
        "{}",
        stdout(&plain)
    );
    let said: Vec<String> = String::from_utf8_lossy(&plain.stderr)
        .lines()
        .filter(|l| l.contains("symmetry"))
        .map(str::to_string)
        .collect();
    assert_eq!(said, Vec::<String>::new());
    // the option that asked for the sound check changes nothing, as the check is always sound
    let sound = "--sound-symmetry-liveness";
    for (spec, exit) in [
        ("specs/regress/SymFairExit", 0),
        ("specs/regress/SymEdges", 13),
    ] {
        let untimed = |o: &std::process::Output| {
            frames(&stdout(o))
                .into_iter()
                .map(|(code, class, text)| match text.contains(" at ") {
                    // a clock time or a rate
                    true => (code, class, String::new()),
                    false => (code, class, text),
                })
                .filter(|(c, ..)| ![2185, 2186].contains(c))
                .collect::<Vec<_>>()
        };
        let (asked, plain) = (tlc(&["-tool", sound, spec]), tlc(&["-tool", spec]));
        assert_eq!(
            asked.status.code(),
            Some(exit),
            "{spec}: {}",
            stdout(&asked)
        );
        assert_eq!(untimed(&asked), untimed(&plain), "{spec}");
        assert_eq!(asked.stderr, plain.stderr, "{spec}");
    }

    // TLC's own verdict over the orbits, with its warning, when TLC is at hand
    let Some(jar) = tlc_jar() else {
        eprintln!(
            "skipped TLC's frame: no TLC (set TLA2TOOLS_JAR, or put tla2tools.jar in tools/) or no java"
        );
        return;
    };
    let meta = tempfile::tempdir().expect("a temporary directory");
    let theirs = tlc_from(
        jar.as_os_str(),
        &repo().join("specs/regress"),
        meta.path(),
        &["-tool", "SymFairExit"],
    );
    let f = framed(&String::from_utf8_lossy(&theirs.stdout));
    assert_eq!(theirs.status.code(), Some(13));
    assert!(
        f.contains(&(2279, 3, SYMMETRY_WARNING.to_string())),
        "{f:#?}"
    );
}

#[test]
fn nowarning_walks_next_after_every_variable_is_assigned() {
    // TLC's -nowarning also turns off its Boolean test of what is left of Next once every
    // variable is assigned (Tool.java getNextStates0, TLCGlobals.warn), so `x' = x /\ (x = 0
    // \/ x = 0)` generates 2 successors under it and 1 without (TLC 2026.11.28: 3 and 2
    // generated)
    let spec = repo().join("crates/interp/tests/specs/PlainOr");
    let spec = spec.to_str().expect("a UTF-8 path");
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc"]) {
        for (flags, generated) in [(&[][..], 2), (&["-nowarning"][..], 3)] {
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .arg("tlc")
                .args(flags)
                .arg(spec)
                .env("WARPSPEC_CPU_BACKEND", backend)
                .env("WARPSPEC_CACHE_DIR", cache_dir())
                .env("WARPSPEC_NO_GPU", "1")
                .current_dir(repo())
                .output()
                .expect("run warpspec tlc");
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(0), "{backend} {flags:?}: {text}");
            assert!(
                text.contains(&format!(
                    "{generated} states generated, 1 distinct states found"
                )),
                "{backend} {flags:?}: {text}"
            );
        }
    }
    let Some(jar) = tlc_jar() else {
        return;
    };
    let work = tempfile::tempdir().expect("a work directory");
    for (flags, generated) in [(&[][..], 2), (&["-nowarning"][..], 3)] {
        let mut args = flags.to_vec();
        args.push(spec);
        let theirs = stdout(&tlc_from(
            jar.as_os_str(),
            work.path(),
            &work.path().join(format!("meta{generated}")),
            &args,
        ));
        assert!(
            theirs.contains(&format!(
                "{generated} states generated, 1 distinct states found"
            )),
            "TLC {flags:?}: {theirs}"
        );
    }
}

/// The cold default check closes with the totals at the failure, not the
/// snapshot from before the failing level
#[test]
fn a_cold_error_closes_with_tlcs_totals() {
    for (module, code, cause) in [
        ("GetUnset", 75, "TLCGet(0) was undefined."),
        ("BadAssert", 14, "the second argument was:\n\"bad\""),
    ] {
        let cache = tempfile::tempdir().expect("a cache directory");
        let spec = format!("crates/interp/tests/specs/{module}");
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["tlc", "-workers", "1", &spec])
            .env_remove("WARPSPEC_TIER0")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env("WARPSPEC_CACHE_DIR", cache.path())
            .env("WARPSPEC_NO_GPU", "1")
            .current_dir(repo())
            .output()
            .expect("run warpspec tlc");
        let text = stdout(&out);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(code), "{module}: {text}{err}");
        assert!(err.is_empty(), "{module}: {err}");
        assert!(
            text.contains(cause)
                && text.contains("State 1: <Initial predicate>\nx = 0\n")
                && !text.contains("State 2:"),
            "{module}: {text}"
        );
        assert!(
            text.contains("1 states generated, 1 distinct states found, 0 states left on queue."),
            "{module}: {text}"
        );
    }
}

/// `tlc(args)` checked by the tier-0 interpreter alone
fn tlc_interp(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .arg("tlc")
        .args(args)
        .env("WARPSPEC_CPU_BACKEND", "interp")
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_NO_GPU", "1")
        .current_dir(repo())
        .output()
        .expect("run warpspec tlc")
}

#[test]
fn tier0_closes_a_failure_with_tlcs_totals_where_it_stopped() {
    // (module, exit, Init's message, the closing totals and depth), each as TLC 2026.11.28
    // prints them with one worker; TLC prints none of them for an initial state that violates
    // an invariant, and no Init message for an error before Init finished
    type Case = (
        &'static str,
        i32,
        Option<(u16, &'static str)>,
        Option<(&'static str, &'static str)>,
    );
    let cases: &[Case] = &[
        (
            "ViolationCounts",
            12,
            Some((2190, "1 distinct state generated")),
            Some((
                "2 states generated, 2 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 2.",
            )),
        ),
        (
            "DeadL2",
            11,
            Some((2190, "2 distinct states generated")),
            Some((
                "5 states generated, 5 distinct states found, 1 states left on queue.",
                "The depth of the complete state graph search is 3.",
            )),
        ),
        (
            "DeadInitDup",
            11,
            Some((2191, "3 states generated, with 2 of them distinct")),
            Some((
                "3 states generated, 2 distinct states found, 1 states left on queue.",
                "The depth of the complete state graph search is 1.",
            )),
        ),
        (
            "NoInitCounts",
            0,
            Some((2191, "1 state generated, with 0 of them distinct")),
            Some((
                "1 states generated, 0 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 1.",
            )),
        ),
        (
            "ViewCounts",
            0,
            Some((2191, "2 states generated, with 1 of them distinct")),
            Some((
                "3 states generated, 1 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 1.",
            )),
        ),
        ("InitViol", 12, None, None),
        // an action property's violation leaves the rest of its level on the queue
        (
            "QueueAction",
            13,
            Some((2190, "1 distinct state generated")),
            Some((
                "4 states generated, 3 distinct states found, 1 states left on queue.",
                "The depth of the complete state graph search is 2.",
            )),
        ),
    ];
    for &(module, code, init, closing) in cases {
        let spec = format!("crates/interp/tests/specs/{module}");
        let out = tlc_interp(&["-tool", "-workers", "1", &spec]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(code), "{module}: {text}");
        let f = frames(&text);
        let msg = |c: u16| -> Option<&str> {
            f.iter()
                .find(|(code, ..)| *code == c)
                .map(|(.., t)| t.as_str())
        };
        let got_init = [2190, 2191].into_iter().find_map(|c| {
            msg(c).map(|t| {
                let t = t.trim_start_matches("Finished computing initial states: ");
                (c, t.split(" at ").next().unwrap_or(t).trim_end_matches('.'))
            })
        });
        assert_eq!(got_init, init, "{module}: {text}");
        assert_eq!(msg(2199).zip(msg(2194)), closing, "{module}: {text}");
    }
}

#[test]
fn tool_trace_includes_action_call_and_honors_max_set_size() {
    // GeneratedLabel: TLC -tool state 2 carries the parameterized call `<A(1)>`
    let out = tlc(&[
        "-tool",
        "-workers",
        "1",
        "crates/interp/tests/specs/GeneratedLabel",
    ]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(12), "{text}");
    let f = frames(&text);
    assert!(
        f.iter()
            .any(|(c, class, t)| (*c, *class) == (2217, 4) && t == "2: <A(1)>\nx = 1\n"),
        "{f:#?}"
    );
    // UnionLimitOutput: default 1,000,000 limit exits 75; `-maxSetSize 1100000` exits 0
    let over = tlc(&[
        "-tool",
        "-workers",
        "1",
        "crates/interp/tests/specs/UnionLimitOutput",
    ]);
    assert_eq!(over.status.code(), Some(75), "{}", stdout(&over));
    let raised = tlc(&[
        "-tool",
        "-workers",
        "1",
        "-maxSetSize",
        "1100000",
        "crates/interp/tests/specs/UnionLimitOutput",
    ]);
    let text = stdout(&raised);
    assert_eq!(raised.status.code(), Some(0), "{text}");
    let f = frames(&text);
    assert!(
        f.iter().any(|(c, _, t)| *c == 2199
            && t == "2 states generated, 1 distinct states found, 0 states left on queue."),
        "{f:#?}"
    );
    // -maxSetSize 2: TLC's ValueVec starts at capacity 10 so 8-element comprehensions and
    // 4-element unions pass. Init itself lists the 11-element comprehension, so the original
    // Init walk settles it with TLC's error under the JIT as well
    for (spec_path, want_code, want_stats) in [
        (
            "crates/interp/tests/specs/WideSetsMap8",
            0,
            "16 states generated, 8 distinct states found, 0 states left on queue.",
        ),
        (
            "crates/interp/tests/specs/WideSetsCup4",
            0,
            "2 states generated, 1 distinct states found, 0 states left on queue.",
        ),
        (
            "crates/interp/tests/specs/WideSetsMap11",
            75,
            "0 states generated, 0 distinct states found, 0 states left on queue.",
        ),
    ] {
        for backend in ["auto", "interp", "jit"] {
            let out = tlc_on(
                backend,
                &repo(),
                &["-tool", "-workers", "1", "-maxSetSize", "2", spec_path],
            );
            let text = stdout(&out);
            assert_eq!(
                out.status.code(),
                Some(want_code),
                "{spec_path} ({backend}): {text}"
            );
            let f = frames(&text);
            assert!(
                f.contains(&(2199, 0, want_stats.to_string())),
                "{spec_path} ({backend}): {f:#?}"
            );
        }
    }
    // IncompleteNext and DivInView report TLC's exact exit code and closing totals in `warpspec tlc`
    for (spec_path, want_code, want_stats) in [
        (
            "crates/interp/tests/specs/IncompleteNext",
            75,
            "2 states generated, 1 distinct states found, 0 states left on queue.",
        ),
        (
            "crates/interp/tests/specs/DivInView",
            255,
            "2 states generated, 1 distinct states found, 0 states left on queue.",
        ),
    ] {
        for backend in ["auto", "interp"] {
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .arg("tlc")
                .args(["-tool", "-workers", "1", spec_path])
                .env("WARPSPEC_CPU_BACKEND", backend)
                .env("WARPSPEC_CACHE_DIR", cache_dir())
                .env("WARPSPEC_NO_GPU", "1")
                .current_dir(repo())
                .output()
                .expect("run warpspec tlc");
            let text = stdout(&out);
            assert_eq!(
                out.status.code(),
                Some(want_code),
                "{spec_path} ({backend}): {text}"
            );
            let f = frames(&text);
            assert!(
                f.iter().any(|(c, _, t)| *c == 2199 && t == want_stats),
                "{spec_path} ({backend}): {f:#?}"
            );
        }
    }
}

/// A refusal before the search has no answer, trace or totals
fn assert_tool_decline(out: &Output, reason: &str) {
    let f = frames(&stdout(out));
    assert_eq!(out.status.code(), Some(1), "{f:#?}");
    assert_eq!(codes(&f), [2262, 1000, 2186], "{f:#?}");
    assert_eq!((f[1].1, f[1].2.as_str()), (1, reason), "{f:#?}");
}

/// A compiled backend's refusal carries a fixed hint, which tells it apart from a runner failure
/// and from an error of TLC's for a caller that reads only TLC's format
fn assert_generation_decline(out: &Output, reason: &str) {
    let hint = warpspec_abi::GENERATION_STOP_HINT;
    assert_tool_decline(out, &format!("{reason}\nhint: {hint}"));
}

#[test]
fn max_set_size_reaches_every_listing_and_leaves_intervals_walkable() {
    // Under -maxSetSize 11 TLC 2026.11.28 lists (1..4) \X (1..4) for TLCEval and ToString
    // and raises its evaluation error (exit 75, x = 0), fingerprints the same product kept
    // in a state only after generating it, and walks (1..12) and (1..1000001) member by
    // member for \subseteq Nat (exit 0). The compiled model cannot tell how TLC built a set,
    // so the original Init walk settles a listing an initial state makes, and the compiled
    // backends refuse one that only a later state makes (exit 1) rather than answer differently
    let ok = "2 states generated, 1 distinct states found, 0 states left on queue.";
    let invariant = "1 states generated, 1 distinct states found, 1 states left on queue.";
    for (spec_path, code, decline, stats) in [
        (
            "crates/interp/tests/specs/EvalProductBound",
            75,
            None,
            invariant,
        ),
        (
            "crates/interp/tests/specs/StringProductBound",
            75,
            Some(format!(
                "unsupported feature: the operator ToString\nhint: {}",
                warpspec_abi::GENERATION_STOP_HINT
            )),
            invariant,
        ),
        // TLC fingerprints the product only after it has counted the initial state
        (
            "crates/interp/tests/specs/StateProductBound",
            75,
            None,
            "1 states generated, 0 distinct states found, 0 states left on queue.",
        ),
        ("crates/interp/tests/specs/RangeBound", 0, None, ok),
        (
            "crates/interp/tests/specs/LargeSubset",
            0,
            // the model compiled, so its runner's stop has no hint
            Some("an interval of 1000001 is too large".to_owned()),
            ok,
        ),
    ] {
        for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
            let out = tlc_on(
                backend,
                &repo(),
                &["-tool", "-workers", "1", "-maxSetSize", "11", spec_path],
            );
            if BACKENDS.all.contains(&backend)
                && let Some(reason) = &decline
            {
                assert_tool_decline(&out, reason);
                continue;
            }
            let text = stdout(&out);
            assert_eq!(
                out.status.code(),
                Some(code),
                "{spec_path} ({backend}): {text}"
            );
            let f = frames(&text);
            assert!(
                f.contains(&(2199, 0, stats.to_string())),
                "{spec_path} ({backend}): {f:#?}"
            );
            if spec_path.ends_with("/StateProductBound") {
                let reason = "Attempted to construct a set with too many elements (>11).";
                assert!(
                    f.contains(&(
                        2102,
                        1,
                        format!(
                            "{reason}\nWhile working on the initial state:\nx = (1..4 \\X 1..4)\n"
                        )
                    )),
                    "{f:?}"
                );
                assert!(f.contains(&(2147, 1, format!("TLC was unable to fingerprint.\n\nFingerprint Stack Trace:\n0) line 4, col 13 to line 4, col 28 of module StateProductBound\n\nReason:\n{reason}"))), "{f:?}");
            }
            if code == 0 {
                assert!(
                    f.contains(&(
                        2194,
                        0,
                        "The depth of the complete state graph search is 1.".to_string()
                    )),
                    "{spec_path} ({backend}): {f:#?}"
                );
            }
        }
    }
    // Next lists the product only where the state admits it, so Init settles nothing
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("M.tla"),
        "---- MODULE M ----\nEXTENDS Naturals, FiniteSets, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = Cardinality(TLCEval((1..4) \\X (1..4)))\n====\n",
    )
    .unwrap();
    std::fs::write(dir.path().join("M.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
        let out = tlc_on(
            backend,
            dir.path(),
            &["-tool", "-workers", "1", "-maxSetSize", "11", "M"],
        );
        if BACKENDS.all.contains(&backend) {
            assert_generation_decline(
                &out,
                "set size: building 16 entries may pass TLC's limit of 11",
            );
        } else {
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(75), "{backend}: {text}");
            assert!(
                text.contains("Attempted to construct a set with too many elements (>11)."),
                "{backend}: {text}"
            );
        }
    }
}

#[test]
fn a_quantifier_lists_its_set_under_max_set_size() {
    // Under -maxSetSize 10 TLC lists the 16 functions of [1..4 -> BOOLEAN] for `\E f \in ...`
    // and raises its evaluation error (exit 75), naming the state in its message with no
    // behavior trace
    for backend in ["interp", "auto"] {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .arg("tlc")
            .args([
                "-workers",
                "1",
                "-maxSetSize",
                "10",
                "crates/interp/tests/specs/QuantSetCapSmall",
            ])
            .env("WARPSPEC_CPU_BACKEND", backend)
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .env("WARPSPEC_NO_GPU", "1")
            .current_dir(repo())
            .output()
            .expect("run warpspec tlc");
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(75), "{backend}: {text}");
        for line in [
            "Error: Attempted to construct a set with too many elements (>10).\n\
             While working on the initial state:\nx = 0\n",
            "1 states generated, 1 distinct states found, 1 states left on queue.",
        ] {
            assert!(text.contains(line), "{backend}: {line}\n{text}");
        }
        assert!(
            !text.contains("State 1: <Initial predicate>"),
            "{backend}: {text}"
        );
    }
}

#[test]
fn incomplete_initial_state_formats_as_tlc_2102_without_totals() {
    for backend in ["auto", "interp"] {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .arg("tlc")
            .args([
                "-tool",
                "-workers",
                "1",
                "-config",
                "crates/interp/tests/specs/InitUnassigned.cfg",
                "crates/interp/tests/specs/InitUnassigned.tla",
            ])
            .env("WARPSPEC_CPU_BACKEND", backend)
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .env("WARPSPEC_NO_GPU", "1")
            .current_dir(repo())
            .output()
            .expect("run warpspec tlc");
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(255), "{backend}: {text}");
        let f = frames(&text);
        let c = codes(&f);
        assert!(
            f.iter().any(|(code, _, body)| {
                *code == 2102
                    && body.contains("current state is not a legal state")
                    && body.contains("While working on the initial state:")
                    && body.contains("/\\ x = 0")
                    && body.contains("/\\ y = null")
            }),
            "{backend}: {f:#?}"
        );
        // TLC omits behavior (2121), state step (2217) and closing state totals (2190/2199)
        for absent in [2121, 2217, 2190, 2199] {
            assert!(
                !c.contains(&absent),
                "{backend}: unexpected {absent} in {f:#?}"
            );
        }
    }
}

/// `warpspec tlc -workers 1 ARGS SPEC` on `backend`, from the repository: its exit code and
/// stdout
fn one_worker(backend: &str, spec: &str, args: &[&str]) -> (Option<i32>, String) {
    let spec = format!("{DIR}/{spec}");
    let out = tlc_on(
        backend,
        &repo(),
        &[&["-workers", "1"][..], args, &[spec.as_str()]].concat(),
    );
    (out.status.code(), stdout(&out))
}

/// TLC draws 731 from 0..1000 under -seed 1 before it evaluates Init
#[test]
fn startup_draw_under_a_given_seed_matches_java() {
    for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
        let (code, text) = one_worker(backend, "SeedVerdict", &["-seed", "1", "-fp", "0"]);
        assert_eq!(code, Some(12), "{backend}: {text}");
        assert!(
            text.contains("Invariant Inv is violated by the initial state:\nx = 731"),
            "{backend}: {text}"
        );
        let (code, text) = one_worker(backend, "SeedVerdict", &[]);
        let drawn = text.lines().find(|line| line.parse::<u32>().is_ok());
        let drawn = drawn.unwrap_or_else(|| panic!("{backend}: no draw printed: {text}"));
        // the one draw in 1001 that Inv allows
        if drawn == "106" {
            assert_eq!(code, Some(0), "{backend}: {text}");
            continue;
        }
        assert_eq!(code, Some(12), "{backend}: {text}");
        let error =
            format!("Error: Invariant Inv is violated by the initial state:\nx = {drawn}\n");
        assert!(text.contains(&error), "{backend}: {text}");
    }
}

/// TLC reports where it is installed as `TLCGet("config").install`, which warpspec does not
/// know, so reading it is refused rather than read as "" (TLC 2026.11.28: InstallPossible
/// exits 10, its `_POSSIBLE` never witnessed)
#[test]
fn the_install_path_is_not_known() {
    for backend in BACKENDS {
        let (code, text) = one_worker(backend, "InstallPossible", &["-fp", "0", "-seed", "1"]);
        assert_eq!(code, Some(1), "{backend}: {text}");
        assert!(
            text.contains("Error: TLCGet(\"config\").install: TLC reports the directory its own installation runs from, which warpspec does not know\n"),
            "{backend}: {text}"
        );
    }
}

/// A simulation's mode is "simulate" wherever TLC reads it: in an ASSUME at startup, which a
/// POSTCONDITION reads back from its register, and in Init as the model is generated
/// (TLC 2026.11.28: PostMode exits 10, ModeSim 12 with x = "simulate")
#[test]
fn a_simulation_reads_its_mode_from_startup() {
    let sim = [
        "-simulate",
        "num=1",
        "-seed",
        "1",
        "-fp",
        "0",
        "-depth",
        "2",
    ];
    let run = |spec: &str, verify: fn(Output)| {
        let spec = format!("{DIR}/{spec}");
        runtime_walk(
            &repo(),
            &[&["-workers", "1"][..], &sim, &[&spec]].concat(),
            verify,
        );
    };
    run("PostMode", |out: Output| {
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(10), "{text}");
        assert!(
            text.contains("Error: Postcondition After at line 7, col 10 to line 7, col 50 of module PostMode is false.\n"),
            "{text}"
        );
    });
    run("ModeSim", |out: Output| {
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(12), "{text}");
        assert!(
            text.contains(
                "Error: Invariant Inv is violated by the initial state:\nx = \"simulate\"\n"
            ),
            "{text}"
        );
    });
}

/// TLC evaluates the `_POSSIBLE` predicates on each initial state as it computes it, before
/// that state's invariants and VIEW, so a predicate that fails there is TLC's error, with no
/// counterexample, and closes with the totals of the states computed so far (TLC 2026.11.28:
/// BeforeInitInv, BeforeInitView and InitErrOrder all report the predicate's failed Assert and
/// exit 75)
#[test]
fn an_initial_state_s_possible_failure_comes_before_its_checks() {
    for backend in BACKENDS {
        let (code, text) = one_worker(backend, "BeforeInitInv", &[]);
        assert_eq!(code, Some(75), "{backend}: {text}");
        assert!(
            text.contains("Error: The first argument of Assert evaluated to FALSE; the second argument was:\n\"possible-before-invariant\"\n"),
            "{backend}: {text}"
        );
        assert!(
            text.contains("1 states generated, 0 distinct states found, 0 states left on queue.")
                && text.contains("The depth of the complete state graph search is 1.")
                && !text.contains("Finished computing initial states"),
            "{backend}: {text}"
        );
        assert!(
            !text.contains("The behavior up to this point"),
            "{backend}: {text}"
        );
        assert!(!text.contains("Invariant Inv"), "{backend}: {text}");

        // `-tool` emits Progress(1) plus the same 1 generated / 0 distinct / 0 queued totals
        let (code, tool_text) = one_worker(backend, "BeforeInitInv", &["-tool"]);
        assert_eq!(code, Some(75), "{backend} tool: {tool_text}");
        assert!(
            tool_text.contains("@!@!@STARTMSG 2200:0 @!@!@\nProgress(1) at ")
                && tool_text.contains("1 states generated (")
                && tool_text.contains(" s/min), 0 distinct states found (0 ds/min), 0 states left on queue.")
                && tool_text.contains("@!@!@STARTMSG 2199:0 @!@!@\n1 states generated, 0 distinct states found, 0 states left on queue.\n@!@!@ENDMSG 2199 @!@!@")
                && tool_text.contains("@!@!@STARTMSG 2194:0 @!@!@\nThe depth of the complete state graph search is 1.\n@!@!@ENDMSG 2194 @!@!@"),
            "{backend} tool: {tool_text}"
        );

        let (code, text) = one_worker(backend, "InitErrOrder", &[]);
        assert_eq!(code, Some(75), "{backend}: {text}");
        assert!(
            text.contains("the second argument was:\n\"possible-before-init-error\"\n")
                && text.contains(
                    "1 states generated, 0 distinct states found, 0 states left on queue."
                ),
            "{backend}: {text}"
        );

        // only the second of two initial states fails, after the first is kept
        let dir = tempfile::tempdir().expect("temp dir");
        std::fs::write(
            dir.path().join("PartialInitPossible.tla"),
            "\
---- MODULE PartialInitPossible ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \\in 0..1
Next == UNCHANGED x
Seen == IF x = 1 THEN Assert(FALSE, \"second-init\") ELSE TRUE
====
",
        )
        .unwrap();
        std::fs::write(
            dir.path().join("PartialInitPossible.cfg"),
            "INIT Init\nNEXT Next\n_POSSIBLE Seen\n",
        )
        .unwrap();
        let out = tlc_on(
            backend,
            dir.path(),
            &["-workers", "1", "PartialInitPossible"],
        );
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(75), "{backend} partial: {text}");
        assert!(
            text.contains("the second argument was:\n\"second-init\"\n")
                && text.contains("2 states generated, 1 distinct states found, 1 states left on queue.\nThe depth of the complete state graph search is 1.\n"),
            "{backend} partial: {text}"
        );
    }
    for backend in BACKENDS {
        let (code, text) = one_worker(backend, "BeforeInitView", &[]);
        assert_eq!(code, Some(75), "{backend}: {text}");
        assert!(
            text.contains("the second argument was:\n\"possible-before-view\"\n"),
            "{backend}: {text}"
        );
        assert!(!text.contains("VIEW"), "{backend}: {text}");
    }
}

/// Under -view TLC prints a state whose ALIAS is no record through the VIEW, and one whose
/// ALIAS fails as its variables and `_ALIASEvalError`, state by state (TLC 2026.11.28:
/// AliasFallback prints its second state as 11, AliasFailView as x = 1 and the error)
#[test]
fn view_prints_the_states_an_alias_gives_no_record_for() {
    for backend in BACKENDS {
        let (code, text) = one_worker(backend, "AliasFallback", &["-view"]);
        assert_eq!(code, Some(12), "{backend}: {text}");
        assert!(
            behavior(&text)
                .starts_with("State 1: <Initial predicate>\nalias = 0\n\nState 2: <Next>\n11\n"),
            "{backend}: {text}"
        );
        let (code, text) = one_worker(backend, "AliasFailView", &["-view"]);
        assert_eq!(code, Some(12), "{backend}: {text}");
        assert!(
            behavior(&text).starts_with("State 1: <Initial predicate>\nalias = 0\n\nState 2: <Next>\n/\\ x = 1\n/\\ _ALIASEvalError = "),
            "{backend}: {text}"
        );
    }
}

/// The search that writes `_POSSIBLE`'s witness log meets the states in one-worker TLC's
/// order, so it closes with TLC's totals where TLC stopped (TLC 2026.11.28: MultiStop
/// generates 3 states, finds 3 distinct and leaves 1 queued, at depth 2)
#[test]
fn a_witness_search_closes_with_tlcs_totals_at_the_stop() {
    for backend in BACKENDS {
        let (code, text) = one_worker(backend, "MultiStop", &[]);
        assert_eq!(code, Some(12), "{backend}: {text}");
        assert!(
            text.contains("State 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 2\n"),
            "{backend}: {text}"
        );
        assert!(
            text.contains("[Seen |-> 1, Late |-> 0]"),
            "{backend}: {text}"
        );
        assert!(
            text.contains("3 states generated, 3 distinct states found, 1 states left on queue.\nThe depth of the complete state graph search is 2.\n"),
            "{backend}: {text}"
        );
    }
}

/// The search that writes `_POSSIBLE`'s witness log reports the failure one-worker TLC
/// stops at, with its trace, totals and witnesses, though a deadlock or an invariant earlier
/// in the cfg fails later in the same level (TLC 2026.11.28: InvBeforeDeadlock reports Inv,
/// InvOrder reports B, DeadlockStop the deadlock at x = 2 before x = 13 fails Inv)
#[test]
fn a_witness_search_reports_the_failure_tlc_stops_at() {
    let cases = [
        (
            "InvBeforeDeadlock",
            12,
            "Error: Invariant Inv is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 2\n",
            "[Seen |-> 1, Never |-> 0]",
            "3 states generated, 3 distinct states found, 1 states left on queue.\nThe depth of the complete state graph search is 2.\n",
        ),
        (
            "InvOrder",
            12,
            "Error: Invariant B is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\n",
            "[Seen |-> 1, Late |-> 0]",
            "2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\n",
        ),
        (
            "DeadlockStop",
            11,
            "Error: Deadlock reached.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 2\n",
            "[Seen |-> 1, Late |-> 0]",
            "5 states generated, 5 distinct states found, 2 states left on queue.\nThe depth of the complete state graph search is 3.\n",
        ),
    ];
    for backend in BACKENDS {
        for (spec, exit, trace, witnesses, totals) in cases {
            let (code, text) = one_worker(backend, spec, &[]);
            assert_eq!(code, Some(exit), "{backend} {spec}: {text}");
            assert!(text.contains(trace), "{backend} {spec}: {text}");
            assert!(text.contains(witnesses), "{backend} {spec}: {text}");
            assert!(text.contains(totals), "{backend} {spec}: {text}");
        }
    }
}

/// `TLCGet("config").traces` is TLC's `-simulate num` times its workers as a Java int, read
/// in Init and in a POSTCONDITION alike, with Long.MAX_VALUE for a run with no num (TLC
/// 2026.11.28: SimWorkers starts at x = 2, -2, 2 and -2147483648 below; SimTraces prints
/// 15)
#[test]
fn a_simulation_reports_tlcs_trace_count() {
    let sim = |workers: &'static str, num: Option<&'static str>| {
        let mut args = vec!["-workers", workers, "-simulate"];
        args.extend(num);
        args.extend(["-depth", "1", "-seed", "1"]);
        args
    };
    let cases = [
        (sim("2", Some("num=1")), "x = 2\n"),
        (sim("2", None), "x = -2\n"),
        (sim("2", Some("num=4611686018427387905")), "x = 2\n"),
        (sim("1", Some("num=2147483648")), "x = -2147483648\n"),
    ];
    for (args, state) in &cases {
        let spec = format!("{DIR}/SimWorkers");
        runtime_walk(&repo(), &[&args[..], &[spec.as_str()]].concat(), |out| {
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(12), "{args:?}: {text}");
            assert!(
                text.contains(&format!(
                    "Error: Invariant Inv is violated by the initial state:\n{state}"
                )),
                "{args:?}: {text}"
            );
        });
    }
    let spec = format!("{DIR}/SimTraces");
    let args = [&sim("3", Some("num=5"))[..], &[spec.as_str()]].concat();
    runtime_walk(&repo(), &args, |out| {
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{text}");
        assert!(text.contains("<<\"traces\", 15>>\n"), "{text}");
        assert!(
            text.contains("The number of states generated: 16\n"),
            "{text}"
        );
    });

    // each of the three workers walks two behaviors
    let work = workdir(&["SimWorkerActual.tla", "SimWorkerActual.cfg"]);
    let args = [
        "-workers",
        "3",
        "-simulate",
        "num=2",
        "-depth",
        "2",
        "-seed",
        "3",
        "SimWorkerActual",
    ];
    let verify = |out: Output| {
        let text = stdout(&out).replace("\r\n", "\n");
        assert_eq!(out.status.code(), Some(0), "{text}");
        assert!(text.contains("\n6\n6\n"), "{text}");
        assert!(
            text.contains("The number of states generated: 13\n"),
            "{text}"
        );
    };
    if let Some(cp) = tlc_with_community_modules() {
        verify(tlc_from(&cp, work.path(), &work.path().join("meta"), &args));
    }
    runtime_walk(work.path(), &args, verify);
}

/// TLC reads `-workers` as a Java int of at least 1, `-simulate num` as a Java long and
/// `-depth` as a Java int, and stops with exit 1 on anything else before it checks a state;
/// a count it takes but cannot build the workers' register copies for is refused (TLC
/// 2026.11.28 runs out of memory under -workers 2147483647)
#[test]
fn worker_and_simulation_counts_are_read_as_tlc_reads_them() {
    let spec = format!("{DIR}/NamedWorkerRange");
    let cases: [(&[&str], &str); 5] = [
        (
            &["-workers", "2147483648"],
            "Error: worker number or 'auto' required. But encountered 2147483648",
        ),
        (&["-workers", "0"], "Error: at least one worker required."),
        (
            &["-workers", "zero"],
            "Error: worker number or 'auto' required. But encountered zero",
        ),
        (
            &["-simulate", "num=9223372036854775808", "-depth", "1"],
            "bad value \"9223372036854775808\" for -simulate num",
        ),
        (
            &["-simulate", "-depth", "3000000000"],
            "Error: An integer for trace length required. But encountered 3000000000",
        ),
    ];
    for backend in BACKENDS {
        for (args, why) in cases {
            let out = tlc_on(backend, &repo(), &[args, &[spec.as_str()]].concat());
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(1), "{backend} {args:?}: {text}");
            assert!(text.contains(why), "{backend} {args:?}: {text}");
            assert!(
                !text.contains("states generated"),
                "{backend} {args:?}: {text}"
            );
        }
        let out = tlc_on(backend, &repo(), &["-workers", "2147483647", &spec]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(1), "{backend}: {text}");
        assert!(
            text.contains("it holds a copy of each of the 1 named registers for each of TLC's 2147483647 workers, more than the 1048576 copies warpspec builds"),
            "{backend}: {text}"
        );
    }
}

/// One run TLC and warpspec answer alike: the fixtures copied into a fresh directory, a file
/// written there first, TLC's options, its exit code, text it prints and does not print once
/// each state's action location is dropped, and a file the run leaves behind
struct Agree {
    files: &'static [&'static str],
    seed: Option<(&'static str, &'static str)>,
    args: &'static [&'static str],
    exit: i32,
    says: &'static [&'static str],
    lacks: &'static [&'static str],
    leaves: Option<(&'static str, &'static str)>,
    backends: &'static [&'static str],
}

/// What TLC and both CPU backends agree on where warpspec once answered differently: Init's
/// Boolean disjunctions, the stop a witness search meets first and its totals, an error
/// among pruned successors or in a CONSTRAINT or ACTION_CONSTRAINT, the startup
/// values a VIEW and an ALIAS read, a `-postCondition`
/// module's scope and a `-userFile`'s offset (TLC 2026.11.28)
const AGREE: &[Agree] = &[
    // TLC reaches the later Assert while recovering the same action, before printing x = 1
    Agree {
        files: &["NextAfterInvariant.tla", "NextAfterInvariant.cfg"],
        seed: None,
        args: &["NextAfterInvariant"],
        exit: 12,
        says: &[
            "Error: Invariant I is violated.",
            "State 1: <Initial predicate>\nx = 0\n\nError: TLC threw an unexpected exception.",
            "2 states generated, 2 distinct states found, 0 states left on queue.",
        ],
        lacks: &["State 2", "[Seen |->"],
        leaves: None,
        backends: BACKENDS.all,
    },
    // Init's disjunction after x is assigned is one Boolean, not two initial states
    Agree {
        files: &["IniFalsePass.tla", "IniFalsePass.cfg"],
        seed: None,
        args: &["IniFalsePass"],
        exit: 10,
        says: &[
            "[P |-> 2]\nError: Postcondition Show at line 7, col 9 to line 7, col 43 of module IniFalsePass is false.\n",
            "4 states generated, 2 distinct states found, 0 states left on queue.\n",
        ],
        lacks: &[],
        leaves: None,
        backends: BACKENDS.all,
    },
    Agree {
        files: &["IniNested.tla", "IniNested.cfg"],
        seed: None,
        args: &["IniNested"],
        exit: 0,
        says: &[
            "[P |-> 2]\n",
            "4 states generated, 2 distinct states found, 0 states left on queue.\n",
        ],
        lacks: &[],
        leaves: None,
        backends: BACKENDS.all,
    },
    // x = 1 breaks the action property before x = 2 breaks the invariant
    Agree {
        files: &["ActionFirst.tla", "ActionFirst.cfg"],
        seed: None,
        args: &["ActionFirst"],
        exit: 13,
        says: &[
            "Error: Action property A is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\n\n[Seen |-> 1, Late |-> 0]\nError: The _POSSIBLE predicate Late at line 9, col 9 to line 9, col 13 of module ActionFirst was never witnessed.\n",
            "2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\n",
        ],
        lacks: &["Invariant I"],
        leaves: None,
        backends: BACKENDS.all,
    },
    // the CONSTRAINT's pruned x = 1 counts as generated before x = 2 breaks I
    Agree {
        files: &["PrunedBeforeStop.tla", "PrunedBeforeStop.cfg"],
        seed: None,
        args: &["PrunedBeforeStop"],
        exit: 12,
        says: &[
            "Error: Invariant I is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 2\n\n3 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\n",
        ],
        lacks: &[],
        leaves: None,
        backends: BACKENDS.all,
    },
    // Div's error comes after Big's x = 2 in an action TLC does not rebuild the trace from
    Agree {
        files: &["LaterAction.tla", "LaterAction.cfg"],
        seed: None,
        args: &["LaterAction"],
        exit: 12,
        says: &[
            "Error: Invariant Small is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Big>\nx = 2\n\n[Seen |-> 1, Never |-> 0]\n",
            "2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\n",
        ],
        lacks: &[],
        leaves: None,
        backends: BACKENDS.all,
    },
    // Snapshot is read at startup, before the ASSUME rewrites value.json
    Agree {
        files: &["AliasSnapshot.tla", "AliasSnapshot.cfg"],
        seed: Some(("value.json", "[5]\n")),
        args: &["AliasSnapshot"],
        exit: 12,
        says: &[
            "State 1: <Initial predicate>\nz = 5\n\nState 2: <Next>\nz = 6\n\nState 3: <Next>\nz = 7\n\n",
        ],
        lacks: &[],
        leaves: None,
        backends: BACKENDS.all,
    },
    // the option module's P, not the root's false P or the constant it overrides
    Agree {
        files: &[
            "PostOnCliDuplicate.tla",
            "PostOnCliDuplicate.cfg",
            "PostDupOps.tla",
        ],
        seed: None,
        args: &["-postCondition", "PostDupOps!P", "PostOnCliDuplicate"],
        exit: 0,
        says: &["2 states generated, 1 distinct states found, 0 states left on queue.\n"],
        lacks: &["Postcondition"],
        leaves: None,
        backends: BACKENDS.all,
    },
    Agree {
        files: &["PostScope.tla", "PostScope.cfg", "PostScopeOps.tla"],
        seed: None,
        args: &["-postCondition", "PostScopeOps!P", "PostScope"],
        exit: 0,
        says: &["2 states generated, 1 distinct states found, 0 states left on queue.\n"],
        lacks: &["Postcondition"],
        leaves: None,
        backends: BACKENDS.all,
    },
    // the option module's ASSUMEs are not checked; its constant P is computed at startup
    // and evaluated again after the run
    Agree {
        files: &["PostApart.tla", "PostApart.cfg", "PostApartAssume.tla"],
        seed: None,
        args: &["-postCondition", "PostApartAssume!P", "PostApart"],
        exit: 0,
        says: &[
            "\"checked\"\nComputing initial states...\n",
            "Finished computing initial states: 1 distinct state generated",
            "\"checked\"\nModel checking completed. No error has been found.\n",
        ],
        lacks: &["\"assumed\""],
        leaves: None,
        backends: BACKENDS.all,
    },
    // the option module does not see the root's names, nor the root the option module's,
    // and it cannot extend the root
    Agree {
        files: &["PostApart.tla", "PostApart.cfg", "PostApartVar.tla"],
        seed: None,
        args: &["-postCondition", "PostApartVar!P", "PostApart"],
        exit: 150,
        says: &["Unknown operator: `x'."],
        lacks: &["states generated"],
        leaves: None,
        backends: BACKENDS.all,
    },
    Agree {
        files: &["PostLeak.tla", "PostLeak.cfg", "PostLeakOps.tla"],
        seed: None,
        args: &["-postCondition", "PostLeakOps!P", "PostLeak"],
        exit: 150,
        says: &["Unknown operator: `Helper'."],
        lacks: &["states generated"],
        leaves: None,
        backends: BACKENDS.all,
    },
    Agree {
        files: &["PostApart.tla", "PostApart.cfg", "PostApartCycle.tla"],
        seed: None,
        args: &["-postCondition", "PostApartCycle!P", "PostApart"],
        exit: 150,
        says: &["ircular dependency among .tla files; dependency cycle is:"],
        lacks: &["states generated"],
        leaves: None,
        backends: BACKENDS.all,
    },
    // the print goes after the bytes JsonSerialize wrote through the same open file
    Agree {
        files: &["LogOverwrite.tla", "LogOverwrite.cfg"],
        seed: None,
        args: &["-userFile", "user.json", "LogOverwrite"],
        exit: 0,
        says: &["2 states generated, 1 distinct states found, 0 states left on queue.\n"],
        lacks: &[],
        leaves: Some(("user.json", "2\n]")),
        backends: BACKENDS.all,
    },
    // Next keeps x = 1 and builds x = 2 for the CONSTRAINT to prune before its Assert fails,
    // then x = 3 after it: TLC counts x = 2 and not x = 3, and the error's trace ends at x = 0
    Agree {
        files: &["FaultBetween.tla", "FaultBetween.cfg"],
        seed: None,
        args: &["FaultBetween"],
        exit: 14,
        says: &[
            "Error: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\n",
            "3 states generated, 2 distinct states found, 1 states left on queue.\nThe depth of the complete state graph search is 2.\n",
        ],
        lacks: &["State 2", "[Witness |->"],
        leaves: None,
        backends: BACKENDS.all,
    },
    // the CONSTRAINT's Assert fails on the x = 1 Next built, which TLC counts as generated and
    // ends its trace at, before the _POSSIBLE predicate's own Assert reads the step
    Agree {
        files: &["ConstraintFault.tla", "ConstraintFault.cfg"],
        seed: None,
        args: &["ConstraintFault"],
        exit: 14,
        says: &[
            "Error: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\n\n",
            "2 states generated, 1 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\n",
        ],
        lacks: &["action possible", "State 3"],
        leaves: None,
        backends: BACKENDS.all,
    },
    // the same for the ACTION_CONSTRAINT's Assert on the step to x = 1
    Agree {
        files: &["ConstraintFault.tla", "ActionConstraintFault.cfg"],
        seed: None,
        args: &["-config", "ActionConstraintFault.cfg", "ConstraintFault"],
        exit: 14,
        says: &[
            "Error: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\n\n",
            "2 states generated, 1 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\n",
        ],
        lacks: &["action possible", "State 3"],
        leaves: None,
        backends: BACKENDS.all,
    },
    // x = 1 fails Inv before x = 2's state CONSTRAINT raises Assert: TLC skips CONSTRAINT
    // while rebuilding the trace, prints x = 0 -> x = 1, runs POSTCONDITION, and exits 12
    Agree {
        files: &["RebuildPrune.tla", "RebuildPrune.cfg"],
        seed: None,
        args: &["RebuildPrune"],
        exit: 12,
        says: &[
            "Error: Invariant Inv is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\n\n<<\"REBUILD-POST\", 0>>\n",
            "2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\n",
        ],
        lacks: &["unexpected exception", "rebuilding the trace"],
        leaves: None,
        backends: BACKENDS.all,
    },
    // the same when the later error is in ACTION_CONSTRAINT
    Agree {
        files: &["RebuildPrune.tla", "RebuildPruneAction.cfg"],
        seed: None,
        args: &["-config", "RebuildPruneAction.cfg", "RebuildPrune"],
        exit: 12,
        says: &[
            "Error: Invariant Inv is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\n\n<<\"REBUILD-POST\", 0>>\n",
            "2 states generated, 2 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 2.\n",
        ],
        lacks: &["unexpected exception", "rebuilding the trace"],
        leaves: None,
        backends: BACKENDS.all,
    },
    // state CONSTRAINT overflows on x = 1 (2147483647+1); Next from x = 1 would overflow
    // 2147483647*2, which TLC never reaches
    Agree {
        files: &["ConstraintIntOverflow.tla", "ConstraintIntOverflow.cfg"],
        seed: None,
        args: &["ConstraintIntOverflow"],
        exit: 255,
        says: &[
            "Error: Overflow when computing 2147483647+1\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\n\n",
            "2 states generated, 1 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\n",
        ],
        lacks: &["2147483647*2"],
        leaves: None,
        backends: BACKENDS.all,
    },
    // the same for ACTION_CONSTRAINT overflowing on x = 0 -> x' = 1
    Agree {
        files: &[
            "ConstraintIntOverflow.tla",
            "ActionConstraintIntOverflow.cfg",
        ],
        seed: None,
        args: &[
            "-config",
            "ActionConstraintIntOverflow.cfg",
            "ConstraintIntOverflow",
        ],
        exit: 255,
        says: &[
            "Error: Overflow when computing 2147483647+1\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\n\n",
            "2 states generated, 1 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\n",
        ],
        lacks: &["2147483647*2"],
        leaves: None,
        backends: BACKENDS.all,
    },
    // state CONSTRAINT overflows with a safe Next that has no overflow of its own
    Agree {
        files: &["ConstraintIntSafe.tla", "ConstraintIntSafe.cfg"],
        seed: None,
        args: &["ConstraintIntSafe"],
        exit: 255,
        says: &[
            "Error: Overflow when computing 2147483647+1\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\n\n",
            "2 states generated, 1 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\n",
        ],
        lacks: &["Evaluating Next failed"],
        leaves: None,
        backends: BACKENDS.all,
    },
    // ACTION_CONSTRAINT overflows with a safe Next that has no overflow of its own
    Agree {
        files: &["ConstraintIntSafe.tla", "ActionConstraintIntSafe.cfg"],
        seed: None,
        args: &[
            "-config",
            "ActionConstraintIntSafe.cfg",
            "ConstraintIntSafe",
        ],
        exit: 255,
        says: &[
            "Error: Overflow when computing 2147483647+1\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n\nState 2: <Next>\nx = 1\n\n",
            "2 states generated, 1 distinct states found, 0 states left on queue.\nThe depth of the complete state graph search is 1.\n",
        ],
        lacks: &["Evaluating Next failed"],
        leaves: None,
        backends: BACKENDS.all,
    },
    // the VIEW reads the startup snapshot, not the file the ASSUME replaced
    Agree {
        files: &["ViewSnapshot.tla", "ViewSnapshot.cfg"],
        seed: Some(("value.json", "[5]\n")),
        args: &["-view", "ViewSnapshot"],
        exit: 12,
        says: &[
            "State 1: <Initial predicate>\n5\nState 2: <Next>\n6\nState 3: <Next>\n7\n",
            "3 states generated, 3 distinct states found, 0 states left on queue.\n",
        ],
        lacks: &[],
        leaves: None,
        backends: &["rustc", "auto", "interp"],
    },
];

/// `text` with the location TLC gives each state's action, which warpspec does not, dropped
fn unlocated(text: &str) -> String {
    text.lines()
        .map(|l| match (l.find(" line "), l.rfind('>')) {
            (Some(at), Some(end)) if l.starts_with("State ") && at < end => {
                format!("{}{}\n", &l[..at], &l[end..])
            }
            _ => format!("{l}\n"),
        })
        .collect()
}

/// That a run of `c`, by `who` in `dir`, gave TLC's answer
fn assert_agrees(c: &Agree, who: &str, dir: &Path, out: &Output) {
    let text = unlocated(&stdout(out));
    let at = format!("{who} {:?}", c.args);
    assert_eq!(out.status.code(), Some(c.exit), "{at}: {text}");
    for s in c.says {
        assert!(text.contains(s), "{at} should say {s:?}: {text}");
    }
    for s in c.lacks {
        assert!(!text.contains(s), "{at} should not say {s:?}: {text}");
    }
    if let Some((file, bytes)) = c.leaves {
        let left = std::fs::read_to_string(dir.join(file)).expect("the file the run leaves");
        assert_eq!(left, bytes, "{at}");
    }
}

/// A fresh directory holding `c`'s fixtures and the file it starts from
fn agree_dir(c: &Agree) -> tempfile::TempDir {
    let work = workdir(c.files);
    if let Some((file, bytes)) = c.seed {
        std::fs::write(work.path().join(file), bytes).expect("write the starting file");
    }
    work
}

/// Each run of [`AGREE`] gives TLC's answer on every CPU backend it names
#[test]
fn answers_where_it_once_differed_as_tlc_does() {
    for c in AGREE {
        for backend in crate::harness::active_backends(c.backends) {
            let work = agree_dir(c);
            let args = [&["-workers", "1"][..], c.args].concat();
            let out = tlc_on(backend, work.path(), &args);
            assert_agrees(c, backend, work.path(), &out);
        }
    }
}

/// The answers above are TLC's own, where TLC and the CommunityModules jar are at hand
#[test]
fn the_agreed_answers_are_tlcs() {
    let Some(cp) = tlc_with_community_modules() else {
        eprintln!("skipped: no TLC with CommunityModules-deps.jar beside it, or no java");
        return;
    };
    std::thread::scope(|s| {
        let runs: Vec<_> = AGREE
            .iter()
            .map(|c| {
                let cp = &cp;
                s.spawn(move || {
                    let work = agree_dir(c);
                    let meta = work.path().join("meta");
                    let out = tlc_from(cp, work.path(), &meta, c.args);
                    assert_agrees(c, "TLC", work.path(), &out);
                })
            })
            .collect();
        for run in runs {
            run.join().expect("TLC agreed");
        }
    });
}

/// Two initial states break an invariant each: TLC reports the first it generates, and a
/// `_POSSIBLE` counts only what it evaluated by then (TLC 2026.11.28: exit 12 with B at x = 0)
#[test]
fn the_first_failing_initial_state_ends_the_possible_counts() {
    for backend in BACKENDS {
        let work = workdir(&["InitFirst.tla", "InitFirst.cfg"]);
        let out = tlc_on(backend, work.path(), &["-workers", "1", "InitFirst"]);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {text}");
        assert!(
            text.contains("Error: Invariant B is violated by the initial state:\nx = 0\n"),
            "{backend}: {text}"
        );
        assert!(text.contains("\n[Never |-> 0]\n"), "{backend}: {text}");
    }
}

/// A simulation whose POSTCONDITION reads what TLC's own walks counted: its files, the command
/// line, and TLC's exit code and words for it
struct WalkRead {
    files: &'static [&'static str],
    args: &'static [&'static str],
    field: &'static str,
    tlc_exit: i32,
    tlc_says: &'static [&'static str],
}

/// TLC picks an action and then a successor with its own generator, so on one worker with the
/// same seed it walks other behaviors than warpspec and counts other states: its levels vary
/// where warpspec's happen not to (TLC exits 10 on VarianceZero), and it counts 3 states where
/// warpspec's walk of both actions counts 4 (TLC exits 0)
const WALK_READS: [WalkRead; 2] = [
    WalkRead {
        files: &["SimWalkStats.tla", "SimWalkStats.cfg"],
        args: &[
            "-simulate",
            "num=10",
            "-depth",
            "3",
            "-seed",
            "1",
            "-deadlock",
            "SimWalkStats",
        ],
        field: "generated",
        tlc_exit: 10,
        tlc_says: &[
            "<<14, 10, 3, 1>>\n",
            "Error: Postcondition VarianceZero at line 9, col 17 to line 9, col 49 of module SimWalkStats is false.\n",
        ],
    },
    WalkRead {
        files: &[
            "SimTwoActions.tla",
            "SimTwoActions.cfg",
            "SimTwoActionsOps.tla",
        ],
        args: &[
            "-simulate",
            "num=1",
            "-depth",
            "2",
            "-seed",
            "5",
            "-postCondition",
            "SimTwoActionsOps!OnlyThree",
            "SimTwoActions",
        ],
        field: "generated",
        tlc_exit: 0,
        tlc_says: &["The number of states generated: 3\n"],
    },
];

/// Each of [`WALK_READS`] stops on both CPU backends rather than answer from warpspec's walks:
/// under TLC's `-seed` at the walk's first draw, and on warpspec's own walk at the read
#[test]
fn a_simulation_s_walk_counts_are_not_tlcs() {
    for c in &WALK_READS {
        for backend in crate::harness::active_backends(&["auto", "interp", "jit", "rustc"]) {
            let work = workdir(c.files);
            let args = [&["-workers", "1"][..], c.args].concat();
            let out = tlc_on(backend, work.path(), &args);
            if BACKENDS.all.contains(&backend) {
                assert_walk_declined(&out, &args);
            } else {
                let text = stdout(&out);
                assert_eq!(out.status.code(), Some(1), "{backend} {args:?}: {text}");
                assert!(
                    text.contains(
                        "warpspec does not reproduce the draws of TLC's simulator for -seed"
                    ),
                    "{backend} {args:?}: {text}"
                );
            }
            let seed = args.iter().position(|&a| a == "-seed").expect("a -seed");
            let args = [&args[..seed], &args[seed + 2..]].concat();
            let out = tlc_on(backend, work.path(), &args);
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(1), "{backend} {args:?}: {text}");
            assert!(
                text.contains(&format!(
                    "TLCGet(\"stats\").{} in a POSTCONDITION: ",
                    c.field
                )) && text.contains("which warpspec's walks do not reproduce")
                    && !text.contains("is false"),
                "{backend} {args:?}: {text}"
            );
        }
    }
}

/// TLC answers [`WALK_READS`] as they say, where TLC is at hand
#[test]
fn the_walk_counts_tlc_reads_are_its_own() {
    let Some(cp) = tlc_with_community_modules() else {
        eprintln!("skipped: no TLC with CommunityModules-deps.jar beside it, or no java");
        return;
    };
    for c in &WALK_READS {
        let work = workdir(c.files);
        let meta = work.path().join("meta");
        let out = tlc_from(&cp, work.path(), &meta, c.args);
        let text = stdout(&out);
        assert_eq!(
            out.status.code(),
            Some(c.tlc_exit),
            "TLC {:?}: {text}",
            c.args
        );
        for s in c.tlc_says {
            assert!(
                text.contains(s),
                "TLC {:?} should say {s:?}: {text}",
                c.args
            );
        }
    }
}

/// `-tool` output on the statechart corpus's specs, as `java tlc2.TLC -tool -workers 1`
/// (2026.12.01) prints it: the run time in milliseconds, no warning for an `-fp` or a
/// final-only `-lncheck`, the boxed definition a `[]P` PROPERTY names, the level of Init's
/// states a CONSTRAINT prunes, and TLC's SYMMETRY warning only where the liveness pass runs
/// over the orbits as TLC's does
#[test]
fn tool_output_follows_tlcs_on_the_statechart_corpus() {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let write = |name: &str, tla: &str, cfg: &str| {
        std::fs::write(dir.path().join(format!("{name}.tla")), tla).expect("write the spec");
        std::fs::write(dir.path().join(format!("{name}.cfg")), cfg).expect("write the config");
    };
    // CounterInitPastHolds: the CONSTRAINT prunes the one initial state
    write(
        "Past",
        "---- MODULE Past ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 9\nNext == x' = x + 1\nSpec == Init /\\ [][Next]_x\nSmall == x < 5\nPos == x >= 0\n====\n",
        "SPECIFICATION Spec\nINVARIANT Pos\nCONSTRAINT Small\n",
    );
    // MediaPlayerProps: `Quiet == []Loud` reports Loud, as TLC checks it as an invariant
    write(
        "Boxed",
        "---- MODULE Boxed ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nSpec == Init /\\ [][Next]_x\nLoud == x < 1\nQuiet == []Loud\n====\n",
        "SPECIFICATION Spec\nPROPERTY Quiet\n",
    );
    // PickWorker: `<>P` under a SYMMETRY needs a tableau, which the pass keeps over every state
    write(
        "Pick",
        "---- MODULE Pick ----\nEXTENDS TLC\nCONSTANTS Workers, First\nVARIABLE picked\nInit == picked = {}\nPick(w) == picked = {} /\\ picked' = {w}\nNext == \\E w \\in Workers : Pick(w)\nSpec == Init /\\ [][Next]_picked /\\ WF_picked(Next)\nPerms == Permutations(Workers)\nPicksFirst == <>(First \\in picked)\n====\n",
        "CONSTANTS Workers = {w1, w2}\nCONSTANTS First = w1\nSPECIFICATION Spec\nPROPERTY PicksFirst\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n",
    );
    let text_of = |f: &[(u16, u8, String)], code: u16| {
        f.iter()
            .filter(|(c, ..)| *c == code)
            .map(|(.., t)| t.clone())
            .collect::<Vec<_>>()
    };
    for backend in BACKENDS {
        let out = tlc_on(backend, dir.path(), &["-tool", "-workers", "1", "Past"]);
        let f = frames(&stdout(&out));
        assert_eq!(out.status.code(), Some(0), "{backend}: {f:#?}");
        assert_eq!(
            text_of(&f, 2194),
            ["The depth of the complete state graph search is 1."],
            "{backend}: {f:#?}"
        );
        // TLC prints the run time in milliseconds under -tool
        let finished = text_of(&f, 2186);
        let ms = finished[0]
            .strip_prefix("Finished in ")
            .and_then(|t| t.split_once("ms at ("))
            .map(|(n, _)| n);
        assert!(
            ms.is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit())),
            "{backend}: {finished:?}"
        );

        // a fingerprint seed and a final-only liveness check are TLC's own, with no warning
        for args in [
            &["-fp", "3", "-lncheck", "final"][..],
            &["-lncheck", "SeqFinal"][..],
        ] {
            let out = tlc_on(
                backend,
                dir.path(),
                &[&["-tool", "-workers", "1"][..], args, &["Past"][..]].concat(),
            );
            let f = frames(&stdout(&out));
            assert_eq!(out.status.code(), Some(0), "{backend} {args:?}: {f:#?}");
            assert!(
                f.iter().all(|(c, ..)| *c != 1000),
                "{backend} {args:?}: {f:#?}"
            );
        }
        // a periodic strategy is ignored with a warning, and `off` skips temporal liveness cycles
        let out = tlc_on(
            backend,
            dir.path(),
            &["-tool", "-workers", "1", "-lncheck", "default", "Past"],
        );
        let f = frames(&stdout(&out));
        assert_eq!(out.status.code(), Some(0), "{backend}: {f:#?}");
        assert_eq!(text_of(&f, 1000).len(), 1, "{backend}: {f:#?}");
        let out = tlc_on(
            backend,
            dir.path(),
            &["-tool", "-workers", "1", "-lncheck", "off", "Past"],
        );
        let f = frames(&stdout(&out));
        assert_eq!(out.status.code(), Some(0), "{backend}: {f:#?}");
        assert!(f.iter().all(|(c, ..)| *c != 1000), "{backend}: {f:#?}");

        let out = tlc_on(backend, dir.path(), &["-tool", "-workers", "1", "Boxed"]);
        let f = frames(&stdout(&out));
        assert_eq!(out.status.code(), Some(12), "{backend}: {f:#?}");
        assert_eq!(
            text_of(&f, 2110),
            ["Invariant Loud is violated."],
            "{backend}: {f:#?}"
        );

        // TLC warns and passes; the tableau's check over every state finds the behavior
        // that picks w2, so the warning that the check may miss a violation is not printed
        let out = tlc_on(backend, dir.path(), &["-tool", "-workers", "1", "Pick"]);
        let f = frames(&stdout(&out));
        assert_eq!(out.status.code(), Some(13), "{backend}: {f:#?}");
        assert!(f.iter().all(|(c, ..)| *c != 2279), "{backend}: {f:#?}");
        assert_eq!(
            text_of(&f, 2116),
            ["Temporal property PicksFirst was violated.\n"],
            "{backend}: {f:#?}"
        );
    }
}

/// Tier 0 evaluates `_POSSIBLE` predicates during its single-threaded search and reports the
/// valid TLC schedule where worker 1 took every step and workers 2..=N hold Init's register
/// state, matching TLC across `--threads 2` and `--threads 3`, on compiled-refused specs,
/// under `SYMMETRY` + liveness, and for cfg validation edge cases
#[test]
fn tier0_possible_matches_tlc_across_workers_and_edge_cases() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();

    let run_check = |spec: &str, cfg: &str, extra: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args([
                "check",
                spec,
                cfg,
                "--cpu",
                "--tlc-ints",
                "--json",
                "--no-cache",
            ])
            .args(extra)
            .env("WARPSPEC_NO_GPU", "1")
            .current_dir(d)
            .output()
            .expect("run warpspec check");
        (out.status.code(), json(&out))
    };

    // the forced JIT must stop before publishing an answer or any effects
    let assert_jit_declines = |spec: &str, cfg: &str, threads: &str| {
        let (code, v) = run_check(spec, cfg, &["--cpu-backend", "jit", "--threads", threads]);
        assert_eq!(code, Some(1), "{spec} threads={threads}: {v}");
        assert_eq!(v["result"], "stopped", "{spec} threads={threads}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{spec}: {v}");
        assert_eq!(v["error"]["kind"], "generation", "{spec}: {v}");
        assert_eq!(v["prints"], serde_json::json!([]), "{spec}: {v}");
        for part in ["stats", "violation", "trace"] {
            assert!(v[part].is_null(), "{spec} {part}: {v}");
        }
    };

    // 1. State + action _POSSIBLE with TLCGet("all:named")["s:_possible"] on --threads 1, 2, 3
    //    on both cold tier 0 and explicit interp
    std::fs::write(
        d.join("MultiWorker.tla"),
        "---- MODULE MultiWorker ----\n\
         EXTENDS Naturals, Sequences, TLC, _Possible\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x' = (x + 1) % 3\n\
         Zero == x = 0\n\
         Wrap == x = 2 /\\ x' = 0\n\
         CheckWorkers ==\n\
             LET w == TLCGet(\"all:named\")[\"s:_possible\"]\n\
                 n == TLCGet(\"config\").worker\n\
             IN /\\ Len(w) = n\n\
                /\\ w[1][\"Zero\"] = 2\n\
                /\\ w[1][\"Wrap\"] = 1\n\
                /\\ \\A i \\in 2..n : DOMAIN w[i] = {\"Zero\"} /\\ w[i][\"Zero\"] = 1\n\
                /\\ _Counts[\"Zero\"] = n + 1\n\
                /\\ _Counts[\"Wrap\"] = 1\n\
         ====\n",
    )
    .expect("write MultiWorker.tla");
    std::fs::write(
        d.join("MultiWorker.cfg"),
        "INIT Init\nNEXT Next\n_POSSIBLE Zero Wrap\nPOSTCONDITION CheckWorkers\n",
    )
    .expect("write MultiWorker.cfg");
    for threads in ["1", "2", "3"] {
        assert_jit_declines("MultiWorker.tla", "MultiWorker.cfg", threads);
        for backend in ["auto", "interp"] {
            let (code, v) = run_check(
                "MultiWorker.tla",
                "MultiWorker.cfg",
                &["--cpu-backend", backend, "--threads", threads],
            );
            assert_eq!(code, Some(0), "{backend} threads={threads}: {v}");
            assert_eq!(
                v["stats"]["distinct"], 3,
                "{backend} threads={threads}: {v}"
            );
            assert_eq!(
                v["stats"]["generated"], 4,
                "{backend} threads={threads}: {v}"
            );
            assert_eq!(v["stats"]["depth"], 3, "{backend} threads={threads}: {v}");
            assert_eq!(
                v["cpu_backend"], "interp",
                "{backend} threads={threads}: {v}"
            );
        }
    }

    // 2. Compiled-refused spec (TLCSet in Init + PrintT(TLCGet(1)) in Next) with _POSSIBLE and
    //    deadlock (matches TLC -workers 1: exit 11, 10 distinct/generated, depth 10, 10-state trace)
    std::fs::write(
        d.join("TlcSetPossible.tla"),
        "---- MODULE TlcSetPossible ----\n\
         EXTENDS Integers, TLC\n\
         VARIABLE x\n\
         Init == x = 1 /\\ TLCSet(1, \"ok\")\n\
         Next == x < 10 /\\ x' = x + 1 /\\ PrintT(TLCGet(1))\n\
         AtFive == x = 5\n\
         Step == x' = x + 1\n\
         PossibleCounts ==\n\
             LET p == TLCGet(\"all:named\")[\"s:_possible\"][1]\n\
             IN p[\"AtFive\"] = 1 /\\ p[\"Step\"] = 9\n\
         ====\n",
    )
    .expect("write TlcSetPossible.tla");
    std::fs::write(
        d.join("TlcSetPossible.cfg"),
        "INIT Init\nNEXT Next\n_POSSIBLE AtFive Step\nPOSTCONDITION PossibleCounts\n",
    )
    .expect("write TlcSetPossible.cfg");
    let (code, v) = run_check(
        "TlcSetPossible.tla",
        "TlcSetPossible.cfg",
        &["--threads", "2"],
    );
    assert_eq!(code, Some(11), "{v}");
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert_eq!(v["stopped_bfs"]["distinct"], 10, "{v}");
    assert_eq!(v["stopped_bfs"]["generated"], 10, "{v}");
    assert_eq!(v["stopped_bfs"]["depth"], 10, "{v}");
    assert_eq!(v["trace"].as_array().map(Vec::len), Some(10), "{v}");

    // 3. SYMMETRY + liveness + _POSSIBLE: unreduced liveness pass must not double-count s:_possible
    std::fs::write(
        d.join("SymLivePossible.tla"),
        "---- MODULE SymLivePossible ----\n\
         EXTENDS Naturals, TLC\n\
         CONSTANT S\n\
         VARIABLE x\n\
         Sym == Permutations(S)\n\
         Init == x \\in S\n\
         Next == x' \\in S\n\
         Spec == Init /\\ [][Next]_x /\\ WF_x(Next)\n\
         Seen == x \\in S\n\
         Live == []<>(x \\in S)\n\
         Check ==\n\
             LET p == TLCGet(\"all:named\")[\"s:_possible\"][1]\n\
             IN p[\"Seen\"] = 4\n\
         ====\n",
    )
    .expect("write SymLivePossible.tla");
    std::fs::write(
        d.join("SymLivePossible.cfg"),
        "SPECIFICATION Spec\nCONSTANT S = {a, b}\nSYMMETRY Sym\nPROPERTY Live\n_POSSIBLE Seen\nPOSTCONDITION Check\n",
    )
    .expect("write SymLivePossible.cfg");
    let (code, v) = run_check(
        "SymLivePossible.tla",
        "SymLivePossible.cfg",
        &["--cpu-backend", "interp", "--threads", "2"],
    );
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["stats"]["distinct"], 1, "{v}");
    assert_eq!(v["stats"]["generated"], 4, "{v}");

    // 4. Duplicate _POSSIBLE name -> exit 150; LOCAL _POSSIBLE -> exit 150;
    //    operator override OldPred <- RealPred -> exit 0
    std::fs::write(
        d.join("PossibleCfgEdge.tla"),
        "---- MODULE PossibleCfgEdge ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x' = (x + 1) % 2\n\
         OldPred == x = 99\n\
         RealPred == x = 1\n\
         LOCAL Secret == x = 0\n\
         ====\n",
    )
    .expect("write PossibleCfgEdge.tla");
    std::fs::write(
        d.join("Dup.cfg"),
        "INIT Init\nNEXT Next\n_POSSIBLE RealPred RealPred\n",
    )
    .expect("write Dup.cfg");
    let (code, v) = run_check(
        "PossibleCfgEdge.tla",
        "Dup.cfg",
        &["--cpu-backend", "interp", "--threads", "2"],
    );
    assert_eq!(code, Some(150), "{v}");

    std::fs::write(
        d.join("Local.cfg"),
        "INIT Init\nNEXT Next\n_POSSIBLE Secret\n",
    )
    .expect("write Local.cfg");
    let (code, v) = run_check(
        "PossibleCfgEdge.tla",
        "Local.cfg",
        &["--cpu-backend", "interp", "--threads", "2"],
    );
    assert_eq!(code, Some(150), "{v}");

    std::fs::write(
        d.join("Replaced.cfg"),
        "INIT Init\nNEXT Next\nCONSTANT OldPred <- RealPred\n_POSSIBLE OldPred\n",
    )
    .expect("write Replaced.cfg");
    let (code, v) = run_check(
        "PossibleCfgEdge.tla",
        "Replaced.cfg",
        &["--cpu-backend", "interp", "--threads", "2"],
    );
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(v["stats"]["distinct"], 2, "{v}");
    assert_eq!(v["stats"]["generated"], 3, "{v}");

    // 5. String interning order: `_Possible` is loaded after the spec's strings in TLC, so
    //    `CHOOSE v \in {"z", "_Track"} : TRUE` picks `"z"`, matching TLC
    std::fs::write(
        d.join("PossibleOrder.tla"),
        "---- MODULE PossibleOrder ----\n\
         EXTENDS TLC\n\
         VARIABLE x\n\
         Init == x = CHOOSE v \\in {\"z\", \"_Track\"} : TRUE\n\
         Next == UNCHANGED x\n\
         Inv == x = \"z\"\n\
         P == x = \"z\"\n\
         ====\n",
    )
    .expect("write PossibleOrder.tla");
    std::fs::write(
        d.join("PossibleOrder.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n_POSSIBLE P\n",
    )
    .expect("write PossibleOrder.cfg");
    assert_jit_declines("PossibleOrder.tla", "PossibleOrder.cfg", "2");
    for backend in ["auto", "interp"] {
        let (code, v) = run_check(
            "PossibleOrder.tla",
            "PossibleOrder.cfg",
            &["--cpu-backend", backend, "--threads", "2"],
        );
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(v["stats"]["distinct"], 1, "{backend}: {v}");
        assert_eq!(v["stats"]["generated"], 2, "{backend}: {v}");
    }

    // 6. Conformance (`warpspec conform --cpu-backend interp`) must refuse `_POSSIBLE` instead
    //    of skipping witness checks and returning `conforms` on an unmet predicate
    std::fs::write(
        d.join("ConformPossible.tla"),
        "---- MODULE ConformPossible ----\n\
         EXTENDS Naturals\n\
         VARIABLE x\n\
         Init == x = 0\n\
         Next == x' = (x + 1) % 2\n\
         Never == x = 9\n\
         ====\n",
    )
    .expect("write ConformPossible.tla");
    std::fs::write(
        d.join("ConformPossible.cfg"),
        "INIT Init\nNEXT Next\n_POSSIBLE Never\n",
    )
    .expect("write ConformPossible.cfg");
    std::fs::write(d.join("conform.jsonl"), "{\"x\": 0}\n{\"x\": 1}\n")
        .expect("write conform.jsonl");
    let conform_out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args([
            "conform",
            "ConformPossible.tla",
            "ConformPossible.cfg",
            "conform.jsonl",
            "--cpu-backend",
            "interp",
            "--json",
        ])
        .env("WARPSPEC_NO_GPU", "1")
        .current_dir(d)
        .output()
        .expect("run warpspec conform");
    let conform_v = json(&conform_out);
    assert_eq!(conform_out.status.code(), Some(1), "{conform_v}");
    assert_eq!(conform_v["verdict"], "error", "{conform_v}");
    assert!(
        conform_v["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("_POSSIBLE")),
        "{conform_v}"
    );
}

/// Check the same observable result against the local oracle when available
fn startup_case(module: &str, cfg: &str, args: &[&str], code: i32, check: impl Fn(&str)) {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("M.tla"), module).unwrap();
    std::fs::write(dir.path().join("M.cfg"), cfg).unwrap();
    let verify = |out: Output| {
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(code), "{text}");
        check(&text);
    };
    if let Some(cp) = tlc_with_community_modules() {
        verify(tlc_from(&cp, dir.path(), &dir.path().join("meta"), args));
    }
    let args = [&["-workers", "1"], args].concat();
    if args.contains(&"-simulate") {
        runtime_walk(dir.path(), &args, verify);
    } else {
        for backend in crate::harness::active_backends(&["interp", "auto", "jit", "rustc"]) {
            verify(tlc_on(backend, dir.path(), &args));
        }
    }
}

#[test]
fn startup_draws_survive_deadlock_alias_view_and_postcondition() {
    let module = r#"---- MODULE M ----
EXTENDS Naturals, TLC, Randomization
VARIABLE x
C == RandomElement(1..1000000)
D == RandomSetOfSubsets(2, 2, 1..5)
ASSUME PrintT(<<C, D>>)
Init == x = C
Next == x = C /\ x' = x + 1
A == [seen |-> <<C, D>>, state |-> x]
V == <<C, D, x>>
Seen == x = C + 1
Post == PrintT(<<C, D, TLCGet("generated")>>)
====
"#;
    for (projection, args, code) in [
        ("ALIAS A", &["M"][..], 11),
        ("VIEW V", &["-view", "M"][..], 11),
        ("CHECK_DEADLOCK FALSE", &["M"][..], 0),
        ("CHECK_DEADLOCK FALSE\n_POSSIBLE Seen", &["M"][..], 0),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\n{projection}\nPOSTCONDITION Post\n");
        startup_case(module, &cfg, args, code, |text| {
            let first = text.lines().find(|l| l.starts_with("<<")).unwrap();
            let prefix = first.strip_suffix(">>").unwrap();
            let x = prefix[2..]
                .split_once(',')
                .unwrap()
                .0
                .parse::<u64>()
                .unwrap();
            assert!(text.contains(&format!("{prefix}, 2>>")), "{text}");
            assert!(
                text.contains(
                    "2 states generated, 2 distinct states found, 0 states left on queue."
                ),
                "{text}"
            );
            if code == 11 {
                assert!(text.contains("Deadlock reached."), "{text}");
                for state in [x, x + 1] {
                    let shown = if projection == "VIEW V" {
                        format!("{prefix}, {state}>>")
                    } else {
                        format!("/\\ seen = {first}\n/\\ state = {state}")
                    };
                    assert!(text.contains(&shown), "{text}");
                }
            }
        });
    }
}

#[test]
fn startup_draws_ignore_the_walk_aril() {
    let module = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
A == RandomElement(1..100)
B == RandomElement({3,2,1})
ASSUME PrintT(<<A,B,RandomElement(1..100)>>)
Init == x = A
Next == x' = x
====
"#;
    let cfg = "INIT Init\nNEXT Next\n";
    for args in [
        &["-seed", "1", "M"][..],
        &[
            "-simulate",
            "num=1",
            "-depth",
            "3",
            "-seed",
            "1",
            "-aril",
            "9",
            "M",
        ],
    ] {
        startup_case(module, cfg, args, 0, |text| {
            assert_eq!(
                text.lines().filter(|l| *l == "<<74, 2, 21>>").count(),
                1,
                "{text}"
            );
            assert!(
                text.contains(if args[0] == "-simulate" {
                    "The number of states generated: 4\nSimulation using seed 1 and aril 9"
                } else {
                    "2 states generated, 1 distinct states found, 0 states left on queue."
                }),
                "{text}"
            );
        });
    }
}

#[test]
fn startup_unused_unsupported_draw_does_not_shift_the_seed() {
    let dir = tempfile::tempdir().unwrap();
    let module = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Discard == RandomElement({"a", "b"})
Choice == RandomElement(0..1000)
ASSUME PrintT(Choice)
Init == x = Choice
Next == x' = x
Inv == x = 410
====
"#;
    std::fs::write(dir.path().join("M.tla"), module).unwrap();
    std::fs::write(
        dir.path().join("M.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
    .unwrap();
    let args = ["-seed", "1", "M"];
    if let Some(cp) = tlc_with_community_modules() {
        let out = tlc_from(&cp, dir.path(), &dir.path().join("meta"), &args);
        assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
        assert!(stdout(&out).contains("\n410\n"));
    }
    for backend in crate::harness::active_backends(&["interp", "auto", "jit", "rustc"]) {
        let out = tlc_on(backend, dir.path(), &args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(1), "{backend}: {text}");
        assert!(
            text.contains("RandomElement") && !text.contains("\n731\n"),
            "{text}"
        );
    }
}

fn initial_predicate_error(module: &str, cfg: &str, cause: &str) {
    startup_case(module, cfg, &["-tool", "M"], 75, |text| {
        let text = text.replace("\r\n", "\n");
        assert!(
            text.contains(&format!(
                "@!@!@STARTMSG 1000:1 @!@!@\n{cause}\n@!@!@ENDMSG 1000 @!@!@"
            )),
            "{text}"
        );
        assert!(
            text.contains("@!@!@STARTMSG 2200:0 @!@!@\nProgress(1) at "),
            "{text}"
        );
        assert!(text.contains(": 0 states generated (0 s/min), 0 distinct states found (0 ds/min), 0 states left on queue.\n@!@!@ENDMSG 2200 @!@!@"), "{text}");
        assert!(text.contains("@!@!@STARTMSG 2194:0 @!@!@\nThe depth of the complete state graph search is 0.\n@!@!@ENDMSG 2194 @!@!@"), "{text}");
    });
}

#[test]
fn tool_reports_a_plain_error_for_a_record_field_in_init() {
    initial_predicate_error(
        "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nr == [a |-> 1]\nInit == r.a /\\ x = 0\nNext == UNCHANGED x\n====\n",
        "INIT Init\nNEXT Next\n",
        "In computing initial states, TLC expected a boolean expression,\nbut instead found 1.\nline 5, col 9 to line 5, col 11 of module M",
    );
}

#[test]
fn tool_reports_a_plain_error_for_a_literal_before_assignment() {
    initial_predicate_error(
        "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nC == 1\nSpec == 1 /\\ Init /\\ [][Next]_x\n====\n",
        "SPECIFICATION Spec\n",
        "The init state relation is not a boolean expression.\n1",
    );
}

#[test]
fn tool_groups_progress_counts_before_checking_liveness() {
    startup_case(
        "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = (x + 1) % 1500\nP == <>(x = 0)\n====\n",
        "INIT Init\nNEXT Next\nPROPERTY P\n",
        &["-tool", "M"],
        0,
        |text| {
            let text = text.replace("\r\n", "\n");
            assert!(text.contains(": 1,501 states generated, 1,500 distinct states found, 0 states left on queue.\n@!@!@ENDMSG 2200 @!@!@\n@!@!@STARTMSG 2192:0 @!@!@"), "{text}");
            assert!(text.contains("@!@!@STARTMSG 2199:0 @!@!@\n1501 states generated, 1500 distinct states found, 0 states left on queue.\n@!@!@ENDMSG 2199 @!@!@"), "{text}");
        },
    );
}

#[test]
fn startup_specification_distinguishes_values_from_initial_predicates() {
    initial_predicate_error(
        "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nC == 1\nSpec == Init /\\ 1 /\\ [][Next]_x\n====\n",
        "SPECIFICATION Spec\n",
        "@!@!@STARTMSG 2247:0 @!@!@\nIn computing initial states, TLC expected a boolean expression,\nbut instead found 1.\n1\n@!@!@ENDMSG 2247 @!@!@",
    );
    for (part, code, frame) in [
        ("1", 75, "but instead found 1.\n1"),
        (
            "1 + 1",
            75,
            "but instead found 2.\nline 7, col 31 to line 7, col 35 of module M",
        ),
        (
            "C",
            151,
            "The operator C, which equals 1,\ncannot be used as a spec",
        ),
        ("Missing", 150, "Parsing or semantic analysis failed."),
    ] {
        let module = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nC == 1\nSpec == Init /\\ [][Next]_x /\\ {part}\n====\n"
        );
        startup_case(
            &module,
            "SPECIFICATION Spec\n",
            &["-tool", "M"],
            code,
            |text| {
                assert!(text.contains(frame), "{text}");
                match code {
                    75 => {
                        assert!(
                            text.contains("STARTMSG 1000:1 @!@!@\n@!@!@STARTMSG 2247:0"),
                            "{text}"
                        );
                        assert!(
                            text.contains("STARTMSG 2103:1")
                                && text.contains("0. Line 4, column 9 to line 4, column 13 in M"),
                            "{text}"
                        );
                        assert!(text.contains("0 states generated, 0 distinct states found, 0 states left on queue."), "{text}");
                    }
                    151 => assert!(text.contains("STARTMSG 2236:1"), "{text}"),
                    _ => assert!(text.contains("STARTMSG 3002:1"), "{text}"),
                }
            },
        );
    }
}

#[test]
fn startup_simulated_liveness_checks_each_completed_behavior() {
    let module = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nP == <>(x = 1)\nQ == <>(x = 0)\n====\n";
    for (property, code, generated) in [("P", 13, 4), ("Q", 0, 7)] {
        startup_case(
            module,
            &format!("INIT Init\nNEXT Next\nPROPERTY {property}\n"),
            &[
                "-tool",
                "-simulate",
                "num=2",
                "-depth",
                "3",
                "-seed",
                "1",
                "M",
            ],
            code,
            |text| {
                assert!(text.contains(&format!("The number of states generated: {generated}\nSimulation using seed 1 and aril 0")), "{text}");
                if code == 13 {
                    for frame in [
                        "STARTMSG 2116:1",
                        "STARTMSG 2264:1",
                        "STARTMSG 2217:4 @!@!@\n1: <Init line 4, col 9 to line 4, col 13 of module M>\nx = 0",
                        "STARTMSG 2218:4 @!@!@\n2: Stuttering",
                    ] {
                        assert!(text.contains(frame), "{text}");
                    }
                } else {
                    assert!(!text.contains("STARTMSG 2116:1"), "{text}");
                }
            },
        );
    }
}

#[test]
fn startup_instance_copies_draw_at_their_declaration() {
    for (defs, tuple, expected) in [
        (
            "I == INSTANCE Lib WITH K <- 1000\nB == RandomElement(1..1000)",
            "<<I!L, B>>",
            "<<731, 411>>",
        ),
        (
            "B == RandomElement(1..1000)\nINSTANCE Lib WITH K <- 1000\nC == RandomElement(1..1000)",
            "<<B, L, C>>",
            "<<731, 411, 208>>",
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("Lib.tla"), "---- MODULE Lib ----\nEXTENDS Naturals, TLC\nCONSTANT K\nL == RandomElement(1..K)\nLOCAL Hidden == RandomElement(1..1000)\n====\n").unwrap();
        std::fs::write(dir.path().join("M.tla"),format!("---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\n{defs}\nInit == x = {tuple}\nNext == x' = x\nInv == x # {expected}\n====\n")).unwrap();
        std::fs::write(
            dir.path().join("M.cfg"),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        )
        .unwrap();
        let args = ["-seed", "1", "-workers", "1", "M"];
        let verify = |out: Output| {
            let text = stdout(&out);
            assert_eq!(out.status.code(), Some(12), "{text}");
            assert!(text.contains(&format!("x = {expected}")), "{text}");
        };
        if let Some(cp) = tlc_with_community_modules() {
            verify(tlc_from(&cp, dir.path(), &dir.path().join("meta"), &args));
        }
        for backend in crate::harness::active_backends(&["interp", "auto", "jit", "rustc"]) {
            verify(tlc_on(backend, dir.path(), &args));
        }
    }
}

#[test]
fn startup_mixed_set_is_not_a_seeded_choice() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("M.tla"),"---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nB == RandomElement({1, TRUE})\nInit == x = B\nNext == x' = x\n====\n").unwrap();
    std::fs::write(dir.path().join("M.cfg"), "INIT Init\nNEXT Next\n").unwrap();
    let args = ["-seed", "1", "M"];
    if let Some(cp) = tlc_with_community_modules() {
        let out = tlc_from(&cp, dir.path(), &dir.path().join("meta"), &args);
        assert_eq!(out.status.code(), Some(75), "{}", stdout(&out));
        assert!(
            stdout(&out)
                .replace("\r\n", "\n")
                .contains("Attempted to compare boolean TRUE with non-boolean:\n1\n"),
            "{}",
            stdout(&out)
        );
    }
    for backend in crate::harness::active_backends(&["interp", "auto", "jit", "rustc"]) {
        let out = tlc_on(backend, dir.path(), &args);
        assert_eq!(out.status.code(), Some(1), "{backend}: {}", stdout(&out));
    }
}

#[test]
fn startup_simulation_reports_the_first_completed_component() {
    for (step, property, last) in [
        ("x' = x + 1", "[]<>(x < 3)", 5),
        ("x < 2 /\\ x' = x + 1", "<>(x = 5)", 2),
    ] {
        let module = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == {step}\nP == {property}\n====\n"
        );
        startup_case(
            &module,
            "INIT Init\nNEXT Next\nPROPERTY P\nCHECK_DEADLOCK FALSE\n",
            &[
                "-tool",
                "-simulate",
                "num=2",
                "-depth",
                "5",
                "-seed",
                "1",
                "M",
            ],
            13,
            |text| {
                for frame in [
                    "STARTMSG 2212:0",
                    "STARTMSG 2269:0",
                    "Computed 1 initial states...",
                    "STARTMSG 2190:0",
                ] {
                    assert!(text.contains(frame), "{text}");
                }
                assert_eq!(text.matches("STARTMSG 2209:0").count(), 2, "{text}");
                assert!(
                    text.contains(&format!("The number of states generated: {}", last + 1)),
                    "{text}"
                );
                for i in 0..=last {
                    assert!(text.contains(&format!("\nx = {i}\n")), "{text}");
                }
                assert!(
                    text.contains(&format!("STARTMSG 2218:4 @!@!@\n{}: Stuttering", last + 2)),
                    "{text}"
                );
            },
        );
    }
}

#[test]
fn startup_specification_reports_the_active_init_stack() {
    for (prefix, stack) in [
        (
            "(1 + 1) /\\ Init",
            "0. Line 7, column 10 to line 7, column 14 in M",
        ),
        (
            "I2 /\\ (1 + 1) /\\ Init",
            "0. Line 6, column 7 to line 6, column 11 in M\n1. Line 7, column 16 to line 7, column 20 in M",
        ),
        (
            "Init /\\ I2 /\\ (1 + 1)",
            "0. Line 4, column 9 to line 4, column 22 in M\n1. Line 4, column 9 to line 4, column 13 in M\n2. Line 4, column 18 to line 4, column 22 in M",
        ),
    ] {
        let module = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x, y\nInit == x = 0 /\\ y = 0\nNext == UNCHANGED <<x, y>>\nI2 == x = 0\nSpec == {prefix} /\\ [][Next]_<<x, y>>\n====\n"
        );
        startup_case(
            &module,
            "SPECIFICATION Spec\n",
            &["-tool", "M"],
            75,
            |text| {
                assert!(
                    text.contains("STARTMSG 2247:0") && text.contains("but instead found 2."),
                    "{text}"
                );
                assert!(
                    text.contains(stack)
                        && text.contains("0 states generated, 0 distinct states found"),
                    "{text}"
                );
            },
        );
    }
}

#[test]
fn startup_function_set_fingerprint_reports_both_frames() {
    startup_case(
        "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = [1..4 -> 1..2]\nNext == UNCHANGED x\n====\n",
        "INIT Init\nNEXT Next\n",
        &["-tool", "-maxSetSize", "11", "M"],
        75,
        |text| {
            for frame in [
                "STARTMSG 2102:1",
                "x = [1..4 -> 1..2]",
                "STARTMSG 2147:1",
                "0) line 4, col 13 to line 4, col 26 of module M",
                "1 states generated, 0 distinct states found",
            ] {
                assert!(text.contains(frame), "{text}");
            }
        },
    );
}

#[test]
fn startup_init_replay_prints_before_the_stack() {
    startup_case(
        "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == PrintT(\"hello\") /\\ x = 0\nNext == UNCHANGED x\nSpec == Init /\\ [][Next]_x /\\ (1 + 1)\n====\n",
        "SPECIFICATION Spec\n",
        &["-tool", "M"],
        75,
        |text| {
            assert_eq!(text.matches("\"hello\"").count(), 2, "{text}");
            assert!(
                text.contains("\"hello\"\n@!@!@STARTMSG 1000:1")
                    && text.contains("\"hello\"\n@!@!@STARTMSG 2103:1"),
                "{text}"
            );
            assert!(
                text.contains("2. Line 4, column 28 to line 4, column 32 in M"),
                "{text}"
            );
        },
    );
}

#[test]
fn startup_picked_simulation_seed_does_not_forbid_randomization() {
    startup_case(
        "---- MODULE M ----\nEXTENDS Naturals, TLC, Randomization, FiniteSets\nVARIABLE x\nB == RandomElement({\"a\", \"b\"})\nC == RandomSubset(1, 1..3)\nASSUME Cardinality(C) = 1\nInit == x = B\nNext == UNCHANGED x\n====\n",
        "INIT Init\nNEXT Next\n",
        &["-simulate", "num=1", "-depth", "2", "M"],
        0,
        |text| {
            assert!(text.contains("The number of states generated: 3"), "{text}");
        },
    );
}

#[test]
fn startup_init_distinguishes_constant_and_constructed_sets() {
    for (init, state, frame) in [
        (
            "S == [1..4 -> 1..2]\nInit == x = S",
            "x = [1..4 -> 1..2]",
            "    The error call stack is empty.",
        ),
        (
            "Init == x = [a : 1..4, b : 1..3]",
            "x = [a: 1..4, b: 1..3]",
            "0) line 4, col 13 to line 4, col 32 of module M",
        ),
    ] {
        let module = format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\n{init}\nNext == UNCHANGED x\n====\n"
        );
        startup_case(
            &module,
            "INIT Init\nNEXT Next\n",
            &["-tool", "-maxSetSize", "11", "M"],
            75,
            |text| {
                assert!(
                    text.contains("STARTMSG 2102:1")
                        && text.contains(state)
                        && text.contains(frame),
                    "{text}"
                );
                assert_eq!(
                    text.contains("STARTMSG 2147:1"),
                    init.starts_with("Init"),
                    "{text}"
                );
                assert_eq!(
                    text.contains("STARTMSG 2103:1"),
                    init.starts_with("S "),
                    "{text}"
                );
                assert!(
                    text.contains("1 states generated, 0 distinct states found"),
                    "{text}"
                );
            },
        );
    }
}

#[test]
fn startup_init_stack_follows_nested_predicates() {
    for (vars, body, last) in [
        (
            "x, y, z",
            "x = 0 /\\ (y = 0 /\\ z = 0)",
            "4. Line 4, column 28 to line 4, column 32 in M",
        ),
        (
            "x, y",
            "\\E v \\in {0}: x = v /\\ y = 0",
            "3. Line 4, column 32 to line 4, column 36 in M",
        ),
    ] {
        let module = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE {vars}\nInit == {body}\nNext == UNCHANGED <<{vars}>>\nSpec == Init /\\ (1 + 1) /\\ [][Next]_<<{vars}>>\n====\n"
        );
        startup_case(
            &module,
            "SPECIFICATION Spec\n",
            &["-tool", "M"],
            75,
            |text| {
                assert!(
                    text.contains("STARTMSG 2247:0")
                        && text.contains("STARTMSG 2103:1")
                        && text.contains(last),
                    "{text}"
                );
                assert!(
                    text.contains("Progress(1)")
                        && text.contains("0 states generated, 0 distinct states found"),
                    "{text}"
                );
            },
        );
    }
}

#[test]
fn startup_simulation_does_not_report_only_one_of_two_violations() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("M.tla"), "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nP == <>(x = 3)\nQ == <>(x = 2)\n====\n").unwrap();
    std::fs::write(
        dir.path().join("M.cfg"),
        "INIT Init\nNEXT Next\nPROPERTY P\nPROPERTY Q\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    let args = [
        "-tool",
        "-workers",
        "1",
        "-simulate",
        "num=1",
        "-depth",
        "1",
        "-seed",
        "1",
        "M",
    ];
    if let Some(cp) = tlc_with_community_modules() {
        let out = tlc_from(&cp, dir.path(), &dir.path().join("meta"), &args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(13), "{text}");
        assert!(
            text.contains("Temporal properties P and Q were violated.")
                && text.contains("The number of states generated: 2"),
            "{text}"
        );
    }
    runtime_walk(dir.path(), &args, |out| {
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(1), "{text}");
        assert!(text.contains("multiple temporal properties"), "{text}");
    });
}
