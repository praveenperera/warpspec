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

use harness::{cache_dir, generator, json, repo, stdout};

const DIR: &str = "cli/tests/specs/tlc";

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
    case(&["cli/tests/specs/tlc/Counter"], 0),
    // TLC scans a set enumeration it cannot sort as written: it meets 1 before "a" here, and
    // stops on the member before the one it seeks in the next three
    case(&["cli/tests/specs/tlc/MixedMember"], 0),
    case(&["cli/tests/specs/tlc/MixedStartup"], 10),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/mixed_state/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/typed_model_order/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "CounterAssume.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        10,
    ),
    case(
        &[
            "-config",
            "CounterDeadlock.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        11,
    ),
    case(
        &[
            "-deadlock",
            "-config",
            "CounterDeadlock.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "CounterInvariant.cfg",
            "cli/tests/specs/tlc/Counter.tla",
        ],
        12,
    ),
    case(
        &[
            "-dfid",
            "4",
            "-config",
            "CounterInvariant.cfg",
            "cli/tests/specs/tlc/Counter",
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
            "cli/tests/specs/tlc/Counter",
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
            "cli/tests/specs/tlc/Counter",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "CounterBoxProperty.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "CounterInitProperty.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        13,
    ),
    case(
        &[
            "-config",
            "CounterActionProperty.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        13,
    ),
    case(
        &[
            "-config",
            "CounterLiveness.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        13,
    ),
    case(
        &[
            "-config",
            "CounterNextError.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "CounterInvariantError.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        76,
    ),
    case(&["cli/tests/specs/tlc/ParseError"], 150),
    case(&["cli/tests/specs/tlc/SemanticError"], 150),
    // TLC reads the cfg first, so a missing spec with no cfg beside it is a cfg error
    case(
        &["-config", "Counter.cfg", "cli/tests/specs/tlc/Missing"],
        150,
    ),
    case(&["cli/tests/specs/tlc/Missing"], 151),
    case(
        &[
            "-config",
            "CounterUndefined.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "CounterNoValue.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "CounterMalformed.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        151,
    ),
    case(
        &["-config", "Nowhere.cfg", "cli/tests/specs/tlc/Counter"],
        151,
    ),
    case(&["cli/tests/specs/tlc/Table"], 0),
    case(
        &["-config", "TableArity.cfg", "cli/tests/specs/tlc/Table"],
        151,
    ),
    case(
        &["-config", "TableReplaced.cfg", "cli/tests/specs/tlc/Table"],
        0,
    ),
    case(&["cli/tests/specs/tlc/AssertAssume"], 10),
    case(
        &[
            "-config",
            "CounterSpecInit.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "CounterReplaceTypo.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "CounterReplaceVar.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        151,
    ),
    // a malformed cfg is reported before a spec that fails to parse or is missing
    case(
        &[
            "-config",
            "CounterMalformed.cfg",
            "cli/tests/specs/tlc/ParseError",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "CounterMalformed.cfg",
            "cli/tests/specs/tlc/Missing",
        ],
        151,
    ),
    // the cfg's own errors come before a false ASSUME
    case(
        &[
            "-config",
            "CounterSpecInitAssume.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "CounterUndefinedAssume.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        151,
    ),
    // and a spec that fails to parse comes before a POSTCONDITION it does not define
    case(
        &[
            "-config",
            "ParsePostcondition.cfg",
            "cli/tests/specs/tlc/ParseError",
        ],
        150,
    ),
    case(&["cli/tests/specs/tlc/SortSeqVariable"], 151),
    // a false Assert exits 14 wherever TLC evaluates it: in a [][A]_v conjunct on a step the
    // CONSTRAINT prunes and before an Append past the sequence's capacity (in a CONSTRAINT or
    // ACTION_CONSTRAINT, see `a_false_assert_in_a_constraint_traces_the_successor`)
    case(&["cli/tests/specs/tlc/PrunedAssert"], 14),
    case(&["cli/tests/specs/tlc/CutOrder"], 14),
    // and in a quantifier over a set held as interned handles
    case(&["cli/tests/specs/tlc/InternAssert"], 14),
    // an Assert that reads a register its own action wrote fails in the trace's replay too
    case(&["cli/tests/specs/tlc/RegisterFaultOrder"], 14),
    // an Assert guarding a tail call over a runtime value, in an invariant
    case(&["cli/tests/specs/tlc/RecTailAssertSmall"], 76),
    // an initial state Init finds before a branch that raises is checked first
    case(&["cli/tests/specs/tlc/InitFaultOrder"], 12),
    case(&["cli/tests/specs/tlc/InitFaultPasses"], 75),
    // and one the CONSTRAINT prunes still counts as found before it
    case(&["cli/tests/specs/tlc/InitPruned"], 12),
    // -dfid computes all of Init before it searches, so the error stops it first
    case(&["-dfid", "3", "cli/tests/specs/tlc/InitFaultOrder"], 75),
    // in a recursive operator's loop, the Assert TLC evaluates before a division by zero is
    // the error it reports
    case(&["cli/tests/specs/tlc/RecFaultOrder"], 14),
    // a step's error replays from the registers its expansion started with
    case(&["cli/tests/specs/tlc/RegisterSimulation"], 14),
    case(&["cli/tests/specs/tlc/SimRegisterPrefix"], 14),
    // an initial state that fails a PROPERTY's initial predicate before Init's error
    case(&["cli/tests/specs/tlc/InitPropertyFault"], 13),
    // a temporal atom that fails on an initial state sends TLC through Init again to find
    // the expression that failed, and Init's own error stops that replay
    case(&["cli/tests/specs/tlc/InitTemporalFault"], 75),
    case(&["cli/tests/specs/tlc/AssumeNotBoolean"], 10),
    // every element of SUBSET (1..3) is a set, which TLC stops testing against 1..4
    case(
        &[
            "-config",
            "IntervalClash.cfg",
            "cli/tests/specs/tlc/IntervalClash",
        ],
        75,
    ),
    // a cfg replaces the definitions of operator symbols, `++`, `\\ominus` and `^+`
    case(
        &[
            "-config",
            "CfgSymbols.cfg",
            "cli/tests/specs/tlc/CfgSymbols",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "CfgSymbolsKept.cfg",
            "cli/tests/specs/tlc/CfgSymbols",
        ],
        12,
    ),
    // TLC looks a symbol up as written, and SANY names `(-)` `\\ominus`
    case(
        &[
            "-config",
            "CfgSymbolsSynonym.cfg",
            "cli/tests/specs/tlc/CfgSymbols",
        ],
        151,
    ),
    // TLC checks the INVARIANTs' levels before any other name of the cfg
    case(
        &[
            "-config",
            "InvalidInvariant.cfg",
            "cli/tests/specs/tlc/InvalidInvariant",
        ],
        76,
    ),
    case(
        &[
            "-config",
            "InvalidInvariantTemporal.cfg",
            "cli/tests/specs/tlc/InvalidInvariant",
        ],
        76,
    ),
    // PROPERTYs TLC simplifies to TRUE, unless another temporal conjunct is left
    case(
        &["-config", "Tautology.cfg", "cli/tests/specs/tlc/Tautology"],
        77,
    ),
    case(
        &[
            "-config",
            "TautologyEither.cfg",
            "cli/tests/specs/tlc/Tautology",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "TautologyEmpty.cfg",
            "cli/tests/specs/tlc/Tautology",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "TautologyNot.cfg",
            "cli/tests/specs/tlc/Tautology",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "TautologyMixed.cfg",
            "cli/tests/specs/tlc/Tautology",
        ],
        0,
    ),
    // TLCGet of a search counter is undefined before TLC's checker exists, its level is not
    case(
        &[
            "-config",
            "TLCGetUndefined.cfg",
            "cli/tests/specs/tlc/TLCGetUndefined",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "TLCGetUndefinedLevel.cfg",
            "cli/tests/specs/tlc/TLCGetUndefined",
        ],
        0,
    ),
    // a successor holding a set TLC cannot list to fingerprint it
    case(
        &[
            "-config",
            "SubsetFingerprint.cfg",
            "cli/tests/specs/tlc/SubsetFingerprint",
        ],
        75,
    ),
    // a state predicate is one atom of TLC's tableau, whatever it would short-circuit to
    case(
        &[
            "-config",
            "TautologyState.cfg",
            "cli/tests/specs/tlc/Tautology",
        ],
        0,
    ),
    // an IF whose guard is constant is its chosen branch
    case(
        &[
            "-config",
            "TautologyIf.cfg",
            "cli/tests/specs/tlc/Tautology",
        ],
        77,
    ),
    // a \A over no values, however deep TLC unrolls the PROPERTY to find it
    case(
        &[
            "-config",
            "TautologyNested.cfg",
            "cli/tests/specs/tlc/Tautology",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "TautologyEmptyConjunct.cfg",
            "cli/tests/specs/tlc/Tautology",
        ],
        77,
    ),
    // a symbol replaced by a symbol, and in its module's scope
    case(
        &[
            "-config",
            "CfgSymbolsRhs.cfg",
            "cli/tests/specs/tlc/CfgSymbols",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "CfgSymbolsScoped.cfg",
            "cli/tests/specs/tlc/CfgSymbols",
        ],
        0,
    ),
    // a standard module's operator replaced wherever the spec applies it
    case(
        &[
            "-config",
            "StandardOverride.cfg",
            "cli/tests/specs/tlc/StandardOverride",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "StandardOverrideStartup.cfg",
            "cli/tests/specs/tlc/StandardOverride",
        ],
        151,
    ),
    // TLC fingerprints neither a successor the constraints prune nor, under a VIEW, the state
    case(
        &[
            "-config",
            "PrunedFingerprint.cfg",
            "cli/tests/specs/tlc/PrunedFingerprint",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "PrunedFingerprintAction.cfg",
            "cli/tests/specs/tlc/PrunedFingerprint",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "PrunedFingerprintView.cfg",
            "cli/tests/specs/tlc/PrunedFingerprint",
        ],
        0,
    ),
    // an empty factor empties a set of functions, records or tuples, whatever the others hold
    case(
        &[
            "-config",
            "EmptyFactors.cfg",
            "cli/tests/specs/tlc/EmptyFactors",
        ],
        0,
    ),
    // a spec's own TLCGet is no Java operator, so the substitution is constant level
    case(
        &[
            "-config",
            "ShadowTLCGet.cfg",
            "cli/tests/specs/tlc/ShadowTLCGet",
        ],
        0,
    ),
    // the cfg's replacement of a standard operator reaches ASSUMEs and every module, and
    // a symbol is named as SANY spells it, with the arity the spec gives it
    case(
        &[
            "-config",
            "StandardAssume.cfg",
            "cli/tests/specs/tlc/StandardAssume",
        ],
        10,
    ),
    case(
        &[
            "-config",
            "StandardOverrideScoped.cfg",
            "cli/tests/specs/tlc/StandardOverride",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "StandardOverrideSynonym.cfg",
            "cli/tests/specs/tlc/StandardOverride",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "StandardOverrideArity.cfg",
            "cli/tests/specs/tlc/StandardOverride",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "CfgSymbolsScopedArity.cfg",
            "cli/tests/specs/tlc/CfgSymbols",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "CfgSymbolsUndefined.cfg",
            "cli/tests/specs/tlc/CfgSymbols",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "CfgSymbolsStandardRhs.cfg",
            "cli/tests/specs/tlc/CfgSymbols",
        ],
        0,
    ),
    // TLC checks the value the cfg gives an invariant: TRUE drops it, anything else stops
    case(
        &[
            "-config",
            "InvariantValue.cfg",
            "cli/tests/specs/tlc/InvariantValue",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "InvariantValueFalse.cfg",
            "cli/tests/specs/tlc/InvariantValue",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "InvariantValueArity.cfg",
            "cli/tests/specs/tlc/InvariantValue",
        ],
        151,
    ),
    // TLC computes an IF's guard on no state, which short-circuits past the state atom
    case(
        &[
            "-config",
            "TautologyGuard.cfg",
            "cli/tests/specs/tlc/Tautology",
        ],
        77,
    ),
    // a LET's own TLCGet is no Java operator either
    case(
        &[
            "-config",
            "ShadowTLCGetLet.cfg",
            "cli/tests/specs/tlc/ShadowTLCGetLet",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "TLCGetUndefinedSpec.cfg",
            "cli/tests/specs/tlc/TLCGetUndefined",
        ],
        151,
    ),
    // TLC builds the PROPERTYs' tableau before it checks the ASSUMEs, evaluating each constant
    // part, inside `<>` and an IF's guard too, and stops on one that fails or is no Boolean
    case(
        &[
            "-config",
            "TautologyFailing.cfg",
            "cli/tests/specs/tlc/Tautology",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "TautologyNotBool.cfg",
            "cli/tests/specs/tlc/Tautology",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "TautologyIfError.cfg",
            "cli/tests/specs/tlc/Tautology",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "TautologyAssume.cfg",
            "cli/tests/specs/tlc/TautologyAssume",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "TautologyAssumeEither.cfg",
            "cli/tests/specs/tlc/TautologyAssume",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "TautologyAssumeFailing.cfg",
            "cli/tests/specs/tlc/TautologyAssume",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "TautologyAssumeChecked.cfg",
            "cli/tests/specs/tlc/TautologyAssume",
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
            "cli/tests/specs/tlc/cases/cfg_param_false_pass/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/cfg_temporal_false_pass/M",
        ],
        13,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/constant_override_false_ref/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/constant_override_local_name/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/mixed_assume_nested/M",
        ],
        10,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/mixed_interval_runtime/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/nested_element_clash/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/operator_constant_arity/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/property_arity/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/runtime_subset_kind/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scalar_constant_arity/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_both_standard/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_instance_lhs/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_missing_standard/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_other_standard/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_precedence_standard/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_standard_rhs/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_symbol_undefined_rhs/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_symbol_wrong_module/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_undefined_rhs_unused/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_unrelated_known_lhs/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_unrelated_known_rhs/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_variable_rhs/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/standard_named_lhs_arity/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/standard_named_rhs_arity/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/standard_rhs_chain/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/sub_eval_bad_key/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/subset_nested_kind/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/subset_right_product/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/tautology_cfg_value_checked/M",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/tautology_cfg_value_temporal/M",
        ],
        13,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/tautology_config_empty/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/tautology_constant_error/M",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/tautology_false_assume/M",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/tautology_if_error_cond/M",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/tautology_if_unreachable_form/M",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/tautology_non_bool/M",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/tautology_unreachable_error/M",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/view_infinite/M",
        ],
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
            "cli/tests/specs/tlc/cases/cfg_value_foreign_local/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/cfg_value_foreign_local_action/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/symbol_user_synonym_lhs/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/symbol_user_synonym_rhs/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/symbol_user_synonym_scoped/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/standard_named_rhs_call/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/standard_named_rhs_argument/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/standard_named_rhs_argument_holds/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/level_after_cfg_value/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/level_scoped_value/M",
        ],
        76,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/typed_model_listed/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/runtime_set_kind_clash/M",
        ],
        76,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/order_invariant_before_tableau/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/order_substitution_before_tableau/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/order_property_before_assume/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_symbol_inherited/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_symbol_inherited_assume/M",
        ],
        10,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_inherited_assume_holds/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_local_instance_hidden/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_constant_lhs/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_standard_instance_copy/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/standard_scope_arity/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/cfg_value_standard/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/member_java_set_nested/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/product_runtime_subset_empty/M",
        ],
        75,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/product_untyped_model/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/any_listed_untyped/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/order_value_second_invariant/M",
        ],
        76,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/level_unreferenced_let/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/temporal_quant_domain_error/M",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/temporal_if_subscript/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/tautology_print/M",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/tableau_print_checked/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/tautology_let_unused_state/M",
        ],
        77,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/temporal_let_used_state/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/subset_lone_left_empty/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/subset_lone_left_compared/M",
        ],
        76,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/cfg_value_local_param_used/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/cfg_value_local_same/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scope_separate_rhs/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/temporal_fairness_subscript/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/temporal_exists/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/temporal_lazy_quant_guard/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/temporal_action_subscript/M",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/subset_runtime_short/M",
        ],
        76,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/subset_runtime_short2/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/init_override/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/temporal_if_only_branch/M",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/temporal_angle_plain/M",
        ],
        255,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/any_listed_hit_untyped/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/any_listed_hit_typed/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scoped_copy_nested_trace/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/two_scoped_standard_symbol_trace/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/same_name_other_scope_zero_init/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/same_name_other_scope_value/M",
        ],
        151,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/constant_empty_universal_property/M",
        ],
        0,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/subset_constant_first_clash/M",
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
            "cli/tests/specs/tlc/Counter",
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
            "cli/tests/specs/tlc/Counter",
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
            "cli/tests/specs/tlc/LiveCounter",
        ],
        0,
    ),
    case(&["cli/tests/specs/tlc/LiveCounter"], 0),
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
            "cli/tests/specs/tlc/DeadPruned",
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
            "cli/tests/specs/tlc/PostLasso",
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
            "cli/tests/specs/tlc/PostLasso",
        ],
        13,
    ),
    // POSTCONDITION: TLC's exit 10 for one FALSE or failing to evaluate, and the violation's
    // code after a violation
    case(&["cli/tests/specs/tlc/Post"], 0),
    case(
        &["-config", "PostFalse.cfg", "cli/tests/specs/tlc/Post"],
        10,
    ),
    case(
        &["-config", "PostFailed.cfg", "cli/tests/specs/tlc/Post"],
        10,
    ),
    case(
        &["-config", "PostViolated.cfg", "cli/tests/specs/tlc/Post"],
        12,
    ),
    case(
        &[
            "-simulate",
            "num=3",
            "-depth",
            "5",
            "-seed",
            "1",
            "cli/tests/specs/tlc/Post",
        ],
        10,
    ),
    // the evaluation errors TLC gives codes apart: a false Assert in Next or in a [][A]_v
    // conjunct exits 14, an error computing an initial state 75, any other error in a [][A]_v
    // conjunct 255
    case(
        &[
            "-config",
            "ErrorsNextAssert.cfg",
            "cli/tests/specs/tlc/Errors",
        ],
        14,
    ),
    case(
        &[
            "-config",
            "ErrorsInitAssert.cfg",
            "cli/tests/specs/tlc/Errors",
        ],
        75,
    ),
    case(
        &["-config", "ErrorsInitDiv.cfg", "cli/tests/specs/tlc/Errors"],
        75,
    ),
    case(
        &[
            "-config",
            "ErrorsActionAssert.cfg",
            "cli/tests/specs/tlc/Errors",
        ],
        14,
    ),
    case(
        &[
            "-config",
            "ErrorsActionDiv.cfg",
            "cli/tests/specs/tlc/Errors",
        ],
        255,
    ),
    // an unscoped value beats a module-scoped override of one declaration
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/cfg_value_shadows_scoped/M",
        ],
        12,
    ),
    // the override scoped to the module reading the other wins, in either cfg order
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/scoped_order_reader_wins/M",
        ],
        0,
    ),
    // an INVARIANT substituted by a constant equal to FALSE
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/invariant_substituted_constant/M",
        ],
        151,
    ),
    // a constant INVARIANT equal to 2
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/invariant_constant_nonbool/M",
        ],
        151,
    ),
    // a constant PROPERTY equal to 2
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/property_constant_nonbool/M",
        ],
        151,
    ),
    // an INIT the cfg gives a value
    case(
        &["-config", "M.cfg", "cli/tests/specs/tlc/cases/init_value/M"],
        151,
    ),
    // a NEXT the cfg gives a value
    case(
        &["-config", "M.cfg", "cli/tests/specs/tlc/cases/next_value/M"],
        151,
    ),
    // an INIT that takes an argument
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/init_parameter/M",
        ],
        151,
    ),
    // a NEXT that takes an argument, refused before the PROPERTY
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/next_parameter_before_property/M",
        ],
        151,
    ),
    // TLC sorts the left side of \\subseteq first
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/subseteq_sort_tuples/M",
        ],
        75,
    ),
    // TLC sorts a left side built on the state first
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/subseteq_sort_runtime/M",
        ],
        75,
    ),
    // two differently typed model values on the left side
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/subseteq_sort_typed/M",
        ],
        75,
    ),
    // cfg-named invariants keep their written bodies past module-scoped overrides
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/cfg_name_written_body/M",
        ],
        12,
    ),
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/cfg_name_scoped_level/M",
        ],
        75,
    ),
    // a union through an operator call stays lazy
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/lazy_union_alias/M",
        ],
        0,
    ),
    // an intersection keeps its empty function's listed domain
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/empty_form_sets_cap/M",
        ],
        0,
    ),
    // with no temporal PROPERTY, TLC builds no tableau and never evaluates the
    // SPECIFICATION's temporal conjunct
    case(
        &[
            "-config",
            "M.cfg",
            "cli/tests/specs/tlc/cases/spec_temporal_without_property/M",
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
            "cli/tests/specs/tlc/Errors",
        ],
        0,
    ),
    case(
        &[
            "-continue",
            "-config",
            "ErrorsContinueDeadlock.cfg",
            "cli/tests/specs/tlc/Errors",
        ],
        11,
    ),
    case(
        &[
            "-continue",
            "-config",
            "ErrorsContinueAssert.cfg",
            "cli/tests/specs/tlc/Errors",
        ],
        14,
    ),
    // the deadlock TLC expands first stops it before the Assert at the same depth
    case(&["-continue", "cli/tests/specs/tlc/StopOrder"], 11),
    // at one level, the Assert TLC meets expanding the first state stops it before the error
    // evaluating the invariant on a successor of the second
    case(&["-continue", "cli/tests/specs/tlc/ContinueKinds"], 14),
    // the initial states before a branch of Init that raises are checked, and their
    // violations reported, before TLC stops on the error
    case(&["-continue", "cli/tests/specs/tlc/InitFaultOrder"], 75),
    case(&["-continue", "cli/tests/specs/tlc/InitPruned"], 75),
    // from one state, the Assert Next raises first stops TLC before a later successor breaks
    // the invariant or fails to evaluate it, and a successor queued before it still counts
    case(&["-continue", "cli/tests/specs/tlc/LaterFalse"], 14),
    case(&["-continue", "cli/tests/specs/tlc/LaterFatal"], 14),
    case(&["-continue", "cli/tests/specs/tlc/TraceAfterFatal"], 14),
];

/// `[]Q` with Q a `[]` formula, which TLC checks through its tableau as it expands each state,
/// so a deadlock or an error there comes first, and warpspec refuses
const TABLEAU_CASES: &[Case] = &[
    case(
        &[
            "-config",
            "CounterBoxBoxProperty.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        12,
    ),
    // []Q, with Q == []P, through Q's name
    case(
        &[
            "-config",
            "CounterBoxName.cfg",
            "cli/tests/specs/tlc/Counter",
        ],
        12,
    ),
    // []Q, with Q == []P and P replaced in the cfg
    case(
        &[
            "-config",
            "CounterBoxReplaced.cfg",
            "cli/tests/specs/tlc/Counter",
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
        .env("WARPSPEC_GEN", generator())
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_NO_GPU", "1")
        .current_dir(repo())
        .output()
        .expect("run warpspec tlc")
}

/// `warpspec check --cpu --json` on what the TLC command line `args` checks, on the compiled
/// pipeline
fn check(args: &[&str]) -> Output {
    check_with(args, Tier0::Off)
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

/// [`check`] with tier 0 as `tier0` says
fn check_with(args: &[&str], tier0: Tier0) -> Output {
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
        .env("WARPSPEC_GEN", generator())
        .env_remove("WARPSPEC_CACHE_DIR")
        .current_dir(repo())
        .output()
        .expect("run warpspec check")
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
    let text = stdout(&tlc(&["-continue", "cli/tests/specs/tlc/StopOrder"]));
    assert_eq!(
        text.matches("Error: Deadlock reached.").count(),
        1,
        "{text}"
    );
    assert!(!text.contains("Assert"), "{text}");
}

/// A false Assert in a CONSTRAINT or ACTION_CONSTRAINT on a successor exits 14 with that
/// successor in the trace, as TLC traces it: the generator refuses the model, and the default
/// backend checks it on tier 0
#[test]
fn a_false_assert_in_a_constraint_traces_the_successor() {
    const DIR: &str = "cli/tests/specs/tlc";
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
            .env("WARPSPEC_GEN", generator())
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
            text.contains(&format!("<Next>\nx = {last}")),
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

        // the compiled tier alone refuses it rather than trace only the states before
        let c = format!("{cfg}.cfg");
        let out = check(&["-config", &c, &format!("{DIR}/{spec}")]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{cfg}: {v}");
        assert_eq!(v["error"]["kind"], "generation", "{cfg}: {v}");
    }
}

#[test]
fn continue_reports_violations_before_an_init_error() {
    let text = stdout(&tlc(&["-continue", "cli/tests/specs/tlc/InitFaultOrder"]));
    let inv = text.find("Invariant Inv is violated").expect(&text);
    let init = text.find("Evaluating Init failed").expect(&text);
    assert!(inv < init, "{text}");
}

/// A simulated step that writes a register and then fails replays its fault from the
/// registers the step read, and each step of its trace from the registers the walk read there,
/// with a trace and without one; TLC's simulator reports the same Assert, under its exit code
/// for any error there, 255
#[test]
fn simulation_replays_a_fault_from_the_registers_before_its_step() {
    for spec in [
        "cli/tests/specs/tlc/RegisterSimulation",
        "cli/tests/specs/tlc/SimRegisterPrefix",
    ] {
        let args = ["-simulate", "num=5", "-depth", "5", "-seed", "1", spec];
        let out = tlc(&args);
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(14), "{spec}: {text}");
        assert!(
            text.contains("The first argument of Assert evaluated to FALSE"),
            "{spec}: {text}"
        );

        let out = check(&args);
        assert_eq!(out.status.code(), Some(14), "{spec}: {}", stdout(&out));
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
            .env("WARPSPEC_GEN", generator())
            .env_remove("WARPSPEC_CACHE_DIR")
            .current_dir(repo())
            .output()
            .expect("run warpspec check");
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(14), "{spec}: {text}");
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
                    (c, tlc(c.args), check(c.args), cold)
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
fn a_box_of_a_box_is_refused_where_tlc_checks_it_through_its_tableau() {
    for c in TABLEAU_CASES {
        let out = tlc(c.args);
        assert_eq!(
            out.status.code(),
            Some(1),
            "warpspec tlc {:?}: {}",
            c.args,
            stdout(&out)
        );
        let out = check(c.args);
        let v = json(&out);
        assert_eq!(
            out.status.code(),
            Some(1),
            "warpspec check {:?}: {v}",
            c.args
        );
        let m = v["error"]["message"].as_str().unwrap_or_default();
        assert!(m.contains("[]Q with Q a [] formula"), "{:?}: {m}", c.args);
    }
}

/// Specs TLC stops on, or checks, in a way warpspec cannot reproduce, which it refuses as
/// unsupported rather than check: a call the cfg's substitution makes endless, `AssertError`, whose Java catches the error of
/// its argument, a `TLCGet` key warpspec does not compute before checking, and a `<-` whose right side
/// is overridden too
#[test]
fn refuses_errors_it_cannot_reproduce() {
    for (cfg, spec, want) in [
        ("CyclicRedefine", "CyclicRedefine", "calls nest past"),
        (
            "AssertErrorArg",
            "AssertErrorArg",
            "TLCExt!AssertError is implemented by TLC in Java",
        ),
        ("M", "cases/rhs_cfg_value/M", "also overrides"),
        ("M", "cases/rhs_scoped_override/M", "also overrides"),
        (
            "TLCGetUndefinedRevision",
            "TLCGetUndefined",
            "TLCGet(\"revision\") is not supported",
        ),
    ] {
        let path = format!("cli/tests/specs/tlc/{spec}");
        let out = check(&["-config", &format!("{cfg}.cfg"), &path]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{cfg}: {v}");
        assert_eq!(v["result"], "stopped", "{cfg}: {v}");
        let message = v["error"]["message"].as_str().unwrap_or_default();
        assert!(message.contains(want), "{cfg}: {v}");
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
            &["Evaluating invariant A failed on an initial state"],
        ),
    ];
    for (name, exit, lines) in cases {
        let spec = format!("cli/tests/specs/{name}");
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
        "cli/tests/specs/tlc/Counter",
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
        for l in lines.by_ref() {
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
        "cli/tests/specs/tlc/Counter",
    ]);
    assert_eq!(inv.status.code(), Some(12));
    let f = frames(&stdout(&inv));
    // a slow runner may report progress on its timer before the search stops, which only
    // the progress report the search closes with is sure to give
    let last_progress = f.iter().rposition(|(c, ..)| *c == 2200);
    let codes: Vec<u16> = f
        .iter()
        .enumerate()
        .filter(|&(i, (c, ..))| *c != 2200 || Some(i) == last_progress)
        .map(|(_, (c, ..))| *c)
        .collect();
    // TLC closes a search a failure stopped with its counts too
    assert_eq!(
        codes,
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
        "cli/tests/specs/tlc/Counter",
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

    let parse = tlc(&["-tool", "cli/tests/specs/tlc/ParseError"]);
    assert_eq!(parse.status.code(), Some(150));
    let f = frames(&stdout(&parse));
    assert!(
        f.iter().any(|(c, class, t)| (*c, *class) == (3002, 1)
            && t == "Parsing or semantic analysis failed."),
        "{f:#?}"
    );
    assert!(!f.iter().any(|(c, ..)| *c == 2219), "{f:#?}");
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
        args.push("cli/tests/specs/tlc/NoNextAction");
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
            2u64,
            1u64,
        ),
        (
            "NoNextCount",
            "---- MODULE NoNextCount ----\nEXTENDS Integers\nVARIABLE x\nSpec == x \\in 0..2\nKeep == x > 0\n====\n",
            "SPECIFICATION Spec\nCONSTRAINT Keep\n",
            "Finished computing initial states: 3 states generated, with 2 of them distinct at ",
            3u64,
            2u64,
        ),
    ];
    for (name, tla, cfg, init_prefix, want_gen, want_dist) in cases {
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
        // check --continue --json must not inflate generated counts via synthetic Next errors
        let out = harness::run(&[
            "check",
            spec_s,
            conf_s,
            "--cpu",
            "--cpu-backend",
            "jit",
            "--continue",
            "--json",
        ]);
        assert_eq!(out.status.code(), Some(75), "{name}");
        let v = json(&out);
        assert_eq!(v["error"]["kind"], "no_next_action", "{name}: {v}");
        assert_eq!(
            v["runner"]["stopped_bfs"]["generated"], want_gen,
            "{name}: {v}"
        );
        assert_eq!(
            v["runner"]["stopped_bfs"]["distinct"], want_dist,
            "{name}: {v}"
        );
        assert_eq!(
            v["runner"]["stopped_bfs"]["init_generated"], want_gen,
            "{name}: {v}"
        );
        assert!(v["runner"]["generated_all"].is_null(), "{name}: {v}");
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
        "cli/tests/specs/tlc/Counter",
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

    // -dfid claims completion, with TLC's depth-first codes, only for a bound two past the
    // deepest of Counter's three levels, as TLC does
    for (depth, verdict) in [(1, 1000), (4, 1000), (5, 2193)] {
        let out = tlc(&[
            "-tool",
            "-dfid",
            &depth.to_string(),
            "cli/tests/specs/tlc/Counter",
        ]);
        assert_eq!(out.status.code(), Some(0));
        let f = frames(&stdout(&out));
        assert_eq!(
            codes(&f),
            [
                2262, 2271, 2220, 2219, 2185, 2208, verdict, 2206, 2204, 2186
            ],
            "-dfid {depth}: {f:#?}"
        );
    }
    let full = tlc(&["-tool", "-dfid", "10", "cli/tests/specs/tlc/Counter"]);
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
        "cli/tests/specs/tlc/Counter",
    ]);
    assert_eq!(invariant.status.code(), Some(12));
    let f = frames(&stdout(&invariant));
    assert_eq!(
        codes(&f),
        [
            2262, 2271, 2220, 2219, 2185, 2208, 2110, 2121, 2217, 2217, 2217, 2206, 2204, 2186
        ],
        "{f:#?}"
    );
    let deadlock = tlc(&[
        "-tool",
        "-dfid",
        "6",
        "-config",
        "CounterDeadlock.cfg",
        "cli/tests/specs/tlc/Counter",
    ]);
    assert_eq!(deadlock.status.code(), Some(11));
    let f = frames(&stdout(&deadlock));
    assert_eq!(
        codes(&f),
        [
            2262, 2271, 2220, 2219, 2185, 2208, 2114, 2121, 2216, 2216, 2216, 2206, 2204, 2186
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

    // an ASSUME whose Assert fails is TLC's failed evaluation, never a pass, warnings or not
    let assume = tlc(&["-tool", "-nowarning", "cli/tests/specs/tlc/AssertAssume"]);
    assert_eq!(assume.status.code(), Some(10), "{}", stdout(&assume));
    let f = frames(&stdout(&assume));
    assert_eq!(
        codes(&f),
        [2262, 2187, 2220, 2219, 2185, 2105, 2186],
        "{f:#?}"
    );
    // so is one that is not a Boolean
    let number = tlc(&[
        "-tool",
        "-nowarning",
        "cli/tests/specs/tlc/AssumeNotBoolean",
    ]);
    assert_eq!(number.status.code(), Some(10), "{}", stdout(&number));
    let f = frames(&stdout(&number));
    assert_eq!(
        codes(&f),
        [2262, 2187, 2220, 2219, 2185, 2105, 2186],
        "{f:#?}"
    );
}

/// TLC's own message for each PROPERTY whose tableau it cannot build, before it computes a
/// state: a constant part that is no Boolean (2215), `<><<A>>_v` under no `[]` (2214), and
/// a division by zero, whose 2179 TLC frames on the last line of the EvalException it
/// reports as its general error; and what the tableau's constant parts print, once, before
/// a tautology is refused (2253) or the check goes on
#[test]
fn tool_frames_tableau_errors_as_tlc_does() {
    let run = |case: &str| {
        let out = tlc(&[
            "-tool",
            "-config",
            "M.cfg",
            &format!("cli/tests/specs/tlc/cases/{case}/M"),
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

    let (exit, out) = run("tautology_print");
    assert_eq!(exit, Some(77), "{out}");
    assert!(
        out.contains(concat!(
            "@!@!@ENDMSG 2185 @!@!@\n",
            "\"RUN-ONCE\"\n",
            "@!@!@STARTMSG 2253:1 @!@!@\n",
            "Temporal formula is a tautology (its negation is unsatisfiable).\n",
            "@!@!@ENDMSG 2253 @!@!@\n",
            "@!@!@STARTMSG 2186:0 @!@!@\n",
        )),
        "{out}"
    );
    assert_eq!(out.matches("RUN-ONCE").count(), 1, "{out}");

    let (exit, out) = run("tableau_print_checked");
    assert_eq!(exit, Some(0), "{out}");
    assert!(
        out.contains("@!@!@ENDMSG 2185 @!@!@\n\"RUN-ONCE\"\n"),
        "{out}"
    );
    assert_eq!(out.matches("RUN-ONCE").count(), 1, "{out}");
}

#[test]
fn plain_output_reads_as_tlcs() {
    let out = tlc(&[
        "-config",
        "CounterInvariant.cfg",
        "cli/tests/specs/tlc/Counter",
    ]);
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

    let ok = tlc(&["-workers", "2", "cli/tests/specs/tlc/Counter"]);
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
            "cli/tests/specs/tlc/InitBad",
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
        "cli/tests/specs/tlc/InitBad",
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
    let tuned = tlc(&["-cleanup", "-fpmem", "0.5", "cli/tests/specs/tlc/Counter"]);
    let text = stdout(&tuned);
    assert_eq!(tuned.status.code(), Some(0), "{text}");
    assert!(text.contains("Warning: -fpmem is ignored: "), "{text}");
    let quiet = tlc(&["-nowarning", "-cleanup", "cli/tests/specs/tlc/Counter"]);
    assert!(!stdout(&quiet).contains("Warning:"), "{}", stdout(&quiet));

    let dump = tlc(&[
        "-tool",
        "-dump",
        "dot,constrained",
        "states",
        "cli/tests/specs/tlc/Counter",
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
            "the TLC option -dump dot,constrained is not supported: warpspec does not write the states the CONSTRAINT prunes"
        ),
        "{text}"
    );
    assert!(!Path::new(&repo()).join("states.dot").exists());

    for (args, want) in [
        (
            &["-bogus", "cli/tests/specs/tlc/Counter"][..],
            "Error: unrecognized option: -bogus",
        ),
        (&["-workers"], "Error: the option -workers needs a value"),
        (&[], "Error: missing input TLA+ module"),
        (
            &["-simulate", "-continue", "cli/tests/specs/tlc/Counter"],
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
    let coverage = tlc(&[
        "-tool",
        "-coverage",
        "-deadlock",
        "cli/tests/specs/tlc/Counter",
    ]);
    assert_eq!(coverage.status.code(), Some(1));
    let f = frames(&stdout(&coverage));
    assert_eq!(f[1].0, 1102, "{f:#?}");
    assert!(
        f[1].2
            .starts_with("bad value \"-deadlock\" for -coverage: expected an integer"),
        "{f:#?}"
    );
    // a text value may be anything, as in TLC
    let text = tlc(&["-lncheck", "-deadlock", "cli/tests/specs/tlc/Counter"]);
    assert_eq!(text.status.code(), Some(0), "{}", stdout(&text));
    // -config adds the extension a bare name lacks, as TLC does
    let bare = tlc(&["-config", "CounterInvariant", "cli/tests/specs/tlc/Counter"]);
    assert_eq!(bare.status.code(), Some(12), "{}", stdout(&bare));
    let help = tlc(&["-help"]);
    assert_eq!(help.status.code(), Some(0));
    assert!(stdout(&help).contains("Usage: warpspec tlc [-option] SPEC[.tla]"));
}

#[test]
fn cfg_values_beyond_tlcs() {
    // TLC's cfg parser rejects negative numbers and tuples; warpspec reads both
    let out = check(&["cli/tests/specs/tlc/CfgValues"]);
    let v: Value = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["stats"]["distinct"], 3, "{v}");

    // the table takes x through 7 and 9; `F <- G` replaces it, so x stays 9, as in TLC
    let table = json(&check(&["cli/tests/specs/tlc/Table"]));
    assert_eq!(table["stats"]["distinct"], 2, "{table}");
    let replaced = json(&check(&[
        "-config",
        "TableReplaced.cfg",
        "cli/tests/specs/tlc/Table",
    ]));
    assert_eq!(replaced["stats"]["distinct"], 1, "{replaced}");
}

#[test]
fn prints_what_print_and_printt_print_unframed_as_tlc_does() {
    // TLC prints the ASSUMEs' lines as they are, between its frames, even under -tool
    let tool = tlc(&["-tool", "-nowarning", "cli/tests/specs/tlc/Prints"]);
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

    let plain = tlc(&["cli/tests/specs/tlc/Prints"]);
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
    let out = tlc(&["-tool", "cli/tests/specs/tlc/Counter"]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    assert_eq!(String::from_utf8_lossy(&out.stderr), "");
    frames(&stdout(&out));
    // without -tool they still go to stderr
    let plain = tlc(&["cli/tests/specs/tlc/Counter"]);
    assert!(
        String::from_utf8_lossy(&plain.stderr).contains("warpspec: note: "),
        "{}",
        String::from_utf8_lossy(&plain.stderr)
    );
}

#[test]
fn a_cfg_tlc_cannot_read_stops_it_before_sany() {
    // TLC reads the cfg first, so a missing spec with no cfg beside it is TLC's unreadable
    // cfg, reported before SANY and without warpspec check's hint about its arguments
    let missing = tlc(&["cli/tests/specs/tlc/Missing"]);
    let text = stdout(&missing);
    assert_eq!(missing.status.code(), Some(151), "{text}");
    assert_eq!(
        text.lines().skip(1).collect::<Vec<_>>(),
        [
            "Error: Cannot read the configuration file cli/tests/specs/tlc/Missing.cfg:",
            "File not found."
        ],
        "{text}"
    );
    let tool = tlc(&[
        "-tool",
        "-config",
        "Nowhere.cfg",
        "cli/tests/specs/tlc/Counter",
    ]);
    assert_eq!(tool.status.code(), Some(151));
    let f = frames(&stdout(&tool));
    // TLC exits at once, without its closing message
    assert_eq!(codes(&f), [2262, 5001], "{f:#?}");
    assert_eq!(
        f[1].2,
        "Cannot read the configuration file Nowhere.cfg:\nFile not found."
    );

    // a malformed cfg stops TLC before SANY too, but with its closing message
    let malformed = tlc(&[
        "-tool",
        "-config",
        "CounterMalformed.cfg",
        "cli/tests/specs/tlc/Missing",
    ]);
    assert_eq!(malformed.status.code(), Some(151));
    let f = frames(&stdout(&malformed));
    let c = codes(&f);
    assert!(!c.contains(&2220), "{f:#?}");
    assert_eq!(c[c.len() - 2..], [5006, 2186], "{f:#?}");

    // a missing spec with its cfg found is SANY's, as in TLC
    let spec = tlc(&[
        "-tool",
        "-config",
        "Counter.cfg",
        "cli/tests/specs/tlc/Missing",
    ]);
    assert_eq!(spec.status.code(), Some(150));
    let c = codes(&frames(&stdout(&spec)));
    assert!(c.contains(&2220) && c.contains(&3002), "{c:?}");
}

#[test]
fn tool_frames_the_aliass_warnings() {
    let out = tlc(&[
        "-tool",
        "-config",
        "cli/tests/specs/AliasTraceNotRecord.cfg",
        "cli/tests/specs/AliasTrace",
    ]);
    let f = frames(&stdout(&out));
    assert!(
        f.iter().any(|(c, class, t)| (*c, *class) == (1000, 3)
            && t == "ALIAS NotRecord is no record on states 1, 2, 3, 4; as TLC does, those states print their variables."),
        "{f:#?}"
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
        .env("WARPSPEC_GEN", generator())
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
            vec![spec("cli/tests/specs/tlc/Counter")],
        ]
        .concat(),
        // a PROPERTY an initial state fails
        [
            v(&["-tool", "-dumpTrace", "json", "i.json"]),
            vec![spec("cli/tests/specs/InitProp")],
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
            vec![spec("cli/tests/specs/AliasTrace")],
        ]
        .concat(),
        [
            v(&["-tool", "-coverage", "1", "-config", "ParamsAll.cfg"]),
            vec![spec("cli/tests/specs/tlc/Params")],
        ]
        .concat(),
        [
            v(&["-dumpTrace", "json", "p.json", "-dumpTrace", "tla", "p.tla"]),
            vec![spec("cli/tests/specs/tlc/Params")],
        ]
        .concat(),
    ]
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
            "<Step line 6, col 1 to line 6, col 7 of module Params>: 5:8".to_string()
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
    // TLC counts the states of an action behind `\E` its own way, so only the places compare
    let places = |out: &str| -> Vec<String> {
        coverage(&framed(out))
            .into_iter()
            .map(|(_, t)| t.split(">: ").next().unwrap_or_default().to_string())
            .collect()
    };
    assert_eq!(places(&outs[3]), places(&touts[3]), "{}", touts[3]);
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

/// TLC's warning for a SYMMETRY with temporal PROPERTIES, word for word
const SYMMETRY_WARNING: &str = "Declaring symmetry during liveness checking is dangerous. It might cause TLC to miss violations of the stated liveness properties. Please check liveness without symmetry defined.";

/// Under a SYMMETRY, `warpspec tlc` checks temporal PROPERTIES over the orbits as TLC does,
/// reaching TLC's verdict where it is unsound (SymFairExit reports a violation no behavior
/// has, SymEdges misses one), and warns as TLC warns, right after it starts.
/// `--sound-symmetry-liveness` checks them over every state instead, with no TLC warning
#[test]
fn symmetry_liveness_is_tlcs_unless_asked_to_be_sound() {
    for (spec, tlc_exit, sound_exit) in [
        ("specs/regress/SymFairExit", 13, 0),
        ("specs/regress/SymEdges", 0, 13),
    ] {
        let out = tlc(&["-tool", spec]);
        let f = frames(&stdout(&out));
        assert_eq!(out.status.code(), Some(tlc_exit), "{spec}: {f:#?}");
        let codes: Vec<u16> = f.iter().map(|(c, ..)| *c).collect();
        let at = codes
            .iter()
            .position(|&c| c == 2279)
            .expect("TLC's warning");
        assert_eq!(codes[at - 1], 2185, "after Starting...: {f:#?}");
        assert_eq!(f[at], (2279, 3, SYMMETRY_WARNING.to_string()), "{spec}");

        let quiet = tlc(&["-tool", "-nowarning", spec]);
        assert_eq!(quiet.status.code(), Some(tlc_exit), "{spec}");
        assert!(frames(&stdout(&quiet)).iter().all(|(c, ..)| *c != 2279));

        let sound = tlc(&["-tool", "--sound-symmetry-liveness", spec]);
        let f = frames(&stdout(&sound));
        assert_eq!(sound.status.code(), Some(sound_exit), "{spec}: {f:#?}");
        assert!(f.iter().all(|(c, ..)| *c != 2279), "{spec}: {f:#?}");
    }

    // without -tool, TLC says how to turn the warning off, and warpspec's note on stderr names
    // the sound flag; -nowarning silences both
    let plain = tlc(&["specs/regress/SymEdges"]);
    let text = stdout(&plain);
    let warning = format!(
        "Warning: {SYMMETRY_WARNING}\n(Use the -nowarning option to disable this warning.)\n"
    );
    assert!(text.contains(&warning), "{text}");
    let note = |o: &std::process::Output| {
        String::from_utf8_lossy(&o.stderr)
            .lines()
            .filter(|l| l.contains("symmetry"))
            .map(str::to_string)
            .collect::<Vec<_>>()
    };
    let said = note(&plain);
    assert!(
        said.len() == 1 && said[0].contains("--sound-symmetry-liveness checks them"),
        "{said:#?}"
    );
    let quiet = tlc(&["-nowarning", "specs/regress/SymEdges"]);
    assert!(
        !stdout(&quiet).contains(SYMMETRY_WARNING),
        "{}",
        stdout(&quiet)
    );
    assert_eq!(note(&quiet), Vec::<String>::new());
    let sound = tlc(&["--sound-symmetry-liveness", "specs/regress/SymEdges"]);
    let said = note(&sound);
    assert!(
        said.len() == 1 && said[0].contains("--sound-symmetry-liveness: "),
        "{said:#?}"
    );
    let sound_quiet = tlc(&[
        "-nowarning",
        "--sound-symmetry-liveness",
        "specs/regress/SymEdges",
    ]);
    assert_eq!(note(&sound_quiet), Vec::<String>::new());

    // TLC's own frame, when TLC is at hand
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
    let spec = repo().join("interp/tests/specs/PlainOr");
    let spec = spec.to_str().expect("a UTF-8 path");
    for backend in ["interp", "jit", "rustc"] {
        for (flags, generated) in [(&[][..], 2), (&["-nowarning"][..], 3)] {
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .arg("tlc")
                .args(flags)
                .arg(spec)
                .env("WARPSPEC_CPU_BACKEND", backend)
                .env("WARPSPEC_GEN", generator())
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

/// A cold `warpspec tlc` on the default backend hands an evaluation error tier 0 met to the
/// compiled pipeline, and where the two agree closes with tier 0's totals at the failure,
/// which are TLC's, rather than the compiled search's snapshot from before the failing level
#[test]
fn a_handed_on_error_closes_with_tier0s_totals() {
    for (module, code) in [("GetUnset", 75), ("BadAssert", 14)] {
        let cache = tempfile::tempdir().expect("a cache directory");
        let spec = format!("interp/tests/specs/{module}");
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["tlc", "-workers", "1", &spec])
            .env_remove("WARPSPEC_TIER0")
            .env_remove("WARPSPEC_CPU_BACKEND")
            .env("WARPSPEC_GEN", generator())
            .env("WARPSPEC_CACHE_DIR", cache.path())
            .env("WARPSPEC_NO_GPU", "1")
            .current_dir(repo())
            .output()
            .expect("run warpspec tlc");
        let text = stdout(&out);
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(code), "{module}: {text}{err}");
        assert!(
            err.contains("tier 0 declined: it met an evaluation error"),
            "{module}: {err}"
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
        .env("WARPSPEC_GEN", "/nonexistent/tla-gpu-gen")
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
        let spec = format!("interp/tests/specs/{module}");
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
        "interp/tests/specs/GeneratedLabel",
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
        "interp/tests/specs/UnionLimitOutput",
    ]);
    assert_eq!(over.status.code(), Some(75), "{}", stdout(&over));
    let raised = tlc(&[
        "-tool",
        "-workers",
        "1",
        "-maxSetSize",
        "1100000",
        "interp/tests/specs/UnionLimitOutput",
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
    // 4-element unions pass across every backend, while 11-element comprehensions exit 75
    for (spec_path, want_code, want_stats) in [
        (
            "interp/tests/specs/WideSetsMap8",
            0,
            Some("16 states generated, 8 distinct states found, 0 states left on queue."),
        ),
        (
            "interp/tests/specs/WideSetsCup4",
            0,
            Some("2 states generated, 1 distinct states found, 0 states left on queue."),
        ),
        ("interp/tests/specs/WideSetsMap11", 75, None),
    ] {
        for backend in ["auto", "interp", "jit"] {
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .arg("tlc")
                .args(["-tool", "-workers", "1", "-maxSetSize", "2", spec_path])
                .env("WARPSPEC_CPU_BACKEND", backend)
                .env("WARPSPEC_GEN", generator())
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
            if let Some(stats) = want_stats {
                let f = frames(&text);
                assert!(
                    f.iter().any(|(c, _, t)| *c == 2199 && t == stats),
                    "{spec_path} ({backend}): {f:#?}"
                );
            }
        }
    }
    // IncompleteNext and DivInView report TLC's exact exit code and closing totals in `warpspec tlc`
    for (spec_path, want_code, want_stats) in [
        (
            "interp/tests/specs/IncompleteNext",
            75,
            "2 states generated, 1 distinct states found, 0 states left on queue.",
        ),
        (
            "interp/tests/specs/DivInView",
            255,
            "2 states generated, 1 distinct states found, 0 states left on queue.",
        ),
    ] {
        for backend in ["auto", "interp"] {
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .arg("tlc")
                .args(["-tool", "-workers", "1", spec_path])
                .env("WARPSPEC_CPU_BACKEND", backend)
                .env("WARPSPEC_GEN", generator())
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

#[test]
fn max_set_size_reaches_every_listing_and_leaves_intervals_walkable() {
    // Under -maxSetSize 11 TLC 2026.11.28 lists (1..4) \X (1..4) for TLCEval and ToString
    // and raises its evaluation error (exit 75, x = 0), fingerprints the same product kept
    // in a state only after generating it, and walks (1..12) and (1..1000001) member by
    // member for \subseteq Nat (exit 0). The compiled model cannot tell how TLC built a set,
    // so it refuses the listings (exit 1) rather than answer differently
    let ok = Some("2 states generated, 1 distinct states found, 0 states left on queue.");
    for (spec_path, want) in [
        (
            "interp/tests/specs/EvalProductBound",
            [("auto", 75), ("interp", 75), ("jit", 1), ("rustc", 1)],
        ),
        (
            "interp/tests/specs/StringProductBound",
            [("auto", 75), ("interp", 75), ("jit", 1), ("rustc", 1)],
        ),
        // TLC raises 75 with 1 generated; the fingerprint error is not modeled, so stop
        (
            "interp/tests/specs/StateProductBound",
            [("auto", 1), ("interp", 1), ("jit", 1), ("rustc", 1)],
        ),
        (
            "interp/tests/specs/RangeBound",
            [("auto", 0), ("interp", 0), ("jit", 0), ("rustc", 0)],
        ),
        (
            "interp/tests/specs/LargeSubset",
            [("auto", 0), ("interp", 0), ("jit", 0), ("rustc", 0)],
        ),
    ] {
        for (backend, code) in want {
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .arg("tlc")
                .args(["-tool", "-workers", "1", "-maxSetSize", "11", spec_path])
                .env("WARPSPEC_CPU_BACKEND", backend)
                .env("WARPSPEC_GEN", generator())
                .env("WARPSPEC_CACHE_DIR", cache_dir())
                .env("WARPSPEC_NO_GPU", "1")
                .current_dir(repo())
                .output()
                .expect("run warpspec tlc");
            let text = stdout(&out);
            assert_eq!(
                out.status.code(),
                Some(code),
                "{spec_path} ({backend}): {text}"
            );
            if code == 0 {
                let f = frames(&text);
                assert!(
                    f.iter()
                        .any(|(c, _, t)| *c == 2199 && Some(t.as_str()) == ok),
                    "{spec_path} ({backend}): {f:#?}"
                );
            }
        }
    }
}

#[test]
fn a_quantifier_lists_its_set_under_max_set_size() {
    // Under -maxSetSize 10 TLC 2026.12.01 lists the 16 functions of [1..4 -> BOOLEAN] for
    // `\E f \in ...` and raises its evaluation error (exit 75), naming the state in its message
    // with no behavior trace. The compiled tier walks the set and passes, so a cold default
    // check stops on the dispute (exit 1) rather than pass
    for (backend, code) in [("interp", 75), ("auto", 1)] {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .arg("tlc")
            .args([
                "-workers",
                "1",
                "-maxSetSize",
                "10",
                "interp/tests/specs/QuantSetCapSmall",
            ])
            .env("WARPSPEC_CPU_BACKEND", backend)
            .env("WARPSPEC_GEN", generator())
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .env("WARPSPEC_NO_GPU", "1")
            .current_dir(repo())
            .output()
            .expect("run warpspec tlc");
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(code), "{backend}: {text}");
        if code == 75 {
            assert!(
                text.contains("Error: Evaluating invariant Inv failed on an initial state.")
                    && !text.contains("State 1: <Initial predicate>"),
                "{backend}: {text}"
            );
        }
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
                "interp/tests/specs/InitUnassigned.cfg",
                "interp/tests/specs/InitUnassigned.tla",
            ])
            .env("WARPSPEC_CPU_BACKEND", backend)
            .env("WARPSPEC_GEN", generator())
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
