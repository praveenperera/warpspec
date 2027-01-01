//! Architecture guardrails, run as `cargo xtask check-arch`
//!
//! The compiler's layering is a set of typed rules checked against a checkout, so a change
//! that brings back a retired owner fails CI rather than waiting for a reviewer to notice:
//!
//! - crate edges ([`LAYERS`], [`FORBIDDEN_EDGES`], [`REQUIRED_EDGES`]), read from `cargo metadata` for
//!   each of [`MANIFESTS`]. A forbidden edge counts direct and transitive production
//!   dependencies (normal and build, on every target platform, optional or not); direct
//!   dev-dependencies from `warpspec-gen` and `warpspec-intern` to `warpspec-tlc-value` are
//!   also forbidden, while other dev-dependencies build only a crate's own tests and are not
//!   part of its dependency graph
//! - retired modules ([`RETIRED_MODULES`]): a module whose job moved to another owner, found by
//!   its file, its directory or a `mod` declaration of its name at the crate root
//! - compiled trace walking ([`BACKEND_CRATES`]): a compiled backend runs the traced
//!   successors lowered once in `warpspec-lir`. It never names a slot function
//!   ([`SLOT_FUNCTIONS`]), which is how a walker finds one to drive, or decodes `build`'s packed
//!   result ([`BUILD_DECODERS`]) itself. This is checked by symbol over the backend's non-test
//!   modules and the files they `include!`, so a thin adapter may keep its file name. A slot
//!   name counts in any string, byte string or C string literal (a trailing NUL aside) and
//!   in attributes such as `link_name`, but not in doc comments or `cfg` attributes
//! - legacy staging mechanisms ([`Legacy`]) anywhere in [`GEN_SRC`], tests included
//! - single owners ([`SINGLE_OWNERS`]): a job one module does, such as normalizing record
//!   order, settling kept states, calling the finalizers, reaching the host, or starting a
//!   compiled CPU model's search and reading its runner's answer, matched by token shape in
//!   the production code of the crates a rule reads, so a second owner fails
//! - test binaries ([`TEST_BINARIES`]): an integration test takes the binary it runs from
//!   `env!("CARGO_BIN_EXE_..")`, which Cargo builds first. A test that looks for one at run
//!   time ([`OptionalBinary`]) passes without checking anything when it finds none, or checks a
//!   stale build. Every file under `tests/` and `crates/*/tests/` is read, helpers included
//! - reachable rules ([`REACHABLE_CRATES`]): every `pub fn` of a crate that states rules for the
//!   others is reached from production code. One that only tests, proofs or other unreached
//!   functions call is a second copy of a rule production decides elsewhere, and its tests
//!   check nothing that runs. [`TEST_HELPERS`] names the few that exist for other crates' tests
//!
//! Source rules read Rust tokens and syntax trees, never raw text, so comments and doc
//! comments never match, and only the slot-name and test-binary rules read string literals. A rule whose subject is missing (a crate that was renamed,
//! a source root that is gone, a file that does not parse) is a violation, never a silent pass

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::str::FromStr;

use color_eyre::eyre::{Result, WrapErr, bail};
use proc_macro2::{Delimiter, Spacing, TokenStream, TokenTree};
use quote::ToTokens;
use serde::Deserialize;
use syn::punctuated::Punctuated;
use syn::{Attribute, Fields, ImplItem, Item, Meta, MetaList, Token, UseTree};

use crate::util;

/// The manifests whose packages make up the dependency graph: the workspace and the host
/// crate it excludes, which `warpspec check` builds against each generated model
pub const MANIFESTS: &[&str] = &["Cargo.toml", "crates/host/Cargo.toml"];

/// Production dependencies a crate must not have, directly or through other crates
#[derive(Clone, Copy, Debug)]
pub struct ForbiddenEdges {
    /// The crate the rule constrains
    pub from: &'static str,
    /// The crates it must not reach
    pub to: &'static [&'static str],
}

/// The layering below the compiler: values, then resolution, then the interpreter and LIR,
/// none of which may reach the generator or a backend
pub const FORBIDDEN_EDGES: &[ForbiddenEdges] = &[
    ForbiddenEdges {
        from: "warpspec-gen",
        to: &["warpspec-tlc-value"],
    },
    ForbiddenEdges {
        from: "warpspec-value",
        to: &[
            "warpspec-intern",
            "warpspec-tlc-value",
            "warpspec-gen",
            "warpspec-interp",
            "warpspec-lir",
            "warpspec-sema",
            "warpspec-host",
            "warpspec-cranelift",
            "warpspec-ptx",
        ],
    },
    ForbiddenEdges {
        from: "warpspec-sema",
        to: &[
            "warpspec-tlc-value",
            "warpspec-gen",
            "warpspec-interp",
            "warpspec-lir",
            "warpspec-cranelift",
            "warpspec-ptx",
        ],
    },
    ForbiddenEdges {
        from: "warpspec-interp",
        to: &[
            "warpspec-gen",
            "warpspec-lir",
            "warpspec-cranelift",
            "warpspec-ptx",
        ],
    },
    ForbiddenEdges {
        from: "warpspec-lir",
        to: &[
            "warpspec-gen",
            "warpspec-interp",
            "warpspec-cranelift",
            "warpspec-ptx",
        ],
    },
    ForbiddenEdges {
        from: "warpspec-intern",
        to: &["warpspec-gen", "warpspec-interp", "warpspec-tlc-value"],
    },
    ForbiddenEdges {
        from: "warpspec-tlc-value",
        to: &[
            "warpspec-interp",
            "warpspec-gen",
            "warpspec-lir",
            "warpspec-host",
            "warpspec-cranelift",
            "warpspec-cuda",
            "warpspec-gpu",
            "warpspec-metal",
            "warpspec-ptx",
        ],
    },
    // the finalization schedule and the other shared encodings are a leaf every engine reads
    ForbiddenEdges {
        from: "warpspec-abi",
        to: &[
            "warpspec",
            "warpspec-cachefile",
            "warpspec-cranelift",
            "warpspec-cuda",
            "warpspec-gen",
            "warpspec-gpu",
            "warpspec-host",
            "warpspec-intern",
            "warpspec-interp",
            "warpspec-lir",
            "warpspec-metal",
            "warpspec-modules",
            "warpspec-pcal",
            "warpspec-ptx",
            "warpspec-sema",
            "warpspec-store",
            "warpspec-syntax",
            "warpspec-tableau",
            "warpspec-tlc-value",
            "warpspec-trace",
            "warpspec-value",
        ],
    },
];

/// A direct normal dependency a crate must have
#[derive(Clone, Copy, Debug)]
pub struct RequiredEdge {
    /// The crate that needs the dependency
    pub from: &'static str,
    /// The crate it must depend on
    pub to: &'static str,
    /// Why, for the report
    pub why: &'static str,
}

/// Edges that keep one owner for a job
pub const REQUIRED_EDGES: &[RequiredEdge] = &[RequiredEdge {
    from: "warpspec-intern",
    to: "warpspec-value",
    why: "the arena stores warpspec-value's values and leaves TLC order, operations and \
          formatting to it, so value semantics have one owner",
}];

/// A module whose job moved to another owner
#[derive(Clone, Copy, Debug)]
pub struct RetiredModule {
    /// The crate's directory, relative to the checkout
    pub crate_dir: &'static str,
    /// The module's name at the crate root
    pub module: &'static str,
    /// Who owns the job now, for the report
    pub owner: &'static str,
}

const fn retired_gen(module: &'static str) -> RetiredModule {
    RetiredModule {
        crate_dir: "crates/gen",
        module,
        owner: "use the verified compiler pipeline instead",
    }
}

/// Modules that must stay deleted
pub const RETIRED_MODULES: &[RetiredModule] = &[
    retired_gen("act"),
    retired_gen("alias"),
    retired_gen("bundled"),
    retired_gen("catalog"),
    retired_gen("cbor"),
    retired_gen("cfg"),
    retired_gen("compile"),
    retired_gen("const_eval"),
    retired_gen("ctx"),
    retired_gen("direct_lir"),
    retired_gen("explain"),
    retired_gen("fp64"),
    retired_gen("frontend"),
    retired_gen("gpu"),
    retired_gen("layout"),
    retired_gen("level"),
    retired_gen("liveness"),
    retired_gen("locate"),
    RetiredModule {
        crate_dir: "crates/gen",
        module: "main",
        owner: "the standalone warpspec-gen CLI was retired; use the warpspec CLI and verified \
                compiler pipeline instead",
    },
    retired_gen("meta"),
    retired_gen("model"),
    retired_gen("plan"),
    retired_gen("possible"),
    retired_gen("postcondition"),
    retired_gen("rt"),
    retired_gen("shadow"),
    retired_gen("stage"),
    retired_gen("startup"),
    retired_gen("subst"),
    retired_gen("sym"),
    retired_gen("text"),
    retired_gen("ty"),
    retired_gen("univ"),
    retired_gen("view"),
    RetiredModule {
        crate_dir: "crates/gen",
        module: "emit",
        owner: "Rust emission belongs to warpspec-lir's rust_emit, the one lowering every \
                compiled backend shares",
    },
    RetiredModule {
        crate_dir: "crates/intern",
        module: "order",
        owner: "TLC value order belongs to warpspec-value",
    },
    RetiredModule {
        crate_dir: "crates/intern",
        module: "ops",
        owner: "TLC value operations belong to warpspec-value",
    },
    RetiredModule {
        crate_dir: "crates/intern",
        module: "fmt",
        owner: "TLC value formatting belongs to warpspec-value",
    },
    RetiredModule {
        crate_dir: ".",
        module: "zero_rustc",
        owner: "compiled CPU models run through src/runner, in process by the JIT or as a \
                standalone rustc runner, and settle through the host's claim search and the \
                reference machine",
    },
    RetiredModule {
        crate_dir: "crates/interp",
        module: "ir",
        owner: "the interpreter evaluates warpspec-sema's resolved HIR, the one name \
                resolution every engine shares",
    },
];

/// The compiled backends, which run what `warpspec-lir` lowers and never walk a model's
/// slots themselves
pub const BACKEND_CRATES: &[&str] = &[
    "crates/cranelift",
    "crates/cuda",
    "crates/gpu",
    "crates/metal",
    "crates/ptx",
];

/// The per-slot functions of a lowered model, which only the traced lowering in
/// `warpspec-lir` drives one by one; a backend's search runs the whole `successors`, so a
/// backend's production code never names one
pub const SLOT_FUNCTIONS: &[&str] = &["build", "cursor_done", "enabled", "fault", "pruned"];

/// The names that decode `build`'s packed `(count << 2) | outcome` result
pub const BUILD_DECODERS: &[&str] = &["COUNT_SHIFT", "OUTCOME_MASK", "PACKING", "build_raw_count"];

/// The generator's sources, scanned for [`Legacy`] mechanisms
pub const GEN_SRC: &str = "crates/gen/src";

/// Compiler pipeline stages under `crates/gen/src/pipeline/` that sit before `pipeline::lower`
/// and must not import or reference it
pub const PRE_LOWER_STAGES: &[&str] = &["analysis", "schema", "specialize"];

/// The lattices that tried to track TLC's Java heap history inside the stager. `OrderLog` is
/// the retired warpspec-value journal; warpspec-tlc-value's order module keeps a crate-private
/// one of that name, which the generator cannot name
pub const HEAP_LATTICES: &[&str] = &[
    "warpspec_tlc_value",
    "DeepFingerprint",
    "JavaSetCache",
    "RetainedSetClass",
    "CacheHistory",
    "EvalHistory",
    "HeapHistory",
    "NormHistory",
    "NormalizationHistory",
    "AssignedSet",
    "GlobalNorm",
    "LocalNorm",
    "NormStatus",
    "OrderLog",
    "OriginTree",
    "VarSetRep",
    "ViewNorm",
];

/// A mechanism of the old one-pass stager that must not come back to the generator
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Legacy {
    /// `temp::refs` and the other `temp` helpers that find temps by scanning code text
    CodeTextScan,
    /// `ExprKind::Runtime`, an expression that carries its Rust text
    RuntimeRustText,
    /// `StoredSets`, the table counterexample traces replay sets from
    StoredSets,
    /// `Feedback`, the side channel that reruns staging with what the last run learned
    FeedbackRetry,
    /// One of [`HEAP_LATTICES`]
    HeapLattice(&'static str),
    /// `thread_local!` state
    ThreadLocal,
    /// A compiled model or slot type that holds a staging context
    ContextInModel,
}

impl Legacy {
    /// What the mechanism is and what replaced it
    fn why(self) -> &'static str {
        match self {
            Legacy::CodeTextScan => {
                "temps found by scanning code text; staged code names temps through typed IR"
            }
            Legacy::RuntimeRustText => {
                "Rust text inside a staged expression; lowering owns every emitted form"
            }
            Legacy::StoredSets => {
                "a stored-set table traces replay from; traces replay through the interpreter"
            }
            Legacy::FeedbackRetry => {
                "a side channel that reruns staging; layout is a fixpoint computed once"
            }
            Legacy::HeapLattice(_) => {
                "TLC's Java heap history tracked in the compiler; identity-sensitive checks \
                 decline to the interpreter"
            }
            Legacy::ThreadLocal => "ambient state; pass its owner explicitly",
            Legacy::ContextInModel => {
                "a staging context inside a compiled model; lowering reads typed IR only"
            }
        }
    }
}

/// The binaries of this checkout that integration tests run
pub const TEST_BINARIES: &[&str] = &["warpspec", "warpspec-host"];

/// A way an integration test goes on without the binary it is meant to run
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OptionalBinary {
    /// `CARGO_BIN_EXE_*` read by anything but `env!`
    RuntimeVariable,
    /// One of [`TEST_BINARIES`] looked up in a `release` or `debug` build directory
    BuildDirectory,
    /// A helper that names one of [`TEST_BINARIES`] and returns an `Option`
    OptionalHelper,
    /// A test that returns when one of [`TEST_BINARIES`] is missing
    SkippedTest,
}

impl OptionalBinary {
    /// What the lookup is and what replaces it
    fn why(self) -> &'static str {
        match self {
            OptionalBinary::RuntimeVariable => {
                "reads the binary's path at run time, where it can be unset; name it with \
                 `env!(\"CARGO_BIN_EXE_..\")` in a test of the package that builds it"
            }
            OptionalBinary::BuildDirectory => {
                "looks for the binary in a build directory, which can hold none or a stale \
                 one; name it with `env!(\"CARGO_BIN_EXE_..\")` in a test of the package that \
                 builds it"
            }
            OptionalBinary::OptionalHelper => {
                "returns the binary as an `Option`, so a caller can skip its checks; return \
                 the path `env!(\"CARGO_BIN_EXE_..\")` names"
            }
            OptionalBinary::SkippedTest => {
                "returns early without the binary, so the test passes having checked nothing; \
                 run the path `env!(\"CARGO_BIN_EXE_..\")` names and fail if it does not start"
            }
        }
    }
}

/// Which sources a [`SingleOwner`] rule reads
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scope {
    /// The CLI's `src` and every `crates/*/src`
    Workspace,
    /// One crate's `src`, by the crate's directory relative to the checkout (`.` for the CLI)
    Crate(&'static str),
}

/// A token shape a [`SingleOwner`] rule looks for in production code
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pattern {
    /// A decision type definition, excluding imports and variant uses
    Enum(&'static str),
    /// A function or method definition, excluding calls
    Function(&'static str),
    /// The identifier, as code rather than a literal or comment
    Ident(&'static str),
    /// `a::b`, including `a::{.., b, ..}` in a use tree
    Path(&'static str, &'static str),
    /// `a::` followed by any name
    PathFrom(&'static str),
    /// A read of field `field` on `base` (`base.field`), unless only one of the `presence`
    /// methods is called on it, which asks whether it is there without reading it
    Field {
        /// The value the field is read from, by its last name
        base: &'static str,
        /// The field
        field: &'static str,
        /// Methods that only test presence
        presence: &'static [&'static str],
    },
    /// A call of one of `methods` on `receiver` (`receiver.method(`)
    Method {
        /// The receiver, by its last name
        receiver: &'static str,
        /// The methods
        methods: &'static [&'static str],
    },
    /// A collection length installed as the global distinct count
    DistinctFromLength,
    /// A call of the macro `name!`
    Macro(&'static str),
}

/// A job exactly one module does, so a second owner cannot drift from it: no production
/// file in `scope` but the `owners` may match any of `patterns`
#[derive(Clone, Copy, Debug)]
pub struct SingleOwner {
    /// The job, for the report
    pub job: &'static str,
    /// The sources the rule reads
    pub scope: Scope,
    /// The files that own the job, relative to the checkout
    pub owners: &'static [&'static str],
    /// What doing the job looks like
    pub patterns: &'static [Pattern],
    /// Why the owner alone does it
    pub why: &'static str,
}

/// The jobs one module owns
pub const SINGLE_OWNERS: &[SingleOwner] = &[
    SingleOwner {
        job: "completion",
        scope: Scope::Crate("xtask"),
        owners: &["xtask/src/completion.rs"],
        patterns: &[
            Pattern::Enum("Completion"),
            Pattern::Enum("Cause"),
            Pattern::Function("coverage"),
            Pattern::Function("compare_completion"),
        ],
        why: "compare forced search receipts through bench::cli::completion",
    },
    SingleOwner {
        job: "ordered-event",
        scope: Scope::Workspace,
        owners: &["crates/abi/src/trace_recovery.rs"],
        patterns: &[
            Pattern::Path("TracedBuild", "from_wire"),
            Pattern::Function("of_event"),
            Pattern::Function("decode_ordered_event"),
        ],
        why: "decode ordered builds through BuildOutcome::of_event",
    },
    SingleOwner {
        job: "record-order",
        scope: Scope::Workspace,
        owners: &["crates/tlc-value/src/order.rs"],
        patterns: &[
            Pattern::Path("Order", "Written"),
            Pattern::Ident("NormFlag"),
            Pattern::Ident("mark_normalized"),
        ],
        why: "TLC's mutable normalization flag and the order a list was built in belong to \
              warpspec-tlc-value's order module; everything else asks it through its methods",
    },
    SingleOwner {
        job: "state-settle",
        scope: Scope::Workspace,
        owners: &[
            "crates/interp/src/fingerprint.rs",
            "crates/tlc-value/src/order.rs",
        ],
        patterns: &[
            Pattern::Path("order", "settle"),
            Pattern::Path("order", "settle_listed"),
        ],
        why: "the interpreter's fingerprint module alone settles the states TLC keeps, as \
              TLCStateMut.fingerPrint does; the order module defines settling",
    },
    SingleOwner {
        job: "view-keys",
        scope: Scope::Crate("crates/interp"),
        owners: &["crates/interp/src/fingerprint.rs"],
        patterns: &[Pattern::Field {
            base: "plan",
            field: "view",
            presence: &["is_some", "is_none"],
        }],
        why: "the fingerprint module alone evaluates the VIEW for a state's key; elsewhere \
              only whether there is a VIEW may be asked",
    },
    SingleOwner {
        job: "finalizer-call",
        scope: Scope::Crate("crates/interp"),
        owners: &[
            "crates/interp/src/eval/call.rs",
            "crates/interp/src/eval/node.rs",
            "crates/interp/src/eval/startup.rs",
            "crates/interp/src/finalize.rs",
        ],
        patterns: &[Pattern::Ident("call_global")],
        why: "the evaluator calls definitions, and the finalizer alone calls the ALIAS and \
              POSTCONDITION definitions, when and where TLC's executor does",
    },
    SingleOwner {
        job: "finalizer-names",
        scope: Scope::Crate("crates/interp"),
        owners: &["crates/interp/src/finalize.rs"],
        patterns: &[
            Pattern::Field {
                base: "plan",
                field: "alias",
                presence: &["is_some", "is_none"],
            },
            Pattern::Field {
                base: "plan",
                field: "postconditions",
                presence: &["is_empty"],
            },
        ],
        why: "the finalizer alone resolves the cfg's ALIAS and POSTCONDITION names, lazily as \
              TLC does; elsewhere only whether the cfg names any may be asked",
    },
    SingleOwner {
        job: "print-order",
        scope: Scope::Crate("."),
        owners: &["src/report/transcript.rs"],
        patterns: &[Pattern::Method {
            receiver: "prints",
            methods: &[
                "append",
                "drain",
                "extend",
                "insert",
                "retain",
                "splice",
                "split_off",
                "truncate",
            ],
        }],
        why: "the transcript places every print by its phase and TLC's output events; the CLI never \
              splices print lists to reorder them",
    },
    SingleOwner {
        job: "active-level",
        scope: Scope::Crate("crates/interp"),
        owners: &["crates/interp/src/eval/levels.rs"],
        patterns: &[
            Pattern::Method {
                receiver: "level",
                methods: &["set", "replace", "take", "update"],
            },
            Pattern::Method {
                receiver: "next_level",
                methods: &["set", "replace", "take", "update"],
            },
            Pattern::Method {
                receiver: "levels",
                methods: &["set", "replace", "take", "update"],
            },
        ],
        why: "evaluator scopes restore both levels together on every exit",
    },
    SingleOwner {
        job: "global-distinct",
        scope: Scope::Crate("crates/interp"),
        owners: &[],
        patterns: &[Pattern::DistinctFromLength],
        why: "a replay retains only local nodes; global totals come from admissions or a checked claim",
    },
    SingleOwner {
        job: "host-access",
        scope: Scope::Crate("crates/interp"),
        owners: &[
            "crates/interp/src/host.rs",
            "crates/interp/src/load/modules.rs",
            "crates/interp/src/diag.rs",
        ],
        patterns: &[
            Pattern::Path("std", "env"),
            Pattern::Path("std", "fs"),
            Pattern::Path("std", "net"),
            Pattern::Path("std", "process"),
            Pattern::PathFrom("fs"),
            Pattern::Path("env", "args"),
            Pattern::Path("env", "current_dir"),
            Pattern::Path("env", "remove_var"),
            Pattern::Path("env", "set_var"),
            Pattern::Path("env", "var"),
            Pattern::Path("env", "var_os"),
            Pattern::Path("env", "vars"),
            Pattern::Path("File", "create"),
            Pattern::Path("File", "open"),
            Pattern::Ident("OpenOptions"),
            Pattern::Path("Command", "new"),
            Pattern::Path("io", "stderr"),
            Pattern::Path("io", "stdin"),
            Pattern::Path("io", "stdout"),
            Pattern::Macro("dbg"),
            Pattern::Macro("eprint"),
            Pattern::Macro("eprintln"),
            Pattern::Macro("print"),
            Pattern::Macro("println"),
        ],
        why: "every read or change of the host goes through the host adapter, which only a \
              live authority reaches, so a machine with no host cannot reach one; load/modules.rs \
              reads the spec and cfg before any evaluation, and diag.rs writes the dump its \
              caller asks for",
    },
    SingleOwner {
        job: "cpu-claim-search",
        scope: Scope::Crate("."),
        owners: &["src/runner/native.rs"],
        patterns: &[
            Pattern::Ident("claim_alone"),
            Pattern::Ident("install_with"),
        ],
        why: "the host's claim search is the one search a compiled CPU model runs, and the \
              native runner alone starts it; the CLI never searches a model itself",
    },
    SingleOwner {
        job: "cpu-successors",
        scope: Scope::Crate("."),
        owners: &["src/runner/jit.rs"],
        patterns: &[
            Pattern::Ident("successors"),
            Pattern::Ident("successors_batch"),
            Pattern::Method {
                receiver: "traced",
                methods: &["walk"],
            },
        ],
        why: "the JIT's model table alone hands a compiled model's successors and ordered \
              walk to the host's search; a CLI loop over successors would be a second search",
    },
    SingleOwner {
        job: "runner-result",
        scope: Scope::Crate("."),
        owners: &["src/runner.rs"],
        patterns: &[
            Pattern::Path("ExitClaim", "decode"),
            Pattern::Path("HostExit", "admit"),
            Pattern::Ident("EXIT_REQUEST_ENV"),
            Pattern::Ident("split_whitespace"),
            Pattern::Path("str", "parse"),
        ],
        why: "a runner answers only with the claim envelope the runner module decodes against \
              its request; the CLI never reads a runner's output as numbers or text",
    },
    SingleOwner {
        job: "cpu-slot-walk",
        scope: Scope::Crate("."),
        owners: &[],
        patterns: &[
            Pattern::Ident("cursor_done"),
            Pattern::Ident("COUNT_SHIFT"),
            Pattern::Ident("OUTCOME_MASK"),
            Pattern::Ident("PACKING"),
            Pattern::Ident("build_raw_count"),
        ],
        why: "the CPU runners consume the ordered trace walk warpspec-lir lowers once; the CLI \
              never drives a model's slots or decodes build's packed result",
    },
];

/// The crates whose every `pub fn` production code must reach, by directory
///
/// The compiler reports an unused private function but not an unused public one
pub const REACHABLE_CRATES: &[&str] = &["crates/abi", "crates/tlc-value"];

/// A `pub fn` of a crate in [`REACHABLE_CRATES`] kept only for another crate's tests or proofs
pub struct TestHelper {
    /// The function as the rule names it, `name` or `Type::name`
    pub function: &'static str,
    /// A test or proof that uses it. The entry fails once this file stops naming the function,
    /// production reaches the function, or the function is gone
    pub used_by: &'static str,
}

/// The reference decoder of a packed `build` result, which backend tests and proofs compare
/// generated code with, a predicate a host test applies to reported records, and the small caps
/// and readings of the memory gate, which the interpreter's tests check its graph charges by
pub const TEST_HELPERS: &[TestHelper] = &[
    TestHelper {
        function: "decode_build",
        used_by: "crates/ptx/src/tests/trace_sim.rs",
    },
    TestHelper {
        function: "DecodedBuild::stops_search",
        used_by: "crates/ptx/src/tests/trace_sim.rs",
    },
    TestHelper {
        function: "DecodedBuild::overflow_site",
        used_by: "crates/ptx/src/tests/trace_sim.rs",
    },
    TestHelper {
        function: "saturating_copies_add",
        used_by: "crates/ptx/src/tests/trace_sim.rs",
    },
    TestHelper {
        function: "build_is_fork_overflow",
        used_by: "crates/lir/tests/build_api.rs",
    },
    TestHelper {
        function: "PropertyStatus::placed_failure",
        used_by: "crates/host/src/generated.rs",
    },
    TestHelper {
        function: "Gate::with_byte_cap",
        used_by: "crates/interp/src/live/graph.rs",
    },
    TestHelper {
        function: "Gate::readings",
        used_by: "crates/interp/src/live/graph.rs",
    },
    TestHelper {
        function: "Gate::tracked_bytes",
        used_by: "crates/interp/src/live/graph.rs",
    },
];

/// Which rule a violation breaks, with the rule's subject
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RuleKind {
    /// A catch-all arm could silently accept a new decision variant
    WildcardDecision,
    /// A workspace package has no dependency policy
    UnclassifiedLayer,
    /// A direct normal or build dependency is absent from the layer policy
    UnlistedDependency,
    /// `from` reaches `to` through forbidden dependencies (production edges, plus direct
    /// dev-dependencies from `warpspec-gen` and `warpspec-intern` to `warpspec-tlc-value`)
    ForbiddenDependency {
        /// The constrained crate
        from: &'static str,
        /// The crate it must not reach
        to: &'static str,
    },
    /// `from` has no direct normal dependency on `to`
    MissingDependency {
        /// The crate that needs the edge
        from: &'static str,
        /// The crate it must depend on
        to: &'static str,
    },
    /// A crate a rule names is in none of [`MANIFESTS`]
    UnknownCrate {
        /// The crate's package name
        name: &'static str,
    },
    /// A retired module is back
    RetiredModule {
        /// Its crate's directory
        crate_dir: &'static str,
        /// Its name
        module: &'static str,
    },
    /// A compiled backend names one of [`SLOT_FUNCTIONS`] in production code
    BackendSlotWalk {
        /// The slot function
        slot: &'static str,
    },
    /// A compiled backend decodes `build`'s packed result with one of [`BUILD_DECODERS`]
    BackendBuildDecode {
        /// The decoder
        symbol: &'static str,
    },
    /// A legacy staging mechanism in [`GEN_SRC`]
    LegacyMechanism(Legacy),
    /// An earlier compiler pipeline stage imports or references a later stage
    PipelineStageInversion {
        /// The earlier stage
        stage: &'static str,
        /// The later stage it must not reach
        target: &'static str,
    },
    /// A file other than the owners of a [`SingleOwner`] job does it
    SingleOwner {
        /// The job
        job: &'static str,
    },
    /// An entry of [`TEST_HELPERS`] excuses a function that needs no excuse or has none
    StaleTestHelper {
        /// The entry's function
        function: &'static str,
    },
    /// Production code reaches no use of a `pub fn` in one of [`REACHABLE_CRATES`]
    UnreachedFunction {
        /// The function's crate directory
        crate_dir: &'static str,
    },
    /// An integration test can pass without the binary it is meant to run
    OptionalTestBinary(OptionalBinary),
    /// A source root or module file a rule reads is missing or unreadable
    MissingSource,
    /// A source file a rule reads does not parse as Rust
    UnparsableSource,
}

impl RuleKind {
    /// A short stable name for the report
    pub fn slug(&self) -> &'static str {
        match self {
            RuleKind::WildcardDecision => "wildcard-decision",
            RuleKind::UnclassifiedLayer => "unclassified-layer",
            RuleKind::UnlistedDependency => "unlisted-dependency",
            RuleKind::ForbiddenDependency { .. } => "forbidden-dependency",
            RuleKind::MissingDependency { .. } => "missing-dependency",
            RuleKind::UnknownCrate { .. } => "unknown-crate",
            RuleKind::RetiredModule { .. } => "retired-module",
            RuleKind::BackendSlotWalk { .. } => "backend-slot-walk",
            RuleKind::BackendBuildDecode { .. } => "backend-build-decode",
            RuleKind::LegacyMechanism(_) => "legacy-mechanism",
            RuleKind::PipelineStageInversion { .. } => "pipeline-stage-inversion",
            RuleKind::SingleOwner { .. } => "single-owner",
            RuleKind::StaleTestHelper { .. } => "stale-test-helper",
            RuleKind::UnreachedFunction { .. } => "unreached-function",
            RuleKind::OptionalTestBinary(_) => "optional-test-binary",
            RuleKind::MissingSource => "missing-source",
            RuleKind::UnparsableSource => "unparsable-source",
        }
    }
}

/// Where a violation is
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Location {
    /// A crate, by package name
    Crate(String),
    /// A file or directory, relative to the checkout
    Path(PathBuf),
}

impl fmt::Display for Location {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Location::Crate(name) => write!(f, "crate {name}"),
            Location::Path(path) => write!(f, "{}", path.display()),
        }
    }
}

/// One broken rule at one place
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArchViolation {
    /// The rule
    pub rule: RuleKind,
    /// Where it is broken
    pub at: Location,
    /// The deduplicated 1-based lines of occurrences in a file, in order; empty for a crate or a path
    pub lines: Vec<usize>,
    /// What is wrong and what owns the job instead
    pub reason: String,
}

impl fmt::Display for ArchViolation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}] {}", self.rule.slug(), self.at)?;
        if let Some(first) = self.lines.first() {
            write!(f, ":{first}")?;
            if self.lines.len() > 1 {
                write!(f, " (+{} more)", self.lines.len() - 1)?;
            }
        }
        write!(f, ": {}", self.reason)
    }
}

/// Every violation found in a checkout, sorted by rule and place
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ArchReport {
    violations: Vec<ArchViolation>,
}

impl ArchReport {
    /// Whether the checkout breaks no rule
    pub fn is_clean(&self) -> bool {
        self.violations.is_empty()
    }

    /// The violations
    pub fn violations(&self) -> &[ArchViolation] {
        &self.violations
    }

    /// The distinct rules broken
    pub fn kinds(&self) -> BTreeSet<RuleKind> {
        self.violations.iter().map(|v| v.rule).collect()
    }
}

impl fmt::Display for ArchReport {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_clean() {
            return writeln!(f, "check-arch: no violations");
        }
        writeln!(f, "check-arch: {} violation(s)", self.violations.len())?;
        for v in &self.violations {
            writeln!(f, "  {v}")?;
        }
        Ok(())
    }
}

/// Violations as they are found, one entry per rule and place, each occurrence with its
/// own reason
#[derive(Default)]
struct Found(BTreeMap<(RuleKind, Location), Vec<Hit>>);

/// One occurrence: its line in a file, if any, and why it breaks the rule
type Hit = (Option<usize>, String);

impl Found {
    fn add(&mut self, rule: RuleKind, at: Location, line: Option<usize>, reason: String) {
        self.0.entry((rule, at)).or_default().push((line, reason));
    }

    fn at_path(&mut self, rule: RuleKind, path: &Path, line: Option<usize>, reason: String) {
        self.add(rule, Location::Path(path.to_path_buf()), line, reason)
    }

    fn into_report(self) -> ArchReport {
        let violations = self
            .0
            .into_iter()
            .map(|((rule, at), mut hits)| {
                // the reason shown is the first line's, which the report prints beside it
                hits.sort_by_key(|(line, _)| *line);
                let reason = match at {
                    Location::Crate(_) => hits
                        .iter()
                        .map(|(_, reason)| reason.as_str())
                        .collect::<Vec<_>>()
                        .join("\n    "),
                    Location::Path(_) => hits[0].1.clone(),
                };
                let mut lines: Vec<usize> = hits.iter().filter_map(|(line, _)| *line).collect();
                lines.dedup();
                ArchViolation {
                    rule,
                    at,
                    lines,
                    reason,
                }
            })
            .collect();
        ArchReport { violations }
    }
}

/// How one crate depends on another, from `cargo metadata`'s `kind`
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DepKind {
    /// `[dependencies]`
    Normal,
    /// `[build-dependencies]`
    Build,
    /// `[dev-dependencies]`
    Dev,
}

impl DepKind {
    /// Whether the edge is part of the crate's own build, which a dev-dependency is not
    pub fn is_production(self) -> bool {
        !matches!(self, DepKind::Dev)
    }
}

/// The dependency edges of each package in a checkout's manifests, by package name
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WorkspaceDeps {
    crates: BTreeMap<String, BTreeSet<(String, DepKind)>>,
}

#[derive(Deserialize)]
struct RawMetadata {
    packages: Vec<RawPackage>,
}

#[derive(Deserialize)]
struct RawPackage {
    name: String,
    dependencies: Vec<RawDependency>,
}

#[derive(Deserialize)]
struct RawDependency {
    name: String,
    kind: Option<RawKind>,
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum RawKind {
    Dev,
    Build,
}

impl WorkspaceDeps {
    /// Adds a package with no edges, keeping any it has
    pub fn add_crate(&mut self, name: &str) -> &mut Self {
        self.crates.entry(name.to_owned()).or_default();
        self
    }

    /// Adds an edge, and `from` as a package if it is not one yet
    pub fn add_edge(&mut self, from: &str, to: &str, kind: DepKind) -> &mut Self {
        self.crates
            .entry(from.to_owned())
            .or_default()
            .insert((to.to_owned(), kind));
        self
    }

    /// Removes every edge from `from` to `to`
    pub fn remove_edge(&mut self, from: &str, to: &str) -> &mut Self {
        if let Some(edges) = self.crates.get_mut(from) {
            edges.retain(|(t, _)| t != to);
        }
        self
    }

    /// Removes a package and its edges, leaving edges to it from other packages
    pub fn remove_crate(&mut self, name: &str) -> &mut Self {
        self.crates.remove(name);
        self
    }

    /// The packages and edges of `cargo metadata --format-version 1` output
    pub fn from_metadata(json: &str) -> Result<Self> {
        let raw: RawMetadata =
            serde_json::from_str(json).wrap_err("parsing cargo metadata output")?;
        let mut deps = Self::default();
        for package in raw.packages {
            deps.add_crate(&package.name);
            for dep in package.dependencies {
                let kind = match dep.kind {
                    None => DepKind::Normal,
                    Some(RawKind::Build) => DepKind::Build,
                    Some(RawKind::Dev) => DepKind::Dev,
                };
                deps.add_edge(&package.name, &dep.name, kind);
            }
        }
        Ok(deps)
    }

    /// Adds `other`'s packages and edges
    pub fn merge(&mut self, other: Self) {
        for (name, edges) in other.crates {
            self.crates.entry(name).or_default().extend(edges);
        }
    }

    /// Runs `cargo metadata --no-deps` on each of [`MANIFESTS`] under `root`
    pub fn load(root: &Path) -> Result<Self> {
        let mut deps = Self::default();
        for manifest in MANIFESTS {
            let path = root.join(manifest);
            let mut cmd = util::cargo();
            cmd.args(["metadata", "--no-deps", "--format-version", "1"])
                .arg("--manifest-path")
                .arg(&path);
            let out = util::capture_now(&mut cmd)?;
            if !out.status.success() {
                bail!(
                    "cargo metadata on {} failed ({}): {}",
                    path.display(),
                    out.status,
                    out.stderr.trim()
                );
            }
            deps.merge(
                Self::from_metadata(&out.stdout)
                    .wrap_err_with(|| format!("reading the metadata of {}", path.display()))?,
            );
        }
        Ok(deps)
    }

    /// Whether `name` is a package
    pub fn contains(&self, name: &str) -> bool {
        self.crates.contains_key(name)
    }

    /// Whether `from` depends on `to` directly with `kind`
    pub fn has_edge(&self, from: &str, to: &str, kind: DepKind) -> bool {
        self.crates
            .get(from)
            .is_some_and(|edges| edges.contains(&(to.to_owned(), kind)))
    }

    /// Whether `from` depends on `to` directly in its own build
    pub fn has_production_edge(&self, from: &str, to: &str) -> bool {
        self.crates
            .get(from)
            .is_some_and(|edges| edges.iter().any(|(t, k)| t == to && k.is_production()))
    }

    /// The shortest chain of production edges from `from` to `to`, both ends included
    pub fn production_path(&self, from: &str, to: &str) -> Option<Vec<String>> {
        let mut parent: BTreeMap<&str, &str> = BTreeMap::new();
        let mut queue = VecDeque::from([from]);
        let mut seen = BTreeSet::from([from]);
        while let Some(at) = queue.pop_front() {
            let Some(edges) = self.crates.get(at) else {
                continue;
            };
            for (next, kind) in edges {
                if !kind.is_production() || !seen.insert(next.as_str()) {
                    continue;
                }
                parent.insert(next, at);
                if next == to {
                    let mut path = vec![to.to_owned()];
                    let mut cur = to;
                    while let Some(&p) = parent.get(cur) {
                        path.push(p.to_owned());
                        cur = p;
                    }
                    path.reverse();
                    return Some(path);
                }
                queue.push_back(next);
            }
        }
        None
    }
}

/// Checks the checkout at `root`, whose dependency graph is `deps`, against every rule
pub fn check_workspace(root: &Path, deps: &WorkspaceDeps) -> ArchReport {
    let mut found = Found::default();
    navigation(root, &mut found);
    check_sources(root, deps, found)
}

fn check_sources(root: &Path, deps: &WorkspaceDeps, mut found: Found) -> ArchReport {
    check_layers(deps, &mut found);
    check_edges(deps, &mut found);
    check_retired(root, &mut found);
    check_backends(root, &mut found);
    check_gen(root, &mut found);
    check_single_owners(root, &mut found);
    check_reachable(root, &mut found);
    check_test_binaries(root, &mut found);
    found.into_report()
}

pub fn run(root: &Path) -> Result<ExitCode> {
    let mut paths = Found::default();
    navigation(root, &mut paths);
    if !paths.0.is_empty() {
        eprint!("{}", paths.into_report());
        return Ok(ExitCode::FAILURE);
    }
    let deps = WorkspaceDeps::load(root)?;
    let report = check_sources(root, &deps, paths);
    if report.is_clean() {
        print!("{report}");
        return Ok(ExitCode::SUCCESS);
    }
    eprint!("{report}");
    Ok(ExitCode::FAILURE)
}

struct Layer {
    name: &'static str,
    normal: &'static [&'static str],
    build: &'static [&'static str],
}

// list direct edges only, including target-specific and optional dependencies
const LAYERS: &[Layer] = &[
    Layer {
        name: "warpspec",
        normal: &[
            "warpspec-abi",
            "warpspec-cachefile",
            "warpspec-cranelift",
            "warpspec-cuda",
            "warpspec-gen",
            "warpspec-gpu",
            "warpspec-host",
            "warpspec-intern",
            "warpspec-interp",
            "warpspec-lir",
            "warpspec-metal",
            "warpspec-modules",
            "warpspec-pcal",
            "warpspec-store",
            "warpspec-syntax",
            "warpspec-tableau",
            "warpspec-trace",
            "warpspec-value",
        ],
        build: &[],
    },
    Layer {
        name: "warpspec-abi",
        normal: &[],
        build: &[],
    },
    Layer {
        name: "warpspec-cachefile",
        normal: &[],
        build: &[],
    },
    Layer {
        name: "warpspec-cranelift",
        normal: &["warpspec-abi", "warpspec-intern", "warpspec-lir"],
        build: &[],
    },
    Layer {
        name: "warpspec-cuda",
        normal: &[
            "warpspec-cachefile",
            "warpspec-gpu",
            "warpspec-lir",
            "warpspec-ptx",
            "warpspec-store",
            "warpspec-trace",
        ],
        build: &[],
    },
    Layer {
        name: "warpspec-gen",
        normal: &[
            "warpspec-abi",
            "warpspec-intern",
            "warpspec-lir",
            "warpspec-sema",
            "warpspec-trace",
            "warpspec-value",
        ],
        build: &[],
    },
    Layer {
        name: "warpspec-gpu",
        normal: &[
            "warpspec-abi",
            "warpspec-lir",
            "warpspec-store",
            "warpspec-trace",
        ],
        build: &[],
    },
    Layer {
        name: "warpspec-host",
        normal: &[
            "warpspec-abi",
            "warpspec-intern",
            "warpspec-store",
            "warpspec-tableau",
            "warpspec-trace",
        ],
        build: &[],
    },
    Layer {
        name: "warpspec-intern",
        normal: &["warpspec-value"],
        build: &[],
    },
    Layer {
        name: "warpspec-interp",
        normal: &[
            "warpspec-abi",
            "warpspec-modules",
            "warpspec-sema",
            "warpspec-syntax",
            "warpspec-tableau",
            "warpspec-tlc-value",
            "warpspec-value",
        ],
        build: &[],
    },
    Layer {
        name: "warpspec-lir",
        normal: &["warpspec-abi", "warpspec-trace"],
        build: &[],
    },
    Layer {
        name: "warpspec-metal",
        normal: &[
            "warpspec-abi",
            "warpspec-cachefile",
            "warpspec-gpu",
            "warpspec-lir",
            "warpspec-store",
            "warpspec-trace",
        ],
        build: &[],
    },
    Layer {
        name: "warpspec-modules",
        normal: &["warpspec-syntax"],
        build: &[],
    },
    Layer {
        name: "warpspec-pcal",
        normal: &[],
        build: &[],
    },
    Layer {
        name: "warpspec-ptx",
        normal: &["warpspec-abi", "warpspec-lir"],
        build: &[],
    },
    Layer {
        name: "warpspec-sema",
        normal: &[
            "warpspec-abi",
            "warpspec-modules",
            "warpspec-syntax",
            "warpspec-value",
        ],
        build: &[],
    },
    Layer {
        name: "warpspec-store",
        normal: &[],
        build: &[],
    },
    Layer {
        name: "warpspec-syntax",
        normal: &[],
        build: &[],
    },
    Layer {
        name: "warpspec-tableau",
        normal: &["warpspec-sema"],
        build: &[],
    },
    Layer {
        name: "warpspec-tlc-value",
        normal: &["warpspec-modules", "warpspec-sema", "warpspec-value"],
        build: &[],
    },
    Layer {
        name: "warpspec-trace",
        normal: &["warpspec-abi"],
        build: &[],
    },
    Layer {
        name: "warpspec-value",
        normal: &[],
        build: &[],
    },
];

fn check_layers(deps: &WorkspaceDeps, found: &mut Found) {
    for (from, edges) in &deps.crates {
        let Some(layer) = LAYERS.iter().find(|layer| layer.name == from) else {
            found.add(
                RuleKind::UnclassifiedLayer,
                Location::Crate(from.clone()),
                None,
                format!("{from} has no workspace layer in LAYERS"),
            );
            continue;
        };
        for (to, kind) in edges {
            let (label, allowed) = match kind {
                DepKind::Normal => ("normal", layer.normal),
                DepKind::Build => ("build", layer.build),
                DepKind::Dev => continue,
            };
            if deps.contains(to) && !allowed.contains(&to.as_str()) {
                found.add(
                    RuleKind::UnlistedDependency,
                    Location::Crate(from.clone()),
                    None,
                    format!("{from} has an unlisted {label} workspace dependency on {to}"),
                );
            }
        }
    }
}

fn check_edges(deps: &WorkspaceDeps, found: &mut Found) {
    for from in ["warpspec-gen", "warpspec-intern"] {
        let to = "warpspec-tlc-value";
        if deps.has_edge(from, to, DepKind::Dev) {
            found.add(
                RuleKind::ForbiddenDependency { from, to },
                Location::Crate(from.into()),
                None,
                "tests must use canonical values".into(),
            );
        }
    }
    let named: BTreeSet<&'static str> = FORBIDDEN_EDGES
        .iter()
        .flat_map(|r| std::iter::once(r.from).chain(r.to.iter().copied()))
        .chain(REQUIRED_EDGES.iter().flat_map(|r| [r.from, r.to]))
        .collect();
    for name in named {
        if !deps.contains(name) {
            found.add(
                RuleKind::UnknownCrate { name },
                Location::Crate(name.to_owned()),
                None,
                format!(
                    "no package of this name in {}; an architecture rule names it, so update \
                     the rules in xtask/src/arch.rs if it was renamed or removed",
                    MANIFESTS.join(" or ")
                ),
            );
        }
    }
    for rule in FORBIDDEN_EDGES {
        for &to in rule.to {
            if let Some(path) = deps.production_path(rule.from, to) {
                found.add(
                    RuleKind::ForbiddenDependency {
                        from: rule.from,
                        to,
                    },
                    Location::Crate(rule.from.to_owned()),
                    None,
                    format!(
                        "depends on {to} through {}; {} sits below {to}, so move the shared \
                         code down a layer instead",
                        path.join(" -> "),
                        rule.from
                    ),
                );
            }
        }
    }
    for rule in REQUIRED_EDGES {
        // a build-dependency serves only the build script, never the crate's own code
        if deps.contains(rule.from) && !deps.has_edge(rule.from, rule.to, DepKind::Normal) {
            found.add(
                RuleKind::MissingDependency {
                    from: rule.from,
                    to: rule.to,
                },
                Location::Crate(rule.from.to_owned()),
                None,
                format!("has no normal dependency on {}: {}", rule.to, rule.why),
            );
        }
    }
}

/// The crate root files under `src` that exist
fn crate_roots(src: &Path) -> Vec<PathBuf> {
    ["lib.rs", "main.rs"]
        .iter()
        .map(|f| src.join(f))
        .filter(|p| p.is_file())
        .collect()
}

fn rel(root: &Path, path: &Path) -> PathBuf {
    path.strip_prefix(root).unwrap_or(path).to_path_buf()
}

/// A parsed file, or the violation that stops a rule from reading it
fn parse(root: &Path, path: &Path, found: &mut Found) -> Option<(String, syn::File)> {
    let text = match fs::read_to_string(path) {
        Ok(text) => text,
        Err(e) => {
            found.at_path(
                RuleKind::MissingSource,
                &rel(root, path),
                None,
                format!("cannot read it: {e}"),
            );
            return None;
        }
    };
    match syn::parse_file(&text) {
        Ok(file) => Some((text, file)),
        Err(e) => {
            found.at_path(
                RuleKind::UnparsableSource,
                &rel(root, path),
                Some(e.span().start().line),
                format!("does not parse, so no architecture rule can read it: {e}"),
            );
            None
        }
    }
}

fn check_retired(root: &Path, found: &mut Found) {
    for retired in RETIRED_MODULES {
        let rule = RuleKind::RetiredModule {
            crate_dir: retired.crate_dir,
            module: retired.module,
        };
        let src = root.join(retired.crate_dir).join("src");
        for candidate in [
            src.join(format!("{}.rs", retired.module)),
            src.join(retired.module),
        ] {
            if candidate.exists() {
                found.at_path(
                    rule,
                    &rel(root, &candidate),
                    None,
                    format!(
                        "the {} module is retired: {}",
                        retired.module, retired.owner
                    ),
                );
            }
        }
        let roots = crate_roots(&src);
        if roots.is_empty() {
            found.at_path(
                RuleKind::MissingSource,
                &rel(root, &src),
                None,
                format!(
                    "has no lib.rs or main.rs, so the retired {} module rule reads nothing; \
                     update RETIRED_MODULES in xtask/src/arch.rs if the crate moved",
                    retired.module
                ),
            );
        }
        for crate_root in roots {
            let Some((_, file)) = parse(root, &crate_root, found) else {
                continue;
            };
            for item in &file.items {
                if let Item::Mod(m) = item
                    && m.ident == retired.module
                {
                    found.at_path(
                        rule,
                        &rel(root, &crate_root),
                        Some(m.ident.span().start().line),
                        format!(
                            "declares the retired {} module: {}",
                            retired.module, retired.owner
                        ),
                    );
                }
            }
        }
    }
}

/// The `cfg` flags whose items a walk leaves out as no part of production
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Omit {
    /// Items built only for tests
    Tests,
    /// Items built only for tests or Kani proofs
    TestsAndProofs,
}

impl Omit {
    fn flag(self, path: &syn::Path) -> bool {
        path.is_ident("test") || self == Omit::TestsAndProofs && path.is_ident("kani")
    }

    /// Whether a `#[cfg(..)]` among `attrs` compiles the item only under an omitted flag
    fn omits(self, attrs: &[Attribute]) -> bool {
        attrs
            .iter()
            .any(|a| a.path().is_ident("cfg") && a.parse_args::<Meta>().is_ok_and(|m| self.cfg(&m)))
    }

    fn cfg(self, meta: &Meta) -> bool {
        let nested = |l: &MetaList| {
            l.parse_args_with(Punctuated::<Meta, Token![,]>::parse_terminated)
                .ok()
        };
        match meta {
            Meta::Path(p) => self.flag(p),
            Meta::List(l) if l.path.is_ident("all") => {
                nested(l).is_some_and(|xs| xs.iter().any(|x| self.cfg(x)))
            }
            Meta::List(l) if l.path.is_ident("any") => {
                nested(l).is_some_and(|xs| !xs.is_empty() && xs.iter().all(|x| self.cfg(x)))
            }
            _ => false,
        }
    }
}

/// The file a `mod name;` declared with `attrs` loads, where `decl_dir` is the declaring
/// file's directory and `child_dir` the directory its submodules live in
fn mod_file(attrs: &[Attribute], name: &str, decl_dir: &Path, child_dir: &Path) -> PathBuf {
    let explicit = attrs.iter().find_map(|a| match &a.meta {
        Meta::NameValue(nv) if nv.path.is_ident("path") => match &nv.value {
            syn::Expr::Lit(syn::ExprLit {
                lit: syn::Lit::Str(s),
                ..
            }) => Some(s.value()),
            _ => None,
        },
        _ => None,
    });
    if let Some(path) = explicit {
        let path = decl_dir.join(path);
        return path.canonicalize().unwrap_or(path);
    }
    let flat = child_dir.join(format!("{name}.rs"));
    if flat.is_file() {
        flat
    } else {
        child_dir.join(name).join("mod.rs")
    }
}

/// The directory the submodules of the file at `path` live in
fn child_dir_of(path: &Path, is_root: bool) -> PathBuf {
    let dir = path.parent().unwrap_or(Path::new("")).to_path_buf();
    let stem = path.file_stem().and_then(|s| s.to_str()).unwrap_or("");
    if is_root || stem == "mod" {
        dir
    } else {
        dir.join(stem)
    }
}

/// The token streams of every item reachable from a crate's roots that `omit` keeps, by file
fn production_tokens(
    root: &Path,
    src: &Path,
    omit: Omit,
    found: &mut Found,
) -> BTreeMap<PathBuf, Vec<TokenStream>> {
    let mut walker = Walker {
        root,
        omit,
        seen: BTreeSet::new(),
        out: BTreeMap::new(),
        found,
    };
    for crate_root in crate_roots(src) {
        walker.file(&crate_root, true);
    }
    walker.out
}

/// A walk of a crate's module tree that leaves out the items `omit` names
struct Walker<'a> {
    root: &'a Path,
    omit: Omit,
    seen: BTreeSet<PathBuf>,
    out: BTreeMap<PathBuf, Vec<TokenStream>>,
    found: &'a mut Found,
}

impl Walker<'_> {
    fn push(&mut self, key: &Path, ts: TokenStream) {
        self.out.entry(key.to_path_buf()).or_default().push(ts);
    }

    fn file(&mut self, path: &Path, is_root: bool) {
        if !self.seen.insert(path.to_path_buf()) {
            return;
        }
        let Some((_, file)) = parse(self.root, path, self.found) else {
            return;
        };
        if self.omit.omits(&file.attrs) {
            return;
        }
        let decl_dir = path.parent().unwrap_or(Path::new("")).to_path_buf();
        let child_dir = child_dir_of(path, is_root);
        let key = rel(self.root, path);
        self.items(&key, &file.items, &decl_dir, &child_dir);
    }

    /// `items` of the file `key`, whose `mod` declarations load files relative to
    /// `decl_dir` (a `#[path]`) or `child_dir`
    fn items(&mut self, key: &Path, items: &[Item], decl_dir: &Path, child_dir: &Path) {
        for item in items {
            if self.omit.omits(item_attrs(item)) {
                continue;
            }
            match item {
                Item::Mod(m) => match &m.content {
                    Some((_, inner)) => {
                        let dir = child_dir.join(m.ident.to_string());
                        self.items(key, inner, &dir, &dir);
                    }
                    None => {
                        let file = mod_file(&m.attrs, &m.ident.to_string(), decl_dir, child_dir);
                        self.file(&file, false);
                    }
                },
                Item::Impl(imp) => {
                    let mut imp = imp.clone();
                    imp.items.retain(|i| !self.omit.omits(impl_item_attrs(i)));
                    self.push(key, imp.to_token_stream());
                }
                _ => self.push(key, item.to_token_stream()),
            }
        }
    }
}

fn impl_item_attrs(item: &ImplItem) -> &[Attribute] {
    match item {
        ImplItem::Const(i) => &i.attrs,
        ImplItem::Fn(i) => &i.attrs,
        ImplItem::Type(i) => &i.attrs,
        ImplItem::Macro(i) => &i.attrs,
        _ => &[],
    }
}

fn item_attrs(item: &Item) -> &[Attribute] {
    match item {
        Item::Const(i) => &i.attrs,
        Item::Enum(i) => &i.attrs,
        Item::ExternCrate(i) => &i.attrs,
        Item::Fn(i) => &i.attrs,
        Item::ForeignMod(i) => &i.attrs,
        Item::Impl(i) => &i.attrs,
        Item::Macro(i) => &i.attrs,
        Item::Mod(i) => &i.attrs,
        Item::Static(i) => &i.attrs,
        Item::Struct(i) => &i.attrs,
        Item::Trait(i) => &i.attrs,
        Item::TraitAlias(i) => &i.attrs,
        Item::Type(i) => &i.attrs,
        Item::Union(i) => &i.attrs,
        Item::Use(i) => &i.attrs,
        _ => &[],
    }
}

/// A token with its group structure kept as markers, for matching short sequences
#[derive(Debug)]
enum Tok {
    Ident(String, usize),
    Punct(char, Spacing),
    Lit(String, usize),
    Open(Delimiter),
    Close,
}

/// Flattens `ts`; with `code_only`, leaves out doc comments and `cfg` attributes, whose
/// literals are prose or feature names rather than names the code looks up (a
/// `link_name` or `export_name` stays)
fn flatten(ts: TokenStream, out: &mut Vec<Tok>, code_only: bool) {
    let trees: Vec<TokenTree> = ts.into_iter().collect();
    let mut i = 0;
    while i < trees.len() {
        if code_only && matches!(&trees[i], TokenTree::Punct(p) if p.as_char() == '#') {
            let inner = matches!(trees.get(i + 1), Some(TokenTree::Punct(p)) if p.as_char() == '!');
            let at = i + 1 + usize::from(inner);
            if let Some(TokenTree::Group(g)) = trees.get(at)
                && g.delimiter() == Delimiter::Bracket
                && matches!(
                    g.stream().into_iter().next(),
                    Some(TokenTree::Ident(id)) if id == "doc" || id == "cfg"
                )
            {
                i = at + 1;
                continue;
            }
        }
        match &trees[i] {
            TokenTree::Ident(id) => out.push(Tok::Ident(id.to_string(), id.span().start().line)),
            TokenTree::Punct(p) => out.push(Tok::Punct(p.as_char(), p.spacing())),
            TokenTree::Literal(l) => out.push(Tok::Lit(l.to_string(), l.span().start().line)),
            TokenTree::Group(g) => {
                out.push(Tok::Open(g.delimiter()));
                flatten(g.stream(), out, code_only);
                out.push(Tok::Close);
            }
        }
        i += 1;
    }
}

fn ident_at(toks: &[Tok], i: usize) -> Option<(&str, usize)> {
    match toks.get(i) {
        Some(Tok::Ident(s, line)) => Some((s, *line)),
        _ => None,
    }
}

/// Whether `toks[i..]` starts with `::`
fn path_sep_at(toks: &[Tok], i: usize) -> bool {
    matches!(
        (toks.get(i), toks.get(i + 1)),
        (
            Some(Tok::Punct(':', Spacing::Joint)),
            Some(Tok::Punct(':', _))
        )
    )
}

/// The lines where `a::b` appears, including `a::{.., b, ..}` in a use tree
fn path_pairs(toks: &[Tok], a: &str, b: &str) -> Vec<usize> {
    let mut lines = Vec::new();
    for i in 0..toks.len() {
        if ident_at(toks, i).is_none_or(|(s, _)| s != a) || !path_sep_at(toks, i + 1) {
            continue;
        }
        match toks.get(i + 3) {
            Some(Tok::Ident(s, line)) if s == b => lines.push(*line),
            Some(Tok::Open(Delimiter::Brace)) => {
                let mut depth = 0usize;
                for (j, t) in toks.iter().enumerate().skip(i + 3) {
                    match t {
                        Tok::Open(_) => depth += 1,
                        Tok::Close => {
                            depth -= 1;
                            if depth == 0 {
                                break;
                            }
                        }
                        // only the brace's own names, not a nested `c::b`
                        Tok::Ident(s, line)
                            if depth == 1
                                && s == b
                                && !matches!(toks.get(j - 1), Some(Tok::Punct(':', _))) =>
                        {
                            lines.push(*line)
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }
    lines
}

fn check_backends(root: &Path, found: &mut Found) {
    for crate_dir in BACKEND_CRATES {
        let src = root.join(crate_dir).join("src");
        if crate_roots(&src).is_empty() {
            found.at_path(
                RuleKind::MissingSource,
                &rel(root, &src),
                None,
                "has no lib.rs or main.rs, so the trace-walking rule reads nothing; update \
                 BACKEND_CRATES in xtask/src/arch.rs if the backend moved"
                    .to_owned(),
            );
            continue;
        }
        let mut seen = BTreeSet::new();
        for (path, streams) in production_tokens(root, &src, Omit::Tests, found) {
            let mut toks = Vec::new();
            for ts in streams {
                flatten(ts, &mut toks, true);
            }
            scan_backend_file(root, &path, &toks, &mut seen, found);
        }
    }
}

/// Scans `toks`, the production code of `path`, and every file it pulls in with
/// `include!`, which the module walk does not see
fn scan_backend_file(
    root: &Path,
    path: &Path,
    toks: &[Tok],
    seen: &mut BTreeSet<PathBuf>,
    found: &mut Found,
) {
    scan_backend(path, toks, found);
    for (include, line) in includes(toks) {
        let Include::File(target) = include else {
            found.at_path(
                RuleKind::MissingSource,
                path,
                Some(line),
                "includes a file by a computed path, which no backend rule can follow; \
                 include it by a literal path or declare it as a module"
                    .to_owned(),
            );
            continue;
        };
        let included = rel(
            root,
            &root.join(path).parent().unwrap_or(root).join(&target),
        );
        if !seen.insert(included.clone()) {
            continue;
        }
        let text = match fs::read_to_string(root.join(&included)) {
            Ok(text) => text,
            Err(e) => {
                found.at_path(
                    RuleKind::MissingSource,
                    path,
                    Some(line),
                    format!("includes `{target}`, which cannot be read, so no backend rule reads it: {e}"),
                );
                continue;
            }
        };
        match TokenStream::from_str(&text) {
            Ok(ts) => {
                let mut inner = Vec::new();
                flatten(ts, &mut inner, true);
                scan_backend_file(root, &included, &inner, seen, found);
            }
            Err(e) => found.at_path(
                RuleKind::UnparsableSource,
                &included,
                None,
                format!("does not lex: {e}"),
            ),
        }
    }
}

/// What an `include!` in a backend's production code pulls in
enum Include {
    /// A path literal, relative to the including file
    File(String),
    /// A path a macro computes (`concat!(env!(..), ..)`), which the check cannot follow
    Computed,
}

/// Each `include!` in `toks`, with its line
fn includes(toks: &[Tok]) -> Vec<(Include, usize)> {
    let mut out = Vec::new();
    for i in 0..toks.len() {
        let Some(("include", line)) = ident_at(toks, i) else {
            continue;
        };
        if !matches!(
            (toks.get(i + 1), toks.get(i + 2)),
            (Some(Tok::Punct('!', _)), Some(Tok::Open(_)))
        ) {
            continue;
        }
        let file = match (toks.get(i + 3), toks.get(i + 4)) {
            (Some(Tok::Lit(lit, _)), Some(Tok::Close)) => syn::parse_str::<syn::LitStr>(lit)
                .ok()
                .map(|target| target.value()),
            _ => None,
        };
        out.push((file.map_or(Include::Computed, Include::File), line));
    }
    out
}

/// The text of a string, byte string or C string literal, without the NUL a C API
/// lookup appends
fn literal_text(lit: &str) -> Option<String> {
    let text = match syn::parse_str::<syn::Lit>(lit).ok()? {
        syn::Lit::Str(s) => s.value(),
        syn::Lit::ByteStr(b) => String::from_utf8(b.value()).ok()?,
        syn::Lit::CStr(c) => c.value().into_string().ok()?,
        _ => return None,
    };
    Some(text.trim_end_matches('\0').to_owned())
}

fn scan_backend(path: &Path, toks: &[Tok], found: &mut Found) {
    for tok in toks {
        match tok {
            Tok::Ident(name, line) => {
                if let Some(&symbol) = BUILD_DECODERS.iter().find(|d| **d == name) {
                    found.at_path(
                        RuleKind::BackendBuildDecode { symbol },
                        path,
                        Some(*line),
                        format!(
                            "decodes build's packed result with `{symbol}`; a compiled backend \
                             runs the traced successors warpspec-lir lowers once instead of \
                             reading slot results itself"
                        ),
                    );
                }
            }
            // naming a slot function is how a backend finds it to drive it, whatever the
            // lookup (`func`, `get`, a JIT symbol, a name comparison)
            Tok::Lit(lit, line) => {
                let Some(value) = literal_text(lit) else {
                    continue;
                };
                if let Some(&slot) = SLOT_FUNCTIONS.iter().find(|s| **s == value) {
                    found.at_path(
                        RuleKind::BackendSlotWalk { slot },
                        path,
                        Some(*line),
                        format!(
                            "names the slot function `{slot}` to drive a model's slots itself; a \
                             compiled backend runs the traced successors warpspec-lir lowers once"
                        ),
                    );
                }
            }
            _ => {}
        }
    }
}

/// A module of the generator crate, as its path from the crate root
type ModPath = Vec<String>;

/// A type the generator defines, for finding what a compiled model holds
struct TypeDef {
    name: String,
    module: ModPath,
    file: PathBuf,
    line: usize,
    /// Each type path its fields name, as written in `module`, generic arguments apart
    mentions: Vec<Vec<String>>,
}

/// The names a module's `use` declarations bring in, as written there
#[derive(Default)]
struct Imports {
    /// Each name's targets; a name has several when `cfg`-gated `use`s import it
    /// differently, and every one counts
    named: BTreeMap<String, Vec<Vec<String>>>,
    globs: Vec<Vec<String>>,
}

impl Imports {
    fn name(&mut self, name: String, target: Vec<String>) {
        self.named.entry(name).or_default().push(target);
    }
}

/// What a name in a generator module stands for
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Entity {
    Module(ModPath),
    Type(usize),
}

/// The generator's modules, type definitions and imports, for resolving the types a
/// compiled model holds by module rather than by bare name
#[derive(Default)]
struct GenIndex {
    defs: Vec<TypeDef>,
    by_path: BTreeMap<(ModPath, String), Vec<usize>>,
    by_name: BTreeMap<String, Vec<usize>>,
    modules: BTreeSet<ModPath>,
    imports: BTreeMap<ModPath, Imports>,
}

/// A name lookup in progress, so a cycle of glob imports or re-exports ends
type Visiting = BTreeSet<(ModPath, String)>;

impl GenIndex {
    fn define(&mut self, def: TypeDef) {
        let id = self.defs.len();
        self.by_path
            .entry((def.module.clone(), def.name.clone()))
            .or_default()
            .push(id);
        self.by_name.entry(def.name.clone()).or_default().push(id);
        self.defs.push(def);
    }

    fn imports_name(&self, module: &[String], name: &str) -> bool {
        self.imports
            .get(module)
            .is_some_and(|i| i.named.contains_key(name))
    }

    /// What `name` stands for in `module`: the types and child module it defines, else what
    /// its named imports bring in, else what its glob imports do, as rustc shadows them
    fn names(&self, module: &[String], name: &str, visiting: &mut Visiting) -> BTreeSet<Entity> {
        let mut out = BTreeSet::new();
        if let Some(ids) = self.by_path.get(&(module.to_vec(), name.to_owned())) {
            out.extend(ids.iter().copied().map(Entity::Type));
        }
        let child = [module, &[name.to_owned()]].concat();
        if self.modules.contains(&child) {
            out.insert(Entity::Module(child));
        }
        let Some(imports) = self.imports.get(module) else {
            return out;
        };
        if !out.is_empty() || !visiting.insert((module.to_vec(), name.to_owned())) {
            return out;
        }
        if let Some(targets) = imports.named.get(name) {
            for target in targets {
                out.extend(self.resolve_path(module, target, visiting));
            }
        } else {
            for glob in &imports.globs {
                for at in self.resolve_path(module, glob, visiting) {
                    if let Entity::Module(at) = at {
                        out.extend(self.names(&at, name, visiting));
                    }
                }
            }
        }
        visiting.remove(&(module.to_vec(), name.to_owned()));
        out
    }

    /// What `segs`, written in `module`, stands for, each segment looked up in what the one
    /// before it names; empty for a path into another crate
    fn resolve_path(
        &self,
        module: &[String],
        segs: &[String],
        visiting: &mut Visiting,
    ) -> BTreeSet<Entity> {
        let Some((first, rest)) = segs.split_first() else {
            return BTreeSet::new();
        };
        let mut at = match first.as_str() {
            "crate" => BTreeSet::from([Entity::Module(Vec::new())]),
            "self" => BTreeSet::from([Entity::Module(module.to_vec())]),
            "super" => module
                .split_last()
                .map(|(_, parent)| Entity::Module(parent.to_vec()))
                .into_iter()
                .collect(),
            _ => {
                let here = self.names(module, first, visiting);
                // a crate root module named from below it, as 2015-style paths and macro
                // expansions still do
                let root = vec![first.clone()];
                if here.is_empty()
                    && !self.imports_name(module, first)
                    && self.modules.contains(&root)
                {
                    BTreeSet::from([Entity::Module(root)])
                } else {
                    here
                }
            }
        };
        for seg in rest {
            let mut next = BTreeSet::new();
            for entity in &at {
                let Entity::Module(m) = entity else {
                    continue;
                };
                match seg.as_str() {
                    "self" => {
                        next.insert(entity.clone());
                    }
                    "super" => next.extend(
                        m.split_last()
                            .map(|(_, parent)| Entity::Module(parent.to_vec())),
                    ),
                    _ => next.extend(self.names(m, seg, visiting)),
                }
            }
            at = next;
        }
        at
    }

    /// The type definitions `segs`, written in `module`, names
    fn resolve(&self, module: &[String], segs: &[String]) -> Vec<usize> {
        let found: Vec<usize> = self
            .resolve_path(module, segs, &mut Visiting::new())
            .into_iter()
            .filter_map(|e| match e {
                Entity::Type(id) => Some(id),
                Entity::Module(_) => None,
            })
            .collect();
        if !found.is_empty() {
            return found;
        }
        // a name the walk cannot place (a macro's import, a prelude the module builds) still
        // resolves when the crate defines exactly one type of that name; a name the module
        // imports by name is placed already, even when it lies in another crate
        match (segs, segs.last().and_then(|n| self.by_name.get(n))) {
            ([name], Some(ids)) if ids.len() == 1 && !self.imports_name(module, name) => {
                ids.clone()
            }
            _ => Vec::new(),
        }
    }
}

fn check_gen(root: &Path, found: &mut Found) {
    let src = root.join(GEN_SRC);
    let mut files = Vec::new();
    if let Err(e) = rust_files(&src, &mut files) {
        found.at_path(
            RuleKind::MissingSource,
            Path::new(GEN_SRC),
            None,
            format!("cannot list the generator's sources, so no legacy rule reads them: {e}"),
        );
        return;
    }
    if files.is_empty() {
        found.at_path(
            RuleKind::MissingSource,
            Path::new(GEN_SRC),
            None,
            "has no Rust files, so no legacy rule reads anything; update GEN_SRC in \
             xtask/src/arch.rs if the generator moved"
                .to_owned(),
        );
        return;
    }
    files.sort();
    let mut index = GenIndex::default();
    for path in &files {
        let module = file_module(&src, path);
        // every ancestor is a module too, whether or not it has a file of its own
        for n in 0..=module.len() {
            index.modules.insert(module[..n].to_vec());
        }
    }
    for path in files {
        let key = rel(root, &path);
        let Some((text, file)) = parse(root, &path, found) else {
            continue;
        };
        // a whole-file lex keeps macro bodies, whose names syn leaves as raw tokens
        match TokenStream::from_str(&text) {
            Ok(ts) => {
                let mut toks = Vec::new();
                flatten(ts, &mut toks, false);
                scan_gen_tokens(&key, &toks, found);
            }
            Err(e) => found.at_path(
                RuleKind::UnparsableSource,
                &key,
                None,
                format!("does not lex: {e}"),
            ),
        }
        let module = file_module(&src, &path);
        scan_gen_items(&key, &module, &file.items, &mut index, found);
        check_pipeline_stage_imports(&key, &module, &file.items, found);
    }
    check_context_in_model(&index, found);
}

/// Whether `segs`, written inside `module` (relative to `crates/gen/src`), reaches
/// `crate::pipeline::lower`
fn resolves_to_pipeline_lower(module: &[String], segs: &[String]) -> bool {
    let Some((first, rest)) = segs.split_first() else {
        return false;
    };
    let mut cur: Vec<&str> = match first.as_str() {
        "crate" => Vec::new(),
        "self" => module.iter().map(String::as_str).collect(),
        "super" => {
            let mut m: Vec<&str> = module.iter().map(String::as_str).collect();
            if m.pop().is_none() {
                return false;
            }
            m
        }
        "pipeline" => vec!["pipeline"],
        _ => return false,
    };
    for seg in rest {
        match seg.as_str() {
            "self" => {}
            "super" => {
                if cur.pop().is_none() {
                    return false;
                }
            }
            name => cur.push(name),
        }
        if cur.len() >= 2 && cur[0] == "pipeline" && cur[1] == "lower" {
            return true;
        }
    }
    cur.len() >= 2 && cur[0] == "pipeline" && cur[1] == "lower"
}

/// Every qualified path `a::b::...` in `ts`, with the 1-based line of its first segment
fn qualified_paths(ts: TokenStream) -> Vec<(Vec<String>, usize)> {
    let mut toks = Vec::new();
    flatten(ts, &mut toks, true);
    let mut paths = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        let Some((first, line)) = ident_at(&toks, i) else {
            i += 1;
            continue;
        };
        if !path_sep_at(&toks, i + 1) {
            i += 1;
            continue;
        }
        let mut segs = vec![first.to_owned()];
        i += 1;
        while path_sep_at(&toks, i) {
            i += 2;
            if let Some((next, _)) = ident_at(&toks, i) {
                segs.push(next.to_owned());
                i += 1;
            } else {
                break;
            }
        }
        paths.push((segs, line));
    }
    paths
}

fn check_use_stage(
    tree: &UseTree,
    prefix: &mut Vec<String>,
    module: &[String],
    out: &mut Vec<usize>,
) {
    match tree {
        UseTree::Path(p) => {
            prefix.push(p.ident.to_string());
            if resolves_to_pipeline_lower(module, prefix) {
                out.push(p.ident.span().start().line);
            } else {
                check_use_stage(&p.tree, prefix, module, out);
            }
            prefix.pop();
        }
        UseTree::Name(n) => {
            if n.ident != "self" {
                prefix.push(n.ident.to_string());
            }
            if resolves_to_pipeline_lower(module, prefix) {
                out.push(n.ident.span().start().line);
            }
            if n.ident != "self" {
                prefix.pop();
            }
        }
        UseTree::Rename(r) => {
            if r.ident != "self" {
                prefix.push(r.ident.to_string());
            }
            if resolves_to_pipeline_lower(module, prefix) {
                out.push(r.ident.span().start().line);
            }
            if r.ident != "self" {
                prefix.pop();
            }
        }
        UseTree::Glob(g) => {
            if resolves_to_pipeline_lower(module, prefix) {
                out.push(g.star_token.span.start().line);
            }
        }
        UseTree::Group(g) => {
            for item in &g.items {
                check_use_stage(item, prefix, module, out);
            }
        }
    }
}

fn check_pipeline_stage_imports(path: &Path, module: &[String], items: &[Item], found: &mut Found) {
    let Some(stage) = module
        .first()
        .filter(|m| m.as_str() == "pipeline")
        .and_then(|_| module.get(1))
        .and_then(|s| PRE_LOWER_STAGES.iter().copied().find(|&p| p == s.as_str()))
    else {
        return;
    };
    let rule = RuleKind::PipelineStageInversion {
        stage,
        target: "lower",
    };
    let reason = || {
        format!(
            "pipeline::{stage} must not import or reference pipeline::lower; move shared layout \
             or error types into pipeline::types instead"
        )
    };
    for item in items {
        if Omit::Tests.omits(item_attrs(item)) {
            continue;
        }
        match item {
            Item::Use(u) => {
                let mut lines = Vec::new();
                check_use_stage(&u.tree, &mut Vec::new(), module, &mut lines);
                for line in lines {
                    found.at_path(rule, path, Some(line), reason());
                }
            }
            Item::Mod(m) => {
                if let Some((_, inner)) = &m.content {
                    let inner_module = [module, &[m.ident.to_string()]].concat();
                    check_pipeline_stage_imports(path, &inner_module, inner, found);
                }
            }
            Item::Impl(imp) => {
                let mut imp = imp.clone();
                imp.items.retain(|i| !Omit::Tests.omits(impl_item_attrs(i)));
                for (segs, line) in qualified_paths(imp.to_token_stream()) {
                    if resolves_to_pipeline_lower(module, &segs) {
                        found.at_path(rule, path, Some(line), reason());
                    }
                }
            }
            _ => {
                for (segs, line) in qualified_paths(item.to_token_stream()) {
                    if resolves_to_pipeline_lower(module, &segs) {
                        found.at_path(rule, path, Some(line), reason());
                    }
                }
            }
        }
    }
}

fn rust_files(dir: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            rust_files(&path, out)?;
        } else if path.extension().is_some_and(|x| x == "rs") {
            out.push(path);
        }
    }
    Ok(())
}

/// The module the file at `path` under `src` defines: `a/b.rs` and `a/b/mod.rs` are
/// `a::b`, and the crate roots are the root
fn file_module(src: &Path, path: &Path) -> ModPath {
    let mut module: ModPath = path
        .strip_prefix(src)
        .unwrap_or(path)
        .with_extension("")
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect();
    if module.last().is_some_and(|m| m == "mod")
        || (module.len() == 1 && (module[0] == "lib" || module[0] == "main"))
    {
        module.pop();
    }
    module
}

fn scan_gen_tokens(path: &Path, toks: &[Tok], found: &mut Found) {
    let mut add = |legacy: Legacy, line: usize, what: &str| {
        found.at_path(
            RuleKind::LegacyMechanism(legacy),
            path,
            Some(line),
            format!("{what}: {}", legacy.why()),
        )
    };
    for (i, tok) in toks.iter().enumerate() {
        let Tok::Ident(name, line) = tok else {
            continue;
        };
        let line = *line;
        let name = name.strip_prefix("r#").unwrap_or(name);
        if let Some(&lattice) = HEAP_LATTICES.iter().find(|l| **l == name) {
            add(Legacy::HeapLattice(lattice), line, &format!("`{lattice}`"));
        }
        match name {
            "StoredSets" => add(Legacy::StoredSets, line, "`StoredSets`"),
            "Feedback" => add(Legacy::FeedbackRetry, line, "`Feedback`"),
            "thread_local" if matches!(toks.get(i + 1), Some(Tok::Punct('!', _))) => {
                add(Legacy::ThreadLocal, line, "`thread_local!`")
            }
            _ => {}
        }
    }
    for line in path_pairs(toks, "ExprKind", "Runtime") {
        add(Legacy::RuntimeRustText, line, "`ExprKind::Runtime`");
    }
    for line in path_pairs(toks, "temp", "refs") {
        add(Legacy::CodeTextScan, line, "`temp::refs`");
    }
}

/// The type paths in `ts`, each as its segment names, with generic arguments as paths of
/// their own: `Vec<crate::stage::Slot>` is `Vec` and `crate::stage::Slot`
fn type_paths(ts: TokenStream) -> Vec<Vec<String>> {
    let mut toks = Vec::new();
    flatten(ts, &mut toks, true);
    let mut paths = Vec::new();
    let mut cur: Vec<String> = Vec::new();
    let mut joined = false;
    let mut i = 0;
    while i < toks.len() {
        if let Tok::Ident(name, _) = &toks[i] {
            if !joined && !cur.is_empty() {
                paths.push(std::mem::take(&mut cur));
            }
            cur.push(name.clone());
            joined = false;
            i += 1;
        } else if !cur.is_empty() && path_sep_at(&toks, i) {
            joined = true;
            i += 2;
        } else {
            if !cur.is_empty() {
                paths.push(std::mem::take(&mut cur));
            }
            joined = false;
            i += 1;
        }
    }
    if !cur.is_empty() {
        paths.push(cur);
    }
    paths
}

fn fields_paths(fields: &Fields) -> Vec<Vec<String>> {
    fields
        .iter()
        .flat_map(|f| type_paths(f.ty.to_token_stream()))
        .collect()
}

/// Records what `tree`, under the path `prefix`, brings into a module
fn collect_use(tree: &UseTree, prefix: &mut Vec<String>, imports: &mut Imports) {
    match tree {
        UseTree::Path(p) => {
            prefix.push(p.ident.to_string());
            collect_use(&p.tree, prefix, imports);
            prefix.pop();
        }
        UseTree::Name(n) if n.ident == "self" => {
            if let Some(last) = prefix.last() {
                imports.name(last.clone(), prefix.clone());
            }
        }
        UseTree::Name(n) => {
            let name = n.ident.to_string();
            let target = [prefix.as_slice(), std::slice::from_ref(&name)].concat();
            imports.name(name, target);
        }
        UseTree::Rename(r) => {
            let target = if r.ident == "self" {
                prefix.clone()
            } else {
                [prefix.as_slice(), &[r.ident.to_string()]].concat()
            };
            imports.name(r.rename.to_string(), target);
        }
        UseTree::Glob(_) => imports.globs.push(prefix.clone()),
        UseTree::Group(g) => g.items.iter().for_each(|t| collect_use(t, prefix, imports)),
    }
}

/// Whether a signature takes text: a `str` or `String` anywhere in its inputs, generics or
/// where clause, whatever the wrapper or bound
fn takes_text(sig: &syn::Signature) -> bool {
    let mut ts = sig.inputs.to_token_stream();
    ts.extend(sig.generics.params.to_token_stream());
    ts.extend(sig.generics.where_clause.to_token_stream());
    type_paths(ts)
        .iter()
        .flatten()
        .any(|seg| seg == "str" || seg == "String")
}

fn scan_gen_items(
    path: &Path,
    module: &[String],
    items: &[Item],
    index: &mut GenIndex,
    found: &mut Found,
) {
    let in_temp = module.iter().any(|m| m == "temp");
    let def = |name: &syn::Ident, mentions: Vec<Vec<String>>| TypeDef {
        name: name.to_string(),
        module: module.to_vec(),
        file: path.to_path_buf(),
        line: name.span().start().line,
        mentions,
    };
    let mut text_fns = Vec::new();
    for item in items {
        match item {
            Item::Struct(s) => index.define(def(&s.ident, fields_paths(&s.fields))),
            Item::Enum(e) => {
                let mut mentions = Vec::new();
                for v in &e.variants {
                    mentions.extend(fields_paths(&v.fields));
                    if e.ident == "ExprKind" && v.ident == "Runtime" {
                        found.at_path(
                            RuleKind::LegacyMechanism(Legacy::RuntimeRustText),
                            path,
                            Some(v.ident.span().start().line),
                            format!(
                                "the `ExprKind::Runtime` variant: {}",
                                Legacy::RuntimeRustText.why()
                            ),
                        );
                    }
                }
                index.define(def(&e.ident, mentions));
            }
            Item::Type(t) => index.define(def(&t.ident, type_paths(t.ty.to_token_stream()))),
            Item::Use(u) => collect_use(
                &u.tree,
                &mut Vec::new(),
                index.imports.entry(module.to_vec()).or_default(),
            ),
            Item::Fn(f) if in_temp => text_fns.push(&f.sig),
            Item::Impl(imp) if in_temp => {
                text_fns.extend(imp.items.iter().filter_map(|i| match i {
                    ImplItem::Fn(f) => Some(&f.sig),
                    _ => None,
                }))
            }
            Item::Mod(m) => {
                if let Some((_, inner)) = &m.content {
                    let inner_module = [module, &[m.ident.to_string()]].concat();
                    index.modules.insert(inner_module.clone());
                    scan_gen_items(path, &inner_module, inner, index, found);
                }
            }
            _ => {}
        }
    }
    for sig in text_fns.into_iter().filter(|s| takes_text(s)) {
        found.at_path(
            RuleKind::LegacyMechanism(Legacy::CodeTextScan),
            path,
            Some(sig.ident.span().start().line),
            format!(
                "`{}` in the temp module takes code text: {}",
                sig.ident,
                Legacy::CodeTextScan.why()
            ),
        );
    }
}

/// A staging context type: `Cx` or a split per-walk `*Cx`
fn is_context(name: &str) -> bool {
    name.ends_with("Cx")
}

/// A compiled model or slot type
fn is_model(name: &str) -> bool {
    name.ends_with("Model") || name.ends_with("Slot")
}

fn check_context_in_model(index: &GenIndex, found: &mut Found) {
    for (id, def) in index.defs.iter().enumerate() {
        if !is_model(&def.name) {
            continue;
        }
        if let Some(chain) = context_chain(id, index) {
            found.at_path(
                RuleKind::LegacyMechanism(Legacy::ContextInModel),
                &def.file,
                Some(def.line),
                format!(
                    "`{}` holds a staging context through {}: {}",
                    def.name,
                    chain.join(" -> "),
                    Legacy::ContextInModel.why()
                ),
            );
        }
    }
}

/// The shortest chain of generator types from the definition `start` to a context type it
/// holds, each type resolved in the module that names it
fn context_chain(start: usize, index: &GenIndex) -> Option<Vec<String>> {
    let mut parent: BTreeMap<usize, usize> = BTreeMap::new();
    let mut seen = BTreeSet::from([start]);
    let mut queue = VecDeque::from([start]);
    let chain_to = |mut at: usize, parent: &BTreeMap<usize, usize>| {
        let mut chain = vec![index.defs[at].name.clone()];
        while let Some(&p) = parent.get(&at) {
            chain.push(index.defs[p].name.clone());
            at = p;
        }
        chain.reverse();
        chain
    };
    while let Some(at) = queue.pop_front() {
        let def = &index.defs[at];
        for mention in &def.mentions {
            if let Some(last) = mention.last().filter(|n| is_context(n)) {
                let mut chain = chain_to(at, &parent);
                chain.push(last.clone());
                return Some(chain);
            }
            for next in index.resolve(&def.module, mention) {
                // a context imported or aliased under another name is still a context
                if is_context(&index.defs[next].name) {
                    let mut chain = chain_to(at, &parent);
                    chain.push(index.defs[next].name.clone());
                    return Some(chain);
                }
                if seen.insert(next) {
                    parent.insert(next, at);
                    queue.push_back(next);
                }
            }
        }
    }
    None
}

/// The `src` directories `scope` reads, each with crate roots, relative paths reported
/// missing where a crate the rule names is gone
fn scope_sources(root: &Path, rule: &SingleOwner, found: &mut Found) -> Vec<PathBuf> {
    let missing = |found: &mut Found, src: &Path, what: String| {
        found.at_path(RuleKind::MissingSource, &rel(root, src), None, what);
    };
    match rule.scope {
        Scope::Crate(dir) => {
            let src = if dir == "." {
                root.join("src")
            } else {
                root.join(dir).join("src")
            };
            if crate_roots(&src).is_empty() {
                missing(
                    found,
                    &src,
                    format!(
                        "has no lib.rs or main.rs, so the {} rule reads nothing; update \
                         SINGLE_OWNERS in xtask/src/arch.rs if the crate moved",
                        rule.job
                    ),
                );
                return Vec::new();
            }
            vec![src]
        }
        Scope::Workspace => workspace_sources(root, rule.job, found),
    }
}

/// The `src` directories of the CLI and every crate, which the rule `job` reads
fn workspace_sources(root: &Path, job: &str, found: &mut Found) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let cli = root.join("src");
    if !crate_roots(&cli).is_empty() {
        out.push(cli);
    }
    let crates = root.join("crates");
    match fs::read_dir(&crates) {
        Ok(entries) => {
            for entry in entries.flatten() {
                let src = entry.path().join("src");
                if !crate_roots(&src).is_empty() {
                    out.push(src);
                }
            }
        }
        Err(e) => found.at_path(
            RuleKind::MissingSource,
            &rel(root, &crates),
            None,
            format!("cannot list the crates, so the {job} rule reads none: {e}"),
        ),
    }
    out.sort();
    out
}

/// What `pattern` looks like, for the report
fn shown(pattern: Pattern) -> String {
    match pattern {
        Pattern::Enum(name) => format!("enum {name}"),
        Pattern::Function(name) => format!("fn {name}"),
        Pattern::Ident(name) => format!("`{name}`"),
        Pattern::Path(a, b) => format!("`{a}::{b}`"),
        Pattern::PathFrom(a) => format!("a path through `{a}::`"),
        Pattern::Field { base, field, .. } => format!("a read of `{base}.{field}`"),
        Pattern::Method { receiver, methods } => {
            format!("`{receiver}.{}(..)`", methods.join("|"))
        }
        Pattern::DistinctFromLength => "a collection length as the distinct count".into(),
        Pattern::Macro(name) => format!("`{name}!`"),
    }
}

fn punct_at(toks: &[Tok], i: usize, c: char) -> bool {
    matches!(toks.get(i), Some(Tok::Punct(p, _)) if *p == c)
}

fn paren_at(toks: &[Tok], i: usize) -> bool {
    matches!(toks.get(i), Some(Tok::Open(Delimiter::Parenthesis)))
}

/// The lines where `pattern` matches `toks`
fn pattern_lines(toks: &[Tok], pattern: Pattern) -> Vec<usize> {
    let ident_is = |i: usize, name: &str| ident_at(toks, i).filter(|(s, _)| *s == name);
    let one_of =
        |i: usize, names: &[&str]| ident_at(toks, i).is_some_and(|(s, _)| names.contains(&s));
    match pattern {
        Pattern::Enum(name) | Pattern::Function(name) => (0..toks.len())
            .filter_map(|i| {
                ident_is(
                    i,
                    if matches!(pattern, Pattern::Enum(_)) {
                        "enum"
                    } else {
                        "fn"
                    },
                )?;
                ident_is(i + 1, name).map(|(_, line)| line)
            })
            .collect(),
        Pattern::Path(a, b) => path_pairs(toks, a, b),
        Pattern::Ident(name) => (0..toks.len())
            .filter_map(|i| ident_is(i, name).map(|(_, line)| line))
            .collect(),
        Pattern::PathFrom(a) => (0..toks.len())
            .filter_map(|i| {
                let (_, line) = ident_is(i, a)?;
                let next = toks.get(i + 3);
                (path_sep_at(toks, i + 1)
                    && matches!(next, Some(Tok::Ident(..) | Tok::Open(Delimiter::Brace))))
                .then_some(line)
            })
            .collect(),
        Pattern::Field {
            base,
            field,
            presence,
        } => (0..toks.len())
            .filter_map(|i| {
                ident_is(i, base)?;
                let (_, line) = ident_is(i + 2, field).filter(|_| punct_at(toks, i + 1, '.'))?;
                let tests_presence =
                    punct_at(toks, i + 3, '.') && one_of(i + 4, presence) && paren_at(toks, i + 5);
                (!tests_presence).then_some(line)
            })
            .collect(),
        Pattern::Method { receiver, methods } => (0..toks.len())
            .filter_map(|i| {
                let (_, line) = ident_is(i, receiver)?;
                (punct_at(toks, i + 1, '.') && one_of(i + 2, methods) && paren_at(toks, i + 3))
                    .then_some(line)
            })
            .collect(),
        Pattern::DistinctFromLength => (0..toks.len())
            .filter_map(|i| {
                let (_, line) = ident_is(i, "distinct")?;
                let assigns = (punct_at(toks, i + 1, '=') && !punct_at(toks, i + 2, '='))
                    || (punct_at(toks, i + 1, ':') && !path_sep_at(toks, i + 1))
                    || (punct_at(toks, i + 1, '.')
                        && one_of(i + 2, &["set", "replace"])
                        && paren_at(toks, i + 3));
                if !assigns {
                    return None;
                }
                (i + 2..toks.len())
                    .take_while(|&j| !punct_at(toks, j, ';') && !punct_at(toks, j, ','))
                    .any(|j| {
                        punct_at(toks, j, '.')
                            && ident_is(j + 1, "len").is_some()
                            && paren_at(toks, j + 2)
                    })
                    .then_some(line)
            })
            .collect(),
        Pattern::Macro(name) => (0..toks.len())
            .filter_map(|i| {
                let (_, line) = ident_is(i, name)?;
                let called =
                    punct_at(toks, i + 1, '!') && matches!(toks.get(i + 2), Some(Tok::Open(_)));
                called.then_some(line)
            })
            .collect(),
    }
}

const COMPLETION_DECISIONS: &[&str] = &["Completion", "Cause", "Change"];
const REPORT_DECISIONS: &[&str] = &["Verdict", "ContinueFailure", "ContinueKind"];

/// Register decision surfaces by owner. Host search has a different Cause,
/// and a replay equality test does not select a verdict or a failure order.
fn decision_names(path: &Path) -> &'static [&'static str] {
    if path.starts_with("xtask/src") {
        COMPLETION_DECISIONS
    } else if path.starts_with("src/report")
        || path == Path::new("src/report.rs")
        || path == Path::new("crates/interp/src/finalize.rs")
        || path == Path::new("crates/interp/src/check/verdict.rs")
        || path == Path::new("crates/interp/src/check/failure.rs")
    {
        REPORT_DECISIONS
    } else {
        &[]
    }
}

fn decision_pattern(pat: &syn::Pat, names: &BTreeSet<String>) -> bool {
    let path = match pat {
        syn::Pat::Path(p) => &p.path,
        syn::Pat::Struct(p) => &p.path,
        syn::Pat::TupleStruct(p) => &p.path,
        syn::Pat::Or(p) => return p.cases.iter().any(|p| decision_pattern(p, names)),
        syn::Pat::Tuple(p) => return p.elems.iter().any(|p| decision_pattern(p, names)),
        syn::Pat::Reference(p) => return decision_pattern(&p.pat, names),
        syn::Pat::Paren(p) => return decision_pattern(&p.pat, names),
        syn::Pat::Ident(p) => {
            return p
                .subpat
                .as_ref()
                .is_some_and(|(_, p)| decision_pattern(p, names));
        }
        _ => return false,
    };
    path.segments
        .iter()
        .rev()
        .nth(1)
        .is_some_and(|s| names.contains(&s.ident.to_string()))
}

fn check_decisions(path: &Path, streams: Vec<TokenStream>, toks: &[Tok], found: &mut Found) {
    use syn::parse::{ParseStream, Parser};
    let decisions = decision_names(path);
    if decisions.is_empty()
        || !toks
            .iter()
            .any(|t| matches!(t, Tok::Ident(name, _) if name == "_"))
        || !toks
            .iter()
            .any(|t| matches!(t, Tok::Ident(name, _) if decisions.contains(&name.as_str())))
    {
        return;
    }
    fn scan(
        input: ParseStream<'_>,
        names: &BTreeSet<String>,
        lines: &mut Vec<usize>,
    ) -> syn::Result<()> {
        while !input.is_empty() {
            if input.peek(Token![match])
                && let Ok(expr) = input.fork().parse::<syn::ExprMatch>()
                && expr
                    .arms
                    .iter()
                    .any(|arm| decision_pattern(&arm.pat, names))
            {
                for arm in expr.arms {
                    if let syn::Pat::Wild(pat) = arm.pat {
                        lines.push(pat.underscore_token.span.start().line);
                    }
                }
            }
            if let TokenTree::Group(group) = input.parse::<TokenTree>()? {
                (|input: ParseStream<'_>| scan(input, names, lines)).parse2(group.stream())?;
            }
        }
        Ok(())
    }
    let mut names: BTreeSet<_> = decisions.iter().map(|name| name.to_string()).collect();
    for window in toks.windows(3) {
        if let [
            Tok::Ident(name, _),
            Tok::Ident(as_kw, _),
            Tok::Ident(alias, _),
        ] = window
            && as_kw == "as"
            && names.contains(name)
        {
            names.insert(alias.clone());
        }
    }
    let mut lines = Vec::new();
    for ts in streams {
        if path == Path::new("src/report/answer.rs")
            && let Ok(Item::Fn(function)) = syn::parse2(ts.clone())
            && !matches!(
                function.sig.ident.to_string().as_str(),
                "outcome"
                    | "closing_stats"
                    | "has_counterexample"
                    | "prepare_trace"
                    | "prepare_rows"
            )
        {
            continue;
        }
        (|input: ParseStream<'_>| scan(input, &names, &mut lines))
            .parse2(ts)
            .expect("token tree");
    }
    for line in lines {
        found.at_path(
            RuleKind::WildcardDecision,
            path,
            Some(line),
            "name each decision variant instead of using a wildcard".into(),
        );
    }
}

fn navigation(root: &Path, found: &mut Found) {
    for rule in SINGLE_OWNERS {
        for owner in rule.owners {
            if !root.join(owner).is_file() {
                found.at_path(
                    RuleKind::MissingSource,
                    Path::new(owner),
                    None,
                    format!(
                        "owns the {} job but is gone; update SINGLE_OWNERS in \
                         xtask/src/arch.rs if the job moved",
                        rule.job
                    ),
                );
            }
        }
    }
    let doc = Path::new("AGENTS.md");
    let text = match fs::read_to_string(root.join(doc)) {
        Ok(text) => text,
        Err(e) => {
            found.at_path(RuleKind::MissingSource, doc, None, e.to_string());
            return;
        }
    };
    for (line, text) in text.lines().enumerate() {
        for word in text.split(|c: char| !c.is_ascii_alphanumeric() && !"/._-".contains(c)) {
            let path = word.trim_end_matches('.');
            let cited = path.split_once('/').is_some_and(|(dir, rest)| {
                !dir.is_empty()
                    && (root.join(dir).is_dir() || rest.contains('.') || rest.contains('/'))
            }) || matches!(
                Path::new(path).extension().and_then(|ext| ext.to_str()),
                Some("rs" | "md" | "toml" | "json" | "yml" | "yaml" | "py" | "sh" | "tla" | "cfg")
            );
            if cited && !root.join(path).exists() {
                found.at_path(
                    RuleKind::MissingSource,
                    doc,
                    Some(line + 1),
                    format!("cites missing path {path}"),
                );
            }
        }
    }
}

fn check_single_owners(root: &Path, found: &mut Found) {
    let mut tokens: BTreeMap<PathBuf, BTreeMap<PathBuf, Vec<Tok>>> = BTreeMap::new();
    for rule in SINGLE_OWNERS {
        let kind = RuleKind::SingleOwner { job: rule.job };
        for src in scope_sources(root, rule, found) {
            if !tokens.contains_key(&src) {
                let files = production_tokens(root, &src, Omit::Tests, found)
                    .into_iter()
                    .map(|(path, streams)| {
                        let mut toks = Vec::new();
                        for ts in &streams {
                            flatten(ts.clone(), &mut toks, true);
                        }
                        check_decisions(&path, streams, &toks, found);
                        (path, toks)
                    })
                    .collect();
                tokens.insert(src.clone(), files);
            }
            for (path, toks) in &tokens[&src] {
                if rule.owners.iter().any(|o| path == Path::new(o)) {
                    continue;
                }
                for &pattern in rule.patterns {
                    for line in pattern_lines(toks, pattern) {
                        found.at_path(
                            kind,
                            path,
                            Some(line),
                            format!(
                                "{} outside {}: {}",
                                shown(pattern),
                                rule.owners.join(", "),
                                rule.why
                            ),
                        );
                    }
                }
            }
        }
    }
}

/// How production code can name a function
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum FnUse {
    /// `receiver.name(..)`
    Method(String),
    /// `Type::name`, with the type's own name in place of `Self`
    OnType(String, String),
    /// `name` or `module::name`
    Free(String),
    /// `name` through a qualifier the tokens do not settle, such as `<T>::name` or a macro's
    /// `$t::name`
    Unsettled(String),
}

/// A `pub fn` of a crate in [`REACHABLE_CRATES`]
struct PublicFn {
    crate_dir: &'static str,
    path: PathBuf,
    line: usize,
    name: String,
    owner: FnOwner,
    /// The functions its signature and body name
    uses: BTreeSet<FnUse>,
}

/// Where a function is defined
#[derive(Clone, Debug, PartialEq, Eq)]
enum FnOwner {
    Module,
    /// The inherent `impl` of the type of this name
    Type(String),
    /// A macro's body, which does not say what it expands into
    Macro,
}

impl fmt::Display for PublicFn {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.owner {
            FnOwner::Type(ty) => write!(f, "{ty}::{}", self.name),
            FnOwner::Module | FnOwner::Macro => write!(f, "{}", self.name),
        }
    }
}

/// The types and renames that decide which function a qualified name can mean
#[derive(Default)]
struct TypeNames {
    /// The types with a public function of their own in a crate the rule checks
    owners: BTreeSet<String>,
    /// Names `use .. as` and `type` introduce, which can stand for any type
    renamed: BTreeSet<String>,
}

impl TypeNames {
    /// Whether `used` can name `def`. A name shared with an unrelated function counts, so the
    /// rule can miss an unreached function but never reports a reached one
    fn can_name(&self, used: &FnUse, def: &PublicFn) -> bool {
        match (used, &def.owner) {
            (FnUse::Unsettled(name), _) => *name == def.name,
            (FnUse::Method(name), FnOwner::Type(_) | FnOwner::Macro) => *name == def.name,
            (FnUse::Free(name), FnOwner::Module | FnOwner::Macro) => *name == def.name,
            (FnUse::OnType(ty, name), FnOwner::Type(owner)) => {
                *name == def.name && (ty == owner || self.renamed.contains(ty))
            }
            (FnUse::OnType(ty, name), FnOwner::Macro) => {
                *name == def.name && !self.owners.contains(ty)
            }
            (FnUse::Method(_) | FnUse::OnType(..), FnOwner::Module)
            | (FnUse::Free(_), FnOwner::Type(_)) => false,
        }
    }
}

/// Past the `use` declaration at `toks[i]`, whose names are imports rather than uses
fn past_import(toks: &[Tok], i: usize) -> Option<usize> {
    ident_at(toks, i).filter(|(s, _)| *s == "use")?;
    // `impl Trait + use<'a>` captures lifetimes
    if punct_at(toks, i + 1, '<') {
        return None;
    }
    at_level(toks, i, |j| punct_at(toks, j, ';'))
}

/// The functions `toks` can name, where `Self` is `this`
fn fn_uses(toks: &[Tok], this: Option<&str>, out: &mut BTreeSet<FnUse>) {
    let mut i = 0;
    while i < toks.len() {
        if let Some(end) = past_import(toks, i) {
            // a renamed function is called by its new name
            for j in i..end {
                if ident_at(toks, j + 1).is_some_and(|(s, _)| s == "as")
                    && let Some((name, _)) = ident_at(toks, j)
                {
                    out.insert(FnUse::Free(name.to_owned()));
                }
            }
            i = end;
            continue;
        }
        if let Some(found) = fn_use_at(toks, i, this) {
            out.insert(found);
        }
        i += 1;
    }
}

fn fn_use_at(toks: &[Tok], i: usize, this: Option<&str>) -> Option<FnUse> {
    let (name, _) = ident_at(toks, i)?;
    let name = name.to_owned();
    let before = |n: usize| i.checked_sub(n);
    if before(1).is_some_and(|j| ident_at(toks, j).is_some_and(|(s, _)| s == "fn")) {
        return None;
    }
    let calls = paren_at(toks, i + 1) || path_sep_at(toks, i + 1);
    if before(1).is_some_and(|j| punct_at(toks, j, '.')) {
        // `..name` ends a range or a struct update
        if !before(2).is_some_and(|j| punct_at(toks, j, '.')) {
            return calls.then_some(FnUse::Method(name));
        }
    }
    if before(2).is_some_and(|j| path_sep_at(toks, j)) {
        let Some((qualifier, _)) = before(3).and_then(|j| ident_at(toks, j)) else {
            return Some(FnUse::Unsettled(name));
        };
        if before(4).is_some_and(|j| punct_at(toks, j, '$')) {
            return Some(FnUse::Unsettled(name));
        }
        return Some(match (qualifier, this) {
            ("Self", Some(this)) => FnUse::OnType(this.to_owned(), name),
            ("Self", None) => FnUse::Unsettled(name),
            (q, _) if q.starts_with(char::is_uppercase) => FnUse::OnType(q.to_owned(), name),
            _ => FnUse::Free(name),
        });
    }
    // `name: T` declares a field, a parameter or a binding
    let declares = punct_at(toks, i + 1, ':') && !path_sep_at(toks, i + 1);
    (!declares).then_some(FnUse::Free(name))
}

/// The `pub fn`s `toks` defines: the tokens each spans and where its name is
fn public_fns(toks: &[Tok]) -> Vec<(std::ops::Range<usize>, usize)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        let Some(at) = public_fn_name(toks, i) else {
            i += 1;
            continue;
        };
        let open = at_level(toks, at, |j| brace_at(toks, j) || punct_at(toks, j, ';'));
        let end = match open {
            Some(j) if brace_at(toks, j) => group_end(toks, j),
            Some(j) => j + 1,
            None => toks.len(),
        };
        out.push((i..end, at));
        i = end;
    }
    out
}

/// The place of the name of the function that `pub` at `toks[i]` makes public everywhere
fn public_fn_name(toks: &[Tok], i: usize) -> Option<usize> {
    ident_at(toks, i).filter(|(s, _)| *s == "pub")?;
    let mut at = i + 1;
    while ident_at(toks, at)
        .is_some_and(|(s, _)| matches!(s, "const" | "async" | "unsafe" | "extern"))
        || matches!(toks.get(at), Some(Tok::Lit(..)))
    {
        at += 1;
    }
    ident_at(toks, at).filter(|(s, _)| *s == "fn")?;
    ident_at(toks, at + 1).map(|_| at + 1)
}

/// What an item's functions belong to
fn fn_owner(ts: &TokenStream) -> FnOwner {
    let holds_fns = ts.clone().into_iter().any(
        |t| matches!(t, proc_macro2::TokenTree::Ident(i) if i == "impl" || i == "macro_rules"),
    );
    if !holds_fns {
        return FnOwner::Module;
    }
    match syn::parse2::<Item>(ts.clone()) {
        Ok(Item::Impl(imp)) => match &*imp.self_ty {
            syn::Type::Path(p) => p
                .path
                .segments
                .last()
                .map_or(FnOwner::Macro, |s| FnOwner::Type(s.ident.to_string())),
            _ => FnOwner::Macro,
        },
        Ok(Item::Macro(_)) => FnOwner::Macro,
        _ => FnOwner::Module,
    }
}

/// Names `toks` gives to types and functions that have another name
fn renames(toks: &[Tok], out: &mut BTreeSet<String>) {
    for i in 0..toks.len() {
        if let Some(end) = past_import(toks, i) {
            out.extend((i..end).filter_map(|j| {
                ident_at(toks, j).filter(|(s, _)| *s == "as")?;
                ident_at(toks, j + 1).map(|(s, _)| s.to_owned())
            }));
        }
        if ident_at(toks, i).is_some_and(|(s, _)| s == "type")
            && let Some((name, _)) = ident_at(toks, i + 1)
        {
            out.insert(name.to_owned());
        }
    }
}

/// Whether the code of the file at `path` names `name`, tests included
fn file_names(path: &Path, name: &str) -> bool {
    let Some(ts) = fs::read_to_string(path)
        .ok()
        .and_then(|text| text.parse::<TokenStream>().ok())
    else {
        return false;
    };
    let mut toks = Vec::new();
    flatten(ts, &mut toks, true);
    (0..toks.len()).any(|i| ident_at(&toks, i).is_some_and(|(s, _)| s == name))
}

/// Reports each `pub fn` of [`REACHABLE_CRATES`] that no production code reaches. A use inside
/// a `pub fn` of those crates counts only once that function is itself reached
fn check_reachable(root: &Path, found: &mut Found) {
    let mut fns: Vec<PublicFn> = Vec::new();
    let mut names = TypeNames::default();
    let mut live = BTreeSet::new();
    for crate_dir in REACHABLE_CRATES {
        let src = root.join(crate_dir).join("src");
        if crate_roots(&src).is_empty() {
            found.at_path(
                RuleKind::MissingSource,
                &rel(root, &src),
                None,
                "has no lib.rs or main.rs, so the unreached-function rule reads nothing; update \
                 REACHABLE_CRATES in xtask/src/arch.rs if the crate moved"
                    .to_owned(),
            );
        }
    }
    for src in workspace_sources(root, "unreached-function", found) {
        let dir = src.parent().map(|p| rel(root, p)).unwrap_or_default();
        let checked = REACHABLE_CRATES.iter().find(|c| dir == Path::new(c));
        for (path, streams) in production_tokens(root, &src, Omit::TestsAndProofs, found) {
            for ts in streams {
                let owner = fn_owner(&ts);
                let this = match &owner {
                    FnOwner::Type(ty) => Some(ty.as_str()),
                    FnOwner::Module | FnOwner::Macro => None,
                };
                let mut toks = Vec::new();
                flatten(ts, &mut toks, true);
                renames(&toks, &mut names.renamed);
                let mut from = 0;
                for (span, at) in checked.map(|_| public_fns(&toks)).unwrap_or_default() {
                    fn_uses(&toks[from..span.start], this, &mut live);
                    from = span.end;
                    let mut uses = BTreeSet::new();
                    fn_uses(&toks[at + 1..span.end], this, &mut uses);
                    if let (Some(crate_dir), Some((name, line))) = (checked, ident_at(&toks, at)) {
                        fns.push(PublicFn {
                            crate_dir,
                            path: path.clone(),
                            line,
                            name: name.to_owned(),
                            owner: owner.clone(),
                            uses,
                        });
                    }
                }
                fn_uses(&toks[from..], this, &mut live);
            }
        }
    }
    names.owners = fns
        .iter()
        .filter_map(|f| match &f.owner {
            FnOwner::Type(ty) => Some(ty.clone()),
            FnOwner::Module | FnOwner::Macro => None,
        })
        .collect();

    let mut reached_fns: Vec<PublicFn> = Vec::new();
    let mut work: Vec<FnUse> = live.iter().cloned().collect();
    while let Some(used) = work.pop() {
        let (reached, rest): (Vec<_>, Vec<_>) =
            fns.into_iter().partition(|f| names.can_name(&used, f));
        fns = rest;
        for next in reached.iter().flat_map(|f| &f.uses) {
            if live.insert(next.clone()) {
                work.push(next.clone());
            }
        }
        reached_fns.extend(reached);
    }
    let mut unreached: BTreeMap<(&'static str, PathBuf), Vec<PublicFn>> = BTreeMap::new();
    for helper in TEST_HELPERS {
        let is_helper = |f: &PublicFn| f.to_string() == helper.function;
        let stale = if reached_fns.iter().any(is_helper) {
            "production code reaches it"
        } else if let Some(at) = fns.iter().position(is_helper) {
            let f = fns.remove(at);
            if file_names(&root.join(helper.used_by), &f.name) {
                continue;
            }
            "this file does not name it, so delete the function too"
        } else {
            "no checked crate defines it"
        };
        found.at_path(
            RuleKind::StaleTestHelper {
                function: helper.function,
            },
            Path::new(helper.used_by),
            None,
            format!(
                "remove the entry for `{}` from TEST_HELPERS in xtask/src/arch.rs: {stale}",
                helper.function
            ),
        );
    }
    for f in fns {
        unreached
            .entry((f.crate_dir, f.path.clone()))
            .or_default()
            .push(f);
    }
    for ((crate_dir, path), fns) in unreached {
        let named: Vec<String> = fns.iter().map(|f| format!("`{f}`")).collect();
        let reason = format!(
            "no production code reaches {}; delete each with its tests and proofs, or make \
             production call it instead of its own copy of the rule",
            named.join(", ")
        );
        for f in fns {
            found.at_path(
                RuleKind::UnreachedFunction { crate_dir },
                &path,
                Some(f.line),
                reason.clone(),
            );
        }
    }
}

/// The integration tests' source roots: the CLI's, then each crate's that has one
fn test_sources(root: &Path, found: &mut Found) -> Vec<PathBuf> {
    let mut dirs = vec![root.join("tests")];
    match fs::read_dir(root.join("crates")) {
        Ok(entries) => dirs.extend(
            entries
                .flatten()
                .map(|entry| entry.path().join("tests"))
                .filter(|tests| tests.is_dir()),
        ),
        Err(e) => found.at_path(
            RuleKind::MissingSource,
            Path::new("crates"),
            None,
            format!("cannot list the crates, so the test-binary rule reads none: {e}"),
        ),
    }
    let mut files = Vec::new();
    for dir in dirs {
        if let Err(e) = rust_files(&dir, &mut files) {
            found.at_path(
                RuleKind::MissingSource,
                &rel(root, &dir),
                None,
                format!("cannot list it, so the test-binary rule reads no test there: {e}"),
            );
        }
    }
    files.sort();
    files
}

/// One function of a test file, by its tokens
struct TestFn<'a> {
    name: &'a str,
    line: usize,
    returns: &'a [Tok],
    body: &'a [Tok],
}

impl TestFn<'_> {
    fn returns_option(&self) -> bool {
        has_ident(self.returns, &["Option"])
    }

    /// Whether it returns a path or command, rather than what running one gave
    fn returns_optional_path(&self) -> bool {
        let paths = ["PathBuf", "Path", "OsString", "OsStr", "Command"];
        self.returns_option() && has_ident(self.returns, &paths)
    }
}

/// Past the group that opens at `toks[open]`
fn group_end(toks: &[Tok], open: usize) -> usize {
    let mut depth = 0usize;
    for (i, t) in toks.iter().enumerate().skip(open) {
        match t {
            Tok::Open(_) => depth += 1,
            Tok::Close => {
                depth -= 1;
                if depth == 0 {
                    return i + 1;
                }
            }
            _ => {}
        }
    }
    toks.len()
}

/// The first place at or after `from`, outside any nested group, where `stop` holds
fn at_level(toks: &[Tok], from: usize, stop: impl Fn(usize) -> bool) -> Option<usize> {
    let mut i = from;
    while i < toks.len() {
        if stop(i) {
            return Some(i);
        }
        match toks[i] {
            Tok::Open(_) => i = group_end(toks, i),
            Tok::Close => return None,
            _ => i += 1,
        }
    }
    None
}

fn brace_at(toks: &[Tok], i: usize) -> bool {
    matches!(toks.get(i), Some(Tok::Open(Delimiter::Brace)))
}

fn has_ident(toks: &[Tok], names: &[&str]) -> bool {
    toks.iter()
        .any(|t| matches!(t, Tok::Ident(s, _) if names.contains(&s.as_str())))
}

/// Every function with a body, nested ones included
fn test_fns(toks: &[Tok]) -> Vec<TestFn<'_>> {
    (0..toks.len())
        .filter_map(|i| {
            ident_at(toks, i).filter(|(s, _)| *s == "fn")?;
            let (name, line) = ident_at(toks, i + 1)?;
            let open = at_level(toks, i + 2, |j| brace_at(toks, j) || punct_at(toks, j, ';'))
                .filter(|&j| brace_at(toks, j))?;
            let arrow = at_level(toks, i + 2, |j| {
                j >= open || (punct_at(toks, j, '-') && punct_at(toks, j + 1, '>'))
            })?;
            let returns = at_level(toks, arrow, |j| {
                j >= open || ident_at(toks, j).is_some_and(|(s, _)| s == "where")
            })?;
            Some(TestFn {
                name,
                line,
                returns: &toks[arrow..returns],
                body: &toks[open..group_end(toks, open)],
            })
        })
        .collect()
}

/// The `/`-separated components of a string literal
fn components(lit: &str) -> Vec<String> {
    literal_text(lit)
        .map(|text| text.split(['/', '\\']).map(str::to_owned).collect())
        .unwrap_or_default()
}

/// Whether `component` is one of [`TEST_BINARIES`], with or without an executable suffix
fn is_test_binary(component: &str) -> bool {
    let name = component
        .strip_suffix(".exe")
        .or_else(|| component.strip_suffix("{}"))
        .unwrap_or(component);
    TEST_BINARIES.contains(&name)
}

/// The lines where `CARGO_BIN_EXE_*` is named, with whether `env!` names it
fn bin_exe_lines(toks: &[Tok]) -> Vec<(usize, bool)> {
    toks.iter()
        .enumerate()
        .filter_map(|(i, t)| {
            let Tok::Lit(lit, line) = t else { return None };
            if !literal_text(lit)?.starts_with("CARGO_BIN_EXE_") {
                return None;
            }
            let by_env = i >= 3
                && ident_at(toks, i - 3).is_some_and(|(s, _)| s == "env")
                && punct_at(toks, i - 2, '!')
                && matches!(toks[i - 1], Tok::Open(_));
            Some((*line, by_env))
        })
        .collect()
}

/// The line where `body` names a test binary in a build directory, in one path or across the
/// parts it joins
fn build_directory_line(body: &[Tok]) -> Option<usize> {
    let mut profile = false;
    let mut binary = None;
    for t in body {
        let Tok::Lit(lit, line) = t else { continue };
        let parts = components(lit);
        profile |= parts.iter().any(|p| p == "release" || p == "debug")
            || parts.iter().any(|p| p == "target") && parts.iter().any(|p| p.starts_with('{'));
        if binary.is_none() && parts.last().is_some_and(|p| is_test_binary(p)) {
            binary = Some(*line);
        }
    }
    binary.filter(|_| profile)
}

/// Whether `toks` name a test binary: its Cargo variable, a helper that finds it, or a
/// variable bound to either
fn names_binary(toks: &[Tok], helpers: &BTreeSet<String>, locals: &BTreeSet<&str>) -> bool {
    !bin_exe_lines(toks).is_empty()
        || (0..toks.len()).any(|i| {
            ident_at(toks, i).is_some_and(|(s, _)| {
                locals.contains(s) || (helpers.contains(s) && paren_at(toks, i + 1))
            })
        })
}

/// What tells whether a path or a lookup has a binary
const PRESENCE_TESTS: &[&str] = &[
    "exists",
    "try_exists",
    "is_file",
    "metadata",
    "is_some",
    "is_none",
    "is_ok",
    "is_err",
];

/// Whether `toks` start a process, whose result says more than whether its binary exists
fn runs_process(toks: &[Tok]) -> bool {
    has_ident(toks, &["Command", "output", "status", "spawn"])
}

/// Whether `toks` are a started process's own `Result`, which fails when its binary is missing
fn is_start_result(toks: &[Tok]) -> bool {
    matches!(
        toks,
        [.., Tok::Punct('.', _), Tok::Ident(start, _), Tok::Open(Delimiter::Parenthesis), Tok::Close]
            if matches!(start.as_str(), "output" | "status" | "spawn")
    )
}

/// The lines where `body` returns because a test binary is missing
fn skip_lines(body: &[Tok], helpers: &BTreeSet<String>) -> Vec<usize> {
    let returns = |open: usize| has_ident(&body[open..group_end(body, open)], &["return"]);
    let mut locals = BTreeSet::new();
    let mut lines = Vec::new();
    for i in 0..body.len() {
        let Some((keyword, line)) = ident_at(body, i) else {
            continue;
        };
        match keyword {
            // `if let` and `while let` bind in their condition, read below
            "let" if !matches!(&body[i - 1], Tok::Ident(s, _) if s == "if" || s == "while") => {
                let Some(assign) = at_level(body, i + 1, |j| {
                    punct_at(body, j, '=') || punct_at(body, j, ';')
                })
                .filter(|&j| punct_at(body, j, '=')) else {
                    continue;
                };
                let end = at_level(body, assign, |j| punct_at(body, j, ';')).unwrap_or(body.len());
                let otherwise = at_level(body, assign, |j| {
                    j >= end
                        || (ident_at(body, j).is_some_and(|(s, _)| s == "else")
                            && brace_at(body, j + 1)
                            && group_end(body, j + 1) == end)
                })
                .filter(|&j| j < end);
                let value = &body[assign..otherwise.unwrap_or(end)];
                if !names_binary(value, helpers, &locals) {
                    continue;
                }
                let runs = runs_process(value);
                if let Some(at) = otherwise
                    && (!runs || is_start_result(value))
                    && returns(at + 1)
                {
                    lines.push(line);
                }
                if runs {
                    continue;
                }
                let named = body[i + 1..assign].iter().filter_map(|t| match t {
                    Tok::Ident(s, _) => Some(s.as_str()),
                    _ => None,
                });
                locals.extend(named.filter(|s| {
                    s.starts_with(|c: char| c.is_ascii_lowercase()) && *s != "mut" && *s != "ref"
                }));
            }
            "if" | "match" => {
                let Some(open) = at_level(body, i + 1, |j| brace_at(body, j)) else {
                    continue;
                };
                let subject = &body[i + 1..open];
                let looked_up = (0..subject.len()).any(|j| {
                    ident_at(subject, j).is_some_and(|(s, _)| helpers.contains(s))
                        && paren_at(subject, j + 1)
                });
                let tested = has_ident(subject, PRESENCE_TESTS) || is_start_result(subject);
                if !looked_up && !(tested && names_binary(subject, helpers, &locals)) {
                    continue;
                }
                let end = group_end(body, open);
                let otherwise = ident_at(body, end).is_some_and(|(s, _)| s == "else")
                    && brace_at(body, end + 1)
                    && returns(end + 1);
                if returns(open) || otherwise {
                    lines.push(line);
                }
            }
            _ => {}
        }
    }
    lines
}

fn check_test_binaries(root: &Path, found: &mut Found) {
    let files: Vec<(PathBuf, Vec<Tok>)> = test_sources(root, found)
        .into_iter()
        .filter_map(|path| {
            let (_, file) = parse(root, &path, found)?;
            let mut toks = Vec::new();
            flatten(file.into_token_stream(), &mut toks, true);
            Some((rel(root, &path), toks))
        })
        .collect();
    if files.is_empty() {
        found.at_path(
            RuleKind::MissingSource,
            Path::new("tests"),
            None,
            "has no test, so the test-binary rule reads nothing; update test_sources in \
             xtask/src/arch.rs if the tests moved"
                .to_owned(),
        );
    }

    let mut hit = |how: OptionalBinary, path: &Path, line: usize| {
        found.at_path(
            RuleKind::OptionalTestBinary(how),
            path,
            Some(line),
            how.why().to_owned(),
        );
    };
    let mut helpers = BTreeSet::new();
    for (path, toks) in &files {
        for (line, by_env) in bin_exe_lines(toks) {
            if !by_env {
                hit(OptionalBinary::RuntimeVariable, path, line);
            }
        }
        for f in test_fns(toks) {
            let directory = build_directory_line(f.body);
            if let Some(line) = directory {
                hit(OptionalBinary::BuildDirectory, path, line);
            }
            let at_run_time = bin_exe_lines(f.body).iter().any(|(_, by_env)| !by_env);
            if f.returns_option() && (directory.is_some() || at_run_time) {
                helpers.insert(f.name.to_owned());
            }
        }
    }
    // a helper can wrap another
    loop {
        let known = helpers.len();
        for f in files.iter().flat_map(|(_, toks)| test_fns(toks)) {
            if f.returns_optional_path() && names_binary(f.body, &helpers, &BTreeSet::new()) {
                helpers.insert(f.name.to_owned());
            }
        }
        if helpers.len() == known {
            break;
        }
    }
    for (path, toks) in &files {
        for f in test_fns(toks) {
            if f.returns_option() && helpers.contains(f.name) {
                hit(OptionalBinary::OptionalHelper, path, f.line);
            }
        }
    }
    for (path, toks) in &files {
        for f in test_fns(toks) {
            for line in skip_lines(f.body, &helpers) {
                hit(OptionalBinary::SkippedTest, path, line);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tempfile::TempDir;

    /// The crates the rules name, with only edges the layering allows
    fn clean_deps() -> WorkspaceDeps {
        let mut deps = WorkspaceDeps::default();
        for (from, to) in [
            ("warpspec-intern", "warpspec-value"),
            ("warpspec-sema", "warpspec-syntax"),
            ("warpspec-interp", "warpspec-value"),
            ("warpspec-interp", "warpspec-sema"),
            ("warpspec-lir", "warpspec-abi"),
            ("warpspec-gen", "warpspec-value"),
            ("warpspec-gen", "warpspec-lir"),
            ("warpspec-gen", "warpspec-sema"),
            ("warpspec-cranelift", "warpspec-lir"),
            ("warpspec-ptx", "warpspec-lir"),
            ("warpspec-host", "warpspec-intern"),
            ("warpspec-tlc-value", "warpspec-value"),
            ("warpspec-tlc-value", "warpspec-sema"),
            ("warpspec-interp", "warpspec-tlc-value"),
            ("warpspec-interp", "warpspec-abi"),
            ("warpspec", "warpspec-gen"),
        ] {
            deps.add_edge(from, to, DepKind::Normal);
        }
        for leaf in [
            "warpspec-value",
            "warpspec-modules",
            "warpspec-syntax",
            "warpspec-abi",
            "warpspec-cachefile",
            "warpspec-cuda",
            "warpspec-gpu",
            "warpspec-metal",
            "warpspec-pcal",
            "warpspec-store",
            "warpspec-tableau",
            "warpspec-trace",
        ] {
            deps.add_crate(leaf);
        }
        // tests may build models through the generator without layering the crate on it
        deps.add_edge("warpspec-lir", "warpspec-gen", DepKind::Dev);
        deps
    }

    const ABI_ROOT: &str = "pub mod trace_recovery;\npub mod helpers;\n";

    /// A checkout with sources that break no rule
    struct Fixture {
        dir: TempDir,
    }

    impl Fixture {
        fn clean() -> Self {
            let f = Fixture {
                dir: tempfile::tempdir().unwrap(),
            };
            f.write("AGENTS.md", "See `src/dispatch.rs`.");
            f.write("xtask/src/lib.rs", "pub mod completion; pub mod bench;");
            f.write("xtask/src/completion.rs", "pub enum Completion {}");
            f.write("xtask/src/bench.rs", "pub fn bench() {}");
            f.write(
                "crates/gen/src/lib.rs",
                r#"
                //! Mentions of Feedback, StoredSets, OriginTree, thread_local! and
                //! ExprKind::Runtime in comments never match
                mod pipeline;
                mod builder;
                /// `temp::refs` in a doc comment does not match either
                pub fn note() -> &'static str {
                    "Feedback StoredSets GlobalNorm thread_local! temp::refs Cx"
                }
                "#,
            );
            f.write(
                "crates/gen/src/pipeline.rs",
                r#"
                pub struct Slot { pub label: String, pub body: crate::builder::Core }
                pub struct Model { pub slots: Vec<Slot> }
                pub struct VerifiedModel<P> { pub model: Model, pub purpose: P }
                "#,
            );
            f.write(
                "crates/gen/src/builder.rs",
                r#"
                pub mod temp;
                pub struct Cx { pub depth: usize }
                pub struct Core { pub ops: Vec<ExprKind> }
                pub enum ExprKind { Const(u64), Call(Box<ExprKind>) }
                pub fn builder(cx: &mut Cx) -> Core { cx.depth += 1; Core { ops: vec![] } }
                "#,
            );
            f.write(
                "crates/gen/src/builder/temp.rs",
                r#"
                pub struct Temp(pub usize);
                impl Temp { pub fn next(self) -> Temp { Temp(self.0 + 1) } }
                pub fn renumber(ts: &[Temp]) -> Vec<Temp> { ts.iter().map(|t| Temp(t.0)).collect() }
                "#,
            );
            f.write(
                "crates/intern/src/lib.rs",
                "mod arena;\npub use warpspec_value::Value;\n",
            );
            f.write("crates/intern/src/arena.rs", "pub struct Arena;\n");
            for backend in BACKEND_CRATES {
                f.write(
                    &format!("{backend}/src/lib.rs"),
                    r#"
                    mod run;
                    // m.func("build") and OUTCOME_MASK in a comment never match
                    pub const NOTE: &str = "func(\"build\") COUNT_SHIFT";
                    #[cfg(test)]
                    mod tests {
                        fn walk(m: &Module) { let _ = m.func("build"); let _ = OUTCOME_MASK; }
                    }
                    "#,
                );
                f.write(
                    &format!("{backend}/src/run.rs"),
                    r#"
                    pub fn run(m: &Module) {
                        let succ = m.func("successors");
                        let traced = m.func("traced_successors");
                        let _ = (succ, traced, CSET_COUNT_SHIFT);
                    }
                    #[cfg(all(test, feature = "slow"))]
                    fn probe(m: &Module) { m.func("enabled"); }
                    "#,
                );
            }
            // the owners of each single-owner job, doing it, and other files asking only
            // whether there is anything to do
            f.write(
                "crates/tlc-value/src/lib.rs",
                "pub mod order;\npub mod list;\n",
            );
            f.write(
                "crates/tlc-value/src/order.rs",
                r#"
                pub struct NormFlag(bool);
                pub enum Order { Written(NormFlag), Sorted }
                impl Order {
                    pub(crate) fn is_written(&self) -> bool { matches!(self, Order::Written(_)) }
                }
                pub(crate) fn mark_normalized(o: &Order) -> bool { o.is_written() }
                pub(crate) fn settle(v: u8) -> u8 { v }
                pub(crate) fn settle_listed(v: u8) -> u8 { settle(v) }
                "#,
            );
            f.write(
                "crates/tlc-value/src/list.rs",
                r#"
                /// Order::Written, NormFlag and mark_normalized in a doc comment never match
                pub(crate) fn written(o: &crate::order::Order) -> bool { o.is_written() }
                pub const NOTE: &str = "Order::Written NormFlag";
                "#,
            );
            f.write(
                "crates/interp/src/lib.rs",
                r#"
                mod check;
                mod diag;
                mod eval;
                mod finalize;
                mod fingerprint;
                mod host;
                mod load;
                #[cfg(test)]
                mod tests {
                    fn probe() { println!("{:?}", std::env::var("X")); }
                }
                "#,
            );
            f.write(
                "crates/interp/src/eval.rs",
                "pub mod call;\nmod node;\nmod startup;\n",
            );
            f.write("crates/interp/src/eval/node.rs", "pub fn eval() {}\n");
            f.write("crates/interp/src/eval/startup.rs", "pub fn compute() {}\n");
            f.write(
                "crates/interp/src/eval/call.rs",
                "pub fn call_global(id: u32) -> u32 { if id > 0 { call_global(id - 1) } else { 0 } }\n",
            );
            f.write(
                "crates/interp/src/finalize.rs",
                r#"
                pub fn finalize(plan: &crate::Plan) -> u32 {
                    let alias = plan.alias.map(crate::eval::call::call_global);
                    let posts: Vec<u32> = plan.postconditions.iter().map(|p| *p).collect();
                    alias.unwrap_or(0) + posts.len() as u32
                }
                "#,
            );
            f.write(
                "crates/interp/src/fingerprint.rs",
                r#"
                use warpspec_tlc_value::order;
                pub fn key(plan: &crate::Plan, v: u8) -> u8 {
                    match &plan.view { Some(_) => order::settle(v), None => order::settle_listed(v) }
                }
                "#,
            );
            f.write(
                "crates/interp/src/host.rs",
                r#"
                use std::fs;
                pub fn read(p: &str) -> String { eprintln!("reading {p}"); fs::read_to_string(p).unwrap() }
                "#,
            );
            f.write("crates/interp/src/load.rs", "mod modules;\n");
            f.write(
                "crates/interp/src/load/modules.rs",
                "pub fn spec(p: &str) -> String { std::fs::read_to_string(p).unwrap() }\n",
            );
            f.write(
                "crates/interp/src/diag.rs",
                "pub fn dump(p: &str) { std::fs::write(p, \"\").unwrap() }\n",
            );
            f.write("crates/interp/src/eval/levels.rs", "pub fn enter() {}\n");
            f.write(
                "crates/interp/src/check.rs",
                r#"
                // plan.view.clone(), call_global and println! in a comment never match
                pub fn shape(plan: &crate::Plan, env: &crate::Env) -> bool {
                    plan.view.is_some()
                        || plan.alias.is_none()
                        || !plan.postconditions.is_empty()
                        || env.vars.len() > 1
                }
                "#,
            );
            f.write(
                "src/main.rs",
                "mod dispatch;\nmod interp;\nmod report;\nmod runner;\nfn main() {}\n",
            );
            f.write(
                "src/runner.rs",
                r#"
                pub mod jit;
                pub mod native;
                pub fn receive(r: &R, b: &[u8]) -> E {
                    let _ = warpspec_host::EXIT_REQUEST_ENV;
                    HostExit::admit(ExitClaim::decode(b, r))
                }
                "#,
            );
            f.write(
                "src/runner/native.rs",
                "pub fn search(r: &R) -> E { model_abi::claim_alone(r) }\n",
            );
            f.write(
                "src/runner/jit.rs",
                r#"
                pub fn table() -> T { T { successors: Some(successors) } }
                fn successors(m: &M) { m.traced.walk(1) }
                "#,
            );
            f.write("src/report.rs", "pub mod transcript;\n");
            f.write(
                "src/report/transcript.rs",
                r#"
                pub struct Report { pub prints: Vec<String> }
                impl Report {
                    pub fn push(&mut self, lines: Vec<String>) { self.prints.extend(lines); }
                }
                "#,
            );
            f.write(
                "src/interp.rs",
                "pub fn count(r: &crate::report::transcript::Report) -> usize { r.prints.len() }\n",
            );
            f.write("crates/abi/src/lib.rs", ABI_ROOT);
            let mut helpers = String::new();
            let mut users: BTreeMap<&str, String> = BTreeMap::new();
            for TestHelper { function, used_by } in TEST_HELPERS {
                helpers.push_str(&match function.split_once("::") {
                    Some((ty, name)) => format!("impl {ty} {{ pub fn {name}(&self) {{}} }}\n"),
                    None => format!("pub fn {function}() {{}}\n"),
                });
                users
                    .entry(used_by)
                    .or_default()
                    .push_str(&format!("fn t() {{ {function}(); }}\n"));
            }
            f.write("crates/abi/src/helpers.rs", &helpers);
            for (path, text) in &users {
                f.write(path, text);
            }
            f.write(
                "crates/abi/src/trace_recovery.rs",
                "pub enum BuildOutcome {}",
            );
            f.write("src/dispatch.rs", "pub fn run() {}\n");
            f.write(
                "tests/check.rs",
                r#"
                #[test]
                fn runs() {
                    let out = Command::new(env!("CARGO_BIN_EXE_warpspec")).output().unwrap();
                    assert!(out.status.success());
                }
                "#,
            );
            f
        }

        fn root(&self) -> &Path {
            self.dir.path()
        }

        fn write(&self, rel: &str, text: &str) {
            let path = self.root().join(rel);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }

        fn append(&self, rel: &str, text: &str) {
            let path = self.root().join(rel);
            let mut cur = fs::read_to_string(&path).unwrap();
            cur.push('\n');
            cur.push_str(text);
            fs::write(path, cur).unwrap();
        }

        fn check(&self, deps: &WorkspaceDeps) -> ArchReport {
            check_workspace(self.root(), deps)
        }

        fn kinds(&self) -> BTreeSet<RuleKind> {
            self.check(&clean_deps()).kinds()
        }
    }

    fn only(kind: RuleKind) -> BTreeSet<RuleKind> {
        BTreeSet::from([kind])
    }

    #[test]
    fn clean_workspace_passes() {
        let f = Fixture::clean();
        let report = f.check(&clean_deps());
        assert!(report.is_clean(), "{report}");
        assert_eq!(report.to_string(), "check-arch: no violations\n");
    }

    #[test]
    fn deleted_compiler_paths_fail() {
        for module in [
            "stage",
            "const_eval",
            "rt",
            "compile",
            "direct_lir",
            "emit",
            "frontend",
            "shadow",
            "sym",
            "liveness",
        ] {
            let f = Fixture::clean();
            f.write(&format!("crates/gen/src/{module}.rs"), "");
            assert_eq!(
                f.kinds(),
                only(RuleKind::RetiredModule {
                    crate_dir: "crates/gen",
                    module
                }),
                "{module}"
            );
        }
    }

    #[test]
    fn inline_unit_tests_in_gen_crate_root_remain_allowed() {
        let f = Fixture::clean();
        f.write(
            "crates/gen/src/lib.rs",
            "#[cfg(test)]\nmod tests {\n    #[test]\n    fn ok() {}\n}\n",
        );
        let report = f.check(&clean_deps());
        assert!(report.is_clean(), "{report}");
    }

    #[test]
    fn generator_and_interner_reject_heap_values_in_all_dependency_kinds() {
        let f = Fixture::clean();
        for from in ["warpspec-gen", "warpspec-intern"] {
            for kind in [DepKind::Normal, DepKind::Build, DepKind::Dev] {
                let mut deps = clean_deps();
                let to = "warpspec-tlc-value";
                deps.add_edge(from, to, kind);
                assert_eq!(
                    f.check(&deps).kinds(),
                    if kind.is_production() {
                        BTreeSet::from([
                            RuleKind::ForbiddenDependency { from, to },
                            RuleKind::UnlistedDependency,
                        ])
                    } else {
                        only(RuleKind::ForbiddenDependency { from, to })
                    },
                    "{from} {kind:?}"
                );
            }
        }
    }

    #[test]
    fn each_forbidden_edge_fails() {
        let f = Fixture::clean();
        for rule in FORBIDDEN_EDGES {
            for &to in rule.to {
                let mut deps = clean_deps();
                deps.add_edge(rule.from, to, DepKind::Normal);
                let report = f.check(&deps);
                let kinds = report.kinds();
                let expected = RuleKind::ForbiddenDependency {
                    from: rule.from,
                    to,
                };
                assert!(kinds.contains(&expected), "{} -> {to}: {report}", rule.from);
                // the direct edge also violates its layer policy, while upstream crates
                // can gain forbidden paths
                assert!(kinds.contains(&RuleKind::UnlistedDependency));
                assert!(
                    kinds.iter().all(|k| matches!(
                        k,
                        RuleKind::ForbiddenDependency { .. } | RuleKind::UnlistedDependency
                    )),
                    "{} -> {to}: {report}",
                    rule.from
                );
                let v = report
                    .violations()
                    .iter()
                    .find(|v| v.rule == expected)
                    .unwrap();
                assert_eq!(v.at, Location::Crate(rule.from.to_owned()));
            }
        }
    }

    #[test]
    fn transitive_and_build_edges_fail_and_dev_edges_do_not() {
        let f = Fixture::clean();
        let mut deps = clean_deps();
        deps.add_edge("warpspec-value", "warpspec-modules", DepKind::Normal);
        deps.add_edge("warpspec-modules", "warpspec-cranelift", DepKind::Build);
        let report = f.check(&deps);
        // warpspec-interp and warpspec-tlc-value reach the backend through warpspec-value, and
        // the backend's own warpspec-lir comes along
        let forbidden = |from, to| RuleKind::ForbiddenDependency { from, to };
        assert_eq!(
            report.kinds(),
            BTreeSet::from([
                RuleKind::UnlistedDependency,
                forbidden("warpspec-value", "warpspec-cranelift"),
                forbidden("warpspec-value", "warpspec-lir"),
                forbidden("warpspec-interp", "warpspec-cranelift"),
                forbidden("warpspec-interp", "warpspec-lir"),
                forbidden("warpspec-tlc-value", "warpspec-cranelift"),
                forbidden("warpspec-tlc-value", "warpspec-lir"),
            ]),
            "{report}"
        );
        let v = report
            .violations()
            .iter()
            .find(|v| v.rule == forbidden("warpspec-value", "warpspec-cranelift"))
            .unwrap();
        assert!(
            v.reason
                .contains("through warpspec-value -> warpspec-modules -> warpspec-cranelift;"),
            "{report}"
        );

        let mut deps = clean_deps();
        deps.add_edge("warpspec-interp", "warpspec-gen", DepKind::Dev);
        deps.add_edge("warpspec-value", "warpspec-gen", DepKind::Dev);
        assert!(f.check(&deps).is_clean());
    }

    #[test]
    fn missing_required_edge_fails() {
        let f = Fixture::clean();
        let expected = only(RuleKind::MissingDependency {
            from: "warpspec-intern",
            to: "warpspec-value",
        });
        let mut deps = clean_deps();
        deps.remove_edge("warpspec-intern", "warpspec-value");
        assert_eq!(f.check(&deps).kinds(), expected);
        // a dev-dependency does not make the arena use warpspec-value's values
        deps.add_edge("warpspec-intern", "warpspec-value", DepKind::Dev);
        assert_eq!(f.check(&deps).kinds(), expected);
        // nor does a build-dependency, which only the build script sees
        deps.add_edge("warpspec-intern", "warpspec-value", DepKind::Build);
        assert_eq!(
            f.check(&deps).kinds(),
            expected
                .into_iter()
                .chain([RuleKind::UnlistedDependency])
                .collect()
        );
        deps.remove_edge("warpspec-intern", "warpspec-value");
        deps.add_edge("warpspec-intern", "warpspec-value", DepKind::Normal);
        assert!(f.check(&deps).is_clean());
    }

    #[test]
    fn renamed_crate_fails_instead_of_passing_silently() {
        let f = Fixture::clean();
        let mut deps = clean_deps();
        deps.remove_crate("warpspec-ptx");
        assert_eq!(
            f.check(&deps).kinds(),
            only(RuleKind::UnknownCrate {
                name: "warpspec-ptx"
            })
        );
    }

    #[test]
    fn metadata_parses_each_dependency_kind() {
        let json = r#"{"packages":[
            {"name":"warpspec-intern","version":"0.5.0","dependencies":[
                {"name":"warpspec-value","kind":null,"path":"/x"},
                {"name":"cc","kind":"build"},
                {"name":"warpspec-gen","kind":"dev"}]},
            {"name":"warpspec-value","dependencies":[]}],
            "workspace_members":[]}"#;
        let deps = WorkspaceDeps::from_metadata(json).unwrap();
        let mut expected = WorkspaceDeps::default();
        expected
            .add_edge("warpspec-intern", "warpspec-value", DepKind::Normal)
            .add_edge("warpspec-intern", "cc", DepKind::Build)
            .add_edge("warpspec-intern", "warpspec-gen", DepKind::Dev)
            .add_crate("warpspec-value");
        assert_eq!(deps, expected);
        assert!(deps.has_production_edge("warpspec-intern", "cc"));
        assert!(!deps.has_production_edge("warpspec-intern", "warpspec-gen"));

        let odd = r#"{"packages":[{"name":"a","dependencies":[{"name":"b","kind":"weird"}]}]}"#;
        assert!(WorkspaceDeps::from_metadata(odd).is_err());
    }

    #[test]
    fn load_reads_cargo_metadata_of_each_manifest() {
        let dir = tempfile::tempdir().unwrap();
        let write = |rel: &str, text: &str| {
            let path = dir.path().join(rel);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        };
        let package = |name: &str, deps: &str| {
            format!(
                "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n{deps}"
            )
        };
        write(
            "Cargo.toml",
            "[workspace]\nresolver = \"3\"\nmembers = [\"crates/value\", \"crates/intern\"]\n\
             exclude = [\"crates/host\"]\n",
        );
        write("crates/value/Cargo.toml", &package("warpspec-value", ""));
        write("crates/value/src/lib.rs", "");
        write(
            "crates/intern/Cargo.toml",
            &package(
                "warpspec-intern",
                "[dependencies]\nwarpspec-value = { path = \"../value\" }\n\n\
                 [dev-dependencies]\nwarpspec-host = { path = \"../host\" }\n",
            ),
        );
        write("crates/intern/src/lib.rs", "");
        write(
            "crates/host/Cargo.toml",
            &format!(
                "{}\n[workspace]\n",
                package(
                    "warpspec-host",
                    "[dependencies]\nwarpspec-intern = { path = \"../intern\" }\n"
                )
            ),
        );
        write("crates/host/src/lib.rs", "");

        let deps = WorkspaceDeps::load(dir.path()).unwrap();
        let mut expected = WorkspaceDeps::default();
        expected
            .add_edge("warpspec-intern", "warpspec-value", DepKind::Normal)
            .add_edge("warpspec-intern", "warpspec-host", DepKind::Dev)
            .add_edge("warpspec-host", "warpspec-intern", DepKind::Normal)
            .add_crate("warpspec-value");
        assert_eq!(deps, expected);
    }

    #[test]
    fn each_retired_module_fails_by_file_directory_or_declaration() {
        for retired in RETIRED_MODULES {
            let expected = only(RuleKind::RetiredModule {
                crate_dir: retired.crate_dir,
                module: retired.module,
            });
            let src = match retired.crate_dir {
                "." => "src".to_owned(),
                dir => format!("{dir}/src"),
            };
            // the CLI's crate root is its binary
            let crate_root = if retired.crate_dir == "." {
                "main.rs"
            } else {
                "lib.rs"
            };

            let f = Fixture::clean();
            f.write(&format!("{src}/{}.rs", retired.module), "pub fn x() {}\n");
            assert_eq!(f.kinds(), expected, "{} file", retired.module);

            let f = Fixture::clean();
            f.write(
                &format!("{src}/{}/mod.rs", retired.module),
                "pub fn x() {}\n",
            );
            assert_eq!(f.kinds(), expected, "{} directory", retired.module);

            // a `#[path]` relocation keeps the retired module's name
            let f = Fixture::clean();
            f.append(
                &format!("{src}/{crate_root}"),
                &format!("#[path = \"moved.rs\"]\nmod {};\n", retired.module),
            );
            f.write(&format!("{src}/moved.rs"), "pub fn x() {}\n");
            let report = f.check(&clean_deps());
            assert_eq!(report.kinds(), expected, "{} declaration", retired.module);
            assert_eq!(
                report.violations()[0].at,
                Location::Path(PathBuf::from(format!("{src}/{crate_root}")))
            );
        }
    }

    #[test]
    fn backend_slot_walks_fail_in_every_backend() {
        // every way a walker finds a slot function names it
        let forms = [
            "m.func(\"{}\")",
            "cx.get(r\"{}\")",
            "jit.ptr(\"{}\")",
            "m.funcs.iter().find(|f| f.name == \"{}\")",
            "Module::func(m, r#\"{}\"#)",
        ];
        for backend in BACKEND_CRATES {
            for (&slot, form) in SLOT_FUNCTIONS
                .iter()
                .flat_map(|s| forms.iter().map(move |f| (s, f)))
            {
                let lookup = form.replace("{}", slot);
                let f = Fixture::clean();
                f.append(
                    &format!("{backend}/src/run.rs"),
                    &format!("fn walk(m: &Module) {{ let _ = {lookup}; }}\n"),
                );
                let report = f.check(&clean_deps());
                assert_eq!(
                    report.kinds(),
                    only(RuleKind::BackendSlotWalk { slot }),
                    "{backend} {lookup}"
                );
                let v = &report.violations()[0];
                assert_eq!(
                    v.at,
                    Location::Path(PathBuf::from(format!("{backend}/src/run.rs")))
                );
                assert_eq!(v.lines, vec![10]);
            }
        }
    }

    #[test]
    fn backend_build_decodes_fail_in_every_backend() {
        for backend in BACKEND_CRATES {
            for &symbol in BUILD_DECODERS {
                let f = Fixture::clean();
                // a nested module behind a non-test cfg is still production code
                f.append(
                    &format!("{backend}/src/lib.rs"),
                    "#[cfg(feature = \"trace\")]\nmod trace;\n",
                );
                f.write(
                    &format!("{backend}/src/trace.rs"),
                    &format!("use warpspec_abi::{{FORK_SITE, {symbol}}};\n"),
                );
                assert_eq!(
                    f.kinds(),
                    only(RuleKind::BackendBuildDecode { symbol }),
                    "{backend} {symbol}"
                );
            }
        }
    }

    #[test]
    fn missing_backend_or_module_file_fails() {
        let f = Fixture::clean();
        fs::remove_dir_all(f.root().join("crates/cranelift")).unwrap();
        assert_eq!(f.kinds(), only(RuleKind::MissingSource));

        let f = Fixture::clean();
        f.append("crates/cuda/src/lib.rs", "mod gone;\n");
        let report = f.check(&clean_deps());
        assert_eq!(report.kinds(), only(RuleKind::MissingSource));
        assert_eq!(
            report.violations()[0].at,
            Location::Path(PathBuf::from("crates/cuda/src/gone/mod.rs"))
        );
    }

    fn legacy(l: Legacy) -> BTreeSet<RuleKind> {
        only(RuleKind::LegacyMechanism(l))
    }

    #[test]
    fn unknown_workspace_layer_fails() {
        let mut deps = clean_deps();
        deps.add_crate("new-package");
        assert_eq!(
            Fixture::clean().check(&deps).kinds(),
            only(RuleKind::UnclassifiedLayer)
        );
    }

    #[test]
    fn unlisted_workspace_edges_fail_by_kind() {
        let mut deps = clean_deps();
        for (kind, label, to) in [
            (DepKind::Normal, "normal", "warpspec-store"),
            (DepKind::Build, "build", "warpspec-value"),
        ] {
            deps.add_edge("warpspec-gen", to, kind);
            let report = Fixture::clean().check(&deps);
            assert_eq!(report.kinds(), only(RuleKind::UnlistedDependency));
            assert!(report.to_string().contains(&format!(
                "warpspec-gen has an unlisted {label} workspace dependency on {to}"
            )));
        }
    }

    #[test]
    fn duplicate_event_decoder_fails_but_consumers_pass() {
        let f = Fixture::clean();
        f.append(
            "crates/intern/src/arena.rs",
            "fn read() { BuildOutcome::of_event(tag, code, site); }",
        );
        assert!(f.check(&clean_deps()).is_clean());
        f.append(
            "crates/intern/src/arena.rs",
            "fn local(tag: u32) { match TracedBuild::from_wire(tag) { _ => () } }",
        );
        assert_eq!(
            f.kinds(),
            only(RuleKind::SingleOwner {
                job: "ordered-event"
            })
        );
    }

    #[test]
    fn history_imports_fail_even_when_renamed() {
        let f = Fixture::clean();
        f.append(
            "crates/gen/src/builder.rs",
            "use warpspec_tlc_value::JavaSetCache as Sets; struct r#NormalizationHistory(Sets);",
        );
        assert_eq!(
            f.kinds(),
            ["warpspec_tlc_value", "JavaSetCache", "NormalizationHistory"]
                .map(|name| RuleKind::LegacyMechanism(Legacy::HeapLattice(name)))
                .into()
        );
    }

    #[test]
    fn each_heap_lattice_fails() {
        for &lattice in HEAP_LATTICES {
            let f = Fixture::clean();
            f.append(
                "crates/gen/src/builder.rs",
                &format!("pub struct Cache {{ seen: Vec<{lattice}> }}\n"),
            );
            assert_eq!(f.kinds(), legacy(Legacy::HeapLattice(lattice)), "{lattice}");
        }
    }

    #[test]
    fn each_named_mechanism_fails() {
        let cases: &[(&str, &str, Legacy)] = &[
            (
                "crates/gen/src/pipeline.rs",
                "pub struct Meta { pub sets: crate::alias::StoredSets }\n",
                Legacy::StoredSets,
            ),
            (
                "crates/gen/src/builder.rs",
                "pub fn widen(fb: &mut Feedback) {}\n",
                Legacy::FeedbackRetry,
            ),
            (
                "crates/gen/src/builder.rs",
                "thread_local! { static DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) }; }\n",
                Legacy::ThreadLocal,
            ),
            (
                "crates/gen/src/builder.rs",
                "fn f(e: &ExprKind) -> bool { matches!(e, ExprKind::Runtime(..)) }\n",
                Legacy::RuntimeRustText,
            ),
            (
                "crates/gen/src/builder.rs",
                "fn g(code: &str) -> usize { temp::refs(code).count() }\n",
                Legacy::CodeTextScan,
            ),
            (
                "crates/gen/src/builder.rs",
                "use self::temp::{Temp, refs};\n",
                Legacy::CodeTextScan,
            ),
        ];
        for (file, text, expected) in cases {
            let f = Fixture::clean();
            f.append(file, text);
            assert_eq!(f.kinds(), legacy(*expected), "{text}");
        }
    }

    #[test]
    fn nested_use_tree_names_do_not_count_as_temp_refs() {
        let f = Fixture::clean();
        f.append(
            "crates/gen/src/builder.rs",
            "use self::temp::{Temp, other::refs};\n",
        );
        assert!(f.check(&clean_deps()).is_clean());
    }

    #[test]
    fn runtime_variant_definition_fails() {
        let f = Fixture::clean();
        f.write(
            "crates/gen/src/builder.rs",
            r#"
            pub mod temp;
            pub struct Cx { pub depth: usize }
            pub struct Core { pub ops: Vec<ExprKind> }
            pub enum ExprKind { Const(u64), Runtime(Box<str>) }
            "#,
        );
        let report = f.check(&clean_deps());
        assert_eq!(report.kinds(), legacy(Legacy::RuntimeRustText));
        assert_eq!(report.violations()[0].lines, vec![5]);
    }

    #[test]
    fn temp_helpers_over_code_text_fail() {
        for helper in [
            "pub fn is_temp(code: &str) -> bool { code.is_empty() }",
            "pub fn rename(code: String) -> String { code }",
            "impl Temp { pub fn of(code: &std::borrow::Cow<'_, str>) -> Option<Temp> { None } }",
        ] {
            let f = Fixture::clean();
            f.append("crates/gen/src/builder/temp.rs", &format!("{helper}\n"));
            assert_eq!(f.kinds(), legacy(Legacy::CodeTextScan), "{helper}");
        }
        // the same helper outside the temp module is not a temp scan
        let f = Fixture::clean();
        f.append(
            "crates/gen/src/builder.rs",
            "pub fn label(name: &str) -> String { name.to_owned() }\n",
        );
        assert!(f.check(&clean_deps()).is_clean());
    }

    #[test]
    fn context_in_model_fails_directly_and_through_wrappers() {
        let f = Fixture::clean();
        f.write(
            "crates/gen/src/pipeline.rs",
            "pub struct Slot { pub label: String, pub cx: crate::builder::Cx }\n\
             pub struct Model { pub slots: Vec<Slot> }\n",
        );
        let report = f.check(&clean_deps());
        assert_eq!(report.kinds(), legacy(Legacy::ContextInModel));
        // the slot and the model that holds it
        assert_eq!(report.violations()[0].lines, vec![1, 2]);

        let f = Fixture::clean();
        f.append(
            "crates/gen/src/pipeline.rs",
            "pub struct Lowered { pub walk: Option<Box<LowerCx>> }\n\
             pub struct ProbeModel { pub parts: std::collections::BTreeMap<u32, Lowered> }\n",
        );
        let report = f.check(&clean_deps());
        assert_eq!(report.kinds(), legacy(Legacy::ContextInModel));
        assert!(
            report.violations()[0]
                .reason
                .contains("ProbeModel -> Lowered -> LowerCx"),
            "{report}"
        );
    }

    #[test]
    fn unparsable_or_missing_generator_sources_fail() {
        let f = Fixture::clean();
        f.write("crates/gen/src/broken.rs", "pub fn x( {\n");
        assert_eq!(f.kinds(), only(RuleKind::UnparsableSource));

        let f = Fixture::clean();
        fs::remove_dir_all(f.root().join("crates/gen")).unwrap();
        assert_eq!(f.kinds(), only(RuleKind::MissingSource));
    }

    fn optional(ways: &[OptionalBinary]) -> BTreeSet<RuleKind> {
        ways.iter()
            .map(|&how| RuleKind::OptionalTestBinary(how))
            .collect()
    }

    #[test]
    fn a_test_that_skips_without_the_binary_fails() {
        let test = r#"
fn warpspec_bin() -> Option<PathBuf> {
    if let Ok(p) = std::env::var("CARGO_BIN_EXE_warpspec") {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    for rel in ["target/release/warpspec", "target/debug/warpspec"] {
        let pb = repo_root().join(rel);
        if pb.is_file() {
            return Some(pb);
        }
    }
    None
}

#[test]
fn cli_matches_tlc() {
    let Some(bin) = warpspec_bin() else {
        eprintln!("skipped: warpspec binary not built");
        return;
    };
    assert!(Command::new(bin).status().unwrap().success());
}
"#;
        for path in ["tests/parity.rs", "crates/gen/tests/support/parity.rs"] {
            let f = Fixture::clean();
            f.write(path, test);
            let report = f.check(&clean_deps());
            assert_eq!(
                report.kinds(),
                optional(&[
                    OptionalBinary::RuntimeVariable,
                    OptionalBinary::BuildDirectory,
                    OptionalBinary::OptionalHelper,
                    OptionalBinary::SkippedTest,
                ]),
                "{report}"
            );
            let lines: Vec<_> = report
                .violations()
                .iter()
                .map(|v| (&v.at, v.lines.as_slice()))
                .collect();
            let at = Location::Path(PathBuf::from(path));
            assert_eq!(
                lines,
                [(&at, &[3][..]), (&at, &[9]), (&at, &[2]), (&at, &[20])]
            );
        }
    }

    #[test]
    fn each_optional_binary_lookup_fails() {
        use OptionalBinary::*;
        for (text, ways) in [
            (
                r#"fn t() { let bin = option_env!("CARGO_BIN_EXE_warpspec").unwrap(); run(bin); }"#,
                &[RuntimeVariable][..],
            ),
            (
                r#"fn bin() -> PathBuf { root().join("target").join("release").join("warpspec") }"#,
                &[BuildDirectory],
            ),
            (
                r#"fn bin(p: &str) -> String { format!("target/{p}/warpspec{}", EXE_SUFFIX) }"#,
                &[BuildDirectory],
            ),
            (
                r#"fn host() -> PathBuf { root().join("target/debug/warpspec-host.exe") }"#,
                &[BuildDirectory],
            ),
            (
                r#"fn bin() -> Option<PathBuf> {
                    let bin = PathBuf::from(env!("CARGO_BIN_EXE_warpspec"));
                    bin.is_file().then_some(bin)
                }
                fn wrapped() -> Option<Command> { bin().map(Command::new) }
                fn t() { if let Some(mut c) = wrapped() { c.status().unwrap(); } else { return; } }"#,
                &[OptionalHelper, SkippedTest],
            ),
            (
                r#"fn t() {
                    let bin = Path::new(env!("CARGO_BIN_EXE_warpspec"));
                    if !bin.exists() { return; }
                    run(bin);
                }"#,
                &[SkippedTest],
            ),
            (
                r#"fn t() {
                    let Ok(out) = Command::new(env!("CARGO_BIN_EXE_warpspec")).output() else {
                        return;
                    };
                    check(out);
                }"#,
                &[SkippedTest],
            ),
            (
                r#"fn t() {
                    let out = match Command::new(env!("CARGO_BIN_EXE_warpspec")).output() {
                        Ok(out) => out,
                        Err(_) => return,
                    };
                    check(out);
                }"#,
                &[SkippedTest],
            ),
        ] {
            let f = Fixture::clean();
            f.write("tests/optional.rs", text);
            let report = f.check(&clean_deps());
            assert_eq!(report.kinds(), optional(ways), "{text}\n{report}");
        }
    }

    #[test]
    fn required_binaries_and_other_optional_tools_pass() {
        for text in [
            // the path Cargo built, moved to another directory
            r#"fn t() {
                let bin = dir().join(format!("warpspec{}", EXE_SUFFIX));
                fs::copy(env!("CARGO_BIN_EXE_warpspec"), &bin).unwrap();
                assert!(bin.is_file());
            }"#,
            // what a run gave can be missing though its binary is not
            r#"fn first_line(args: &[&str]) -> Option<String> {
                let out = Command::new(env!("CARGO_BIN_EXE_warpspec")).args(args).output().unwrap();
                let Some(line) = text(&out).lines().next() else { return None };
                Some(line.to_owned())
            }"#,
            r#"fn tlc_jar() -> Option<PathBuf> {
                let jar = repo().join("tools/tla2tools.jar");
                jar.is_file().then_some(jar)
            }
            fn t() {
                let Some(jar) = tlc_jar() else { return };
                compare(jar, env!("CARGO_BIN_EXE_warpspec"));
            }"#,
            r#"#[ignore = "needs a GPU"]
            fn t() {
                if std::env::var_os("WARPSPEC_NO_GPU").is_some() { return; }
                let Some(ptxas) = ptxas() else { return };
                run(env!("CARGO_BIN_EXE_warpspec"), ptxas);
            }"#,
            r#"fn t() {
                // target/release/warpspec
                let runner = cache.join("target").join("release").join("runner");
                assert!(runner.is_file(), "run warpspec");
            }"#,
        ] {
            let f = Fixture::clean();
            f.write("tests/required.rs", text);
            let report = f.check(&clean_deps());
            assert!(report.is_clean(), "{text}\n{report}");
        }
    }

    #[test]
    fn missing_or_unparsable_tests_fail() {
        let f = Fixture::clean();
        fs::remove_dir_all(f.root().join("tests")).unwrap();
        assert_eq!(f.kinds(), only(RuleKind::MissingSource));

        let f = Fixture::clean();
        f.write("crates/gen/tests/broken.rs", "fn t( {");
        assert_eq!(f.kinds(), only(RuleKind::UnparsableSource));
    }

    #[test]
    fn report_names_rule_place_and_lines() {
        let f = Fixture::clean();
        f.append(
            "crates/gen/src/builder.rs",
            "pub fn a(f: Feedback) {}\npub fn b(f: Feedback) {}\n",
        );
        let text = f.check(&clean_deps()).to_string();
        assert_eq!(
            text,
            "check-arch: 1 violation(s)\n  [legacy-mechanism] crates/gen/src/builder.rs:8 (+1 more): \
             `Feedback`: a side channel that reruns staging; layout is a fixpoint computed \
             once\n"
        );
    }

    #[test]
    fn context_resolution_follows_modules_not_bare_names() {
        // two `Walk`s: the model holds the fieldless one, another module's holds a context
        let f = Fixture::clean();
        f.write(
            "crates/gen/src/pipeline.rs",
            "use crate::builder::dynv;\n\
             pub struct Slot { pub label: String, pub fold: dynv::Fold }\n\
             pub struct Model { pub slots: Vec<Slot> }\n",
        );
        f.append("crates/gen/src/builder.rs", "pub mod dynv;\npub mod act;\n");
        f.write(
            "crates/gen/src/builder/dynv.rs",
            "pub struct Fold { pub walk: Walk }\npub enum Walk { InOrder, Reverse }\n",
        );
        f.write(
            "crates/gen/src/builder/act.rs",
            "pub struct Walk<'a> { pub done: Vec<super::Cx>, pub at: &'a str }\n",
        );
        let report = f.check(&clean_deps());
        assert!(report.is_clean(), "{report}");

        // the same shape reaching the context-holding `Walk` through `super::`, a re-export
        // and a glob import fails, with the chain it took
        for (model, dynv) in [
            (
                "pub struct Slot { pub fold: crate::builder::dynv::Fold }\n",
                "pub struct Fold { pub walk: super::act::Walk<'static> }\n",
            ),
            (
                "use crate::builder::dynv::Fold;\npub struct Slot { pub fold: Fold }\n",
                "pub use super::act::Walk;\npub struct Fold { pub walk: Walk<'static> }\n",
            ),
            (
                "use crate::builder::dynv::*;\npub struct Slot { pub fold: Fold }\n",
                "use super::act::*;\npub struct Fold { pub walk: Option<Box<Walk<'static>>> }\n",
            ),
        ] {
            let f = Fixture::clean();
            f.write("crates/gen/src/pipeline.rs", model);
            f.append("crates/gen/src/builder.rs", "pub mod dynv;\npub mod act;\n");
            f.write("crates/gen/src/builder/dynv.rs", dynv);
            f.write(
                "crates/gen/src/builder/act.rs",
                "pub struct Walk<'a> { pub done: Vec<super::Cx>, pub at: &'a str }\n",
            );
            let report = f.check(&clean_deps());
            assert_eq!(
                report.kinds(),
                legacy(Legacy::ContextInModel),
                "{model}{dynv}"
            );
            assert!(
                report.violations()[0]
                    .reason
                    .contains("through Slot -> Fold -> Walk -> Cx:"),
                "{report}"
            );
        }
    }

    #[test]
    fn context_reached_through_a_glob_imported_module_fails() {
        let f = Fixture::clean();
        f.write(
            "crates/gen/src/pipeline.rs",
            "use crate::builder::*;\npub struct Slot { pub walk: act::Walk }\n",
        );
        f.append("crates/gen/src/builder.rs", "pub mod act;\npub mod dynv;\n");
        f.write(
            "crates/gen/src/builder/act.rs",
            "pub struct Walk { pub cx: super::Cx }\n",
        );
        f.write(
            "crates/gen/src/builder/dynv.rs",
            "pub struct Walk { pub n: u32 }\n",
        );
        let report = f.check(&clean_deps());
        assert_eq!(report.kinds(), legacy(Legacy::ContextInModel), "{report}");
        assert!(
            report.violations()[0]
                .reason
                .contains("through Slot -> Walk -> Cx:"),
            "{report}"
        );
    }

    #[test]
    fn context_under_another_name_fails() {
        for (model, chain) in [
            (
                "use crate::builder::Cx as StageState;\npub struct Slot { pub state: StageState }\n",
                "through Slot -> Cx:",
            ),
            (
                "use crate::builder::Cx as S;\npub type Held = S;\npub struct Slot { pub h: Held }\n",
                "through Slot -> Held -> Cx:",
            ),
        ] {
            let f = Fixture::clean();
            f.write("crates/gen/src/pipeline.rs", model);
            let report = f.check(&clean_deps());
            assert_eq!(report.kinds(), legacy(Legacy::ContextInModel), "{model}");
            assert!(report.violations()[0].reason.contains(chain), "{report}");
        }
    }

    #[test]
    fn context_through_reexported_modules_and_chained_globs_fails() {
        // two `Walk`s, so only resolution, not the one-definition fallback, can find it
        for (lib, model) in [
            (
                "pub use crate::builder::act;\n",
                "pub struct Slot { pub w: crate::act::Walk }\n",
            ),
            (
                "pub use crate::builder::act;\n",
                "use crate::act::Walk;\npub struct Slot { pub w: Walk }\n",
            ),
            (
                "mod prelude;\n",
                "use crate::prelude::*;\npub struct Slot { pub w: act::Walk }\n",
            ),
            (
                "",
                "use warpspec_lir::*;\nuse crate::builder::*;\npub struct Slot { pub w: act::Walk }\n",
            ),
            (
                "",
                "#[cfg(feature = \"a\")]\nuse crate::builder::act::Walk;\n\
                 #[cfg(not(feature = \"a\"))]\nuse crate::builder::dynv::Walk;\n\
                 pub struct Slot { pub w: Walk }\n",
            ),
        ] {
            let f = Fixture::clean();
            f.append("crates/gen/src/lib.rs", lib);
            f.write("crates/gen/src/prelude.rs", "pub use crate::builder::*;\n");
            f.write("crates/gen/src/pipeline.rs", model);
            f.append("crates/gen/src/builder.rs", "pub mod act;\npub mod dynv;\n");
            f.write(
                "crates/gen/src/builder/act.rs",
                "pub struct Walk { pub cx: super::Cx }\n",
            );
            f.write(
                "crates/gen/src/builder/dynv.rs",
                "pub struct Walk { pub n: u32 }\n",
            );
            let report = f.check(&clean_deps());
            assert_eq!(
                report.kinds(),
                legacy(Legacy::ContextInModel),
                "{lib}{model}"
            );
            assert!(
                report.violations()[0]
                    .reason
                    .contains("through Slot -> Walk -> Cx:"),
                "{report}"
            );
        }
    }

    #[test]
    fn type_imported_from_another_crate_is_not_a_generator_type() {
        let f = Fixture::clean();
        f.write(
            "crates/gen/src/pipeline.rs",
            "use warpspec_lir::Plan;\npub struct Model { pub plan: Plan }\n",
        );
        f.append(
            "crates/gen/src/builder.rs",
            "pub struct Plan { pub cx: Cx }\n",
        );
        let report = f.check(&clean_deps());
        assert!(report.is_clean(), "{report}");

        // the generator's own `Plan`, named with no import, still resolves
        let f = Fixture::clean();
        f.write(
            "crates/gen/src/pipeline.rs",
            "pub struct Model { pub plan: Plan }\n",
        );
        f.append(
            "crates/gen/src/builder.rs",
            "pub struct Plan { pub cx: Cx }\n",
        );
        assert_eq!(f.kinds(), legacy(Legacy::ContextInModel));
    }

    #[test]
    fn backend_slot_names_in_any_literal_or_included_file_fail() {
        for (code, slot) in [
            ("fn walk(m: &Module) { m.func_c(c\"build\"); }", "build"),
            ("fn walk(m: &Module) { m.get(b\"enabled\"); }", "enabled"),
            ("fn walk(m: &Module) { m.get(\"fault\\0\"); }", "fault"),
            (
                "unsafe extern \"C\" { #[link_name = \"pruned\"] fn pruned(); }",
                "pruned",
            ),
        ] {
            let f = Fixture::clean();
            f.append("crates/cuda/src/run.rs", code);
            assert_eq!(
                f.kinds(),
                only(RuleKind::BackendSlotWalk { slot }),
                "{code}"
            );
        }

        let f = Fixture::clean();
        f.append("crates/cuda/src/run.rs", "include!(\"walk.rs\");\n");
        f.write(
            "crates/cuda/src/walk.rs",
            "fn walk(m: &Module) { m.func(\"cursor_done\"); let _ = OUTCOME_MASK; }\n",
        );
        let report = f.check(&clean_deps());
        assert_eq!(
            report.kinds(),
            BTreeSet::from([
                RuleKind::BackendSlotWalk {
                    slot: "cursor_done"
                },
                RuleKind::BackendBuildDecode {
                    symbol: "OUTCOME_MASK"
                },
            ]),
            "{report}"
        );
        assert!(
            report
                .violations()
                .iter()
                .all(|v| v.at == Location::Path(PathBuf::from("crates/cuda/src/walk.rs"))),
            "{report}"
        );

        // an include that names no file, or one the check cannot follow, fails instead of
        // reading nothing
        for include in [
            "include!(\"gone.rs\");\n",
            "include!(concat!(env!(\"OUT_DIR\"), \"/walk.rs\"));\n",
        ] {
            let f = Fixture::clean();
            f.append("crates/cuda/src/run.rs", include);
            assert_eq!(f.kinds(), only(RuleKind::MissingSource), "{include}");
        }
    }

    #[test]
    fn context_in_fn_pointers_and_associated_types_fails() {
        for field in [
            "pub run: fn(&mut crate::builder::Cx) -> u32",
            "pub walks: Box<dyn Iterator<Item = crate::builder::Cx>>",
            "pub table: Vec<(u32, [crate::builder::Cx; 2])>",
        ] {
            let f = Fixture::clean();
            f.append(
                "crates/gen/src/pipeline.rs",
                &format!("pub struct LiveSlot {{ {field} }}\n"),
            );
            assert_eq!(f.kinds(), legacy(Legacy::ContextInModel), "{field}");
        }
    }

    #[test]
    fn temp_submodules_and_text_bounds_fail() {
        let f = Fixture::clean();
        f.write(
            "crates/gen/src/builder/temp.rs",
            "pub mod scan;\npub struct Temp(pub usize);\n",
        );
        f.write(
            "crates/gen/src/builder/temp/scan.rs",
            "pub fn find(code: &str) -> usize { code.len() }\n",
        );
        let report = f.check(&clean_deps());
        assert_eq!(report.kinds(), legacy(Legacy::CodeTextScan));
        assert_eq!(
            report.violations()[0].at,
            Location::Path(PathBuf::from("crates/gen/src/builder/temp/scan.rs"))
        );

        for helper in [
            "pub fn refs<S: AsRef<str>>(code: S) -> usize { code.as_ref().len() }",
            "pub fn refs<S>(code: S) -> usize where S: Into<String> { code.into().len() }",
            "pub fn walk(f: fn(&str) -> usize) -> usize { f(\"\") }",
        ] {
            let f = Fixture::clean();
            f.append("crates/gen/src/builder/temp.rs", helper);
            assert_eq!(f.kinds(), legacy(Legacy::CodeTextScan), "{helper}");
        }
    }

    #[test]
    fn backend_test_methods_and_attributes_are_not_production_code() {
        let f = Fixture::clean();
        f.append(
            "crates/cranelift/src/run.rs",
            r#"
            /// build
            #[doc = "enabled"]
            #[cfg(feature = "fault")]
            pub struct Kernel;
            impl Kernel {
                #[cfg(test)]
                fn walk(m: &Module) { let _ = (m.func("build"), OUTCOME_MASK); }
                pub fn run(&self) {}
            }
            "#,
        );
        f.write(
            "crates/ptx/src/run.rs",
            "#![cfg(test)]\nfn walk(m: &Module) { m.func(\"pruned\"); }\n",
        );
        let report = f.check(&clean_deps());
        assert!(report.is_clean(), "{report}");

        // the same method outside the test cfg is a walker
        let f = Fixture::clean();
        f.append(
            "crates/cranelift/src/run.rs",
            "pub struct Kernel;\nimpl Kernel {\n    fn walk(m: &Module) { m.func(\"build\"); }\n}\n",
        );
        assert_eq!(f.kinds(), only(RuleKind::BackendSlotWalk { slot: "build" }));
    }

    #[test]
    fn navigation_rejects_a_retired_path_and_a_missing_owner() {
        let f = Fixture::clean();
        f.append("AGENTS.md", "Read `crates/gen/src/emit.rs:10`.");
        fs::remove_file(f.root().join("xtask/src/completion.rs")).unwrap();
        let mut found = Found::default();
        navigation(f.root(), &mut found);
        let report = found.into_report();
        assert_eq!(report.kinds(), only(RuleKind::MissingSource));
        let paths: Vec<_> = report.violations().iter().map(|v| v.at.clone()).collect();
        assert_eq!(
            paths,
            [
                Location::Path("AGENTS.md".into()),
                Location::Path("xtask/src/completion.rs".into())
            ]
        );
        assert!(
            report.violations()[0]
                .reason
                .contains("crates/gen/src/emit.rs")
        );
    }

    #[test]
    fn decisions_reject_wildcards_only_at_the_matching_boundary() {
        let f = Fixture::clean();
        f.append("xtask/src/bench.rs", r#"
            use ContinueKind as K;
            fn good(c: Completion) {
                match c { Completion::Fallback(_) => match x { 1 => (), _ => () }, Completion::TimedOut => () }
            }
        "#);
        assert!(f.check(&clean_deps()).is_clean());
        for name in COMPLETION_DECISIONS
            .iter()
            .copied()
            .chain(REPORT_DECISIONS.iter().copied())
            .chain(["K"])
        {
            let f = Fixture::clean();
            let file = if COMPLETION_DECISIONS.contains(&name) {
                "xtask/src/bench.rs"
            } else {
                "src/report/transcript.rs"
            };
            f.append(file, &format!("use ContinueKind as K; fn bad(x: {name}) {{ match x {{ {name}::A => (), _ => () }} }}"));
            assert_eq!(f.kinds(), only(RuleKind::WildcardDecision), "{name}");
        }
        f.write(
            "src/report/answer.rs",
            "fn outcome(v: Verdict) { match v { Verdict::Passed => (), _ => () } }",
        );
        f.append("src/report.rs", "mod answer;");
        assert_eq!(f.kinds(), only(RuleKind::WildcardDecision));
    }

    /// Code doing what `pattern` matches, which parses as an item
    fn doing(pattern: Pattern) -> String {
        let body = match pattern {
            Pattern::Enum(name) => format!("enum {name} {{ Same }}"),
            Pattern::Function(name) => format!("fn {name}() {{}}"),
            Pattern::Ident(name) => format!("let _ = {name};"),
            Pattern::Path(a, b) => format!("let _ = {a}::{b};"),
            Pattern::PathFrom(a) => format!("let _ = {a}::anything(1);"),
            Pattern::Field { base, field, .. } => format!("let _ = {base}.{field}.clone();"),
            Pattern::Method { receiver, methods } => format!("{receiver}.{}(1);", methods[0]),
            Pattern::DistinctFromLength => "stats.distinct = self.nodes.len() as u64;".into(),
            Pattern::Macro(name) => format!("{name}!(\"x\");"),
        };
        format!("pub fn doing() {{ {body} }}\n")
    }

    /// A production file in `scope` that owns no job
    fn bystander(scope: Scope) -> &'static str {
        match scope {
            Scope::Workspace => "crates/intern/src/arena.rs",
            Scope::Crate("crates/interp") => "crates/interp/src/check.rs",
            Scope::Crate(".") => "src/interp.rs",
            Scope::Crate("xtask") => "xtask/src/bench.rs",
            Scope::Crate(other) => panic!("no bystander file in {other}"),
        }
    }

    #[test]
    fn each_single_owner_pattern_fails_outside_its_owners_only() {
        for rule in SINGLE_OWNERS {
            let expected = only(RuleKind::SingleOwner { job: rule.job });
            for &pattern in rule.patterns {
                let code = doing(pattern);
                let file = bystander(rule.scope);
                let f = Fixture::clean();
                f.append(file, &code);
                let report = f.check(&clean_deps());
                assert_eq!(
                    report.kinds(),
                    expected,
                    "{} {pattern:?}: {report}",
                    rule.job
                );
                assert_eq!(
                    report.violations()[0].at,
                    Location::Path(PathBuf::from(file)),
                    "{} {pattern:?}",
                    rule.job
                );
                // the same code in a test module is no production code
                let f = Fixture::clean();
                f.append(file, &format!("#[cfg(test)]\nmod probe {{ {code} }}"));
                assert!(
                    f.check(&clean_deps()).is_clean(),
                    "{} {pattern:?} in a test",
                    rule.job
                );
                for owner in rule.owners {
                    let f = Fixture::clean();
                    f.append(owner, &code);
                    let report = f.check(&clean_deps());
                    assert!(
                        !report
                            .kinds()
                            .contains(&RuleKind::SingleOwner { job: rule.job }),
                        "{} {pattern:?} in its owner {owner}: {report}",
                        rule.job
                    );
                }
            }
        }
    }

    #[test]
    fn single_owner_cases_the_assessment_names_fail() {
        let cases: &[(&str, &str, &str)] = &[
            (
                "active-level",
                "crates/interp/src/check.rs",
                "pub fn worker(m: &M) { m.search.levels.replace(frame); }",
            ),
            (
                "global-distinct",
                "crates/interp/src/check.rs",
                "pub fn replay(m: &M) { m.search.distinct.set(Some(nodes.len() as u64)); }",
            ),
            (
                "record-order",
                "crates/tlc-value/src/list.rs",
                "fn w(o: &Order) -> bool { matches!(o, Order::Written(_)) }",
            ),
            (
                "state-settle",
                "crates/interp/src/check.rs",
                "use warpspec_tlc_value::order::{self, settle_listed};",
            ),
            (
                "view-keys",
                "crates/interp/src/check.rs",
                "pub fn v(plan: &P) { if let Some(e) = &plan.view { let _ = e; } }",
            ),
            (
                "finalizer-call",
                "crates/interp/src/check.rs",
                "pub fn c(m: &M) { let _ = m.call_global(1); }",
            ),
            (
                "finalizer-names",
                "crates/interp/src/check.rs",
                "pub fn n(plan: &P) -> usize { plan.alias.iter().chain(&plan.postconditions).count() }",
            ),
            (
                "print-order",
                "src/interp.rs",
                "pub fn p(r: &mut R, n: usize) -> Vec<String> { r.prints.split_off(n) }",
            ),
            (
                "host-access",
                "crates/interp/src/check.rs",
                "use std::{fs, io};\npub fn w() { let _ = fs::write(\"x\", \"\"); }",
            ),
            (
                "cpu-claim-search",
                "src/dispatch.rs",
                "pub fn s(r: &R) -> E { warpspec_host::model_abi::claim_alone(r) }",
            ),
            (
                "cpu-successors",
                "src/dispatch.rs",
                "pub fn bfs(m: &M, s: &[u64]) { let mut q = vec![]; (m.successors)(s, &mut q); }",
            ),
            (
                "runner-result",
                "src/dispatch.rs",
                "pub fn r(t: &str) -> Vec<u64> { t.split_whitespace().map(str::parse).collect::<Result<_, _>>().unwrap() }",
            ),
            (
                "cpu-slot-walk",
                "src/runner/jit.rs",
                "pub fn n(r: u32) -> u32 { r >> COUNT_SHIFT }",
            ),
        ];
        for &(job, file, code) in cases {
            let f = Fixture::clean();
            f.append(file, code);
            let report = f.check(&clean_deps());
            assert_eq!(
                report.kinds(),
                only(RuleKind::SingleOwner { job }),
                "{job}: {report}"
            );
            assert_eq!(
                report.violations()[0].at,
                Location::Path(PathBuf::from(file))
            );
        }
    }

    #[test]
    fn presence_tests_are_not_reads() {
        let f = Fixture::clean();
        f.append(
            "crates/interp/src/check.rs",
            "pub fn p(plan: &P) -> bool { plan.view.is_none() && plan.alias.is_some() }",
        );
        assert!(f.check(&clean_deps()).is_clean());
    }

    #[test]
    fn a_missing_single_owner_fails() {
        let f = Fixture::clean();
        fs::remove_file(f.root().join("crates/interp/src/fingerprint.rs")).unwrap();
        let report = f.check(&clean_deps());
        assert_eq!(report.kinds(), only(RuleKind::MissingSource), "{report}");
        // the module walk misses the declared file too, but the owner is named on its own
        let owner = Location::Path(PathBuf::from("crates/interp/src/fingerprint.rs"));
        let v = report.violations().iter().find(|v| v.at == owner);
        assert!(
            v.is_some_and(|v| v.reason.contains("owns the state-settle job")),
            "{report}"
        );
    }
    fn unreached() -> RuleKind {
        RuleKind::UnreachedFunction {
            crate_dir: "crates/abi",
        }
    }

    /// The functions the unreached-function rule names when `abi` holds the ABI's rules and
    /// `cli` the only code outside it
    fn unreached_fns(abi: &str, cli: &str) -> Vec<String> {
        let f = Fixture::clean();
        f.append(
            "crates/abi/src/lib.rs",
            "pub mod rules;\npub use rules::*;\n",
        );
        f.write("crates/abi/src/rules.rs", abi);
        f.write("src/dispatch.rs", cli);
        let report = f.check(&clean_deps());
        let mut named: Vec<String> = Vec::new();
        for v in &report.violations {
            assert_eq!(v.rule, unreached(), "{report}");
            named.extend(v.reason.split('`').skip(1).step_by(2).map(str::to_owned));
        }
        named
    }

    #[test]
    fn a_public_rule_without_a_production_caller_fails() {
        let dead = "pub const fn first_rank(x: u32) -> u32 { x }\n";
        for (abi, cli) in [
            (dead.to_owned(), "pub fn run() {}\n"),
            (
                format!(
                    "{dead}#[cfg(test)]\nmod tests {{ #[test] fn t() {{ super::first_rank(1); }} }}\n"
                ),
                "pub fn run() {}\n",
            ),
            (
                format!(
                    "{dead}#[cfg(kani)]\n#[kani::proof]\nfn p() {{ first_rank(kani::any()); }}\n"
                ),
                "pub fn run() {}\n",
            ),
            (
                format!("{dead}#[cfg(any(test, kani))]\nfn p() {{ first_rank(1); }}\n"),
                "#[cfg(test)]\nmod tests { fn t() { warpspec_abi::first_rank(1); } }\n",
            ),
            (
                dead.to_owned(),
                "pub use warpspec_abi::first_rank;\n/// Calls `first_rank(1)`\npub fn run() {}\n",
            ),
            (
                "pub fn first_rank(x: u32) -> u32 { first_rank(x) }\n".to_owned(),
                "pub fn run() {}\n",
            ),
        ] {
            assert_eq!(unreached_fns(&abi, cli), ["first_rank"], "{abi}{cli}");
        }
    }

    #[test]
    fn a_rule_only_dead_rules_call_fails_with_them() {
        let abi = r#"
            pub struct Level(u32);
            impl Level {
                pub fn new(x: u32) -> Self { Self(x) }
                pub fn settles(self) -> bool { self.lowest() == rank(1) }
                pub fn lowest(self) -> u32 { self.0 }
            }
            pub fn rank(x: u32) -> u32 { x }
        "#;
        assert_eq!(
            unreached_fns(
                abi,
                "pub fn run() { let _ = warpspec_abi::Level::new(1); }\n"
            ),
            ["Level::settles", "Level::lowest", "rank"]
        );
        assert_eq!(
            unreached_fns(
                abi,
                "pub fn run() -> bool { warpspec_abi::Level::new(1).settles() }\n"
            ),
            [""; 0]
        );
    }

    #[test]
    fn a_rule_production_reaches_by_any_spelling_passes() {
        let abi = "pub struct Rule;\nimpl Rule { pub fn of(x: u32) -> u32 { x } }\n\
                   pub fn first_rank(x: u32) -> u32 { x }\n";
        for cli in [
            "pub fn run() { warpspec_abi::first_rank(1); warpspec_abi::Rule::of(1); }\n",
            "use warpspec_abi::{Rule, first_rank};\npub fn run() { [1].map(first_rank); [1].map(Rule::of); }\n",
            "use warpspec_abi::{Rule as R, first_rank as o};\npub fn run() { o(1); R::of(1); }\n",
            "type R = warpspec_abi::Rule;\n\
             pub fn run() { assert_eq!(warpspec_abi::first_rank(1), <R>::of(1)); }\n",
        ] {
            assert_eq!(unreached_fns(abi, cli), [""; 0], "{cli}");
        }
        assert_eq!(
            unreached_fns(
                abi,
                "pub fn run() { warpspec_abi::first_rank(1); Other::of(1); }\n"
            ),
            ["Rule::of"]
        );
    }

    #[test]
    fn each_stale_test_helper_fails() {
        for helper in TEST_HELPERS {
            let stale = only(RuleKind::StaleTestHelper {
                function: helper.function,
            });
            let name = helper.function.rsplit("::").next().unwrap();
            let removed = |text: &str| -> String {
                text.lines()
                    .filter(|l| !l.contains(&format!("{name}(")))
                    .map(|l| format!("{l}\n"))
                    .collect()
            };

            let f = Fixture::clean();
            let user = fs::read_to_string(f.root().join(helper.used_by)).unwrap();
            f.write(helper.used_by, &format!("// {name}\n{}", removed(&user)));
            assert_eq!(f.kinds(), stale, "{} unused", helper.function);

            let f = Fixture::clean();
            let helpers = "crates/abi/src/helpers.rs";
            let defined = fs::read_to_string(f.root().join(helpers)).unwrap();
            f.write(helpers, &removed(&defined));
            assert_eq!(f.kinds(), stale, "{} gone", helper.function);

            let f = Fixture::clean();
            f.write(
                "src/dispatch.rs",
                &format!("pub fn run() {{ {}(); }}\n", helper.function),
            );
            assert_eq!(f.kinds(), stale, "{} reached", helper.function);
        }
    }

    #[test]
    fn a_reachable_crate_that_moved_fails() {
        for crate_dir in REACHABLE_CRATES {
            let f = Fixture::clean();
            fs::remove_dir_all(f.root().join(crate_dir)).unwrap();
            assert!(f.kinds().contains(&RuleKind::MissingSource), "{crate_dir}");
        }
    }

    #[test]
    fn retired_module_rule_fails_when_its_crate_is_gone() {
        let f = Fixture::clean();
        fs::remove_dir_all(f.root().join("crates/intern")).unwrap();
        let report = f.check(&clean_deps());
        assert_eq!(report.kinds(), only(RuleKind::MissingSource));
        assert_eq!(
            report.violations()[0].at,
            Location::Path(PathBuf::from("crates/intern/src"))
        );
    }

    #[test]
    fn pipeline_stage_inversion_into_lower_fails() {
        let cases: &[(&str, &str, &str)] = &[
            (
                "analysis",
                "crates/gen/src/pipeline/analysis.rs",
                "pub fn f() -> Result<(), super::lower::LowerError> { Ok(()) }\n",
            ),
            (
                "schema",
                "crates/gen/src/pipeline/schema.rs",
                "use crate::pipeline::lower::rep::layout_has_bitset;\npub fn f() {}\n",
            ),
            (
                "specialize",
                "crates/gen/src/pipeline/specialize/sets.rs",
                "use crate::pipeline::lower::rep::{layout_has_bitset, layout_lists_integers};\n",
            ),
            (
                "specialize",
                "crates/gen/src/pipeline/specialize/sets.rs",
                "use super::super::lower::rep;\npub fn f() {}\n",
            ),
            (
                "specialize",
                "crates/gen/src/pipeline/specialize.rs",
                "use super::{types, lower::LowerError};\npub fn f() {}\n",
            ),
            (
                "analysis",
                "crates/gen/src/pipeline/analysis/infer.rs",
                "pub fn f() { let _ = crate::pipeline::lower::rep::MAX_UNIVERSE; }\n",
            ),
        ];
        for &(stage, file, code) in cases {
            let f = Fixture::clean();
            f.write(file, code);
            let report = f.check(&clean_deps());
            assert_eq!(
                report.kinds(),
                only(RuleKind::PipelineStageInversion {
                    stage,
                    target: "lower"
                }),
                "{file}: {report}"
            );
            assert_eq!(
                report.violations()[0].at,
                Location::Path(PathBuf::from(file))
            );
        }

        // comments, string literals, tests, and imports of pipeline::types stay clean
        let f = Fixture::clean();
        f.write(
            "crates/gen/src/pipeline/specialize/sets.rs",
            r#"
            //! crate::pipeline::lower::rep in a doc comment never matches
            use crate::pipeline::types::{INT_SET, LayoutPlan, LowerError};
            pub const NOTE: &str = "crate::pipeline::lower::rep super::lower";
            pub fn ok(_: &LayoutPlan) -> Result<usize, LowerError> { Ok(INT_SET) }
            #[cfg(test)]
            mod tests {
                use crate::pipeline::lower::rep;
                #[test]
                fn ignored() { let _ = rep::MAX_UNIVERSE; }
            }
            "#,
        );
        let report = f.check(&clean_deps());
        assert!(report.is_clean(), "{report}");
    }

    #[test]
    fn each_line_keeps_its_own_reason() {
        let f = Fixture::clean();
        f.write(
            "crates/gen/src/pipeline.rs",
            "pub struct Slot { pub cx: crate::builder::Cx }\n\
             pub struct Model { pub slots: Vec<Slot> }\n",
        );
        let report = f.check(&clean_deps());
        let v = &report.violations()[0];
        assert_eq!(v.lines, vec![1, 2]);
        // line 1 is the slot, so the reason shown with it is the slot's
        assert!(
            v.reason
                .starts_with("`Slot` holds a staging context through Slot -> Cx:"),
            "{v}"
        );
    }

    /// The checkout the compiler refactor starts from, with the legacy owners still in place
    const PRE_REFACTOR: &str = "4c13b671";

    #[test]
    #[ignore = "reads a pre-refactor commit from git history, which shallow CI clones lack"]
    fn pre_refactor_checkout_breaks_the_expected_rules() {
        let repo = util::repo_root(None).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let archive = std::process::Command::new("git")
            .current_dir(&repo)
            .args([
                "archive",
                "--format=tar",
                PRE_REFACTOR,
                "Cargo.toml",
                "crates",
                "src",
            ])
            .output()
            .unwrap();
        assert!(
            archive.status.success(),
            "git archive {PRE_REFACTOR}: {}",
            String::from_utf8_lossy(&archive.stderr)
        );
        let mut untar = std::process::Command::new("tar")
            .current_dir(dir.path())
            .arg("-x")
            .stdin(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        {
            use std::io::Write;
            untar
                .stdin
                .take()
                .unwrap()
                .write_all(&archive.stdout)
                .unwrap();
        }
        assert!(untar.wait().unwrap().success());

        let deps = WorkspaceDeps::load(dir.path()).unwrap();
        let report = check_workspace(dir.path(), &deps);
        let mut expected = BTreeSet::from([
            RuleKind::ForbiddenDependency {
                from: "warpspec-value",
                to: "warpspec-intern",
            },
            RuleKind::ForbiddenDependency {
                from: "warpspec-value",
                to: "warpspec-sema",
            },
            RuleKind::MissingDependency {
                from: "warpspec-intern",
                to: "warpspec-value",
            },
            RuleKind::LegacyMechanism(Legacy::CodeTextScan),
            RuleKind::LegacyMechanism(Legacy::RuntimeRustText),
            RuleKind::LegacyMechanism(Legacy::StoredSets),
            RuleKind::LegacyMechanism(Legacy::FeedbackRetry),
            RuleKind::LegacyMechanism(Legacy::ContextInModel),
            RuleKind::BackendSlotWalk { slot: "build" },
            RuleKind::BackendSlotWalk {
                slot: "cursor_done",
            },
            RuleKind::BackendSlotWalk { slot: "enabled" },
            RuleKind::BackendSlotWalk { slot: "fault" },
            RuleKind::BackendSlotWalk { slot: "pruned" },
            RuleKind::BackendBuildDecode {
                symbol: "COUNT_SHIFT",
            },
            RuleKind::BackendBuildDecode {
                symbol: "OUTCOME_MASK",
            },
            RuleKind::BackendBuildDecode { symbol: "PACKING" },
            RuleKind::BackendBuildDecode {
                symbol: "build_raw_count",
            },
        ]);
        expected.extend(RETIRED_MODULES.iter().map(|r| RuleKind::RetiredModule {
            crate_dir: r.crate_dir,
            module: r.module,
        }));
        // the crate that owns TLC record order did not exist yet, nor did the finalizer, the
        // fingerprint module or the host adapter, and their jobs were done in several places
        expected.extend([
            RuleKind::UnknownCrate {
                name: "warpspec-tlc-value",
            },
            RuleKind::MissingSource,
            RuleKind::SingleOwner {
                job: "record-order",
            },
            RuleKind::SingleOwner {
                job: "finalizer-call",
            },
            RuleKind::SingleOwner { job: "print-order" },
            RuleKind::SingleOwner { job: "host-access" },
            RuleKind::SingleOwner {
                job: "active-level",
            },
            RuleKind::SingleOwner {
                job: "global-distinct",
            },
        ]);
        // the CLI searched compiled CPU models itself, over their successors, and read the
        // standalone runner's answer as whitespace-separated numbers
        expected.extend([
            RuleKind::SingleOwner {
                job: "cpu-claim-search",
            },
            RuleKind::SingleOwner {
                job: "cpu-successors",
            },
            RuleKind::SingleOwner {
                job: "runner-result",
            },
        ]);
        // the historical checkout predates the later cache and history types
        expected.insert(RuleKind::UnlistedDependency);
        // and its ABI crate both keeps unreached rules and lacks a later test helper
        expected.insert(unreached());
        expected.insert(RuleKind::StaleTestHelper {
            function: "PropertyStatus::placed_failure",
        });
        expected.extend(
            [
                "AssignedSet",
                "GlobalNorm",
                "LocalNorm",
                "NormStatus",
                "OriginTree",
                "VarSetRep",
                "ViewNorm",
            ]
            .into_iter()
            .map(|l| RuleKind::LegacyMechanism(Legacy::HeapLattice(l))),
        );
        assert_eq!(report.kinds(), expected, "{report}");

        // the walkers are the two hand-written backend trace walkers, and the model holds
        // the stager's context through its slots
        let places = |rule: RuleKind| -> BTreeSet<PathBuf> {
            report
                .violations()
                .iter()
                .filter(|v| v.rule == rule)
                .filter_map(|v| match &v.at {
                    Location::Path(p) => Some(p.clone()),
                    Location::Crate(_) => None,
                })
                .collect()
        };
        assert_eq!(
            places(RuleKind::BackendSlotWalk { slot: "build" }),
            BTreeSet::from([
                PathBuf::from("crates/cranelift/src/traced.rs"),
                PathBuf::from("crates/ptx/src/trace.rs"),
            ])
        );
        // `RtModel` names `operand::Node` and `dynv::Walk`, not the `expr::Node` and
        // `act::Walk` that hold a context, so only the slot's own `cx` counts
        assert_eq!(
            places(RuleKind::LegacyMechanism(Legacy::ContextInModel)),
            BTreeSet::from([PathBuf::from("crates/gen/src/model.rs")])
        );
    }
}
