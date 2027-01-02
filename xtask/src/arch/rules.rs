//! The typed rule tables. A rule changes here, and the checks beside this module read it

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

pub(super) const fn retired_gen(module: &'static str) -> RetiredModule {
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
    pub(super) fn why(self) -> &'static str {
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

/// The command line's binary and package, which only that package's tests run
pub const CLI: &str = "warpspec";

/// What alone decides when a test runs `rustc`. The harness of the command line's tests and the
/// command's unit tests include it
pub const TEST_GATE: &str = "tests/support/backends.rs";

/// The `--cpu-backend` values that start no `rustc`. A list with one of them and `rustc` is a
/// list of backends to run
pub const CPU_ENGINES: &[&str] = &["auto", "cranelift", "interp", "jit"];

/// The calls and types of [`TEST_GATE`] that leave `rustc` out of what they hold
pub const RUSTC_GATES: &[&str] = &[
    "active_backends",
    "active_rows",
    "rows_to_run",
    "BackendList",
];

/// The functions of the command that hand a model to the `rustc` runner, which starts at
/// `rustc::prepare`. Any other function that does is a test's
pub const RUNNER_BUILDS: &[(&str, &str)] = &[
    ("src/conform.rs", "compiled"),
    ("src/dispatch.rs", "prepare"),
];

/// A function of a command line test that runs `rustc` on every test run
pub struct RustcTest {
    /// Its file
    pub path: &'static str,
    /// Its name
    pub test: &'static str,
    /// What it does that only the `rustc` backend can, as the verb of a sentence about it
    pub reason: &'static str,
}

/// The tests about the `rustc` backend itself: the runner's build, its cache and its process.
/// A test that compares `rustc`'s answers with another backend's is none of them
pub const RUSTC_TESTS: &[RustcTest] = &[
    RustcTest {
        path: "tests/cache_eviction.rs",
        test: "a_zero_cache_limit_keeps_no_rustc_build_or_runner",
        reason: "needs the target directory and the runner only a rustc build leaves",
    },
    RustcTest {
        path: "tests/cache_eviction.rs",
        test: "racing_cold_rustc_checks_share_one_runner_and_a_damaged_one_is_rebuilt",
        reason: "needs a runner that checks share",
    },
    RustcTest {
        path: "tests/check.rs",
        test: "built_runner",
        reason: "builds the runner whose own command line its callers test",
    },
    RustcTest {
        path: "tests/check.rs",
        test: "a_build_with_the_cache_off_never_claims_a_rustc_runner",
        reason: "tests what a rustc build reports with the cache off",
    },
    RustcTest {
        path: "tests/check.rs",
        test: "a_pruned_runtime_tree_is_rewritten",
        reason: "tests the runtime tree only a rustc build reads",
    },
    RustcTest {
        path: "tests/check.rs",
        test: "second_run_reuses_the_cached_rustc_runner",
        reason: "tests the cached runner",
    },
    RustcTest {
        path: "tests/check.rs",
        test: "cargo_build_target_config_still_runs_this_spec",
        reason: "tests the Cargo configuration only a rustc build reads",
    },
    RustcTest {
        path: "tests/check.rs",
        test: "killing_warpspec_kills_its_runner",
        reason: "tests the process only the rustc backend searches in",
    },
    RustcTest {
        path: "tests/check.rs",
        test: "checks_run_without_cargo_on_path",
        reason: "asks for rustc where there is no Cargo, which builds nothing",
    },
    RustcTest {
        path: "tests/code_cache.rs",
        test: "failed_rustc_builds_keep_a_managed_target_at_most_and_no_model_entry",
        reason: "tests what a failed rustc build leaves in the cache",
    },
    RustcTest {
        path: "tests/conform.rs",
        test: "rustc_runners_follow_the_cache_policy",
        reason: "tests which runners the cache keeps",
    },
    RustcTest {
        path: "tests/dispatch_faults.rs",
        test: "a_failed_runner_build_is_not_a_refusal",
        reason: "replaces Cargo with one that fails, which builds nothing",
    },
    RustcTest {
        path: "tests/handles.rs",
        test: "signals_pause_rustc_runner_and_recover_uninterrupted_result",
        reason: "tests the signals passed on to a runner",
    },
    RustcTest {
        path: "tests/progress.rs",
        test: "the_rustc_runner_reports_through_its_stderr",
        reason: "tests the progress read from a runner",
    },
    RustcTest {
        path: "tests/rustc_package.rs",
        test: "check",
        reason: "builds the runner whose claim its tests verify",
    },
    RustcTest {
        path: "tests/rustc_package.rs",
        test: "ring_runner",
        reason: "builds the runner whose process its tests stop, limit and resume",
    },
    RustcTest {
        path: "tests/soundness_audit/support.rs",
        test: "run_bfs_files",
        reason: "runs the runner alone, whose summary gives a stop a check's report drops",
    },
];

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
    pub(super) fn why(self) -> &'static str {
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
    /// A type definition, excluding imports and literals
    Struct(&'static str),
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
            Pattern::Enum("BuildReceipt"),
            Pattern::Function("coverage"),
            Pattern::Function("compare_completion"),
            Pattern::Function("compare_expected"),
            Pattern::Function("compare_limit"),
            Pattern::Function("compare_search"),
            Pattern::Function("compare_dispatch"),
        ],
        why: "bench jit-coverage, sentinel and continuous-check grade completion evidence \
              through bench::cli::completion",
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
        job: "trap-class",
        scope: Scope::Workspace,
        owners: &[
            "crates/abi/src/fault.rs",
            "crates/abi/src/kani_proofs.rs",
            "crates/abi/src/packed.rs",
        ],
        patterns: &[
            Pattern::Enum("TrapClass"),
            Pattern::Enum("TrapReason"),
            Pattern::Path("TrapReason", "from_code"),
            Pattern::Path("TrapReason", "from_inv_bits"),
        ],
        why: "fault.rs alone says what a trap code means and packed.rs alone reads one out of a \
              build or invariant word, which the proofs check; every engine asks the typed reason \
              for its class",
    },
    SingleOwner {
        job: "ordered-row",
        scope: Scope::Workspace,
        owners: &["crates/trace/src/row.rs"],
        patterns: &[Pattern::Enum("RowEnd")],
        why: "one row type says where a state's ordered steps end, and every engine's row parses \
              into it",
    },
    SingleOwner {
        job: "speculative-reuse",
        scope: Scope::Workspace,
        owners: &["crates/abi/src/effect_gate.rs"],
        patterns: &[
            Pattern::Struct("EffectGate"),
            Pattern::Struct("ProbeLedger"),
            Pattern::Function("can_reuse_speculative"),
        ],
        why: "the effect gate alone decides whether a speculative run skipped no effect, so its \
              answer may stand",
    },
    SingleOwner {
        job: "active-checks",
        scope: Scope::Workspace,
        owners: &["crates/interp/src/startup/checks.rs"],
        patterns: &[Pattern::Struct("ResolvedChecks")],
        why: "startup decides once which checks are active, and every later phase reads that",
    },
    SingleOwner {
        job: "storage-admission",
        scope: Scope::Workspace,
        owners: &["crates/host/src/storage.rs"],
        patterns: &[Pattern::Struct("ResolvedStorage")],
        why: "storage.rs alone resolves a search's keys, capacities and memory budget",
    },
    SingleOwner {
        job: "metal-kernel-load",
        scope: Scope::Crate("crates/metal"),
        owners: &["crates/metal/src/lib.rs", "crates/metal/src/runtime.rs"],
        patterns: &[
            Pattern::Ident("compile_cached"),
            Pattern::Method {
                receiver: "gpu",
                methods: &["compile"],
            },
        ],
        why: "one function compiles a model's kernels, and it takes the launch's Admitted",
    },
    SingleOwner {
        job: "cuda-kernel-load",
        scope: Scope::Crate("crates/cuda"),
        owners: &[
            "crates/cuda/src/compile.rs",
            "crates/cuda/src/driver/module.rs",
            "crates/cuda/src/live.rs",
        ],
        patterns: &[Pattern::Ident("load_module")],
        why: "the compiled kernels load themselves, and each loader takes the launch's Admitted",
    },
    SingleOwner {
        job: "artifact-lease",
        scope: Scope::Crate("."),
        owners: &["src/cache/lease.rs"],
        patterns: &[Pattern::Struct("ArtifactLease")],
        why: "one lease type keeps a cached artifact from eviction while a check runs it",
    },
    SingleOwner {
        job: "fallback-policy",
        scope: Scope::Crate("."),
        owners: &["src/dispatch/policy.rs"],
        patterns: &[
            Pattern::Enum("Policy"),
            Pattern::Function("claim_decline"),
            Pattern::Function("into_forced"),
            Pattern::Function("took_over"),
        ],
        why: "the dispatch policy alone decides which engine may answer after a compiled attempt",
    },
    SingleOwner {
        job: "stopped-report",
        scope: Scope::Crate("."),
        owners: &["src/report/draft.rs"],
        patterns: &[Pattern::Function("close_stop")],
        why: "draft.rs alone builds a stopped report, which carries no part of an answer",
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
        job: "symmetry-group",
        scope: Scope::Workspace,
        owners: &["crates/sema/src/symmetry.rs"],
        patterns: &[
            Pattern::Struct("SymmetryGroup"),
            Pattern::Struct("GroupOrder"),
            Pattern::Enum("FactorSupport"),
            Pattern::Enum("SymmetryError"),
        ],
        why: "sema's symmetry module alone decomposes SYMMETRY into independent direct-product \
              factors, computes exact group orders past 64 bits, and certifies factor separability \
              for every engine",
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

// Direct normal edges, including target-specific and optional dependencies.
// No crate may take a workspace build dependency.
pub(super) const LAYERS: &[(&str, &[&str])] = &[
    (
        "warpspec",
        &[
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
    ),
    ("warpspec-abi", &[]),
    ("warpspec-cachefile", &[]),
    (
        "warpspec-cranelift",
        &["warpspec-abi", "warpspec-intern", "warpspec-lir"],
    ),
    (
        "warpspec-cuda",
        &[
            "warpspec-abi",
            "warpspec-cachefile",
            "warpspec-gpu",
            "warpspec-lir",
            "warpspec-ptx",
            "warpspec-store",
            "warpspec-trace",
        ],
    ),
    (
        "warpspec-gen",
        &[
            "warpspec-abi",
            "warpspec-intern",
            "warpspec-lir",
            "warpspec-sema",
            "warpspec-trace",
            "warpspec-value",
        ],
    ),
    (
        "warpspec-gpu",
        &[
            "warpspec-abi",
            "warpspec-lir",
            "warpspec-store",
            "warpspec-trace",
        ],
    ),
    (
        "warpspec-host",
        &[
            "warpspec-abi",
            "warpspec-intern",
            "warpspec-store",
            "warpspec-tableau",
            "warpspec-trace",
        ],
    ),
    ("warpspec-intern", &["warpspec-value"]),
    (
        "warpspec-interp",
        &[
            "warpspec-abi",
            "warpspec-modules",
            "warpspec-sema",
            "warpspec-syntax",
            "warpspec-tableau",
            "warpspec-tlc-value",
            "warpspec-value",
        ],
    ),
    ("warpspec-lir", &["warpspec-abi", "warpspec-trace"]),
    (
        "warpspec-metal",
        &[
            "warpspec-abi",
            "warpspec-cachefile",
            "warpspec-gpu",
            "warpspec-lir",
            "warpspec-store",
            "warpspec-trace",
        ],
    ),
    ("warpspec-modules", &["warpspec-syntax"]),
    ("warpspec-pcal", &[]),
    ("warpspec-ptx", &["warpspec-abi", "warpspec-lir"]),
    (
        "warpspec-sema",
        &[
            "warpspec-abi",
            "warpspec-modules",
            "warpspec-syntax",
            "warpspec-value",
        ],
    ),
    ("warpspec-store", &["warpspec-abi"]),
    ("warpspec-syntax", &[]),
    ("warpspec-tableau", &["warpspec-sema"]),
    (
        "warpspec-tlc-value",
        &["warpspec-modules", "warpspec-sema", "warpspec-value"],
    ),
    ("warpspec-trace", &["warpspec-abi"]),
    ("warpspec-value", &[]),
];

/// The tracked source directories a README may cite
pub(super) const SOURCE_DIRS: &[&str] = &[
    "crates", "docs", "formal", "scripts", "specs", "src", "tests", "xtask",
];

/// A type whose variants decide an answer, a fallback or a failure order
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Decision {
    /// The name a match spells
    pub name: &'static str,
    /// The file that defines the type or gives it this name, so a renamed type cannot leave
    /// its rule matching nothing
    pub named_in: &'static str,
}

const fn decision(name: &'static str, named_in: &'static str) -> Decision {
    Decision { name, named_in }
}

/// Module trees where a match on one of `decisions` names every variant
pub(super) struct DecisionSurface {
    /// Files without their extension. Each also covers the directory of its submodules, so a
    /// module that is split stays covered
    pub modules: &'static [&'static str],
    pub decisions: &'static [Decision],
}

pub(super) const COMPLETION_DECISIONS: &[Decision] = &[
    decision("BuildReceipt", "xtask/src/completion.rs"),
    decision("Capture", "xtask/src/completion.rs"),
    decision("Cause", "xtask/src/completion.rs"),
    decision("Change", "xtask/src/completion.rs"),
    decision("Completion", "xtask/src/completion.rs"),
];

pub(super) const REPORT_DECISIONS: &[Decision] = &[
    decision("Verdict", "crates/interp/src/check/verdict.rs"),
    decision("ContinueFailure", "crates/interp/src/diag.rs"),
    decision("ContinueKind", "crates/interp/src/diag.rs"),
];

/// Which engine answers after a compiled attempt ends without one
pub(super) const FALLBACK_DECISIONS: &[Decision] = &[
    decision("FallbackKind", "src/report/fallback.rs"),
    decision("ClaimStop", "src/dispatch.rs"),
    decision("Stop", "crates/interp/src/check/stop.rs"),
];

/// How a compiled model's trap or wire stop is classified
pub(super) const STOP_DECISIONS: &[Decision] = &[
    decision("TrapClass", "crates/abi/src/fault.rs"),
    decision("TrapReason", "crates/abi/src/fault.rs"),
    decision("StopDisposition", "crates/abi/src/wire/stop.rs"),
    decision("StopTag", "crates/abi/src/wire/stop.rs"),
];

/// Where a state's ordered steps end, as each engine reads its row
pub(super) const ROW_DECISIONS: &[Decision] = &[
    decision("RowEnd", "crates/trace/src/row.rs"),
    decision("RowStop", "crates/host/src/search/row.rs"),
];

/// A product capability or mandatory regression suite that must not be silently deleted
#[derive(Clone, Copy, Debug)]
pub struct CapabilityRequirement {
    /// Short stable name for the report
    pub name: &'static str,
    /// Relative path to the file that defines the capability or regression suite
    pub file: &'static str,
    /// Optional `(EnumName, VariantName)` that must be defined in `file`
    pub enum_variant: Option<(&'static str, &'static str)>,
    /// Why removing it without an explicit architecture decision is forbidden
    pub why: &'static str,
}

/// Capabilities and mandatory regression suites guarded by `check-arch`
pub const REQUIRED_CAPABILITIES: &[CapabilityRequirement] = &[
    CapabilityRequirement {
        name: "compiled-effects-grant",
        file: "crates/sema/src/startup.rs",
        enum_variant: Some(("EffectGrant", "Runtime")),
        why: "compiled models retain the runtime effect grant for TLC prints and registers",
    },
    CapabilityRequirement {
        name: "gpu-compile-target",
        file: "crates/sema/src/startup.rs",
        enum_variant: Some(("CompileTarget", "Gpu")),
        why: "GPU compilation is a first-class compile target",
    },
    CapabilityRequirement {
        name: "compiled-effects-lowering",
        file: "crates/gen/src/pipeline/lower/walk/effect.rs",
        enum_variant: None,
        why: "compiled effect lowering must not be deleted silently",
    },
    CapabilityRequirement {
        name: "runtime-effects-audit",
        file: "tests/soundness_audit/runtime_effects.rs",
        enum_variant: None,
        why: "runtime effect soundness coverage must not be deleted silently",
    },
    CapabilityRequirement {
        name: "duplicate-init-suite",
        file: "tests/duplicate_init.rs",
        enum_variant: None,
        why: "duplicate initial-state effect coverage must not be deleted silently",
    },
    CapabilityRequirement {
        name: "widen-suite",
        file: "tests/widen.rs",
        enum_variant: None,
        why: "layout widening coverage must not be deleted silently",
    },
];

/// Capability and target types whose matches must name every variant
pub(super) const CAPABILITY_DECISIONS: &[Decision] = &[
    decision("EffectGrant", "crates/sema/src/startup.rs"),
    decision("CompileTarget", "crates/sema/src/startup.rs"),
];

/// Host search has a different `Cause`, and a replay equality test selects neither a verdict
/// nor a failure order, so each surface names only the types its modules decide with
pub(super) const DECISION_SURFACES: &[DecisionSurface] = &[
    DecisionSurface {
        modules: &["src", "crates/gen/src"],
        decisions: CAPABILITY_DECISIONS,
    },
    DecisionSurface {
        modules: &["xtask/src"],
        decisions: COMPLETION_DECISIONS,
    },
    DecisionSurface {
        modules: &[
            "src/dispatch",
            "src/report",
            "src/tier0",
            "crates/interp/src/check/dfid",
            "crates/interp/src/check/expand",
            "crates/interp/src/check/failure",
            "crates/interp/src/check/initial",
            "crates/interp/src/check/judge",
            "crates/interp/src/check/liveness_step",
            "crates/interp/src/check/parallel",
            "crates/interp/src/check/recovery",
            "crates/interp/src/check/report",
            "crates/interp/src/check/search",
            "crates/interp/src/check/stop",
            "crates/interp/src/check/verdict",
            "crates/interp/src/check/witness",
            "crates/interp/src/finalize",
        ],
        decisions: REPORT_DECISIONS,
    },
    DecisionSurface {
        modules: &[
            "src",
            "crates/cranelift/src",
            "crates/cuda/src",
            "crates/gpu/src",
            "crates/host/src",
            "crates/metal/src",
            "crates/ptx/src",
            "crates/trace/src/row",
            "crates/trace/src/search",
        ],
        decisions: ROW_DECISIONS,
    },
    DecisionSurface {
        modules: &["src/dispatch/policy", "src/report/fallback"],
        decisions: FALLBACK_DECISIONS,
    },
    DecisionSurface {
        modules: &["src", "crates"],
        decisions: STOP_DECISIONS,
    },
];

/// A production module allowed to read process environment variables directly
#[derive(Clone, Copy, Debug)]
pub struct EnvVarOwner {
    /// Relative path to the owning production source file
    pub file: &'static str,
    /// Why this module is the single owner for its environment variables
    pub why: &'static str,
}

/// Production modules allowed to read environment variables through `std::env`
pub const ENV_VAR_OWNERS: &[EnvVarOwner] = &[
    EnvVarOwner {
        file: "crates/cuda/src/driver/api.rs",
        why: "owns WARPSPEC_LIBCUDA for CUDA driver library lookup",
    },
    EnvVarOwner {
        file: "crates/cuda/src/nvrtc.rs",
        why: "owns WARPSPEC_NVRTC and CUDA/Python NVRTC discovery environment variables",
    },
    EnvVarOwner {
        file: "crates/host/src/checkpoint.rs",
        why: "owns WARPSPEC_PAUSE_AT_DEPTH for checkpoint pause-depth injection",
    },
    EnvVarOwner {
        file: "crates/host/src/lib.rs",
        why: "owns EXIT_REQUEST_ENV and EXIT_MODEL_ENV for standalone runner handoff",
    },
    EnvVarOwner {
        file: "crates/host/src/liveness.rs",
        why: "owns WARPSPEC_LIVE_SPILL_RAM and platform cache/temp paths for liveness spill",
    },
    EnvVarOwner {
        file: "crates/host/src/progress.rs",
        why: "owns the host progress-reporting toggle environment variable",
    },
    EnvVarOwner {
        file: "crates/host/src/simulate.rs",
        why: "owns the simulation generator mode environment toggle",
    },
    EnvVarOwner {
        file: "crates/host/src/storage.rs",
        why: "owns WARPSPEC_LIVE_SPILL_RAM for storage admission budgeting",
    },
    EnvVarOwner {
        file: "crates/interp/src/host.rs",
        why: "owns live host adapter PATH and TLA+ IOEnv lookups",
    },
    EnvVarOwner {
        file: "crates/sema/src/order.rs",
        why: "owns reading the whole environment for the compiler's System.getenv order",
    },
    EnvVarOwner {
        file: "src/cache.rs",
        why: "owns cache directory resolution including XDG_CACHE_HOME",
    },
    EnvVarOwner {
        file: "src/cache/policy.rs",
        why: "owns cache eviction limit environment parsing",
    },
    EnvVarOwner {
        file: "src/commands/cache.rs",
        why: "owns WARPSPEC_CACHE_MAX parsing for the cache CLI subcommand",
    },
    EnvVarOwner {
        file: "src/conform.rs",
        why: "owns conformance-harness TLC environment forwarding",
    },
    EnvVarOwner {
        file: "src/device/eligibility.rs",
        why: "owns WARPSPEC_NO_GPU for GPU eligibility gating",
    },
    EnvVarOwner {
        file: "src/dispatch/gpu_report.rs",
        why: "owns WARPSPEC_ARCH for GPU architecture reporting",
    },
    EnvVarOwner {
        file: "src/download.rs",
        why: "owns CI environment detection for non-interactive downloads",
    },
    EnvVarOwner {
        file: "src/java.rs",
        why: "owns Java runtime discovery environment variables",
    },
    EnvVarOwner {
        file: "src/progress.rs",
        why: "owns the CLI progress interval override environment variable",
    },
    EnvVarOwner {
        file: "src/report/render/tlc.rs",
        why: "owns TLC_STOP_TAG_ENV for TLC-format stop tag rendering",
    },
    EnvVarOwner {
        file: "src/request.rs",
        why: "owns CLI request and temporary-flag environment variable parsing",
    },
    EnvVarOwner {
        file: "src/runner/rustc.rs",
        why: "owns CARGO lookup when launching the standalone rustc runner",
    },
    EnvVarOwner {
        file: "src/sany.rs",
        why: "owns TLA_PATH lookup for SANY module resolution",
    },
    EnvVarOwner {
        file: "src/tier0.rs",
        why: "owns tier-0 compilation deadline and backend plan environment overrides",
    },
    EnvVarOwner {
        file: "src/tlc.rs",
        why: "owns TLC subprocess environment forwarding",
    },
    EnvVarOwner {
        file: "src/upgrade/owner.rs",
        why: "owns PATH, PATHEXT, CARGO_HOME, CARGO_INSTALL_ROOT, NIX_STORE_DIR, and HOME/USERPROFILE for install ownership checks",
    },
    EnvVarOwner {
        file: "src/upgrade/release.rs",
        why: "owns release API/download overrides and SystemRoot for self-upgrade",
    },
];

/// A soundness, dispatch, or admission policy type that must not silently `#[derive(Default)]`
#[derive(Clone, Copy, Debug)]
pub struct ForbiddenDefault {
    /// Relative path to the file defining the type
    pub file: &'static str,
    /// Struct or enum name
    pub type_name: &'static str,
    /// Why a derived default would weaken soundness, dispatch, or admission contracts
    pub why: &'static str,
}

/// Policy types whose callers must choose values explicitly rather than rely on `#[derive(Default)]`
pub const FORBIDDEN_DEFAULT_DERIVES: &[ForbiddenDefault] = &[
    ForbiddenDefault {
        file: "crates/sema/src/startup.rs",
        type_name: "CompileTarget",
        why: "callers must choose CPU vs GPU execution explicitly",
    },
    ForbiddenDefault {
        file: "crates/sema/src/startup.rs",
        type_name: "EffectGrant",
        why: "callers must choose whether runtime effects are denied or granted explicitly",
    },
    ForbiddenDefault {
        file: "crates/sema/src/startup.rs",
        type_name: "ModelPurpose",
        why: "verdict-ready models and speculative probes must never be confused by a default",
    },
    ForbiddenDefault {
        file: "crates/sema/src/startup.rs",
        type_name: "CompileRequest",
        why: "a compilation request must state both purpose and target explicitly",
    },
    ForbiddenDefault {
        file: "crates/abi/src/effect_gate.rs",
        type_name: "EffectGate",
        why: "effect authority must be minted explicitly per check",
    },
    ForbiddenDefault {
        file: "crates/abi/src/effect_gate.rs",
        type_name: "ProbeLedger",
        why: "speculative effect ledgers must be opened explicitly",
    },
    ForbiddenDefault {
        file: "src/dispatch/policy.rs",
        type_name: "Policy",
        why: "fallback and engine-selection policy must be chosen explicitly",
    },
    ForbiddenDefault {
        file: "src/tier0.rs",
        type_name: "RacePolicy",
        why: "tier-0 race mode (first-wins, named, or compare-both) must be chosen explicitly",
    },
    ForbiddenDefault {
        file: "src/tier0.rs",
        type_name: "RaceEngine",
        why: "named tier-0 engine selection must never silently default",
    },
    ForbiddenDefault {
        file: "src/report/fallback.rs",
        type_name: "FallbackKind",
        why: "every fallback must record a concrete cause rather than a default variant",
    },
    ForbiddenDefault {
        file: "crates/host/src/storage.rs",
        type_name: "ResolvedStorage",
        why: "storage admission budgets must be resolved explicitly from host limits",
    },
    ForbiddenDefault {
        file: "crates/interp/src/load/options.rs",
        type_name: "Options",
        why: "interpreter load options own explicit semantic defaults rather than a silent derive",
    },
    ForbiddenDefault {
        file: "crates/syntax/src/cfg.rs",
        type_name: "Limits",
        why: "config parsing bounds must be constructed explicitly to match TLC",
    },
    ForbiddenDefault {
        file: "src/cache/policy.rs",
        type_name: "Limits",
        why: "cache eviction limits must be configured explicitly",
    },
    ForbiddenDefault {
        file: "crates/cuda/src/search.rs",
        type_name: "Options",
        why: "CUDA search options must specify device and table sizing explicitly",
    },
    ForbiddenDefault {
        file: "crates/metal/src/bfs.rs",
        type_name: "Options",
        why: "Metal BFS options must specify visited-table sizing explicitly",
    },
    ForbiddenDefault {
        file: "crates/metal/src/compact.rs",
        type_name: "Options",
        why: "Metal compact search options must specify bucket sizing explicitly",
    },
];
