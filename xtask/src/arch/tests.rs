use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use tempfile::TempDir;

use super::check_workspace;
use super::citations::navigation;
use super::deps::{DepKind, WorkspaceDeps};
use super::report::{ArchReport, Found, Location, RuleKind};
use super::rules::{
    BACKEND_CRATES, BUILD_DECODERS, DECISION_SURFACES, FORBIDDEN_EDGES, HEAP_LATTICES, Legacy,
    OptionalBinary, Pattern, REACHABLE_CRATES, RETIRED_MODULES, RUSTC_TESTS, RustcTest,
    SINGLE_OWNERS, SLOT_FUNCTIONS, Scope, SingleOwner, TEST_GATE, TEST_HELPERS, TestHelper,
};
use crate::util;

/// The tests `path` may run `rustc` in, except for `missing`
fn rustc_tests(path: &str, missing: &str) -> String {
    RUSTC_TESTS
        .iter()
        .filter(|t| t.path == path && t.test != missing)
        .map(|t| format!("fn {}() {{ run(\"rustc\"); }}\n", t.test))
        .collect()
}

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
        f.write(
            "README.md",
            "See [the CLI](docs/cli.md) and target/release/warpspec.",
        );
        f.write("src/README.md", "See `src/dispatch.rs`.");
        f.write("docs/cli.md", "");
        f.write("docs/architecture.md", "See `src/dispatch.rs`.");
        f.write("xtask/src/lib.rs", "pub mod completion; pub mod bench;");
        f.write(
            "xtask/src/completion.rs",
            "pub enum BuildReceipt {}\npub enum Capture {}\npub enum Cause {}\n\
             pub enum Change {}\npub enum Completion {}\n",
        );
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
            "crates/sema/src/startup.rs",
            "pub enum EffectGrant { Denied, Runtime }\n\
             pub enum CompileTarget { Cpu(EffectGrant), Gpu }\n\
             pub enum ModelPurpose { VerdictReady, Probe }\n\
             pub struct CompileRequest;\n",
        );
        f.write("crates/gen/src/pipeline/lower/walk/effect.rs", "");
        f.write("tests/soundness_audit/runtime_effects.rs", "");
        f.write("tests/duplicate_init.rs", "");
        f.write("tests/widen.rs", "");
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
            "crates/sema/src/symmetry.rs",
            r#"
            pub struct SymmetryGroup<T>(Vec<T>);
            pub struct GroupOrder(Vec<u32>);
            pub enum FactorSupport { None, Coupled }
            pub enum SymmetryError { TimedOut }
            "#,
        );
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
        f.write(
            "crates/metal/src/runtime.rs",
            "impl Gpu { pub fn compile_cached(&self) {} }\n",
        );
        f.write(
            "crates/cuda/src/compile.rs",
            "pub fn load(d: &Device) { d.load_module(); }\n",
        );
        f.write(
            "crates/cuda/src/live.rs",
            "pub fn open(d: &Device) { d.load_module(); }\n",
        );
        f.write(
            "crates/cuda/src/driver/module.rs",
            "impl Device { pub(crate) fn load_module(&self) {} }\n",
        );
        f.write("crates/interp/src/load.rs", "mod modules;\nmod options;\n");
        f.write("crates/interp/src/load/options.rs", "pub struct Options;\n");
        f.write(
            "crates/interp/src/load/modules.rs",
            "pub fn spec(p: &str) -> String { std::fs::read_to_string(p).unwrap() }\n",
        );
        f.write(
            "crates/interp/src/diag.rs",
            "pub enum ContinueKind {}\npub struct ContinueFailure;\n\
             pub fn dump(p: &str) { std::fs::write(p, \"\").unwrap() }\n",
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
            "mod cache;\nmod dispatch;\nmod interp;\nmod report;\nmod runner;\nmod tier0;\nfn main() {}\n",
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
            "pub fn search(r: &R) -> E { compiled::claim_alone(r) }\n",
        );
        f.write(
            "src/runner/jit.rs",
            r#"
            pub fn table() -> T { T { successors: Some(successors) } }
            fn successors(m: &M) { m.traced.walk(1) }
            "#,
        );
        f.write(
            "src/report.rs",
            "mod answer;\nmod draft;\nmod fallback;\npub mod transcript;\n",
        );
        f.write(
            "src/report/answer.rs",
            "pub fn settled_message(v: &Verdict) {}\n",
        );
        f.write("src/report/draft.rs", "pub fn close_stop() {}\n");
        f.write("src/report/fallback.rs", "pub enum FallbackKind {}\n");
        f.write("src/cache.rs", "mod lease;\nmod policy;\n");
        f.write("src/cache/lease.rs", "pub struct ArtifactLease;\n");
        f.write("src/cache/policy.rs", "pub struct Limits;\n");
        f.write(
            "src/tier0.rs",
            "pub struct Race;\npub enum RacePolicy {}\npub enum RaceEngine {}\n",
        );
        f.write("crates/trace/src/lib.rs", "pub mod row;\npub mod search;\n");
        f.write("crates/trace/src/search.rs", "");
        f.write("crates/trace/src/row.rs", "pub enum RowEnd {}\n");
        f.write(
            "crates/host/src/lib.rs",
            "pub mod search;\npub mod storage;\n",
        );
        f.write("crates/host/src/search.rs", "mod row;\n");
        f.write("crates/abi/src/kani_proofs.rs", "");
        f.write("crates/host/src/search/row.rs", "pub enum RowStop {}\n");
        f.write(
            "crates/host/src/storage.rs",
            "pub struct ResolvedStorage;\n",
        );
        f.write(
            "crates/abi/src/fault.rs",
            "pub enum TrapClass {}\npub enum TrapReason {}\n",
        );
        f.write("crates/abi/src/packed.rs", "pub struct Packed;\n");
        f.write(
            "crates/abi/src/wire/stop.rs",
            "pub enum StopDisposition {}\npub enum StopTag {}\n",
        );
        f.write(
            "crates/abi/src/effect_gate.rs",
            "pub struct EffectGate;\npub struct ProbeLedger;\n",
        );
        f.write("crates/syntax/src/lib.rs", "pub mod cfg;\n");
        f.write("crates/syntax/src/cfg.rs", "pub struct Limits;\n");
        f.append("crates/cuda/src/lib.rs", "pub mod search;");
        f.write("crates/cuda/src/search.rs", "pub struct Options;\n");
        f.append("crates/metal/src/lib.rs", "pub mod bfs;\npub mod compact;");
        f.write("crates/metal/src/bfs.rs", "pub struct Options;\n");
        f.write("crates/metal/src/compact.rs", "pub struct Options;\n");
        f.write(
            "crates/interp/src/startup/checks.rs",
            "pub struct ResolvedChecks;\n",
        );
        f.write(
            "crates/interp/src/check/verdict.rs",
            "pub enum Verdict {}\n",
        );
        f.write("crates/interp/src/check/stop.rs", "pub enum Stop {}\n");
        for module in DECISION_SURFACES.iter().flat_map(|s| s.modules) {
            if let Some(name) = module.strip_prefix("crates/interp/src/check/") {
                let file = format!("{module}.rs");
                if !f.root().join(&file).is_file() {
                    f.write(&file, "");
                }
                f.append("crates/interp/src/check.rs", &format!("mod {name};"));
            }
        }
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
        f.write(
            "src/dispatch.rs",
            "mod policy;\nuse warpspec_abi::wire::claim::Stop as ClaimStop;\npub fn run() {}\n",
        );
        f.write(
            "src/dispatch/policy.rs",
            "pub enum Policy {}\npub fn claim_decline() {}\n",
        );
        let runs = r#"
            #[test]
            fn runs() {
                let out = Command::new(env!("CARGO_BIN_EXE_warpspec")).output().unwrap();
                assert!(out.status.success());
            }
            "#;
        let about_rustc = rustc_tests("tests/check.rs", "");
        f.write("tests/check.rs", &format!("{runs}{about_rustc}"));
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

    /// The owner and citation checks alone
    fn navigate(&self) -> ArchReport {
        let mut found = Found::default();
        navigation(self.root(), &mut found);
        found.into_report()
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
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n{deps}")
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
    assert!(f.kinds().contains(&RuleKind::MissingSource));
    assert!(f.kinds().contains(&RuleKind::MissingCapability {
        name: "compiled-effects-lowering",
    }));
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
    for (path, outside) in [
        ("tests/parity.rs", false),
        ("crates/gen/tests/support/parity.rs", true),
    ] {
        let f = Fixture::clean();
        f.write(path, test);
        let report = f.check(&clean_deps());
        let mut kinds = optional(&[
            OptionalBinary::RuntimeVariable,
            OptionalBinary::BuildDirectory,
            OptionalBinary::OptionalHelper,
            OptionalBinary::SkippedTest,
        ]);
        kinds.extend(outside.then_some(RuleKind::CliRunOutsidePackage));
        assert_eq!(report.kinds(), kinds, "{report}");
        let lines: Vec<_> = report
            .violations()
            .iter()
            .map(|v| (&v.at, v.lines.as_slice()))
            .collect();
        let at = Location::Path(PathBuf::from(path));
        let mut want = vec![(&at, &[3][..]), (&at, &[9]), (&at, &[2]), (&at, &[20])];
        want.extend(outside.then_some((&at, &[3][..])));
        assert_eq!(lines, want);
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
fn a_command_line_run_outside_its_package_fails() {
    for text in [
        r#"const BIN: &str = env!("CARGO_BIN_EXE_warpspec");"#,
        r#"fn build() { cargo().args(["build", "--locked", "--bin", "warpspec"]).status().unwrap(); }"#,
        r#"fn build() { cargo().args(["run", "-p", "warpspec", "--"]).status().unwrap(); }"#,
        r#"fn build() { cargo().arg("--package=warpspec").status().unwrap(); }"#,
        r#"fn t() { std::process::Command::new("warpspec").arg("check").status().unwrap(); }"#,
    ] {
        for path in ["crates/gen/tests/cli.rs", "crates/gen/tests/support/cli.rs"] {
            let f = Fixture::clean();
            f.write(path, text);
            let report = f.check(&clean_deps());
            assert_eq!(
                report.kinds(),
                only(RuleKind::CliRunOutsidePackage),
                "{text}\n{report}"
            );
        }
        let f = Fixture::clean();
        f.write("tests/cli.rs", text);
        let report = f.check(&clean_deps());
        assert!(report.is_clean(), "{text}\n{report}");
    }

    let f = Fixture::clean();
    f.write(
        "crates/host/tests/other.rs",
        r#"
        // env!("CARGO_BIN_EXE_warpspec")
        const HOST: &str = env!("CARGO_BIN_EXE_warpspec-host");
        fn build() { cargo().args(["build", "-p", "warpspec-host", "--bin", "warpspec-host"]); }
        fn tool() -> &'static str { "warpspec" }
        "#,
    );
    let report = f.check(&clean_deps());
    assert!(report.is_clean(), "{report}");
}

#[test]
fn a_backend_loop_that_always_runs_rustc_fails() {
    for (text, line) in [
        (r#"fn t() { for b in ["jit", "rustc"] { run(b); } }"#, 1),
        (
            r#"fn t() { ["rustc", AUTO_COLD].into_iter().for_each(run); }"#,
            1,
        ),
        (
            r#"const BACKENDS: [&str; 2] = ["jit", "rustc"];
            fn t() { for b in BACKENDS { run(b); } }"#,
            2,
        ),
        (
            r#"const ALL: &[&str] = &["interp", harness::AUTO_COLD, "rustc"];
            fn t() {
                let (code, v) = check(ALL);
                for b in ALL.iter().copied() { run(b); }
            }"#,
            4,
        ),
        (
            r#"fn t(guard: Guard) {
                let backends: &[&str] = match guard {
                    Guard::Eager => &["jit", "rustc"],
                    Guard::Lazy => &["interp"],
                };
                for &b in backends { run(b); }
            }"#,
            6,
        ),
        (
            r#"fn t(forced: bool) {
                let more: &[&str] = if forced { &["jit", "rustc"] } else { &[] };
                for b in ["interp"].iter().chain(more) { run(b); }
            }"#,
            3,
        ),
        (
            r#"fn t() {
                for (name, backends) in [("A", &["jit", "rustc"][..]), ("B", &["jit"])] {
                    for b in backends { run(name, b); }
                }
            }"#,
            3,
        ),
        (
            r#"const CASES: &[Case] = &[Case { name: "A", backends: &["jit", "rustc"] }];
            fn t() { for c in CASES { for b in c.backends { run(c.name, b); } } }"#,
            2,
        ),
        (
            r#"pub(crate) const EVERY: [&str; 2] = ["jit", "rustc"];"#,
            1,
        ),
    ] {
        for path in ["tests/loops.rs", "crates/gen/tests/loops.rs"] {
            let f = Fixture::clean();
            f.write(path, text);
            let report = f.check(&clean_deps());
            assert_eq!(
                report.kinds(),
                only(RuleKind::UngatedRustcRun),
                "{text}\n{report}"
            );
            let lines: Vec<_> = report
                .violations()
                .iter()
                .map(|v| v.lines.clone())
                .collect();
            assert_eq!(lines, [[line]], "{text}\n{report}");
        }
    }
}

#[test]
fn a_rustc_run_outside_a_list_of_backends_fails() {
    for (shape, text, line) in [
        (
            "a tuple",
            r#"fn t() {
                for (backend, exit) in [("jit", 1), ("rustc", 1)] { run(backend, exit); }
            }"#,
            2,
        ),
        (
            "a tuple of a constant",
            r#"const RUNS: [(&str, &str); 2] = [("interp", "--compact"),
                ("rustc", "--compact")];
            fn t() { for (backend, mode) in RUNS { run(backend, mode); } }"#,
            2,
        ),
        (
            "a nested slice",
            r#"fn t() {
                for flags in [&["--cpu-backend", "jit"][..],
                    &["--cpu-backend", "rustc", "--compact"]] { run(flags); }
            }"#,
            3,
        ),
        (
            "a slice of one",
            r#"fn t() { for flags in [&["jit"], &["rustc"]] { run(flags); } }"#,
            1,
        ),
        (
            "a macro's argument",
            r#"macro_rules! backend_tests {
                ($name:ident, $backend:literal) => {
                    #[test]
                    fn $name() { run($backend); }
                };
            }
            backend_tests!(jit, "jit");
            backend_tests!(rustc, "rustc");"#,
            8,
        ),
        (
            "a lone call",
            r#"fn t() { run(&["check", "--cpu-backend", "rustc"]); }"#,
            1,
        ),
        (
            "a lone name",
            r#"fn t() { let v = check(&spec, "rustc"); }"#,
            1,
        ),
        (
            "a flag in one word",
            r#"fn t() { run(&["check", "--cpu-backend=rustc"]); }"#,
            1,
        ),
        (
            "a kept value",
            r#"fn t(a: bool) { let b = if a { "jit" } else { "rustc" }; run(b); }"#,
            1,
        ),
        (
            "a struct's field",
            r#"fn t() { run(Search { backend: "rustc", workers: 2 }); }"#,
            1,
        ),
        (
            "an enum's value",
            r#"fn t() { for s in [Search("jit", 1), Search("rustc", 2)] { s.run(); } }"#,
            1,
        ),
        (
            "a list passed on",
            r#"fn t() { all_agree(&spec, &["jit", "rustc"]); }"#,
            1,
        ),
        (
            "a condition of its own, which leaves the test empty",
            r#"fn t() { if test_rustc_enabled() { run("rustc"); } }"#,
            1,
        ),
    ] {
        let f = Fixture::clean();
        f.write("tests/runs.rs", text);
        let report = f.check(&clean_deps());
        assert_eq!(
            report.kinds(),
            only(RuleKind::UngatedRustcRun),
            "{shape}\n{report}"
        );
        let lines: Vec<_> = report
            .violations()
            .iter()
            .map(|v| v.lines.clone())
            .collect();
        assert_eq!(lines, [[line]], "{shape}\n{report}");
    }
}

#[test]
fn a_rustc_run_the_harness_keeps_back_passes() {
    for text in [
        r#"fn t() {
            for (backend, exit) in active_rows([("jit", 1), ("rustc", 1)], |row| row.0) {
                run(backend, exit);
            }
        }"#,
        r#"macro_rules! backend_tests {
            ($name:ident, $backend:literal) => {
                #[test]
                fn $name() { for b in active_backends(&[$backend]) { run(b); } }
            };
        }
        backend_tests!(rustc, "rustc");"#,
        r#"fn modes(all: &[&str]) -> Vec<Mode> { active_backends(all).map(mode).collect() }
        fn t() { for m in modes(&["jit", "rustc"]) { run(m); } }"#,
        r#"fn t(b: &str) { if b == "rustc" { run(&["--cpu-backend", "rustc"]); } }"#,
        // names of the backend that start nothing
        r#"fn t(b: &str, v: &Value) {
            let compiled = matches!(b, "jit" | "rustc") || b == "rustc" || Some("rustc") == other;
            assert_eq!(v["backend"], "rustc");
            let build = &v["rustc"];
            let name = match b { "rustc" => "rustc", other => other };
            for tool in ["cargo", "rustc", "rustup"] { hide(tool); }
            Command::new("rustc").arg("-vV").status();
        }"#,
    ] {
        let f = Fixture::clean();
        f.write("tests/runs.rs", text);
        let report = f.check(&clean_deps());
        assert!(report.is_clean(), "{text}\n{report}");
    }
}

#[test]
fn a_test_that_returns_where_rustc_is_left_out_fails() {
    for text in [
        "fn t() { if !test_rustc_enabled() { return; } check(); }",
        "fn t() { if !crate::harness::test_rustc_enabled() { note(); return; } check(); }",
        "fn t() { if test_rustc_enabled() { check() } else { skip() } if !test_rustc_enabled() { return } }",
    ] {
        let f = Fixture::clean();
        f.write("tests/runs.rs", text);
        let report = f.check(&clean_deps());
        assert_eq!(
            report.kinds(),
            only(RuleKind::RustcTestReturns),
            "{text}\n{report}"
        );
    }
}

#[test]
fn a_rustc_exception_covers_its_test_alone_and_goes_with_it() {
    let RustcTest { path, test, .. } = RUSTC_TESTS[0];
    let others = rustc_tests(path, test);
    for (text, want) in [
        (format!("fn {test}() {{ run(\"rustc\"); }}"), None),
        (
            format!("fn {test}() {{ run(\"rustc\"); }}\nfn another() {{ run(\"rustc\"); }}"),
            Some(RuleKind::UngatedRustcRun),
        ),
        (
            format!("fn {test}() {{ run(\"jit\"); }}"),
            Some(RuleKind::StaleRustcTest { test }),
        ),
        (
            "fn renamed() {}".to_owned(),
            Some(RuleKind::StaleRustcTest { test }),
        ),
    ] {
        let f = Fixture::clean();
        f.write(path, &format!("{others}{text}"));
        let report = f.check(&clean_deps());
        let want: BTreeSet<_> = want.into_iter().collect();
        assert_eq!(report.kinds(), want, "{text}\n{report}");
    }
}

#[test]
fn a_unit_test_builds_a_runner_only_through_the_gate() {
    let build = "rustc::prepare(&p, &r).unwrap().build(dir)";
    let arms = format!("match engine {{ Engine::Jit => jit(), Engine::Rustc => {build} }}");
    let gate = r#"active_rows([("jit", Engine::Jit), ("rustc", Engine::Rustc)], |row| row.0)"#;
    for (shape, text, clean) in [
        (
            "a gated row",
            format!("fn t() {{ for (_, engine) in {gate} {{ {arms}; }} }}"),
            true,
        ),
        (
            "a product owner",
            format!("use warpspec_abi::wire::claim::Stop as ClaimStop; fn prepare() {{ {build} }}"),
            true,
        ),
        (
            "a model only emitted",
            "fn t() { rustc::prepare(&p, &r).unwrap().label(); rustc::prepare(&p, &r).is_err(); \
             matches!(runner::rustc::prepare(&p, &r), Err(_)); }"
                .to_owned(),
            true,
        ),
        (
            "a build handed to a helper",
            "fn t() { run(rustc::prepare(&p, &r).unwrap()); }".to_owned(),
            false,
        ),
        (
            "a source kept",
            "fn t() { let source = rustc::prepare(&p, &r).unwrap(); source.build(dir); }"
                .to_owned(),
            false,
        ),
        (
            "an ungated row",
            format!("fn t() {{ for engine in [Engine::Jit, Engine::Rustc] {{ {arms}; }} }}"),
            false,
        ),
        ("a lone build", format!("fn t() {{ {build}; }}"), false),
        (
            "a build beside the gated arm",
            format!("fn t() {{ for (_, engine) in {gate} {{ {arms}; }} {build}; }}"),
            false,
        ),
        (
            "a second engine past the gate",
            format!(
                "fn t() {{ for (_, engine) in {gate} {{ {arms}; }} let engine = Engine::Rustc; {arms}; }}"
            ),
            false,
        ),
        (
            "an arm for an engine from elsewhere",
            format!("fn t(engine: Engine) {{ {arms}; }}"),
            false,
        ),
        (
            "an import",
            "use crate::runner::rustc::{prepare, Runner};".to_owned(),
            false,
        ),
        (
            "a renamed import",
            "use crate::runner::rustc::prepare as build;".to_owned(),
            false,
        ),
        (
            "a function kept",
            "const BUILD: Build = rustc::prepare;".to_owned(),
            false,
        ),
    ] {
        let f = Fixture::clean();
        let (path, text) = if shape == "a product owner" {
            ("src/dispatch.rs", text)
        } else {
            (
                "src/dispatch/tests.rs",
                format!("#[cfg(test)]\nmod tests {{ {text} }}"),
            )
        };
        f.write(path, &text);
        let report = f.check(&clean_deps());
        let want: BTreeSet<_> = (!clean)
            .then_some(RuleKind::UngatedRustcRun)
            .into_iter()
            .collect();
        assert_eq!(report.kinds(), want, "{shape}: {text}\n{report}");
    }

    // a suite that includes the runner's source is held to the same
    let f = Fixture::clean();
    f.write(
        "tests/builds.rs",
        &format!("#[test]\nfn t() {{ {build}; }}"),
    );
    let report = f.check(&clean_deps());
    assert_eq!(
        report.kinds(),
        BTreeSet::from([RuleKind::UngatedRustcRun]),
        "{report}"
    );
}

#[test]
fn backend_lists_the_harness_filters_pass() {
    for text in [
        r#"fn t() { for b in harness::active_backends(&["jit", "rustc"]) { run(b); } }"#,
        r#"pub const ALL: BackendList = BackendList { all: &["jit", "rustc"], fast: &["jit"] };
        fn t() { for b in ALL { run(b); } }"#,
        r#"const ALL: &[&str] = &["jit", "rustc"];
        fn t() {
            let active = active_backends(ALL);
            for b in &active { assert!(ALL.contains(b)); }
            for v in reports(ALL) { for state in v.trace { check(state); } }
        }"#,
        r#"const RUNS: [&str; 2] = ["jit", "rustc"];
        fn t() {
            for (b, want) in RUNS.into_iter().zip(WANT) {
                if b == "rustc" && !test_rustc_enabled() { continue; }
                run(b, want);
            }
        }"#,
        r#"fn t(c: &Case) { for b in active_backends(c.backends) { run(b); } }
        fn cases() -> Case { Case { backends: &["jit", "rustc"] } }"#,
        // a table whose rows each hold a list
        r#"const CASES: &[Case] = &[Case { name: "A", backends: &["jit", "rustc"] }];
        fn t() {
            for c in CASES { for b in active_backends(c.backends) { run(c.name, b); } }
            let rows = [(&["jit", "rustc"][..], "A"), (&["jit"], "B")];
            for (backends, name) in rows.iter() { reports(backends, name); }
        }"#,
        // a pattern, and lists of other things
        r#"fn t(b: &str) {
            let compiled = matches!(b, "jit" | "rustc");
            for tool in ["cargo", "rustc", "rustup"] { hide(tool); }
            for b in ["jit", "interp"] { run(b); }
        }"#,
    ] {
        let f = Fixture::clean();
        f.write("tests/loops.rs", text);
        let report = f.check(&clean_deps());
        assert!(report.is_clean(), "{text}\n{report}");
    }

    let f = Fixture::clean();
    f.write(
        TEST_GATE,
        r#"fn t() { for b in ["jit", "rustc"] { assert!(known(b)); } }"#,
    );
    let report = f.check(&clean_deps());
    assert!(report.is_clean(), "{report}");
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
    let kinds = f.kinds();
    assert!(kinds.contains(&RuleKind::MissingSource));
    assert!(kinds.contains(&RuleKind::MissingCapability {
        name: "runtime-effects-audit",
    }));
    assert!(kinds.contains(&RuleKind::MissingCapability {
        name: "duplicate-init-suite",
    }));
    assert!(kinds.contains(&RuleKind::MissingCapability {
        name: "widen-suite",
    }));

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

/// A match on `name` that takes the variants it does not name
fn catch_all(name: &str) -> String {
    format!("fn bad(x: {name}) {{ match x {{ {name}::A => (), _ => () }} }}")
}

/// A production file of the clean fixture in the decision module `module`
fn decision_file(module: &str) -> String {
    match module {
        "src" => "src/interp.rs".into(),
        "crates" => "crates/intern/src/arena.rs".into(),
        "crates/gen/src" => "crates/gen/src/pipeline.rs".into(),
        "xtask/src" => "xtask/src/bench.rs".into(),
        "crates/host/src" => "crates/host/src/search.rs".into(),
        _ if module.ends_with("/src") => format!("{module}/run.rs"),
        _ => format!("{module}.rs"),
    }
}

#[test]
fn required_capabilities_fail_when_deleted_or_stripped() {
    let f = Fixture::clean();
    f.write(
        "crates/sema/src/startup.rs",
        "pub enum EffectGrant { Denied }\n\
         pub enum CompileTarget { Cpu(EffectGrant), Gpu }\n\
         pub enum ModelPurpose { VerdictReady, Probe }\n\
         pub struct CompileRequest;\n",
    );
    assert_eq!(
        f.kinds(),
        only(RuleKind::MissingCapability {
            name: "compiled-effects-grant",
        })
    );

    let f = Fixture::clean();
    fs::remove_file(f.root().join("tests/soundness_audit/runtime_effects.rs")).unwrap();
    assert_eq!(
        f.kinds(),
        only(RuleKind::MissingCapability {
            name: "runtime-effects-audit",
        })
    );
}

#[test]
fn every_decision_rejects_a_catch_all_in_each_module_it_covers() {
    for surface in DECISION_SURFACES {
        for module in surface.modules {
            for decision in surface.decisions {
                let file = decision_file(module);
                let f = Fixture::clean();
                f.append(&file, &catch_all(decision.name));
                let report = f.check(&clean_deps());
                assert_eq!(
                    report.kinds(),
                    only(RuleKind::WildcardDecision),
                    "{} in {file}: {report}",
                    decision.name
                );
                assert_eq!(
                    report.violations()[0].at,
                    Location::Path(file.clone().into())
                );

                // a module that is split keeps its rule in every part
                let f = Fixture::clean();
                f.append(&file, "mod part;");
                f.write(
                    &format!("{}/part.rs", file.trim_end_matches(".rs")),
                    &catch_all(decision.name),
                );
                assert_eq!(
                    f.kinds(),
                    only(RuleKind::WildcardDecision),
                    "{} in a part of {file}",
                    decision.name
                );

                // and a test may take the rest
                let f = Fixture::clean();
                f.append(
                    &file,
                    &format!("#[cfg(test)]\nmod probe {{ {} }}", catch_all(decision.name)),
                );
                let report = f.check(&clean_deps());
                assert!(report.is_clean(), "{} in a test: {report}", decision.name);
            }
        }
    }
}

#[test]
fn a_decision_match_binds_only_its_own_surface_and_boundary() {
    for (file, code) in [
        // the inner match reads another value
        (
            "xtask/src/bench.rs",
            "fn good(c: Completion) { match c { Completion::Fallback(_) => match x { 1 => (), _ => () }, \
             Completion::TimedOut => () } }"
                .to_owned(),
        ),
        // another crate's type of the same name
        ("crates/intern/src/arena.rs", catch_all("Verdict")),
        ("src/interp.rs", catch_all("Stop")),
        ("src/runner.rs", catch_all("Cause")),
    ] {
        let f = Fixture::clean();
        f.append(file, &code);
        let report = f.check(&clean_deps());
        assert!(report.is_clean(), "{file}: {report}");
    }
    let f = Fixture::clean();
    f.append(
        "src/report/transcript.rs",
        &format!("use ContinueKind as K;\n{}", catch_all("K")),
    );
    assert_eq!(f.kinds(), only(RuleKind::WildcardDecision));
}

#[test]
fn trap_and_row_outcomes_may_not_fall_through() {
    for (file, code) in [
        (
            "src/dispatch/policy.rs",
            "fn f(r: TrapReason) -> u8 { match r.class() { TrapClass::Encoding => 1, _ => 2 } }",
        ),
        (
            "crates/intern/src/arena.rs",
            "fn f(r: TrapReason) -> u8 { match r { TrapReason::Capacity | TrapReason::SetOrder => 1, other => g(other) } }",
        ),
        (
            "crates/host/src/search.rs",
            "fn f(e: Option<warpspec_trace::row::RowEnd>) { match e { Some(row::RowEnd::Complete { .. }) => (), _ => () } }",
        ),
        (
            "src/dispatch/policy.rs",
            "fn f(k: FallbackKind) -> u8 { match k { FallbackKind::Routed(_) => 1, _ => 2 } }",
        ),
        (
            "src/dispatch/policy.rs",
            "fn f(s: Stop) -> u8 { match s { Stop::Limit(_) => 1, stop => drop(stop) } }",
        ),
    ] {
        let f = Fixture::clean();
        f.append(file, code);
        assert_eq!(f.kinds(), only(RuleKind::WildcardDecision), "{code}");
    }
}

#[test]
fn a_decision_that_moved_fails() {
    for surface in DECISION_SURFACES {
        for decision in surface.decisions {
            let f = Fixture::clean();
            // a mention is no definition
            f.write(
                decision.named_in,
                &format!("// enum {0}\nfn f(x: {0}) {{}}\n", decision.name),
            );
            let report = f.navigate();
            assert!(
                report.violations().iter().any(|v| {
                    v.rule == RuleKind::MissingSource
                        && v.at == Location::Path(decision.named_in.into())
                }),
                "{}: {report}",
                decision.name
            );
        }
        for module in surface.modules.iter().filter(|m| m.contains('/')) {
            let f = Fixture::clean();
            let (file, dir) = (format!("{module}.rs"), f.root().join(module));
            if f.root().join(&file).is_file() {
                fs::remove_file(f.root().join(&file)).unwrap();
            }
            if dir.is_dir() {
                fs::remove_dir_all(dir).unwrap();
            }
            let report = f.navigate();
            assert!(
                report
                    .violations()
                    .iter()
                    .any(|v| v.at == Location::Path(file.clone().into())),
                "{module}: {report}"
            );
        }
    }
}

#[test]
fn a_missing_owner_fails_with_no_pattern_to_match() {
    for rule in SINGLE_OWNERS {
        for owner in rule.owners {
            let f = Fixture::clean();
            fs::remove_file(f.root().join(owner)).unwrap();
            let report = f.navigate();
            let [violation] = report.violations() else {
                panic!("{owner}: {report}");
            };
            assert_eq!(violation.rule, RuleKind::MissingSource);
            assert_eq!(violation.at, Location::Path(owner.into()));
            // a file that owns two jobs is one missing path, reported for the first
            let owned =
                |r: &&SingleOwner| r.owners.contains(owner) && violation.reason.contains(r.job);
            assert!(SINGLE_OWNERS.iter().any(|r| owned(&r)), "{report}");
        }
    }
}

#[test]
fn readmes_cite_live_sources_from_the_checkout_or_the_crate() {
    let f = Fixture::clean();
    f.write(
        "crates/gen/README.md",
        "`src/lib.rs`, `crates/gen/src/`, `crates/*/src`.",
    );
    assert!(f.navigate().is_clean(), "{}", f.navigate());
    for (doc, path) in [
        ("README.md", "crates/gen/src/gone.rs"),
        ("src/README.md", "src/gone.rs"),
        ("crates/gen/README.md", "crates/gen/src/gone.rs"),
        ("crates/gen/README.md", "src/gone"),
        // only a crate's own README may leave the crate out
        ("README.md", "src/lib.rs"),
    ] {
        let f = Fixture::clean();
        f.write(doc, &format!("first line\nsee `{path}`."));
        let report = f.navigate();
        let [violation] = report.violations() else {
            panic!("{doc} {path}: {report}");
        };
        assert_eq!(violation.at, Location::Path(doc.into()));
        assert_eq!(violation.lines, [2]);
        assert!(violation.reason.ends_with(path), "{report}");
    }
    let f = Fixture::clean();
    fs::remove_file(f.root().join("README.md")).unwrap();
    assert_eq!(f.navigate().kinds(), only(RuleKind::MissingSource));
}

#[test]
fn the_architecture_guide_cites_live_sources() {
    let doc = "docs/architecture.md";
    let f = Fixture::clean();
    f.write("crates/gen/tests/e2e.rs", "");
    f.write("specs/regress/ViewTwo.tla", "");
    f.write("specs/regress/ViewTwo.cfg", "");
    f.write(
        doc,
        "`src/dispatch.rs`, `crates/gen/src`, `tests/e2e.rs`, `specs/regress/ViewTwo`, \
         `specs/regress/View*.cfg`, `xtask/target/trace-driver/`, `gen/other/thing`.",
    );
    assert!(f.navigate().is_clean(), "{}", f.navigate());
    for path in [
        "crates/gen/src/gone.rs",
        "src/gone.rs",
        "tests/gone.rs",
        "specs/regress/Gone",
        "specs/regress/Gone*.cfg",
        "docs/gone.md",
    ] {
        let f = Fixture::clean();
        f.write(doc, &format!("first line\nsee `{path}`."));
        let report = f.navigate();
        let [violation] = report.violations() else {
            panic!("{path}: {report}");
        };
        assert_eq!(violation.at, Location::Path(doc.into()), "{path}");
        assert_eq!(violation.lines, [2], "{path}");
    }
    let f = Fixture::clean();
    fs::remove_file(f.root().join(doc)).unwrap();
    assert_eq!(f.navigate().kinds(), only(RuleKind::MissingSource));
}

#[test]
fn a_decision_match_may_not_take_the_rest_however_it_is_spelled() {
    for code in [
        // renamed imports, aliases and qualified paths
        "use a::Change as C; fn f(x: C) { match x { C::Same => (), _ => () } }",
        "use a::{Change as C}; type D = C; fn f(x: D) { match x { D::Same => (), _ => () } }",
        "use a::Change::{self as C}; fn f(x: C) { match x { C::Same => (), _ => () } }",
        "fn f(x: a::b::Change) { match x { a::b::Change::Same => (), _ => () } }",
        "fn f(x: a::Change) { match x { crate::a::Change::Wider { .. } => (), _ => () } }",
        "use a::Change::Same; fn f(x: a::Change) { match x { Same => (), _ => () } }",
        "use a::Change::{Same as S}; fn f(x: a::Change) { match x { S => (), _ => () } }",
        "fn f(x: a::Change) { use a::Change::*; match x { Same => (), _ => () } }",
        "impl Change { fn f(self) { match self { Self::Same => (), _ => () } } }",
        "impl Show for a::Change { fn f(&self) { match self { Self::Same => (), _ => () } } }",
        // catch-alls that bind, and ones in an alternative, a tuple or a wrapper
        "fn f(x: Change) { match x { Change::Same => (), other => drop(other) } }",
        "fn f(x: Change) { match x { Change::Same => (), other @ _ => drop(other) } }",
        "fn f(x: Change) { match x { Change::Same => (), Change::Lost | _ => () } }",
        "fn f(x: &Change) { match x { &Change::Same => (), &_ => () } }",
        "fn f(x: Change) { match (x, 1) { (Change::Same, 1) => (), (_, _) => () } }",
        "fn f(x: Option<Change>) { match x { Some(Change::Same) => (), Some(_) => (), None => () } }",
        "fn f(x: Option<Change>) { match x { Some(Change::Same) => (), _ => () } }",
        // matches inside an arm, a closure and a macro
        "fn f(x: Cause) { match 1 { 1 => match x { Cause::Limit => (), _ => () }, _ => () } }",
        "fn f(x: Cause) { match x { Cause::Limit => g(|| match x { Cause::Limit => (), _ => () }), Cause::Declined(_) => () } }",
        "fn f(x: Cause) { println!(\"{}\", match x { Cause::Limit => 1, rest => 2 }) }",
    ] {
        let f = Fixture::clean();
        f.append("xtask/src/bench.rs", code);
        let report = f.check(&clean_deps());
        assert_eq!(report.kinds(), only(RuleKind::WildcardDecision), "{code}");
    }
    for code in [
        "fn f(x: Change) { match x { Change::Same => (), Change::Wider { .. } | Change::Lost => () } }",
        "fn f(x: Cause) { match x { Cause::Limit => (), Cause::Declined(why) => drop(why), Cause::Trapped(_) => () } }",
        "fn f(x: Change) { match x { Change::Same => (), c @ Change::Lost => drop(c) } }",
        "fn f(x: Result<Change, E>) { match x { Ok(Change::Same) => (), Ok(Change::Lost) => (), Err(e) => drop(e) } }",
        "impl Other { fn f(self) { match self { Self::Same => (), _ => () } } }",
        "use a::Other::*; fn f(x: Change, y: Other) { match y { Same => (), _ => () } }",
        "fn f(x: Change) -> impl Fn() { match 1 { 1 => x, _ => x } }",
    ] {
        let f = Fixture::clean();
        f.append("xtask/src/bench.rs", code);
        let report = f.check(&clean_deps());
        assert!(report.is_clean(), "{code}: {report}");
    }
}

/// Code doing what `pattern` matches, which parses as an item
fn doing(pattern: Pattern) -> String {
    let body = match pattern {
        Pattern::Enum(name) => format!("enum {name} {{ Same }}"),
        Pattern::Struct(name) => format!("struct {name};"),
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
        Scope::Crate("crates/cuda") => "crates/cuda/src/run.rs",
        Scope::Crate("crates/metal") => "crates/metal/src/run.rs",
        Scope::Crate(other) => panic!("no bystander file in {other}"),
    }
}

#[test]
fn each_single_owner_pattern_fails_outside_its_owners_only() {
    for rule in SINGLE_OWNERS {
        let expected = only(RuleKind::SingleOwner { job: rule.job });
        for &pattern in rule.patterns {
            let mut pattern_expected = expected.clone();
            if matches!(
                pattern,
                Pattern::Path("env", "var" | "var_os" | "vars" | "vars_os")
            ) {
                pattern_expected.insert(RuleKind::UnownedEnvRead);
            }
            let code = doing(pattern);
            let file = bystander(rule.scope);
            let f = Fixture::clean();
            f.append(file, &code);
            let report = f.check(&clean_deps());
            assert_eq!(
                report.kinds(),
                pattern_expected,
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
            "pub fn s(r: &R) -> E { warpspec_host::compiled::claim_alone(r) }",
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
        (
            "symmetry-group",
            "crates/interp/src/check.rs",
            "pub enum FactorSupport { Apart, Related }",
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
    f.write("src/interp.rs", cli);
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
            format!("{dead}#[cfg(kani)]\n#[kani::proof]\nfn p() {{ first_rank(kani::any()); }}\n"),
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
            "src/interp.rs",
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

#[test]
fn unowned_env_reads_are_caught_outside_owner_modules() {
    const PIPELINE: &str = "
        pub struct Slot { pub label: String, pub body: crate::builder::Core }
        pub struct Model { pub slots: Vec<Slot> }
        pub struct VerifiedModel<P> { pub model: Model, pub purpose: P }
        ";
    let f = Fixture::clean();
    f.write(
        "crates/gen/src/pipeline.rs",
        r#"
        pub struct Slot { pub label: String, pub body: crate::builder::Core }
        pub struct Model { pub slots: Vec<Slot> }
        pub struct VerifiedModel<P> { pub model: Model, pub purpose: P }
        pub fn bad_var() -> Option<String> { std::env::var("WARPSPEC_ROGUE").ok() }
        pub fn bad_var_os() -> Option<std::ffi::OsString> { std::env::var_os("WARPSPEC_ROGUE") }
        "#,
    );
    let report = f.check(&clean_deps());
    assert_eq!(report.kinds(), only(RuleKind::UnownedEnvRead), "{report}");
    assert_eq!(report.violations().len(), 1);
    assert_eq!(report.violations()[0].lines, vec![5, 6]);

    // each other spelling that reaches the same four functions
    for body in [
        "use std::env::var; pub fn bad() { let _ = var(\"X\"); }",
        "use std::env::{self, var_os as get}; pub fn bad() { let _ = get(\"X\"); }",
        "use std::{env::{vars}, fmt}; pub fn bad() { let _ = vars(); }",
        "pub fn bad() -> usize { std::env::vars().count() }",
        "pub fn bad() -> usize { std::env::vars_os().count() }",
        "use std::env::*; pub fn bad() { let _ = var(\"X\"); }",
        "use std::env as e; pub fn bad() { let _ = e::var(\"X\"); }",
        "use std::env::{self as e}; pub fn bad() { let _ = e::var(\"X\"); }",
        "use std::{env as e, fmt}; pub fn bad() { let _ = e::var(\"X\"); }",
        "use ::std as s; pub fn bad() { let _ = s::process::id(); }",
        "pub fn bad() { use std::env as e; let _ = e::var(\"X\"); }",
    ] {
        let f = Fixture::clean();
        f.write("crates/gen/src/pipeline.rs", &format!("{PIPELINE}{body}"));
        let report = f.check(&clean_deps());
        assert_eq!(
            report.kinds(),
            only(RuleKind::UnownedEnvRead),
            "{body}: {report}"
        );
    }
    // another module named `env`, and what `std::env` has beside variables
    for body in [
        "use crate::env as scope; use crate::env::*;",
        "use std::{env, fmt as f}; pub fn ok() { let _ = env::current_dir(); }",
        "use std::env::{self, consts}; pub fn ok() -> usize { env::args().count() }",
    ] {
        let f = Fixture::clean();
        f.write("crates/gen/src/pipeline.rs", &format!("{PIPELINE}{body}"));
        let report = f.check(&clean_deps());
        assert!(report.is_clean(), "{body}: {report}");
    }

    // allowlisted single-owner env modules, comments, strings, and #[cfg(test)] stay clean
    let f = Fixture::clean();
    f.write(
        "src/cache/policy.rs",
        r#"
        pub struct Limits;
        pub fn from_env() -> Option<String> {
            let _ = std::env::var_os("WARPSPEC_CACHE_MAX");
            std::env::var("WARPSPEC_CACHE_MAX").ok()
        }
        "#,
    );
    f.write(
        "crates/gen/src/pipeline.rs",
        r#"
        //! std::env::var("X") in a doc comment never matches
        pub struct Slot { pub label: String, pub body: crate::builder::Core }
        pub struct Model { pub slots: Vec<Slot> }
        pub struct VerifiedModel<P> { pub model: Model, pub purpose: P }
        pub const NOTE: &str = "std::env::var(\"X\") env::var_os(\"Y\")";
        #[cfg(test)]
        mod tests {
            fn ok_in_tests() {
                let _ = std::env::var("X");
                let _ = std::env::var_os("Y");
            }
        }
        "#,
    );
    let report = f.check(&clean_deps());
    assert!(report.is_clean(), "{report}");
}

#[test]
fn forbidden_default_derive_on_policy_types_is_caught() {
    for (file, type_name, source) in [
        (
            "crates/sema/src/startup.rs",
            "CompileTarget",
            "pub enum EffectGrant { Denied, Runtime }\n\
             #[derive(Clone, Default)]\n\
             pub enum CompileTarget { #[default] Gpu, Cpu(EffectGrant) }\n\
             pub enum ModelPurpose { VerdictReady, Probe }\n\
             pub struct CompileRequest;\n",
        ),
        (
            "crates/abi/src/effect_gate.rs",
            "EffectGate",
            "#[derive(std::default::Default)]\n\
             pub struct EffectGate;\n\
             pub struct ProbeLedger;\n",
        ),
        (
            "src/cache/policy.rs",
            "Limits",
            "#[derive(Debug, Default)]\n\
             pub struct Limits;\n",
        ),
    ] {
        let f = Fixture::clean();
        f.write(file, source);
        let report = f.check(&clean_deps());
        assert_eq!(
            report.kinds(),
            only(RuleKind::ForbiddenDefaultDerive { type_name }),
            "{file}::{type_name}: {report}"
        );
    }

    // manual Default impls and removing derive(Default) stay clean
    let f = Fixture::clean();
    f.write(
        "src/cache/policy.rs",
        "pub struct Limits;\nimpl Default for Limits { fn default() -> Self { Self } }\n",
    );
    let report = f.check(&clean_deps());
    assert!(report.is_clean(), "{report}");

    // deleting a guarded policy type reports MissingSource instead of silently passing
    let f = Fixture::clean();
    f.write("src/cache/policy.rs", "pub struct RenamedLimits;\n");
    let report = f.check(&clean_deps());
    assert_eq!(report.kinds(), only(RuleKind::MissingSource), "{report}");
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
            job: "metal-kernel-load",
        },
        RuleKind::SingleOwner {
            job: "cuda-kernel-load",
        },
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
