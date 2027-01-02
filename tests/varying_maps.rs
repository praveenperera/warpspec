//! Functions whose domain changes from state to state, bags among them: every engine gives
//! pinned TLC's verdict, counts, error and trace, or stops with no answer
//!
//! Each expected answer comes from `tools/tla2tools.jar` with one worker, which
//! `WARPSPEC_LIVE_TLC=1` runs again beside the engines
#[path = "support/harness.rs"]
mod harness;

use std::{fs, path::PathBuf, process::Command};

use harness::{counts, json, repo, stdout, warpspec};
use tempfile::TempDir;

const COMPILED: crate::harness::BackendList = crate::harness::BackendList {
    all: &["jit", "rustc"],
    fast: &["jit"],
};
const CHECKED: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

/// What TLC reports: its exit code, `(distinct, generated, depth)`, and each state of the
/// trace as TLC prints it
struct Answer {
    exit: i32,
    counts: (u64, u64, u64),
    trace: &'static [&'static str],
}

impl Answer {
    fn pass(counts: (u64, u64, u64)) -> Self {
        Self {
            exit: 0,
            counts,
            trace: &[],
        }
    }

    fn violated(counts: (u64, u64, u64), trace: &'static [&'static str]) -> Self {
        Self {
            exit: 12,
            counts,
            trace,
        }
    }
}

/// One model on disk, kept as long as the test runs
struct Model {
    tla: PathBuf,
    cfg: PathBuf,
    _dir: Option<TempDir>,
}

impl Model {
    fn new(name: &str, body: &str, cfg: &str) -> Self {
        let dir = tempfile::tempdir().unwrap();
        let tla = dir.path().join(format!("{name}.tla"));
        let cfg_path = dir.path().join(format!("{name}.cfg"));
        fs::write(&tla, format!("---- MODULE {name} ----\n{body}\n====\n")).unwrap();
        fs::write(&cfg_path, cfg).unwrap();
        Self {
            tla,
            cfg: cfg_path,
            _dir: Some(dir),
        }
    }

    fn regress(name: &str) -> Self {
        let at = |ext: &str| repo().join(format!("specs/regress/{name}.{ext}"));
        Self {
            tla: at("tla"),
            cfg: at("cfg"),
            _dir: None,
        }
    }

    fn check(&self, backend: &str, extra: &[&str]) -> Command {
        let mut cmd = warpspec(&["check"]);
        cmd.arg(&self.tla)
            .arg(&self.cfg)
            .args(["--cpu", "--cpu-backend", backend, "--threads", "1"])
            .args(extra)
            .env("WARPSPEC_CACHE_DIR", harness::cache_dir());
        cmd
    }

    /// `backend` gives exactly `want`, in its report and in the trace it prints
    fn answers(&self, backend: &str, extra: &[&str], want: &Answer) {
        let at = format!("{} {backend} {extra:?}", self.tla.display());
        let out = self
            .check(backend, extra)
            .arg("--json")
            .output()
            .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(want.exit), "{at}: {v}");
        let result = match want.exit {
            0 => "ok",
            12 => "violation",
            _ => "error",
        };
        assert_eq!(v["result"], result, "{at}: {v}");
        assert_eq!(v["cpu_backend"], backend, "{at}: {v}");
        assert_eq!(counts(&v), want.counts, "{at}: {v}");
        let states = v["trace"].as_array().map_or(0, Vec::len);
        assert_eq!(states, want.trace.len(), "{at}: {v}");
        if want.trace.is_empty() {
            return;
        }
        let out = self.check(backend, extra).output().expect("run warpspec");
        assert_eq!(out.status.code(), Some(want.exit), "{at}");
        assert_eq!(states_of(&stdout(&out)), want.trace, "{at}");
    }

    /// The interpreter and both compiled engines give `want`
    fn compiles(&self, want: &Answer) {
        self.tlc(want);
        for backend in ["interp"].into_iter().chain(COMPILED) {
            self.answers(backend, &[], want);
        }
    }

    /// The interpreter gives `want` and neither compiled engine gives any answer
    fn declines(&self, want: &Answer) {
        self.tlc(want);
        self.answers("interp", &[], want);
        for backend in COMPILED {
            let out = self
                .check(backend, &[])
                .arg("--json")
                .output()
                .expect("run warpspec");
            let at = format!("{} {backend}", self.tla.display());
            let v = json(&out);
            assert_eq!(out.status.code(), Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
            for key in ["trace", "violation", "lasso_trace"] {
                assert!(v[key].is_null(), "{at} {key}: {v}");
            }
        }
    }

    /// The pinned jar still gives `want`
    fn tlc(&self, want: &Answer) {
        if std::env::var_os("WARPSPEC_LIVE_TLC").is_none() {
            return;
        }
        let meta = tempfile::tempdir().unwrap();
        let out = Command::new("java")
            .current_dir(self.tla.parent().unwrap())
            .arg("-cp")
            .arg(format!(
                "{}:{}",
                repo().join("tools/tla2tools.jar").display(),
                repo().join("tools/CommunityModules-deps.jar").display()
            ))
            .args(["tlc2.TLC", "-workers", "1", "-noGenerateSpecTE", "-metadir"])
            .arg(meta.path())
            .arg("-config")
            .arg(&self.cfg)
            .arg(self.tla.file_name().unwrap())
            .output()
            .unwrap();
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(want.exit), "{text}");
        assert_eq!(states_of(&text), want.trace, "{text}");
        let (distinct, generated, depth) = want.counts;
        assert!(
            text.contains(&format!(
                "{generated} states generated, {distinct} distinct states found"
            )),
            "{text}"
        );
        assert!(
            text.contains(&format!("complete state graph search is {depth}.")),
            "{text}"
        );
    }
}

/// Each state a trace prints, without its header, whose action's position only TLC gives
fn states_of(text: &str) -> Vec<String> {
    let mut states: Vec<String> = Vec::new();
    let mut inside = false;
    for line in text.lines() {
        if line.starts_with("State ") && line.contains(": <") {
            states.push(String::new());
            inside = true;
        } else if line.is_empty() || line.contains(" states generated, ") {
            inside = false;
        } else if let (true, Some(state)) = (inside, states.last_mut()) {
            if !state.is_empty() {
                state.push('\n');
            }
            state.push_str(line);
        }
    }
    states
}

#[test]
fn bags_whose_keys_come_from_next_match_tlc_in_every_store() {
    for (name, want) in [
        ("MapBagArith", (36, 85, 9)),
        ("MapBagUnrelated", (36, 85, 9)),
        ("MapEmptyBag", (16, 41, 7)),
        ("CopyBagRoom", (7, 11, 3)),
    ] {
        let model = Model::regress(name);
        let want = Answer::pass(want);
        model.compiles(&want);
        for backend in COMPILED {
            model.answers(backend, &["--compact", "1024"], &want);
            let spill = tempfile::tempdir().unwrap();
            let dir = spill.path().to_str().unwrap();
            model.answers(backend, &["--spill", dir, "--spill-ram", "0"], &want);
        }
    }
}

/// `\sqsubseteq` still requires a proven operand order, which `(+)` and `(-)` have
#[test]
fn bag_operators_without_a_proven_operand_order_decline() {
    Model::regress("MapBag").compiles(&Answer::pass((85, 277, 7)));
    Model::new(
        "Within",
        r#"EXTENDS Integers, Bags
VARIABLE net
Init == net \in {EmptyBag, SetToBag({"a"}), SetToBag({"a", "b"})}
Next == UNCHANGED net
Inv == net \sqsubseteq (net (+) net)"#,
        CHECKED,
    )
    .declines(&Answer::pass((3, 6, 1)));
}

/// `y \in DOMAIN g \cup {k}` and what a key maps to, as every module below adds a key
const PUT: &str = r"Put(g, k, v) == [y \in DOMAIN g \union {k} |-> IF y = k THEN v ELSE g[y]]";

#[test]
fn a_bag_that_empties_prints_as_the_empty_function() {
    Model::new(
        "TraceEmpty",
        r"EXTENDS Integers, Bags
VARIABLE net
Add(B, x) == IF x \in DOMAIN B THEN [B EXCEPT ![x] = @ + 1]
             ELSE [y \in DOMAIN B \union {x} |-> IF y = x THEN 1 ELSE B[y]]
Drop(B, x) == IF B[x] = 1 THEN [y \in DOMAIN B \ {x} |-> B[y]] ELSE [B EXCEPT ![x] = @ - 1]
Init == net = SetToBag({5})
Next == IF 5 \in DOMAIN net THEN net' = Drop(net, 5) ELSE net' = Add(net, 5)
Inv == net # EmptyBag",
        CHECKED,
    )
    .compiles(&Answer::violated(
        (2, 2, 2),
        &["net = (5 :> 1)", "net = <<>>"],
    ));
}

#[test]
fn a_bag_of_records_prints_its_keys_in_tlc_order() {
    Model::new(
        "TraceRecords",
        r#"EXTENDS Integers, Bags
VARIABLES net, step
BagAdd(B, x) == IF x \in DOMAIN B THEN [B EXCEPT ![x] = @ + 1]
                ELSE [y \in DOMAIN B \union {x} |-> IF y = x THEN 1 ELSE B[y]]
Late == [type |-> "a", n |-> 2]
Early == [type |-> "b", n |-> 1]
Init == net = EmptyBag /\ step = 0
Next == /\ step < 3
        /\ step' = step + 1
        /\ \/ step = 0 /\ net' = BagAdd(net, Late)
           \/ step = 1 /\ net' = BagAdd(net, Early)
           \/ step = 2 /\ net' = BagAdd(net, Late)
Inv == step < 3"#,
        CHECKED,
    )
    .compiles(&Answer::violated(
        (4, 4, 4),
        &[
            "/\\ net = <<>>\n/\\ step = 0",
            "/\\ net = ([type |-> \"a\", n |-> 2] :> 1)\n/\\ step = 1",
            "/\\ net = ([type |-> \"a\", n |-> 2] :> 1 @@ [type |-> \"b\", n |-> 1] :> 1)\n\
             /\\ step = 2",
            "/\\ net = ([type |-> \"a\", n |-> 2] :> 2 @@ [type |-> \"b\", n |-> 1] :> 1)\n\
             /\\ step = 3",
        ],
    ));
}

/// The same variable is empty, a function, and a sequence once its keys are `1..n`
#[test]
fn a_domain_that_becomes_an_interval_prints_as_a_sequence() {
    Model::new(
        "TraceInterval",
        &format!(
            r"EXTENDS Integers
VARIABLE f
{PUT}
Init == f = <<>>
Next == \/ f = <<>> /\ f' = Put(f, 3, 30)
        \/ 3 \in DOMAIN f /\ 1 \notin DOMAIN f /\ f' = Put(f, 1, 10)
        \/ DOMAIN f = {{1, 3}} /\ f' = Put(f, 2, 20)
Inv == DOMAIN f # 1..3"
        ),
        CHECKED,
    )
    .compiles(&Answer::violated(
        (4, 4, 4),
        &[
            "f = <<>>",
            "f = (3 :> 30)",
            "f = (1 :> 10 @@ 3 :> 30)",
            "f = <<10, 20, 30>>",
        ],
    ));
}

/// String keys print as a record's fields only while every one is a name
#[test]
fn a_domain_of_names_prints_as_a_record() {
    Model::new(
        "TraceNames",
        &format!(
            r#"EXTENDS Integers
VARIABLE f
{PUT}
Init == f = <<>>
Next == \/ f = <<>> /\ f' = Put(f, "b", 1)
        \/ DOMAIN f = {{"b"}} /\ f' = Put(f, "a", 2)
        \/ DOMAIN f = {{"a", "b"}} /\ f' = Put(f, "c d", 3)
Inv == DOMAIN f # {{"a", "b", "c d"}}"#
        ),
        CHECKED,
    )
    .compiles(&Answer::violated(
        (4, 4, 4),
        &[
            "f = <<>>",
            "f = [b |-> 1]",
            "f = [a |-> 2, b |-> 1]",
            "f = (\"a\" :> 2 @@ \"b\" :> 1 @@ \"c d\" :> 3)",
        ],
    ));
}

/// Eight subsets of three keys, each reached by every order of adding and removing them: a
/// removed key's stale value would split one map into several states
#[test]
fn a_map_reached_by_several_orders_is_one_state() {
    Model::new(
        "Orders",
        &format!(
            r"EXTENDS Integers
VARIABLE f
{PUT}
Cut(g, k) == [y \in DOMAIN g \ {{k}} |-> g[y]]
Init == f = <<>>
Next == \E k \in {{2, 5, 9}} :
          IF k \in DOMAIN f THEN f' = Cut(f, k) ELSE f' = Put(f, k, k * 10)
Inv == \A k \in DOMAIN f : f[k] = k * 10"
        ),
        CHECKED,
    )
    .compiles(&Answer::pass((8, 25, 4)));
}

/// `Next` reads a key some state's domain lacks: TLC's error, exit and trace
#[test]
fn next_reading_an_absent_key_stops_as_tlc_does() {
    Model::new(
        "NextAbsent",
        &format!(
            r"EXTENDS Integers
VARIABLES f, x
{PUT}
Init == f = <<>> /\ x = 0
Next == \/ \E k \in {{2, 5}} : k \notin DOMAIN f /\ f' = Put(f, k, k) /\ x' = x
        \/ f # <<>> /\ x < 3 /\ x' = f[5] /\ f' = f
Inv == TRUE"
        ),
        CHECKED,
    )
    .compiles(&Answer {
        exit: 75,
        counts: (4, 4, 3),
        trace: &["/\\ f = <<>>\n/\\ x = 0", "/\\ f = (2 :> 2)\n/\\ x = 0"],
    });
}

/// A missing key reports the failing successor whether or not another state holds the key
#[test]
fn an_invariant_reading_an_absent_key_is_never_answered_wrongly() {
    let model = |name: &str, inv: &str| {
        Model::new(
            name,
            &format!(
                r"EXTENDS Integers
VARIABLE f
{PUT}
Init == f = <<>>
Next == \E k \in {{2, 5}} : k \notin DOMAIN f /\ f' = Put(f, k, k)
Inv == {inv}"
            ),
            CHECKED,
        )
    };
    model("AbsentKey", r"DOMAIN f = {} \/ f[5] = 5").compiles(&Answer {
        exit: 76,
        counts: (3, 2, 2),
        trace: &["f = <<>>", "f = (2 :> 2)"],
    });
    model("NeverKey", r"DOMAIN f # {2, 5} \/ f[7] = 5").compiles(&Answer {
        exit: 76,
        counts: (4, 4, 3),
        trace: &["f = <<>>", "f = (2 :> 2)", "f = (2 :> 2 @@ 5 :> 5)"],
    });
}

#[test]
fn except_at_an_absent_key_leaves_the_map_as_it_is() {
    Model::new(
        "ExceptAbsent",
        &format!(
            r"EXTENDS Integers
VARIABLES f, x
{PUT}
Init == f = <<>> /\ x = 0
Next == \/ \E k \in {{2, 5}} : k \notin DOMAIN f /\ f' = Put(f, k, 0) /\ x' = x
        \/ x < 2 /\ x' = x + 1 /\ f' = [f EXCEPT ![5] = x + 1]
Inv == 5 \in DOMAIN f \/ [f EXCEPT ![5] = 9] = f"
        ),
        &format!("{CHECKED}CHECK_DEADLOCK FALSE\n"),
    )
    .compiles(&Answer::pass((16, 25, 5)));
}

#[test]
fn a_bag_inside_a_function_is_updated_through_it() {
    Model::new(
        "OuterExcept",
        r#"EXTENDS Integers, Bags
CONSTANT Node
VARIABLE net
BagAdd(B, x) == IF x \in DOMAIN B THEN [B EXCEPT ![x] = @ + 1]
                ELSE [y \in DOMAIN B \union {x} |-> IF y = x THEN 1 ELSE B[y]]
Init == net = [n \in Node |-> EmptyBag]
Next == \E n \in Node, i \in 1..2 :
          LET x == <<i, "a">>
          IN  /\ (x \in DOMAIN net[n] => net[n][x] < 2)
              /\ net' = [net EXCEPT ![n] = BagAdd(@, x)]
Inv == \A n \in Node : \A y \in BagToSet(net[n]) : y[1] \in 1..2 /\ y[2] = "a""#,
        &format!("CONSTANT Node = {{n1, n2}}\n{CHECKED}CHECK_DEADLOCK FALSE\n"),
    )
    .compiles(&Answer::pass((81, 217, 9)));
}

#[test]
fn maps_inside_records_and_sequences_match_tlc() {
    Model::new(
        "Nested",
        &format!(
            r"EXTENDS Integers, Sequences
VARIABLES r, q
{PUT}
Init == r = [m |-> <<>>, c |-> 0] /\ q = <<>>
Next == \/ \E k \in {{2, 5}} : /\ k \notin DOMAIN r.m
                              /\ r' = [r EXCEPT !.m = Put(@, k, k), !.c = @ + 1]
                              /\ q' = q
        \/ Len(q) < 2 /\ q' = Append(q, r.m) /\ r' = r
Inv == r.c < 2 \/ Len(q) < 2 \/ q[1] = <<>> \/ q[1] = q[2]"
        ),
        CHECKED,
    )
    .compiles(&Answer::violated(
        (22, 24, 5),
        &[
            "/\\ q = <<>>\n/\\ r = [m |-> <<>>, c |-> 0]",
            "/\\ q = <<>>\n/\\ r = [m |-> (2 :> 2), c |-> 1]",
            "/\\ q = <<(2 :> 2)>>\n/\\ r = [m |-> (2 :> 2), c |-> 1]",
            "/\\ q = <<(2 :> 2)>>\n/\\ r = [m |-> (2 :> 2 @@ 5 :> 5), c |-> 2]",
            "/\\ q = <<(2 :> 2), (2 :> 2 @@ 5 :> 5)>>\n\
             /\\ r = [m |-> (2 :> 2 @@ 5 :> 5), c |-> 2]",
        ],
    ));
}

/// A state the constraint prunes still ends a violation's trace with its own map
#[test]
fn a_pruned_state_shows_its_map() {
    Model::new(
        "Pruned",
        &format!(
            r#"EXTENDS Integers
VARIABLE f
{PUT}
Init == f = <<>>
Next == \E k \in {{"a", "c d", "b"}} : k \notin DOMAIN f /\ f' = Put(f, k, 1)
Keep == "c d" \notin DOMAIN f
Inv == DOMAIN f # {{"a", "c d"}}"#
        ),
        &format!("{CHECKED}CONSTRAINT Keep\n"),
    )
    .compiles(&Answer::violated(
        (4, 6, 3),
        &[
            "f = <<>>",
            "f = [a |-> 1]",
            "f = (\"a\" :> 1 @@ \"c d\" :> 1)",
        ],
    ));
}

#[test]
fn bag_conversions_of_another_kind_report_the_failing_state() {
    let model = |name: &str, inv: &str| {
        Model::new(
            name,
            &format!(
                r"EXTENDS Integers, Bags
VARIABLES b, x
Init == b = SetToBag({{1}}) /\ x = 0
Next == x = 0 /\ x' = 1 /\ b' = [y \in DOMAIN b \union {{2}} |-> 1]
Inv == x = 0 \/ {inv}"
            ),
            CHECKED,
        )
    };
    let want = Answer {
        exit: 76,
        counts: (2, 2, 2),
        trace: &["/\\ b = <<1>>\n/\\ x = 0", "/\\ b = <<1, 1>>\n/\\ x = 1"],
    };
    model("SetToBagOfInt", "SetToBag(x) = b").compiles(&want);
    model("BagToSetOfInt", "BagToSet(x) = {1}").compiles(&want);
}

/// The arena holds maps whose presence bits would exceed one word
#[test]
fn a_map_of_more_keys_than_a_word_holds_compiles() {
    Model::new(
        "ManyKeys",
        r"EXTENDS Integers
VARIABLES f, x
Init == f = <<>> /\ x = 0
Next == x < 70 /\ x' = x + 1 /\ f' = [y \in DOMAIN f \union {2 * x} |-> 1]
Inv == TRUE",
        &format!("{CHECKED}CHECK_DEADLOCK FALSE\n"),
    )
    .compiles(&Answer::pass((71, 71, 71)));
}

/// A VIEW that only reads a map compiles, and so does one of a function on compound keys
#[test]
fn a_view_that_holds_no_map_compiles() {
    let cfg = "VIEW V\nINIT Init\nNEXT Next\n";
    Model::new(
        "ViewKeys",
        r"EXTENDS Integers
VARIABLES f, x
Step == \/ DOMAIN f = {5} /\ f' = [i \in {5, 7} |-> 0]
        \/ DOMAIN f = {5, 7} /\ f' = [i \in {5} |-> 0]
        \/ f' = f
Init == f = [i \in {5} |-> 0] /\ x = 0
Next == x' = (x + 1) % 4 /\ Step
V == <<DOMAIN f, x = 0>>",
        cfg,
    )
    .compiles(&Answer::pass((3, 7, 2)));
    Model::new(
        "ViewPairs",
        r#"EXTENDS Integers
VARIABLES f, x
Keys == {<<i, "a">> : i \in 1..2}
Init == f = [k \in Keys |-> 0] /\ x = 0
Next == /\ x' = (x + 1) % 3
        /\ \E k \in Keys : f' = [f EXCEPT ![k] = 1 - @]
V == f"#,
        cfg,
    )
    .compiles(&Answer::pass((4, 9, 3)));
}

/// A map can be permuted under symmetry but still requires the interpreter in a view
#[test]
fn symmetry_over_a_map_compiles_and_view_declines() {
    let step = r"\/ DOMAIN f = {5} /\ f' = [i \in {5, 7} |-> 0]
           \/ DOMAIN f = {5, 7} /\ f' = [i \in {5} |-> 0]";
    Model::new(
        "SymMap",
        &format!(
            r"EXTENDS Integers, TLC
CONSTANT P
VARIABLE f
Init == f = [i \in {{5}} |-> 0]
Next == /\ {step}
Sym == Permutations(P)"
        ),
        "CONSTANT P = {p1, p2, p3}\nSYMMETRY Sym\nINIT Init\nNEXT Next\n",
    )
    .compiles(&Answer::pass((2, 3, 2)));
    Model::new(
        "ViewMap",
        &format!(
            r"EXTENDS Integers
VARIABLES f, x
Init == f = [i \in {{5}} |-> 0] /\ x = 0
Next == /\ x' = 1 - x
        /\ {step}
           \/ f' = f
V == f"
        ),
        "VIEW V\nINIT Init\nNEXT Next\n",
    )
    .declines(&Answer::pass((2, 5, 2)));
}

/// A GPU search and GPU walks refuse a map before they look for a device, whether a variable
/// holds it or only an invariant builds it, and automatic selection answers on the CPU
#[test]
fn a_gpu_refuses_a_map_before_any_device_work() {
    let built = Model::new(
        "Built",
        r"EXTENDS Integers, TLC
VARIABLE x
Init == x = {}
Next == \E n \in 1..3 : n \notin x /\ x' = x \cup {n}
Inv == ([i \in x |-> 1] @@ [i \in {9} |-> x])[9] = x",
        &format!("{CHECKED}CHECK_DEADLOCK FALSE\n"),
    );
    let walk = ["--simulate", "--traces", "5", "--depth", "4", "--seed", "7"];
    for (model, kind, distinct) in [
        (Model::regress("MapBagArith"), "interned_handle", 36),
        (Model::regress("EnumExceptKinds"), "interned_handle", 3),
        (built, "unsupported_construct", 8),
    ] {
        for mode in [&[][..], &walk[..]] {
            let run = |gpu: &[&str]| {
                let out = warpspec(&["check"])
                    .arg(&model.tla)
                    .arg(&model.cfg)
                    .args(mode)
                    .args(gpu)
                    .arg("--json")
                    .env("WARPSPEC_CACHE_DIR", harness::cache_dir())
                    .env("WARPSPEC_NO_GPU", "1")
                    .env_remove("WARPSPEC_CPU_BACKEND")
                    .output()
                    .expect("run warpspec");
                (out.status.code(), json(&out))
            };
            let at = format!("{} {mode:?}", model.tla.display());
            let (exit, v) = run(&["--gpu"]);
            assert_eq!(exit, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["gpu_ineligible"]["outcome"], "refused", "{at}: {v}");
            assert_eq!(
                v["gpu_ineligible"]["blockers"][0]["kind"], kind,
                "{at}: {v}"
            );
            for key in ["stats", "simulation", "trace", "violation"] {
                assert!(v[key].is_null(), "{at} {key}: {v}");
            }
            let (exit, v) = run(&[]);
            assert_eq!(exit, Some(0), "{at}: {v}");
            assert_eq!(v["result"], "ok", "{at}: {v}");
            assert_eq!(v["backend"], "cpu", "{at}: {v}");
            if mode.is_empty() {
                assert_eq!(counts(&v).0, distinct, "{at}: {v}");
            } else {
                assert_eq!(v["simulation"]["traces_completed"], 5, "{at}: {v}");
            }
        }
    }
}

/// Random walks explore states TLC never fingerprints, so nothing may rest on it having built
/// their functions: one seed walks as many states on every engine
#[test]
fn simulation_walks_the_same_maps_on_every_engine() {
    let model = Model::regress("MapBagArith");
    let walk = |backend: &str| {
        let out = model
            .check(
                backend,
                &[
                    "--simulate",
                    "--num-traces",
                    "50",
                    "--seed",
                    "7",
                    "--depth",
                    "10",
                    "--json",
                ],
            )
            .output()
            .expect("run warpspec");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["cpu_backend"], backend, "{v}");
        let walked = &v["simulation"];
        (
            walked["traces_completed"].as_u64(),
            walked["states_generated"].as_u64(),
            walked["max_depth_reached"].as_u64(),
        )
    };
    for backend in ["interp"].into_iter().chain(COMPILED) {
        assert_eq!(walk(backend), (Some(50), Some(501), Some(10)), "{backend}");
    }
}
