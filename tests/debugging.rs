//! Trace exploration and debugger sessions through the public CLI

use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdout, Command, Stdio};

use serde_json::{Value, json};
use tempfile::{TempDir, tempdir};

fn model(config: &str) -> TempDir {
    let dir = tempdir().unwrap();
    fs::write(
        dir.path().join("Count.tla"),
        r#"---- MODULE Count ----
EXTENDS Naturals, Sequences, TLC
CONSTANT N
VARIABLES x, tag
Init == x = 0 /\ tag = "start"
Next == x' = (x + 1) % N /\ tag' = "run"
Inc == x < N /\ x' = x + 1 /\ tag' = "run"
Safe == x < 2
Live == <> (x = 4)
Response == [](x = 2 => <>(x = 4))
Display == [counter |-> x]
Spec == Init /\ [][Next]_<<x, tag>> /\ WF_<<x, tag>>(Next)
====
"#,
    )
    .unwrap();
    fs::write(
        dir.path().join("Count.cfg"),
        format!("CONSTANT N = 3\n{config}\n"),
    )
    .unwrap();
    dir
}

fn cli(dir: &Path) -> Command {
    let mut c = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    c.current_dir(dir)
        .env("WARPSPEC_CACHE_DIR", dir.join("cache"))
        .env_remove("WARPSPEC_TIER0");
    c
}

fn run(dir: &Path, args: &[&str], code: i32) -> String {
    let o = cli(dir).args(args).output().unwrap();
    assert_eq!(o.status.code(), Some(code), "{o:?}");
    String::from_utf8(o.stdout).unwrap()
}

fn replay(
    config: &str,
    flags: &[&str],
    exit: i32,
    generated: u64,
    distinct: u64,
    loop_start: Option<u64>,
) {
    let dir = model(config);
    let root = dir.path();
    let output = run(root, flags, exit);
    let file = fs::read_dir(root)
        .unwrap()
        .map(|e| e.unwrap().path())
        .find(|p| p.extension().is_some_and(|e| e == "tla") && p.file_stem().unwrap() != "Count")
        .unwrap();
    let name = file.file_stem().unwrap().to_str().unwrap();
    assert!(
        name.strip_prefix("Count_TTrace_")
            .unwrap()
            .parse::<u64>()
            .is_ok()
    );
    assert!(output.contains(&format!("{name}.tla")), "{output}");
    let body = fs::read_to_string(&file).unwrap();
    let cfg = fs::read_to_string(file.with_extension("cfg")).unwrap();
    assert!(body.starts_with(&format!("---- MODULE {name} ----\nEXTENDS Sequences, TLCExt, Count, Toolbox, Naturals, Integers, TLC\n")));
    assert!(body.contains("_expression == [x |-> x, tag |-> tag]"));
    assert!(body.contains("_trace ==\n    <<\n    ([x |-> 0, tag |-> \"start\"])"));
    assert!(body.contains("_init ==\n    /\\ x = _TETrace[1].x\n    /\\ tag = _TETrace[1].tag"));
    assert!(body.contains("VARIABLE _TTracePosition"));
    assert!(body.contains("_next ==\n    /\\ _TTracePosition"));
    assert!(body.contains("/\\ tag' = _TETrace[_TTracePosition'].tag"));
    assert!(cfg.starts_with("CONSTANTS\n    N = 3\n"));
    assert!(cfg.contains("CHECK_DEADLOCK FALSE\nINIT _init\nNEXT _next\n"));
    assert!(cfg.ends_with("CONSTANT _TETrace <- _trace\nALIAS _expression\n"));
    if let Some(start) = loop_start {
        assert!(cfg.contains(&format!(
            "_TTraceLassoStart = {start}\n    _TTraceLassoEnd = {distinct}"
        )));
        assert!(body.contains("IF _TTracePosition = _TTraceLassoEnd THEN _TTraceLassoStart"));
    } else {
        assert!(!cfg.contains("_TTraceLassoStart"));
    }
    if exit == 13 {
        assert!(cfg.contains("\\* PROPERTY _prop"));
        assert!(body.contains(if loop_start.is_some() {
            "_prop == ~(([]<>"
        } else {
            "_prop == ~<>[]"
        }));
    } else {
        assert!(cfg.contains("\\* INVARIANT _inv"));
        assert!(body.contains(&format!("_inv == ~(_TTracePosition = {distinct})")));
    }
    let result: Value = serde_json::from_str(&run(
        root,
        &["check", file.to_str().unwrap(), "--cpu", "--json"],
        0,
    ))
    .unwrap();
    assert_eq!(result["stats"]["generated"], generated, "{result}");
    assert_eq!(result["stats"]["distinct"], distinct);
    check_tlc(root, name, 0, generated, distinct);
    fs::write(file.with_extension("cfg"), cfg.replace("\\* ", "")).unwrap();
    let code = if exit == 13 { 13 } else { 12 };
    let failed: Value = serde_json::from_str(&run(
        root,
        &["check", file.to_str().unwrap(), "--cpu", "--json"],
        code,
    ))
    .unwrap();
    let counts = if code == 13 { "stats" } else { "stopped_bfs" };
    assert_eq!(failed[counts]["distinct"], distinct, "{failed}");
    check_tlc(root, name, code, generated, distinct);
}

fn check_tlc(root: &Path, name: &str, exit: i32, generated: u64, distinct: u64) {
    let jar = std::env::var_os("TLA2TOOLS_JAR")
        .map(PathBuf::from)
        .unwrap_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("tools/tla2tools.jar"));
    if jar.is_file() && Command::new("java").arg("-version").output().is_ok() {
        let o = Command::new("java")
            .current_dir(root)
            .arg("-cp")
            .arg(jar.canonicalize().unwrap())
            .args(["tlc2.TLC", "-workers", "1", name])
            .output()
            .unwrap();
        assert_eq!(o.status.code(), Some(exit), "{o:?}");
        assert!(
            String::from_utf8_lossy(&o.stdout).contains(&format!(
                "{generated} states generated, {distinct} distinct states found"
            )),
            "{o:?}"
        );
    }
}

#[test]
fn safety_exploration() {
    replay(
        "INIT Init NEXT Next INVARIANT Safe",
        &[
            "check",
            "Count.tla",
            "--generate-spec-te",
            "--cpu",
            "--json",
            "--diff-trace",
        ],
        12,
        3,
        3,
        None,
    );
}

#[test]
fn deadlock_exploration() {
    replay(
        "INIT Init NEXT Inc",
        &["tlc", "-generateSpecTE", "Count"],
        11,
        4,
        4,
        None,
    );
}

#[test]
fn lasso_exploration() {
    replay(
        "SPECIFICATION Spec PROPERTY Live",
        &["java", "tlc2.TLC", "-tool", "-generateSpecTE", "Count"],
        13,
        5,
        4,
        Some(2),
    );
}

#[test]
fn lasso_revisits_states_before_the_closing_step() {
    replay(
        "SPECIFICATION Spec PROPERTY Response",
        &["check", "Count.tla", "--generate-spec-te", "--cpu"],
        13,
        6,
        5,
        Some(3),
    );
}

#[test]
fn stuttering_exploration() {
    replay(
        "INIT Init NEXT Next PROPERTY Live",
        &["check", "Count.tla", "--generate-spec-te", "--cpu"],
        13,
        1,
        1,
        None,
    );
}

#[test]
fn passing_check_writes_no_trace() {
    let d = model("INIT Init NEXT Next");
    let v: Value = serde_json::from_str(&run(
        d.path(),
        &[
            "check",
            "Count.tla",
            "--generate-spec-te",
            "--cpu",
            "--json",
        ],
        0,
    ))
    .unwrap();
    assert_eq!(v["stats"]["distinct"], 4);
    assert!(v.get("trace_exploration").is_none());
    assert!(fs::read_dir(d.path()).unwrap().all(|e| {
        !e.unwrap()
            .file_name()
            .to_string_lossy()
            .contains("_TTrace_")
    }));
}

struct Client {
    child: Child,
    reader: BufReader<ChildStdout>,
    seq: u64,
}

impl Client {
    fn start(root: &Path, args: Value) -> Self {
        let mut child = cli(root)
            .arg("dap")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let reader = BufReader::new(child.stdout.take().unwrap());
        let mut c = Self {
            child,
            reader,
            seq: 0,
        };
        assert_eq!(c.cmd("initialize", json!({}))["supportsStepBack"], true);
        c.cmd("launch", args);
        c.event("initialized");
        assert_eq!(
            c.cmd("setExceptionBreakpoints", json!({"filters":[]}))["breakpoints"],
            json!([])
        );
        assert_eq!(
            c.cmd("setBreakpoints", json!({"breakpoints":[{"line":1}]}))["breakpoints"][0]["verified"],
            false
        );
        c.cmd("configurationDone", json!({}));
        assert_eq!(c.event("stopped")["reason"], "entry");
        c
    }
    // a launch the adapter refuses, with its message
    fn refuse(root: &Path, args: Value) -> String {
        let mut child = cli(root)
            .arg("dap")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let reader = BufReader::new(child.stdout.take().unwrap());
        let mut c = Self {
            child,
            reader,
            seq: 0,
        };
        c.cmd("initialize", json!({}));
        let response = c.request("launch", args);
        assert_eq!(response["success"], false, "{response}");
        let message = response["message"].as_str().unwrap().to_string();
        c.end("disconnect");
        message
    }
    fn read(&mut self) -> Value {
        let mut line = String::new();
        self.reader.read_line(&mut line).unwrap();
        let size = line
            .trim()
            .strip_prefix("Content-Length: ")
            .unwrap()
            .parse()
            .unwrap();
        line.clear();
        self.reader.read_line(&mut line).unwrap();
        assert_eq!(line, "\r\n");
        let mut data = vec![0; size];
        self.reader.read_exact(&mut data).unwrap();
        serde_json::from_slice(&data).unwrap()
    }
    fn request(&mut self, name: &str, args: Value) -> Value {
        self.seq += 1;
        let text =
            json!({"seq":self.seq,"type":"request","command":name,"arguments":args}).to_string();
        write!(
            self.child.stdin.as_mut().unwrap(),
            "Content-Length: {}\r\n\r\n{text}",
            text.len()
        )
        .unwrap();
        let response = self.read();
        assert_eq!(response["type"], "response");
        assert_eq!(response["request_seq"], self.seq);
        assert_eq!(response["command"], name);
        response
    }
    fn cmd(&mut self, name: &str, args: Value) -> Value {
        let v = self.request(name, args);
        assert_eq!(v["success"], true, "{v}");
        v["body"].clone()
    }
    fn event(&mut self, name: &str) -> Value {
        let v = self.read();
        assert_eq!(v["event"], name, "{v}");
        v["body"].clone()
    }
    fn step(&mut self, name: &str) {
        self.cmd(name, json!({"threadId":1}));
        assert_eq!(self.event("stopped")["threadId"], 1);
    }
    fn eval(&mut self, expr: &str) -> Value {
        self.cmd("evaluate", json!({"frameId":1,"expression":expr}))["result"].clone()
    }
    fn end(mut self, name: &str) {
        self.cmd(name, json!({}));
        self.event("terminated");
        assert!(self.child.wait().unwrap().success());
    }
}

fn files(root: &Path, files: &[(&str, &str)]) {
    for (name, text) in files {
        let path = root.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, text).unwrap();
    }
}

#[test]
fn interactive_steps_and_watches() {
    let d = model("INIT Init NEXT Next INVARIANT Safe");
    let mut c = Client::start(d.path(), json!({"program":"Count.tla"}));
    assert_eq!(c.cmd("threads", json!({}))["threads"][0]["id"], 1);
    let stack = c.cmd("stackTrace", json!({"threadId":1}));
    assert_eq!(stack["stackFrames"][0]["name"], "Init");
    assert_eq!(stack["stackFrames"][0]["line"], 5);
    assert_eq!(c.eval("x"), "0");
    c.step("next");
    let scopes = c.cmd("scopes", json!({"frameId":1}));
    assert_eq!(scopes["scopes"][0]["variablesReference"], 1);
    assert_eq!(scopes["scopes"][1]["variablesReference"], 2);
    let state = c.cmd("variables", json!({"variablesReference":1}));
    assert_eq!(state["variables"][0]["name"], "x");
    assert_eq!(state["variables"][0]["value"], "1");
    assert_eq!(state["variables"][1]["value"], "\"run\"");
    let trace = c.cmd("variables", json!({"variablesReference":2}));
    assert_eq!(trace["variables"][0]["value"], "Next");
    assert_eq!(trace["variables"][1]["value"], "2");
    assert_eq!(
        c.request("evaluate", json!({"expression":"missingName"}))["success"],
        false
    );
    assert_eq!(c.eval(r#"IF Safe /\ tag = "run" THEN x + N ELSE 0"#), "4");
    c.step("stepIn");
    assert_eq!(c.eval("Safe"), "FALSE");
    c.step("stepBack");
    assert_eq!(c.eval("x' = x + 1"), "TRUE");
    c.step("next");
    c.step("reverseContinue");
    assert_eq!(c.eval("x"), "0");
    let at_start = c.request("reverseContinue", json!({"threadId":1}));
    assert_eq!(at_start["success"], false);
    assert_eq!(at_start["message"], "already at Init");
    c.end("disconnect");
}

#[test]
fn replay_reports_and_tlc_dumps() {
    let d = model("SPECIFICATION Spec PROPERTY Live");
    let report = run(
        d.path(),
        &[
            "check",
            "Count.tla",
            "--cpu",
            "--json",
            "--dump-trace-json",
            "dump.json",
        ],
        13,
    );
    fs::write(d.path().join("report.json"), report).unwrap();
    for trace in ["report.json", "dump.json"] {
        let mut c = Client::start(
            d.path(),
            json!({"spec":"Count.tla","cfg":"Count.cfg","trace":trace}),
        );
        c.step("continue");
        let meta = c.cmd("variables", json!({"variablesReference":2}));
        assert_eq!(meta["variables"][1]["value"], "4");
        assert_eq!(meta["variables"][4]["value"], "2");
        assert_eq!(c.eval("x"), "0");
        assert_eq!(c.eval("x'"), "1");
        c.step("stepBack");
        assert_eq!(c.eval("x"), "2");
        c.end("terminate");
    }
}

#[test]
fn replay_reaches_a_pruned_failure_on_another_branch() {
    let d = tempdir().unwrap();
    fs::write(
        d.path().join("Branch.tla"),
        r#"---- MODULE Branch ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Pick(i) == x' = i
Next == \E i \in {1, 2}: Pick(i)
Safe == x < 2
====
"#,
    )
    .unwrap();
    fs::write(
        d.path().join("Branch.cfg"),
        "INIT Init NEXT Next INVARIANT Safe CONSTRAINT Safe",
    )
    .unwrap();
    let report = run(
        d.path(),
        &[
            "check",
            "Branch.tla",
            "--cpu",
            "--json",
            "--dump-trace-json",
            "dump.json",
        ],
        12,
    );
    let v: Value = serde_json::from_str(&report).unwrap();
    assert_eq!(v["trace"][1]["pruned"], true);
    fs::write(d.path().join("report.json"), report).unwrap();
    let mut c = Client::start(d.path(), json!({"spec":"Branch.tla"}));
    c.step("next");
    assert_eq!(c.eval("x"), "1");
    c.end("disconnect");
    for file in ["report.json", "dump.json"] {
        let mut c = Client::start(d.path(), json!({"spec":"Branch.tla","trace":file}));
        c.step("next");
        assert_eq!(c.eval("x"), "2");
        assert_eq!(
            c.cmd("stackTrace", json!({"threadId":1}))["stackFrames"][0]["name"],
            "Pick(2)"
        );
        c.end("disconnect");
    }
}

#[test]
fn alias_keeps_the_original_variables_for_replay() {
    let d = model("INIT Init NEXT Next INVARIANT Safe ALIAS Display");
    let report = run(
        d.path(),
        &[
            "check",
            "Count.tla",
            "--cpu",
            "--json",
            "--generate-spec-te",
        ],
        12,
    );
    let v: Value = serde_json::from_str(&report).unwrap();
    assert_eq!(v["trace"][2]["tla"], json!({"counter":"2"}));
    let module = v["trace_exploration"].as_str().unwrap();
    let rerun: Value =
        serde_json::from_str(&run(d.path(), &["check", module, "--cpu", "--json"], 0)).unwrap();
    assert_eq!(rerun["stats"]["distinct"], 3);
    fs::write(d.path().join("report.json"), report).unwrap();
    let mut c = Client::start(d.path(), json!({"spec":"Count.tla","trace":"report.json"}));
    c.step("continue");
    assert_eq!(c.eval("<<x,tag>>"), r#"<<2, "run">>"#);
    c.end("disconnect");
}

#[test]
fn local_watches_see_the_selected_trace_prefix() {
    let d = tempdir().unwrap();
    fs::write(
        d.path().join("WarpspecWatch.tla"),
        r#"---- MODULE WarpspecWatch ----
EXTENDS Naturals, TLCExt, Sequences
VARIABLE x
LOCAL Start == x = 1
LOCAL _Watch == x + 5
Next == x' = x + 1
Kept == Len(Trace) = x
Step == Len(Trace) = x /\ x' = x + 1
====
Postamble ====
"#,
    )
    .unwrap();
    fs::write(
        d.path().join("WarpspecWatch.cfg"),
        "INIT Start NEXT Next CONSTRAINT Kept ACTION_CONSTRAINT Step",
    )
    .unwrap();
    let mut c = Client::start(d.path(), json!({"spec":"WarpspecWatch.tla"}));
    let stack = c.cmd("stackTrace", json!({"threadId":1}));
    assert_eq!(stack["stackFrames"][0]["name"], "Start");
    assert_eq!(stack["stackFrames"][0]["line"], 4);
    assert_eq!(c.eval("_Watch"), "6");
    c.step("next");
    assert_eq!(c.eval("Trace[2].x + _Watch"), "9");
    c.step("stepBack");
    assert_eq!(c.eval("Len(Trace)"), "1");
    c.end("disconnect");
}

#[test]
fn failed_continue_preserves_the_selected_state() {
    let d = tempdir().unwrap();
    fs::write(
        d.path().join("Fail.tla"),
        r#"---- MODULE Fail ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = IF x = 2 THEN <<0>>[2] ELSE x + 1
====
"#,
    )
    .unwrap();
    fs::write(d.path().join("Fail.cfg"), "INIT Init NEXT Next").unwrap();
    let mut c = Client::start(d.path(), json!({"spec":"Fail.tla"}));
    assert_eq!(
        c.request("continue", json!({"threadId":1}))["success"],
        false
    );
    assert_eq!(c.eval("x"), "0");
    c.step("next");
    assert_eq!(c.eval("x"), "1");
    c.end("disconnect");
}

#[test]
fn replay_matches_tlc_function_keys_and_equivalent_sets() {
    let d = tempdir().unwrap();
    fs::write(
        d.path().join("Keys.tla"),
        r#"---- MODULE Keys ----
EXTENDS Naturals, TLC
VARIABLES f, s
Init == f = (<<1, 2>> :> 5) /\ s = 1..3
Next == UNCHANGED <<f,s>>
Safe == f[<<1,2>>] < 3
====
"#,
    )
    .unwrap();
    fs::write(
        d.path().join("Keys.cfg"),
        "INIT Init NEXT Next INVARIANT Safe",
    )
    .unwrap();
    let mut report: Value = serde_json::from_str(&run(
        d.path(),
        &[
            "check",
            "Keys.tla",
            "--cpu",
            "--json",
            "--dump-trace-json",
            "dump.json",
        ],
        12,
    ))
    .unwrap();
    report["trace"][0]["tla"]["s"] = json!("{3, 1, 2}");
    fs::write(d.path().join("report.json"), report.to_string()).unwrap();
    for file in ["report.json", "dump.json"] {
        let mut c = Client::start(d.path(), json!({"spec":"Keys.tla","trace":file}));
        assert_eq!(c.eval("f[<<1,2>>] + 1"), "6");
        assert_eq!(c.eval("s = 1..3"), "TRUE");
        c.end("disconnect");
    }
}

#[test]
fn exploration_handles_model_values_and_common_names() {
    let d = tempdir().unwrap();
    fs::write(
        d.path().join("Names.tla"),
        r#"---- MODULE Names ----
EXTENDS TLCExt, Naturals
CONSTANT Label
VARIABLES i, j
_TTracePosition == 0
M == TLCModelValue("p1")
Init == i = 0 /\ j = <<M, Label>>
Next == i < 1 /\ i' = i + 1 /\ UNCHANGED j
====
"#,
    )
    .unwrap();
    fs::write(
        d.path().join("Names.cfg"),
        "CONSTANT Label = \"a\tb\" INIT Init NEXT Next",
    )
    .unwrap();
    let failure: Value = serde_json::from_str(&run(
        d.path(),
        &[
            "check",
            "Names.tla",
            "--cpu",
            "--json",
            "--generate-spec-te",
        ],
        11,
    ))
    .unwrap();
    let file = failure["trace_exploration"].as_str().unwrap();
    let body = fs::read_to_string(file).unwrap();
    assert!(body.contains("VARIABLE _TTracePosition_"));
    assert!(body.contains("TLCModelValue(\"p1\")"));
    let replay: Value =
        serde_json::from_str(&run(d.path(), &["check", file, "--cpu", "--json"], 0)).unwrap();
    assert_eq!(replay["stats"]["distinct"], 2);
    check_tlc(
        d.path(),
        Path::new(file).file_stem().unwrap().to_str().unwrap(),
        0,
        2,
        2,
    );
}

#[test]
fn output_directory_obeys_tlc_generation_flags() {
    let d = tempdir().unwrap();
    fs::write(
        d.path().join("StrOrder.tla"),
        r#"---- MODULE StrOrder ----
VARIABLE x
Init == x = "open"
Next == x' = x
Inv == (CHOOSE v \in {x, "state"} : TRUE) = "state"
====
"#,
    )
    .unwrap();
    fs::write(
        d.path().join("StrOrder.cfg"),
        "INIT Init NEXT Next INVARIANT Inv",
    )
    .unwrap();
    for flag in ["-tool", "-noGenerateSpecTE", "-noTE"] {
        run(
            d.path(),
            &["tlc", "-teSpecOutDir", "out", flag, "StrOrder"],
            12,
        );
        assert!(!d.path().join("out").exists());
    }
    run(
        d.path(),
        &[
            "tlc",
            "-generateSpecTE",
            "nomonolith",
            "-continue",
            "StrOrder",
        ],
        0,
    );
}

#[test]
fn a_write_error_drops_the_counterexample() {
    let d = model("INIT Init NEXT Next INVARIANT Safe");
    let output = run(
        d.path(),
        &[
            "tlc",
            "-generateSpecTE",
            "-teSpecOutDir",
            "Count.cfg",
            "Count",
        ],
        1,
    );
    assert!(
        output.contains("cannot write trace exploration spec"),
        "{output}"
    );
    assert!(!output.contains("State 1:"), "{output}");
}

#[test]
fn continued_interpreter_failure_has_a_replayable_trace() {
    let d = model("INIT Init NEXT Next INVARIANT Safe");
    let output = cli(d.path())
        .env("WARPSPEC_CPU_BACKEND", "interp")
        .args(["tlc", "-continue", "-generateSpecTE", "Count"])
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let text = String::from_utf8(output.stdout).unwrap();
    let file = text
        .lines()
        .find_map(|line| line.strip_prefix("Trace exploration spec path: "))
        .unwrap();
    let replay: Value =
        serde_json::from_str(&run(d.path(), &["check", file, "--cpu", "--json"], 0)).unwrap();
    assert_eq!(replay["stats"]["distinct"], 3);
    assert_eq!(replay["stats"]["generated"], 3);
}

#[test]
fn closing_action_can_enumerate_the_initial_interval() {
    let d = tempdir().unwrap();
    fs::write(
        d.path().join("Loop.tla"),
        r#"---- MODULE Loop ----
EXTENDS Naturals
VARIABLES s, x
Init == x = 0 /\ s = 1..3
Next == x' = 1-x /\ s' = {1,2,3}
Spec == Init /\ [][Next]_<<s,x>> /\ WF_<<s,x>>(Next)
Live == <>(x = 2)
====
"#,
    )
    .unwrap();
    fs::write(
        d.path().join("Loop.cfg"),
        "SPECIFICATION Spec PROPERTY Live",
    )
    .unwrap();
    let report = run(d.path(), &["check", "Loop.tla", "--cpu", "--json"], 13);
    fs::write(d.path().join("report.json"), report).unwrap();
    let mut c = Client::start(d.path(), json!({"spec":"Loop.tla","trace":"report.json"}));
    c.step("next");
    assert_eq!(c.eval(r"Next /\ x' = 0 /\ s' = s"), "TRUE");
    c.end("disconnect");
}

#[test]
fn replay_uses_dump_parameters_and_ignores_set_order() {
    let d = tempdir().unwrap();
    fs::write(
        d.path().join("Args.tla"),
        r#"---- MODULE Args ----
EXTENDS Naturals
VARIABLES s,x
Init == x = 0 /\ s = {"open","state"}
Pick(i) == x' = 1 /\ UNCHANGED s
Next == \E i \in {1,2}: Pick(i)
Safe == x = 0
====
"#,
    )
    .unwrap();
    fs::write(
        d.path().join("Args.cfg"),
        "INIT Init NEXT Next INVARIANT Safe",
    )
    .unwrap();
    run(
        d.path(),
        &["tlc", "-tool", "-dumpTrace", "json", "dump.json", "Args"],
        12,
    );
    let file = d.path().join("dump.json");
    let mut dump: Value = serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
    assert_eq!(
        dump["counterexample"]["state"][0][1]["s"],
        json!(["open", "state"])
    );
    let context = &mut dump["counterexample"]["action"][0][1]["context"];
    assert_eq!(context["i"], 1);
    context["i"] = json!(2);
    fs::write(file, dump.to_string()).unwrap();
    let mut c = Client::start(d.path(), json!({"spec":"Args.tla","trace":"dump.json"}));
    c.step("next");
    assert_eq!(
        c.cmd("stackTrace", json!({"threadId":1}))["stackFrames"][0]["name"],
        "Pick(2)"
    );
    assert_eq!(c.eval("x"), "1");
    c.end("disconnect");
}

#[test]
fn exploration_reserves_names_from_library_modules() {
    let d = tempdir().unwrap();
    let lib = d.path().join("lib");
    fs::create_dir(&lib).unwrap();
    fs::write(
        lib.join("Base.tla"),
        "---- MODULE Base ----\n_TTracePosition == 1\n====\n",
    )
    .unwrap();
    fs::write(
        d.path().join("Names.tla"),
        r#"---- MODULE Names ----
EXTENDS Base, Naturals
VARIABLE x
Init == x = 0
Next == x < _TTracePosition /\ x' = x + 1
====
"#,
    )
    .unwrap();
    fs::write(d.path().join("Names.cfg"), "INIT Init NEXT Next").unwrap();
    let result: Value = serde_json::from_str(&run(
        d.path(),
        &[
            "check",
            "Names.tla",
            "--lib",
            "lib",
            "--generate-spec-te",
            "--cpu",
            "--json",
        ],
        11,
    ))
    .unwrap();
    let file = result["trace_exploration"].as_str().unwrap();
    let replay: Value = serde_json::from_str(&run(
        d.path(),
        &["check", file, "--lib", "lib", "--cpu", "--json"],
        0,
    ))
    .unwrap();
    assert_eq!(replay["stats"]["distinct"], 2);
}

#[test]
fn a_pruned_infinite_set_cannot_be_replayed_as_a_model_value() {
    let d = tempdir().unwrap();
    fs::write(
        d.path().join("Infinite.tla"),
        r#"---- MODULE Infinite ----
EXTENDS Integers
VARIABLES x,y
Init == x = 0 /\ y = 0
Next == x' = Nat /\ y' = 1
Safe == y = 0
====
"#,
    )
    .unwrap();
    fs::write(
        d.path().join("Infinite.cfg"),
        "INIT Init NEXT Next INVARIANT Safe CONSTRAINT Safe",
    )
    .unwrap();
    let report: Value = serde_json::from_str(&run(
        d.path(),
        &[
            "check",
            "Infinite.tla",
            "--generate-spec-te",
            "--cpu",
            "--json",
        ],
        1,
    ))
    .unwrap();
    assert!(
        report["error"]["message"]
            .as_str()
            .unwrap()
            .contains("infinite set Nat"),
        "{report}"
    );
    assert!(report["trace_exploration"].is_null());
    assert!(report["trace"].is_null());
}

fn generate_and_recheck(
    root: &Path,
    spec: &str,
    exit: i32,
    generated: u64,
    distinct: u64,
) -> (PathBuf, String, String) {
    let report: Value = serde_json::from_str(&run(
        root,
        &["check", spec, "--generate-spec-te", "--cpu", "--json"],
        exit,
    ))
    .unwrap();
    let file = report["trace_exploration"].as_str().unwrap();
    let path = Path::new(file);
    let result: Value =
        serde_json::from_str(&run(root, &["check", file, "--cpu", "--json"], 0)).unwrap();
    assert_eq!(result["stats"]["generated"], generated);
    assert_eq!(result["stats"]["distinct"], distinct);
    check_tlc(
        root,
        path.file_stem().unwrap().to_str().unwrap(),
        0,
        generated,
        distinct,
    );
    (
        path.to_path_buf(),
        fs::read_to_string(path).unwrap(),
        fs::read_to_string(path.with_extension("cfg")).unwrap(),
    )
}

#[test]
fn replay_reserves_operators_constants_and_toolbox_names() {
    let d = model("SPECIFICATION Spec PROPERTY Live");
    let spec = d.path().join("Count.tla");
    let original = fs::read_to_string(&spec).unwrap();
    let extra = r#"_expression == 1
_trace == 1
_init == 1
_next == 1
_next_ == 1
_inv == 1
_prop == 1
_TTracePosition == 1
_TTraceLassoStart == 1
_TTraceLassoEnd == 1
_TETrace == 1
_TEPosition == 1
===="#;
    fs::write(&spec, original.replace("====", extra)).unwrap();
    let (_, body, cfg) = generate_and_recheck(d.path(), "Count.tla", 13, 5, 4);
    assert!(body.contains("VARIABLE _TTracePosition_"));
    assert!(body.contains("CONSTANTS _TTraceLassoStart_, _TTraceLassoEnd_"));
    assert!(body.contains("_next__ =="));
    assert!(body.contains("_prop_ =="));
    assert!(
        cfg.contains(
            "INIT _init_\nNEXT _next__\nCONSTANT _TETrace_ <- _trace_\nALIAS _expression_"
        )
    );
    assert!(cfg.contains("\\* PROPERTY _prop_"));
    fs::write(
        d.path().join("Count.cfg"),
        "CONSTANT N = 3 INIT Init NEXT Next INVARIANT Safe",
    )
    .unwrap();
    let (_, body, cfg) = generate_and_recheck(d.path(), "Count.tla", 12, 3, 3);
    assert!(body.contains("_inv_ =="));
    assert!(cfg.contains("\\* INVARIANT _inv_"));
}

// the original invariant fails in the replay only where the config reaches the same definitions
fn replay_with_original_invariant(root: &Path, file: &Path, distinct: u64) {
    let cfg = file.with_extension("cfg");
    let text = fs::read_to_string(&cfg).unwrap();
    fs::write(&cfg, format!("{text}INVARIANT Safe\n")).unwrap();
    let failed: Value = serde_json::from_str(&run(
        root,
        &["check", file.to_str().unwrap(), "--cpu", "--json"],
        12,
    ))
    .unwrap();
    assert_eq!(failed["violation"]["property"], "Safe", "{failed}");
    assert_eq!(
        failed["trace"].as_array().unwrap().len() as u64,
        distinct,
        "{failed}"
    );
    let name = file.file_stem().unwrap().to_str().unwrap();
    check_tlc(root, name, 12, distinct, distinct);
    fs::write(&cfg, text).unwrap();
}

#[test]
fn replay_copies_the_local_definitions_a_replacement_uses() {
    let d = tempdir().unwrap();
    fs::write(
        d.path().join("Hidden.tla"),
        r#"---- MODULE Hidden ----
EXTENDS Naturals
CONSTANT N
LOCAL Trace == 0
LOCAL Base == 1
RECURSIVE Depth(_)
LOCAL Depth(n) == IF n = 0 THEN 0 ELSE 1 + Depth(n - 1)
LOCAL Limit ==
    Base + Depth(1)
VARIABLE x
Init == x = 0
Next == x' = x + 1
Safe == x < N
====
"#,
    )
    .unwrap();
    fs::write(
        d.path().join("Hidden.cfg"),
        "CONSTANT N <- Limit\nINIT Init NEXT Next INVARIANT Safe",
    )
    .unwrap();
    let (file, body, cfg) = generate_and_recheck(d.path(), "Hidden.tla", 12, 3, 3);
    // TLCExt defines Trace, and SANY already exports a RECURSIVE local
    assert!(body.contains(
        "Integers, TLC\n\nLOCAL Base == 1\nLOCAL Limit ==\n    Base + Depth(1)\nVARIABLE"
    ));
    assert!(!body.contains("LOCAL Trace") && !body.contains("LOCAL Depth"));
    assert!(cfg.starts_with("CONSTANTS\n    N <- Limit\n"));
    replay_with_original_invariant(d.path(), &file, 3);
    let mut c = Client::start(d.path(), json!({"program":file}));
    assert_eq!(c.eval("N"), "2");
    c.step("next");
    assert_eq!(c.eval("x + Limit"), "3");
    c.end("disconnect");
    let report = run(d.path(), &["check", "Hidden.tla", "--cpu", "--json"], 12);
    fs::write(d.path().join("report.json"), report).unwrap();
    let mut c = Client::start(d.path(), json!({"spec":"Hidden.tla","trace":"report.json"}));
    c.step("continue");
    assert_eq!(c.eval("<<x, N, Limit>>"), "<<2, 2, 2>>");
    c.end("disconnect");
}

#[test]
fn replay_scopes_overrides_of_local_definitions_to_the_original_module() {
    let d = tempdir().unwrap();
    fs::write(
        d.path().join("Scoped.tla"),
        r#"---- MODULE Scoped ----
EXTENDS Naturals
CONSTANT N
LOCAL Cap == 9
LOCAL Two == 2
LOCAL Base == 1
LOCAL Limit == Base + 1
VARIABLE x
Init == x = 0
Next == x' = x + 1
Safe == x < N /\ x < Cap
====
"#,
    )
    .unwrap();
    // the replay's copy of Limit reads its own copy of Base
    fs::write(
        d.path().join("Scoped.cfg"),
        "CONSTANT N <- Limit Base = 2 Cap <- Two\nINIT Init NEXT Next INVARIANT Safe",
    )
    .unwrap();
    let report: Value = serde_json::from_str(&run(
        d.path(),
        &[
            "check",
            "Scoped.tla",
            "--generate-spec-te",
            "--cpu",
            "--json",
        ],
        12,
    ))
    .unwrap();
    assert_eq!(report["stopped_bfs"]["distinct"], 3, "{report}");
    let file = PathBuf::from(report["trace_exploration"].as_str().unwrap());
    let body = fs::read_to_string(&file).unwrap();
    let cfg = fs::read_to_string(file.with_extension("cfg")).unwrap();
    assert!(body.contains("TLC\n\nLOCAL Two == 2\nLOCAL Base == 1\nLOCAL Limit == Base + 1\n"));
    assert!(!body.contains("LOCAL Cap"));
    assert!(cfg.starts_with(
        "CONSTANTS\n    N <- Limit\n    Base = [Scoped] 2\n    Base = 2\n    Cap <- [Scoped] Two\n"
    ));
    let name = file.file_stem().unwrap().to_str().unwrap();
    check_tlc(d.path(), name, 0, 3, 3);
    // the interpreter and generator each read one definition per name, so warpspec stops
    let refused = cli(d.path())
        .args(["check", file.to_str().unwrap(), "--cpu"])
        .output()
        .unwrap();
    assert_eq!(refused.status.code(), Some(1), "{refused:?}");
    fs::write(
        d.path().join("Scoped.cfg"),
        "CONSTANT N = 5 Cap <- Two\nINIT Init NEXT Next INVARIANT Safe",
    )
    .unwrap();
    let (file, body, cfg) = generate_and_recheck(d.path(), "Scoped.tla", 12, 3, 3);
    assert!(body.contains("TLC\n\nLOCAL Two == 2\nVARIABLE"));
    assert!(cfg.starts_with("CONSTANTS\n    N = 5\n    Cap <- [Scoped] Two\n"));
    replay_with_original_invariant(d.path(), &file, 3);
}

#[test]
fn a_copied_local_that_clashes_with_the_replay_modules_stops_the_check() {
    let d = tempdir().unwrap();
    fs::write(
        d.path().join("Clash.tla"),
        r#"---- MODULE Clash ----
EXTENDS Naturals
CONSTANT N
LOCAL Len(s) == 2
LOCAL Limit == Len(<<>>)
VARIABLE x
Init == x = 0
Next == x' = x + 1
Safe == x < N
====
"#,
    )
    .unwrap();
    fs::write(
        d.path().join("Clash.cfg"),
        "CONSTANT N <- Limit\nINIT Init NEXT Next INVARIANT Safe",
    )
    .unwrap();
    run(d.path(), &["check", "Clash.tla", "--cpu"], 12);
    let report: Value = serde_json::from_str(&run(
        d.path(),
        &[
            "check",
            "Clash.tla",
            "--generate-spec-te",
            "--cpu",
            "--json",
        ],
        1,
    ))
    .unwrap();
    let message = report["error"]["message"].as_str().unwrap();
    assert!(
        message.starts_with("cannot write trace exploration spec: ")
            && message.contains("Operator Len already defined or declared"),
        "{report}"
    );
    assert!(report["trace"].is_null() && report["trace_exploration"].is_null());
    assert!(fs::read_dir(d.path()).unwrap().all(|e| {
        !e.unwrap()
            .file_name()
            .to_string_lossy()
            .contains("_TTrace_")
    }));
}

#[test]
fn replay_recovers_tlc_string_order_for_choose_and_watches() {
    let d = tempdir().unwrap();
    fs::write(
        d.path().join("Order.tla"),
        r#"---- MODULE Order ----
VARIABLE x
Pick == CHOOSE v \in {"open","state"} : TRUE
Init == x = Pick
Next == x' = x
Safe == x = "none"
====
"#,
    )
    .unwrap();
    fs::write(
        d.path().join("Order.cfg"),
        "INIT Init NEXT Next INVARIANT Safe",
    )
    .unwrap();
    for (flag, expected) in [
        ("-tool", "\"open\""),
        ("-noTE", "\"open\""),
        ("-generateSpecTE", "\"state\""),
    ] {
        run(
            d.path(),
            &["tlc", flag, "-dumpTrace", "json", "dump.json", "Order"],
            12,
        );
        let mut c = Client::start(d.path(), json!({"spec":"Order.tla","trace":"dump.json"}));
        assert_eq!(c.eval("x"), expected);
        assert_eq!(c.eval("Pick"), expected);
        c.end("disconnect");
    }
}

#[test]
fn report_and_explicit_load_settings_control_watches_when_states_match_both_orders() {
    let d = tempdir().unwrap();
    fs::write(
        d.path().join("Order_TTrace_1.tla"),
        r#"---- MODULE Order_TTrace_1 ----
VARIABLE x
Pick == CHOOSE v \in {"open","state"} : TRUE
Init == x = 1
Next == x' = x
Safe == x = 2
====
"#,
    )
    .unwrap();
    fs::write(
        d.path().join("Order_TTrace_1.cfg"),
        "INIT Init NEXT Next INVARIANT Safe",
    )
    .unwrap();
    let report = run(
        d.path(),
        &[
            "check",
            "Order_TTrace_1.tla",
            "--cpu",
            "--json",
            "--generate-spec-te",
        ],
        12,
    );
    assert_eq!(
        serde_json::from_str::<Value>(&report).unwrap()["settings"]["generate_spec_te"],
        true
    );
    fs::write(d.path().join("report.json"), report).unwrap();
    let mut c = Client::start(
        d.path(),
        json!({"spec":"Order_TTrace_1.tla","trace":"report.json"}),
    );
    assert_eq!(c.eval("Pick"), "\"state\"");
    c.end("disconnect");
    let mut c = Client::start(
        d.path(),
        json!({"spec":"Order_TTrace_1.tla","trace":"report.json","generateSpecTE":false}),
    );
    assert_eq!(c.eval("Pick"), "\"open\"");
    c.end("disconnect");
}

#[test]
fn model_values_that_print_as_numbers_and_booleans_keep_their_type() {
    let d = tempdir().unwrap();
    files(
        d.path(),
        &[
            (
                "MV.tla",
                r#"---- MODULE MV ----
EXTENDS TLC, TLCExt, Naturals
CONSTANT a
VARIABLES x, y, z
Init == x = TLCModelValue("123") /\ y = TLCModelValue("TRUE") /\ z = a
Next == x' = 123 /\ y' = TRUE /\ z' = z
Safe == x # 123
====
"#,
            ),
            (
                "MV.cfg",
                "CONSTANT a = a INIT Init NEXT Next INVARIANT Safe",
            ),
            (
                "Amb.tla",
                r#"---- MODULE Amb ----
EXTENDS TLC, TLCExt, Naturals
VARIABLES x, y
Init == \/ x = TLCModelValue("123") /\ y = TLCModelValue("TRUE")
        \/ x = 123 /\ y = TRUE
Next == UNCHANGED <<x, y>>
Safe == y # TRUE
====
"#,
            ),
            ("Amb.cfg", "INIT Init NEXT Next INVARIANT Safe"),
        ],
    );
    let report = run(
        d.path(),
        &[
            "check",
            "MV.tla",
            "--cpu",
            "--json",
            "--dump-trace-json",
            "dump.json",
        ],
        12,
    );
    fs::write(d.path().join("report.json"), report).unwrap();
    // TLC's own dump of this trace
    let dump: Value =
        serde_json::from_slice(&fs::read(d.path().join("dump.json")).unwrap()).unwrap();
    assert_eq!(
        dump["counterexample"]["state"],
        json!([[1, {"x": "123", "y": "TRUE", "z": "a"}], [2, {"x": 123, "y": true, "z": "a"}]])
    );
    let (_, body, _) = generate_and_recheck(d.path(), "MV.tla", 12, 2, 2);
    assert!(
        body.contains(
            r#"[x |-> TLCModelValue("123"), y |-> TLCModelValue("TRUE"), z |-> TLCModelValue("a")]"#
        ),
        "{body}"
    );
    assert!(
        body.contains(r#"[x |-> 123, y |-> TRUE, z |-> TLCModelValue("a")]"#),
        "{body}"
    );
    for trace in ["report.json", "dump.json"] {
        let mut c = Client::start(d.path(), json!({"spec":"MV.tla","trace":trace}));
        assert_eq!(c.eval("<<x = 123, y = TRUE>>"), "<<FALSE, FALSE>>");
        c.step("next");
        assert_eq!(c.eval("<<x = 123, y = TRUE>>"), "<<TRUE, TRUE>>");
        c.end("disconnect");
    }
    // the printed state matches both initial states, and only the report's types pick one
    let report = run(d.path(), &["check", "Amb.tla", "--cpu", "--json"], 12);
    fs::write(d.path().join("report.json"), report).unwrap();
    let mut c = Client::start(d.path(), json!({"spec":"Amb.tla","trace":"report.json"}));
    assert_eq!(c.eval("<<x = 123, y = TRUE>>"), "<<TRUE, TRUE>>");
    c.end("disconnect");
}

#[test]
fn replay_counts_its_trace_whatever_the_config_overrides() {
    let d = tempdir().unwrap();
    let spec = r#"---- MODULE Ov ----
EXTENDS Naturals, Sequences
VARIABLE x
Over(s) == 1
Plus(a, b) == a * b
Size(S) == IF S = {} THEN 0 ELSE IF S = {1} THEN 1 ELSE IF S = {1, 2} THEN 2 ELSE 3
Init == x = <<>>
Next == x' = Append(x, 0)
Safe == Size(DOMAIN x) < 3
====
"#;
    files(
        d.path(),
        &[
            ("Ov.tla", spec),
            (
                "Ov.cfg",
                "CONSTANT Len <- Over INIT Init NEXT Next INVARIANT Safe",
            ),
        ],
    );
    let (_, body, _) = generate_and_recheck(d.path(), "Ov.tla", 12, 4, 4);
    assert!(body.contains("_inv == ~(_TTracePosition = 4)"), "{body}");
    assert!(!body.contains("Len(_TETrace)"), "{body}");
    fs::write(
        d.path().join("Ov.cfg"),
        "CONSTANT + <- Plus INIT Init NEXT Next INVARIANT Safe",
    )
    .unwrap();
    let report: Value = serde_json::from_str(&run(
        d.path(),
        &["check", "Ov.tla", "--generate-spec-te", "--cpu", "--json"],
        1,
    ))
    .unwrap();
    assert!(
        report["error"]["message"]
            .as_str()
            .unwrap()
            .contains("the config overrides +, which the replay module applies"),
        "{report}"
    );
    assert!(report["trace_exploration"].is_null());
}

#[test]
fn watches_see_the_frames_registers_and_the_sessions_constants() {
    let d = tempdir().unwrap();
    files(
        d.path(),
        &[
            (
                "Regs.tla",
                r#"---- MODULE Regs ----
EXTENDS Naturals, TLC
VARIABLE x
Pick == RandomElement(1..100000)
Init == x = Pick /\ TLCSet(1, 7)
Next == x < Pick + 2 /\ x' = x + 1 /\ TLCSet(1, TLCGet(1) + 1)
====
"#,
            ),
            ("Regs.cfg", "INIT Init NEXT Next"),
            (
                "Count.tla",
                r#"---- MODULE Count ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 7)
Next == x' = x + 1 /\ TLCSet(1, TLCGet(1) + 1)
Safe == x < 2
====
"#,
            ),
            ("Count.cfg", "INIT Init NEXT Next INVARIANT Safe"),
        ],
    );
    let mut c = Client::start(d.path(), json!({"program":"Regs.tla"}));
    assert_eq!(c.eval("<<x - Pick, TLCGet(1)>>"), "<<0, 7>>");
    c.step("next");
    c.step("next");
    assert_eq!(c.eval("<<x - Pick, TLCGet(1)>>"), "<<2, 9>>");
    c.step("stepBack");
    assert_eq!(c.eval("<<x - Pick, TLCGet(1)>>"), "<<1, 8>>");
    c.end("disconnect");
    let report = run(d.path(), &["check", "Count.tla", "--cpu", "--json"], 12);
    fs::write(d.path().join("report.json"), report).unwrap();
    let mut c = Client::start(d.path(), json!({"spec":"Count.tla","trace":"report.json"}));
    assert_eq!(c.eval("TLCGet(1)"), "7");
    c.step("continue");
    assert_eq!(c.eval("<<x, TLCGet(1)>>"), "<<2, 9>>");
    c.end("disconnect");
}

#[test]
fn replay_restores_the_checks_settings_unless_the_launch_replaces_them() {
    let d = tempdir().unwrap();
    files(
        d.path(),
        &[
            (
                "Cfg.tla",
                r#"---- MODULE Cfg ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = TLCGet("config").worker
Next == x' = x + 1
Safe == x < 5
====
"#,
            ),
            ("Cfg.cfg", "INIT Init NEXT Next INVARIANT Safe"),
        ],
    );
    let report = run(
        d.path(),
        &["check", "Cfg.tla", "--cpu", "--threads", "4", "--json"],
        12,
    );
    let parsed: Value = serde_json::from_str(&report).unwrap();
    assert_eq!(parsed["settings"]["workers"], 4, "{parsed}");
    assert_eq!(parsed["trace"].as_array().unwrap().len(), 2);
    fs::write(d.path().join("report.json"), report).unwrap();
    let mut c = Client::start(d.path(), json!({"spec":"Cfg.tla","trace":"report.json"}));
    assert_eq!(
        c.eval(r#"<<x, TLCGet("config").worker, TLCGet("config").mode>>"#),
        r#"<<4, 4, "bfs">>"#
    );
    c.end("disconnect");
    let refused = Client::refuse(
        d.path(),
        json!({"spec":"Cfg.tla","trace":"report.json","settings":{"workers":2}}),
    );
    assert!(
        refused.contains("trace state 1 does not match"),
        "{refused}"
    );
    let refused = Client::refuse(
        d.path(),
        json!({"spec":"Cfg.tla","trace":"report.json","settings":{"threads":2}}),
    );
    assert!(refused.contains("invalid settings"), "{refused}");
}

#[test]
fn exploration_finds_the_bundled_community_modules() {
    let d = tempdir().unwrap();
    files(
        d.path(),
        &[
            (
                "Ext.tla",
                r#"---- MODULE Ext ----
EXTENDS Naturals, SequencesExt
VARIABLE x
Init == x = <<>>
Next == x' = Append(x, Len(x))
Safe == ~Contains(x, 1)
====
"#,
            ),
            ("Ext.cfg", "INIT Init NEXT Next INVARIANT Safe"),
        ],
    );
    // TLC's jar has no community modules, so only warpspec rechecks the replay
    let report: Value = serde_json::from_str(&run(
        d.path(),
        &["check", "Ext.tla", "--generate-spec-te", "--cpu", "--json"],
        12,
    ))
    .unwrap();
    let file = report["trace_exploration"].as_str().unwrap();
    let result: Value =
        serde_json::from_str(&run(d.path(), &["check", file, "--cpu", "--json"], 0)).unwrap();
    assert_eq!(result["stats"]["generated"], 3);
    assert_eq!(result["stats"]["distinct"], 3);
}

#[test]
fn replay_scopes_overrides_of_unnamed_local_instance_definitions() {
    let d = tempdir().unwrap();
    files(
        d.path(),
        &[
            (
                "Li.tla",
                r#"---- MODULE Li ----
EXTENDS Naturals
LOCAL INSTANCE Helper
VARIABLE x
Init == x = 0
Next == x' = x + 1
Safe == x < Cap
====
"#,
            ),
            ("Helper.tla", "---- MODULE Helper ----\nCap == 5\n====\n"),
            (
                "Li.cfg",
                "CONSTANT Cap = 2 INIT Init NEXT Next INVARIANT Safe",
            ),
        ],
    );
    let (file, _, cfg) = generate_and_recheck(d.path(), "Li.tla", 12, 3, 3);
    assert!(cfg.contains("Cap = [Li] 2"), "{cfg}");
    replay_with_original_invariant(d.path(), &file, 3);
}

#[test]
fn exploration_written_elsewhere_loads_the_specs_modules_before_the_libraries() {
    let d = tempdir().unwrap();
    files(
        d.path(),
        &[
            ("spec/Base.tla", "---- MODULE Base ----\nK == 1\n====\n"),
            (
                "spec/Sh.tla",
                "---- MODULE Sh ----\nEXTENDS Naturals, Base\nVARIABLE x\nInit == x = K\nNext == x' = x + 1\nSafe == x < 3\n====\n",
            ),
            ("spec/Sh.cfg", "INIT Init NEXT Next INVARIANT Safe"),
            // a library module of the same name that does not parse
            ("lib/Base.tla", "---- MODULE Base ----\nK ==\n====\n"),
        ],
    );
    let output = run(
        d.path(),
        &[
            "java",
            "-DTLA-Library=lib",
            "-cp",
            "tla2tools.jar",
            "tlc2.TLC",
            "-teSpecOutDir",
            "out",
            "spec/Sh",
        ],
        12,
    );
    let file = output
        .lines()
        .find_map(|line| line.strip_prefix("Trace exploration spec path: "))
        .unwrap_or_else(|| panic!("{output}"));
    assert!(
        Path::new(file).starts_with(d.path().join("spec/out")),
        "{file}"
    );
    let result: Value = serde_json::from_str(&run(
        d.path(),
        &["check", file, "--lib", "spec", "--cpu", "--json"],
        0,
    ))
    .unwrap();
    assert_eq!(result["stats"]["distinct"], 3, "{result}");
}

#[test]
fn closing_steps_that_are_not_stuttering_must_be_enabled() {
    let d = tempdir().unwrap();
    files(
        d.path(),
        &[
            (
                "Stop.tla",
                r#"---- MODULE Stop ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inc == x < 2 /\ x' = x + 1
Spec == Init /\ [][Inc]_x
Live == <>(x = 3)
====
"#,
            ),
            (
                "Stop.cfg",
                "SPECIFICATION Spec PROPERTY Live CHECK_DEADLOCK FALSE",
            ),
        ],
    );
    let report = run(
        d.path(),
        &[
            "check",
            "Stop.tla",
            "--cpu",
            "--json",
            "--dump-trace-json",
            "dump.json",
        ],
        13,
    );
    let mut report: Value = serde_json::from_str(&report).unwrap();
    assert_eq!(
        report["lasso_trace"]["back_to"],
        json!({"state": 1, "action": "Stuttering"})
    );
    let launch = |trace: &str| json!({"spec":"Stop.tla","trace":trace});
    fs::write(d.path().join("report.json"), report.to_string()).unwrap();
    for trace in ["report.json", "dump.json"] {
        let mut c = Client::start(d.path(), launch(trace));
        let meta = c.cmd("variables", json!({"variablesReference":2}));
        assert_eq!(meta["variables"][4]["value"], "1");
        c.end("disconnect");
    }
    // TLC records stuttering after a step by the action that took it
    let tlc = json!({"counterexample": {
        "action": [
            [[1, {"x": 0}], {"name": "Inc"}, [2, {"x": 1}]],
            [[2, {"x": 1}], {"name": "Inc"}, [3, {"x": 2}]],
            [[3, {"x": 2}], {"name": "Inc"}, [3, {"x": 2}]]
        ],
        "state": [[1, {"x": 0}], [2, {"x": 1}], [3, {"x": 2}]]
    }, "vars": ["x"]});
    fs::write(d.path().join("tlc.json"), tlc.to_string()).unwrap();
    let mut c = Client::start(d.path(), launch("tlc.json"));
    c.step("continue");
    assert_eq!(c.eval("x"), "2");
    c.end("disconnect");
    // a closing step by a named action is checked even when it returns to the last state
    report["lasso_trace"]["back_to"]["action"] = json!("Inc");
    fs::write(d.path().join("report.json"), report.to_string()).unwrap();
    let refused = Client::refuse(d.path(), launch("report.json"));
    assert!(refused.contains("invalid closing action"), "{refused}");
    let file = d.path().join("dump.json");
    let mut dump: Value = serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
    assert_eq!(
        dump["counterexample"]["action"][0][1]["name"],
        "UnnamedAction"
    );
    dump["counterexample"]["action"][0][1]["name"] = json!("Inc");
    fs::write(&file, dump.to_string()).unwrap();
    let refused = Client::refuse(d.path(), launch("dump.json"));
    assert!(refused.contains("invalid closing action"), "{refused}");
}

#[test]
fn stack_frames_follow_named_instances_to_their_module() {
    let d = tempdir().unwrap();
    files(
        d.path(),
        &[
            (
                "Main.tla",
                "---- MODULE Main ----\nEXTENDS Naturals\nVARIABLE x\nI == INSTANCE Inner\nInit == x = 0\nNext == I!Step\n====\n",
            ),
            (
                "Inner.tla",
                "---- MODULE Inner ----\nVARIABLE x\nJ == INSTANCE Leaf\nStep == J!Go\n====\n",
            ),
            (
                "lib/Leaf.tla",
                "---- MODULE Leaf ----\nEXTENDS Naturals\nVARIABLE x\n\nGo == x' = x + 1\n====\n",
            ),
            ("Main.cfg", "INIT Init NEXT Next"),
        ],
    );
    let mut c = Client::start(
        d.path(),
        json!({"program":"Main.tla","settings":{"libs":["lib"]}}),
    );
    c.step("next");
    let frame = &c.cmd("stackTrace", json!({"threadId":1}))["stackFrames"][0];
    assert_eq!(frame["name"], "I!J!Go");
    assert_eq!(
        Path::new(frame["source"]["path"].as_str().unwrap())
            .canonicalize()
            .unwrap(),
        d.path().join("lib/Leaf.tla").canonicalize().unwrap()
    );
    assert_eq!(frame["line"], 5);
    assert_eq!(frame["column"], 7);
    c.end("disconnect");
}

#[test]
fn watch_preserves_cached_lazy_filter_values() {
    let d = tempdir().unwrap();
    files(
        d.path(),
        &[
            (
                "LazyWatch.tla",
                r#"---- MODULE LazyWatch ----
EXTENDS Naturals
VARIABLE x
Evens == {n \in Nat : n % 2 = 0}
Init == x = 0 /\ 0 \in [s |-> Evens].s
Next == x' = x + 1
====
"#,
            ),
            ("LazyWatch.cfg", "INIT Init NEXT Next"),
        ],
    );
    let mut c = Client::start(d.path(), json!({"program": "LazyWatch.tla"}));
    assert_eq!(c.eval("0 \\in Evens"), "TRUE");
    assert_eq!(c.eval("1 \\in Evens"), "FALSE");
    c.end("disconnect");
}

#[test]
fn replay_captures_registers_from_the_selected_candidate() {
    let d = tempdir().unwrap();
    files(
        d.path(),
        &[
            (
                "Regs.tla",
                r#"---- MODULE Regs ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
Next ==
    \/ x = 0 /\ x' = 1 /\ TLCSet(1, 11)
    \/ x = 0 /\ x' = 2 /\ TLCSet(1, 22)
    \/ x = 1 /\ x' = 3 /\ TLCSet(1, TLCGet(1) + 1)
====
"#,
            ),
            ("Regs.cfg", "INIT Init NEXT Next"),
        ],
    );
    let tlc = json!({"counterexample": {
        "action": [
            [[1, {"x": 0}], {"name": "Next"}, [2, {"x": 1}]],
            [[2, {"x": 1}], {"name": "Next"}, [3, {"x": 3}]]
        ],
        "state": [[1, {"x": 0}], [2, {"x": 1}], [3, {"x": 3}]]
    }, "vars": ["x"]});
    fs::write(d.path().join("tlc.json"), tlc.to_string()).unwrap();
    let mut c = Client::start(d.path(), json!({"spec": "Regs.tla", "trace": "tlc.json"}));
    c.step("next");
    assert_eq!(c.eval("x"), "1");
    assert_eq!(c.eval("TLCGet(1)"), "11");
    c.step("next");
    assert_eq!(c.eval("x"), "3");
    assert_eq!(c.eval("TLCGet(1)"), "12");
    c.end("disconnect");
}

#[test]
fn trace_exploration_keeps_local_instance_for_qualified_replacement() {
    let d = tempdir().unwrap();
    files(
        d.path(),
        &[
            (
                "QualLocal.tla",
                r#"---- MODULE QualLocal ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
LOCAL INSTANCE Helper
LOCAL Limit == J!Cap
Init == x = 0
Next == x < N /\ x' = x + 1
Safe == x < N
====
"#,
            ),
            (
                "Helper.tla",
                "---- MODULE Helper ----\nJ == INSTANCE Leaf\n====\n",
            ),
            ("Leaf.tla", "---- MODULE Leaf ----\nCap == 2\n====\n"),
            (
                "QualLocal.cfg",
                "CONSTANT N <- Limit\nINIT Init\nNEXT Next\nINVARIANT Safe\n",
            ),
        ],
    );
    let (file, spec, _) = generate_and_recheck(d.path(), "QualLocal.tla", 12, 3, 3);
    assert!(spec.contains("LOCAL INSTANCE Helper"), "{spec}");
    assert!(spec.contains("LOCAL Limit == J!Cap"), "{spec}");
    replay_with_original_invariant(d.path(), &file, 3);
}

#[test]
fn nested_instance_stack_frames_keep_root_lookup_order() {
    let d = tempdir().unwrap();
    files(
        d.path(),
        &[
            (
                "Main.tla",
                "---- MODULE Main ----\nEXTENDS Naturals\nVARIABLE x\nI == INSTANCE Inner\nInit == x = 0\nNext == I!Step\n====\n",
            ),
            (
                "lib/Inner.tla",
                "---- MODULE Inner ----\nVARIABLE x\nJ == INSTANCE Leaf\nStep == J!Go\n====\n",
            ),
            (
                "Leaf.tla",
                "---- MODULE Leaf ----\nEXTENDS Naturals\nVARIABLE x\n\nGo == x' = x + 1\n====\n",
            ),
            (
                "lib/Leaf.tla",
                "---- MODULE Leaf ----\nEXTENDS Naturals\nVARIABLE x\n\n\n\nGo == x' = x + 2\n====\n",
            ),
            ("Main.cfg", "INIT Init NEXT Next"),
        ],
    );
    let mut c = Client::start(
        d.path(),
        json!({"program": "Main.tla", "settings": {"libs": ["lib"]}}),
    );
    c.step("next");
    assert_eq!(c.eval("x"), "1");
    let frame = &c.cmd("stackTrace", json!({"threadId": 1}))["stackFrames"][0];
    assert_eq!(frame["name"], "I!J!Go");
    assert_eq!(
        Path::new(frame["source"]["path"].as_str().unwrap())
            .canonicalize()
            .unwrap(),
        d.path().join("Leaf.tla").canonicalize().unwrap()
    );
    assert_eq!(frame["line"], 5);
    c.end("disconnect");
}

#[test]
fn lib_first_stack_frames_open_the_library_module() {
    let d = tempdir().unwrap();
    files(
        d.path(),
        &[
            (
                "Main.tla",
                "---- MODULE Main ----\nEXTENDS Naturals\nVARIABLE x\nI == INSTANCE Leaf\nInit == x = 0\nNext == I!Go\n====\n",
            ),
            (
                "Leaf.tla",
                "---- MODULE Leaf ----\nEXTENDS Naturals\nVARIABLE x\nGo == x' = x + 1\n====\n",
            ),
            (
                "first/Leaf.tla",
                "---- MODULE Leaf ----\nEXTENDS Naturals\nVARIABLE x\n\n\nGo == x' = x + 2\n====\n",
            ),
            ("Main.cfg", "INIT Init NEXT Next"),
        ],
    );
    let mut c = Client::start(
        d.path(),
        json!({"program": "Main.tla", "settings": {"lib_first": ["first"]}}),
    );
    c.step("next");
    assert_eq!(c.eval("x"), "2");
    let frame = &c.cmd("stackTrace", json!({"threadId": 1}))["stackFrames"][0];
    assert_eq!(frame["name"], "I!Go");
    assert_eq!(
        Path::new(frame["source"]["path"].as_str().unwrap())
            .canonicalize()
            .unwrap(),
        d.path().join("first/Leaf.tla").canonicalize().unwrap()
    );
    assert_eq!(frame["line"], 6);
    c.end("disconnect");
}
