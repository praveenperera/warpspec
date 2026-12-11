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
    assert!(body.contains("_next ==\n    /\\ \\E i,j \\in DOMAIN _TETrace:"));
    assert!(body.contains("/\\ tag' = _TETrace[j].tag"));
    assert!(cfg.starts_with("CONSTANTS\n    N = 3\n"));
    assert!(cfg.contains("CHECK_DEADLOCK FALSE\nINIT _init\nNEXT _next\n"));
    assert!(cfg.ends_with("CONSTANT _TETrace <- _trace\nALIAS _expression\n"));
    if let Some(start) = loop_start {
        assert!(cfg.contains(&format!(
            "_TTraceLassoStart = {start}\n    _TTraceLassoEnd = {distinct}"
        )));
        assert!(cfg.contains("VIEW _view"));
        assert!(body.contains("/\\ j = _TTraceLassoStart"));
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
        assert!(body.contains("_inv == ~(TLCGet(\"level\") = Len(_TETrace)"));
    }
    let result: Value = serde_json::from_str(&run(
        root,
        &["check", file.to_str().unwrap(), "--cpu", "--json"],
        0,
    ))
    .unwrap();
    assert_eq!(result["stats"]["generated"], generated, "{result}");
    assert_eq!(result["stats"]["distinct"], distinct);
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
        assert_eq!(o.status.code(), Some(0), "{o:?}");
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
        c.cmd("configurationDone", json!({}));
        assert_eq!(c.event("stopped")["reason"], "entry");
        c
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
