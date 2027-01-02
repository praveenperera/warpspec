//! The three commands that gate on completion evidence, each run on a fake checker that is
//! good or bad in one known way. They share one grader, so each must name the same change

#![cfg(target_os = "linux")]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use tempfile::TempDir;

/// Checks the one-word, two-state model every fixture here has, except that the model named
/// Target has the fault in `$0.fault`
const FAKE: &str = r#"#!/bin/sh
for arg; do
    [ "$last" = --cpu-backend ] && engine=$arg
    case $arg in --build-only) build=1 ;; *.cfg) cfg=${arg##*/} ;; esac
    last=$arg
done
fault=none distinct=2 words=1 code=0 result=ok error=null tier0=null
case $cfg in
    Invariants*) distinct=8192 ;;
    Depth*) distinct=${cfg#Depth} distinct=${distinct%.cfg} ;;
    Target.cfg | Words1.cfg | X.cfg) fault=$(cat "$0.fault") ;;
esac
generated=$((distinct + 1))
case $fault:$engine in
    timeout:jit) [ "$build" ] || exec sleep 30 ;;
    missing:auto) exit 139 ;;
    answer:*) distinct=1 ;;
    slowanswer:jit) distinct=1; [ "$build" ] || exec sleep 30 ;;
    slowanswer:*) distinct=1 ;;
    wider:*) words=2 ;;
esac
backend='"jit"'
[ "$engine" = interp ] && backend='"interp"'
compile='{"outcome":"compiled","state":{"words":'$words',"actions":1}}'
stats='{"generated":'$generated',"distinct":'$distinct',"depth":'$distinct'}'
if [ "$fault" = refused ]; then
    result=stopped code=1 backend=null stats=null build=
    compile='{"outcome":"not_attempted","reason":null,"state":null}'
    error='{"kind":"generation","reason":"unsupported","message":"refused"}'
elif [ "$fault" = fallback ] || [ "$fault" = unread ]; then
    if [ "$engine" = jit ]; then
        result=stopped code=1 backend=null stats=null build=
        compile='{"outcome":"declined","reason":"tuple_key","state":null}'
        error='{"kind":"generation","reason":"unsupported","message":"declined"}'
    else
        backend='"interp"' compile=null
        [ "$engine" = auto ] && tier0='{"outcome":"fallback","fallback_kind":"declined"}'
    fi
    [ "$fault" = unread ] && compile=null
fi
[ "$build" ] && result=built stats=null
cat <<REPORT
{"schema_version":1,"version":"0.5.0","result":"$result","exit_code":$code,
 "cpu_backend":$backend,"threads":1,"compile":$compile,"stats":$stats,
 "simulation":null,"violation":null,"trace":null,"error":$error,"tier0":$tier0,
 "timings":{"run_s":0.001,"total_s":0.01}}
REPORT
exit $code
"#;

/// One way a checker regresses and the change every command must name
#[derive(Clone, Copy, Debug)]
enum Fault {
    None,
    Fallback,
    Refused,
    Timeout,
    Missing,
    Answer,
    Wider,
    /// A fallback in an older report, whose reason the decoder does not know
    Unread,
    /// A forced search that runs out of time beside a wrong automatic answer
    SlowAnswer,
}

impl Fault {
    const BAD: [Self; 6] = [
        Self::Fallback,
        Self::Refused,
        Self::Timeout,
        Self::Missing,
        Self::Answer,
        Self::Wider,
    ];

    /// The change as text and as the continuous report serializes it
    fn change(self) -> (&'static str, Value) {
        match self {
            Self::None => ("Same", json!("same")),
            Self::Fallback | Self::Refused => ("Lost", json!("lost")),
            Self::Timeout | Self::Missing | Self::Unread => ("Undecided", json!("undecided")),
            Self::Answer | Self::SlowAnswer => ("AnswerChanged", json!("answer_changed")),
            Self::Wider => (
                "Wider { from: 1, to: 2 }",
                json!({"wider": {"from": 1, "to": 2}}),
            ),
        }
    }

    fn label(self) -> String {
        format!("{self:?}").to_lowercase()
    }
}

struct Checkout(TempDir);

impl Checkout {
    fn new() -> Self {
        let dir = TempDir::new().unwrap();
        let files = [
            (
                "specs/completion/cases.toml",
                "[Target]\nconfig = \"Target.cfg\"\ncounts = [2, 3, 2]\n",
            ),
            ("specs/completion/accepted-losses.toml", "loss = []\n"),
            ("specs/completion/fixtures/Target.tla", ""),
            ("specs/completion/fixtures/Target.cfg", ""),
            (
                "specs/sentinel/manifest.json",
                r#"{"models":[{"name":"Target","owner":"crates/gen","area":"core",
                    "max_state_words":1,"expected":{"result":"ok",
                    "totals":{"distinct":2,"generated":3,"depth":2}}}],
                    "scaling":{"name":"Unused","owner":"crates/interp",
                    "small":{"cfg":"A","totals":{"distinct":1,"generated":1,"depth":1}},
                    "large":{"cfg":"B","totals":{"distinct":1,"generated":1,"depth":1}},
                    "max_time_ratio":16,"max_rss_growth_kib":1}}"#,
            ),
            ("X.tla", ""),
            ("X.cfg", ""),
            ("specs/sentinel/Target.tla", ""),
            ("specs/sentinel/Target.cfg", ""),
            (
                "specs/continuous/manifest.toml",
                "anchors = []\n[rotation]\nmodels = \"models.tsv\"\noracle = \"oracle.tsv\"\n\
                 holdouts = \"manifest.toml\"\n[scaling]\ninvariants = [1, 2]\ndepth = [2, 3]\n\
                 words = [1, 2]\npacking = [1, 2]\nkeys = [1, 2]\n",
            ),
            (
                "models.tsv",
                "spec\tcfg\tmode\t\nX.tla\tX.cfg\texhaustive search\t\n",
            ),
            (
                "oracle.tsv",
                "cfg\tdistinct\ttotal\tdepth\truntime\tresult\tworkers\nX.cfg\t2\t3\t2\t\tsuccess\t1\n",
            ),
        ];
        for (name, text) in files {
            write(&dir.path().join(name), text);
        }
        for (family, points) in [
            ("Invariants", [1, 2]),
            ("Depth", [2, 3]),
            ("Words", [1, 2]),
            ("Packing", [1, 2]),
            ("Keys", [1, 2]),
        ] {
            let scaling = dir.path().join("specs/continuous/scaling");
            write(&scaling.join(format!("{family}.tla")), "");
            for point in points {
                write(&scaling.join(format!("{family}{point}.cfg")), "");
            }
        }
        Self(dir)
    }

    fn checker(&self, fault: Fault) -> PathBuf {
        let bin = self.0.path().join(fault.label());
        write(&bin, FAKE);
        write(&bin.with_extension("fault"), &fault.label());
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
        bin
    }

    fn xtask(&self, args: &[&str], bins: &[(&str, &Path)]) -> Output {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_xtask"));
        cmd.env_remove("XTASK_REPO_ROOT")
            .env_remove("GITHUB_STEP_SUMMARY")
            .current_dir(self.0.path())
            .arg("--root")
            .arg(self.0.path())
            .args(args);
        for (flag, bin) in bins {
            cmd.arg(flag).arg(bin);
        }
        cmd.output().unwrap()
    }

    fn panel(&self, fault: Fault) -> Output {
        let (old, new) = (self.checker(Fault::None), self.checker(fault));
        let sha = format!("{:x}", Sha256::digest(fs::read(&old).unwrap()));
        self.xtask(
            &[
                "bench",
                "jit-coverage",
                "--completion-diff",
                "--timeout",
                "2",
                "--baseline-sha256",
                &sha,
            ],
            &[("--baseline", &old), ("--candidate", &new)],
        )
    }

    fn sentinel(&self, fault: Fault) -> Output {
        self.xtask(
            &["sentinel", "--changed-files", "crates/gen/src/value.rs"],
            &[("--warpspec", &self.checker(fault))],
        )
    }

    /// Compares two checkers on the scaling models and the first `slice` rotating ones
    fn continuous(&self, old: Fault, new: Fault, slice: &str) -> (Output, Value) {
        let (old, new) = (self.checker(old), self.checker(new));
        let out = self.xtask(
            &[
                "continuous-check",
                "--examples-dir",
                ".",
                "--slice-size",
                slice,
                "--timeout-secs",
                "2",
            ],
            &[("--baseline-bin", &old), ("--bin", &new)],
        );
        let report = fs::read(self.0.path().join("continuous.json"))
            .unwrap_or_else(|e| panic!("{e}: {}", text(&out)));
        (out, serde_json::from_slice(&report).unwrap())
    }
}

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn text(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

#[test]
fn the_completion_panel_rejects_each_known_bad_checker() {
    let checkout = Checkout::new();
    let good = checkout.panel(Fault::None);
    assert!(good.status.success(), "{}", text(&good));
    assert!(text(&good).contains("Target Same PASS"), "{}", text(&good));
    for fault in Fault::BAD {
        let out = checkout.panel(fault);
        let row = format!("Target {} FAIL", fault.change().0);
        assert!(!out.status.success(), "{fault:?}");
        assert!(text(&out).contains(&row), "{fault:?}: {}", text(&out));
    }
}

#[test]
fn the_sentinel_rejects_each_known_bad_checker() {
    let checkout = Checkout::new();
    let good = checkout.sentinel(Fault::None);
    assert!(good.status.success(), "{}", text(&good));
    for check in ["Completion", "Diagnostic", "Interp"] {
        let row = format!("PASS Target/{check}");
        assert!(text(&good).contains(&row), "{}", text(&good));
    }
    for fault in Fault::BAD {
        let out = checkout.sentinel(fault);
        let row = format!("Target/Completion: {}", fault.change().0);
        assert!(!out.status.success(), "{fault:?}");
        assert!(text(&out).contains(&row), "{fault:?}: {}", text(&out));
    }
}

#[test]
fn the_continuous_check_rejects_each_known_bad_checker() {
    let checkout = Checkout::new();
    for fault in [Fault::None].into_iter().chain(Fault::BAD) {
        let (out, report) = checkout.continuous(Fault::None, fault, "0");
        let rows = report["rows"].as_array().unwrap();
        assert_eq!(rows.len(), 10, "{}", text(&out));
        for row in rows {
            let expected = if row["id"] == "scaling/Words1.cfg" {
                fault.change().1
            } else {
                Fault::None.change().1
            };
            assert_eq!(row["completion"], expected, "{fault:?}: {row}");
            // timing and memory alerts depend on the host's load
            let graded = row["alerts"].as_array().unwrap().iter().any(|a| {
                ["admission", "state_words", "answer", "evidence", "engine"]
                    .contains(&a["metric"].as_str().unwrap())
            });
            assert_eq!(graded, expected != json!("same"), "{fault:?}: {row}");
        }
        if !matches!(fault, Fault::None) {
            assert!(!out.status.success(), "{fault:?}");
        }
    }
}

/// The rotating model alone, whose reference may lack evidence and which may be listed
#[test]
fn the_continuous_check_passes_only_known_gaps_in_the_evidence() {
    use Fault::*;
    let listed = Some("[gaps.\"X.cfg\"]\njit = \"timeout\"\nreason = \"too many states\"\n");
    let refused = Some("[gaps.\"X.cfg\"]\nauto = \"refusal\"\nreason = \"no such feature\"\n");
    for (old, new, listing, change, alert, note) in [
        // the parent showed nothing, so the oracle decides
        (Unread, None, Option::None, "same", "", "reference"),
        (Missing, None, Option::None, "same", "", "reference"),
        (
            Missing,
            Answer,
            Option::None,
            "answer_changed",
            "answer",
            "",
        ),
        // but what its other processes showed still counts
        (Missing, Fallback, Option::None, "lost", "admission", ""),
        (Timeout, Timeout, Option::None, "undecided", "evidence", ""),
        (Timeout, Timeout, listed, "same", "", "gap"),
        (Timeout, None, listed, "same", "gap", "reference"),
        (None, Timeout, listed, "undecided", "evidence", ""),
        // its forced search finished, so its entry is wrong as well
        (Timeout, Missing, listed, "undecided", "evidence,gap", ""),
        (Timeout, SlowAnswer, listed, "answer_changed", "answer", ""),
        (Refused, Refused, refused, "same", "", "gap"),
        (None, Refused, refused, "undecided", "evidence", ""),
        (Refused, None, refused, "gained", "gap", ""),
    ] {
        let checkout = Checkout::new();
        if let Some(listing) = listing {
            let path = checkout.0.path().join("specs/continuous/manifest.toml");
            let manifest = fs::read_to_string(&path).unwrap();
            write(&path, &format!("{manifest}{listing}"));
        }
        let (out, report) = checkout.continuous(old, new, "1");
        let case = format!("{old:?} -> {new:?}, {listing:?}: {}", text(&out));
        let rows = report["rows"].as_array().unwrap();
        let row = rows.iter().find(|row| row["id"] == "X.cfg").unwrap();
        // timing and memory alerts depend on the host's load
        let metrics = |found: &Value| -> Vec<String> {
            let found = found.as_array().unwrap().iter();
            let metrics = found.map(|f| f["metric"].as_str().unwrap().to_owned());
            metrics
                .filter(|m| !["wall_ms", "peak_kib", "engine"].contains(&m.as_str()))
                .collect()
        };
        let one = |metric: &str| -> Vec<String> {
            metric.split_terminator(',').map(str::to_owned).collect()
        };
        assert_eq!(row["completion"], change, "{case}");
        assert_eq!(metrics(&row["alerts"]), one(alert), "{case}");
        assert_eq!(metrics(&row["notes"]), one(note), "{case}");
        if !alert.is_empty() {
            assert!(!out.status.success(), "{case}");
        }
    }
}

#[test]
fn a_saved_report_is_a_baseline_and_changed_inputs_are_not() {
    let checkout = Checkout::new();
    checkout.continuous(Fault::None, Fault::None, "0");
    let saved = checkout.0.path().join("saved.json");
    fs::rename(checkout.0.path().join("continuous.json"), &saved).unwrap();
    let rerun = || {
        checkout.xtask(
            &[
                "continuous-check",
                "--examples-dir",
                ".",
                "--slice-size",
                "0",
            ],
            &[
                ("--baseline", &saved),
                ("--bin", &checkout.checker(Fault::None)),
            ],
        );
        let report: Value =
            serde_json::from_slice(&fs::read(checkout.0.path().join("continuous.json")).unwrap())
                .unwrap();
        let rows = report["rows"].as_array().unwrap();
        rows.iter()
            .map(|r| (r["id"] == "scaling/Keys1.cfg", r["completion"].clone()))
            .collect::<Vec<_>>()
    };
    let before = rerun();
    assert_eq!(before.len(), 10);
    assert!(before.iter().all(|(_, change)| change == "same"));
    write(
        &checkout.0.path().join("specs/continuous/scaling/Keys1.cfg"),
        "CONSTANT X = 1",
    );
    for (changed, change) in rerun() {
        assert_eq!(change, if changed { "undecided" } else { "same" });
    }
}
