//! `cargo xtask verify gpu` with fakes of NVIDIA's tools, which start no program, so nothing here
//! reaches a GPU

#![cfg(target_os = "linux")]

use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

use serde_json::Value;
use tempfile::TempDir;

/// Reports as the real tool would, apart from what the file `$0.fault` names
const TOOL: &str = r#"#!/bin/sh
[ "$1" = --version ] && { echo "Version 1"; exit 0; }
for arg; do
    case $last in
        --tool) tool=$arg ;;
        --log-file) log=$arg ;;
        --cache-dir) cache=$arg ;;
        gpu-fault) planted=$arg ;;
    esac
    case $arg in */true) none=1 ;; esac
    last=$arg
done
fault=$(cat "$0.fault")
echo "$tool" >> "$0.calls"
clean="ERROR SUMMARY: 0 errors" found="ERROR SUMMARY: 1 error"
if [ "$tool" = racecheck ]; then
    clean="RACECHECK SUMMARY: 0 hazards displayed (0 errors, 0 warnings)"
    found="RACECHECK SUMMARY: 1 hazard displayed (1 error, 0 warnings)"
fi
if [ "$none" ]; then
    echo "========= Error: no CUDA call" > "$log"
    [ "$fault" = eager ] && echo "========= $clean" > "$log"
    exit 255
fi
if [ "$planted" ] && [ "$planted" != none ] && [ "$fault" != "blind-$tool" ]; then
    echo "========= $found" > "$log"
    exit 9
fi
echo "========= $clean" > "$log"
[ "$planted" ] && exit 0
if [ "$fault" != uncached ]; then
    mkdir -p "$cache/v1"
    { printf WSCUBIN1; cat "$0.kernel"; } > "$cache/v1/kernel.cubin"
fi
backend=gpu distinct=2
case $fault in
    finding) echo "========= $found" > "$log"; exit 9 ;;
    silent) : > "$log" ;;
    cpu) backend=cpu ;;
    counts) distinct=1 ;;
esac
echo '{"backend":"'$backend'","exit_code":12,"violation":{"property":"Inv"},
 "stats":{"generated":3,"distinct":'$distinct',"depth":2}}'
exit 12
"#;

/// Copies the PTX, which the fake nvdisasm reads
const PTXAS: &str = "#!/bin/sh\ncp \"$3\" \"$5\"\n";

const NVDISASM: &str = r#"#!/bin/sh
echo ".text.kernel:"
grep -q '[.]shared' "$1" && echo "  STS [UR4], R0 ;"
grep -q '^bar[.]' "$1" && echo "  BAR.SYNC 0x0 ;"
exit 0
"#;

/// Kernels every tool has something to look at in, and kernels only memcheck has
const SYNCHRONIZED: &str = ".shared\nbar.sync 0;\n";
const PLAIN: &str = "st.global\n";

struct Checkout(TempDir);

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

impl Checkout {
    fn new() -> Self {
        let checkout = Self(TempDir::new().unwrap());
        write(
            &checkout.path("specs/gpu/sanitizer.toml"),
            "[[case]]\nfamily = \"search\"\nspec = \"X.tla\"\ncfg = \"X.cfg\"\nexit = 12\n\
             property = \"Inv\"\ncounts = [3, 2, 2]\n",
        );
        write(&checkout.path("X.tla"), "");
        write(&checkout.path("X.cfg"), "");
        checkout.script("warpspec", "#!/bin/sh\necho warpspec 1\n");
        checkout.script("bin/nvidia-smi", "#!/bin/sh\necho a GPU, 1\n");
        checkout.script("bin/compute-sanitizer", TOOL);
        checkout.script("bin/ptxas", PTXAS);
        checkout.script("bin/nvdisasm", NVDISASM);
        checkout
    }

    fn path(&self, name: &str) -> PathBuf {
        self.0.path().join(name)
    }

    fn script(&self, name: &str, text: &str) {
        write(&self.path(name), text);
        fs::set_permissions(self.path(name), fs::Permissions::from_mode(0o755)).unwrap();
    }

    fn command(&self, fault: &str, kernel: &str) -> Command {
        write(&self.path("bin/compute-sanitizer.fault"), fault);
        write(&self.path("bin/compute-sanitizer.kernel"), kernel);
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_xtask"));
        let path = format!("{}:/usr/bin:/bin", self.path("bin").display());
        cmd.env_clear()
            .env("HOME", self.0.path())
            .env("PATH", path)
            .env("HOMEBASED_JOB_ID", "7")
            .env("CUDA_VISIBLE_DEVICES", "0")
            .current_dir(self.0.path())
            .arg("--root")
            .arg(self.0.path())
            .args(["verify", "gpu", "--bin", "warpspec", "--out", "out"])
            .arg("--toolkit")
            .arg(self.path("bin"));
        cmd
    }

    fn calls(&self) -> usize {
        fs::read_to_string(self.path("bin/compute-sanitizer.calls"))
            .map_or(0, |calls| calls.lines().count())
    }

    /// The names of the runs with this verdict
    fn runs(&self, verdict: &str) -> Vec<String> {
        let report: Value =
            serde_json::from_slice(&fs::read(self.path("out/gpu.json")).unwrap()).unwrap();
        let runs = report["runs"].as_array().unwrap();
        let named = |verdict: &str| -> Vec<String> {
            (runs.iter())
                .filter(|run| run["verdict"] == verdict)
                .map(|run| run["name"].as_str().unwrap().to_owned())
                .collect()
        };
        assert_eq!(runs.len(), 15);
        assert_eq!(report["passed"], named("failed").is_empty());
        let not_covered = report["not_covered"][0].as_str().unwrap();
        assert!(not_covered.starts_with("races on global memory"));
        named(verdict)
    }
}

fn text(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

const TOOLS: [&str; 3] = ["memcheck", "racecheck", "synccheck"];

fn searches(tools: &[&str]) -> Vec<String> {
    let of = |compiler: &str| {
        (tools.iter())
            .map(|tool| format!("00-search-X-{compiler}-{tool}"))
            .collect::<Vec<_>>()
    };
    [of("ptx"), of("nvrtc")].concat()
}

#[test]
fn a_pass_needs_every_planted_fault_found_and_the_gpus_own_answer() {
    for (fault, failed) in [
        ("nothing", vec![]),
        ("blind-memcheck", vec!["planted-bounds-memcheck".to_owned()]),
        ("blind-racecheck", vec!["planted-race-racecheck".to_owned()]),
        (
            "blind-synccheck",
            vec!["planted-barrier-synccheck".to_owned()],
        ),
        (
            "eager",
            TOOLS.map(|tool| format!("no-cuda-{tool}")).to_vec(),
        ),
        ("finding", searches(&TOOLS)),
        ("silent", searches(&TOOLS)),
        ("cpu", searches(&TOOLS)),
        ("counts", searches(&TOOLS)),
        ("uncached", searches(&TOOLS[1..])),
    ] {
        let checkout = Checkout::new();
        let out = checkout.command(fault, SYNCHRONIZED).output().unwrap();
        assert_eq!(checkout.runs("failed"), failed, "{fault}: {}", text(&out));
        assert_eq!(out.status.success(), failed.is_empty(), "{fault}");
        assert!(checkout.runs("not_applicable").is_empty());
    }
}

#[test]
fn a_tool_with_nothing_to_look_at_is_never_clean() {
    let checkout = Checkout::new();
    let out = checkout.command("nothing", PLAIN).output().unwrap();
    assert!(out.status.success(), "{}", text(&out));
    assert_eq!(checkout.runs("clean"), searches(&TOOLS[..1]));
    assert_eq!(checkout.runs("not_applicable"), searches(&TOOLS[1..]));
    assert_eq!(checkout.calls(), 11);

    // a disassembler that shows no shared memory would make every kernel look plain
    let checkout = Checkout::new();
    checkout.script("bin/nvdisasm", "#!/bin/sh\necho .text.kernel:\n");
    let out = checkout.command("nothing", PLAIN).output().unwrap();
    assert!(!out.status.success() && text(&out).contains("reads as"));
    assert_eq!(checkout.calls(), 0);
}

#[test]
fn a_stopped_job_goes_on_and_mixes_no_binaries() {
    let checkout = Checkout::new();
    let yielding = checkout.path("yield");
    write(&yielding, "");
    let mut cmd = checkout.command("nothing", SYNCHRONIZED);
    let out = cmd.env("HOMEBASED_YIELD_FILE", &yielding).output().unwrap();
    assert_eq!(out.status.code(), Some(75), "{}", text(&out));
    assert!(!checkout.path("out/gpu.json").exists());
    assert_eq!(checkout.calls(), 0);

    assert!(
        checkout
            .command("nothing", SYNCHRONIZED)
            .status()
            .unwrap()
            .success()
    );
    let all = checkout.calls();
    assert_eq!(all, 15);
    fs::remove_file(checkout.path("out/runs/no-cuda-memcheck.json")).unwrap();
    assert!(
        checkout
            .command("nothing", SYNCHRONIZED)
            .status()
            .unwrap()
            .success()
    );
    assert_eq!(checkout.calls(), all + 1);

    checkout.script("warpspec", "#!/bin/sh\necho warpspec 2\n");
    let out = checkout.command("nothing", SYNCHRONIZED).output().unwrap();
    assert!(!out.status.success() && text(&out).contains("holds runs of"));
    assert_eq!(checkout.calls(), all + 1);
}

#[test]
fn nothing_starts_outside_the_queue() {
    let checkout = Checkout::new();
    for (name, value) in [("HOMEBASED_JOB_ID", ""), ("CUDA_VISIBLE_DEVICES", "")] {
        let out = checkout
            .command("nothing", SYNCHRONIZED)
            .env(name, value)
            .output()
            .unwrap();
        assert!(!out.status.success() && text(&out).contains("GPU queue"));
    }
    let fault = Command::new(env!("CARGO_BIN_EXE_xtask"))
        .env_clear()
        .env("HOME", checkout.0.path())
        .args(["verify", "gpu-fault", "none"])
        .output()
        .unwrap();
    assert!(!fault.status.success() && text(&fault).contains("GPU queue"));
    assert_eq!(checkout.calls(), 0);
}
