//! The state words, their decoder and the producing arena travel together

#[path = "support/harness.rs"]
mod harness;

use std::{fs, path::Path, process::Command, sync::Arc};

use serde_json::Value as Json;
use warpspec_cranelift::Arena;
use warpspec_gen::pipeline::{
    CompileOptions, CompileRequest, CompileTarget, DeclineReason, EffectGrant, compile,
    lower::LowerError,
};
use warpspec_interp::{Limits, Options, PackedModel, RunConfig, StartupOutcome, startup};
use warpspec_lir::{
    GpuModule, ModelMeta,
    gpu::Kind,
    interp::{Error, Interp, Sink, Value},
    ir::{ArenaFn, Int},
    traced::{Event, TraceWalk},
};
use warpspec_trace::{
    Val,
    layout::{DecodeError, Lay, Map, Ty},
};

const MODEL: &str = "specs/regress/NestedHandles.tla";
const BAGS: [&str; 3] = [
    "[items |-> {<<1>>, <<2>>}, lookup |-> (0 :> 1)]",
    r#"[items |-> {<<"a">>, <<"z">>}, lookup |-> (0 :> "z")]"#,
    "[items |-> {<<FALSE>>, <<TRUE>>}, lookup |-> (0 :> TRUE)]",
];

/// Whether an automatic check may answer from tier 0, which races the compile on a cold cache
#[derive(Clone, Copy)]
enum Tier0 {
    /// Tier 0 is on and no compiled code is cached, so either engine may answer first
    Cold,
    /// Only the engine `auto` selects answers
    Off,
}

fn check(engine: &str, args: &[&str], pause: bool, code: i32) -> Json {
    check_with(engine, args, pause, code, Tier0::Off)
}

fn closing(v: &Json) -> &Json {
    if !v["stats"].is_null() {
        &v["stats"]
    } else if !v["compiled_bfs"].is_null() {
        &v["compiled_bfs"]
    } else {
        &v["stopped_bfs"]
    }
}

fn check_with(engine: &str, args: &[&str], pause: bool, code: i32, tier0: Tier0) -> Json {
    let mut cmd = Command::new(harness::program(engine));
    for name in [
        "WARPSPEC_TIER0",
        "WARPSPEC_TIER0_RACE",
        "WARPSPEC_TIER0_MAX_STATES",
        "WARPSPEC_TIER0_MAX_MS",
    ] {
        cmd.env_remove(name);
    }
    match tier0 {
        Tier0::Cold => cmd.env("WARPSPEC_CODE_CACHE_MAX", "0"),
        Tier0::Off => cmd.env("WARPSPEC_TIER0", "off"),
    };
    cmd.args(["check", MODEL, "--cpu", "--cpu-backend", engine, "--json"])
        .args(args);
    if pause {
        cmd.env("TLAGPU_PAUSE_AT_DEPTH", "2");
    }
    let out = cmd.output().unwrap();
    let v: Json = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| panic!("{e}: {out:?}"));
    assert_eq!(out.status.code(), Some(code), "{v}");
    assert_eq!(v["exit_code"], code);
    if code == 12 {
        assert_eq!(v["violation"]["property"], "Early");
        let counts = closing(&v);
        for k in ["distinct", "generated", "depth"] {
            assert_eq!(counts[k], 3, "{v}");
        }
        assert_eq!(v["trace"].as_array().unwrap().len(), 3);
        for (i, tla) in BAGS.iter().enumerate() {
            assert_eq!(v["trace"][i]["tla"]["bag"], *tla);
            assert_eq!(v["trace"][i]["vars"]["n"], i);
        }
    } else {
        assert!(v["trace"].is_null() && v["stats"].is_null() && v["violation"].is_null());
        assert_eq!(v["result"], if pause { "paused" } else { "stopped" });
    }
    v
}

#[test]
fn nested_state_replays_across_engines_and_requires_the_saved_arena() {
    let expected = check("interp", &[], false, 12);
    let automatic = check("auto", &[], false, 12);
    assert_eq!(automatic["cpu_backend"], "jit");
    assert_eq!(automatic["trace"], expected["trace"]);
    // the trace is the same whichever engine wins the race
    let cold = check_with("auto", &[], false, 12, Tier0::Cold);
    assert_eq!(cold["trace"], expected["trace"]);
    for (save, load) in harness::active_rows(
        [("jit", "jit"), ("jit", "rustc"), ("rustc", "jit")],
        |&(save, load)| if load == "jit" { save } else { load },
    ) {
        let direct = check(save, &[], false, 12);
        assert_eq!(direct["cpu_backend"], save);
        assert_eq!(direct["trace"], expected["trace"]);
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().to_str().unwrap();
        let paused = check(
            save,
            &["--checkpoint", path, "--checkpoint-interval", "0"],
            true,
            3,
        );
        assert_eq!(paused["checkpoint"]["depth"], 2);
        let resume = ["--recover", path];
        let done = check(load, &resume, false, 12);
        assert_eq!(done["cpu_backend"], load);
        assert_eq!(done["checkpoint"]["recovered_depth"], 2);
        assert_eq!(done["trace"], direct["trace"]);
        let manifest = dir.path().join("manifest.json");
        let meta: Json = serde_json::from_slice(&fs::read(&manifest).unwrap()).unwrap();
        let saved = &meta["checkpoint"];
        let data = dir.path().join(format!("ckpt-{}", saved["seq"]));
        let arena = data.join("arena.bin");
        let bytes = fs::read(&arena).unwrap();
        assert_eq!(saved["intern"]["bytes"], bytes.len());
        fs::remove_file(&arena).unwrap();
        check("jit", &resume, false, 1);
        fs::write(&arena, &bytes[1..]).unwrap();
        check("jit", &resume, false, 1);
        fs::write(&arena, bytes).unwrap();
        let mut wrong = meta;
        wrong["checkpoint"]["identity"]["artifact"] = Json::Null;
        fs::write(manifest, serde_json::to_vec(&wrong).unwrap()).unwrap();
        check("jit", &resume, false, 1);
    }
}

#[test]
fn forced_gpu_declines_before_device_selection() {
    for backend in [None, Some("ptx"), Some("nvrtc")] {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
        cmd.args(["check", MODEL, "--gpu", "--json"])
            .env("WARPSPEC_NO_GPU", "1")
            .env_remove("WARPSPEC_CUDA_BACKEND");
        if let Some(name) = backend {
            cmd.env("WARPSPEC_CUDA_BACKEND", name);
        }
        let out = cmd.output().unwrap();
        let v: Json =
            serde_json::from_slice(&out.stdout).unwrap_or_else(|e| panic!("{e}: {out:?}"));
        assert_eq!(out.status.code(), Some(1), "{v}");
        assert_eq!(v["result"], "stopped");
        assert_eq!(v["gpu_ineligible"]["outcome"], "refused", "{v}");
        let blocker = &v["gpu_ineligible"]["blockers"][0];
        assert_eq!(blocker["kind"], "interned_handle", "{v}");
        assert_eq!(blocker["subject"]["name"], "bag");
        assert!(v["stats"].is_null() && v["trace"].is_null() && v["violation"].is_null());
    }
}

struct Walk {
    arena: Arc<Arena>,
    states: Vec<Vec<u64>>,
}

impl Sink for Walk {
    fn generated(&mut self) {
        panic!()
    }
    fn overflow(&mut self) {
        panic!()
    }
    fn emit(&mut self, _: Value) {
        panic!()
    }
    fn pruned(&mut self, _: u32) {
        panic!()
    }
    fn arena(&mut self, f: ArenaFn, args: &[Value]) -> Result<Value, Error> {
        self.arena.eval(f, args).map_err(Error::Malformed)
    }
    fn trace(&mut self, event: Event<'_>) -> Result<bool, Error> {
        let Event::Kept {
            state, copies: 1, ..
        } = event
        else {
            panic!("{event:?}")
        };
        self.states.push(state.to_vec());
        Ok(false)
    }
}

warpspec_intern::arena_reader!(resolve, Val, '_, str::to_owned);

#[test]
fn lir_checks_order_after_resolving_each_nested_member_and_declines_devices() {
    let spec = Path::new(MODEL);
    let snap = startup(
        spec,
        &spec.with_extension("cfg"),
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!()
            };
            Ok(ready.snapshot().unwrap().clone())
        },
    )
    .unwrap();
    let gpu = snap
        .compiler_input(CompileRequest::verdict(CompileTarget::Gpu))
        .unwrap();
    assert!(
        matches!(compile(&gpu,CompileOptions::default()),Err(LowerError::Declined(DeclineReason::InternedHandle {variable: Some((_,name))})) if name=="bag")
    );
    let input = snap
        .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
            EffectGrant::Denied,
        )))
        .unwrap();
    let mut package = compile(&input, CompileOptions::default()).unwrap();
    let m = package.lir().unwrap();
    assert_eq!(
        GpuModule::try_from(m.clone()).unwrap_err().kind,
        Kind::InternedHandle
    );
    assert!(ModelMeta::new("NestedHandles", m, None).uses_intern);
    let layout = package.layout();
    assert!(layout.uses_intern());
    let Lay::Map(Map::Rec(fields)) = &layout.variables()[1].lay else {
        panic!("{layout:?}")
    };
    assert!(
        matches!(fields.as_slice(), [
            (items, Lay::Leaf { ty: Ty::Handle, .. }),
            (lookup, Lay::Map(Map::Fun(entries))),
        ] if items == "items"
            && lookup == "lookup"
            && matches!(entries.as_slice(), [(Val::Int(0), Lay::Leaf { ty: Ty::Handle, .. })])),
        "{fields:?}"
    );
    let mut walk = Walk {
        arena: Arena::new(m.intern.as_ref().unwrap()),
        states: vec![m.meta.init.clone()],
    };
    let interp = Interp::new(m).unwrap();
    for (i, tla) in BAGS.iter().enumerate() {
        let state = &walk.states[i];
        let resolved = |id| resolve(walk.arena.get(), id).ok();
        assert_eq!(
            layout
                .try_decode_var_with(state, 1, &resolved)
                .unwrap()
                .to_tla(),
            *tla
        );
        let state = Value::Array(
            state
                .iter()
                .map(|&n| Value::int(Int::U64, n.into()))
                .collect(),
        );
        assert_eq!(
            interp
                .call("invariants_hold", &mut [state.clone()], Some(&mut walk))
                .unwrap()
                .bits(),
            Some(u128::from(i == 2))
        );
        if i < 2 {
            assert_eq!(
                interp
                    .call(TraceWalk::Full.name(), &mut [state], Some(&mut walk))
                    .unwrap()
                    .bits(),
                Some(1)
            );
        }
    }
    // verify nested handle member-order checks resolve handles before comparing
    let (h_1, h_2) = {
        let a = walk.arena.get();
        let one = a.intern_int(1).unwrap();
        let two = a.intern_int(2).unwrap();
        let s_1 = a.intern_seq(&[one]).unwrap();
        let s_2 = a.intern_seq(&[two]).unwrap();
        (s_1.raw(), s_2.raw())
    };
    let members_layout = warpspec_trace::layout::Layout::new(
        2,
        vec![warpspec_trace::layout::Var {
            name: "s".into(),
            lay: Lay::Members {
                count: warpspec_trace::layout::Pos {
                    word: 0,
                    off: 0,
                    width: 2,
                },
                elems: vec![
                    Lay::Leaf {
                        at: warpspec_trace::layout::Pos {
                            word: 0,
                            off: 2,
                            width: 32,
                        },
                        ty: Ty::Handle,
                    },
                    Lay::Leaf {
                        at: warpspec_trace::layout::Pos {
                            word: 1,
                            off: 0,
                            width: 32,
                        },
                        ty: Ty::Handle,
                    },
                ],
            },
        }],
        vec![],
        vec![],
    )
    .unwrap();
    let ordered = [2u64 | (u64::from(h_1) << 2), u64::from(h_2)];
    assert_eq!(
        members_layout
            .try_decode_var_with(&ordered, 0, &|id| resolve(walk.arena.get(), id).ok())
            .unwrap()
            .to_tla(),
        "{<<1>>, <<2>>}"
    );
    let swapped = [2u64 | (u64::from(h_2) << 2), u64::from(h_1)];
    assert_eq!(
        members_layout.try_decode_var_with(&swapped, 0, &|id| resolve(walk.arena.get(), id).ok()),
        Err(DecodeError::MemberOrder)
    );
    assert!(
        package
            .decode(&input.startup.tree, &walk.states[1])
            .is_err()
    );
    assert!(package.install_arena(None).is_err());
    let other = Arena::new(&Default::default());
    assert!(
        package
            .install_arena(Some(&other.checkpoint().unwrap().to_bytes()))
            .is_err()
    );
    package
        .install_arena(Some(&walk.arena.checkpoint().unwrap().to_bytes()))
        .unwrap();
    assert_eq!(
        package
            .decode(&input.startup.tree, &walk.states[1])
            .unwrap()
            .len(),
        2
    );
    let path = warpspec_trace::Path {
        states: walk.states,
        slots: vec![0, 0],
        end: warpspec_trace::End::Last,
    };
    let rendered = warpspec_trace::render::render_with(
        package.layout(),
        &path,
        &warpspec_trace::Failure::Invariant {
            code: 1,
            kind: warpspec_trace::InvKind::Overflow,
            name: "Early".into(),
        },
        None,
        Some(&|id| package.resolve_handle(id)),
    )
    .unwrap();
    for (step, expected) in BAGS.iter().enumerate() {
        assert_eq!(rendered.json["trace"][step]["tla"]["bag"], *expected);
    }
}

#[cfg(unix)]
struct ReapChild(Option<std::process::Child>);

#[cfg(unix)]
impl ReapChild {
    fn new(child: std::process::Child) -> Self {
        Self(Some(child))
    }

    fn as_mut(&mut self) -> &mut std::process::Child {
        self.0.as_mut().expect("child still owned")
    }

    fn wait_with_output(mut self) -> std::io::Result<std::process::Output> {
        self.0.take().expect("child still owned").wait_with_output()
    }
}

#[cfg(unix)]
impl Drop for ReapChild {
    fn drop(&mut self) {
        if let Some(mut child) = self.0.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

#[cfg(unix)]
fn wait_until(
    child: &mut ReapChild,
    timeout: std::time::Duration,
    label: &str,
    mut ready: impl FnMut() -> bool,
) -> Result<(), String> {
    use std::io::Read;

    let deadline = std::time::Instant::now() + timeout;
    loop {
        if ready() {
            return Ok(());
        }
        if let Some(status) = child.as_mut().try_wait().unwrap() {
            let pid = child.as_mut().id();
            let mut stdout = String::new();
            let mut stderr = String::new();
            if let Some(mut out) = child.as_mut().stdout.take() {
                let _ = out.read_to_string(&mut stdout);
            }
            if let Some(mut err) = child.as_mut().stderr.take() {
                let _ = err.read_to_string(&mut stderr);
            }
            return Err(format!(
                "child {pid} exited ({status}) before {label}: stdout={stdout} stderr={stderr}"
            ));
        }
        if std::time::Instant::now() >= deadline {
            return Err(format!("timed out waiting for {label}"));
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
}

/// Whether `parent` has started a checkpointing runner, the only child it starts with SIGTERM
/// blocked. `parent` passes signals on by then, while the SIGTERM handler it installs at startup
/// ends it
#[cfg(target_os = "linux")]
fn runner_holds_sigterm(parent: i32) -> bool {
    let term_bit = 1u64 << (libc::SIGTERM - 1);
    let Ok(threads) = fs::read_dir(format!("/proc/{parent}/task")) else {
        return false;
    };
    threads
        .flatten()
        .filter_map(|thread| fs::read_to_string(thread.path().join("children")).ok())
        .flat_map(|pids| {
            pids.split_whitespace()
                .map(str::to_owned)
                .collect::<Vec<_>>()
        })
        .filter_map(|pid| fs::read_to_string(format!("/proc/{pid}/status")).ok())
        .filter_map(|status| {
            let blocked = status
                .lines()
                .find_map(|line| line.strip_prefix("SigBlk:\t"))?;
            u64::from_str_radix(blocked.trim(), 16).ok()
        })
        .any(|blocked| blocked & term_bit != 0)
}

#[cfg(unix)]
#[test]
fn signals_pause_a_compiled_search_and_recover_the_uninterrupted_result() {
    use std::process::Stdio;
    use std::time::Duration;

    let spec_dir = tempfile::tempdir().unwrap();
    let spec = spec_dir.path().join("SignalPause.tla");
    let cfg = spec_dir.path().join("SignalPause.cfg");
    fs::write(
        &spec,
        "---- MODULE SignalPause ----\n\
         EXTENDS Naturals\n\
         VARIABLES x, y, z\n\
         Init == x = 0 /\\ y = 0 /\\ z = 0\n\
         Next == \\/ (x < 155 /\\ x' = x + 1 /\\ y' = y /\\ z' = z)\n\
                 \\/ (y < 155 /\\ x' = x /\\ y' = y + 1 /\\ z' = z)\n\
                 \\/ (z < 155 /\\ x' = x /\\ y' = y /\\ z' = z + 1)\n\
         Inv == x + y + z < 465\n\
         ====\n",
    )
    .unwrap();
    fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    // uninterrupted run warms the rustc runner cache and records the oracle verdict, counts and trace
    let base_out = Command::new(harness::program("rustc"))
        .args(["check"])
        .arg(&spec)
        .arg(&cfg)
        .args([
            "--cpu",
            "--cpu-backend",
            "rustc",
            "--threads",
            "1",
            "--json",
        ])
        .output()
        .unwrap();
    assert_eq!(base_out.status.code(), Some(12), "{base_out:?}");
    let expected: Json = serde_json::from_slice(&base_out.stdout).unwrap();
    assert_eq!(expected["violation"]["property"], "Inv");
    let tlc = closing(&expected);
    assert_eq!(
        [&tlc["generated"], &tlc["distinct"], &tlc["depth"]],
        [11316239, 3796416, 466],
        "TLC's totals"
    );

    for (engine, sig, recover_engine) in [
        ("jit", libc::SIGTERM, "jit"),
        ("jit", libc::SIGINT, "jit"),
        ("rustc", libc::SIGTERM, "rustc"),
        ("rustc", libc::SIGINT, "jit"),
    ] {
        let ck_dir = tempfile::tempdir().unwrap();
        let lock = ck_dir.path().join("lock");
        let mut child = ReapChild::new(
            Command::new(harness::program(engine))
                .args(["check"])
                .arg(&spec)
                .arg(&cfg)
                .args([
                    "--cpu",
                    "--cpu-backend",
                    engine,
                    "--threads",
                    "1",
                    "--checkpoint",
                ])
                .arg(ck_dir.path())
                .arg("--json")
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap(),
        );
        let pid = i32::try_from(child.as_mut().id()).unwrap();

        // `lock` is created immediately after the runner installs its pause signal handlers
        if let Err(err) = wait_until(
            &mut child,
            Duration::from_secs(60),
            &format!("the {engine} checkpoint lock before signal {sig}"),
            || lock.exists(),
        ) {
            panic!("{err}");
        }

        // SAFETY: sends the test signal directly to the spawned warpspec process
        assert_eq!(unsafe { libc::kill(pid, sig) }, 0);

        let paused_out = child.wait_with_output().unwrap();
        let paused: Json = serde_json::from_slice(&paused_out.stdout).unwrap_or_else(|e| {
            panic!(
                "signal {sig} did not produce paused JSON ({e}): status={:?} stderr={}",
                paused_out.status,
                String::from_utf8_lossy(&paused_out.stderr)
            )
        });
        assert_eq!(paused_out.status.code(), Some(3), "{paused}");
        assert_eq!(paused["exit_code"], 3);
        assert_eq!(paused["result"], "paused");
        assert!(paused["trace"].is_null() && paused["stats"].is_null());
        assert_eq!(paused["checkpoint"]["saves"], 1);
        assert!(paused["checkpoint"]["depth"].as_u64().unwrap() >= 1);
        assert!(ck_dir.path().join("manifest.json").exists());

        let resumed_out = Command::new(harness::program(recover_engine))
            .args(["check"])
            .arg(&spec)
            .arg(&cfg)
            .args([
                "--cpu",
                "--cpu-backend",
                recover_engine,
                "--threads",
                "1",
                "--recover",
            ])
            .arg(ck_dir.path())
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(resumed_out.status.code(), Some(12), "{resumed_out:?}");
        let resumed: Json = serde_json::from_slice(&resumed_out.stdout).unwrap();
        assert_eq!(resumed["cpu_backend"], recover_engine);
        assert_eq!(resumed["violation"], expected["violation"]);
        let resumed_counts = closing(&resumed);
        let expected_counts = closing(&expected);
        assert_eq!(resumed_counts["distinct"], expected_counts["distinct"]);
        assert_eq!(resumed_counts["generated"], expected_counts["generated"]);
        assert_eq!(resumed_counts["depth"], expected_counts["depth"]);
        assert_eq!(resumed["trace"], expected["trace"]);
    }

    // end-to-end early SIGTERM delivery once the reference passes signals on to its runner; the unit
    // test in runner::pause::tests proves deterministic delivery before child handler installation
    #[cfg(target_os = "linux")]
    {
        let ck_dir = tempfile::tempdir().unwrap();
        let mut child = ReapChild::new(
            Command::new(harness::program("rustc"))
                .args(["check"])
                .arg(&spec)
                .arg(&cfg)
                .args(["--cpu", "--cpu-backend", "rustc", "--checkpoint"])
                .arg(ck_dir.path())
                .arg("--json")
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .unwrap(),
        );
        let pid = i32::try_from(child.as_mut().id()).unwrap();
        if let Err(err) = wait_until(
            &mut child,
            Duration::from_secs(60),
            "a runner holding SIGTERM",
            || runner_holds_sigterm(pid) || ck_dir.path().join("lock").exists(),
        ) {
            panic!("{err}");
        }
        // SAFETY: sends SIGTERM to the spawned warpspec process during runner startup
        assert_eq!(unsafe { libc::kill(pid, libc::SIGTERM) }, 0);
        let paused_out = child.wait_with_output().unwrap();
        let paused: Json = serde_json::from_slice(&paused_out.stdout).unwrap_or_else(|e| {
            panic!(
                "startup SIGTERM did not produce paused JSON ({e}): status={:?} stderr={}",
                paused_out.status,
                String::from_utf8_lossy(&paused_out.stderr)
            )
        });
        assert_eq!(paused_out.status.code(), Some(3), "{paused}");
        assert_eq!(paused["exit_code"], 3);
        assert_eq!(paused["result"], "paused");
        assert!(paused["trace"].is_null() && paused["stats"].is_null());
        assert_eq!(paused["checkpoint"]["saves"], 1);
        assert!(paused["checkpoint"]["depth"].as_u64().unwrap() >= 1);
        assert!(ck_dir.path().join("manifest.json").exists());

        let resumed_out = Command::new(harness::program("rustc"))
            .args(["check"])
            .arg(&spec)
            .arg(&cfg)
            .args(["--cpu", "--cpu-backend", "rustc", "--recover"])
            .arg(ck_dir.path())
            .arg("--json")
            .output()
            .unwrap();
        assert_eq!(resumed_out.status.code(), Some(12), "{resumed_out:?}");
        let resumed: Json = serde_json::from_slice(&resumed_out.stdout).unwrap();
        assert_eq!(resumed["violation"], expected["violation"]);
        assert_eq!(resumed["stats"]["distinct"], expected["stats"]["distinct"]);
        assert_eq!(
            resumed["stats"]["generated"],
            expected["stats"]["generated"]
        );
        assert_eq!(resumed["stats"]["depth"], expected["stats"]["depth"]);
        assert_eq!(resumed["trace"], expected["trace"]);
    }
}
