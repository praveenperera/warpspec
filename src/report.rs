//! Publish a check only after all finalizers have run
mod answer;
mod continued;
mod dfid;
mod diagnostics;
mod dump;
pub(crate) use dfid::Dfid;
pub(crate) use dump::Staged;
mod simulate;
mod stop;
use crate::dispatch::{CheckEffects, Engine, Path};

use crate::progress::{self, Human, Reporter, Search};
use crate::request::{Backend, Cpu, Mode, Request};
pub(crate) use answer::{Answer, Diff, Resolved};
use serde_json::{Value, json};
use std::{process::ExitCode, sync::Arc, time::Instant};
pub(crate) use stop::{OverflowPath, overflow, usage};
use warpspec_interp::{LiveEffects, ReadyRun, Stop};

pub(crate) enum Completion {
    Paused,
    RunnerFault(String),
    Answer(Answer),
    Overflow(stop::Overflow),
    Encoding {
        name: String,
        limit: warpspec_gen::pipeline::types::EncodingLimit,
    },
}

struct Invocation {
    spec: String,
    cfg: String,
    mode: &'static str,
    workers: u32,
    requested: String,
    started: Instant,
}

/// Which run took the check's search path, and when it started
struct Started {
    path: Path,
    at: Instant,
    by: Answerer,
}

/// Who answered the check
enum Answerer {
    /// The check's own run
    Check,
    /// Tier 0's effect-free probe, which the check adopted
    Tier0Probe,
}

#[derive(Default)]
pub(crate) struct Output {
    pub(crate) tlc: Option<Arc<crate::tlc::tool::Printer>>,
    /// Shows the search's counts until the answer is ready
    progress: Option<Reporter>,
    pub(crate) decline: Option<crate::dispatch::eligibility::Decline>,
    pub(crate) checkpoint: Option<warpspec_abi::wire::CheckpointReport>,
    pub(crate) handles: bool,
    path: Option<Started>,
    /// The cache entry the compiled code came from, none when the check compiled nothing or
    /// cached nothing
    cache: Option<crate::cache::CodeUse>,
    request: Option<Invocation>,
    usage_mode: Option<&'static str>,
    json: bool,
    pub(crate) dfid: Option<Dfid>,
    pub(crate) index: Option<warpspec_abi::wire::VisitedIndex>,
    /// What the compiled search's liveness pass used
    pub(crate) liveness: Option<warpspec_abi::wire::LivenessStats>,
    pub(crate) hint: Option<&'static str>,
    /// The state dump the search writes beside its destination
    state_dump: Option<Staged>,
    /// Held from the first file the check writes for its own output until its report is done,
    /// so it covers the commit and the stop that may follow
    limit: Option<dump::LimitErrors>,
    /// Print each trace state after the first with only the variables that changed
    pub(crate) diff_trace: bool,
    quiet: bool,
    no_trace: bool,
    continued: Option<warpspec_abi::check_order::ContinueExitPolicy>,
    trace_limit: Option<u64>,
}

impl Output {
    /// Keeps the file size limit an error from here until the report is done
    pub(crate) fn report_size_limit(&mut self) {
        self.limit.get_or_insert_with(dump::LimitErrors::new);
    }

    /// Takes the dump the search is about to write
    pub(crate) fn stage(&mut self, dump: Staged) {
        self.report_size_limit();
        self.state_dump = Some(dump);
    }

    pub(crate) fn start(&mut self, path: Path) {
        self.start_at(path, Instant::now());
    }
    /// Starts the run that answers the check; a new path drops any cache entry an earlier
    /// path recorded, since that path's code answers nothing
    pub(crate) fn start_at(&mut self, path: Path, started: Instant) {
        self.answered_by(path, started, Answerer::Check);
    }

    /// The check adopted tier 0's probe, which took `path` from `started`
    pub(crate) fn adopt_at(&mut self, path: Path, started: Instant) {
        self.answered_by(path, started, Answerer::Tier0Probe);
    }

    fn answered_by(&mut self, path: Path, at: Instant, by: Answerer) {
        let (engine, reason) = match &path {
            // a device reports its counts only once its search is done
            Path::Device(..) => (None, None),
            Path::Compiled(Engine::Jit) => (Some("Cranelift JIT"), None),
            Path::Compiled(Engine::Rustc) => (Some("rustc runner"), None),
            Path::Interpreter => (Some("interpreter"), None),
            Path::Fallback(why) => (Some("interpreter"), Some(why.clone())),
        };
        if let Some(engine) = engine {
            progress::search_starts(Search { engine, reason });
        }
        self.path = Some(Started { path, at, by });
        self.cache = None;
    }

    /// Shows the counts of the searches that follow startup, on stderr for `check` unless
    /// `--json` or `--quiet`, and among TLC's messages for `tlc`
    pub(crate) fn report_progress(&mut self, ready: &ReadyRun<'_, LiveEffects>) {
        let (render, cadence) = match &self.tlc {
            Some(tlc) => Arc::clone(tlc).live(ready.startup_prints(), ready.startup_messages()),
            None if self.json || self.quiet => return,
            None => Human::for_stderr(),
        };
        self.progress = Some(Reporter::start(render, cadence));
    }

    /// Ends the live reports, so nothing they show comes after the answer begins
    fn end_progress(&mut self) {
        let note = (!self.json && !self.quiet && self.tlc.is_none())
            .then(|| self.decline.as_ref().filter(|d| d.is_fallback()))
            .flatten()
            .map(|d| d.note());
        match (self.progress.take(), note) {
            (Some(reporter), Some(note)) => reporter.note(note),
            (None, Some(note)) => eprintln!("{note}"),
            (_, None) => {}
        }
    }
    /// Records the cache entry the compiled code came from, once its runner has exited
    pub(crate) fn cached(&mut self, code: Option<crate::cache::CodeUse>) {
        self.cache = code;
    }
    /// Stops a check whose warpspec could not be pinned against an upgrade
    pub(crate) fn replaced(self, e: &crate::install::PinError) -> ExitCode {
        self.misused(&e.message(), e.hint())
    }
    /// Stops a check that cannot begin as it was asked for, with a way around it
    pub(crate) fn misused(self, message: &str, hint: Option<&str>) -> ExitCode {
        stop::unstarted(&self, message, hint)
    }
    /// What startup found, for a run whose backend never got to answer the check it settled
    pub(crate) fn settled_message(&self, startup: &warpspec_interp::StartupReport) -> String {
        answer::settled_message(&startup.verdict, self.check_mode())
    }
    pub(crate) fn new(r: &Request) -> Self {
        let (json, quiet) = match r.effects.output {
            crate::request::Output::Json => (true, false),
            crate::request::Output::Text { quiet } => (false, quiet),
        };
        let mode = match r.mode {
            Mode::Bfs | Mode::Continue => "exhaustive",
            Mode::Dfid(_) => "dfid",
            Mode::Walk(_) => "simulate",
        };
        let cpu_name = |cpu| match cpu {
            Cpu::Auto => "auto",
            Cpu::Interp => "interp",
            Cpu::Jit => "jit",
            Cpu::Rustc => "rustc",
        };
        let requested = match r.backend {
            Backend::Automatic { cpu, .. } => format!("auto (CPU: {})", cpu_name(cpu)),
            Backend::Cpu(cpu) => format!("CPU ({})", cpu_name(cpu)),
            Backend::Gpu { .. } => "GPU".into(),
        };
        Self {
            decline: None,
            tlc: None,
            progress: None,
            path: None,
            handles: false,
            checkpoint: None,
            cache: None,
            request: Some(Invocation {
                spec: r.spec.display().to_string(),
                cfg: r.cfg.display().to_string(),
                mode,
                workers: r.options.workers.max(1),
                requested,
                started: Instant::now(),
            }),
            usage_mode: None,
            json,
            dfid: None,
            index: None,
            liveness: None,
            hint: None,
            state_dump: None,
            limit: None,
            diff_trace: false,
            quiet,
            no_trace: r.effects.no_trace,
            continued: matches!(r.mode, Mode::Continue).then_some(r.options.continue_policy),
            trace_limit: r.features.trace_limit,
        }
    }

    /// Stops before startup has an effect owner
    pub(crate) fn stop(self, why: Stop) -> ExitCode {
        stop::show(&self, why, Vec::new(), None)
    }

    /// Only a resolved answer with a complete transcript can commit the check's writes
    pub(crate) fn show(
        mut self,
        run: Result<Completion, Stop>,
        startup: Vec<Vec<String>>,
        effects: &CheckEffects,
    ) -> ExitCode {
        self.end_progress();
        self.report_size_limit();
        let state_dump = self.state_dump.take();
        match run {
            Ok(Completion::Paused) => {
                let out = self.envelope("paused", 3, &startup);
                if self.json {
                    println!("{out}");
                } else if let Some(c) = &self.checkpoint {
                    println!("Search paused. Checkpoint saved in {}", c.dir.as_str());
                }
                ExitCode::from(3)
            }
            Ok(Completion::RunnerFault(message)) => stop::fault(&self, message, &startup),
            Ok(Completion::Answer(answer)) => answer.settle(&self, startup, effects, state_dump),
            Ok(Completion::Overflow(overflow)) => overflow.publish(&self, startup),
            Ok(Completion::Encoding { name, limit }) => {
                stop::encoding(&self, &startup, name, limit)
            }
            Err(stop) => stop::show(&self, stop, startup, None),
        }
    }

    /// The cache entry an answer's code came from; a stopped check reports none
    fn cache_entry(&self) -> Value {
        self.cache.as_ref().map_or(Value::Null, |c| {
            // the pipeline compiles the model on every check, so only its code is ever cached
            json!({"key":c.key.to_string(),"inputs_hit":false,"hit":c.hit,"dir":c.dir})
        })
    }

    fn envelope<'a>(
        &self,
        result: &str,
        code: u8,
        prints: impl IntoIterator<Item = &'a Vec<String>>,
    ) -> Value {
        let mut out = json!({
            "tool":"warpspec","version":env!("CARGO_PKG_VERSION"),"schema_version":1,
            "result":result,"exit_code":code,"mode":"exhaustive","spec":null,"cfg":null,
            "backend":null,"cpu_backend":null,"threads":null,"device":null,
            "stats":null,"simulation":null,"violation":null,"trace":null,"lasso_trace":null,
            "error":null,"notes":[],"prints":lines(prints),"gpu_ineligible":self.decline,"model":null,
            "cache":null,"checkpoint":null,"runner_log":[],"runner":null,"auto_widen":null,
            "timings":{"generate_s":0,"build_s":0,"run_s":0,"search_s":0,
            "total_s":self.request.as_ref().map_or(0.,|r|r.started.elapsed().as_secs_f64())}
        });
        if result != "stopped" {
            out["checkpoint"] = json!(self.checkpoint);
            if let Some(index) = self.index {
                out["runner"] = json!({"index":index});
            }
            if let Some(liveness) = &self.liveness {
                out["runner"]["extra"] = json!({"liveness":liveness});
            }
        }
        if let Some(mode) = self.usage_mode {
            out["mode"] = json!(mode);
        }
        if let Some(r) = &self.request {
            out["spec"] = json!(r.spec);
            out["cfg"] = json!(r.cfg);
            out["mode"] = json!(r.mode);
            out["notes"] = json!([format!("Requested backend: {}", r.requested)]);
            if self.handles {
                out["notes"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!("Interned values are held as handles"));
            }
            if let Some(decline) = self.decline.as_ref().filter(|d| d.is_fallback()) {
                out["notes"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!(decline.note()));
            }
            if let Some(Started { path, at, by }) = &self.path {
                out["timings"]["run_s"] = json!(at.elapsed().as_secs_f64());
                match by {
                    Answerer::Check => {}
                    // a stopped report takes no answer, the probe's included
                    Answerer::Tier0Probe if result == "stopped" => {}
                    Answerer::Tier0Probe => out["speculative"] = json!("tier0"),
                }
                let cpu = match path {
                    Path::Device(backend, name) => {
                        out["backend"] = json!(match backend {
                            crate::device::Backend::Metal => "metal",
                            crate::device::Backend::Cuda(_) => "gpu",
                        });
                        out["device"] = json!(name);
                        return out;
                    }
                    Path::Compiled(Engine::Jit) => "jit",
                    Path::Compiled(Engine::Rustc) => "rustc",
                    Path::Interpreter => "interp",
                    Path::Fallback(why) => {
                        out["notes"].as_array_mut().unwrap().push(json!(why));
                        "interp"
                    }
                };
                out["backend"] = json!("cpu");
                out["cpu_backend"] = json!(cpu);
                if self.dfid.is_some() {
                    out["threads"] = json!(1);
                    if r.workers > 1 {
                        out["notes"].as_array_mut().unwrap().push(json!(
                            "--threads is ignored for DFID, which uses one worker"
                        ));
                    }
                } else {
                    out["threads"] = json!(r.workers);
                }
            }
        }
        out
    }
}
fn lines<'a>(prints: impl IntoIterator<Item = &'a Vec<String>>) -> Vec<String> {
    prints
        .into_iter()
        .flat_map(|p| {
            warpspec_interp::print_text(p)
                .lines()
                .map(str::to_owned)
                .collect::<Vec<_>>()
        })
        .collect()
}

impl Completion {
    pub(crate) fn finished(result: warpspec_interp::FinalReport) -> Self {
        Self::Answer(Answer::Finished(Box::new(result)))
    }
    pub(crate) fn settled(report: warpspec_interp::StartupReport) -> Self {
        Self::Answer(Answer::Settled(Box::new(report)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cache::{CodeUse, key::Key};

    #[test]
    fn a_fault_keeps_only_its_startup_output() {
        // use the real stdout publisher with a copy of the caller's startup buffer
        const CHILD: &str = "WARPSPEC_TEST_FAULT_REPORT";
        if std::env::var_os(CHILD).is_some() {
            let startup = vec![vec!["17".into()]];
            let fault = Stop::Startup {
                stop: Box::new(Stop::Fault("damaged evidence".into())),
                prints: startup.clone(),
                warned: Vec::new(),
            };
            let output = Output {
                json: true,
                ..Default::default()
            };
            let effects = CheckEffects::new().unwrap();
            assert_eq!(
                output.show(Err(fault), startup, &effects),
                ExitCode::FAILURE
            );
            return;
        }
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "--exact",
                "report::tests::a_fault_keeps_only_its_startup_output",
                "--nocapture",
            ])
            .env(CHILD, "1")
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        let text = String::from_utf8(out.stdout).unwrap();
        let start = text.find('{').expect("a stopped report");
        let report = serde_json::Deserializer::from_str(&text[start..])
            .into_iter::<Value>()
            .next()
            .unwrap()
            .unwrap();
        assert_eq!(report["result"], "stopped");
        assert_eq!(report["exit_code"], 1);
        assert_eq!(report["error"]["kind"], "runner");
        assert_eq!(report["error"]["reason"], "fault");
        assert_eq!(report["error"]["message"], "damaged evidence");
        assert_eq!(report["prints"], json!(["17"]));
        for key in [
            "stats",
            "violation",
            "trace",
            "lasso_trace",
            "simulation",
            "postcondition",
        ] {
            assert!(report[key].is_null(), "{report}");
        }
    }

    /// Every interpreter fallback starts a new path, which drops the entry the JIT recorded,
    /// and a stopped report names no entry even while the compiled path holds one
    #[test]
    fn only_the_answering_path_names_its_cache_entry() {
        let mut output = Output {
            json: true,
            request: Some(Invocation {
                spec: "S.tla".into(),
                cfg: "S.cfg".into(),
                mode: "exhaustive",
                workers: 1,
                requested: "CPU (auto)".into(),
                started: Instant::now(),
            }),
            ..Default::default()
        };
        let key = "a".repeat(64);
        output.start(Path::Compiled(Engine::Jit));
        output.cached(Some(CodeUse {
            key: Key::parse(&key).unwrap(),
            hit: true,
            dir: "/cache/v1/code".into(),
        }));
        assert_eq!(
            output.cache_entry(),
            json!({"key":key,"inputs_hit":false,"hit":true,"dir":"/cache/v1/code"})
        );
        let stopped = output.envelope("stopped", 1, &[]);
        assert_eq!(stopped["cpu_backend"], "jit");
        assert!(stopped["cache"].is_null(), "{stopped}");

        output.start(Path::Fallback("the JIT runner stopped".into()));
        assert!(output.cache_entry().is_null());
        let answered = output.envelope("ok", 0, &[]);
        assert_eq!(answered["cpu_backend"], "interp");
        assert!(answered["cache"].is_null(), "{answered}");
    }
}
