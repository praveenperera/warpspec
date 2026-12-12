//! A single DAP session over stdio or a local TCP connection

mod replay;

use std::io::{self, BufRead, BufReader, Write};
use std::net::{Ipv4Addr, TcpListener};
use std::path::PathBuf;
use std::process::ExitCode;
use std::thread;

use color_eyre::eyre::{Result, WrapErr, bail, ensure, eyre};
use serde::Deserialize;
use serde_json::{Value, json};
use warpspec_interp::debug::{Model, PathRun, STACK_SIZE, Select};

use crate::cache::Cache;
use crate::check::Inputs;
use crate::replay_settings::ReplaySettings;
use crate::trace_dump::SpecInfo;

#[derive(clap::Args)]
pub struct Args {
    /// Accept one local TCP client instead of reading standard input
    #[arg(long)]
    port: Option<u16>,
}

pub fn main(args: Args) -> ExitCode {
    let worker = thread::Builder::new()
        .stack_size(STACK_SIZE)
        .spawn(move || {
            if let Some(port) = args.port {
                let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, port))?;
                eprintln!(
                    "Debug adapter listening on port {}",
                    listener.local_addr()?.port()
                );
                let (socket, _) = listener.accept()?;
                serve(BufReader::new(&socket), &socket)
            } else {
                serve(io::stdin().lock(), io::stdout().lock())
            }
        });
    match worker.map_err(Into::into).and_then(|h| {
        h.join()
            .unwrap_or_else(|_| Err(eyre!("debug adapter panicked")))
    }) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("warpspec dap: {e:#}");
            ExitCode::FAILURE
        }
    }
}

#[derive(Deserialize)]
struct Request {
    seq: u64,
    #[serde(rename = "type")]
    kind: String,
    command: String,
    #[serde(default)]
    arguments: Value,
}

fn read(input: &mut impl BufRead) -> Result<Option<Request>> {
    let mut length = None;
    loop {
        let mut line = String::new();
        if input.read_line(&mut line)? == 0 {
            ensure!(length.is_none(), "missing DAP body");
            return Ok(None);
        }
        if line.trim().is_empty() {
            break;
        }
        let (key, value) = line
            .split_once(':')
            .ok_or_else(|| eyre!("invalid DAP header"))?;
        if key.eq_ignore_ascii_case("Content-Length") {
            ensure!(length.is_none(), "duplicate Content-Length");
            length = Some(value.trim().parse::<usize>()?);
        }
    }
    let size = length.ok_or_else(|| eyre!("missing Content-Length"))?;
    ensure!(size <= 16 * 1024 * 1024, "DAP request too large");
    let mut bytes = vec![0; size];
    input.read_exact(&mut bytes)?;
    let request: Request = serde_json::from_slice(&bytes)?;
    ensure!(request.kind == "request", "expected DAP request");
    Ok(Some(request))
}

struct Output<W> {
    stream: W,
    seq: u64,
}

impl<W: Write> Output<W> {
    fn send(&mut self, mut msg: Value) -> Result<()> {
        self.seq += 1;
        msg["seq"] = self.seq.into();
        let bytes = serde_json::to_vec(&msg)?;
        write!(self.stream, "Content-Length: {}\r\n\r\n", bytes.len())?;
        self.stream.write_all(&bytes)?;
        self.stream.flush()?;
        Ok(())
    }

    fn event(&mut self, name: &str, body: Value) -> Result<()> {
        self.send(json!({"type":"event","event":name,"body":body}))
    }

    fn reply(&mut self, r: &Request, result: Result<Value>) -> Result<()> {
        let mut msg = json!({"type":"response","request_seq":r.seq,"command":r.command,"success":result.is_ok()});
        match result {
            Ok(body) => msg["body"] = body,
            Err(e) => msg["message"] = format!("{e:#}").into(),
        }
        self.send(msg)
    }
}

#[derive(Deserialize)]
struct Launch {
    #[serde(alias = "program")]
    spec: PathBuf,
    #[serde(alias = "config")]
    cfg: Option<PathBuf>,
    #[serde(alias = "traceFile")]
    trace: Option<PathBuf>,
    #[serde(rename = "generateSpecTE")]
    generate_spec_te: Option<bool>,
    /// Settings that replace the recording's, by name
    #[serde(default)]
    settings: serde_json::Map<String, Value>,
}

struct Session<'p> {
    path: PathRun<'p>,
    spec: PathBuf,
    info: SpecInfo,
    mode: replay::Mode,
    cursor: usize,
}

enum Phase<'a> {
    New,
    Initialized,
    Configuring(Session<'a>),
    Stopped(Session<'a>),
}

fn serve(mut input: impl BufRead, stream: impl Write) -> Result<()> {
    let mut out = Output { stream, seq: 0 };
    let mut phase = Phase::New;
    let mut models;
    while let Some(r) = read(&mut input)? {
        match (phase, r.command.as_str()) {
            (_, "disconnect" | "terminate") => {
                out.reply(&r, Ok(json!({})))?;
                return out.event("terminated", json!({}));
            }
            (Phase::New, "initialize") => {
                out.reply(
                    &r,
                    Ok(json!({
                        "supportsConfigurationDoneRequest": true,
                        "supportsStepBack": true,
                        "supportsTerminateRequest": true,
                        "supportsEvaluateForHovers": true
                    })),
                )?;
                phase = Phase::Initialized;
            }
            (Phase::Initialized, "launch") => {
                models = [None, None];
                phase = Phase::Initialized;
                match Session::launch(&mut models, &r.arguments) {
                    Ok(s) => {
                        phase = Phase::Configuring(s);
                        out.reply(&r, Ok(json!({})))?;
                        out.event("initialized", json!({}))?;
                    }
                    Err(e) => out.reply(&r, Err(e))?,
                }
            }
            (
                current @ (Phase::Configuring(_) | Phase::Stopped(_)),
                "setBreakpoints" | "setExceptionBreakpoints",
            ) => {
                phase = current;
                let count = ["breakpoints", "lines", "filters"]
                    .iter()
                    .find_map(|k| r.arguments[*k].as_array())
                    .map_or(0, Vec::len);
                let unsupported = json!({"verified":false,"message":"Use stepping or trace replay to select a state"});
                out.reply(&r, Ok(json!({"breakpoints":vec![unsupported; count]})))?;
            }
            (Phase::Configuring(s), "configurationDone") => {
                phase = Phase::Stopped(s);
                out.reply(&r, Ok(json!({})))?;
                out.event("stopped", stopped("entry"))?;
            }
            (Phase::Stopped(mut s), _) => {
                match s.handle(&r) {
                    Ok((body, event)) => {
                        out.reply(&r, Ok(body))?;
                        if let Some(reason) = event {
                            out.event("stopped", stopped(reason))?;
                        }
                    }
                    Err(e) => out.reply(&r, Err(e))?,
                }
                phase = Phase::Stopped(s);
            }
            (current, _) => {
                phase = current;
                out.reply(&r, Err(eyre!("unexpected request {}", r.command)))?;
            }
        }
    }
    Ok(())
}

fn interp_error(stop: warpspec_interp::Stop) -> color_eyre::Report {
    eyre!("{}", stop.message())
}

fn stopped(reason: &str) -> Value {
    json!({"reason":reason,"threadId":1,"allThreadsStopped":true})
}

fn variable(name: &str, value: impl ToString) -> Value {
    json!({"name":name,"value":value.to_string(),"variablesReference":0})
}

impl<'p> Session<'p> {
    fn launch(models: &'p mut [Option<Model>; 2], args: &Value) -> Result<Self> {
        let launch: Launch = serde_json::from_value(args.clone())?;
        let recording = launch
            .trace
            .as_deref()
            .map(replay::Recording::read)
            .transpose()?;
        let cfg = launch
            .cfg
            .as_deref()
            .or_else(|| recording.as_ref().and_then(|r| r.cfg.as_deref()));
        let inputs = Inputs::resolve(&launch.spec, cfg).map_err(|s| eyre!(s.message))?;
        let mut settings = recording
            .as_ref()
            .and_then(|r| r.settings.clone())
            .unwrap_or_default();
        settings.extend(launch.settings);
        if let Some(enabled) = launch.generate_spec_te {
            settings.insert("generate_spec_te".into(), enabled.into());
        }
        let settings: ReplaySettings =
            serde_json::from_value(Value::Object(settings)).wrap_err("invalid settings")?;
        let options = settings.options(&inputs.spec);
        let enabled = options.generate_spec_te;
        let spec_dir = inputs
            .spec
            .parent()
            .unwrap_or(std::path::Path::new("."))
            .to_path_buf();
        let search: Vec<_> = settings
            .lib_first
            .iter()
            .cloned()
            .chain(std::iter::once(spec_dir))
            .chain(settings.libs.iter().cloned())
            .collect();
        let start = |slot: &'p mut Option<Model>, enabled| -> Result<Self> {
            let opts = warpspec_interp::Options {
                generate_spec_te: enabled,
                ..options.clone()
            };
            let model =
                slot.insert(Model::open(&inputs.spec, &inputs.cfg, opts).map_err(interp_error)?);
            let mut path = model.start().map_err(interp_error)?;
            let mode = replay::Mode::load(recording.as_ref(), &mut path)?;
            Ok(Self {
                path,
                info: SpecInfo::load_with_search(&inputs.spec, &search),
                spec: inputs.spec.clone(),
                mode,
                cursor: 0,
            })
        };
        // TLC dumps omit startup flags. Only accept an alternative that replays the entire trace
        let [first, alternate] = models;
        match start(first, enabled) {
            Err(original) if recording.is_some() && settings.generate_spec_te.is_none() => {
                start(alternate, !enabled).map_err(|_| original)
            }
            result => result,
        }
    }

    fn advance(&mut self) -> Result<bool> {
        if self.cursor + 1 == self.path.count()
            && (self.mode.is_replay() || !self.path.advance(Select::First).map_err(interp_error)?)
        {
            return Ok(false);
        }
        self.cursor += 1;
        Ok(true)
    }

    fn handle(&mut self, r: &Request) -> Result<(Value, Option<&'static str>)> {
        let args = &r.arguments;
        let (action, call) = self.path.action(self.cursor).expect("selected state");
        let body = match r.command.as_str() {
            "threads" => json!({"threads":[{"id":1,"name":"TLA+ behavior"}]}),
            "stackTrace" => {
                let (path, line, column) = match self.info.source(action) {
                    Some((path, l)) => (path, l.range.begin_line, l.range.begin_col),
                    None => (self.spec.clone(), 1, 1),
                };
                // a client opens the source from its own working directory
                let path = std::path::absolute(&path).unwrap_or(path);
                json!({"stackFrames":[{
                    "id":1, "name":call.unwrap_or(action),
                    "source":{"path":path,"name":path.file_name().and_then(|n|n.to_str())},
                    "line":line, "column":column
                }],"totalFrames":1})
            }
            "scopes" => json!({"scopes":[
                {"name":"State","variablesReference":1,"expensive":false},
                {"name":"Trace","variablesReference":2,"expensive":false}
            ]}),
            "variables" => {
                let vars: Vec<_> = match args["variablesReference"].as_u64() {
                    Some(1) => self
                        .path
                        .variables(self.cursor)
                        .expect("selected state")
                        .map(|(k, v)| variable(k, v))
                        .collect(),
                    Some(2) => {
                        let mut fields = vec![
                            variable("action", call.unwrap_or(action)),
                            variable("step", self.cursor + 1),
                            variable("length", self.path.count()),
                            variable("replay", self.mode.is_replay()),
                        ];
                        if let Some(n) = self.path.loop_target() {
                            fields.push(variable("backTo", n + 1));
                        }
                        fields
                    }
                    _ => bail!("unknown variable reference"),
                };
                json!({"variables":vars})
            }
            "evaluate" => {
                let expr = args["expression"]
                    .as_str()
                    .ok_or_else(|| eyre!("missing expression"))?;
                let scratch = Cache::locate(None)?.scratch("dap")?;
                let value = self
                    .path
                    .evaluate(self.cursor, expr, scratch.path())
                    .map_err(interp_error)?;
                json!({"result":value,"variablesReference":0})
            }
            "stepBack" => {
                self.cursor = self
                    .cursor
                    .checked_sub(1)
                    .ok_or_else(|| eyre!("already at Init"))?;
                return Ok((json!({}), Some("step")));
            }
            // breakpoints never verify, so no earlier state stops the walk back to Init
            "reverseContinue" => {
                ensure!(self.cursor > 0, "already at Init");
                self.cursor = 0;
                return Ok((json!({}), Some("pause")));
            }
            "next" | "stepIn" => {
                ensure!(self.advance()?, "end of behavior");
                return Ok((json!({}), Some("step")));
            }
            "continue" => {
                let end = if self.mode.is_replay() {
                    self.path.count() - 1
                } else {
                    self.cursor + 1000
                };
                let start = self.cursor;
                while self.cursor < end && self.advance().inspect_err(|_| self.cursor = start)? {
                    if !self.mode.is_replay() && self.path.repeated(self.cursor).is_some() {
                        break;
                    }
                }
                return Ok((json!({"allThreadsContinued":true}), Some("pause")));
            }
            _ => bail!("unsupported request {}", r.command),
        };
        Ok((body, None))
    }
}
