//! The one part of the interpreter that touches the host it runs on: the process environment,
//! the file system and child processes
//!
//! Evaluation reaches the host only through a [`HostServices`], and only a machine holding a
//! [`crate::Live`] authority has one ([`crate::capability::Authority::host`]), whose
//! [`HostReads`] read it without changing it. A machine with [`crate::NoEffects`] or
//! [`crate::Recorded`] has no reference to either, so no evaluation it runs, lazy IOUtils
//! initialization included, can read the environment, a file or a process: a recorded one reads
//! only the inputs its caller supplied. Writes and processes go through the run owner's
//! [`warpspec_abi::effect_gate::EffectGate`], which grants each permit before the operation
//! runs
//!
//! `cargo xtask check-arch` keeps every other module of the crate free of direct host access

use std::ffi::{OsStr, OsString};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use warpspec_abi::effect_gate::{EffectEvent, ProcessPermit, WorldWritePermit};
use warpspec_tlc_value::file::{FileWas, Identity};

use crate::capability::ProcessGrant;
use crate::java::{EffectObserver, StartupWrite};

warpspec_abi::effect_io!();

pub(crate) use effect_io::WriteMode;

/// Browser runs have no ambient filesystem, process environment, or wall clock.
pub(crate) fn require_host(operation: &str) -> crate::error::R<()> {
    if cfg!(target_arch = "wasm32") {
        Err(crate::error::Fault::unsupported(format!(
            "{operation} is not available on wasm32"
        )))
    } else {
        Ok(())
    }
}

/// Launches one authorized host command and collects its output
pub type CommandRunner = fn(&mut std::process::Command) -> std::io::Result<std::process::Output>;

/// The host a live run reaches, through the owner of its effect gate
#[derive(Debug)]
pub(crate) struct HostServices {
    owner: Arc<dyn EffectObserver>,
    reads: HostReads,
}

/// Reads of the host that change nothing in it, the environment and the file system, which
/// only a live run's [`HostServices`] holds
#[derive(Debug)]
pub(crate) struct HostReads(());

/// What a process the host ran gave back
pub(crate) struct ProcessOutput {
    /// Its exit value as Java's `Process.waitFor` gives it
    pub(crate) exit: i64,
    pub(crate) stdout: Vec<u8>,
    pub(crate) stderr: Vec<u8>,
}

/// One write the run allowed: the host it happens on and where its bytes go, which writing
/// consumes, so a grant writes once
pub(crate) struct GrantedWrite<'w> {
    host: &'w HostServices,
    sink: Sink<'w>,
}

/// Where a granted write's bytes go
enum Sink<'w> {
    /// To disk now, under the gate's permit
    Now(WorldWritePermit<'w>),
    /// Into the slot the check takes them from, to publish with its verdict
    Held(&'w mut Option<HeldBytes>),
}

/// The bytes of a write the check holds until it publishes its verdict
pub(crate) struct HeldBytes {
    pub(crate) path: std::path::PathBuf,
    pub(crate) data: Vec<u8>,
    pub(crate) mode: WriteMode,
    pub(crate) create_parents: bool,
}

impl<'w> GrantedWrite<'w> {
    /// A write whose bytes go into `slot` rather than to disk
    pub(crate) fn held(host: &'w HostServices, slot: &'w mut Option<HeldBytes>) -> Self {
        GrantedWrite {
            host,
            sink: Sink::Held(slot),
        }
    }

    /// The host the write happens on, for what it reads before writing
    pub(crate) fn host(&self) -> &'w HostServices {
        self.host
    }

    /// Writes `data` to `p` as `mode` says
    pub(crate) fn write_bytes(
        self,
        p: &Path,
        data: &[u8],
        mode: WriteMode,
        create_parents: bool,
    ) -> std::io::Result<()> {
        match self.sink {
            Sink::Now(permit) => {
                effect_io::write_with_options(permit, p, data, mode, create_parents)
            }
            Sink::Held(slot) => {
                *slot = Some(HeldBytes {
                    path: p.to_path_buf(),
                    data: data.to_vec(),
                    mode,
                    create_parents,
                });
                Ok(())
            }
        }
    }
}

impl HostServices {
    /// The host `owner`'s gate accounts for
    pub(crate) fn new(owner: Arc<dyn EffectObserver>) -> Self {
        HostServices {
            owner,
            reads: HostReads(()),
        }
    }

    /// What this host reads without changing anything
    pub(crate) fn reads(&self) -> &HostReads {
        &self.reads
    }

    /// Accounts for `event` with the run's gate before it happens
    pub(crate) fn record(&self, event: EffectEvent, startup: bool) -> Result<(), String> {
        self.owner.record(event, startup)
    }

    /// Prints `line` to `output` through the run's gate
    pub(crate) fn print(
        &self,
        startup: bool,
        output: &mut Vec<Vec<String>>,
        line: Vec<String>,
    ) -> Result<(), String> {
        self.owner.print(startup, output, line)
    }

    /// The run's gate owner's permit for the checker to create its own output file `p`
    pub(crate) fn permit_output<'p>(&self, p: &'p Path) -> Result<OutputPermit<'p>, String> {
        self.owner.permit_output(p)?;
        Ok(OutputPermit { path: p })
    }

    /// Whether an earlier run of the same check already performed a startup write to `p`
    pub(crate) fn startup_write(&self, p: &Path) -> StartupWrite {
        self.owner.startup_write(p)
    }

    /// Runs `apply` with the gate's grant to write `p`, which the write itself consumes
    pub(crate) fn write(
        &self,
        p: &Path,
        apply: &mut dyn FnMut(GrantedWrite<'_>),
    ) -> Result<(), String> {
        self.owner.write(p, &mut |permit| {
            apply(GrantedWrite {
                host: self,
                sink: Sink::Now(permit),
            })
        })
    }

    /// Whether this user may not open file `p` to write, which Java fails on
    pub(crate) fn write_denied(&self, p: &Path) -> bool {
        use std::io::ErrorKind;
        if self.reads().is_special(p) {
            return false;
        }
        match self.probe_write(p) {
            Err(e) if e.kind() == ErrorKind::NotFound => {
                warpspec_tlc_value::file::creation_denied(p)
            }
            Err(e) => matches!(
                e.kind(),
                ErrorKind::PermissionDenied | ErrorKind::ReadOnlyFilesystem
            ),
            Ok(()) => false,
        }
    }

    /// Whether `p` may be opened to write, without creating, truncating or keeping it
    pub(crate) fn probe_write(&self, p: &Path) -> std::io::Result<()> {
        effect_io::probe_write(p)
    }

    /// The program Java's launcher runs for `name`: a name with a slash as it is, any other
    /// the first executable file of that name on this process's `PATH`, not the one the
    /// command's environment sets; None where there is none
    pub(crate) fn program(&self, name: &str) -> Option<PathBuf> {
        if name.contains('/') {
            return Some(PathBuf::from(name));
        }
        let path = std::env::var_os("PATH").unwrap_or_default();
        for dir in std::env::split_paths(&path) {
            // an empty entry is the working directory
            let f = if dir.as_os_str().is_empty() {
                PathBuf::from(name)
            } else {
                dir.join(name)
            };
            if std::fs::metadata(&f).is_ok_and(|m| executable(&m)) {
                return Some(f);
            }
        }
        None
    }

    /// Runs `program` with `args` in the working directory, with the environment plus `env`,
    /// holding the gate's process permit for `grant`, calling `granted` once the gate grants
    /// it; `Err` from the gate where it refuses, and the inner `Err` where the program did not
    /// start
    pub(crate) fn run(
        &self,
        grant: ProcessGrant,
        program: &OsStr,
        args: &[OsString],
        env: &[(OsString, Option<OsString>)],
        granted: &mut dyn FnMut(),
    ) -> Result<std::io::Result<ProcessOutput>, String> {
        let mut result = None;
        self.owner
            .process(grant, &mut |permit: ProcessPermit<'_>| {
                granted();
                let data = effect_io::Process {
                    program,
                    args,
                    env,
                    cwd: None,
                };
                result = Some(match self.owner.command_runner() {
                    Some(run) => effect_io::process_with(permit, data, run),
                    None => effect_io::process(permit, data),
                });
            })?;
        let out = result.ok_or_else(|| "missing process permit".to_string())?;
        Ok(out.map(|o| ProcessOutput {
            exit: exit_value(&o.status),
            stdout: o.stdout,
            stderr: o.stderr,
        }))
    }
}

impl HostReads {
    /// TLC.JavaTime divides wall time by 1000 and clears all but the low 31 bits
    #[cfg(not(target_arch = "wasm32"))]
    pub(crate) fn java_time(&self) -> i64 {
        use std::time::{SystemTime, UNIX_EPOCH};
        let seconds = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or_else(|e| -(e.duration().as_secs() as i64), |d| d.as_secs() as i64);
        seconds & i64::from(i32::MAX)
    }

    /// The value of the environment variable `name`, none where it is unset
    pub(crate) fn env_var(&self, name: &str) -> Option<String> {
        std::env::var_os(name).map(|v| v.to_string_lossy().into_owned())
    }

    /// Every environment variable, in the order the process holds them, `Err` where one is
    /// not UTF-8
    pub(crate) fn environment(&self) -> Result<Vec<(String, String)>, String> {
        process_environment()
    }

    /// What file `p` holds on disk now
    pub(crate) fn file_was(&self, p: &Path) -> FileWas {
        if p.is_dir() {
            return FileWas::Dir;
        }
        match std::fs::read(p) {
            Ok(b) => FileWas::Bytes(b),
            // a name under a file is missing too, as Java's `File.exists` finds it
            Err(e)
                if matches!(
                    e.kind(),
                    std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory
                ) =>
            {
                FileWas::Missing
            }
            Err(e) => FileWas::Unreadable(e.to_string()),
        }
    }

    /// The identity of the file `p` names, which no lookup creates
    pub(crate) fn identity(&self, p: &Path) -> Identity {
        Identity::lookup(p)
    }

    /// Whether `p` leads to something other than a file or a directory: a pipe, socket or
    /// device, whose read takes what it gives from every later reader
    pub(crate) fn is_special(&self, p: &Path) -> bool {
        std::fs::metadata(p).is_ok_and(|m| !m.is_file() && !m.is_dir())
    }

    /// Whether `p` is itself a link, which Java's `CREATE_NEW` finds there even when it leads
    /// nowhere
    pub(crate) fn is_link(&self, p: &Path) -> bool {
        p.symlink_metadata()
            .is_ok_and(|m| m.file_type().is_symlink())
    }

    /// Whether `p` is a directory
    pub(crate) fn is_dir(&self, p: &Path) -> bool {
        p.is_dir()
    }

    /// `p` against the working directory
    pub(crate) fn absolute(&self, p: &Path) -> PathBuf {
        std::path::absolute(p).unwrap_or_else(|_| p.to_path_buf())
    }

    /// `p` spelled canonically, links followed
    pub(crate) fn canonicalize(&self, p: &Path) -> std::io::Result<PathBuf> {
        p.canonicalize()
    }

    /// `p` with the part of it that exists spelled canonically, links followed
    pub(crate) fn on_disk(&self, p: &Path) -> PathBuf {
        let mut base = p.to_path_buf();
        let mut rest = Vec::new();
        loop {
            if let Ok(mut c) = base.canonicalize() {
                for r in rest.iter().rev() {
                    c.push(r);
                }
                return c;
            }
            match (base.file_name().map(|f| f.to_os_string()), base.parent()) {
                (Some(f), Some(up)) => {
                    rest.push(f);
                    base = up.to_path_buf();
                }
                _ => return p.to_path_buf(),
            }
        }
    }
}

/// Whether a file Java's launcher finds on `PATH` is one it runs: a file with an execute bit
#[cfg(unix)]
fn executable(m: &std::fs::Metadata) -> bool {
    m.is_file() && std::os::unix::fs::PermissionsExt::mode(&m.permissions()) & 0o111 != 0
}

/// Whether a file Java's launcher finds on `PATH` is one it runs, which elsewhere than Unix
/// the process operators refuse before they look
#[cfg(not(unix))]
fn executable(m: &std::fs::Metadata) -> bool {
    m.is_file()
}

/// The exit value Java's `Process.waitFor` gives
fn exit_value(s: &std::process::ExitStatus) -> i64 {
    if let Some(c) = s.code() {
        return c as i64;
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt as _;
        if let Some(sig) = s.signal() {
            return 128 + sig as i64;
        }
    }
    -1
}

/// Every environment variable of this process, in the order it holds them, `Err` where one is
/// not UTF-8
#[cfg(target_arch = "wasm32")]
pub(crate) fn process_environment() -> Result<Vec<(String, String)>, String> {
    Err("the process environment is not available on wasm32".into())
}

#[cfg(not(target_arch = "wasm32"))]
pub(crate) fn process_environment() -> Result<Vec<(String, String)>, String> {
    std::env::vars_os()
        .map(|(k, v)| {
            let utf8 = |s: OsString| s.into_string().map_err(|_| "non-UTF-8 environment entry");
            Ok((utf8(k)?, utf8(v)?))
        })
        .collect()
}

/// A live gate owner's grant to create one checker output file. Only
/// [`HostServices::permit_output`] makes one, so no dump or simulated trace reaches the host
/// without it
pub(crate) struct OutputPermit<'p> {
    path: &'p Path,
}

impl OutputPermit<'_> {
    /// Creates the file the permit names, consuming the permit
    pub(crate) fn create(self) -> std::io::Result<std::fs::File> {
        std::fs::File::create(self.path)
    }

    /// Creates the file the permit names and the directories above it, then writes `data`
    pub(crate) fn write_creating_parents(self, data: &[u8]) -> std::io::Result<()> {
        if let Some(parent) = self.path.parent()
            && !parent.as_os_str().is_empty()
        {
            std::fs::create_dir_all(parent)?;
        }
        std::fs::write(self.path, data)
    }
}
