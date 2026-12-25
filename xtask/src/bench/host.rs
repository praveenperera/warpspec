//! Shared plumbing for runs on the benchmark host: the repository root, typed run names, the
//! idle-box gate, Chicago timestamps and teed child output

use std::ffi::OsString;
use std::fmt;
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, Write};
use std::num::NonZeroU32;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus, Stdio};
use std::str::FromStr;
use std::thread;
use std::time::{Duration, Instant};

use color_eyre::eyre::{Result, WrapErr, eyre};

/// The repository checkout every output path and pinned tool resolves against
#[derive(Debug, Clone)]
pub struct RepoRoot(PathBuf);

impl RepoRoot {
    /// Uses `explicit` when given (made absolute against the working directory), else the
    /// checkout this binary was built from
    pub fn resolve(explicit: Option<PathBuf>) -> Result<Self> {
        let root = match explicit {
            Some(path) if path.is_absolute() => path,
            Some(path) => std::env::current_dir()?.join(path),
            None => Path::new(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .ok_or_else(|| eyre!("xtask has no parent directory"))?
                .to_path_buf(),
        };
        Ok(Self(root))
    }

    /// The root directory itself
    pub fn path(&self) -> &Path {
        &self.0
    }

    /// A path below the root
    pub fn join(&self, relative: impl AsRef<Path>) -> PathBuf {
        self.0.join(relative)
    }
}

/// A child process that exited unsuccessfully; `main` exits with the child's own status
#[derive(Debug)]
pub struct ChildFailed {
    program: String,
    status: ExitStatus,
}

impl ChildFailed {
    /// Wraps the failed `status` of `program`
    pub fn new(program: impl Into<String>, status: ExitStatus) -> Self {
        Self {
            program: program.into(),
            status,
        }
    }

    /// The status a shell would report: the exit code, or 128 plus the killing signal
    pub fn exit_code(&self) -> u8 {
        match (self.status.code(), self.status.signal()) {
            (Some(code), _) => u8::try_from(code & 0xff).unwrap_or(1),
            (None, Some(signal)) => u8::try_from((128 + signal) & 0xff).unwrap_or(1),
            (None, None) => 1,
        }
    }
}

impl fmt::Display for ChildFailed {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} failed: {}", self.program, self.status)
    }
}

impl std::error::Error for ChildFailed {}

/// Turns a child's exit status into `Ok` or a [`ChildFailed`] error
pub fn check_status(program: &str, status: ExitStatus) -> Result<()> {
    if status.success() {
        Ok(())
    } else {
        Err(ChildFailed::new(program, status).into())
    }
}

/// Replaces this process with `cmd`, as the scripts' `exec` did; returns only on failure
pub fn exec(program: &str, mut cmd: Command) -> Result<()> {
    let err = cmd.exec();
    Err(eyre!(err).wrap_err(format!("could not exec {program}")))
}

/// A run's name, used in output file names, so it can't be empty or hold a path separator
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Tag(String);

impl FromStr for Tag {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        if s.is_empty() || s.contains('/') || s == "." || s == ".." {
            return Err(format!(
                "{s:?} is not a run tag: use a non-empty name without '/'"
            ));
        }

        Ok(Self(s.to_owned()))
    }
}

impl fmt::Display for Tag {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl Tag {
    /// The tag as text
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// A worker count for TLC: a positive number or TLC's `auto`
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Workers {
    Count(NonZeroU32),
    Auto,
}

impl FromStr for Workers {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        if s == "auto" {
            return Ok(Self::Auto);
        }

        s.parse()
            .map(Self::Count)
            .map_err(|_| format!("{s:?} is not a worker count: use a positive number or auto"))
    }
}

impl fmt::Display for Workers {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Count(n) => write!(f, "{n}"),
            Self::Auto => f.write_str("auto"),
        }
    }
}

/// `$HOME`, which the scripts' default binary paths hang off
pub fn home() -> Result<PathBuf> {
    std::env::var_os("HOME")
        .filter(|home| !home.is_empty())
        .map(PathBuf::from)
        .ok_or_else(|| eyre!("HOME is not set"))
}

/// Formats `value` rounded to `digits` decimals the way Python prints `round(value, digits)`
pub fn py_round(value: f64, digits: usize) -> String {
    // the exact-decimal formatter rounds half to even on the binary value, as Python's round does
    let rounded: f64 = format!("{value:.digits$}").parse().unwrap_or(value);
    py_float(rounded)
}

/// Formats `value` as Python's `repr(float)` does in the ranges a report prints
pub fn py_float(value: f64) -> String {
    if value.is_finite() && value.fract() == 0.0 && value.abs() < 1e16 {
        format!("{value:.1}")
    } else {
        format!("{value}")
    }
}

/// The current time in US Central, through `date` with a strftime `format`
pub fn chicago_date(format: &str) -> Result<String> {
    let out = Command::new("date")
        .env("TZ", "America/Chicago")
        .arg(format!("+{format}"))
        .output()
        .wrap_err("could not run date")?;
    check_status("date", out.status)?;
    Ok(String::from_utf8_lossy(&out.stdout).trim_end().to_owned())
}

/// The output of `uptime`, trailing newline included
pub fn uptime() -> Result<String> {
    let out = Command::new("uptime")
        .output()
        .wrap_err("could not run uptime")?;
    check_status("uptime", out.status)?;
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// Prints `uptime` to stdout
pub fn print_uptime() -> Result<()> {
    print!("{}", uptime()?);
    Ok(())
}

/// This machine's host name, from `hostname` as the scripts printed it
pub fn hostname() -> Result<String> {
    let out = Command::new("hostname")
        .output()
        .wrap_err("could not run hostname")?;
    check_status("hostname", out.status)?;
    Ok(String::from_utf8_lossy(&out.stdout).trim().to_owned())
}

/// The first three fields of `/proc/loadavg`, kept as printed for logs
#[derive(Debug, Clone, PartialEq)]
pub struct LoadAvg {
    pub one: f64,
    fields: [String; 3],
}

impl LoadAvg {
    /// Reads the current load averages
    pub fn read() -> Result<Self> {
        #[cfg(target_os = "macos")]
        {
            let mut loads = [0.0f64; 3];
            // SAFETY: `loads` holds 3 writable `f64` elements matching the passed count
            let count = unsafe { libc::getloadavg(loads.as_mut_ptr(), 3) };
            color_eyre::eyre::ensure!(count == 3, "getloadavg returned {count}");
            Ok(Self {
                one: loads[0],
                fields: loads.map(|v| format!("{v:.2}")),
            })
        }
        #[cfg(not(target_os = "macos"))]
        {
            let text =
                fs::read_to_string("/proc/loadavg").wrap_err("could not read /proc/loadavg")?;
            text.parse()
        }
    }

    /// The 1-, 5- and 15-minute averages, space-separated
    pub fn three_text(&self) -> String {
        self.fields.join(" ")
    }
}

impl FromStr for LoadAvg {
    type Err = color_eyre::Report;

    fn from_str(s: &str) -> Result<Self> {
        let mut words = s.split(' ').map(str::to_owned);
        let mut next = || {
            words
                .next()
                .ok_or_else(|| eyre!("short /proc/loadavg line {s:?}"))
        };
        let fields = [next()?, next()?, next()?];
        let one = fields[0]
            .parse()
            .wrap_err_with(|| format!("bad load average in {s:?}"))?;
        Ok(Self { one, fields })
    }
}

/// One load reading evaluated against an [`IdleGate`]
#[derive(Debug, Clone, PartialEq)]
pub struct LoadSample {
    pub load: LoadAvg,
    pub max_load: f64,
    pub idle: bool,
}

/// When the shared box counts as idle enough to time a run on it
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct IdleGate {
    /// The 1-minute load must be under this
    pub max_load: f64,
}

impl IdleGate {
    /// The gate every timing script used: a 1-minute load under 2
    pub const LOAD_UNDER_2: Self = Self { max_load: 2.0 };

    /// The post-run gate allowing the benchmark's own `threads` on top of the idle threshold
    pub fn allowing_threads(self, threads: NonZeroU32) -> Self {
        Self {
            max_load: self.max_load + f64::from(threads.get()),
        }
    }

    /// Evaluates a load reading against this gate
    pub fn evaluate(&self, load: LoadAvg) -> LoadSample {
        let idle = load.one < self.max_load;
        LoadSample {
            load,
            max_load: self.max_load,
            idle,
        }
    }

    /// Reads the current load and evaluates it against this gate
    pub fn sample(&self) -> Result<LoadSample> {
        Ok(self.evaluate(LoadAvg::read()?))
    }

    /// Whether the box is idle now
    pub fn is_idle(&self) -> Result<bool> {
        Ok(self.sample()?.idle)
    }

    /// Checks immediately, then sleeps `poll` up to `attempts` times while the box is busy,
    /// returning the final load reading
    pub fn wait_until_idle(&self, attempts: u32, poll: Duration) -> Result<LoadSample> {
        let mut sample = self.sample()?;
        for _ in 0..attempts {
            if sample.idle {
                return Ok(sample);
            }

            thread::sleep(poll);
            sample = self.sample()?;
        }

        Ok(sample)
    }
}

/// Where a run's console lines go
pub trait LineSink {
    /// Takes one line, without its newline
    fn line(&mut self, line: &str);
}

/// Prints every line to stdout
pub struct StdoutSink;

impl LineSink for StdoutSink {
    fn line(&mut self, line: &str) {
        println!("{line}");
    }
}

/// A run log that every console line is also appended to, as `tee -a` did
pub struct RunLog {
    path: PathBuf,
    file: File,
}

impl RunLog {
    /// Creates (truncating) the log at `path` and writes `header` to it
    pub fn create(path: PathBuf, header: &str) -> Result<Self> {
        if let Some(dir) = path.parent() {
            fs::create_dir_all(dir)
                .wrap_err_with(|| format!("could not create {}", dir.display()))?;
        }

        let mut file =
            File::create(&path).wrap_err_with(|| format!("could not create {}", path.display()))?;
        file.write_all(header.as_bytes())?;
        Ok(Self { path, file })
    }

    /// Appends `line` to the log and hands it to `sink`
    pub fn tee(&mut self, line: &str, sink: &mut dyn LineSink) -> Result<()> {
        writeln!(self.file, "{line}")
            .wrap_err_with(|| format!("could not write {}", self.path.display()))?;
        sink.line(line);
        Ok(())
    }
}

/// Runs `cmd` with stderr merged into stdout (`2>&1`), handing each output line to `on_line`
/// as it arrives, and returns the exit status
pub fn run_merged(
    mut cmd: Command,
    mut on_line: impl FnMut(&str) -> Result<()>,
) -> Result<ExitStatus> {
    let (reader, writer) = io::pipe().wrap_err("could not create a pipe")?;
    cmd.stdout(writer.try_clone()?)
        .stderr(writer)
        .stdin(Stdio::inherit());
    let program = cmd.get_program().to_string_lossy().into_owned();
    let mut child = cmd
        .spawn()
        .wrap_err_with(|| format!("could not start {program}"))?;
    // the command holds the pipe's write ends; drop them so the reader sees end of file
    drop(cmd);
    let mut reader = BufReader::new(reader);
    let mut buf = Vec::new();
    loop {
        buf.clear();
        if reader.read_until(b'\n', &mut buf)? == 0 {
            break;
        }

        let line = String::from_utf8_lossy(&buf);
        on_line(line.strip_suffix('\n').unwrap_or(&line))?;
    }

    child
        .wait()
        .wrap_err_with(|| format!("could not wait for {program}"))
}

/// Wall-clock timing printed as `wall_s=<seconds to one decimal>`
pub struct WallClock(Instant);

impl WallClock {
    /// Starts the clock
    pub fn start() -> Self {
        Self(Instant::now())
    }

    /// The `wall_s=` line for the time elapsed so far
    pub fn line(&self) -> String {
        format!("wall_s={}", py_round(self.0.elapsed().as_secs_f64(), 1))
    }
}

/// A flag's value, else the named environment variable's when it is set and non-empty (as
/// `${NAME:-}` read it), parsed into `T`
pub fn flag_or_env<T>(flag: Option<T>, name: &str) -> Result<Option<T>>
where
    T: FromStr,
    T::Err: fmt::Display,
{
    if flag.is_some() {
        return Ok(flag);
    }

    let Some(value) = env_nonempty(name) else {
        return Ok(None);
    };
    let value = value
        .into_string()
        .map_err(|_| eyre!("{name} is not valid UTF-8"))?;
    value
        .parse()
        .map(Some)
        .map_err(|e| eyre!("{name}={value}: {e}"))
}

/// An environment variable that is set and non-empty, as `${NAME:-}` tested it
pub fn env_nonempty(name: &str) -> Option<OsString> {
    std::env::var_os(name).filter(|value| !value.is_empty())
}

/// Whether `path` is an executable file, as bash's `[[ -x ]]` tests it
pub fn is_executable(path: &Path) -> bool {
    use std::os::unix::fs::PermissionsExt;
    fs::metadata(path).is_ok_and(|meta| meta.is_file() && meta.permissions().mode() & 0o111 != 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn python_rounding_and_float_repr() {
        assert_eq!(py_round(5.0, 1), "5.0");
        assert_eq!(py_round(12.34567, 3), "12.346");
        assert_eq!(py_round(12.3, 3), "12.3");
        // the binary value of 2.675 sits below the tie, so Python rounds it down
        assert_eq!(py_round(2.675, 2), "2.67");
        assert_eq!(py_round(0.125, 2), "0.12");
        assert_eq!(format!("{:.0}", 12.5), "12");
    }

    #[test]
    fn loadavg_parses() {
        let load: LoadAvg = "10.63 18.77 20.46 15/2578 1997151\n".parse().unwrap();
        assert_eq!(load.one, 10.63);
        assert_eq!(load.three_text(), "10.63 18.77 20.46");
    }

    #[test]
    fn idle_gate_evaluates_load_and_thread_allowance() {
        let pre = IdleGate::LOAD_UNDER_2;
        let idle = pre.evaluate("1.99 1.50 1.00 1/100 1\n".parse().unwrap());
        assert!(idle.idle);
        assert_eq!(idle.max_load, 2.0);

        let at_limit = pre.evaluate("2.00 1.50 1.00 1/100 1\n".parse().unwrap());
        assert!(!at_limit.idle);

        let post = pre.allowing_threads(NonZeroU32::new(8).unwrap());
        assert_eq!(post.max_load, 10.0);
        assert!(
            post.evaluate("9.50 4.00 2.00 8/100 1\n".parse().unwrap())
                .idle
        );
        assert!(
            !post
                .evaluate("10.00 4.00 2.00 10/100 1\n".parse().unwrap())
                .idle
        );
    }

    #[test]
    fn tags_and_workers_parse() {
        assert!("pc-r3-w24".parse::<Tag>().is_ok());
        assert!("a/b".parse::<Tag>().is_err());
        assert!("".parse::<Tag>().is_err());
        assert_eq!("auto".parse::<Workers>().unwrap(), Workers::Auto);
        assert_eq!("24".parse::<Workers>().unwrap().to_string(), "24");
        assert!("0".parse::<Workers>().is_err());
    }
}
