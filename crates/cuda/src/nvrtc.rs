//! NVRTC, CUDA's runtime compiler, loaded from its shared library when first needed, so
//! warpspec links nothing of CUDA and runs where no toolkit is installed until a `--gpu`
//! check compiles a model
//!
//! Only the stable C entry points are used (create, compile, log, PTX, CUBIN), which every
//! NVRTC since CUDA 11 exports under the same names; the library's file name carries its
//! major version, so the loader tries the versions it knows from newest
//!
//! [`candidates`] lists where to look, in a fixed order: `WARPSPEC_NVRTC` alone when set;
//! else the toolkit `CUDA_HOME` or `CUDA_PATH` names, the default toolkit install and the
//! loader's own search, the copies `warpspec check --install-nvrtc` put in its cache, and last the
//! NVIDIA packages of a Python or conda environment. NVRTC opens a second library, its
//! builtins (`libnvrtc-builtins.so.MAJOR.MINOR`, `nvrtc-builtins64_MAJORMINOR.dll`), by name
//! when it first compiles; outside the loader's path that open fails, so [`Nvrtc::load_from`]
//! loads the builtins beside the library it picked first, which the open then finds loaded
//!
//! What one compile yields depends on the architecture option. Measured with NVRTC 12.8 and
//! 13.2: `--gpu-architecture=compute_XX` (virtual) yields PTX only, `nvrtcGetCUBINSize`
//! reporting 0; `--gpu-architecture=sm_XX` (real) yields both the CUBIN and the PTX it was
//! assembled from, from the same `nvrtcCompileProgram`. Older NVRTCs are not known to return
//! PTX for a real architecture, so [`Compiled`] keeps both optional and holds at least one

use std::ffi::{CStr, CString, OsString, c_char, c_int, c_void};
use std::fmt;
use std::path::{Path, PathBuf};

use libloading::{Library, Symbol};

type Program = *mut c_void;
type Status = c_int;

/// Why NVRTC could not compile a program, or could not be used at all
#[derive(Debug)]
pub enum NvrtcError {
    /// No NVRTC library loaded
    Missing {
        /// Each library that exists or the loader searched for, and why it failed
        tried: Vec<String>,
        /// The directories looked in that held none of NVRTC's file names
        searched: Vec<PathBuf>,
    },
    /// The library `WARPSPEC_NVRTC` names is not a usable NVRTC
    Override { path: PathBuf, why: String },
    /// The library lacks an entry point
    Symbol(String),
    /// An NVRTC call failed outside compilation
    Call { call: &'static str, status: String },
    /// The program did not compile; NVRTC's log says why
    Compile { log: String },
    /// The program compiled but NVRTC returned neither PTX nor CUBIN
    NoOutput,
}

impl fmt::Display for NvrtcError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Missing { tried, searched } => {
                f.write_str(
                    "could not load NVRTC, CUDA's runtime compiler, which --gpu needs to compile \
                     the model",
                )?;
                if !searched.is_empty() {
                    let dirs: Vec<String> =
                        searched.iter().map(|d| d.display().to_string()).collect();
                    write!(f, "; none in {}", dirs.join(", "))?;
                }
                if !tried.is_empty() {
                    write!(f, "; tried:\n  {}", tried.join("\n  "))?;
                }
                Ok(())
            }
            Self::Override { path, why } => write!(
                f,
                "WARPSPEC_NVRTC={} does not load as NVRTC, CUDA's runtime compiler: {why}",
                path.display()
            ),
            Self::Symbol(s) => write!(f, "the NVRTC library has no {s}"),
            Self::Call { call, status } => write!(f, "{call}: {status}"),
            Self::Compile { log } => write!(f, "NVRTC could not compile the model:\n{log}"),
            Self::NoOutput => write!(
                f,
                "NVRTC compiled the model but returned neither PTX nor CUBIN"
            ),
        }
    }
}

impl std::error::Error for NvrtcError {}

/// Where a candidate NVRTC library came from; [`candidates`] lists them in this order
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    /// `WARPSPEC_NVRTC`, the only candidate when set
    Override,
    /// The toolkit `CUDA_HOME` or `CUDA_PATH` names
    Toolkit,
    /// The default toolkit install, `/usr/local/cuda`
    System,
    /// The loader's own search, by file name alone
    Loader,
    /// A copy `warpspec check --install-nvrtc` downloaded into warpspec's cache
    Managed,
    /// A Python or conda environment's NVIDIA package
    Python,
}

impl Source {
    /// The name reports use, such as `toolkit`
    pub fn name(self) -> &'static str {
        match self {
            Self::Override => "override",
            Self::Toolkit => "toolkit",
            Self::System => "system",
            Self::Loader => "loader",
            Self::Managed => "managed",
            Self::Python => "python",
        }
    }
}

/// A library discovery tries, and where it came from
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Candidate {
    pub path: PathBuf,
    pub source: Source,
}

/// The NVRTC discovery picked, and whether it compiles for the GPU asked for
#[derive(Debug)]
pub struct Loaded {
    pub nvrtc: Nvrtc,
    /// Whether it compiles for the compute capability asked for; always true when none was.
    /// False only when no candidate does, for the first that loaded
    pub fits: bool,
}

/// The first of `candidates` that loads with its builtins and compiles for compute
/// capability `capability` (such as 120 for sm_120), else the first that loads at all, with
/// `fits` false. A candidate at a path that does not exist is noted once per directory, and
/// skipped without loading, except an override, whose failure is [`NvrtcError::Override`]
pub fn load_first(
    candidates: impl IntoIterator<Item = Candidate>,
    capability: Option<u32>,
) -> Result<Loaded, NvrtcError> {
    let mut tried = Vec::new();
    let mut searched: Vec<PathBuf> = Vec::new();
    let mut unfit = None;
    for Candidate { path, source } in candidates {
        if source != Source::Override
            && let Some(dir) = path.parent().filter(|d| !d.as_os_str().is_empty())
            && !path.exists()
        {
            if !searched.iter().any(|d| d == dir) {
                searched.push(dir.to_path_buf());
            }
            continue;
        }
        let nvrtc = match Nvrtc::open(&path, source) {
            Ok(n) => n,
            Err(why) if source == Source::Override => {
                return Err(NvrtcError::Override { path, why });
            }
            Err(why) => {
                tried.push(format!("{} ({}): {why}", path.display(), source.name()));
                continue;
            }
        };
        let archs = nvrtc.supported_archs().ok();
        match unsupported(capability, archs.as_deref()) {
            Some(c) => {
                tried.push(format!(
                    "{} ({}): NVRTC {}.{} does not compile for sm_{c}",
                    path.display(),
                    source.name(),
                    nvrtc.version.0,
                    nvrtc.version.1
                ));
                unfit.get_or_insert(nvrtc);
            }
            None => return Ok(Loaded { nvrtc, fits: true }),
        }
    }
    match unfit {
        Some(nvrtc) => Ok(Loaded { nvrtc, fits: false }),
        None => Err(NvrtcError::Missing { tried, searched }),
    }
}

/// The capability asked for, if an NVRTC that compiles for `archs` lacks it. One that cannot list
/// its targets leaves the check to the compile
fn unsupported(capability: Option<u32>, archs: Option<&[u32]>) -> Option<u32> {
    capability.filter(|c| archs.is_some_and(|archs| !archs.contains(c)))
}

/// A loaded NVRTC
pub struct Nvrtc {
    // dropped before the builtins it may call into
    lib: Library,
    _builtins: Library,
    /// The library's file, for reports and the cache key
    pub path: String,
    /// Where discovery found it
    pub source: Source,
    /// The builtins library loaded beside it: its file, or its name when the loader found it
    pub builtins: String,
    /// NVRTC's own version, major and minor
    pub version: (i32, i32),
}

impl fmt::Debug for Nvrtc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Nvrtc")
            .field("path", &self.path)
            .field("source", &self.source)
            .field("builtins", &self.builtins)
            .field("version", &self.version)
            .finish()
    }
}

/// A compiled program: the PTX, the CUBIN or both, never neither
pub struct Compiled {
    /// The PTX, for any architecture with NVRTC 12.8 and newer
    pub ptx: Option<String>,
    /// The CUBIN, an ELF image, when the options name a real architecture (`sm_XX`)
    pub cubin: Option<Vec<u8>>,
    /// NVRTC's warnings, empty when there were none
    pub log: String,
}

/// NVRTC's file names, newest major version first
pub const NAMES: &[&str] = if cfg!(windows) {
    &[
        "nvrtc64_130_0.dll",
        "nvrtc64_120_0.dll",
        "nvrtc64_112_0.dll",
    ]
} else {
    &[
        "libnvrtc.so.13",
        "libnvrtc.so.12",
        "libnvrtc.so.11.2",
        "libnvrtc.so",
    ]
};

/// The file name of the builtins library NVRTC `major.minor` opens when it compiles
pub fn builtins_name(major: i32, minor: i32) -> String {
    if cfg!(windows) {
        format!("nvrtc-builtins64_{major}{minor}.dll")
    } else {
        format!("libnvrtc-builtins.so.{major}.{minor}")
    }
}

/// The libraries to try, in the order the module describes, with `managed` the directories
/// warpspec installed NVRTC into, in the order to prefer them. Each probe is a fixed path,
/// or one directory listing for an environment's Python versions, so discovery never walks
/// the file system
pub fn candidates(managed: &[PathBuf]) -> Vec<Candidate> {
    candidates_in(&|v| std::env::var_os(v), managed)
}

fn candidates_in(env: &dyn Fn(&str) -> Option<OsString>, managed: &[PathBuf]) -> Vec<Candidate> {
    let var = |v: &str| env(v).filter(|p| !p.is_empty()).map(PathBuf::from);
    if let Some(p) = var("WARPSPEC_NVRTC") {
        return vec![Candidate {
            path: p,
            source: Source::Override,
        }];
    }
    let mut out = Vec::new();
    let mut add = |dirs: &[PathBuf], source| {
        for d in dirs {
            out.extend(NAMES.iter().map(|n| Candidate {
                path: d.join(n),
                source,
            }));
        }
    };
    // the toolkit the user picked comes first whatever its version, since a newer NVRTC
    // elsewhere may have dropped the GPU's architecture
    for v in ["CUDA_HOME", "CUDA_PATH"] {
        if let Some(home) = var(v) {
            add(&toolkit_dirs(&home), Source::Toolkit);
        }
    }
    if !cfg!(windows) {
        add(&toolkit_dirs(Path::new("/usr/local/cuda")), Source::System);
    }
    add(&[PathBuf::new()], Source::Loader);
    add(managed, Source::Managed);
    add(&python_dirs(&var), Source::Python);
    out
}

/// Where a CUDA toolkit at `home` keeps NVRTC
fn toolkit_dirs(home: &Path) -> Vec<PathBuf> {
    if cfg!(windows) {
        // CUDA 13 keeps its DLLs in bin\x64, earlier toolkits in bin
        vec![home.join("bin").join("x64"), home.join("bin")]
    } else {
        vec![
            home.join("lib64"),
            home.join("targets/x86_64-linux/lib"),
            home.join("targets/sbsa-linux/lib"),
        ]
    }
}

/// The directories NVIDIA's Python packages keep NVRTC in, for the active virtual
/// environment, the active conda environment and the user's own site-packages, in that
/// order. Each NVIDIA wheel puts it at a fixed place under site-packages (CUDA 13's at
/// `nvidia/cu13`, CUDA 12's at `nvidia/cuda_nvrtc`), and conda's package in the
/// environment's library directory
fn python_dirs(var: &dyn Fn(&str) -> Option<PathBuf>) -> Vec<PathBuf> {
    let wheels = |site: PathBuf| -> [PathBuf; 2] {
        if cfg!(windows) {
            [
                site.join("nvidia").join("cu13").join("bin").join("x86_64"),
                site.join("nvidia").join("cuda_nvrtc").join("bin"),
            ]
        } else {
            [
                site.join("nvidia/cu13/lib"),
                site.join("nvidia/cuda_nvrtc/lib"),
            ]
        }
    };
    // each Python's site-packages under `lib`, newest Python first
    let sites = |lib: PathBuf, prefix: &str| -> Vec<PathBuf> {
        python_versions(&lib, prefix)
            .into_iter()
            .map(|v| lib.join(v).join("site-packages"))
            .collect()
    };
    let mut out = Vec::new();
    if let Some(venv) = var("VIRTUAL_ENV") {
        if cfg!(windows) {
            out.extend(wheels(venv.join("Lib").join("site-packages")));
        } else {
            for site in sites(venv.join("lib"), "python3.") {
                out.extend(wheels(site));
            }
        }
    }
    if let Some(conda) = var("CONDA_PREFIX") {
        if cfg!(windows) {
            out.push(conda.join("Library").join("bin"));
            out.extend(wheels(conda.join("Lib").join("site-packages")));
        } else {
            out.push(conda.join("lib"));
            for site in sites(conda.join("lib"), "python3.") {
                out.extend(wheels(site));
            }
        }
    }
    if cfg!(windows) {
        if let Some(appdata) = var("APPDATA") {
            for site in sites(appdata.join("Python"), "Python3") {
                out.extend(wheels(site));
            }
        }
    } else if let Some(home) = var("HOME") {
        for site in sites(home.join(".local/lib"), "python3.") {
            out.extend(wheels(site));
        }
    }
    out
}

/// The names in `dir` of Python 3 installs, `prefix` and the minor version such as
/// `python3.12` (or `Python312` on Windows), newest first; one listing of one directory
fn python_versions(dir: &Path, prefix: &str) -> Vec<String> {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return Vec::new();
    };
    let mut found: Vec<(u32, String)> = entries
        .filter_map(|e| e.ok()?.file_name().into_string().ok())
        .filter_map(|name| {
            let rest = name.strip_prefix(prefix)?;
            let digits = rest
                .find(|c: char| !c.is_ascii_digit())
                .unwrap_or(rest.len());
            Some((rest[..digits].parse().ok()?, name))
        })
        .collect();
    found.sort_by(|a, b| b.cmp(a));
    found.into_iter().map(|(_, name)| name).collect()
}

macro_rules! sym {
    ($lib:expr, $name:literal, $t:ty) => {{
        // SAFETY: the type is the entry point's C signature from nvrtc.h
        let s: Symbol<$t> = unsafe { $lib.get(concat!($name, "\0").as_bytes()) }
            .map_err(|_| NvrtcError::Symbol($name.to_string()))?;
        s
    }};
}

type CreateFn = unsafe extern "C" fn(
    *mut Program,
    *const c_char,
    *const c_char,
    c_int,
    *const *const c_char,
    *const *const c_char,
) -> Status;
type CompileFn = unsafe extern "C" fn(Program, c_int, *const *const c_char) -> Status;
type SizeFn = unsafe extern "C" fn(Program, *mut usize) -> Status;
type BytesFn = unsafe extern "C" fn(Program, *mut c_char) -> Status;
type DestroyFn = unsafe extern "C" fn(*mut Program) -> Status;
type ErrorFn = unsafe extern "C" fn(Status) -> *const c_char;
type VersionFn = unsafe extern "C" fn(*mut c_int, *mut c_int) -> Status;
type CountFn = unsafe extern "C" fn(*mut c_int) -> Status;
type ArchsFn = unsafe extern "C" fn(*mut c_int) -> Status;

impl Nvrtc {
    /// Load an installed NVRTC and its builtins for the selected device, respecting
    /// an explicit library override even when it cannot serve that architecture
    pub fn for_device(device: &crate::driver::Device) -> Result<Self, NvrtcError> {
        let (major, minor) = device.compute_capability();
        let cap = u32::try_from(major * 10 + minor).map_err(|_| NvrtcError::Call {
            call: "cuDeviceGetAttribute",
            status: "invalid compute capability".into(),
        })?;
        let loaded = Self::load_for(&[], Some(cap))?;
        if !loaded.fits {
            let (major, minor) = loaded.nvrtc.version;
            return Err(NvrtcError::Call {
                call: "nvrtcGetSupportedArchs",
                status: format!("NVRTC {major}.{minor} does not compile for sm_{cap}"),
            });
        }
        Ok(loaded.nvrtc)
    }

    /// The first NVRTC library that loads, looking nowhere warpspec installed one
    pub fn load() -> Result<Self, NvrtcError> {
        Self::load_from(&[])
    }

    /// The first of [`candidates`] that loads with its builtins, with `managed` the
    /// directories warpspec installed NVRTC into, in the order to prefer them
    pub fn load_from(managed: &[PathBuf]) -> Result<Self, NvrtcError> {
        load_first(candidates(managed), None).map(|l| l.nvrtc)
    }

    /// As [`Nvrtc::load_from`], passing over each NVRTC that does not compile for compute
    /// capability `capability` while a later one does
    pub fn load_for(managed: &[PathBuf], capability: Option<u32>) -> Result<Loaded, NvrtcError> {
        load_first(candidates(managed), capability)
    }

    /// The NVRTC at `path`, a file or a name for the loader to find, with the builtins of its
    /// version: those beside it, else, for a name, the loader's; or why it is not usable
    pub fn open(path: &Path, source: Source) -> Result<Self, String> {
        // SAFETY: loading NVRTC runs only its own initializers
        let lib = unsafe { Library::new(path) }.map_err(|e| e.to_string())?;
        let version = (|| {
            let (mut major, mut minor) = (0, 0);
            let version = sym!(lib, "nvrtcVersion", VersionFn);
            // SAFETY: two valid out pointers
            match unsafe { version(&mut major, &mut minor) } {
                0 => Ok((major, minor)),
                s => Err(NvrtcError::Call {
                    call: "nvrtcVersion",
                    status: format!("status {s}"),
                }),
            }
        })()
        .map_err(|e| format!("not an NVRTC: {e}"))?;
        let name = builtins_name(version.0, version.1);
        // the copy beside the library is the one built with it
        let beside = path
            .parent()
            .filter(|d| !d.as_os_str().is_empty())
            .map(|d| d.join(&name))
            .filter(|p| p.is_file());
        let builtins = beside.unwrap_or_else(|| PathBuf::from(&name));
        // SAFETY: the builtins library runs only its own initializers
        let b = unsafe { Library::new(&builtins) }.map_err(|e| {
            format!(
                "NVRTC {}.{} loaded, but not its builtins {name}, which are neither beside it nor on the loader's path: {e}",
                version.0, version.1
            )
        })?;
        Ok(Self {
            lib,
            _builtins: b,
            path: path.display().to_string(),
            source,
            builtins: builtins.display().to_string(),
            version,
        })
    }

    /// The architectures this NVRTC compiles for, as compute capabilities such as 120 for
    /// sm_120, in increasing order. Each CUDA release drops the oldest, so a toolkit newer than
    /// the GPU may not support it
    pub fn supported_archs(&self) -> Result<Vec<u32>, NvrtcError> {
        let count = sym!(self.lib, "nvrtcGetNumSupportedArchs", CountFn);
        let archs = sym!(self.lib, "nvrtcGetSupportedArchs", ArchsFn);
        let mut n: c_int = 0;
        // SAFETY: a valid out pointer
        self.check("nvrtcGetNumSupportedArchs", unsafe { count(&mut n) })?;
        let mut out = vec![0 as c_int; usize::try_from(n).unwrap_or(0)];
        if !out.is_empty() {
            // SAFETY: out holds the n entries NVRTC reported
            self.check("nvrtcGetSupportedArchs", unsafe { archs(out.as_mut_ptr()) })?;
        }
        let mut out: Vec<u32> = out
            .into_iter()
            .filter_map(|a| u32::try_from(a).ok())
            .collect();
        out.sort_unstable();
        Ok(out)
    }

    fn status(&self, s: Status) -> String {
        let Ok(text) = (|| -> Result<String, NvrtcError> {
            let f = sym!(self.lib, "nvrtcGetErrorString", ErrorFn);
            // SAFETY: NVRTC returns a static string for any status
            let p = unsafe { f(s) };
            Ok(if p.is_null() {
                format!("status {s}")
            } else {
                // SAFETY: a NUL-terminated static string
                unsafe { CStr::from_ptr(p) }.to_string_lossy().into_owned()
            })
        })() else {
            return format!("status {s}");
        };
        text
    }

    fn check(&self, call: &'static str, s: Status) -> Result<(), NvrtcError> {
        if s == 0 {
            Ok(())
        } else {
            Err(NvrtcError::Call {
                call,
                status: self.status(s),
            })
        }
    }

    /// Compiles the CUDA C++ program `src` (named `name` in diagnostics) with `options`;
    /// a real architecture (`--gpu-architecture=sm_XX`) also yields the CUBIN
    pub fn compile(
        &self,
        src: &str,
        name: &str,
        options: &[String],
    ) -> Result<Compiled, NvrtcError> {
        let create = sym!(self.lib, "nvrtcCreateProgram", CreateFn);
        let compile = sym!(self.lib, "nvrtcCompileProgram", CompileFn);
        let log_size = sym!(self.lib, "nvrtcGetProgramLogSize", SizeFn);
        let log_bytes = sym!(self.lib, "nvrtcGetProgramLog", BytesFn);
        let ptx_size = sym!(self.lib, "nvrtcGetPTXSize", SizeFn);
        let ptx_bytes = sym!(self.lib, "nvrtcGetPTX", BytesFn);
        let destroy = sym!(self.lib, "nvrtcDestroyProgram", DestroyFn);
        // resolved here rather than at load, so an NVRTC without CUBIN output still yields PTX
        let cubin_fns = (|| -> Result<_, NvrtcError> {
            Ok((
                sym!(self.lib, "nvrtcGetCUBINSize", SizeFn),
                sym!(self.lib, "nvrtcGetCUBIN", BytesFn),
            ))
        })()
        .ok();

        let nul = |s: &str| {
            CString::new(s).map_err(|_| NvrtcError::Call {
                call: "nvrtcCreateProgram",
                status: "a NUL byte in the source or an option".into(),
            })
        };
        let (src, name) = (nul(src)?, nul(name)?);
        let opts = options
            .iter()
            .map(|o| nul(o))
            .collect::<Result<Vec<_>, _>>()?;
        let ptrs: Vec<*const c_char> = opts.iter().map(|o| o.as_ptr()).collect();

        let mut prog: Program = std::ptr::null_mut();
        // SAFETY: valid NUL-terminated strings, no headers
        self.check("nvrtcCreateProgram", unsafe {
            create(
                &mut prog,
                src.as_ptr(),
                name.as_ptr(),
                0,
                std::ptr::null(),
                std::ptr::null(),
            )
        })?;
        // the whole output buffer, or None when NVRTC has none of this kind
        let read = |size: &Symbol<SizeFn>,
                    bytes: &Symbol<BytesFn>,
                    call|
         -> Result<Option<Vec<u8>>, NvrtcError> {
            let mut n = 0usize;
            // SAFETY: prog is live; n is a valid out pointer
            self.check(call, unsafe { size(prog, &mut n) })?;
            if n == 0 {
                return Ok(None);
            }
            let mut buf = vec![0u8; n];
            // SAFETY: buf holds the n bytes NVRTC reported
            self.check(call, unsafe { bytes(prog, buf.as_mut_ptr().cast()) })?;
            Ok(Some(buf))
        };
        // NVRTC's text outputs end in a NUL its sizes count
        let text = |buf: Vec<u8>| {
            let end = buf.iter().position(|&b| b == 0).unwrap_or(buf.len());
            String::from_utf8_lossy(&buf[..end]).into_owned()
        };
        // SAFETY: prog is live; ptrs holds ptrs.len() option strings
        let status = unsafe { compile(prog, ptrs.len() as c_int, ptrs.as_ptr()) };
        let log = read(&log_size, &log_bytes, "nvrtcGetProgramLog")
            .map(|l| l.map(text).unwrap_or_default());
        let result = if status == 0 {
            // a PTX or CUBIN getter failing means that kind is absent, not that compiling failed
            let ptx = read(&ptx_size, &ptx_bytes, "nvrtcGetPTX")
                .ok()
                .flatten()
                .map(text);
            let cubin = cubin_fns
                .as_ref()
                .and_then(|(size, bytes)| read(size, bytes, "nvrtcGetCUBIN").ok().flatten());
            if ptx.is_none() && cubin.is_none() {
                Err(NvrtcError::NoOutput)
            } else {
                Ok(Compiled {
                    ptx,
                    cubin,
                    log: log.unwrap_or_default().trim().to_string(),
                })
            }
        } else {
            Err(NvrtcError::Compile {
                log: log.unwrap_or_else(|e| e.to_string()),
            })
        };
        // SAFETY: prog came from nvrtcCreateProgram and is destroyed once
        unsafe { destroy(&mut prog) };
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The source of each candidate in order, with runs of one source collapsed
    fn sources(c: &[Candidate]) -> Vec<Source> {
        let mut out: Vec<Source> = Vec::new();
        for x in c {
            if out.last() != Some(&x.source) {
                out.push(x.source);
            }
        }
        out
    }

    #[test]
    fn the_chosen_toolkit_comes_before_newer_installs() {
        let env = |v: &str| (v == "CUDA_HOME").then(|| OsString::from("/opt/cuda-12"));
        let c = candidates_in(&env, &[]);
        let at = |p: &str| c.iter().position(|x| x.path == Path::new(p));
        if cfg!(windows) {
            assert_eq!(
                c[0].path,
                Path::new("/opt/cuda-12/bin/x64/nvrtc64_130_0.dll")
            );
        } else {
            let chosen = at("/opt/cuda-12/lib64/libnvrtc.so.12").unwrap();
            let newer = at("/usr/local/cuda/lib64/libnvrtc.so.13").unwrap();
            assert!(chosen < newer, "{c:?}");
            assert_eq!(c[0].path, Path::new("/opt/cuda-12/lib64/libnvrtc.so.13"));
        }
        assert_eq!(c[0].source, Source::Toolkit);

        // an override is the only candidate, whatever else is set
        let only = candidates_in(
            &|v| match v {
                "WARPSPEC_NVRTC" => Some(OsString::from("/x/nvrtc.so")),
                _ => Some(OsString::from("/elsewhere")),
            },
            &[PathBuf::from("/cache/nvrtc/12.9.86/lib")],
        );
        assert_eq!(
            only,
            vec![Candidate {
                path: PathBuf::from("/x/nvrtc.so"),
                source: Source::Override
            }]
        );
    }

    #[test]
    fn a_library_without_the_gpus_target_does_not_fit() {
        let archs = Some(&[75, 80, 90][..]);
        assert_eq!(unsupported(Some(120), archs), Some(120));
        assert_eq!(unsupported(Some(90), archs), None);
        assert_eq!(unsupported(Some(120), None), None);
        assert_eq!(unsupported(None, archs), None);
    }

    /// Every source in its place: the toolkit CUDA_HOME names, the default install, the
    /// loader, warpspec's own installs in the order given, then the Python environments
    /// (virtual, conda, the user's), CUDA 13's wheel layout before CUDA 12's and the newest
    /// Python first
    #[test]
    fn sources_come_in_priority_order() {
        let root = std::env::temp_dir().join(format!("ws-nvrtc-order-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let (venv, conda, home) = (root.join("venv"), root.join("conda"), root.join("home"));
        let pythons: &[(&Path, &str)] = if cfg!(windows) {
            &[(&venv, ""), (&conda, ""), (&home, "Python")]
        } else {
            &[(&venv, "lib"), (&conda, "lib"), (&home, ".local/lib")]
        };
        let names: &[&str] = if cfg!(windows) {
            &["Python39", "Python313", "Python312t", "Other"]
        } else {
            &["python3.9", "python3.13", "python3.12t", "python2.7"]
        };
        for (base, lib) in pythons {
            for n in names {
                std::fs::create_dir_all(base.join(lib).join(n)).unwrap();
            }
        }
        let env = |v: &str| {
            let p = match v {
                "CUDA_HOME" => root.join("toolkit"),
                "VIRTUAL_ENV" => venv.clone(),
                "CONDA_PREFIX" => conda.clone(),
                "HOME" | "APPDATA" => home.clone(),
                _ => return None,
            };
            Some(p.into_os_string())
        };
        let managed = [
            root.join("cache/13.5.37/lib"),
            root.join("cache/12.9.86/lib"),
        ];
        let c = candidates_in(&env, &managed);
        let mut want = vec![Source::Toolkit];
        if !cfg!(windows) {
            want.push(Source::System);
        }
        want.extend([Source::Loader, Source::Managed, Source::Python]);
        assert_eq!(sources(&c), want);

        let dirs: Vec<PathBuf> = {
            let mut d: Vec<PathBuf> = Vec::new();
            for x in &c {
                let p = x.path.parent().unwrap().to_path_buf();
                if d.last() != Some(&p) {
                    d.push(p);
                }
            }
            d
        };
        let at = |p: &Path| {
            dirs.iter()
                .position(|d| d == p)
                .unwrap_or_else(|| panic!("{} not among {dirs:#?}", p.display()))
        };
        assert!(at(&managed[0]) < at(&managed[1]));
        if cfg!(windows) {
            let site = venv.join("Lib").join("site-packages").join("nvidia");
            assert!(
                at(&site.join("cu13").join("bin").join("x86_64"))
                    < at(&site.join("cuda_nvrtc").join("bin"))
            );
            assert!(
                at(&site.join("cuda_nvrtc").join("bin")) < at(&conda.join("Library").join("bin"))
            );
            let user = |v: &str| {
                home.join("Python")
                    .join(v)
                    .join("site-packages/nvidia/cu13/bin/x86_64")
            };
            assert!(at(&user("Python313")) < at(&user("Python312t")));
            assert!(at(&user("Python312t")) < at(&user("Python39")));
        } else {
            let site = |base: &Path, v: &str| base.join(v).join("site-packages/nvidia");
            let venv13 = site(&venv.join("lib"), "python3.13");
            assert_eq!(
                at(&venv13.join("cu13/lib")) + 1,
                at(&venv13.join("cuda_nvrtc/lib"))
            );
            assert!(
                at(&venv13.join("cu13/lib"))
                    < at(&site(&venv.join("lib"), "python3.12t").join("cu13/lib"))
            );
            assert!(
                at(&site(&venv.join("lib"), "python3.12t").join("cu13/lib"))
                    < at(&site(&venv.join("lib"), "python3.9").join("cu13/lib"))
            );
            assert!(
                at(&site(&venv.join("lib"), "python3.9").join("cuda_nvrtc/lib"))
                    < at(&conda.join("lib"))
            );
            assert!(
                at(&conda.join("lib"))
                    < at(&site(&conda.join("lib"), "python3.13").join("cu13/lib"))
            );
            let user = site(&home.join(".local/lib"), "python3.13").join("cu13/lib");
            assert!(at(&site(&conda.join("lib"), "python3.9").join("cuda_nvrtc/lib")) < at(&user));
            assert!(!dirs.iter().any(|d| d.to_string_lossy().contains("python2")));
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn builtins_are_named_for_the_library_s_version() {
        if cfg!(windows) {
            assert_eq!(builtins_name(12, 9), "nvrtc-builtins64_129.dll");
            assert_eq!(builtins_name(13, 5), "nvrtc-builtins64_135.dll");
        } else {
            assert_eq!(builtins_name(12, 9), "libnvrtc-builtins.so.12.9");
            assert_eq!(builtins_name(13, 5), "libnvrtc-builtins.so.13.5");
        }
    }
}
