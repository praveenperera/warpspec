//! Which generated models a runner has, and how a command names one

use super::*;

/// A computation over one generated model, which a [`Registry`] runs with the model's type
pub trait WithModel {
    type Out;
    fn run<P: Spec>(self) -> Self::Out;
}

pub use warpspec_abi::wire::claim::{Fault as InitGeneration, UnkeyedInit};

/// The generated models a runner compiles in, which [`models!`] lists
pub trait Registry {
    /// The models' names, as `--model` takes them
    const NAMES: &'static [&'static str];
    /// Runs `f` with the model named `name`
    fn with<F: WithModel>(name: &str, f: F) -> Result<F::Out>;
    /// The name here of the model a request installs as `installed`
    /// ([`warpspec_abi::wire::claim::Request::installed_model`])
    fn name_of(installed: &str) -> &str {
        installed
    }
}

/// The error for a `--model` that names none of `names`
pub fn unknown_model(name: &str, names: &[&str]) -> Report {
    eyre!("unknown generated model {name}; have {}", names.join(", "))
}

#[derive(clap::Args, Clone)]
pub struct GenArgs {
    /// Generated model name (model/gen/<name>.rs)
    #[arg(long, required_unless_present_any = ["lib", "installed"], conflicts_with_all = ["lib", "installed"])]
    pub model: Option<String>,
    /// A model library to load instead (`model_abi`): a shared library exporting
    /// `warpspec_model_vtable`, which runs on the CPU only
    #[arg(long, value_name = "PATH", conflicts_with = "installed")]
    pub lib: Option<std::path::PathBuf>,
    /// Run the model the embedding process installed through `model_abi::install` before
    /// calling [`crate::main_from`], such as one a JIT compiled in that process
    #[arg(long, hide = true)]
    pub installed: bool,
    /// Ablation: emit code inlined at every action (`successors_inline`), not the mask loop
    #[arg(long)]
    pub inline: bool,
    /// Run the safety search only, leaving the model's liveness, action and initial-state
    /// PROPERTIES unchecked
    #[arg(long)]
    pub skip_liveness: bool,
    /// How the liveness pass searches the state graph for a fair cycle
    #[arg(long, value_enum, default_value_t)]
    pub liveness_engine: crate::fair::LiveEngine,
    #[command(flatten)]
    pub live_caps: crate::fair::LiveCaps,
    /// Report no deadlock, whatever the cfg's CHECK_DEADLOCK says
    #[arg(long)]
    pub no_deadlock: bool,
    /// Key the visited set on 128-bit fingerprints: the 64-bit fingerprint beside a second,
    /// independent hash, so two states whose 64-bit fingerprints collide stay apart. The CPU
    /// searches only, with the Tarjan liveness pass, and without the compact set (--compact)
    #[arg(long)]
    pub fp128: bool,
    #[command(flatten)]
    pub trace: TraceArgs,
}

/// Where a run's model comes from
#[derive(Clone, Copy)]
pub enum Source<'a> {
    /// A generated model compiled into this runner, by name
    Compiled(&'a str),
    /// A model library loaded through the model ABI
    Library(&'a std::path::Path),
    /// A model the embedding process installed through the model ABI
    Installed,
}

impl GenArgs {
    pub fn source(&self) -> Source<'_> {
        match (&self.model, &self.lib) {
            (_, Some(lib)) => Source::Library(lib),
            (Some(m), None) => Source::Compiled(m),
            (None, None) if self.installed => Source::Installed,
            (None, None) => unreachable!("clap requires --model, --lib or --installed"),
        }
    }

    /// Whether the run reports a state with no successor as a deadlock
    pub fn deadlock<P: Spec>(&self) -> bool {
        P::meta().check_deadlock && !self.no_deadlock
    }
}

/// A driver's result, which a run whose arena left an operation unanswered gives up
pub trait Answer {
    /// The result of a run that met an operation its arena could neither answer nor raise
    /// as TLC's error, `why`
    fn unanswered(self, why: ArenaUnanswered) -> Self;
}

impl<T> Answer for Result<T> {
    fn unanswered(self, why: ArenaUnanswered) -> Self {
        // whatever the run found came after an operation whose failure the compiled code
        // raised as an error TLC may not raise, so none of it is TLC's answer
        match why {
            ArenaUnanswered::Unsettled(why) => Err(Report::new(crate::HostStop::unsettled(format!(
                "the compiled model cannot settle TLC's answer: {why}"
            )))),
            ArenaUnanswered::Internal(why) => Err(eyre!(
                "the compiled model hit an invalid arena handle: {why}"
            )),
        }
    }
}

/// `f`, given up once it ends if the model's arena left an operation unanswered
/// ([`InternHooks::unanswered`])
pub(crate) struct Settled<F>(pub(crate) F);

impl<F: WithModel<Out: Answer>> WithModel for Settled<F> {
    type Out = F::Out;

    fn run<P: Spec>(self) -> F::Out {
        let out = self.0.run::<P>();
        match P::meta().intern.and_then(|intern| (intern.unanswered)()) {
            Some(why) => out.unanswered(why),
            None => out,
        }
    }
}

/// Runs `f` with the model `args` names, installing the model library first when it names
/// one (`model_abi`)
pub fn with_spec<M: Registry, F: WithModel<Out: Answer>>(args: &GenArgs, f: F) -> Result<F::Out> {
    load_library(args)?;
    with_installed::<M, F>(args, f)
}

/// Installs the model library `args` names, when it names one
fn load_library(args: &GenArgs) -> Result<()> {
    match args.source() {
        #[cfg(feature = "dynamic")]
        Source::Library(path) => crate::model_abi::load(path),
        #[cfg(not(feature = "dynamic"))]
        Source::Library(lib) => bail!("this runner was built without the dynamic feature, so it cannot load the model library {}", lib.display()),
        #[cfg(feature = "dynamic")]
        Source::Installed => Ok(()),
        #[cfg(not(feature = "dynamic"))]
        Source::Installed => bail!("this runner was built without the dynamic feature, so no model can be installed in it"),
        Source::Compiled(_) => Ok(()),
    }
}

/// Runs `f` with the model `args` names on 64-bit fingerprints only, without compiling `f` for
/// [`Wide`] (used by drivers like simulation and trace conformance that refuse `--fp128`)
pub fn with_spec_64<M: Registry, F: WithModel<Out: Answer>>(args: &GenArgs, f: F) -> Result<F::Out> {
    if args.fp128 {
        return Err(fp128_refused("this command"));
    }
    with_plain_spec::<M, F>(args, f)
}

/// Runs `f` with the model `args` names as the model itself, whatever `--fp128` says, for a
/// driver that keeps its keys at either width
pub(crate) fn with_plain_spec<M: Registry, F: WithModel<Out: Answer>>(args: &GenArgs, f: F) -> Result<F::Out> {
    load_library(args)?;
    with_plain_installed::<M, F>(args, f)
}

/// [`with_plain_spec`] for a model library already installed
pub(crate) fn with_plain_installed<M: Registry, F: WithModel<Out: Answer>>(args: &GenArgs, f: F) -> Result<F::Out> {
    let f = Settled(f);
    match args.source() {
        Source::Compiled(m) => M::with(m, f),
        #[cfg(feature = "dynamic")]
        Source::Library(_) | Source::Installed => Ok(crate::model_abi::with_dynamic!(P, f.run::<P>())),
        #[cfg(not(feature = "dynamic"))]
        Source::Library(_) | Source::Installed => bail!("this runner was built without the dynamic feature, so it runs no model library"),
    }
}

/// `f` run with the model keyed on 128-bit fingerprints ([`Wide`])
struct Widened<F>(F);

impl<F: WithModel> WithModel for Widened<F> {
    type Out = F::Out;

    fn run<P: Spec>(self) -> F::Out {
        self.0.run::<Wide<P>>()
    }
}

/// Runs `f` with the model `args` names: one `M` compiles in, or the installed model library
/// at its width, keyed on 128-bit fingerprints under `--fp128`
pub(crate) fn with_installed<M: Registry, F: WithModel<Out: Answer>>(args: &GenArgs, f: F) -> Result<F::Out> {
    if !args.fp128 {
        return with_plain_installed::<M, F>(args, f);
    }
    let f = Settled(f);
    match args.source() {
        Source::Compiled(m) => M::with(m, Widened(f)),
        #[cfg(feature = "dynamic")]
        Source::Library(_) | Source::Installed => crate::model_abi::with_wide_dynamic!(P, f.run::<Wide<P>>()),
        #[cfg(not(feature = "dynamic"))]
        Source::Library(_) | Source::Installed => bail!("this runner was built without the dynamic feature, so it runs no model library"),
    }
}
