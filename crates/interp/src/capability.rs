//! What a machine may do outside the evaluation it runs, chosen by type where the run is made:
//! [`NoEffects`] refuses every print, register write and read of the host, [`Recorded`] keeps
//! prints and register writes in a private ledger and reads nothing but the inputs it was
//! given, and [`Live`] performs effects through the run's host, whose
//! [`warpspec_abi::effect_gate::EffectGate`] grants each before it happens
//!
//! A machine holds its authority for its whole life, so no evaluation can widen it. Only a
//! [`Live`] authority holds a reference to the host ([`crate::host::HostServices`]): a machine
//! made with [`NoEffects`] or [`Recorded`] cannot name it, so it reads no environment variable,
//! file or process whatever it evaluates. A [`Live`] exists only inside the run that owns the
//! host, which lends it for that run's lifetime: nothing outside the crate can make one
//!
//! ```compile_fail,E0451
//! // a live authority cannot be made from nothing
//! let live = warpspec_interp::Live { host: todo!() };
//! ```
//!
//! ```compile_fail,E0599
//! // nor copied to a second machine
//! fn two<'run>(live: warpspec_interp::Live<'run>) -> (warpspec_interp::Live<'run>, warpspec_interp::Live<'run>) {
//!     (live.clone(), live)
//! }
//! ```

use std::cell::{OnceCell, RefCell, RefMut};
use std::path::Path;
use std::sync::{Arc, Mutex};

use warpspec_abi::effect_gate::{
    AfterSearch, EffectEvent, EffectGate, LedgerIssuer, Observation, SpeculativeEffect,
    SpeculativeRun,
};
use warpspec_abi::{DeniedEffect, ProbeLedger, SpeculativeLedger};
use warpspec_sema::startup::EffectGrant;

use crate::host::{HostReads, HostServices, OutputPermit};
use crate::java::EffectObserver;

/// When a spec's file write happens, which decides where it goes: startup's effects happen
/// once per check, so its writes reach disk at once, while every later write the check holds
/// until it publishes its verdict, so a check that stops writes none of them
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum WriteGrant {
    /// The constant definitions, constant checks and ASSUMEs
    Startup,
    /// A write the check holds, made by `HeldBy`
    Held(HeldBy),
}

/// When a spec's process runs: once at startup, or in a POSTCONDITION once nothing the check
/// holds is left for it to miss, so it sees the files TLC's would
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProcessGrant {
    /// The constant definitions, constant checks and ASSUMEs
    Startup,
    /// A POSTCONDITION of a check that found nothing, with no write held and no dump staged
    Finalizer,
}

/// What made a write the check holds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum HeldBy {
    /// The ordered search, whose writes TLC repeats when it rebuilds a trace, so only a
    /// passing check may publish them
    Search,
    /// An ALIAS in one of TLC's passes over a counterexample, or a POSTCONDITION, which TLC
    /// evaluates once each, in the order the check made them
    Finalizer,
    /// A counterexample file the command line asked for, a POSTCONDITION of TLC's own, which
    /// is published whole or not at all
    TraceDump,
}

/// A machine's authority over effects, as one of the [`Capability`] types grants it
pub(crate) enum Authority<'run> {
    /// Every effect fails the evaluation that reaches it, and lands in its denials
    NoEffects(Denials),
    /// Prints and register writes stay in a private ledger; reads see only `inputs`
    Recorded {
        ledger: RefCell<SpeculativeLedger>,
        inputs: CapturedInputs,
    },
    /// The run's host performs each effect once its gate accounts for it
    Live {
        host: &'run HostServices,
        environment: OnceCell<Arc<EnvironmentValues>>,
    },
}

/// Where an effect-free machine reports what it refused
#[derive(Clone)]
pub(crate) enum Denials {
    /// No caller can adopt this machine's result, so a refusal only fails the evaluation
    Unrecorded,
    /// A probe, whose candidate the first refusal disqualifies
    Probe(Probe),
}

impl Denials {
    fn skip(&self, effect: DeniedEffect) {
        match self {
            Self::Unrecorded => {}
            Self::Probe(probe) => probe.skip(effect),
        }
    }

    fn deny<T>(&self, effect: DeniedEffect) -> Option<T> {
        self.skip(effect);
        None
    }

    /// The authority of a parallel search worker, which reaches no host
    pub(crate) fn worker_authority(self) -> Authority<'static> {
        Authority::NoEffects(self)
    }
}

/// Where a run's IOUtils reads the environment: the live host's, or the one a recorded run's
/// caller supplied
#[derive(Clone, Copy)]
pub(crate) enum Environment<'a> {
    Host(&'a HostReads, &'a OnceCell<Arc<EnvironmentValues>>),
    /// `Err` with why where the caller captured an environment IOUtils cannot read
    Captured(Result<&'a [(String, String)], &'a str>),
}

impl<'a> Environment<'a> {
    // checking for permission must not read the environment before the host grants the read
    fn values(self) -> Result<&'a [(String, String)], &'a str> {
        match self {
            Self::Host(reads, cache) => cache
                .get_or_init(|| Arc::new(reads.environment()))
                .as_deref()
                .map_err(String::as_str),
            Self::Captured(values) => values,
        }
    }

    /// The value of the variable `name`, none where it is unset, `Err` with why where the
    /// environment is one IOUtils cannot read
    pub(crate) fn var(self, name: &str) -> Result<Option<String>, String> {
        match (self, self.values()) {
            // a non-UTF-8 entry prevents a full capture, but not an individual lookup
            (Self::Host(reads, _), Err(_)) => Ok(reads.env_var(name)),
            (Self::Captured(_), Err(why)) => Err(why.to_owned()),
            (_, Ok(vars)) => Ok(vars
                .iter()
                .find_map(|(k, v)| (k == name).then(|| v.clone()))),
        }
    }

    /// Every variable, in the order the process held them, `Err` with why where one is not
    /// UTF-8
    pub(crate) fn all(self) -> Result<Vec<(String, String)>, String> {
        self.values().map(<[_]>::to_vec).map_err(str::to_string)
    }
}

impl<'run> Authority<'run> {
    /// The most a compiled continuation may request from this machine
    pub(crate) fn runtime_grant(&self) -> EffectGrant {
        match self {
            Self::NoEffects(_) => EffectGrant::Denied,
            Self::Recorded { .. } | Self::Live { .. } => EffectGrant::Runtime,
        }
    }

    /// Where a parallel search worker this machine starts reports what it refuses: a worker
    /// reaches no host, and a probe's worker disqualifies the probe's own candidate
    pub(crate) fn worker_denials(&self) -> Denials {
        match self {
            Self::NoEffects(denials) => denials.clone(),
            Self::Recorded { .. } | Self::Live { .. } => Denials::Unrecorded,
        }
    }

    /// Inputs already held by this run, without making a new observation
    pub(crate) fn captured_inputs(&self) -> CapturedInputs {
        match self {
            Self::NoEffects(_) => CapturedInputs::default(),
            Self::Recorded { inputs, .. } => inputs.clone(),
            Self::Live { environment, .. } => CapturedInputs {
                environment: environment.get().cloned(),
            },
        }
    }

    /// The host this authority reaches, none where it grants no access to the host
    pub(crate) fn host(&self) -> Option<&'run HostServices> {
        match self {
            Authority::Live { host, .. } => Some(host),
            Authority::NoEffects(probe) => probe.deny(DeniedEffect::HostChange),
            Authority::Recorded { .. } => None,
        }
    }

    /// What this authority reads of the host, none where it grants no access to the host
    pub(crate) fn reads(&self) -> Option<&'run HostReads> {
        match self {
            Authority::Live { host, .. } => Some(host.reads()),
            Authority::NoEffects(probe) => {
                probe.deny(DeniedEffect::Observation(Observation::World))
            }
            Authority::Recorded { .. } => None,
        }
    }

    /// The environment this authority reads, none where it may read none: the host's for a
    /// live run, the supplied one for a recorded run whose caller supplied one
    pub(crate) fn environment(&self) -> Option<Environment<'_>> {
        match self {
            Authority::Live {
                host, environment, ..
            } => Some(Environment::Host(host.reads(), environment)),
            Authority::Recorded { inputs, .. } => inputs.environment().map(Environment::Captured),
            Authority::NoEffects(probe) => {
                probe.deny(DeniedEffect::Observation(Observation::World))
            }
        }
    }

    /// Whether this authority lets the run touch the host
    pub(crate) fn is_live(&self) -> bool {
        matches!(self, Authority::Live { .. })
    }

    /// Accounts for `event` before it happens, `Err` with why where this authority refuses it
    pub(crate) fn record(&self, event: EffectEvent, startup: bool) -> Result<(), String> {
        match self {
            Authority::NoEffects(probe) => {
                probe.skip(event.into());
                Err(format!(
                    "{} in an evaluation that may have no effects",
                    event_name(event)
                ))
            }
            // an environment read keeps the label a live run gives it, though its value came
            // from the captured inputs
            Authority::Recorded { ledger, .. } => match recording(ledger, startup).record(event) {
                SpeculativeEffect::PrivateRegisterWrite | SpeculativeEffect::Observed(_) => Ok(()),
                SpeculativeEffect::Skipped(_) | SpeculativeEffect::Withheld(_) => {
                    Err("an external effect needs its own permit".into())
                }
            },
            Authority::Live { host, .. } => host.record(event, startup),
        }
    }

    /// The permit to create the checker's own output file `path` (a `-dump` or a simulated
    /// trace), which only a live run's gate owner grants: an effect-free run writes nothing,
    /// and a recorded one creates no host file
    pub(crate) fn output_file<'p>(&self, path: &'p Path) -> Result<OutputPermit<'p>, String>
    where
        'run: 'p,
    {
        match self {
            Authority::NoEffects(probe) => {
                probe.skip(DeniedEffect::HostChange);
                Err(format!(
                    "creating {} in a run that may have no effects",
                    path.display()
                ))
            }
            Authority::Recorded { .. } => Err(format!(
                "creating {} in a recorded run, which creates no host file",
                path.display()
            )),
            Authority::Live { host, .. } => {
                crate::host::require_host("creating a checker output file")
                    .map_err(|f| f.to_string())?;
                host.permit_output(path)
            }
        }
    }

    /// Prints `line` to `output` as this authority allows, `Err` with why where it refuses
    pub(crate) fn print(
        &self,
        startup: bool,
        output: &mut Vec<Vec<String>>,
        line: Vec<String>,
    ) -> Result<(), String> {
        match self {
            Authority::NoEffects(probe) => {
                probe.skip(DeniedEffect::Print);
                Err("a print in an evaluation that may have no effects".into())
            }
            Authority::Recorded { ledger, .. } => {
                recording(ledger, startup).buffer_print(output, line);
                Ok(())
            }
            Authority::Live { host, .. } => host.print(startup, output, line),
        }
    }
}

/// Keep all search events out of the startup record, including the first one
fn recording(ledger: &RefCell<SpeculativeLedger>, startup: bool) -> RefMut<'_, SpeculativeLedger> {
    let mut ledger = ledger.borrow_mut();
    if !startup {
        ledger.begin_search();
    }
    ledger
}

fn event_name(event: EffectEvent) -> &'static str {
    match event {
        EffectEvent::RegisterWrite => "a TLCSet",
        EffectEvent::External(_) => "a print or a world effect",
        EffectEvent::Observe(_) => "a read of the world outside the spec",
    }
}

/// The inputs a [`Recorded`] run reads in place of the host: exactly what its caller supplied,
/// and nothing a read of the real host would fill in
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CapturedInputs {
    environment: Option<Arc<EnvironmentValues>>,
}

type EnvironmentValues = Result<Vec<(String, String)>, String>;

impl CapturedInputs {
    /// The environment variables `vars`, in the order the process held them, which IOUtils
    /// reads as the run's environment
    pub fn with_environment(vars: Vec<(String, String)>) -> Self {
        CapturedInputs {
            environment: Some(Arc::new(Ok(vars))),
        }
    }

    /// This process's environment as it is now, read once through the host, for a recorded
    /// run that must see what a live run of the same check saw
    pub fn process_environment() -> Self {
        CapturedInputs {
            environment: Some(Arc::new(crate::host::process_environment())),
        }
    }

    /// The captured environment, `Err` with why where the process held one IOUtils cannot
    /// read, none where the caller supplied none
    fn environment(&self) -> Option<Result<&[(String, String)], &str>> {
        self.environment
            .as_ref()
            .map(|e| e.as_deref().map_err(String::as_str))
    }
}

mod sealed {
    /// Keeps the set of capabilities closed: each grants exactly one [`super::Authority`]
    pub trait Grant<'run> {
        fn authority(self) -> Granted<'run>;
    }

    /// An authority as a capability grants it, which nothing outside the crate can open
    pub struct Granted<'run>(pub(crate) super::Authority<'run>);

    /// Keeps the set of run grants closed: each makes exactly one [`super::RunHost`]
    pub trait Host {
        fn host(self) -> Hosted;
    }

    /// A run's host as a grant makes it, which nothing outside the crate can open
    pub struct Hosted(pub(crate) super::RunHost);
}

/// What a whole run may do outside its evaluation, chosen once when it starts: [`NoEffects`],
/// [`Recorded`] or [`LiveEffects`]. The run lends its one machine the matching [`Capability`]
pub trait RunGrant: sealed::Host {}

/// Effects run through `owner`, the gate owner that grants each before it happens
#[derive(Clone)]
pub struct LiveEffects {
    owner: Arc<dyn EffectObserver>,
}

impl LiveEffects {
    /// A run whose effects `owner` grants
    pub fn new(owner: Arc<dyn EffectObserver>) -> Self {
        LiveEffects { owner }
    }
}

impl sealed::Host for NoEffects {
    fn host(self) -> sealed::Hosted {
        sealed::Hosted(RunHost::NoEffects(Denials::Unrecorded))
    }
}

impl sealed::Host for Recorded {
    fn host(self) -> sealed::Hosted {
        sealed::Hosted(RunHost::Recorded(self))
    }
}

impl sealed::Host for LiveEffects {
    fn host(self) -> sealed::Hosted {
        sealed::Hosted(RunHost::Live(HostServices::new(self.owner)))
    }
}

impl RunGrant for NoEffects {}
impl RunGrant for Recorded {}
impl RunGrant for LiveEffects {}

/// The host a run starts with under `grant`
pub(crate) fn host_of(grant: impl RunGrant) -> RunHost {
    sealed::Host::host(grant).0
}

/// A grant of what a machine may do outside its evaluation: [`NoEffects`], [`Recorded`] or
/// [`Live`]
pub trait Capability<'run>: sealed::Grant<'run> {}

/// No effect at all: a print, a TLCSet, a read of the host, a file write or a process fails
/// the evaluation that reaches it
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct NoEffects;

/// Only the probe driver retains the other end of this stream across the interpreter thread
/// and its parallel workers, so the ledger's gate and speculative run are the caller's
#[derive(Clone)]
pub(crate) struct Probe(Arc<Mutex<ProbeLedger>>);

impl Probe {
    pub(crate) fn new(ledger: ProbeLedger) -> Self {
        Self(Arc::new(Mutex::new(ledger)))
    }

    fn skip(&self, effect: DeniedEffect) {
        self.0.lock().expect("probe ledger").deny(effect);
    }

    pub(crate) fn into_ledger(self) -> ProbeLedger {
        Arc::into_inner(self.0)
            .expect("probe thread joined")
            .into_inner()
            .expect("probe ledger")
    }
}

impl sealed::Host for Probe {
    fn host(self) -> sealed::Hosted {
        sealed::Hosted(RunHost::NoEffects(Denials::Probe(self)))
    }
}

impl RunGrant for Probe {}

/// Prints and register writes are kept privately, for the caller to adopt or drop; reads see
/// only the [`CapturedInputs`] the caller supplied, and a file write or a process is refused.
/// One private gate issues every ledger the run's machines keep
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recorded {
    inputs: CapturedInputs,
    issuer: LedgerIssuer,
}

impl Default for Recorded {
    fn default() -> Self {
        Recorded::with_inputs(CapturedInputs::default())
    }
}

impl Recorded {
    /// A recorded run that reads `inputs` in place of the host, under a gate of its own
    pub fn with_inputs(inputs: CapturedInputs) -> Self {
        let gate = EffectGate::new(AfterSearch::Nothing).expect("a private gate needs no owner");
        Recorded {
            inputs,
            issuer: gate.issuer(),
        }
    }
}

/// Effects run through the host of the run that lends this, whose gate grants each permit. It
/// is neither made outside the crate nor copied: one run lends one machine its host
#[derive(Debug)]
pub struct Live<'run> {
    host: &'run HostServices,
}

impl<'run> Live<'run> {
    /// The authority over `host` for one machine of the run that owns it
    pub(crate) fn lend(host: &'run HostServices) -> Self {
        Live { host }
    }
}

impl<'run> sealed::Grant<'run> for NoEffects {
    fn authority(self) -> sealed::Granted<'run> {
        sealed::Granted(Authority::NoEffects(Denials::Unrecorded))
    }
}

impl<'run> sealed::Grant<'run> for Recorded {
    fn authority(self) -> sealed::Granted<'run> {
        sealed::Granted(Authority::Recorded {
            ledger: RefCell::new(self.issuer.speculative_ledger(SpeculativeRun::Tier0)),
            inputs: self.inputs,
        })
    }
}

impl<'run> sealed::Grant<'run> for Live<'run> {
    fn authority(self) -> sealed::Granted<'run> {
        sealed::Granted(Authority::Live {
            host: self.host,
            environment: OnceCell::new(),
        })
    }
}

impl<'run> Capability<'run> for NoEffects {}
impl<'run> Capability<'run> for Recorded {}
impl<'run> Capability<'run> for Live<'run> {}

/// The host a run owns, made once from its [`RunGrant`]: the caller's gate owner, which the
/// run lends its machine as [`Live`], or the inputs a recorded run reads in its place
pub(crate) enum RunHost {
    NoEffects(Denials),
    Live(HostServices),
    Recorded(Recorded),
}

impl RunHost {
    /// The authority this run's one machine holds
    pub(crate) fn authority(&self) -> Authority<'_> {
        match self {
            RunHost::NoEffects(denials) => Authority::NoEffects(denials.clone()),
            RunHost::Live(host) => grant(Live::lend(host)),
            RunHost::Recorded(recorded) => grant(recorded.clone()),
        }
    }
}

/// The authority `cap` grants
pub(crate) fn grant<'run>(cap: impl Capability<'run>) -> Authority<'run> {
    sealed::Grant::authority(cap).0
}

#[cfg(test)]
mod tests {
    use warpspec_abi::effect_gate::{EffectEvent, Observation};

    use super::{CapturedInputs, NoEffects, Recorded, grant};

    /// An effect-free machine refuses every effect and reads nothing; a recorded one keeps
    /// prints privately, reads only the environment it was given, and reaches no host
    #[test]
    fn capabilities_bound_what_a_machine_may_do() {
        let none = grant(NoEffects);
        let mut out = Vec::new();
        assert!(none.print(false, &mut out, vec!["x".into()]).is_err());
        assert!(
            none.record(EffectEvent::Observe(Observation::World), false)
                .is_err()
        );
        assert!(none.record(EffectEvent::RegisterWrite, false).is_err());
        assert!(out.is_empty());
        assert!(none.host().is_none());
        assert!(none.reads().is_none());
        assert!(none.environment().is_none());

        let recorded = grant(Recorded::with_inputs(CapturedInputs::with_environment(
            vec![("K".into(), "v".into())],
        )));
        recorded
            .print(false, &mut out, vec!["x".into()])
            .expect("a recorded print");
        assert_eq!(out, vec![vec!["x".to_string()]]);
        assert!(recorded.host().is_none());
        assert!(recorded.reads().is_none());
        assert!(!recorded.is_live());
        let env = recorded.environment().expect("the supplied environment");
        assert_eq!(env.all(), Ok(vec![("K".to_string(), "v".to_string())]));
        assert_eq!(env.var("K"), Ok(Some("v".to_string())));
        assert_eq!(env.var("PATH"), Ok(None));
        assert!(grant(Recorded::default()).environment().is_none());
    }
}
