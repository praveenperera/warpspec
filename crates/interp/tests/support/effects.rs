#![allow(dead_code)]
use std::sync::{Arc, Mutex};
use warpspec_abi::effect_gate::{
    AfterSearch, EffectEvent, EffectGate, FirstOwner, LiveStartup, ProcessPermit, StartupHandle,
    WorldWritePermit,
};
use warpspec_interp::{EffectObserver, LiveEffects, ProcessGrant, StartupWrite};

#[derive(Debug)]
struct Startup {
    state: Mutex<(EffectGate, LiveStartup)>,
    policy: Policy,
}

#[derive(Debug, PartialEq)]
enum Policy {
    All,
    DenyOutput,
    ReadOnly,
}

impl EffectObserver for Startup {
    fn write(
        &self,
        _: &std::path::Path,
        apply: &mut dyn FnMut(WorldWritePermit<'_>),
    ) -> Result<(), String> {
        if self.policy == Policy::ReadOnly {
            return Err("file writes denied".into());
        }
        let (gate, start) = &mut *self.state.lock().unwrap();
        apply(gate.authorize_write(start).unwrap());
        Ok(())
    }
    fn process(
        &self,
        _: ProcessGrant,
        launch: &mut dyn FnMut(ProcessPermit<'_>),
    ) -> Result<(), String> {
        if self.policy == Policy::ReadOnly {
            return Err("processes denied".into());
        }
        let (gate, start) = &mut *self.state.lock().unwrap();
        launch(gate.authorize_process(start).unwrap());
        Ok(())
    }
    fn print(
        &self,
        _: bool,
        output: &mut Vec<Vec<String>>,
        line: Vec<String>,
    ) -> Result<(), String> {
        let (gate, start) = &mut *self.state.lock().unwrap();
        gate.authorize_print(start).unwrap().buffer(output, line);
        Ok(())
    }
    fn startup_write(&self, _: &std::path::Path) -> StartupWrite {
        StartupWrite::Pending
    }
    fn permit_output(&self, path: &std::path::Path) -> Result<(), String> {
        match self.policy {
            Policy::All => Ok(()),
            Policy::DenyOutput | Policy::ReadOnly => {
                Err(format!("the owner denies {}", path.display()))
            }
        }
    }
    fn record(&self, event: EffectEvent, startup: bool) -> Result<(), String> {
        if startup {
            let (gate, auth) = &mut *self.state.lock().unwrap();
            match event {
                EffectEvent::RegisterWrite => auth.register_write(gate),
                EffectEvent::Observe(o) => auth.observe(gate, o),
                EffectEvent::External(_) => panic!("external effect without a permit"),
            }
            .map_err(|e| e.to_string())?;
        }
        Ok(())
    }
}

/// A live owner of startup that grants every effect
pub fn startup() -> LiveEffects {
    owner(Policy::All)
}

/// A live owner of startup that grants every effect but the checker's own output files
pub fn startup_denying_output() -> LiveEffects {
    owner(Policy::DenyOutput)
}

/// Live host reads and buffered prints without process launches or file writes
pub fn read_only() -> LiveEffects {
    owner(Policy::ReadOnly)
}

fn owner(policy: Policy) -> LiveEffects {
    let mut gate = EffectGate::new(AfterSearch::Nothing).unwrap();
    let auth = gate.grant_live(FirstOwner::Tier0).unwrap().authority;
    let StartupHandle::Perform(auth) = gate.begin_startup(auth).unwrap() else {
        unreachable!()
    };
    LiveEffects::new(Arc::new(Startup {
        state: Mutex::new((gate, auth)),
        policy,
    }))
}
