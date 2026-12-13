use std::sync::{Arc, Mutex};
use warpspec_abi::effect_gate::{AfterSearch, EffectEvent, EffectGate, FirstOwner, LiveAuthority};
use warpspec_interp::{EffectObserver, EffectPolicy, StartupWrite};

#[derive(Debug)]
struct Startup(Mutex<(EffectGate, LiveAuthority)>);

impl EffectObserver for Startup {
    fn before_write(&self, _: &std::path::Path) {}
    fn startup_write(&self, _: &std::path::Path) -> StartupWrite {
        StartupWrite::Pending
    }
    fn record(&self, event: EffectEvent, startup: bool) -> Result<(), String> {
        if startup {
            let (gate, auth) = &mut *self.0.lock().unwrap();
            gate.record_startup(auth, event)
                .map_err(|e| e.to_string())?;
        }
        Ok(())
    }
}

pub fn startup() -> EffectPolicy {
    let mut gate = EffectGate::new(AfterSearch::Nothing).unwrap();
    let auth = gate.grant_live(FirstOwner::Tier0).unwrap().authority;
    Some(Arc::new(Startup(Mutex::new((gate, auth)))))
}
