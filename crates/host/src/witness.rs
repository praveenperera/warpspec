//! The witness log `--possible-log` writes: what TLC evaluates the cfg's `_POSSIBLE`
//! predicates on, as JSON lines, which the generator counts them over once the check is done
//! (gen/src/possible.rs)
//!
//! TLC evaluates a state predicate on each copy of every initial state and every successor
//! the CONSTRAINT keeps, and an action on each copy of every such step, up to where its search
//! stops. The log gives each state's TLA+ text once, as `{"s": {var: text}}`, numbered from 0
//! in the order the search meets it, each initial state the search starts from as `{"i": n}`
//! (the generator counts Init's copies from Init itself, as the model keeps each once), each
//! run of copies of a kept successor as `{"e": [from, to, copies]}`, and `{"inexact": why}`
//! when the search stopped where it cannot say what TLC had evaluated, or
//! `{"init_violated": why}` when it stopped on a known initial state that fails an invariant
//! or a PROPERTY, and `{"init_unplaced": why}` when it stopped during the initial states
//! without knowing which failing initial state TLC met first

use std::collections::HashMap;
use std::fs::File;
use std::io::{BufWriter, Write};
use std::path::Path;

use color_eyre::eyre::{Result, WrapErr};
use serde_json::{Value, json};

use crate::generated::Spec;

pub struct WitnessLog {
    out: BufWriter<File>,
    /// Each state's number, by its words: a VIEW or SYMMETRY gives states that differ one
    /// fingerprint, while TLC evaluates the predicates on each as it is
    ids: HashMap<Box<[u64]>, u64>,
    /// Set once the log says where TLC stopped is not known, after which it writes nothing
    inexact: bool,
}

impl WitnessLog {
    pub fn create(path: &Path) -> Result<Self> {
        let file = File::create(path).wrap_err_with(|| format!("--possible-log {}", path.display()))?;
        Ok(Self {
            out: BufWriter::with_capacity(1 << 20, file),
            ids: HashMap::new(),
            inexact: false,
        })
    }

    /// The number of state `s`, writing its text the first time
    fn id<P: Spec>(&mut self, s: &P::St) -> Result<u64> {
        if let Some(&n) = self.ids.get(s.as_ref()) {
            return Ok(n);
        }
        let n = self.ids.len() as u64;
        let (_, tla) = crate::trace::vars_json::<P>(s)?;
        self.line(&json!({ "s": tla }))?;
        self.ids.insert(s.as_ref().into(), n);
        Ok(n)
    }

    fn line(&mut self, v: &Value) -> Result<()> {
        serde_json::to_writer(&mut self.out, v)?;
        self.out.write_all(b"\n")?;
        Ok(())
    }

    /// Initial state `s`, which the search starts from
    pub fn init<P: Spec>(&mut self, s: &P::St) -> Result<()> {
        if self.inexact {
            return Ok(());
        }
        let n = self.id::<P>(s)?;
        self.line(&json!({ "i": n }))
    }

    /// `copies` copies of the step from the state `from` (met before) to successor `t`
    pub fn step<P: Spec>(&mut self, from: &P::St, t: &P::St, copies: u32) -> Result<()> {
        if self.inexact || copies == 0 {
            return Ok(());
        }
        let a = *self
            .ids
            .get(from.as_ref())
            .ok_or_else(|| color_eyre::eyre::eyre!("checker error: a step's state is not in the witness log"))?;
        let b = self.id::<P>(t)?;
        self.line(&json!({ "e": [a, b, copies] }))
    }

    /// Says the search stopped at its initial states, one of which fails an invariant
    /// (`why`), where what TLC had evaluated is known only when the order it computed them
    /// in does not matter, which the generator decides from Init
    pub fn init_violated(&mut self, why: &str) -> Result<()> {
        if !self.inexact {
            self.inexact = true;
            self.line(&json!({ "init_violated": why }))?;
        }
        Ok(())
    }

    /// Says the search stopped during its initial states (`why`), with more than one failing
    /// or a pruned one failing, so neither which initial state stopped TLC nor which later
    /// initial states TLC reached is known
    pub fn init_unplaced(&mut self, why: &str) -> Result<()> {
        if !self.inexact {
            self.inexact = true;
            self.line(&json!({ "init_unplaced": why }))?;
        }
        Ok(())
    }

    /// Says what TLC had evaluated when it stopped is not known, and why
    pub fn inexact(&mut self, why: &str) -> Result<()> {
        if !self.inexact {
            self.inexact = true;
            self.line(&json!({ "inexact": why }))?;
        }
        Ok(())
    }

    pub fn finish(mut self) -> Result<()> {
        self.out.flush()?;
        Ok(())
    }
}
