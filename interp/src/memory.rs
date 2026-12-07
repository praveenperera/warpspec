//! The memory the process holds, which a check reads so that one too large for the memory
//! it may hold stops with [`crate::Stop::Memory`] before an allocation fails and aborts the
//! process: [`Gate`] admits what the search's tables and the values evaluation builds grow by

use std::cell::RefCell;

use crate::check::MemoryLimit;
use crate::error::{Fault, R};

/// Growth below which [`Gate::admit`] trusts the eighth of each limit it keeps free, rather
/// than read what the process holds
pub(crate) const ADMIT_FROM: u64 = 1 << 20;

/// The one owner of a check's memory admission: what the check may hold, and why it stopped
/// short of it, which every later admission repeats so evaluation that swallows the fault
/// still unwinds and the check reports [`crate::Stop::Memory`]
#[derive(Debug)]
pub(crate) struct Gate {
    limit: MemoryLimit,
    /// What the process held in its resident set as the check started
    resident_base: u64,
    stopped: RefCell<Option<String>>,
}

impl Gate {
    pub fn new(limit: MemoryLimit) -> Self {
        let resident_base = match limit == MemoryLimit::default() {
            true => 0,
            false => held().map_or(0, |h| h.resident),
        };
        Gate {
            limit,
            resident_base,
            stopped: RefCell::new(None),
        }
    }

    /// Why the check stopped short of the memory it may hold, if it did
    pub fn stopped(&self) -> Option<String> {
        self.stopped.borrow().clone()
    }

    /// Admits `growth` more bytes, or stops where the process, holding them too, would come
    /// within an eighth of the memory the check may hold; `held_by` says what holds the
    /// memory, for the message
    pub fn admit(&self, growth: u64, held_by: impl FnOnce() -> String) -> R<()> {
        if let Some(why) = &*self.stopped.borrow() {
            return Err(Fault::Unsupported(why.clone()));
        }
        if self.limit == MemoryLimit::default() {
            return Ok(());
        }
        let Some(held) = held() else {
            return Ok(());
        };
        let near = |used: u64, max: u64| used.saturating_add(growth) > max - max / 8;
        let mib = |b: u64| b >> 20;
        if let Some(max) = self.limit.address_space
            && near(held.address_space, max)
        {
            return Err(self.refuse(format!(
                "the process held {} MiB of address space, near its limit of {} MiB, with {}",
                mib(held.address_space),
                mib(max),
                held_by()
            )));
        }
        let grown = held.resident.saturating_sub(self.resident_base);
        if let Some(max) = self.limit.resident_growth
            && near(grown, max)
        {
            return Err(self.refuse(format!(
                "the search held {} MiB more resident memory than it started with, near the \
                 {} MiB it may add, with {}",
                mib(grown),
                mib(max),
                held_by()
            )));
        }
        Ok(())
    }

    /// Stops the check for `why`, such as an allocation that failed, keeping the first reason
    pub fn refuse(&self, why: String) -> Fault {
        let mut stopped = self.stopped.borrow_mut();
        Fault::Unsupported(stopped.get_or_insert(why).clone())
    }
}

/// Bytes the process holds now
#[derive(Clone, Copy, Debug)]
pub(crate) struct Held {
    /// Its address space, which an address-space limit (`RLIMIT_AS`, `ulimit -v`) caps
    pub address_space: u64,
    /// Its resident set
    pub resident: u64,
}

/// What the process holds now, from `/proc/self/status`
#[cfg(target_os = "linux")]
pub(crate) fn held() -> Option<Held> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let bytes = |key: &str| -> Option<u64> {
        let line = status.lines().find(|l| l.starts_with(key))?;
        let kb: u64 = line[key.len()..].split_whitespace().next()?.parse().ok()?;
        kb.checked_mul(1024)
    };
    Some(Held {
        address_space: bytes("VmSize:")?,
        resident: bytes("VmRSS:")?,
    })
}

/// Unknown on other systems, where a search runs with no memory bound
#[cfg(not(target_os = "linux"))]
pub(crate) fn held() -> Option<Held> {
    None
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;

    #[test]
    fn the_process_reads_what_it_holds() {
        let before = held().expect("/proc/self/status names VmSize and VmRSS");
        assert!(before.resident > 0 && before.address_space >= before.resident);
        // touching 64 MiB grows the resident set by about that much
        let block = vec![1u8; 64 << 20];
        let after = held().expect("still readable");
        assert!(block.iter().all(|&b| b == 1));
        assert!(
            after.resident >= before.resident + (48 << 20),
            "{before:?} -> {after:?}"
        );
    }
}
