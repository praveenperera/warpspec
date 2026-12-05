//! The memory the process holds, which a search reads so that one too large for the memory
//! it may hold stops with [`crate::Stop::Memory`] before an allocation fails and aborts the
//! process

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

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(target_os = "linux")]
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
