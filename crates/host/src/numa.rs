//! Where the CPU search's memory lives on a machine of several NUMA nodes.
//!
//! The search's big structures, the fingerprint table, the compact set and the frontier, are
//! read at random by every worker on every socket, so no one node suits most readers of a page.
//! Linux's automatic NUMA balancing samples them anyway: it unmaps pages to see which CPUs touch
//! them, takes a fault on each sampled touch, and moves pages between nodes. On a two-socket node
//! that took about half the speed of lookups in the compact set (6.4 million hint faults and a
//! million pages moved in a 55-second probe). Interleaving the pages over every node spreads them
//! evenly, and memory under an explicit policy is memory the balancing leaves alone.
//!
//! `WARPSPEC_NUMA=default` keeps the system's policy.

/// Interleaves the pages this thread, and the threads it starts from now on, allocate over every
/// online NUMA node, when there are several; whether it did
pub(crate) fn interleave() -> bool {
    if std::env::var_os("WARPSPEC_NUMA").is_some_and(|v| v == "default") {
        return false;
    }
    #[cfg(target_os = "linux")]
    {
        let Ok(online) = std::fs::read_to_string("/sys/devices/system/node/online") else { return false };
        let Some(nodes) = parse_nodes(online.trim()) else { return false };
        if nodes.len() < 2 {
            return false;
        }
        let words = (*nodes.iter().max().expect("two nodes") as usize / 64) + 1;
        let mut mask = vec![0 as libc::c_ulong; words];
        for &n in &nodes {
            mask[n as usize / 64] |= 1 << (n % 64);
        }
        const MPOL_INTERLEAVE: libc::c_long = 3;
        // SAFETY: set_mempolicy reads `maxnode - 1` bits of the mask, which holds `words` words
        let r = unsafe { libc::syscall(libc::SYS_set_mempolicy, MPOL_INTERLEAVE, mask.as_ptr(), (words * 64 + 1) as libc::c_ulong) };
        r == 0
    }
    #[cfg(not(target_os = "linux"))]
    false
}

/// The nodes of a list such as `0-1` or `0,2-3`
fn parse_nodes(s: &str) -> Option<Vec<u32>> {
    let mut out = Vec::new();
    for part in s.split(',').filter(|p| !p.is_empty()) {
        match part.split_once('-') {
            Some((a, b)) => {
                let (a, b): (u32, u32) = (a.parse().ok()?, b.parse().ok()?);
                if b < a || b - a > 4096 {
                    return None;
                }
                out.extend(a..=b);
            }
            None => out.push(part.parse().ok()?),
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn node_lists_parse_as_the_kernel_writes_them() {
        assert_eq!(parse_nodes("0"), Some(vec![0]));
        assert_eq!(parse_nodes("0-1"), Some(vec![0, 1]));
        assert_eq!(parse_nodes("0,2-3,5"), Some(vec![0, 2, 3, 5]));
        assert_eq!(parse_nodes(""), Some(vec![]));
        assert_eq!(parse_nodes("1-0"), None);
        assert_eq!(parse_nodes("x"), None);
    }
}
