//! The physical memory the system has available, which sizes the liveness graph's budget and
//! the spill tier's default `--spill-ram` on every backend

/// Headroom measured once at search admission. Zero is a measured limit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemorySnapshot {
    Available(u64),
    Unknown,
}

impl MemorySnapshot {
    pub fn capture() -> Self {
        available().map_or(Self::Unknown, Self::Available)
    }

    pub fn half(self) -> Option<u64> {
        match self {
            Self::Available(bytes) => Some(bytes / 2),
            Self::Unknown => None,
        }
    }
}

/// The memory a search was asked to keep to, before anything reads how much there is
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum Memory {
    /// A share of the memory available when the search starts
    #[default]
    Automatic,
    /// This many bytes, going on in files of the run's own choosing past them
    AutoRam(u64),
    /// The user's directory, and the bytes to keep before going on there, half of the memory
    /// available when the search starts when None
    Spill { dir: std::path::PathBuf, ram: Option<u64> },
}

/// Bytes of physical memory available now on Linux: `MemAvailable` from `/proc/meminfo`, or
/// less when the process's cgroup leaves it less, as a container's memory limit does
#[cfg(all(target_os = "linux", not(miri)))]
pub fn available() -> Option<u64> {
    let mem = std::fs::read_to_string("/proc/meminfo").ok().and_then(|info| {
        let line = info.lines().find(|l| l.starts_with("MemAvailable:"))?;
        let kb: u64 = line.split_whitespace().nth(1)?.parse().ok()?;
        kb.checked_mul(1024)
    });
    let read = |p: &str| std::fs::read_to_string(p).ok();
    let group = read("/proc/self/cgroup").zip(read("/proc/self/mountinfo")).and_then(|(g, m)| cgroup::headroom(&g, &m, read));
    match (mem, group) {
        (Some(m), Some(g)) => Some(m.min(g)),
        (m, g) => m.or(g),
    }
}

/// The memory a Linux cgroup leaves a process, read from cgroupfs: `/proc/meminfo` reports the
/// machine's memory, so inside a container with a memory limit it promises memory the
/// limit's OOM kill comes before
#[cfg(any(all(target_os = "linux", not(miri)), test))]
mod cgroup {
    /// A limit at or past this is no limit: cgroup v1 writes "unlimited" as about 2^63
    const UNLIMITED: u64 = 1 << 62;

    /// The least headroom, limit less usage, of the memory cgroups `cgroup` (the text of
    /// `/proc/self/cgroup`) names and their ancestors, found through the mounts `mountinfo`
    /// (the text of `/proc/self/mountinfo`) lists and read with `read`; None when none of them
    /// sets a limit. Usage leaves out the inactive page cache, which the kernel reclaims
    /// before it kills anything, as container runtimes count it
    pub(super) fn headroom(cgroup: &str, mountinfo: &str, read: impl Fn(&str) -> Option<String>) -> Option<u64> {
        let mounts: Vec<Mount> = mountinfo.lines().filter_map(Mount::parse).collect();
        let mut least: Option<u64> = None;
        for line in cgroup.lines() {
            let mut f = line.splitn(3, ':');
            let (Some(_), Some(controllers), Some(path)) = (f.next(), f.next(), f.next()) else {
                continue;
            };
            let (v, files) = if controllers.is_empty() {
                (Version::V2, ["memory.max", "memory.current", "inactive_file"])
            } else if controllers.split(',').any(|c| c == "memory") {
                (Version::V1, ["memory.limit_in_bytes", "memory.usage_in_bytes", "total_inactive_file"])
            } else {
                continue;
            };
            let Some((m, below)) = mounts.iter().filter(|m| m.version == v).find_map(|m| Some((m, m.below(path)?))) else {
                continue;
            };

            // the group and each group above it up to the mount's root, as any of their limits
            // holds; a group above the root is not there to read, and the root stands for it
            let mut dir = below.to_string();
            loop {
                let base = format!("{}{dir}", m.point);
                if let Some(h) = read(&format!("{base}/{}", files[0])).and_then(|l| limit(&l)).map(|l| {
                    let usage = read(&format!("{base}/{}", files[1])).and_then(|u| u.trim().parse::<u64>().ok()).unwrap_or(0);
                    let cache = read(&format!("{base}/memory.stat")).and_then(|st| stat(&st, files[2])).unwrap_or(0);
                    l.saturating_sub(usage.saturating_sub(cache))
                }) {
                    least = Some(least.map_or(h, |m| m.min(h)));
                }
                match dir.rfind('/') {
                    Some(i) => dir.truncate(i),
                    None => break,
                }
            }
        }
        least
    }

    /// A cgroup hierarchy's version
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Version {
        /// The unified hierarchy, whose groups hold every controller
        V2,
        /// The v1 hierarchy that holds the memory controller, alone or with others
        V1,
    }

    /// A cgroupfs mount from `/proc/self/mountinfo` of a hierarchy that holds the memory
    /// controller
    struct Mount {
        /// The group the mount shows at `point`
        root: String,
        point: String,
        version: Version,
    }

    impl Mount {
        /// A mountinfo line's mount, when it is a cgroupfs mount of a hierarchy with the memory
        /// controller: `id parent dev root point options [optional fields...] - fstype source
        /// super-options`, a v1 mount's controllers among its super-options
        fn parse(line: &str) -> Option<Mount> {
            let (left, right) = line.split_once(" - ")?;
            let mut l = left.split(' ');
            let (root, point) = (l.nth(3)?, l.next()?);
            let mut r = right.split(' ');
            let version = match (r.next()?, r.nth(1)) {
                ("cgroup2", _) => Version::V2,
                ("cgroup", Some(opts)) if opts.split(',').any(|o| o == "memory") => Version::V1,
                _ => return None,
            };
            Some(Mount { root: unescape(root), point: unescape(point).trim_end_matches('/').to_string(), version })
        }

        /// `path` below the mount's root, "" for the root itself, or None when the mount does
        /// not show it
        fn below<'p>(&self, path: &'p str) -> Option<&'p str> {
            let path = path.trim_end_matches('/');
            let rest = path.strip_prefix(self.root.trim_end_matches('/'))?;
            (rest.is_empty() || rest.starts_with('/')).then_some(rest)
        }
    }

    /// A mountinfo field, whose space, tab, newline and backslash are octal escapes
    fn unescape(field: &str) -> String {
        let b = field.as_bytes();
        let mut out = Vec::with_capacity(b.len());
        let mut i = 0;
        while i < b.len() {
            let code = b.get(i + 1..i + 4).and_then(|d| std::str::from_utf8(d).ok()).and_then(|d| u8::from_str_radix(d, 8).ok());
            match code {
                Some(c) if b[i] == b'\\' => {
                    out.push(c);
                    i += 4;
                }
                _ => {
                    out.push(b[i]);
                    i += 1;
                }
            }
        }
        String::from_utf8_lossy(&out).into_owned()
    }

    /// A limit file's bytes: None for "max" (v2) or past `UNLIMITED` (v1)
    fn limit(text: &str) -> Option<u64> {
        text.trim().parse::<u64>().ok().filter(|&l| l < UNLIMITED)
    }

    /// The value of `key` in a `memory.stat` file
    fn stat(text: &str, key: &str) -> Option<u64> {
        text.lines().find_map(|l| l.strip_prefix(key)?.strip_prefix(' ')?.trim().parse().ok())
    }
}

/// Bytes of physical memory available now: `ullAvailPhys` from `GlobalMemoryStatusEx`
#[cfg(all(windows, not(miri)))]
pub fn available() -> Option<u64> {
    /// MEMORYSTATUSEX
    #[repr(C)]
    struct MemoryStatusEx {
        length: u32,
        memory_load: u32,
        total_phys: u64,
        avail_phys: u64,
        total_page_file: u64,
        avail_page_file: u64,
        total_virtual: u64,
        avail_virtual: u64,
        avail_extended_virtual: u64,
    }

    #[link(name = "kernel32")]
    unsafe extern "system" {
        fn GlobalMemoryStatusEx(buffer: *mut MemoryStatusEx) -> i32;
    }

    let mut status = MemoryStatusEx {
        length: size_of::<MemoryStatusEx>() as u32,
        memory_load: 0,
        total_phys: 0,
        avail_phys: 0,
        total_page_file: 0,
        avail_page_file: 0,
        total_virtual: 0,
        avail_virtual: 0,
        avail_extended_virtual: 0,
    };
    // SAFETY: the buffer is a MEMORYSTATUSEX with dwLength set, as the call requires
    let ok = unsafe { GlobalMemoryStatusEx(&mut status) } != 0;
    ok.then_some(status.avail_phys)
}

/// Bytes of physical memory available now on macOS: the free (speculative included) and
/// inactive pages of `host_statistics64`, which the kernel hands out without swapping. Apple
/// silicon's GPU allocates from the same memory
#[cfg(all(target_os = "macos", not(miri)))]
pub fn available() -> Option<u64> {
    /// `vm_statistics64`, of which only the page counts at the front are read
    #[repr(C)]
    struct VmStatistics64 {
        free_count: u32,
        active_count: u32,
        inactive_count: u32,
        wire_count: u32,
        /// The other 34 words of its 152 bytes
        rest: [u32; 34],
    }

    /// HOST_VM_INFO64
    const HOST_VM_INFO64: i32 = 4;

    unsafe extern "C" {
        fn mach_host_self() -> u32;
        fn mach_task_self() -> u32;
        fn mach_port_deallocate(task: u32, name: u32) -> i32;
        fn host_statistics64(host: u32, flavor: i32, info: *mut i32, count: *mut u32) -> i32;
        fn host_page_size(host: u32, size: *mut usize) -> i32;
    }

    let mut st = VmStatistics64 {
        free_count: 0,
        active_count: 0,
        inactive_count: 0,
        wire_count: 0,
        rest: [0; 34],
    };
    // HOST_VM_INFO64_COUNT, the struct's size in 32-bit words
    let mut count = (size_of::<VmStatistics64>() / 4) as u32;
    let mut page = 0usize;
    // SAFETY: the buffer is a vm_statistics64 of `count` words and `page` a vm_size_t, as the
    // calls require; the host port right mach_host_self added is given back
    let ok = unsafe {
        let host = mach_host_self();
        let ok = host_statistics64(host, HOST_VM_INFO64, (&raw mut st).cast(), &mut count) == 0
            && host_page_size(host, &mut page) == 0;
        mach_port_deallocate(mach_task_self(), host);
        ok
    };
    ok.then(|| (u64::from(st.free_count) + u64::from(st.inactive_count)) * page as u64)
}

/// Unknown on other systems, where the callers fall back to no budget or ask for one, and under
/// Miri, whose isolation has no host memory to report
#[cfg(any(miri, not(any(target_os = "linux", target_os = "macos", windows))))]
pub fn available() -> Option<u64> {
    None
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    /// `cgroup::headroom` through the mounts `mountinfo` lists, over files held in a map
    fn headroom(cgroup: &str, mountinfo: &str, files: &[(&str, &str)]) -> Option<u64> {
        let files: HashMap<&str, &str> = files.iter().copied().collect();
        super::cgroup::headroom(cgroup, mountinfo, |p| files.get(p).map(|s| s.to_string()))
    }

    /// A host's mounts with the v2 hierarchy at its usual place, beside other filesystems
    const V2: &str = "22 1 259:2 / / rw,relatime shared:1 - ext4 /dev/nvme0n1p2 rw\n\
        30 23 0:26 / /sys/fs/cgroup rw,nosuid,nodev,noexec,relatime shared:4 - cgroup2 cgroup2 rw,nsdelegate,memory_recursiveprot\n";

    /// A host's mounts with v1 hierarchies at their usual places
    const V1: &str = "30 23 0:26 / /sys/fs/cgroup ro,nosuid shared:4 - tmpfs tmpfs ro,mode=755\n\
        35 30 0:31 / /sys/fs/cgroup/cpu,cpuacct rw,nosuid shared:13 - cgroup cgroup rw,cpu,cpuacct\n\
        36 30 0:32 / /sys/fs/cgroup/memory rw,nosuid shared:14 - cgroup cgroup rw,memory\n";

    const MIB: u64 = 1 << 20;

    #[test]
    fn a_cgroup_v2_limit_leaves_its_headroom() {
        let files = [
            ("/sys/fs/cgroup/memory.max", "104857600\n"),
            ("/sys/fs/cgroup/memory.current", "41943040\n"),
            ("/sys/fs/cgroup/memory.stat", "anon 31457280\nfile 10485760\ninactive_file 10485760\n"),
        ];
        // a container in its own cgroup namespace: 100 MiB, of which 30 MiB is in use beyond
        // the inactive page cache
        assert_eq!(headroom("0::/\n", V2, &files), Some(70 * MIB));
    }

    #[test]
    fn the_tightest_cgroup_v2_ancestor_wins() {
        let files = [
            ("/sys/fs/cgroup/a/memory.max", "max\n"),
            ("/sys/fs/cgroup/a/memory.current", "1000\n"),
            ("/sys/fs/cgroup/a/b/memory.max", "2147483648\n"),
            ("/sys/fs/cgroup/a/b/memory.current", "1073741824\n"),
            ("/sys/fs/cgroup/a/b/c/memory.max", "max\n"),
            ("/sys/fs/cgroup/a/b/c/memory.current", "5\n"),
        ];
        assert_eq!(headroom("0::/a/b/c\n", V2, &files), Some(1024 * MIB));
        // no limit anywhere
        let open = [("/sys/fs/cgroup/memory.max", "max\n"), ("/sys/fs/cgroup/memory.current", "9\n")];
        assert_eq!(headroom("0::/\n", V2, &open), None);
        assert_eq!(headroom("", V2, &open), None);
        // no cgroupfs mounted
        assert_eq!(headroom("0::/\n", "", &files), None);
    }

    #[test]
    fn a_cgroup_v1_limit_leaves_its_headroom_and_its_sentinel_none() {
        let cgroup = "12:cpu,cpuacct:/docker/x\n7:memory:/docker/x\n1:name=systemd:/docker/x\n";
        let files = [
            ("/sys/fs/cgroup/memory/docker/x/memory.limit_in_bytes", "268435456\n"),
            ("/sys/fs/cgroup/memory/docker/x/memory.usage_in_bytes", "167772160\n"),
            ("/sys/fs/cgroup/memory/docker/x/memory.stat", "cache 0\ntotal_inactive_file 67108864\n"),
            ("/sys/fs/cgroup/memory/docker/memory.limit_in_bytes", "9223372036854771712\n"),
            ("/sys/fs/cgroup/memory/memory.limit_in_bytes", "9223372036854771712\n"),
        ];
        assert_eq!(headroom(cgroup, V1, &files), Some(160 * MIB));
        let unlimited = [
            ("/sys/fs/cgroup/memory/memory.limit_in_bytes", "9223372036854771712\n"),
            ("/sys/fs/cgroup/memory/memory.usage_in_bytes", "4096\n"),
        ];
        assert_eq!(headroom("7:memory:/\n", V1, &unlimited), None);
    }

    #[test]
    fn usage_past_the_limit_leaves_nothing() {
        let files = [("/sys/fs/cgroup/memory.max", "1000\n"), ("/sys/fs/cgroup/memory.current", "5000\n")];
        assert_eq!(headroom("0::/\n", V2, &files), Some(0));
    }

    #[test]
    fn a_cgroup_v2_mount_of_a_subtree_shows_its_groups_below_its_root() {
        // the mount shows /tenant at /sys/fs/cgroup, so /tenant/job is at /sys/fs/cgroup/job
        let mounts = "31 23 0:29 /tenant /sys/fs/cgroup ro - cgroup2 cgroup rw\n";
        let files = [
            ("/sys/fs/cgroup/memory.max", "1073741824\n"),
            ("/sys/fs/cgroup/memory.current", "0\n"),
            ("/sys/fs/cgroup/job/memory.max", "104857600\n"),
            ("/sys/fs/cgroup/job/memory.current", "41943040\n"),
        ];
        assert_eq!(headroom("0::/tenant/job\n", mounts, &files), Some(60 * MIB));
        // a group the mount does not show
        assert_eq!(headroom("0::/other/job\n", mounts, &files), None);
        // a mount point with a space in it, which mountinfo escapes
        let spaced = "31 23 0:29 / /run/my\\040cg - cgroup2 cgroup rw\n";
        let files = [("/run/my cg/job/memory.max", "104857600\n"), ("/run/my cg/job/memory.current", "41943040\n")];
        assert_eq!(headroom("0::/job\n", spaced, &files), Some(60 * MIB));
    }

    #[test]
    fn a_cgroup_v1_memory_hierarchy_with_other_controllers_is_found_by_its_options() {
        // memory shares its hierarchy with hugetlb, mounted under their joint name, and the
        // cpu hierarchy before it holds no memory files
        let mounts = "35 30 0:31 / /sys/fs/cgroup/cpu,cpuacct rw - cgroup cgroup rw,cpu,cpuacct\n\
            36 30 0:32 / /sys/fs/cgroup/memory,hugetlb rw - cgroup cgroup rw,memory,hugetlb\n";
        let cgroup = "12:cpu,cpuacct:/job\n7:memory,hugetlb:/job\n";
        let files = [
            ("/sys/fs/cgroup/memory,hugetlb/job/memory.limit_in_bytes", "104857600\n"),
            ("/sys/fs/cgroup/memory,hugetlb/job/memory.usage_in_bytes", "41943040\n"),
            ("/sys/fs/cgroup/memory,hugetlb/memory.limit_in_bytes", "9223372036854771712\n"),
        ];
        assert_eq!(headroom(cgroup, mounts, &files), Some(60 * MIB));
        // a container without its own cgroup namespace, whose mount shows its own group as
        // the root
        let docker = "36 30 0:32 /docker/x /sys/fs/cgroup/memory ro - cgroup cgroup rw,memory\n";
        let files = [("/sys/fs/cgroup/memory/memory.limit_in_bytes", "104857600\n"), ("/sys/fs/cgroup/memory/memory.usage_in_bytes", "41943040\n")];
        assert_eq!(headroom("7:memory:/docker/x\n", docker, &files), Some(60 * MIB));
    }

    #[test]
    #[cfg(all(any(target_os = "linux", target_os = "macos", windows), not(miri)))]
    fn available_memory_is_read() {
        let bytes = super::available().expect("this system reports its available memory");
        // every machine that runs the tests has more than 16 MiB free
        assert!(bytes > 16 << 20, "{bytes} bytes available");
    }
}
