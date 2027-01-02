//! What a tool can look at in a kernel, read from its machine code. A tool that finds nothing
//! because there is nothing it looks at has shown nothing

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use color_eyre::eyre::{Result, WrapErr, ensure, eyre};
use warpspec_cuda::compile::CUBIN_CACHE_MAGIC;

use super::{Fault, Tool, printed};

/// What kernels hold that racecheck or synccheck looks at
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(super) struct Sees {
    /// Shared memory
    pub shared: bool,
    /// Block or warp barriers. A shuffle is none: synccheck does not look at its mask
    pub barriers: bool,
}

impl Sees {
    /// Reads what `nvdisasm` prints for one binary
    pub fn of(disassembly: &str) -> Self {
        let mut sees = Self::default();
        for line in disassembly.lines() {
            let mut words = line.split_whitespace();
            if words.clone().next() == Some(".section") {
                let name = words.nth(1).and_then(|section| section.split(',').next());
                sees.shared |= name
                    .and_then(|name| name.strip_prefix(".nv.shared."))
                    .is_some_and(|kernel| !kernel.starts_with("reserved."));
                continue;
            }
            for word in words {
                match word.split('.').next() {
                    Some("LDS" | "STS" | "ATOMS") => sees.shared = true,
                    Some("BAR" | "WARPSYNC") => sees.barriers = true,
                    _ => {}
                }
            }
        }
        sees
    }

    fn and(self, other: Self) -> Self {
        Self {
            shared: self.shared || other.shared,
            barriers: self.barriers || other.barriers,
        }
    }

    /// Why `tool` cannot find anything in such kernels, or nothing where it can
    pub fn blind(self, tool: Tool) -> Option<&'static str> {
        match tool {
            Tool::Memcheck => None,
            Tool::Racecheck => (!self.shared).then_some(
                "the kernels use no shared memory, and racecheck looks at no other memory",
            ),
            Tool::Synccheck => (!self.barriers)
                .then_some("the kernels hold no barrier, and synccheck looks at nothing else"),
        }
    }
}

/// NVIDIA's command line tools, and a folder for the files they read
pub(super) struct Toolkit<'a> {
    pub bin: &'a Path,
    pub scratch: PathBuf,
}

impl Toolkit<'_> {
    pub fn tool(&self, name: &str) -> Command {
        Command::new(self.bin.join(name))
    }

    fn disassemble(&self, binary: &Path) -> Result<Sees> {
        let text = printed(self.tool("nvdisasm").arg(binary))?;
        ensure!(!text.is_empty(), "nvdisasm printed nothing");
        Ok(Sees::of(&text))
    }

    /// Fails unless the planted kernels, assembled for `arch`, hold what each was given
    pub fn check_planted(&self, arch: &str) -> Result<()> {
        fs::create_dir_all(&self.scratch)?;
        for fault in Fault::ALL {
            let file = |ending: &str| self.scratch.join(format!("{}.{ending}", fault.name()));
            fs::write(file("ptx"), fault.planted().ptx())?;
            let mut ptxas = self.tool("ptxas");
            ptxas.args(["-arch", arch]).arg(file("ptx"));
            printed(ptxas.arg("-o").arg(file("cubin")))?;
            let (sees, holds) = (self.disassemble(&file("cubin"))?, fault.holds());
            ensure!(
                sees == holds,
                "the planted {} kernel reads as {sees:?}, not {holds:?}",
                fault.name()
            );
        }
        Ok(())
    }

    /// What the kernels WarpSpec cached under `cache` hold, all together
    pub fn cached(&self, cache: &Path) -> Result<Sees> {
        let mut binaries = Vec::new();
        find_binaries(cache, &mut binaries).wrap_err("the run cached no kernel")?;
        ensure!(!binaries.is_empty(), "the run cached no kernel");
        let mut all = Sees::default();
        for binary in binaries {
            let bytes = fs::read(&binary)?;
            let elf = (bytes.strip_prefix(CUBIN_CACHE_MAGIC))
                .ok_or_else(|| eyre!("{}: no cached kernel", binary.display()))?;
            let file = self.scratch.join("cached.cubin");
            fs::write(&file, elf)?;
            all = all.and(self.disassemble(&file)?);
        }
        Ok(all)
    }
}

fn find_binaries(dir: &Path, found: &mut Vec<PathBuf>) -> Result<()> {
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            find_binaries(&path, found)?;
        } else if path.extension().is_some_and(|ending| ending == "cubin") {
            found.push(path);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn machine_code_says_what_a_tool_can_look_at() {
        let (none, shared, barriers) = (
            Sees::default(),
            Sees {
                shared: true,
                barriers: false,
            },
            Sees {
                shared: false,
                barriers: true,
            },
        );
        for (line, sees) in [
            ("\t.section\t.nv.shared.one,\"aw\",@nobits", shared),
            ("\t.section\t.nv.shared.reserved.0,\"aw\",@nobits", none),
            ("        /*0050*/                   STS [UR4], R0 ;", shared),
            ("        /*0050*/               @P0 WARPSYNC R0 ;", barriers),
            (
                "        /*0050*/                   BAR.SYNC.DEFER_BLOCKING 0x0 ;",
                barriers,
            ),
            (
                "        /*0040*/                   SHFL.BFLY PT, R5, R5, 0x1, 0x1f ;",
                none,
            ),
            ("\t//----- nvinfo : EIATTR_NUM_BARRIERS", none),
            (".text.BAR:", none),
        ] {
            assert_eq!(Sees::of(line), sees, "{line}");
        }
        assert_eq!(none.blind(Tool::Memcheck), None);
        assert!(none.blind(Tool::Racecheck).is_some() && shared.blind(Tool::Racecheck).is_none());
        assert!(none.blind(Tool::Synccheck).is_some() && barriers.blind(Tool::Synccheck).is_none());
    }
}
