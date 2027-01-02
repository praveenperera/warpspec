//! Kernels with one planted fault each, which the tool that looks for it must report

use color_eyre::eyre::{Result, eyre};
use warpspec_cuda::driver::{Arg, Driver, Image};

use super::sees::Sees;
use super::{GpuJob, Tool};

/// What a planted kernel does wrong
#[derive(Clone, Copy, Debug, PartialEq, Eq, clap::ValueEnum)]
pub enum Fault {
    /// Nothing, with shared memory and a barrier used as they should be, so every tool has
    /// something to look at and must pass it
    None,
    /// Every thread writes past the end of the buffer
    Bounds,
    /// Every thread writes its own number to one shared word
    Race,
    /// Every thread waits on a warp barrier that leaves it out
    Barrier,
}

/// Words in the buffer a planted kernel gets, one for each thread it runs
const WORDS: u32 = 32;

impl Fault {
    pub const ALL: [Self; 4] = [Self::None, Self::Bounds, Self::Race, Self::Barrier];

    /// The name `gpu-fault` takes
    pub fn name(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::Bounds => "bounds",
            Self::Race => "race",
            Self::Barrier => "barrier",
        }
    }

    /// The tools that must report it, or for [`Fault::None`] must not
    pub fn tools(self) -> &'static [Tool] {
        match self {
            Self::None => &Tool::ALL,
            Self::Bounds => &[Tool::Memcheck],
            Self::Race => &[Tool::Racecheck],
            Self::Barrier => &[Tool::Synccheck],
        }
    }

    /// What its machine code holds
    pub(super) fn holds(self) -> Sees {
        let (shared, barriers) = match self {
            Self::None => (true, true),
            Self::Bounds => (false, false),
            Self::Race => (true, false),
            Self::Barrier => (false, true),
        };
        Sees { shared, barriers }
    }

    pub(super) fn ptx(self) -> String {
        let (shared, body) = match self {
            Self::None => (
                ".shared .align 4 .b8 shared_words[128];",
                "mov.u64 %rd2, shared_words;\nshl.b32 %r2, %r1, 2;\ncvt.u64.u32 %rd1, %r2;\n\
                 add.s64 %rd2, %rd2, %rd1;\nst.shared.u32 [%rd2], %r1;\nbar.sync 0;\n\
                 ld.shared.u32 %r3, [%rd2];\ncvt.u64.u32 %rd2, %r3;\nst.global.u64 [%rd3], %rd2;",
            ),
            Self::Bounds => ("", "st.global.u64 [%rd3+256], %rd2;"),
            Self::Race => (
                ".shared .align 4 .b8 shared_word[4];",
                "st.shared.u32 [shared_word], %r1;",
            ),
            Self::Barrier => (
                "",
                "and.b32 %r2, %r1, 31;\nmov.u32 %r3, 1;\nshl.b32 %r3, %r3, %r2;\n\
                 not.b32 %r3, %r3;\nbar.warp.sync %r3;",
            ),
        };
        format!(
            ".version 6.0\n.target sm_70\n.address_size 64\n{shared}\n\
             .visible .entry planted(.param .u64 out) {{\n\
             .reg .b32 %r<4>;\n.reg .b64 %rd<4>;\n\
             ld.param.u64 %rd1, [out];\ncvta.to.global.u64 %rd1, %rd1;\n\
             mov.u32 %r1, %tid.x;\ncvt.u64.u32 %rd2, %r1;\n\
             shl.b64 %rd3, %rd2, 3;\nadd.s64 %rd3, %rd1, %rd3;\n{body}\nret;\n}}\n"
        )
    }

    /// Runs the kernel on the job's GPU. The tool around this process reports the fault, so an
    /// error the fault causes is no failure here
    pub fn launch(self, _: &GpuJob) -> Result<()> {
        let driver = |e| eyre!("planted {}: {e}", self.name());
        let device = Driver::load().and_then(|d| d.device(0)).map_err(driver)?;
        let image = Image::ptx(&self.ptx()).map_err(driver)?;
        let module = device.load_module(image).map_err(driver)?;
        let kernel = module.function("planted").map_err(driver)?;
        let out = device.alloc(WORDS as usize).map_err(driver)?;
        // SAFETY: the kernel takes one pointer. Only `Bounds` writes outside the buffer, which
        // the tool around this process stops, and the process owns nothing else on the device
        unsafe { device.launch(&kernel, 1, WORDS, &[Arg::Buf(&out)]) }.map_err(driver)?;
        if let Err(e) = device.synchronize() {
            println!("planted {}: {e}", self.name());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_tool_has_a_fault_it_must_report() {
        for tool in Tool::ALL {
            let planted = Fault::ALL
                .into_iter()
                .filter(|f| *f != Fault::None && f.tools().contains(&tool));
            assert_eq!(planted.count(), 1, "{}", tool.name());
        }
    }

    #[test]
    fn a_tool_runs_only_on_a_planted_kernel_it_can_look_at() {
        for fault in Fault::ALL {
            for &tool in fault.tools() {
                assert_eq!(fault.holds().blind(tool), None, "{}", fault.name());
            }
        }
    }
}
