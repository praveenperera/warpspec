//! Kernels with one planted fault each, which the tool that looks for it must report

use color_eyre::eyre::{Result, eyre};
use warpspec_cuda::planted::Planted;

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

    /// The kernel with this fault
    pub(super) fn planted(self) -> Planted {
        match self {
            Self::None => Planted::None,
            Self::Bounds => Planted::Bounds,
            Self::Race => Planted::Race,
            Self::Barrier => Planted::Barrier,
        }
    }

    /// Runs the kernel on the job's GPU. The tool around this process reports the fault, so an
    /// error the fault causes is no failure here
    pub fn launch(self, _: &GpuJob) -> Result<()> {
        let fault = self.planted().launch();
        if let Some(e) = fault.map_err(|e| eyre!("planted {}: {e}", self.name()))? {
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
