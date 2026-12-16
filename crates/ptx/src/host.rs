//! The host simulator of the emitted kernels, for a crate that drives them and tests its
//! driver with no GPU: threads run one after another, each a warp of its own, over one arena
//! of buffers that checks every access as the device would

use warpspec_lir::gpu::Blocker;
use warpspec_lir::{GpuModule, VerdictReady};

use crate::{BACKEND, Target, isa, live, test_support};

pub use crate::test_support::Stop;

/// A module of kernels, as the simulator runs it
pub struct Program(isa::Module);

impl Program {
    /// The liveness kernels of `m`, as [`crate::emit_live`] writes them
    pub fn live(m: &GpuModule<VerdictReady>, target: Target) -> Result<Self, Blocker> {
        crate::emit_live(m, target)?;
        live::module(m, target)
            .map(Program)
            .map_err(|why| Blocker::construct(BACKEND, why))
    }

    /// A machine running this program, its memory empty
    pub fn machine(&self) -> Machine<'_> {
        Machine(test_support::Machine::new(&self.0))
    }
}

/// The simulated device: its memory and the program's kernels
pub struct Machine<'m>(test_support::Machine<'m, 'static>);

impl Machine<'_> {
    /// A zeroed buffer of `words` u64s, its address
    pub fn buffer(&mut self, words: u64) -> u64 {
        self.0.mem.buffer(words)
    }

    pub fn write_words(&mut self, a: u64, ws: &[u64]) {
        self.0.mem.write_words(a, ws);
    }

    /// Zeroes the `n` words at `a`
    pub fn zero(&mut self, a: u64, n: u64) {
        self.0.mem.zero(a, n);
    }

    /// Calls device function `name` with `args`, giving its return value
    pub fn call(&mut self, name: &str, args: &[u64]) -> Result<Option<u64>, Stop> {
        self.0.call(name, args)
    }

    /// The `n` words at `a`
    pub fn words(&self, a: u64, n: u64) -> Vec<u64> {
        self.0.mem.words(a, n)
    }

    /// Runs kernel `name` on `threads` threads with `params` in the kernel's order
    pub fn launch(&mut self, name: &str, params: &[u64], threads: u64) -> Result<(), Stop> {
        self.0.launch(name, params, threads)
    }
}
