//! Kernels with one planted fault each, which show that a tool around the process finds it
//!
//! They hold no model, so no admission covers them, and [`Planted::launch`] runs these alone

use crate::driver::{Arg, Driver, DriverError};

/// What a planted kernel does wrong
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Planted {
    /// Nothing, with shared memory and a barrier used as they should be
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

impl Planted {
    /// The kernel's text
    pub fn ptx(self) -> String {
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

    /// Runs the kernel on the first device and gives the error the fault caused there, if any
    pub fn launch(self) -> Result<Option<DriverError>, DriverError> {
        let device = Driver::load()?.device(0)?;
        let module = device.load_planted(self)?;
        let kernel = module.function("planted")?;
        let out = device.alloc(WORDS as usize)?;
        // SAFETY: the kernel takes one pointer. Only `Bounds` writes outside the buffer, which
        // the tool around this process stops, and the process owns nothing else on the device
        unsafe { device.launch(&kernel, 1, WORDS, &[Arg::Buf(&out)]) }?;
        Ok(device.synchronize().err())
    }
}
