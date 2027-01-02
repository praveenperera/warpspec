//! The recorded graph and product buffers, and the dispatches behind
//! `warpspec_gpu::live::LiveDevice`

use std::borrow::Cow;
use std::num::NonZeroUsize;

use eyre::Result;
use warpspec_abi::kernel::metal::{
    R_ACT_MAX, R_ACT_MIN, R_EDGES, R_ERR, R_GEN_ALL, R_GEN_IN, R_INV, R_STATE_MAX, R_STATE_MIN,
    R_STATES, R_STEP_MAX, R_STEP_MIN, R_WORDS, Slot,
};
use warpspec_gpu::abi::{NONE, P_FOUND, P_WORDS, flag_words};
use warpspec_gpu::error::LiveError;
use warpspec_gpu::live::{LiveDevice, RecCtl, Sweep, SweepArgs, Tableau};

use crate::Check;
use crate::bfs::bytes_of;
use crate::runtime::{Arg, Batch, Buffer, Gpu, Kernel};

/// The least and greatest failure keys of `[][A]_v`, a step atom error and a state atom error
const ACT_MINMAX: [(Slot, Slot); 3] = [
    (R_ACT_MIN, R_ACT_MAX),
    (R_STEP_MIN, R_STEP_MAX),
    (R_STATE_MIN, R_STATE_MAX),
];

/// The per-cell arrays, by index into `MetalLive::prod`
const REACH: usize = 0;

const PAR: usize = 1;

const COL: usize = 3;

pub(super) const FLAGS: usize = 6;

/// msl/live.metal's `RecArgs`
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub(super) struct RecArgs {
    pub(super) lo: u32,
    pub(super) n: u32,
    pub(super) k: u32,
    pub(super) cap_states: u32,
    pub(super) cap_edges: u32,
    pub(super) n_action: u32,
    pub(super) deadlock: u32,
}

/// msl/live.metal's `ProdArgs`
#[repr(C)]
#[derive(Clone, Copy, Default)]
pub(super) struct ProdArgs {
    pub(super) k: u32,
    n_acc: u32,
    accw: u32,
    pub(super) n_fair: u32,
    fw: u32,
    pub(super) lo: u32,
    pub(super) n: u32,
    round: u32,
    need: u32,
    need_x: u32,
}

pub(super) fn kernel_name(s: Sweep) -> &'static str {
    match s {
        Sweep::ReachInit => "lv_reach_init",
        Sweep::ReachStep => "lv_reach_step",
        Sweep::LabInit => "lv_lab_init",
        Sweep::ColInit => "lv_col_init",
        Sweep::ColStep => "lv_col_step",
        Sweep::MarkInit => "lv_mark_init",
        Sweep::MarkStep => "lv_mark_step",
        Sweep::Settle => "lv_settle",
        Sweep::FlagsCell => "lv_flags_cell",
        Sweep::FlagsEdge => "lv_flags_edge",
        Sweep::Verdict => "lv_verdict",
        Sweep::Prune => "lv_prune",
        Sweep::Start => "lv_start",
        Sweep::SeekInit => "lv_seek_init",
        Sweep::SeekStep => "lv_seek_step",
        Sweep::TrimInit => "lv_trim_init",
        Sweep::TrimEdge => "lv_trim_edge",
        Sweep::TrimCell => "lv_trim_cell",
    }
}

pub(super) fn bytes(n: u64, words: u64, size: u64) -> Option<u64> {
    n.checked_mul(words)?
        .checked_mul(size)?
        .checked_next_multiple_of(16)
}

fn live_err(e: eyre::Report) -> LiveError {
    LiveError::Failed(format!("{e:#}"))
}

pub(super) struct MetalLive {
    pub(super) gpu: Gpu,
    pub(super) group: NonZeroUsize,
    pub(super) zero: Kernel,
    pub(super) seed: Kernel,
    pub(super) expand: Kernel,
    pub(super) resolve: Kernel,
    pub(super) sweeps: Vec<Kernel>,
    pub(super) table: Buffer,
    pub(super) ids: Buffer,
    pub(super) states: Buffer,
    pub(super) sbits: Buffer,
    pub(super) src: Buffer,
    pub(super) dst: Buffer,
    pub(super) ebits: Buffer,
    pub(super) ctl: Buffer,
    pub(super) act: Buffer,
    pub(super) init_err: Buffer,
    pub(super) rec: RecArgs,
    pub(super) prod: [Buffer; 7],
    pub(super) pctl: Buffer,
    pub(super) fair: Buffer,
    pub(super) n_fair: u32,
    pub(super) tb: Option<[Buffer; 6]>,
    pub(super) base: ProdArgs,
    pub(super) gpu_s: f64,
}

impl MetalLive {
    pub(super) fn clear(&self, b: &mut Batch, buf: &Buffer) {
        let blocks = (buf.bytes / 16) as u64;
        b.dispatch(
            &self.zero,
            &[Arg::Buf(buf), Arg::Bytes(bytes_of(&blocks))],
            blocks,
            self.zero
                .max_threads()
                .min(NonZeroUsize::new(1024).unwrap()),
        );
    }

    pub(super) fn finish(&mut self, b: Batch) -> Result<(), LiveError> {
        self.gpu_s += b.finish().map_err(live_err)?.gpu_s;
        Ok(())
    }

    fn rec_dispatch(&self, b: &mut Batch, k: &Kernel, args: &RecArgs, extra: Option<&Buffer>) {
        let mut list = vec![
            Arg::Buf(&self.table),
            Arg::Buf(&self.ids),
            Arg::Buf(&self.states),
            Arg::Buf(&self.sbits),
            Arg::Buf(&self.src),
            Arg::Buf(&self.dst),
            Arg::Buf(&self.ebits),
            Arg::Buf(&self.ctl),
            Arg::Bytes(bytes_of(args)),
            Arg::Buf(&self.act),
        ];
        if let Some(x) = extra {
            list.push(Arg::Buf(x));
        }
        b.dispatch(k, &list, u64::from(args.n), self.group);
    }

    fn small_u32(&self, xs: &[u32], what: &str) -> Result<Buffer, LiveError> {
        let b = self
            .gpu
            .buffer(xs.len().max(1) * 4, what)
            .map_err(live_err)?;
        // SAFETY: nothing is queued on a new buffer
        unsafe { b.slice_mut::<u32>(xs.len()).copy_from_slice(xs) };
        Ok(b)
    }

    fn read_u32_checked(buf: &Buffer, idx: usize, what: &str) -> Result<u32, LiveError> {
        Ok(Self::read_slice_checked(buf, idx, 1, what)?[0])
    }

    fn read_slice_checked<'a, T: Copy>(
        buf: &'a Buffer,
        start: usize,
        len: usize,
        what: &str,
    ) -> Result<&'a [T], LiveError> {
        let end = start
            .checked_add(len)
            .ok_or_else(|| LiveError::Failed(format!("checker error: {what} range overflows")))?;
        let bytes = end
            .checked_mul(size_of::<T>())
            .ok_or_else(|| LiveError::Failed(format!("checker error: {what} bytes overflow")))?;
        if bytes > buf.bytes {
            return Err(LiveError::Failed(format!(
                "checker error: {what} range {start}..{end} exceeds buffer ({} bytes)",
                buf.bytes
            )));
        }
        // SAFETY: nothing is queued and `end * size_of::<T>() <= buf.bytes`
        Ok(unsafe { &buf.slice::<T>(end)[start..end] })
    }

    fn init_slice<'a, T: Copy>(
        buf: &'a Buffer,
        n: u64,
        stride: usize,
        what: &str,
    ) -> Result<Cow<'a, [T]>, LiveError> {
        let len = usize::try_from(n)
            .ok()
            .and_then(|n| n.checked_mul(stride))
            .ok_or_else(|| LiveError::Failed(format!("checker error: {what} length overflows")))?;
        Self::read_slice_checked(buf, 0, len, what).map(Cow::Borrowed)
    }

    fn read_vec_checked<T: Copy>(
        buf: &Buffer,
        start: usize,
        len: usize,
        what: &str,
    ) -> Result<Vec<T>, LiveError> {
        Self::read_slice_checked(buf, start, len, what).map(<[T]>::to_vec)
    }
}

impl LiveDevice for MetalLive {
    fn device_name(&self) -> String {
        self.gpu.name()
    }

    fn backend_label(&self) -> &'static str {
        "Metal"
    }

    fn slots(&self) -> u64 {
        1u64 << self.rec.k
    }

    fn reset_act_mins(&mut self) -> Result<(), LiveError> {
        // SAFETY: nothing is queued
        let c = unsafe { self.ctl.slice_mut::<u32>(R_WORDS) };
        for (min, max) in ACT_MINMAX {
            c[min] = u32::MAX;
            c[max] = 0;
        }
        Ok(())
    }

    fn seed(&mut self, n_init: u64) -> Result<(), LiveError> {
        let mut b = self.gpu.batch().map_err(live_err)?;
        let args = RecArgs {
            lo: 0,
            n: n_init as u32,
            ..self.rec
        };
        self.rec_dispatch(&mut b, &self.seed, &args, Some(&self.init_err));
        self.finish(b)
    }

    fn expand(&mut self, lo: u64, n: u64, deadlock: bool) -> Result<(), LiveError> {
        let mut b = self.gpu.batch().map_err(live_err)?;
        let args = RecArgs {
            lo: lo as u32,
            n: n as u32,
            deadlock: u32::from(deadlock),
            ..self.rec
        };
        self.rec_dispatch(&mut b, &self.expand, &args, None);
        self.finish(b)
    }

    fn resolve(&mut self, n: u32, m: u32) -> Result<(), LiveError> {
        let mut b = self.gpu.batch().map_err(live_err)?;
        let args = RecArgs {
            lo: n,
            n: m,
            ..self.rec
        };
        self.rec_dispatch(&mut b, &self.resolve, &args, None);
        self.finish(b)
    }

    fn read_rec_ctl(&self) -> Result<RecCtl, LiveError> {
        // SAFETY: called only between command buffers
        let c = unsafe { self.ctl.slice::<u32>(R_WORDS) };
        Ok(RecCtl {
            states: u64::from(c[R_STATES]),
            edges: u64::from(c[R_EDGES]),
            gen_all: R_GEN_ALL.pair(c),
            gen_in: R_GEN_IN.pair(c),
            err: u64::from(c[R_ERR]),
            inv_key: c[R_INV],
            act_minmax: ACT_MINMAX.map(|(min, max)| (u64::from(c[min]), u64::from(c[max]))),
        })
    }

    fn read_init_err(&self, n_init: u64) -> Result<Cow<'_, [u32]>, LiveError> {
        Self::init_slice(&self.init_err, n_init, 3, "init_err")
    }

    fn read_init_sbits(&self, n_init: u64, sw: usize) -> Result<Cow<'_, [u64]>, LiveError> {
        Self::init_slice(&self.sbits, n_init, sw, "init sbits")
    }

    fn prepare_check(&mut self, _c: usize, chk: &Check) -> Result<(), LiveError> {
        let t = Tableau::try_of(chk)?;
        self.tb = None;
        let tb = [
            self.small_u32(&t.init, "tableau")?,
            self.small_u32(&t.lo, "tableau")?,
            self.small_u32(&t.lits, "tableau")?,
            self.small_u32(&t.so, "tableau")?,
            self.small_u32(&t.succ, "tableau")?,
            self.small_u32(&t.acc, "tableau")?,
        ];
        self.tb = Some(tb);
        self.base = ProdArgs {
            k: t.k,
            n_acc: t.n_acc,
            accw: t.accw,
            n_fair: self.n_fair,
            fw: flag_words(t.n_acc as usize, self.n_fair as usize)?,
            ..ProdArgs::default()
        };
        let mut b = self.gpu.batch().map_err(live_err)?;
        for i in 0..7 {
            self.clear(&mut b, &self.prod[i]);
        }
        self.finish(b)?;
        // SAFETY: nothing is queued
        unsafe {
            let p = self.pctl.slice_mut::<u32>(P_WORDS);
            p.fill(0);
            p[P_FOUND] = NONE;
        }
        Ok(())
    }

    fn clear_flags(&mut self) -> Result<(), LiveError> {
        let mut b = self.gpu.batch().map_err(live_err)?;
        self.clear(&mut b, &self.prod[FLAGS]);
        self.finish(b)
    }

    fn read_pctl(&self, idx: usize) -> Result<u32, LiveError> {
        // SAFETY: nothing is queued
        Ok(unsafe { self.pctl.slice::<u32>(P_WORDS)[idx] })
    }

    fn write_pctl(&mut self, idx: usize, val: u32) -> Result<(), LiveError> {
        // SAFETY: nothing is queued
        unsafe { self.pctl.slice_mut::<u32>(P_WORDS)[idx] = val };
        Ok(())
    }

    fn run_sweeps(&mut self, _c: usize, sweeps: &[(Sweep, SweepArgs)]) -> Result<(), LiveError> {
        let t = self
            .tb
            .as_ref()
            .ok_or_else(|| LiveError::Failed("prepare_check not called".into()))?;
        let mut b = self.gpu.batch().map_err(live_err)?;
        let p = &self.prod;
        for &(sweep, a) in sweeps {
            if a.n == 0 {
                continue;
            }
            let args = ProdArgs {
                lo: a.lo as u32,
                n: a.n as u32,
                round: a.round as u32,
                need: a.need,
                need_x: a.need_x,
                ..self.base
            };
            let list = [
                Arg::Buf(&self.src),
                Arg::Buf(&self.dst),
                Arg::Buf(&self.sbits),
                Arg::Buf(&self.ebits),
                Arg::Buf(&self.pctl),
                Arg::Bytes(bytes_of(&args)),
                Arg::Buf(&t[0]),
                Arg::Buf(&t[1]),
                Arg::Buf(&t[2]),
                Arg::Buf(&t[3]),
                Arg::Buf(&t[4]),
                Arg::Buf(&t[5]),
                Arg::Buf(&self.fair),
                Arg::Buf(&p[0]),
                Arg::Buf(&p[1]),
                Arg::Buf(&p[2]),
                Arg::Buf(&p[3]),
                Arg::Buf(&p[4]),
                Arg::Buf(&p[5]),
                Arg::Buf(&p[6]),
            ];
            let idx = Sweep::ALL
                .iter()
                .position(|&s| s == sweep)
                .expect("a sweep");
            b.dispatch(&self.sweeps[idx], &list, a.n, self.group);
        }
        self.finish(b)
    }

    fn read_reach(&self, cell: u32) -> Result<u32, LiveError> {
        Self::read_u32_checked(&self.prod[REACH], cell as usize, "liveness reach")
    }

    fn read_par(&self, cell: u32) -> Result<u32, LiveError> {
        Self::read_u32_checked(&self.prod[PAR], cell as usize, "liveness parent")
    }

    fn read_col(&self, cell: u32) -> Result<u32, LiveError> {
        Self::read_u32_checked(&self.prod[COL], cell as usize, "liveness seek parent")
    }

    fn read_flags(&self, root: u32, fw: u32) -> Result<Vec<u32>, LiveError> {
        let at = (root as usize).checked_mul(fw as usize).ok_or_else(|| {
            LiveError::Failed("checker error: liveness flags offset overflows".into())
        })?;
        Self::read_vec_checked(&self.prod[FLAGS], at, fw as usize, "liveness flags")
    }

    fn read_state_words(&self, s: u32, w: usize) -> Result<Vec<u64>, LiveError> {
        let at = (s as usize).checked_mul(w).ok_or_else(|| {
            LiveError::Failed("checker error: liveness state offset overflows".into())
        })?;
        Self::read_vec_checked(&self.states, at, w, "liveness state")
    }

    fn read_state_bits(&self, s: u32, sw: usize) -> Result<Cow<'_, [u64]>, LiveError> {
        let at = (s as usize).checked_mul(sw).ok_or_else(|| {
            LiveError::Failed("checker error: liveness state-bits offset overflows".into())
        })?;
        Self::read_slice_checked(&self.sbits, at, sw, "liveness state bits").map(Cow::Borrowed)
    }

    fn read_step_bits(&self, e: u64, ew: usize) -> Result<Cow<'_, [u64]>, LiveError> {
        let at = usize::try_from(e)
            .ok()
            .and_then(|e| e.checked_mul(ew))
            .ok_or_else(|| {
                LiveError::Failed("checker error: liveness step-bits offset overflows".into())
            })?;
        Self::read_slice_checked(&self.ebits, at, ew, "liveness step bits").map(Cow::Borrowed)
    }

    fn scan_edges(
        &self,
        lo: u64,
        hi: u64,
        visit: &mut dyn FnMut(u64, u32, u32) -> Result<(), LiveError>,
    ) -> Result<(), LiveError> {
        if lo >= hi {
            return Ok(());
        }
        let lo_i = usize::try_from(lo)
            .map_err(|_| LiveError::Failed("checker error: liveness edge lo overflows".into()))?;
        let hi_i = usize::try_from(hi)
            .map_err(|_| LiveError::Failed("checker error: liveness edge hi overflows".into()))?;
        let len = hi_i.checked_sub(lo_i).ok_or_else(|| {
            LiveError::Failed(format!(
                "checker error: liveness edge range {lo}..{hi} is reversed"
            ))
        })?;
        let src = Self::read_slice_checked::<u32>(&self.src, lo_i, len, "edge sources")?;
        let dst = Self::read_slice_checked::<u32>(&self.dst, lo_i, len, "edge destinations")?;
        for (i, (&s, &t)) in src.iter().zip(dst).enumerate() {
            visit(lo + i as u64, s, t)?;
        }
        Ok(())
    }
}
