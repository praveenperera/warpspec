//! Writes simulated behaviors to `PREFIX_<worker>_<n>` as TLA+ modules for `-simulate file=PREFIX`,
//! matching TLC's `SimulationWorker` trace-file format (worker-local filenames and collapsing
//! consecutive duplicate stuttering states).
//!
//! Uses the exact same SplitMix64 RNG (`mix`, `Rng::for_trace`, `Rng::below`, `Rng::pick`) as
//! `host/src/simulate.rs` so each written behavior `id` matches the states walked by the
//! simulation run for `(rng_seed, id)`.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use color_eyre::eyre::{Context, Result, eyre};
use warpspec_cranelift::StateBuf;

use crate::zero_rustc::code_cache::CodeCache;
use crate::zero_rustc::jit::{self, SimLoaded};

/// SplitMix64 output finalizer, matching `host/src/simulate.rs::mix`
fn mix(z: u64) -> u64 {
    let z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// SplitMix64 generator for one behavior's choices, matching `host/src/simulate.rs::Rng`
struct Rng(u64);

impl Rng {
    const GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;

    fn for_trace(seed: u64, id: u64) -> Self {
        Self(mix(seed) ^ mix(id.wrapping_add(Self::GAMMA)))
    }

    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(Self::GAMMA);
        mix(self.0)
    }

    fn below(&mut self, n: u64) -> u64 {
        let mut m = u128::from(self.next()) * u128::from(n);
        if (m as u64) < n {
            let threshold = n.wrapping_neg() % n;
            while (m as u64) < threshold {
                m = u128::from(self.next()) * u128::from(n);
            }
        }
        (m >> 64) as u64
    }

    fn pick(&mut self, n: usize) -> usize {
        (1..n).fold(0, |p, j| if self.below(j as u64 + 1) == 0 { j } else { p })
    }
}

/// Writes behaviors `0..traces_completed` of a simulation with `rng_seed` and `depth` to
/// `{prefix}_{worker}_{local_id}` as TLA+ modules, collapsing consecutive duplicate (stuttering)
/// states as TLC's `SimulationWorker` does
#[allow(clippy::too_many_arguments)]
pub fn write_behaviors(
    prefix: &Path,
    model_rs: &Path,
    description: &Path,
    code_cache: Option<&CodeCache>,
    rng_seed: u64,
    depth: u64,
    workers: u32,
    per_worker: u64,
    traces_completed: u64,
) -> Result<Vec<PathBuf>> {
    if traces_completed == 0 {
        return Ok(Vec::new());
    }
    let worker = warpspec_host::rt::Worker::default();
    let loaded = worker.scope(|| jit::load_for_sim(model_rs, description, code_cache))?;
    let init_count = loaded.init.len() / loaded.words;
    if init_count == 0 {
        return Ok(Vec::new());
    }

    let workers = u64::from(workers.max(1));
    let per_worker = per_worker.max(1);
    let mut written = Vec::with_capacity(usize::try_from(traces_completed).unwrap_or(1024));
    let mut buf = StateBuf::new(loaded.words);
    let mut path: Vec<Vec<u64>> = Vec::new();
    let var_names: Vec<String> = loaded.layout.var_names().map(ToOwned::to_owned).collect();

    for id in 0..traces_completed {
        path.clear();
        let mut rng = Rng::for_trace(rng_seed, id);
        let first_idx = rng.below(init_count as u64) as usize;
        let first = loaded.init[first_idx * loaded.words..(first_idx + 1) * loaded.words].to_vec();
        path.push(first);

        for _ in 0..depth {
            let cur = path.last().expect("behavior has at least one state");
            buf.clear();
            worker.set_level(Some(path.len() as u64));
            worker.scope(|| loaded.compiled.successors(cur, &mut buf));
            let kept: Vec<&[u64]> = buf.states().collect();
            if kept.is_empty() {
                break;
            }
            let picked = kept[rng.pick(kept.len())].to_vec();
            path.push(picked);
        }

        // Collapse consecutive identical (stuttering) states, matching TLC's `SimulationWorker`
        let mut deduped: Vec<&[u64]> = Vec::with_capacity(path.len());
        for st in &path {
            if deduped.last().is_none_or(|prev| *prev != st.as_slice()) {
                deduped.push(st.as_slice());
            }
        }

        let worker = (id / per_worker).min(workers - 1);
        let local_id = if worker < workers - 1 {
            id % per_worker
        } else {
            id - worker * per_worker
        };
        let file_path = trace_file_path(prefix, worker, local_id);
        let module_name = module_name_for(&file_path);
        let text = format_module(&module_name, &loaded, &var_names, &deduped)?;
        std::fs::write(&file_path, text)
            .wrap_err_with(|| format!("write simulated behavior to {}", file_path.display()))?;
        written.push(file_path);
    }

    Ok(written)
}

/// `{prefix}_{worker}_{id}` matching TLC's `SimulationWorker` file naming
pub fn trace_file_path(prefix: &Path, worker: u64, id: u64) -> PathBuf {
    let mut os = prefix.as_os_str().to_os_string();
    os.push(format!("_{worker}_{id}"));
    PathBuf::from(os)
}

/// Module name placed inside `---------------- MODULE <name> -----------------`: uses the file
/// name so paths containing directories still form valid TLA+ module headers
fn module_name_for(path: &Path) -> String {
    path.file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| path.display().to_string())
}

fn format_module(
    module_name: &str,
    loaded: &SimLoaded,
    var_names: &[String],
    states: &[&[u64]],
) -> Result<String> {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "---------------- MODULE {module_name} -----------------"
    );
    for (idx, st) in states.iter().enumerate() {
        let state_num = idx + 1;
        if idx == 0 {
            let _ = writeln!(out, "\\* <Initial predicate>");
        } else {
            let _ = writeln!(out, "\\* <Next>");
        }
        let _ = writeln!(out, "STATE_{state_num} == ");
        for (var_idx, var_name) in var_names.iter().enumerate() {
            let val = match loaded.hosts.arena.as_deref() {
                Some(a) => loaded
                    .layout
                    .decode_var_with(st, var_idx, &|x| jit::arena_val(a.get(), x)),
                None => loaded.layout.decode_var(st, var_idx),
            }
            .ok_or_else(|| eyre!("decode variable {var_name} in simulated behavior"))?;
            let mut rendered = String::new();
            val.write_tla(&mut rendered)
                .map_err(|e| eyre!("format variable {var_name}: {e}"))?;
            if var_names.len() == 1 {
                let _ = writeln!(out, "{var_name} = {rendered}");
            } else {
                let _ = writeln!(out, "/\\ {var_name} = {rendered}");
            }
        }
        out.push_str("\n\n");
    }
    let _ = writeln!(out, "=================================================");
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trace_file_path_appends_worker_and_index() {
        assert_eq!(
            trace_file_path(Path::new("/tmp/sim"), 0, 0),
            PathBuf::from("/tmp/sim_0_0")
        );
        assert_eq!(
            trace_file_path(Path::new("tr"), 1, 3),
            PathBuf::from("tr_1_3")
        );
        assert_eq!(module_name_for(Path::new("/tmp/sim_0_2")), "sim_0_2");
    }
}
