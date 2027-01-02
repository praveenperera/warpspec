//! The constants a runner reads beside the code, and the initial states as runs of words

use std::collections::HashSet;
use std::fmt::Write as _;

use super::R;
use super::literal::rust_str_lit;
use crate::ir::{Module, Particle, Tableau};

/// The most initial states `INIT` lists one by one; past this it is written as runs
const INIT_LISTED: usize = 1 << 16;

/// Extra runner-only metadata slices emitted beside the shared module metadata constants
#[cfg(feature = "runner")]
pub(super) struct RunnerMeta<'a> {
    pub(super) var_names: Vec<&'a str>,
    pub(super) slot_names: &'a [String],
}

#[cfg(not(feature = "runner"))]
pub(super) struct RunnerMeta<'a> {
    _phantom: std::marker::PhantomData<&'a ()>,
}

/// `states` as runs `(first, step, n)`, in order: the `n` states from `first` on, each `step`
/// past the one before it, word by word with wrapping
fn init_runs(states: &[Vec<u64>]) -> Vec<(&[u64], Vec<u64>, u64)> {
    let mut runs = Vec::new();
    let mut i = 0;
    while i < states.len() {
        let first = &states[i];
        let step: Vec<u64> = match states.get(i + 1) {
            Some(next) => next
                .iter()
                .zip(first)
                .map(|(b, a)| b.wrapping_sub(*a))
                .collect(),
            None => vec![0; first.len()],
        };
        let mut n = 1;
        while let Some(s) = states.get(i + n)
            && s.iter()
                .zip(&states[i + n - 1])
                .zip(&step)
                .all(|((b, a), d)| b.wrapping_sub(*a) == *d)
        {
            n += 1;
        }
        runs.push((first.as_slice(), step, n as u64));
        i += n;
    }
    runs
}

/// `INIT`: Init's states that satisfy the CONSTRAINT, listed, or as runs past [`INIT_LISTED`]
fn emit_init(m: &Module, out: &mut String) -> R<()> {
    let w = usize::try_from(m.meta.words).map_err(|_| "meta.words does not fit usize")?;
    if w == 0 || !m.meta.init.len().is_multiple_of(w) {
        return Err(format!(
            "meta.init length {} is not a multiple of meta.words {}",
            m.meta.init.len(),
            m.meta.words
        ));
    }
    let words = |s: &[u64]| {
        s.iter()
            .map(|x| format!("{x:#x}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let states: Vec<Vec<u64>> = m.meta.init.chunks(w).map(<[u64]>::to_vec).collect();
    // millions of initial states listed one per line would be too much code to compile, while
    // the states a product of ranges lists step through its last range a word at a time
    if states.len() > INIT_LISTED {
        out.push_str("/// Init's states that satisfy the CONSTRAINT, too many to list: each run `(first, step, n)`\n/// stands for the `n` states `first + i * step`, word by word with wrapping, for `i` in `0..n`\npub const INIT: &[(State, State, u64)] = &[\n");
        for (first, step, n) in init_runs(&states) {
            writeln!(out, "    ([{}], [{}], {n}),", words(first), words(&step)).unwrap();
        }
    } else {
        writeln!(
            out,
            "/// Init's states that satisfy the CONSTRAINT\npub const INIT: [State; {}] = [",
            states.len()
        )
        .unwrap();
        for s in &states {
            writeln!(out, "    [{}],", words(s)).unwrap();
        }
    }
    out.push_str("];\n");
    Ok(())
}

/// Single owner of the metadata constants emitted from `m.meta` for both standalone modules and
/// runner files, skipping any constant already defined in `existing`
pub(super) fn emit_meta_consts(
    m: &Module,
    existing: &HashSet<&str>,
    runner: Option<&RunnerMeta<'_>>,
    out: &mut String,
) -> R<()> {
    let meta = &m.meta;
    let w = usize::try_from(meta.words).map_err(|_| "meta.words does not fit usize")?;
    let mut put = |name: &str, doc: &str, ty: &str, val: String| {
        if !existing.contains(name) {
            writeln!(out, "/// {doc}\npub const {name}: {ty} = {val};").unwrap();
        }
    };
    let strs = |xs: &mut dyn Iterator<Item = &str>| {
        format!("&[{}]", xs.map(rust_str_lit).collect::<Vec<_>>().join(", "))
    };
    let nums = |xs: &[u32]| {
        format!(
            "&[{}]",
            xs.iter().map(u32::to_string).collect::<Vec<_>>().join(", ")
        )
    };
    if runner.is_none() {
        put("W", "State width in 64-bit words", "usize", w.to_string());
    }
    put(
        "INIT_GENERATED",
        "Init's states as TLC counts them generated, before the CONSTRAINT",
        "u64",
        meta.init_generated.to_string(),
    );
    put(
        "CHECK_DEADLOCK",
        "The cfg's CHECK_DEADLOCK",
        "bool",
        meta.check_deadlock.to_string(),
    );
    put(
        "SYMMETRY",
        "Whether `fingerprint` reduces by the cfg's SYMMETRY",
        "bool",
        meta.symmetry.to_string(),
    );
    put(
        "VIEW",
        "Whether the cfg's VIEW fingerprints the states, so one fingerprint can stand for several",
        "bool",
        meta.view.to_string(),
    );
    put(
        "INIT_ERROR",
        "Whether TLC stops with an error evaluating the VIEW of the initial state after the last of `INIT`",
        "bool",
        meta.view_init_error().to_string(),
    );
    put(
        "INV_EVAL_ERROR",
        "The flag an invariant code carries when evaluating it raised TLC's error",
        "u32",
        meta.inv_eval_error.to_string(),
    );
    put(
        "INV_OVERFLOW",
        "The flag an invariant code carries when it gave a value outside the encoding",
        "u32",
        meta.inv_overflow.to_string(),
    );
    put(
        "INV_ONE_CODE",
        "Whether `invariants_hold` fails with one code only",
        "bool",
        meta.inv_one_code.to_string(),
    );
    put(
        "HAS_PRUNED_CHECKS",
        "Whether CONSTRAINT or ACTION_CONSTRAINT prunes states TLC still checks",
        "bool",
        meta.checks.needs_pruned_checks().to_string(),
    );
    if meta.dense_key_bits != 0 {
        put(
            "DENSE_KEY_BITS",
            "Used bits of the one packed word that is each state's own key",
            "u32",
            meta.dense_key_bits.to_string(),
        );
    }
    let (eval, constraint) = match &meta.init_stop {
        Some(
            crate::ir::InitStop::Eval(why) | crate::ir::InitStop::Generation { message: why, .. },
        ) => (why.to_string(), None),
        Some(crate::ir::InitStop::Constraint(why)) => (String::new(), Some(why.to_string())),
        Some(crate::ir::InitStop::View) | None => (String::new(), None),
    };
    put(
        "INIT_EVAL_ERROR",
        "TLC's error the branch of Init after the last of `INIT` raises, or empty where none does",
        "&str",
        rust_str_lit(&eval),
    );
    if let Some(why) = constraint {
        put(
            "INIT_CONSTRAINT_ERROR",
            "TLC's error evaluating a CONSTRAINT on the initial state after the last of `INIT`",
            "&str",
            rust_str_lit(&why),
        );
    }
    put(
        "INVARIANT_NAMES",
        "The cfg's INVARIANTs, then its `[]P` PROPERTIES, in the order `invariants_hold` checks them",
        "&[&str]",
        strs(&mut meta.invariant_names.iter().map(String::as_str)),
    );
    #[cfg(feature = "runner")]
    if let Some(r) = runner {
        put(
            "VAR_NAMES",
            "The state variables, in the order `trace::var` numbers them",
            "&[&str]",
            strs(&mut r.var_names.iter().copied()),
        );
        put(
            "SLOT_NAMES",
            "The TLC action each slot belongs to, which a counterexample prints as its operator",
            "&[&str]",
            strs(&mut r.slot_names.iter().map(String::as_str)),
        );
        put(
            "TLC_ACTION_IDS",
            "Ordered TLC action index of each slot",
            "&[u32]",
            nums(&meta.tlc_action_ids),
        );
    }
    let codes = meta.checks.pruned_codes();
    put(
        "INIT_PRUNED",
        "Init's states the CONSTRAINT prunes that fail a check TLC still makes on them, one code each",
        "&[u32]",
        nums(codes.map_or(&[], |codes| &codes.init)),
    );
    put(
        "INIT_AT",
        "The place in Init's order of each of `INIT`'s states, then of each `INIT_PRUNED` entry; empty when the places are the states' own indices",
        "&[u32]",
        nums(&meta.init_at),
    );
    if runner.is_none()
        && let Some(codes) = codes
    {
        if codes.property != 0 {
            put(
                "PRUNED_PROPERTY",
                "Pruned-state code flag for a temporal property check",
                "u32",
                codes.property.to_string(),
            );
        }
        if codes.truncated != 0 {
            put(
                "PRUNED_TRUNCATED",
                "Pruned-state code sentinel when too many pruned failures occurred",
                "u32",
                codes.truncated.to_string(),
            );
        }
    }
    if meta.runtime || (runner.is_none() && (meta.one_worker || meta.prints)) {
        put(
            "RT_ONE_WORKER",
            "Whether the search runs on one worker, as the model writes TLC's registers or draws as it searches",
            "bool",
            meta.one_worker.to_string(),
        );
        put(
            "RT_PRINTS",
            "Whether the model prints as it searches, so one worker checks in TLC's order",
            "bool",
            meta.prints.to_string(),
        );
        if runner.is_some() {
            let recovery = match &meta.recovery {
                Some(r) => format!(
                    "Some(({}, {}, {}, ({}, {})))",
                    r.seeds,
                    r.init_reads,
                    nums(&r.through),
                    r.checks.constraints,
                    r.checks.invariants
                ),
                None => "None".into(),
            };
            put(
                "RT_RECOVERY",
                "Effects evaluated again when TLC recovers a behavior",
                "Option<(usize, bool, &[u32], (bool, bool))>",
                recovery,
            );
            if let Some(r) = meta.recovery.as_ref().and_then(|r| r.revisits.as_ref()) {
                let particle = |p: &Particle| {
                    let (literals, next) = (nums(&p.literals), nums(&p.next));
                    format!("({literals}, {}, {next}, {})", p.blocked, p.accepting)
                };
                let tableau = |t: &Tableau| {
                    let particles: Vec<String> = t.particles.iter().map(particle).collect();
                    format!("({}, {}, &[{}])", t.init, t.safety, particles.join(", "))
                };
                let tableaux: Vec<String> = r.tableaux.iter().map(tableau).collect();
                put(
                    "RT_REVISITS",
                    "What decides which states TLC's temporal checks expand again",
                    "Option<(&[i64], &[(usize, bool, &[(&[u32], bool, &[u32], bool)])])>",
                    format!("Some((&{:?}, &[{}]))", r.counters, tableaux.join(", ")),
                );
            }
        }
    }
    if !existing.contains("INIT") {
        emit_init(m, out)?;
    }
    Ok(())
}
