//! One corpus model's walk of Init against its listing; run by hand over the corpus

use std::collections::HashMap;
use std::ops::ControlFlow;
use std::path::Path;
use std::time::Instant;

use warpspec_abi::initial::{InitialEnd, InitialFault, InitialJudgment};
use warpspec_cranelift::Hosts;
use warpspec_cranelift::initial::InitialModel;
use warpspec_gen::pipeline::core_ir::verify_core;
use warpspec_gen::pipeline::lower::init::{InitEnd, InitStage};
use warpspec_gen::pipeline::lower::{init_states, lower_raw};
use warpspec_gen::pipeline::passes::{analyze, specialize};
use warpspec_gen::pipeline::schema::infer_schema;
use warpspec_gen::pipeline::types::CompiledArtifact;
use warpspec_gen::pipeline::{CompileOptions, CompileRequest, CompileTarget, EffectGrant};
use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};

fn survey(spec: &Path, cfg: &Path) -> String {
    let started = startup(
        spec,
        cfg,
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| match outcome {
            StartupOutcome::Ready(ready) => Ok(Some(
                ready.snapshot().cloned().map_err(|e| format!("{e:?}")),
            )),
            StartupOutcome::Settled(_) => Ok(None),
        },
    );
    let snapshot = match started {
        Ok(Some(Ok(s))) => s,
        Ok(Some(Err(e))) => return format!("SNAPSHOT\t{e}"),
        Ok(None) => return "SETTLED".into(),
        Err(e) => return format!("STARTUP\t{e:?}"),
    };
    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime));
    let input = match snapshot.compiler_input(request) {
        Ok(i) => i,
        Err(e) => return format!("INPUT\t{e:?}"),
    };
    let t = Instant::now();
    let front_end = || -> Result<_, Box<dyn std::error::Error>> {
        let layout = infer_schema(analyze(&input, CompileOptions::default())?)?;
        Ok(verify_core(specialize(layout)?)?)
    };
    let core = match front_end() {
        Ok(c) => c,
        Err(e) => return format!("DECLINED\t{e:?}"),
    };
    let front = t.elapsed();
    if let Err(why) = &core.program().initial {
        return format!("NOWALK\t{front:?}\t{why:?}");
    }
    let listed = match init_states(&core) {
        Ok(l) => l,
        Err(e) => return format!("UNLISTED\t{front:?}\t{e:?}"),
    };
    let t = Instant::now();
    let (m, _) = match lower_raw(&core) {
        Ok(m) => m,
        Err(e) => return format!("LOWER\t{front:?}\t{e:?}"),
    };
    let CompiledArtifact::Verdict(m) = m else {
        return "PROBE".into();
    };
    let lower = t.elapsed();
    let native = match InitialModel::compile(&m, &Hosts::default()) {
        Ok(Some(n)) => n,
        Ok(None) => return "NOFN".into(),
        Err(e) => return format!("NATIVE\t{front:?}\t{e:?}"),
    };
    let mut expected: HashMap<u32, (Vec<u64>, &str)> = (listed.at.iter())
        .zip(listed.kept())
        .map(|(at, w)| (*at, (w.to_vec(), "keep")))
        .collect();
    for p in &listed.pruned {
        expected.insert(p.at, (p.words.clone().unwrap_or_default(), "prune"));
    }
    let sites = &core.program().sites;
    let text = |f: &InitialFault| {
        let s = f.site.map(|s| &sites[s as usize]);
        format!("{:?} {:?}", f.kind, s.map(|s| (&s.label, s.expr)))
    };
    let want = match &listed.end {
        InitEnd::Complete => "complete".to_string(),
        InitEnd::Fault(f) => {
            let t = text(&InitialFault {
                kind: f.fault,
                site: Some(f.site.0),
            });
            match &f.stage {
                InitStage::Init => t,
                InitStage::Constraint { index, state } => {
                    expected.insert(f.after, (state.clone(), "fault"));
                    format!("constraint {index}: {t}")
                }
            }
        }
        InitEnd::View { .. } => "view".into(),
    };
    let (mut n, mut bad, mut stop) = (0u32, None, None);
    let words = m.meta.words as usize;
    let t = Instant::now();
    let end = native
        .walk(256, &mut |states| {
            for s in states.chunks_exact(words.max(1)) {
                let (said, fault) = match native.judge(s).unwrap() {
                    InitialJudgment::Keep => ("keep", None),
                    InitialJudgment::Prune => ("prune", None),
                    InitialJudgment::Fault { index, fault } => (
                        "fault",
                        Some(format!("constraint {index}: {}", text(&fault))),
                    ),
                };
                match expected.get(&n) {
                    Some((w, j)) if *j == said && (w == s || (w.is_empty() && said == "prune")) => {
                    }
                    other => {
                        bad = Some(format!("state {n}: {said} {s:?}, listed {other:?}"));
                        return ControlFlow::Break(());
                    }
                }
                n += 1;
                if fault.is_some() {
                    stop = fault;
                    return ControlFlow::Break(());
                }
            }
            ControlFlow::Continue(())
        })
        .unwrap();
    let walk = t.elapsed();
    if let Some(bad) = bad {
        return format!("DIFFERS\t{bad}");
    }
    let got = match (stop, end) {
        (Some(f), _) => f,
        (None, InitialEnd::Complete) => "complete".into(),
        (None, InitialEnd::Fault(f)) => text(&f),
        (None, InitialEnd::Stopped) => "stopped".into(),
    };
    if want == "view" {
        return format!("VIEW\t{n} walked, {} listed", expected.len());
    }
    match got == want && n as usize == expected.len() {
        true => format!("OK\t{n}\t{front:?}\t{lower:?}\t{walk:?}\t{got}"),
        false => format!("ENDS\t{n} {got}\tlisted {} {want}", expected.len()),
    }
}

#[test]
#[ignore = "takes one model from INIT_MODEL"]
fn a_models_init_walks_as_listed() {
    let model = std::env::var("INIT_MODEL").unwrap();
    let (spec, cfg) = model.split_once('\t').unwrap();
    let (spec, cfg) = (spec.to_owned(), cfg.to_owned());
    let said = std::thread::Builder::new()
        .stack_size(1 << 28)
        .spawn(move || {
            format!(
                "{spec}\t{cfg}\t{}",
                survey(Path::new(&spec), Path::new(&cfg))
            )
        })
        .unwrap()
        .join()
        .unwrap();
    println!("SURVEY\t{}", said.replace('\n', " "));
}
