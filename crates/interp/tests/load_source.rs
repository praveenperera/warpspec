use std::fs;
use warpspec_interp::{
    Limits, Options, Report, Stop, Verdict, check, check_source, load, load_source,
};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Safe\n";
const ROOT: &str = "---- MODULE M ----
VARIABLE x
Init == x = 0
Next == x' = 1
Safe == x = 0
====";

fn compare(
    case: &str,
    name: &str,
    src: &str,
    cfg: &str,
    companions: &[(&str, &str)],
) -> Result<Report, Stop> {
    let dir = std::env::temp_dir().join(format!("warpspec-source-{}-{case}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.tla"));
    let config = path.with_extension("cfg");
    fs::write(&path, src).unwrap();
    fs::write(&config, cfg).unwrap();
    let mut modules = Vec::new();
    for &(module, text) in companions {
        fs::write(dir.join(format!("{module}.tla")), text).unwrap();
        modules.push((module.to_owned(), text.to_owned()));
    }
    let opts = Options::default();
    let diagnostic = |stop| match stop {
        Stop::ConfigFile(kind, message) => Stop::ConfigFile(
            kind,
            message.replace(&config.display().to_string(), &format!("{name}.cfg")),
        ),
        other => other,
    };
    let file = load(&path, &config, &opts).map_err(diagnostic);
    let disk = check(&path, &config, &opts, Limits::default()).map_err(diagnostic);
    fs::remove_dir_all(dir).unwrap();
    let memory = load_source(name, src, cfg, &modules, &opts);
    assert_eq!(file.as_ref().err(), memory.as_ref().err());
    let result = check_source(name, src, cfg, &modules, &opts, Limits::default());
    assert_eq!(disk.as_ref().err(), result.as_ref().err());
    let disk = disk?;
    let result = result?;
    let file = file?;
    let memory = memory?;
    let deps = memory.source_deps();
    assert_eq!(file.source_deps().root_bytes, deps.root_bytes);
    assert_eq!(file.source_deps().cfg_bytes, deps.cfg_bytes);
    assert!(deps.files.is_empty() && deps.absent_paths.is_empty());
    let (a, b) = (file.resolved(), memory.resolved());
    assert_eq!(a.vars, b.vars);
    assert_eq!(a.fresh, b.fresh);
    assert_eq!(a.consts, b.consts);
    assert!(a.names.texts().eq(b.names.texts()));
    assert_eq!(a.ops.len(), b.ops.len());
    for (id, op) in a.ops.iter() {
        let other = &b.ops[id];
        assert_eq!(op.name, other.name);
        assert_eq!(op.params, other.params);
        assert_eq!(op.startup, other.startup);
        assert_eq!(op.least_level, other.least_level);
    }
    let mut stats = disk.stats;
    stats.seconds = result.stats.seconds;
    assert_eq!(stats, result.stats);
    assert_eq!(disk.verdict, result.verdict);
    assert_eq!(disk.trace, result.trace);
    assert_eq!(disk.prints, result.prints);
    Ok(result)
}

fn passed(report: Report, states: u64) {
    assert_eq!(report.verdict, Verdict::Passed);
    assert_eq!(
        (
            report.stats.generated,
            report.stats.distinct,
            report.stats.depth
        ),
        (states + 1, states, states)
    );
    assert!(report.trace.is_none());
}

#[test]
fn safety_and_counterexample() {
    let safe = ROOT.replace("Safe == x = 0", "Safe == x # 2");
    passed(compare("pass", "M", &safe, CFG, &[]).unwrap(), 2);
    let report = compare("violation", "M", ROOT, CFG, &[]).unwrap();
    assert_eq!(
        report.verdict,
        Verdict::Violated {
            invariant: "Safe".into()
        }
    );
    assert_eq!((report.stats.generated, report.stats.distinct), (2, 2));
    let trace = report.trace.unwrap();
    let states = trace.json["trace"].as_array().unwrap();
    assert_eq!(states.len(), 2);
    assert_eq!(states[0]["vars"]["x"], 0);
    assert_eq!(states[1]["vars"]["x"], 1);
}

#[test]
fn extends_and_substitution() {
    for (case, import, helper, value) in [
        ("extends", "EXTENDS Helper", "Value == 1", "Value"),
        (
            "instance",
            "H == INSTANCE Helper WITH N <- 1",
            "CONSTANT N\nValue == N",
            "H!Value",
        ),
    ] {
        let src = format!(
            "---- MODULE M ----\n{import}\nVARIABLE x\nInit == x = 0\nNext == x' = {value}\nSafe == x # 2\n===="
        );
        let module = format!("---- MODULE Helper ----\n{helper}\n====");
        passed(
            compare(case, "M", &src, CFG, &[("Helper", &module)]).unwrap(),
            2,
        );
    }
}

#[test]
fn local_modules_shadow_builtins() {
    let naturals = warpspec_syntax::standard_source("Naturals").unwrap();
    let modified = naturals.replace("a^b       == {a, b}", "a^b       == a");
    for (name, module) in [
        ("Naturals", modified.as_str()),
        ("TLAPS", "---- MODULE TLAPS ----\nASSUME TRUE\n===="),
    ] {
        let src = ROOT.replace("VARIABLE", &format!("EXTENDS {name}\nVARIABLE"));
        let stop = compare(name, "M", &src, CFG, &[(name, module)]).unwrap_err();
        assert!(matches!(stop, Stop::Unsupported(_)), "{stop:?}");
    }
    let src = ROOT.replace("VARIABLE", "EXTENDS Naturals\nVARIABLE");
    let local = format!("\\* local\n{naturals}");
    passed(
        compare(
            "comment",
            "M",
            &src,
            "INIT Init\nNEXT Next",
            &[("Naturals", &local)],
        )
        .unwrap(),
        2,
    );
}

#[test]
fn translated_algorithm() {
    let src = include_str!("../../pcal/tests/fixtures/expected/EmojiComment.tla");
    passed(
        compare("pcal", "EmojiComment", src, "SPECIFICATION Spec", &[]).unwrap(),
        3,
    );
}

#[test]
fn diagnostics() {
    assert!(matches!(
        compare("spec", "M", &ROOT.replace("x = 0", "x = Missing"), CFG, &[]),
        Err(Stop::Spec(_))
    ));
    assert!(matches!(
        compare("cfg", "M", ROOT, "INIT", &[]),
        Err(Stop::ConfigFile(..))
    ));
}
