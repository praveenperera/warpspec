//! The FuzzTLA adapter end to end: real `warpspec check` runs on small specs whose TLC
//! results are known, and the classification of a corpus FuzzTLA wrote

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;
use std::time::Duration;

use xtask::fuzz::adapter::{self, AdapterOpts, Outcome, Refusal, TlcViolation, WarpspecBin};
use xtask::fuzz::corpus::{Basis, Class, Corpus, Mismatch, Verdict, archived_check, classify};

fn fixtures() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/fuzz")
}

/// A release warpspec from this checkout, or `$WARPSPEC_BIN`
fn warpspec() -> &'static Path {
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        if let Some(bin) = std::env::var_os("WARPSPEC_BIN") {
            return PathBuf::from(bin);
        }
        let repo = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let target = repo.join("target");
        let status = Command::new(std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into()))
            .args([
                "build",
                "--locked",
                "--release",
                "--quiet",
                "-p",
                "warpspec",
            ])
            .arg("--manifest-path")
            .arg(repo.join("Cargo.toml"))
            .arg("--target-dir")
            .arg(&target)
            .status()
            .expect("run cargo build for warpspec");
        assert!(status.success(), "building warpspec failed");
        target.join("release/warpspec")
    })
}

/// Runs the adapter on a copy of `<dir>/<name>.tla` and its cfg, as FuzzTLA would on its
/// scratch copy
fn check(dir: &str, name: &str) -> Outcome {
    check_archived(dir, name, None)
}

fn check_archived(dir: &str, name: &str, archive: Option<&Path>) -> Outcome {
    let cfg = std::fs::read_to_string(fixtures().join(dir).join(format!("{name}.cfg"))).unwrap();
    check_cfg(dir, name, &cfg, archive)
}

/// Runs the adapter on a copy of `<dir>/<name>.tla` under `cfg`
fn check_cfg(dir: &str, name: &str, cfg: &str, archive: Option<&Path>) -> Outcome {
    let scratch = tempfile::tempdir().unwrap();
    std::fs::copy(
        fixtures().join(dir).join(format!("{name}.tla")),
        scratch.path().join(format!("{name}.tla")),
    )
    .unwrap();
    std::fs::write(scratch.path().join(format!("{name}.cfg")), cfg).unwrap();
    let opts = AdapterOpts {
        warpspec: WarpspecBin::resolve(warpspec()).unwrap(),
        cache_dir: xtask::util::cache_dir().unwrap().join("fuzz-test-cache"),
        timeout: Duration::from_secs(300),
        archive: archive.map(Path::to_path_buf),
    };
    let module = scratch.path().join(format!("{name}.tla"));
    adapter::check(&opts, &module.with_extension("cfg"), &module).unwrap()
}

#[test]
fn both_adapters_classify_real_backend_and_finalizer_refusals() {
    use xtask::fuzz::oracle::{self, CpuBackend, Unanswered};

    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Refusal.tla");
    let cfg = spec.with_extension("cfg");
    std::fs::write(
        &spec,
        r#"---- MODULE Refusal ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
View == x
Merge == x \div 2
Seen == x = 1
Post == TLCGet("config").seed >= 0
Draw == x < RandomElement(3..5) /\ x' = x + 1
====
"#,
    )
    .unwrap();
    for (next, option, flags, backend) in [
        // a depth-first search stops once the view merges two states
        ("Next", "VIEW Merge", &["--dfid", "2"][..], CpuBackend::Jit),
        ("Next", "VIEW Merge", &["--dfid", "2"], CpuBackend::Interp),
        ("Next", "VIEW View", &["--simulate"], CpuBackend::Jit),
        ("Next", "POSTCONDITION Post", &[], CpuBackend::Jit),
        (
            "Next",
            "_POSSIBLE Seen",
            &["--slots", "16"],
            CpuBackend::Jit,
        ),
        ("Next", "_POSSIBLE Seen", &["--dfid", "2"], CpuBackend::Jit),
        ("Next", "", &["--compact", "16"], CpuBackend::Interp),
        ("Draw", "", &[], CpuBackend::Interp),
    ] {
        std::fs::write(
            &cfg,
            format!("INIT Init\nNEXT {next}\n{option}\nCHECK_DEADLOCK FALSE\n"),
        )
        .unwrap();
        let out = Command::new(warpspec())
            .arg("check")
            .arg(&spec)
            .arg(&cfg)
            .args(["--cpu", "--cpu-backend", backend.name(), "--json"])
            .args(flags)
            .env("WARPSPEC_CACHE_DIR", dir.path().join("cache"))
            .output()
            .unwrap();
        let report = String::from_utf8(out.stdout).unwrap();
        assert_eq!(
            out.status.code(),
            Some(1),
            "{flags:?}: {report} {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            matches!(
                Outcome::from_report(&report, Some(1)),
                Outcome::Refused {
                    reason: Refusal::Unsupported,
                    ..
                }
            ),
            "{flags:?}: {report}"
        );
        assert_eq!(
            oracle::parse_warpspec(&report, Some(1), backend).outcome,
            oracle::Outcome::Unanswered(Unanswered::Backend),
            "{flags:?}: {report}"
        );
    }
}

#[test]
fn adapter_gives_tlc_verdicts() {
    // TLC (tools/tla2tools.jar, -deadlock): 4 generated, 4 distinct
    let pass = check("specs", "Counter");
    assert_eq!(
        pass,
        Outcome::Passed {
            generated: 4,
            distinct: 4
        }
    );
    assert_eq!(pass.exit_code(), 0);
    assert!(
        pass.render()
            .contains("\n4 states generated, 4 distinct states found, 0 states left on queue.\n")
    );

    let safety = check("specs", "Safety");
    assert!(
        matches!(&safety, Outcome::Counterexample { exit: TlcViolation::Safety, what } if what == "Inv"),
        "{safety:?}"
    );
    assert_eq!(safety.exit_code(), 12);

    let liveness = check("specs", "Liveness");
    assert!(
        matches!(
            liveness,
            Outcome::Counterexample {
                exit: TlcViolation::Liveness,
                ..
            }
        ),
        "{liveness:?}"
    );
    assert_eq!(liveness.exit_code(), 13);

    // TLC exits 255 on division by zero. The adapter keeps that diagnostic but sends
    // stock FuzzTLA its evaluation status, since it accepts 255 only for oversized literals
    let eval = check("specs", "EvalError");
    assert_eq!(
        eval,
        Outcome::EvalError {
            exit: 255,
            message: r"The second argument of \div is 0.".into(),
        }
    );
    assert_eq!(eval.exit_code(), 75);

    // `f[2]` outside f's domain is TLC's own evaluation error computing a successor: exit 75
    let domain = check("specs", "DomainError");
    assert_eq!(
        domain,
        Outcome::EvalError {
            exit: 75,
            message: "Attempted to apply function: (0 :> 0 @@ 1 :> 1) to argument 2, which is not in the domain of the function.".into(),
        }
    );
    assert_eq!(domain.exit_code(), 75);

    // TLC exits 76: an invariant whose evaluation fails is TLC's failure
    let inv = check("specs", "InvError");
    assert!(
        matches!(inv, Outcome::EvalError { exit: 76, .. }),
        "{inv:?}"
    );

    let assume = check("specs", "Assume");
    assert!(
        matches!(
            assume,
            Outcome::Counterexample {
                exit: TlcViolation::Assumption,
                ..
            }
        ),
        "{assume:?}"
    );
    assert_eq!(assume.exit_code(), 10);

    // TLC (-deadlock): 4 generated, 4 distinct; the generator parses labels as SANY does
    let label = check("specs", "Label");
    assert_eq!(
        label,
        Outcome::Passed {
            generated: 4,
            distinct: 4
        }
    );

    // TLC passes with 4 distinct states; warpspec's generator declines RandomElement, which
    // must stay a refusal
    let refused = check("specs", "Refused");
    assert!(
        matches!(&refused, Outcome::Refused { reason: Refusal::Unsupported, message } if message.contains("RandomElement")),
        "{refused:?}"
    );
    assert_eq!(refused.exit_code(), adapter::EXIT_REFUSED);
    assert!(!refused.render().contains("states found"));

    // the compiled backend caps function domains at 64 keys, so automatic selection answers
    // on the interpreter while an explicit compiler request refuses cleanly
    let encoding = check("specs", "Encoding");
    assert_eq!(
        encoding,
        Outcome::Passed {
            generated: 2,
            distinct: 1
        }
    );
    let forced = |name: &str| {
        let scratch = tempfile::tempdir().unwrap();
        let module = scratch.path().join(format!("{name}.tla"));
        let fixture = fixtures().join("specs").join(name);
        std::fs::copy(fixture.with_extension("tla"), &module).unwrap();
        std::fs::copy(fixture.with_extension("cfg"), module.with_extension("cfg")).unwrap();
        let out = Command::new(warpspec())
            .arg("check")
            .arg(&module)
            .args(["--json", "--cpu", "--cpu-backend", "jit"])
            .output()
            .unwrap();
        Outcome::from_report(&String::from_utf8_lossy(&out.stdout), out.status.code())
    };
    let encoding_forced = forced("Encoding");
    assert!(
        matches!(
            encoding_forced,
            Outcome::Refused {
                reason: Refusal::Unsupported,
                ref message
            } if message.contains("more than 64 values of one kind")
        ),
        "{encoding_forced:?}"
    );
    assert_eq!(encoding_forced.exit_code(), adapter::EXIT_REFUSED);

    // action properties now compile on JIT as well as running on automatic selection
    let forced_prop = Outcome::Passed {
        generated: 4,
        distinct: 4,
    };
    assert_eq!(check("specs", "Forced"), forced_prop);
    assert_eq!(forced("Forced"), forced_prop);

    // TLC finds Inv violated in the initial state; warpspec once tightened x's range to Inv's
    // bound and stopped on Init's own value, which the adapter files as an encoding stop
    let init = check("specs", "InitFit");
    assert_eq!(
        init,
        Outcome::Counterexample {
            exit: TlcViolation::Safety,
            what: "Inv".into()
        }
    );
    assert_eq!(init.exit_code(), 12);

    // a module FuzzTLA generated, on which TLC found 15 generated and 7 distinct states
    let archive = tempfile::tempdir().unwrap();
    assert_eq!(
        check_archived("generated", "FuzzInput", Some(archive.path())),
        Outcome::Passed {
            generated: 15,
            distinct: 7
        }
    );
    // the archive keeps the module and the cfg warpspec checked, under the module's digest
    // and the cfg's, with the verdict FuzzTLA records
    let module = std::fs::read_to_string(fixtures().join("generated/FuzzInput.tla")).unwrap();
    let checked = "SPECIFICATION Spec\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let kept = archive
        .path()
        .join(adapter::archive_key(&module))
        .join(adapter::cfg_key(checked));
    assert_eq!(
        std::fs::read_to_string(kept.join("FuzzInput.tla")).unwrap(),
        module
    );
    assert_eq!(
        std::fs::read_to_string(kept.join("FuzzInput.cfg")).unwrap(),
        checked
    );
    assert_eq!(
        std::fs::read_to_string(kept.join(adapter::ARCHIVED_VERDICT)).unwrap(),
        "pass"
    );
}

#[test]
fn one_module_under_two_cfgs_keeps_both_checks() {
    // FuzzTLA names the property only for a module generated with one, so the same module
    // text can be checked with and without it
    let archive = tempfile::tempdir().unwrap();
    let with_prop = "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\n";
    let without = "SPECIFICATION Spec\nINVARIANT Inv\n";
    // TLC: exit 13 with the property; a pass with 4 distinct states without it
    assert!(matches!(
        check_cfg("specs", "Liveness", with_prop, Some(archive.path())),
        Outcome::Counterexample {
            exit: TlcViolation::Liveness,
            ..
        }
    ));
    assert!(matches!(
        check_cfg("specs", "Liveness", without, Some(archive.path())),
        Outcome::Passed { distinct: 4, .. }
    ));
    let module = std::fs::read_to_string(fixtures().join("specs/Liveness.tla")).unwrap();
    let dir = archive.path().join(adapter::archive_key(&module));
    let cfg = |verdict| {
        let found = archived_check(&dir, Some(verdict)).unwrap();
        std::fs::read_to_string(found.join("FuzzInput.cfg")).unwrap()
    };
    assert_eq!(
        cfg(Verdict::Counterexample),
        format!("{with_prop}CHECK_DEADLOCK FALSE\n")
    );
    assert_eq!(
        cfg(Verdict::Pass),
        format!("{without}CHECK_DEADLOCK FALSE\n")
    );
}

/// Runs `adapter::check_tlc` on a copy of `<dir>/<name>.tla` and its cfg
fn check_tlc_fixture(dir: &str, name: &str) -> Outcome {
    let scratch = tempfile::tempdir().unwrap();
    std::fs::copy(
        fixtures().join(dir).join(format!("{name}.tla")),
        scratch.path().join(format!("{name}.tla")),
    )
    .unwrap();
    std::fs::copy(
        fixtures().join(dir).join(format!("{name}.cfg")),
        scratch.path().join(format!("{name}.cfg")),
    )
    .unwrap();
    let opts = AdapterOpts {
        warpspec: WarpspecBin::resolve(warpspec()).unwrap(),
        cache_dir: xtask::util::cache_dir().unwrap().join("fuzz-test-cache"),
        timeout: Duration::from_secs(300),
        archive: None,
    };
    let module = scratch.path().join(format!("{name}.tla"));
    adapter::check_tlc(
        &opts,
        &module.with_extension("cfg"),
        &module,
        adapter::TlcSeedOpts::default(),
    )
    .unwrap()
}

#[test]
fn tlc_adapter_gives_tlc_verdicts() {
    assert_eq!(
        check_tlc_fixture("specs", "Counter"),
        Outcome::Passed {
            generated: 4,
            distinct: 4
        }
    );
    assert!(matches!(
        check_tlc_fixture("specs", "Safety"),
        Outcome::Counterexample {
            exit: TlcViolation::Safety,
            ref what
        } if what == "Inv"
    ));
    assert!(matches!(
        check_tlc_fixture("specs", "Liveness"),
        Outcome::Counterexample {
            exit: TlcViolation::Liveness,
            ..
        }
    ));
    assert!(matches!(
        check_tlc_fixture("specs", "Assume"),
        Outcome::Counterexample {
            exit: TlcViolation::Assumption,
            ..
        }
    ));
    assert!(matches!(
        check_tlc_fixture("specs", "Refused"),
        Outcome::Refused {
            reason: Refusal::Unsupported,
            ..
        }
    ));
    assert_eq!(
        check_tlc_fixture("generated", "FuzzInput"),
        Outcome::Passed {
            generated: 15,
            distinct: 7
        }
    );
}

#[test]
fn corpus_entries_classify_against_tlc() {
    let corpus = Corpus::read(&fixtures().join("entries")).unwrap();
    let class = |prefix: &str| {
        let e = corpus
            .entries
            .iter()
            .find(|e| e.hash.starts_with(prefix))
            .unwrap_or_else(|| panic!("no entry {prefix}"));
        classify(e)
    };
    assert_eq!(corpus.entries.len(), 3);
    // TLC and warpspec pass with 7 distinct states each
    assert_eq!(class("effe6efb"), Class::Agree(Basis::States));
    // warpspec's refusal sits in 02gen-crash, with TLC's fail in 02tlc-fail
    assert_eq!(class("357e227b"), Class::Refused(Refusal::Unsupported));
    // TLC rejects `Prop == FALSE` where warpspec reports the violation
    assert_eq!(
        class("6a93c60e"),
        Class::Disagree(Mismatch::Verdict {
            tlc: Verdict::Fail,
            warpspec: Verdict::Counterexample,
            tlc_says: "150 The property of Prop is equal to FALSE".into(),
        })
    );
}
