//! Java system properties: warpspec evaluates `\cdot` as TLC does only when run with
//! `-Dtlc2.tool.impl.Tool.cdot=true`, as `tlaplus/Examples` runs it, so `TLCGet` of that
//! key once answered the bare key, TLC's answer without the property, and failed the ASSUME
//! `MCCRDT` and `MCReplicatedLog` guard their `\cdot` with. It now reads the property of
//! the TLC run warpspec matches, and any other `-D` key still reads as the key. `warpspec
//! java` once skipped the `-D` options of the command line it stands in for, so
//! `-Dtlc2.tool.impl.Tool.cdot=false` still read `"true"` and passed an invariant TLC fails

use std::path::Path;
use std::process::{Command, Output};

use crate::evaluation_order::{Decline, assert_declined, forces_compiled};
use crate::gen_error_class::{Answer, EVERY_BACKEND};
use crate::harness::{SelectCpu, cache_dir, counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

/// TLC run with `-Dtlc2.tool.impl.Tool.cdot=true` passes both ASSUMEs: 5 generated, 3
/// distinct, depth 3
const SPEC: &str = "---- MODULE Cdot ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME TLCGet(\"-Dtlc2.tool.impl.Tool.cdot\") = \"true\"
ASSUME TLCGet(\"-Dno.such.property\") = \"-Dno.such.property\"
Init == x = 0
A == x < 3 /\\ x' = x + 1
B == x' = x + 1
Next == A \\cdot B
====
";

#[test]
fn tlcget_reads_the_cdot_property_of_the_tlc_run_warpspec_matches() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "Cdot",
        SPEC,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in EVERY_BACKEND {
        let out = run(&[
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (3, 5, 3), "{backend}: {v}");
    }
}

/// `Cdot` without its ASSUMEs, so nothing stops the run before Next composes
const BARE: &str = "---- MODULE Bare ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x < 3 /\\ x' = x + 1
B == x' = x + 1
Next == A \\cdot B
====
";

/// `warpspec java JVM_ARGS -cp tla2tools.jar tlc2.TLC -workers 1 SPEC` in `dir` on `backend`
fn java(dir: &Path, backend: &str, jvm: &[&str], spec: &str) -> Output {
    java_with(dir, backend, jvm, spec, &[])
}

/// `java` with the environment variables `env` set
fn java_with(dir: &Path, backend: &str, jvm: &[&str], spec: &str, env: &[(&str, &str)]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .arg("java")
        .args(jvm)
        .args(["-cp", "tla2tools.jar", "tlc2.TLC", "-workers", "1", spec])
        .env("WARPSPEC_CACHE_DIR", cache_dir())
        .env("WARPSPEC_NO_GPU", "1")
        .cpu_backend_env(backend)
        .env_remove("JAVA_TOOL_OPTIONS")
        .env_remove("JDK_JAVA_OPTIONS")
        .env_remove("_JAVA_OPTIONS")
        .envs(env.iter().copied())
        .current_dir(dir)
        .output()
        .expect("run warpspec java")
}

/// The `-D` options of a `java` command line reach `TLCGet`: TLC 2026.11.28 run with
/// `-Dtlc2.tool.impl.Tool.cdot=false` finds the initial state violating `Inv` (exit 12), and
/// with `=true` passes (1 distinct of 2 generated). A property only the command line sets
/// reads as given, and without it the ASSUME reading it fails (exit 10), as in TLC. With
/// the cdot property off or unset, `Cdot`'s ASSUME on it fails first, as TLC's does (exit
/// 10). A spec that composes with no such guard raises TLC's error on the initial state's
/// first step (exit 75, 1 state generated) rather than composing as with the property on
#[test]
fn warpspec_java_reads_the_command_lines_system_properties() {
    let dir = tempfile::tempdir().expect("a temp dir");
    std::fs::write(
        dir.path().join("Subject.tla"),
        "---- MODULE Subject ----\nEXTENDS TLC\nVARIABLE x\nASSUME TLCGet(\"-Dmy.prop\") = \"hello\"\nInit == x = 0\nNext == UNCHANGED x\nInv == TLCGet(\"-Dtlc2.tool.impl.Tool.cdot\") = \"true\"\n====\n",
    )
    .expect("write the spec");
    std::fs::write(
        dir.path().join("Subject.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write the cfg");
    std::fs::write(dir.path().join("Cdot.tla"), SPEC).expect("write the spec");
    std::fs::write(dir.path().join("Bare.tla"), BARE).expect("write the spec");
    for name in ["Cdot", "Bare"] {
        std::fs::write(
            dir.path().join(format!("{name}.cfg")),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("write the cfg");
    }
    let text = |o: &Output| String::from_utf8_lossy(&o.stdout).into_owned();
    for backend in BACKENDS {
        let off = java(
            dir.path(),
            backend,
            &["-Dmy.prop=hello", "-Dtlc2.tool.impl.Tool.cdot=false"],
            "Subject.tla",
        );
        assert_eq!(off.status.code(), Some(12), "{backend}: {}", text(&off));
        assert!(
            text(&off).contains("Invariant Inv is violated by the initial state"),
            "{backend}: {}",
            text(&off)
        );
        let on = java(
            dir.path(),
            backend,
            &["-Dmy.prop=hello", "-Dtlc2.tool.impl.Tool.cdot=true"],
            "Subject.tla",
        );
        assert_eq!(on.status.code(), Some(0), "{backend}: {}", text(&on));
        assert!(
            text(&on).contains("2 states generated, 1 distinct states found"),
            "{backend}: {}",
            text(&on)
        );
        // without the property the ASSUME reading it fails, as TLC's does (exit 10)
        let unset = java(dir.path(), backend, &[], "Subject.tla");
        assert_eq!(unset.status.code(), Some(10), "{backend}: {}", text(&unset));
        for jvm in [&["-Dtlc2.tool.impl.Tool.cdot=false"][..], &[]] {
            let guarded = java(dir.path(), backend, jvm, "Cdot.tla");
            assert_eq!(
                guarded.status.code(),
                Some(10),
                "{backend} {jvm:?}: {}",
                text(&guarded)
            );
            assert!(
                text(&guarded).contains("Assumption line 4"),
                "{backend} {jvm:?}: {}",
                text(&guarded)
            );
            let bare = java(dir.path(), backend, jvm, "Bare.tla");
            assert_eq!(
                bare.status.code(),
                Some(75),
                "{backend} {jvm:?}: {}",
                text(&bare)
            );
            for part in [
                "The current version of TLC does not support action composition",
                "State 1: <Initial predicate>\nx = 0",
                "1 states generated, 1 distinct states found, 0 states left on queue.",
            ] {
                assert!(
                    text(&bare).contains(part),
                    "{backend} {jvm:?} {part}: {}",
                    text(&bare)
                );
            }
        }
        let cdot_on = java(
            dir.path(),
            backend,
            &["-Dtlc2.tool.impl.Tool.cdot=true"],
            "Cdot.tla",
        );
        assert_eq!(
            cdot_on.status.code(),
            Some(0),
            "{backend}: {}",
            text(&cdot_on)
        );
        assert!(
            text(&cdot_on).contains("5 states generated, 3 distinct states found"),
            "{backend}: {}",
            text(&cdot_on)
        );
    }
}

/// Under `warpspec java` with no `-Dtlc2.tool.impl.Tool.cdot`, TLC's `System.getProperty`
/// returns the bare key `"-Dtlc2.tool.impl.Tool.cdot"`, so `Inv` fails on the initial state
/// `x = 0` (exit 12), while `warpspec check` (native profile) and `warpspec java` with
/// `=true` both pass (exit 0). Sharing one cache directory across all four invocations keeps
/// their generations isolated
#[test]
fn warpspec_java_without_cdot_property_matches_plain_java_and_isolates_cache() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let shared_cache = dir.path().join("cache");
    std::fs::create_dir_all(&shared_cache).expect("create cache dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "JvmNoCdot",
        "---- MODULE JvmNoCdot ----\nEXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == TLCGet(\"-Dtlc2.tool.impl.Tool.cdot\") = \"true\"\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let run_java = |backend: &str, jvm: &[&str]| -> Output {
        Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .arg("java")
            .args(jvm)
            .args([
                "-cp",
                "tla2tools.jar",
                "tlc2.TLC",
                "-workers",
                "1",
                "JvmNoCdot.tla",
            ])
            .env("WARPSPEC_CACHE_DIR", &shared_cache)
            .env("WARPSPEC_NO_GPU", "1")
            .cpu_backend_env(backend)
            .env_remove("JAVA_TOOL_OPTIONS")
            .env_remove("JDK_JAVA_OPTIONS")
            .env_remove("_JAVA_OPTIONS")
            .current_dir(dir.path())
            .output()
            .expect("run warpspec java")
    };
    let text = |o: &Output| String::from_utf8_lossy(&o.stdout).into_owned();
    for backend in EVERY_BACKEND {
        // native `warpspec check` uses the native profile (`cdot=true` -> exit 0)
        let native = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["check", arg(&tla), arg(&cfg), "--cpu", "--json"])
            .cpu_backend_arg(backend)
            .env("WARPSPEC_CACHE_DIR", &shared_cache)
            .env("WARPSPEC_NO_GPU", "1")
            .output()
            .expect("run warpspec check");
        let v = json(&native);
        if forces_compiled(backend) {
            assert_declined(
                backend,
                native.status.code(),
                &v,
                Decline::Generation(r#"the named TLC register "-Dtlc2.tool.impl.Tool.cdot""#),
            );
        } else {
            Answer::new(0, (1, 2, 1)).assert(backend, native.status.code(), &v);
        }

        // `warpspec java` with no `-D` must NOT reuse native cache or synthesize `cdot=true`
        let absent = run_java(backend, &[]);
        assert_eq!(
            absent.status.code(),
            Some(12),
            "{backend}: {}",
            text(&absent)
        );
        assert!(
            text(&absent).contains("Invariant Inv is violated by the initial state"),
            "{backend}: {}",
            text(&absent)
        );

        // `warpspec java` with `=true` passes
        let on = run_java(backend, &["-Dtlc2.tool.impl.Tool.cdot=true"]);
        assert_eq!(on.status.code(), Some(0), "{backend}: {}", text(&on));
        assert!(
            text(&on).contains("2 states generated, 1 distinct states found"),
            "{backend}: {}",
            text(&on)
        );

        // `warpspec java` with `=false` fails again
        let off = run_java(backend, &["-Dtlc2.tool.impl.Tool.cdot=false"]);
        assert_eq!(off.status.code(), Some(12), "{backend}: {}", text(&off));
        assert!(
            text(&off).contains("Invariant Inv is violated by the initial state"),
            "{backend}: {}",
            text(&off)
        );
    }
}

/// TLC 2026.11.28's answers where `System.getProperty` or the JVM decides a property: an
/// empty key raises "key can't be empty" (exit 75), and in a POSTCONDITION fails it as an
/// assumption (exit 10). A key the JVM or TLC sets itself (`java.version`) has a value
/// warpspec cannot know, so it stops with exit 1 rather than read the bare key. `-D-foo=bar`
/// sets the key `-foo`, a `\cdot` no action reaches needs no property, and the JVM reads
/// `-D` options from `JAVA_TOOL_OPTIONS` and `JDK_JAVA_OPTIONS` before its command line and
/// from `_JAVA_OPTIONS` after it, so the last one wins. An argument or options file, in the
/// environment or on the command line, may set properties warpspec does not read, so it stops
/// with exit 1
#[test]
fn warpspec_java_reads_system_properties_as_the_jvm_does() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let specs = [
        ("EmptyKey", "Init == x = TLCGet(\"-D\")", ""),
        (
            "PostEmptyKey",
            "Init == x = 0\nPost == TLCGet(\"-D\") = \"z\"",
            "POSTCONDITION Post",
        ),
        (
            "JvmSet",
            "Init == x = TLCGet(\"-Djava.version\")\nInv == x = \"-Djava.version\"",
            "INVARIANT Inv",
        ),
        (
            "DashKey",
            "Init == x = TLCGet(\"-D-foo\")\nInv == x = \"bar\"",
            "INVARIANT Inv",
        ),
        (
            "UnusedCdot",
            "Init == x = 0\nUnused == (x' = x + 1) \\cdot (x' = x + 1)",
            "",
        ),
        (
            "Option",
            "Init == x = TLCGet(\"-Dtest.option\")\nInv == x = \"from-env\"",
            "INVARIANT Inv",
        ),
    ];
    for (name, defs, cfg) in specs {
        write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLE x\n{defs}\nNext == UNCHANGED x\n====\n"
            ),
            &format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}\n"),
        );
    }
    let text = |o: &Output| {
        format!(
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        )
    };
    let env = "-Dtest.option=from-env";
    let cli = "-Dtest.option=cli";
    /// A spec, its JVM options, its environment, TLC's exit code and text the output holds
    type Case<'a> = (
        &'a str,
        &'a [&'a str],
        &'a [(&'a str, &'a str)],
        i32,
        &'a str,
    );
    let cases: [Case; 14] = [
        ("EmptyKey", &[], &[], 75, "key can't be empty"),
        ("PostEmptyKey", &[], &[], 10, ""),
        ("JvmSet", &[], &[], 1, "reads a Java system property"),
        ("DashKey", &["-D-foo=bar"], &[], 0, ""),
        ("UnusedCdot", &[], &[], 0, ""),
        ("Option", &[], &[], 12, "Invariant Inv is violated"),
        ("Option", &[], &[("JAVA_TOOL_OPTIONS", env)], 0, ""),
        ("Option", &[], &[("JDK_JAVA_OPTIONS", env)], 0, ""),
        ("Option", &[cli], &[("JAVA_TOOL_OPTIONS", env)], 12, ""),
        ("Option", &[cli], &[("_JAVA_OPTIONS", env)], 0, ""),
        // an options file the JVM would read is one warpspec cannot follow
        (
            "Option",
            &[],
            &[("JAVA_TOOL_OPTIONS", "@opts")],
            1,
            "JAVA_TOOL_OPTIONS",
        ),
        // TLC 2026.11.28 run with `-Dtest.option=cli -XX:VMOptionsFile=opts`, whose file sets
        // `-Dtest.option=from-env`, passes `Inv`, and with a file setting another value fails
        // it (exit 12): the property a file sets cannot be read, so the command line's options
        // files stop with exit 1 as the environment's do, though other `-X` options are skipped
        (
            "Option",
            &[cli, "-XX:VMOptionsFile=opts"],
            &[],
            1,
            "the command line holds -XX:VMOptionsFile=opts",
        ),
        (
            "Option",
            &[cli, "-Xoptionsfile=opts"],
            &[],
            1,
            "the command line holds -Xoptionsfile=opts",
        ),
        (
            "Option",
            &["@opts", cli],
            &[],
            1,
            "the command line holds @opts",
        ),
    ];
    for backend in BACKENDS {
        for (name, jvm, vars, code, says) in cases {
            let out = java_with(dir.path(), backend, jvm, &format!("{name}.tla"), vars);
            let what = format!("{name} {jvm:?} {vars:?} {backend}: {}", text(&out));
            assert_eq!(out.status.code(), Some(code), "{what}");
            assert!(text(&out).contains(says), "{what}");
        }
    }
}

/// Passing `-Djava.version=warpspec-sentinel` (or any other JVM-owned property via CLI or JVM env
/// vars) must never spoof `TLCGet("-Djava.version")` and produce a false invariant violation; it
/// stops cleanly with exit 1, while unused `-Djava.version=...`, custom user properties, and
/// mixed-case `-Dtlc2.tool.impl.Tool.cdot=TrUe` continue to match TLC
#[test]
fn warpspec_java_refuses_jvm_owned_properties_even_with_cli_override() {
    let dir = tempfile::tempdir().expect("a temp dir");
    write_spec(
        dir.path(),
        "Property",
        "---- MODULE Property ----\nEXTENDS TLC\nVARIABLE x\nInit == x = TLCGet(\"-Djava.version\")\nNext == UNCHANGED x\nInv == x # \"warpspec-sentinel\"\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n",
    );
    write_spec(
        dir.path(),
        "NoRead",
        "---- MODULE NoRead ----\nEXTENDS TLC\nVARIABLE x\nInit == x = TLCGet(\"-Dfoo\")\nNext == UNCHANGED x\nInv == x = \"bar\"\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n",
    );
    write_spec(
        dir.path(),
        "MixedCdot",
        &BARE.replace("Bare", "MixedCdot"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let text = |o: &Output| {
        format!(
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        )
    };
    let env_override = "-Djava.version=warpspec-sentinel";
    for backend in BACKENDS {
        for (jvm, env) in [
            (&["-Djava.version=warpspec-sentinel"][..], &[][..]),
            (&[][..], &[("JAVA_TOOL_OPTIONS", env_override)][..]),
            (&[][..], &[("JDK_JAVA_OPTIONS", env_override)][..]),
            (&[][..], &[("_JAVA_OPTIONS", env_override)][..]),
        ] {
            let out = java_with(dir.path(), backend, jvm, "Property.tla", env);
            let what = format!("Property {jvm:?} {env:?} {backend}: {}", text(&out));
            assert_eq!(out.status.code(), Some(1), "{what}");
            assert!(text(&out).contains("JVM owns"), "{what}");
        }
        // an unread JVM-owned -D does not break a spec, and custom -Dfoo=bar still works
        let ok = java(
            dir.path(),
            backend,
            &["-Djava.version=warpspec-sentinel", "-Dfoo=bar"],
            "NoRead.tla",
        );
        assert_eq!(ok.status.code(), Some(0), "{backend}: {}", text(&ok));
        // mixed-case TrUe enables \cdot as Boolean.getBoolean does
        let cdot = java(
            dir.path(),
            backend,
            &["-Dtlc2.tool.impl.Tool.cdot=TrUe"],
            "MixedCdot.tla",
        );
        assert_eq!(cdot.status.code(), Some(0), "{backend}: {}", text(&cdot));
        assert!(
            text(&cdot).contains("5 states generated, 3 distinct states found"),
            "{backend}: {}",
            text(&cdot)
        );
    }
}

/// OpenJDK splits `JDK_JAVA_OPTIONS`, `JAVA_TOOL_OPTIONS` and `_JAVA_OPTIONS` with `isspace()`,
/// including vertical tab (`\x0b`) and form feed (`\x0c`). Confirmed against TLC 2026.11.28
#[test]
fn warpspec_java_splits_jvm_env_options_on_vertical_tab_and_form_feed() {
    let dir = tempfile::tempdir().expect("a temp dir");
    write_spec(
        dir.path(),
        "JdkVerticalTab",
        "---- MODULE JdkVerticalTab ----\nEXTENDS TLC\nVARIABLE x\nInit == x = TLCGet(\"-Dreview.mode\")\nNext == UNCHANGED x\nInv == x = \"enabled\"\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n",
    );
    let text = |o: &Output| {
        format!(
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        )
    };
    for backend in BACKENDS {
        for var in ["JDK_JAVA_OPTIONS", "JAVA_TOOL_OPTIONS", "_JAVA_OPTIONS"] {
            for sep in ['\x0b', '\x0c'] {
                let val = format!("-Xmx512m{sep}-Dreview.mode=enabled");
                let out = java_with(
                    dir.path(),
                    backend,
                    &[],
                    "JdkVerticalTab.tla",
                    &[(var, &val)],
                );
                assert_eq!(
                    out.status.code(),
                    Some(0),
                    "{var} {sep:?} {backend}: {}",
                    text(&out)
                );
            }
            let unreadable = "-Xmx512m\x0b@opts";
            let out = java_with(
                dir.path(),
                backend,
                &[],
                "JdkVerticalTab.tla",
                &[(var, unreadable)],
            );
            assert_eq!(
                out.status.code(),
                Some(1),
                "{var} @opts {backend}: {}",
                text(&out)
            );
            assert!(
                text(&out).contains(var),
                "{var} @opts {backend}: {}",
                text(&out)
            );
        }
    }
}

/// JVM startup agents (`-javaagent:`, `-agentlib:`, `-agentpath:`, `-Xrun`) run before TLC's
/// `main` and can mutate system properties (`System.setProperty`) or bytecode, so `warpspec
/// java` refuses them on both the command line and JVM option env vars with exit 1 instead of
/// returning a false pass from the CLI's `-D` value
#[test]
fn warpspec_java_refuses_jvm_startup_agent_options() {
    let dir = tempfile::tempdir().expect("a temp dir");
    write_spec(
        dir.path(),
        "JvmAgent",
        "---- MODULE JvmAgent ----\nEXTENDS TLC\nVARIABLE x\nASSUME TLCGet(\"-Dreview.prop\") = \"cli\"\nInit == x = 0\nNext == UNCHANGED x\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let text = |o: &Output| {
        format!(
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        )
    };
    let agents = [
        "-javaagent:/tmp/review-agent.jar",
        "-agentlib:jdwp=transport=dt_socket",
        "-agentpath:/tmp/libagent.so",
        "-Xrunhprof:cpu=samples",
    ];
    for backend in BACKENDS {
        // without an agent, `-Dreview.prop=cli` satisfies the ASSUME
        let ok = java(dir.path(), backend, &["-Dreview.prop=cli"], "JvmAgent.tla");
        assert_eq!(ok.status.code(), Some(0), "{backend}: {}", text(&ok));

        for opt in agents {
            let cli = java(
                dir.path(),
                backend,
                &[opt, "-Dreview.prop=cli"],
                "JvmAgent.tla",
            );
            assert_eq!(
                cli.status.code(),
                Some(1),
                "cli {opt} {backend}: {}",
                text(&cli)
            );
            assert!(
                text(&cli).contains(opt),
                "cli {opt} {backend}: {}",
                text(&cli)
            );
            for var in ["JAVA_TOOL_OPTIONS", "JDK_JAVA_OPTIONS", "_JAVA_OPTIONS"] {
                let env_out = java_with(
                    dir.path(),
                    backend,
                    &["-Dreview.prop=cli"],
                    "JvmAgent.tla",
                    &[(var, opt)],
                );
                assert_eq!(
                    env_out.status.code(),
                    Some(1),
                    "{var} {opt} {backend}: {}",
                    text(&env_out)
                );
                assert!(
                    text(&env_out).contains(var),
                    "{var} {opt} {backend}: {}",
                    text(&env_out)
                );
            }
        }
    }
}

/// Under `warpspec java` without `-Dtlc2.tool.impl.Tool.cdot=true`, a `\cdot` behind a guard
/// that no reachable state satisfies (`UnreachedCdot`) exits 0 (matching TLC 2026.11.28:
/// 2 generated, 1 distinct, depth 1), while a guarded `\cdot` that a reachable state enters
/// (`ReachedCdot`) fails at runtime with exit 75 (matching TLC)
#[test]
fn warpspec_java_stages_disabled_cdot_behind_runtime_guard() {
    let dir = tempfile::tempdir().expect("a temp dir");
    write_spec(
        dir.path(),
        "UnreachedCdot",
        "---- MODULE UnreachedCdot ----\nEXTENDS Integers, TLC, FiniteSets\nVARIABLE x\nInit == x = 0\nA == x' = 1\nB == x' = 1\nNext == IF x = 1 THEN A \\cdot B ELSE UNCHANGED x\nInv == x \\in 0..1\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    write_spec(
        dir.path(),
        "ReachedCdot",
        "---- MODULE ReachedCdot ----\nEXTENDS Integers, TLC, FiniteSets\nVARIABLE x\nInit == x = 0\nA == x' = 1\nB == x' = 1\nNext == IF x = 0 THEN A \\cdot B ELSE UNCHANGED x\nInv == x \\in 0..1\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let text = |o: &Output| {
        format!(
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        )
    };
    for backend in BACKENDS {
        for jvm in [&[][..], &["-Dtlc2.tool.impl.Tool.cdot=false"][..]] {
            let unreached = java(dir.path(), backend, jvm, "UnreachedCdot.tla");
            assert_eq!(
                unreached.status.code(),
                Some(0),
                "UnreachedCdot {jvm:?} {backend}: {}",
                text(&unreached)
            );
            assert!(
                text(&unreached).contains("2 states generated, 1 distinct states found"),
                "UnreachedCdot {jvm:?} {backend}: {}",
                text(&unreached)
            );

            let reached = java(dir.path(), backend, jvm, "ReachedCdot.tla");
            assert_eq!(
                reached.status.code(),
                Some(75),
                "ReachedCdot {jvm:?} {backend}: {}",
                text(&reached)
            );
        }
        let enabled = java(
            dir.path(),
            backend,
            &["-Dtlc2.tool.impl.Tool.cdot=true"],
            "ReachedCdot.tla",
        );
        assert_eq!(
            enabled.status.code(),
            Some(0),
            "ReachedCdot cdot=true {backend}: {}",
            text(&enabled)
        );
    }
}

#[test]
fn typed_jvm_property_policy_refuses_tlc_and_jvm_keys_and_enables_native_cdot() {
    let dir = tempfile::tempdir().expect("temp dir");
    let refused = [
        ("tlc2.TLC.bar", "TLC may set"),
        ("jdk.debug", "JVM owns"),
        ("native.encoding", "JVM owns"),
        ("stdin.encoding", "JVM owns"),
        ("java.vendor", "JVM owns"),
        ("sun.java.command", "JVM owns"),
        ("os.name", "JVM owns"),
    ];
    for (i, (key, reason)) in refused.into_iter().enumerate() {
        let name = format!("Prop{i}");
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS TLC\nVARIABLE x\n\
             ASSUME TLCGet(\"-D{key}\") = \"sentinel\"\n\
             Init == x = 0\nNext == UNCHANGED x\n====\n"
        );
        let (spec, conf) = write_spec(
            dir.path(),
            &name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ["interp", crate::harness::AUTO_COLD, "jit"] {
            let (code, v) =
                crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
            assert_eq!(code, Some(1), "{key} on {backend}: {v}");
            assert_eq!(v["result"], "stopped", "{key} on {backend}: {v}");
            assert_eq!(
                v["error"]["reason"], "unsupported",
                "{key} on {backend}: {v}"
            );
            let msg = v["error"]["message"].as_str().expect("error message");
            assert!(msg.contains(reason), "{key} on {backend}: {msg}");
        }
    }

    let cdot_tla = "---- MODULE NativeCdot ----\nEXTENDS TLC\nVARIABLE x\n\
        ASSUME TLCGet(\"-Dtlc2.tool.impl.Tool.cdot\") = \"true\"\n\
        Init == x = 0\nNext == UNCHANGED x\n====\n";
    let (spec, conf) = write_spec(
        dir.path(),
        "NativeCdot",
        cdot_tla,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in ["interp", crate::harness::AUTO_COLD, "jit"] {
        let (code, v) = crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(0), "native cdot on {backend}: {v}");
        assert_eq!(v["result"], "ok", "native cdot on {backend}: {v}");
        assert_eq!(
            crate::harness::counts(&v),
            (1, 2, 1),
            "native cdot on {backend}: {v}"
        );
    }

    let text = |o: &Output| {
        format!(
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        )
    };
    let java_opts = [
        "-Djava.version=warpspec-sentinel",
        "-Djava.vendor=sentinel",
        "-Dsun.java.command=sentinel",
        "-Dos.name=sentinel",
        "-Djdk.debug=sentinel",
        "-Dnative.encoding=sentinel",
        "-Dstdin.encoding=sentinel",
        "-Dfoo=bar",
        "-Dtlc2.tool.impl.Tool.cdot=TrUe",
        "-Dtlc2.TLC.foo=custom",
    ];
    let jvm_owned = [
        "-Djava.version",
        "-Djava.vendor",
        "-Dsun.java.command",
        "-Dos.name",
        "-Djdk.debug",
        "-Dnative.encoding",
        "-Dstdin.encoding",
    ];
    for (i, key) in jvm_owned.into_iter().enumerate() {
        let name = format!("JvmOverride{i}");
        write_spec(
            dir.path(),
            &name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS TLC\nVARIABLE x\n\
                 ASSUME TLCGet({key:?}) = \"sentinel\"\n\
                 Init == x = 0\nNext == UNCHANGED x\n====\n"
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ["interp", crate::harness::AUTO_COLD, "jit"] {
            let out = java(dir.path(), backend, &java_opts, &format!("{name}.tla"));
            let out_text = text(&out);
            assert_eq!(out.status.code(), Some(1), "{key} on {backend}: {out_text}");
            assert!(
                out_text.contains("JVM owns"),
                "{key} on {backend}: {out_text}"
            );
        }
    }

    write_spec(
        dir.path(),
        "JavaUserAndTlcProps",
        "---- MODULE JavaUserAndTlcProps ----\nEXTENDS TLC\nVARIABLE x\n\
         ASSUME TLCGet(\"-Dfoo\") = \"bar\"\n\
         ASSUME TLCGet(\"-Dunset.prop\") = \"-Dunset.prop\"\n\
         ASSUME TLCGet(\"-Dtlc2.tool.impl.Tool.cdot\") = \"TrUe\"\n\
         ASSUME TLCGet(\"-Dtlc2.TLC.foo\") = \"custom\"\n\
         Init == x = 0\nNext == UNCHANGED x\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    write_spec(
        dir.path(),
        "JavaUnsetTlc",
        "---- MODULE JavaUnsetTlc ----\nEXTENDS TLC\nVARIABLE x\n\
         ASSUME TLCGet(\"-Dtlc2.TLC.bar\") = \"-Dtlc2.TLC.bar\"\n\
         Init == x = 0\nNext == UNCHANGED x\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in ["interp", crate::harness::AUTO_COLD, "jit"] {
        let ok = java(dir.path(), backend, &java_opts, "JavaUserAndTlcProps.tla");
        let ok_text = text(&ok);
        assert_eq!(
            ok.status.code(),
            Some(0),
            "user+tlc on {backend}: {ok_text}"
        );
        assert!(
            ok_text.contains("2 states generated, 1 distinct states found"),
            "user+tlc on {backend}: {ok_text}"
        );

        let unset = java(dir.path(), backend, &java_opts, "JavaUnsetTlc.tla");
        let unset_text = text(&unset);
        assert_eq!(
            unset.status.code(),
            Some(1),
            "unset tlc on {backend}: {unset_text}"
        );
        assert!(
            unset_text.contains("TLC may set"),
            "unset tlc on {backend}: {unset_text}"
        );
    }
}

#[test]
fn native_jvm_and_config_tlcget_in_init_match_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        (
            "JvmInit",
            "---- MODULE JvmInit ----\nEXTENDS TLC, Integers\nVARIABLE x\n\
             Init == x = TLCGet(\"-Dtlc2.tool.impl.Tool.cdot\")\nNext == UNCHANGED x\n====\n",
        ),
        (
            "ConfigInit",
            "---- MODULE ConfigInit ----\nEXTENDS TLC, Integers\nVARIABLE x\n\
             Init == x = TLCGet(\"config\").mode\nNext == UNCHANGED x\n====\n",
        ),
    ];
    for (name, tla) in cases {
        let (spec, conf) = write_spec(dir.path(), name, tla, "INIT Init\nNEXT Next\n");
        for backend in ["interp", crate::harness::AUTO_COLD, "jit"] {
            let (code, v) =
                crate::support::check(&spec, &conf, backend, &["--no-cache".to_string()]);
            assert_eq!(code, Some(0), "{name} on {backend}: {v}");
            assert_eq!(v["result"], "ok", "{name} on {backend}: {v}");
            assert_eq!(
                crate::harness::counts(&v),
                (1, 2, 1),
                "{name} on {backend}: {v}"
            );
        }
    }
}
