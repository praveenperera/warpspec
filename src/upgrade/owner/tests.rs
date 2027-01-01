use super::*;
use crate::upgrade::{
    command::{Wanted, quote_arg},
    version::Version,
};

/// An environment with one cargo root, as configured and as resolved
fn env_with(cargo_roots: Vec<CargoRoot>) -> Env {
    Env {
        cargo_roots,
        nix_store: PathBuf::from("/nix/store"),
    }
}

fn at(dir: impl Into<PathBuf>) -> Place {
    Place {
        dir: dir.into(),
        invoked: Vec::new(),
    }
}

#[test]
fn owner_follows_the_real_path() {
    let env = env_with(vec![CargoRoot {
        root: PathBuf::from("/home/u/.cargo"),
        bin: PathBuf::from("/home/u/.cargo/bin"),
    }]);
    let owner = |d: &str| owner_of(&at(d), &env);
    assert_eq!(
        owner("/opt/homebrew/Cellar/warpspec/0.2.1/bin"),
        Owner::Homebrew
    );
    assert_eq!(
        owner("/home/linuxbrew/.linuxbrew/Cellar/warpspec/0.2.1/bin"),
        Owner::Homebrew
    );
    assert_eq!(
        owner("/nix/store/0123456789abcdfghijklmnpqrsvwxyz-warpspec-0.2.1/bin"),
        Owner::Nix
    );
    assert_eq!(owner("/home/u/nix/store/x/bin"), Owner::Standalone);
    assert_eq!(
        owner("/home/u/.npm/_npx/0123abcd/node_modules/@warpspec/linux-x64-gnu"),
        Owner::Npm(NpmScope::Npx)
    );
    assert_eq!(
        owner("/home/u/.cargo/bin"),
        Owner::Cargo {
            root: PathBuf::from("/home/u/.cargo")
        }
    );
    assert_eq!(owner("/home/u/.local/bin"), Owner::Standalone);

    let t = tempfile::tempdir().unwrap();
    // a project's own dependency, which has a package.json beside its node_modules
    let dir = t.path().join("app/node_modules/@warpspec/linux-x64-gnu");
    fs::create_dir_all(&dir).unwrap();
    fs::write(t.path().join("app/package.json"), "{}").unwrap();
    assert_eq!(
        owner_of(&at(&dir), &env),
        Owner::Npm(NpmScope::Local {
            project: t.path().join("app"),
            manifest: Manifest::PackageJson,
        })
    );
    // `npm install --no-save` into a directory without one
    let dir = t.path().join("bare/node_modules/@warpspec/linux-x64-gnu");
    assert_eq!(
        owner_of(&at(&dir), &env),
        Owner::Npm(NpmScope::Local {
            project: t.path().join("bare"),
            manifest: Manifest::Absent,
        })
    );
}

/// A `cargo install --root DIR` install is recognized by the binaries its records list
/// beside DIR/bin, never by other text in them
#[test]
fn cargo_records_mark_a_custom_root() {
    let t = tempfile::tempdir().unwrap();
    let env = env_with(Vec::new());
    let root = t.path().join("tools");
    let owner = |dir: &Path| owner_of(&at(dir), &env);
    fs::create_dir_all(root.join("bin")).unwrap();
    assert_eq!(owner(&root.join("bin")), Owner::Standalone);
    fs::write(
        root.join(".crates.toml"),
        "[v1]\n\"warpspec-other 1.0.0\" = [\"other\"]\n",
    )
    .unwrap();
    assert_eq!(owner(&root.join("bin")), Owner::Standalone);
    // another package with a warpspec feature, which names no warpspec binary
    fs::write(
        root.join(".crates2.json"),
        r#"{"installs":{"other 1.0.0 (path+file:///src/other)":{"bins":["other"],"features":["warpspec"]}}}"#,
    )
    .unwrap();
    assert_eq!(owner(&root.join("bin")), Owner::Standalone);
    fs::write(
        root.join(".crates.toml"),
        "[v1]\n\"warpspec 0.2.1\" = [\"warpspec\"]\n",
    )
    .unwrap();
    assert_eq!(
        owner(&root.join("bin")),
        Owner::Cargo { root: root.clone() }
    );
    assert_eq!(owner(&root), Owner::Standalone);
    fs::remove_file(root.join(".crates.toml")).unwrap();
    fs::write(
        root.join(".crates2.json"),
        r#"{"installs":{"warpspec 0.2.1 (git+https://github.com/praveenperera/warpspec)":{"bins":["warpspec.exe"]}}}"#,
    )
    .unwrap();
    assert_eq!(
        owner(&root.join("bin")),
        Owner::Cargo { root: root.clone() }
    );
}

/// A cargo root whose bin/ links elsewhere is named as configured, and its records are
/// read beside the link the binary was started through
#[cfg(unix)]
#[test]
fn linked_cargo_root_keeps_its_name() {
    let t = tempfile::tempdir().unwrap();
    let shared = t.path().join("shared/bin");
    fs::create_dir_all(&shared).unwrap();
    let linked = t.path().join("linked-tools");
    fs::create_dir_all(&linked).unwrap();
    std::os::unix::fs::symlink(&shared, linked.join("bin")).unwrap();
    let real = fs::canonicalize(&shared).unwrap();

    let configured = env_with(vec![CargoRoot::new(linked.clone()).unwrap()]);
    assert_eq!(
        owner_of(&at(&real), &configured),
        Owner::Cargo {
            root: linked.clone()
        }
    );

    fs::write(
        linked.join(".crates.toml"),
        "[v1]\n\"warpspec 0.2.1\" = [\"warpspec\"]\n",
    )
    .unwrap();
    let place = Place {
        dir: real.clone(),
        invoked: vec![linked.join("bin")],
    };
    assert_eq!(
        owner_of(&place, &env_with(Vec::new())),
        Owner::Cargo { root: linked }
    );
    assert_eq!(
        owner_of(&at(&real), &env_with(Vec::new())),
        Owner::Standalone
    );
}

/// `install.root` in cargo's config names a root, relative to the directory holding
/// CARGO_HOME when it is not absolute
#[test]
fn cargo_config_names_an_install_root() {
    let t = tempfile::tempdir().unwrap();
    let home = t.path().join(".cargo");
    fs::create_dir_all(&home).unwrap();
    assert_eq!(config_install_root(&home), None);
    fs::write(home.join("config.toml"), "[install]\nroot = \"tools\"\n").unwrap();
    assert_eq!(config_install_root(&home), Some(t.path().join("tools")));
    fs::create_dir_all(t.path().join("tools/bin")).unwrap();
    let roots = cargo_roots(Some(home.clone()), None);
    assert_eq!(
        roots.iter().map(|r| r.root.clone()).collect::<Vec<_>>(),
        [t.path().join("tools")]
    );
}

/// A bare argv[0] resolves through PATH without following symlinks on its parent directory,
/// so Cargo records beside a symlinked bin/ are still found
#[cfg(unix)]
#[test]
fn argv0_resolves_through_path_without_following_bin_symlink() {
    use std::os::unix::fs::PermissionsExt;

    let t = tempfile::tempdir().unwrap();
    let shared = t.path().join("shared/bin");
    let root = t.path().join("root");
    let decoy = t.path().join("decoy/bin");
    fs::create_dir_all(&shared).unwrap();
    fs::create_dir_all(&root).unwrap();
    fs::create_dir_all(&decoy).unwrap();
    std::os::unix::fs::symlink(&shared, root.join("bin")).unwrap();

    let real_exe = shared.join("warpspec");
    fs::write(&real_exe, "#!/bin/sh\n").unwrap();
    fs::set_permissions(&real_exe, fs::Permissions::from_mode(0o755)).unwrap();
    let canonical = fs::canonicalize(&real_exe).unwrap();

    // non-executable decoy earlier on PATH must be skipped
    let decoy_exe = decoy.join("warpspec");
    fs::write(&decoy_exe, "not executable").unwrap();
    fs::set_permissions(&decoy_exe, fs::Permissions::from_mode(0o644)).unwrap();

    let path_env = std::env::join_paths([&decoy, &root.join("bin")]).unwrap();
    let resolved = resolve_argv0(Path::new("warpspec"), &canonical, Some(&path_env), None)
        .expect("PATH entry should resolve to the running executable");
    assert_eq!(resolved, root.join("bin/warpspec"));

    fs::write(
        root.join(".crates.toml"),
        "[v1]\n\"warpspec 0.2.1\" = [\"warpspec\"]\n",
    )
    .unwrap();
    let place = Place {
        dir: canonical.parent().unwrap().to_path_buf(),
        invoked: vec![resolved.parent().unwrap().to_path_buf()],
    };
    assert_eq!(
        owner_of(&place, &env_with(Vec::new())),
        Owner::Cargo { root }
    );
}

/// Hoisted npm workspace installs name the workspace member depending on warpspec or give
/// workspace-aware guidance when multiple or no members match
#[test]
fn npm_workspace_targets_member_or_flags_ambiguity() {
    let env = env_with(Vec::new());
    let v = Version::parse("v0.3.0").unwrap();

    let t = tempfile::tempdir().unwrap();
    let ws = t.path().join("mono");
    let bin_dir = ws.join("node_modules/@warpspec/linux-x64-gnu");
    fs::create_dir_all(&bin_dir).unwrap();
    fs::create_dir_all(ws.join("packages/tool")).unwrap();
    fs::create_dir_all(ws.join("packages/ignored")).unwrap();
    fs::write(
        ws.join("package.json"),
        r#"{"private":true,"workspaces":["packages/*","!packages/ignored"]}"#,
    )
    .unwrap();
    fs::write(
        ws.join("packages/tool/package.json"),
        r#"{"name":"@acme/tool","version":"1.0.0","dependencies":{"warpspec":"0.2.1"}}"#,
    )
    .unwrap();
    fs::write(
        ws.join("packages/ignored/package.json"),
        r#"{"name":"ignored","version":"1.0.0","dependencies":{"warpspec":"0.2.1"}}"#,
    )
    .unwrap();

    let owner = owner_of(&at(&bin_dir), &env);
    assert_eq!(
        owner,
        Owner::Npm(NpmScope::Workspace {
            root: ws.clone(),
            target: WorkspaceTarget::Member("@acme/tool".to_owned()),
        })
    );
    assert_eq!(
        owner.upgrade_command(Wanted::Tag(&v)),
        format!(
            "npm --prefix {} install --workspace=@acme/tool warpspec@0.3.0",
            quote_arg(&ws.to_string_lossy(), cfg!(windows))
        )
    );

    // adding a second member depending on warpspec makes the target ambiguous
    fs::create_dir_all(ws.join("packages/other")).unwrap();
    fs::write(
        ws.join("packages/other/package.json"),
        r#"{"name":"other","version":"1.0.0","devDependencies":{"warpspec":"0.2.1"}}"#,
    )
    .unwrap();
    let owner = owner_of(&at(&bin_dir), &env);
    assert_eq!(
        owner,
        Owner::Npm(NpmScope::Workspace {
            root: ws.clone(),
            target: WorkspaceTarget::Ambiguous {
                includes_root: false,
                members: vec!["@acme/tool".to_owned(), "other".to_owned()],
            },
        })
    );
    assert_eq!(
        owner.upgrade_command(Wanted::Tag(&v)),
        format!(
            "npm --prefix {} install --workspace=<member> warpspec@0.3.0 (members: @acme/tool, other)",
            quote_arg(&ws.to_string_lossy(), cfg!(windows))
        )
    );

    // root also depending on warpspec notes both root and members
    fs::write(
        ws.join("package.json"),
        r#"{"private":true,"workspaces":["packages/*","!packages/ignored"],"dependencies":{"warpspec":"0.2.1"}}"#,
    )
    .unwrap();
    let owner = owner_of(&at(&bin_dir), &env);
    assert_eq!(
        owner,
        Owner::Npm(NpmScope::Workspace {
            root: ws.clone(),
            target: WorkspaceTarget::Ambiguous {
                includes_root: true,
                members: vec!["@acme/tool".to_owned(), "other".to_owned()],
            },
        })
    );
    assert!(
        owner
            .upgrade_command(Wanted::Latest)
            .contains("workspace root and members: @acme/tool, other")
    );

    // when only the root depends on warpspec, a plain root install is exact
    fs::write(
        ws.join("packages/tool/package.json"),
        r#"{"name":"@acme/tool","version":"1.0.0"}"#,
    )
    .unwrap();
    fs::write(
        ws.join("packages/other/package.json"),
        r#"{"name":"other","version":"1.0.0"}"#,
    )
    .unwrap();
    assert_eq!(
        owner_of(&at(&bin_dir), &env),
        Owner::Npm(NpmScope::Local {
            project: ws.clone(),
            manifest: Manifest::PackageJson,
        })
    );

    // workspace root with no direct warpspec dependency anywhere still instructs --workspace
    fs::write(
        ws.join("package.json"),
        r#"{"private":true,"workspaces":["packages/*","!packages/ignored"]}"#,
    )
    .unwrap();
    let owner = owner_of(&at(&bin_dir), &env);
    assert_eq!(
        owner,
        Owner::Npm(NpmScope::Workspace {
            root: ws.clone(),
            target: WorkspaceTarget::Ambiguous {
                includes_root: false,
                members: Vec::new(),
            },
        })
    );
    assert_eq!(
        owner.upgrade_command(Wanted::Tag(&v)),
        format!(
            "npm --prefix {} install --workspace=<member> warpspec@0.3.0",
            quote_arg(&ws.to_string_lossy(), cfg!(windows))
        )
    );
}

/// A manifest-free node_modules under a directory named lib is a global install only when
/// the prefix's bin/warpspec is that package's command; a project named lib is local
#[cfg(unix)]
#[test]
fn npm_lib_dir_is_global_only_with_the_prefix_command() {
    let t = tempfile::tempdir().unwrap();
    let prefix = fs::canonicalize(t.path()).unwrap();
    let lib = prefix.join("lib");
    let dir = lib.join("node_modules/warpspec/node_modules/@warpspec/linux-x64-gnu");
    fs::create_dir_all(&dir).unwrap();
    let local = Owner::Npm(NpmScope::Local {
        project: lib.clone(),
        manifest: Manifest::Absent,
    });
    let env = env_with(Vec::new());
    assert_eq!(owner_of(&at(&dir), &env), local);

    // a command of another package in prefix/bin is not this install's
    fs::create_dir_all(prefix.join("bin")).unwrap();
    fs::create_dir_all(prefix.join("other")).unwrap();
    fs::write(prefix.join("other/warpspec.js"), "").unwrap();
    std::os::unix::fs::symlink(
        prefix.join("other/warpspec.js"),
        prefix.join("bin/warpspec"),
    )
    .unwrap();
    assert_eq!(owner_of(&at(&dir), &env), local);

    // `npm install -g` links prefix/bin/warpspec into the package
    fs::remove_file(prefix.join("bin/warpspec")).unwrap();
    fs::create_dir_all(lib.join("node_modules/warpspec/bin")).unwrap();
    fs::write(lib.join("node_modules/warpspec/bin/warpspec.js"), "").unwrap();
    std::os::unix::fs::symlink(
        "../lib/node_modules/warpspec/bin/warpspec.js",
        prefix.join("bin/warpspec"),
    )
    .unwrap();
    let owner = owner_of(&at(&dir), &env);
    assert_eq!(
        owner,
        Owner::Npm(NpmScope::Global {
            prefix: prefix.clone()
        })
    );
    assert_eq!(
        owner.upgrade_command(Wanted::Latest),
        format!(
            "npm install -g --prefix {} warpspec@latest",
            quote_arg(&prefix.to_string_lossy(), cfg!(windows))
        )
    );
}

/// When two cargo roots link bin/ to one directory, the root whose records list the
/// install it was started through wins over a configured root that only links there
#[cfg(unix)]
#[test]
fn recording_cargo_root_wins_over_a_configured_link() {
    let t = tempfile::tempdir().unwrap();
    let shared = t.path().join("shared-bin");
    let actual = t.path().join("actual-root");
    let configured = t.path().join("unrelated-cargo-home");
    for d in [&shared, &actual, &configured] {
        fs::create_dir_all(d).unwrap();
    }
    for root in [&actual, &configured] {
        std::os::unix::fs::symlink(&shared, root.join("bin")).unwrap();
    }
    fs::write(
        actual.join(".crates.toml"),
        "[v1]\n\"warpspec 0.2.1 (git+https://example.test/repo#1234)\" = [\"warpspec\"]\n",
    )
    .unwrap();
    let env = env_with(vec![CargoRoot::new(configured.clone()).unwrap()]);
    let real = fs::canonicalize(&shared).unwrap();
    let through_actual = Place {
        dir: real.clone(),
        invoked: vec![real.clone(), actual.join("bin")],
    };
    assert_eq!(
        owner_of(&through_actual, &env),
        Owner::Cargo {
            root: actual.clone()
        }
    );
    // without records in the root it was started through, the configured root names it
    let through_configured = Place {
        dir: real.clone(),
        invoked: vec![real, configured.join("bin")],
    };
    assert_eq!(
        owner_of(
            &through_configured,
            &env_with(vec![CargoRoot::new(configured.clone()).unwrap()])
        ),
        Owner::Cargo { root: configured }
    );
}

/// npm expands braces in workspace patterns, so the one member they name is found
#[test]
fn workspace_brace_patterns_find_the_member() {
    let t = tempfile::tempdir().unwrap();
    let ws = t.path().join("brace-glob");
    let bin_dir = ws.join("node_modules/@warpspec/linux-x64-gnu");
    fs::create_dir_all(&bin_dir).unwrap();
    fs::create_dir_all(ws.join("packages/checker")).unwrap();
    fs::write(
        ws.join("package.json"),
        r#"{"name":"root","private":true,"workspaces":["packages/{checker,other}"]}"#,
    )
    .unwrap();
    fs::write(
        ws.join("packages/checker/package.json"),
        r#"{"name":"checker","version":"1.0.0","dependencies":{"warpspec":"0.2.1"}}"#,
    )
    .unwrap();
    let owner = owner_of(&at(&bin_dir), &env_with(Vec::new()));
    assert_eq!(
        owner,
        Owner::Npm(NpmScope::Workspace {
            root: ws.clone(),
            target: WorkspaceTarget::Member("checker".to_owned()),
        })
    );
    assert_eq!(
        owner.upgrade_command(Wanted::Latest),
        format!(
            "npm --prefix {} install --workspace=checker warpspec@latest",
            quote_arg(&ws.to_string_lossy(), cfg!(windows))
        )
    );

    // a braced exclusion removes the member too
    fs::write(
        ws.join("package.json"),
        r#"{"private":true,"workspaces":["packages/*","!packages/{checker,x}"]}"#,
    )
    .unwrap();
    assert_eq!(
        owner_of(&at(&bin_dir), &env_with(Vec::new())),
        Owner::Npm(NpmScope::Workspace {
            root: ws,
            target: WorkspaceTarget::Ambiguous {
                includes_root: false,
                members: Vec::new(),
            },
        })
    );
}

/// npm expands brace sequences such as `p{1..2}` too, so a member one names is never
/// hidden behind another pattern's; a brace or extglob the matcher does not expand leaves
/// the target unresolved rather than naming one member
#[test]
fn workspace_brace_sequences_and_unread_braces_never_hide_a_member() {
    let t = tempfile::tempdir().unwrap();
    let ws = t.path().join("ws");
    let bin_dir = ws.join("node_modules/@warpspec/linux-x64-gnu");
    fs::create_dir_all(&bin_dir).unwrap();
    for member in ["p1", "p2"] {
        fs::create_dir_all(ws.join("packages").join(member)).unwrap();
        fs::write(
            ws.join("packages").join(member).join("package.json"),
            format!(r#"{{"name":"{member}","dependencies":{{"warpspec":"0.2.1"}}}}"#),
        )
        .unwrap();
    }
    let owner = |workspaces: &str| {
        fs::write(
            ws.join("package.json"),
            format!(r#"{{"name":"root","private":true,"workspaces":{workspaces}}}"#),
        )
        .unwrap();
        owner_of(&at(&bin_dir), &env_with(Vec::new()))
    };
    let both = Owner::Npm(NpmScope::Workspace {
        root: ws.clone(),
        target: WorkspaceTarget::Ambiguous {
            includes_root: false,
            members: vec!["p1".to_owned(), "p2".to_owned()],
        },
    });
    assert_eq!(owner(r#"["packages/p1","packages/p{1..2}"]"#), both);
    assert_eq!(owner(r#"["packages/{p1,p2}"]"#), both);
    assert_eq!(
        owner(r#"["packages/p1","packages/p{01..2}"]"#),
        Owner::Npm(NpmScope::Workspace {
            root: ws.clone(),
            target: WorkspaceTarget::Unresolved {
                includes_root: false,
                members: vec!["p1".to_owned()],
                patterns: vec!["packages/p{01..2}".to_owned()],
            },
        })
    );
    assert_eq!(
        owner(r#"["packages/p1","packages/+(p2)"]"#),
        Owner::Npm(NpmScope::Workspace {
            root: ws.clone(),
            target: WorkspaceTarget::Unresolved {
                includes_root: false,
                members: vec!["p1".to_owned()],
                patterns: vec!["packages/+(p2)".to_owned()],
            },
        })
    );
}

/// A bracket class names the members npm's glob does, so a member that declares warpspec
/// beside the root is never hidden; a pattern the matcher cannot read leaves the target
/// unresolved rather than the root's alone
#[test]
fn workspace_classes_and_unread_patterns_never_hide_a_member() {
    let t = tempfile::tempdir().unwrap();
    let ws = t.path().join("ws");
    let bin_dir = ws.join("node_modules/@warpspec/linux-x64-gnu");
    fs::create_dir_all(&bin_dir).unwrap();
    for (dir, deps) in [
        ("packages/a", r#","dependencies":{"warpspec":"0.2.1"}"#),
        ("packages/b", ""),
    ] {
        fs::create_dir_all(ws.join(dir)).unwrap();
        fs::write(
            ws.join(dir).join("package.json"),
            format!(r#"{{"name":"review-{}"{deps}}}"#, &dir[dir.len() - 1..]),
        )
        .unwrap();
    }
    fs::write(
        ws.join("package.json"),
        r#"{"name":"root","private":true,"workspaces":["packages/[ab]"],"dependencies":{"warpspec":"0.2.1"}}"#,
    )
    .unwrap();
    let owner = owner_of(&at(&bin_dir), &env_with(Vec::new()));
    assert_eq!(
        owner,
        Owner::Npm(NpmScope::Workspace {
            root: ws.clone(),
            target: WorkspaceTarget::Ambiguous {
                includes_root: true,
                members: vec!["review-a".to_owned()],
            },
        })
    );
    assert_eq!(
        owner.upgrade_command(Wanted::Latest),
        format!(
            "npm --prefix {} install --workspace=<member> warpspec@latest (workspace root and members: review-a)",
            quote_arg(&ws.to_string_lossy(), cfg!(windows))
        )
    );

    // an extglob the matcher cannot read never leaves the root as the only owner
    fs::write(
        ws.join("package.json"),
        r#"{"name":"root","private":true,"workspaces":["packages/@(a|b)"],"dependencies":{"warpspec":"0.2.1"}}"#,
    )
    .unwrap();
    let owner = owner_of(&at(&bin_dir), &env_with(Vec::new()));
    assert_eq!(
        owner,
        Owner::Npm(NpmScope::Workspace {
            root: ws.clone(),
            target: WorkspaceTarget::Unresolved {
                includes_root: true,
                members: Vec::new(),
                patterns: vec!["packages/@(a|b)".to_owned()],
            },
        })
    );
    assert_eq!(
        owner.upgrade_command(Wanted::Latest),
        format!(
            "npm --prefix {} install --workspace=<member> warpspec@latest (warpspec could not read the workspace patterns packages/@(a|b), so it cannot tell which members declare warpspec; it is declared by the workspace root and maybe others)",
            quote_arg(&ws.to_string_lossy(), cfg!(windows))
        )
    );
}

/// npm applies workspace inclusions and `!` exclusions in declaration order, so a later
/// positive pattern re-includes a member excluded earlier
#[test]
fn npm_workspace_reinclude_after_exclusion_matches_in_order() {
    let t = tempfile::tempdir().unwrap();
    let ws = t.path().join("repo");
    let bin_dir = ws.join("node_modules/@warpspec/linux-x64-gnu");
    fs::create_dir_all(&bin_dir).unwrap();
    fs::create_dir_all(ws.join("packages/a")).unwrap();
    fs::create_dir_all(ws.join("packages/b")).unwrap();
    fs::write(
        ws.join("package.json"),
        r#"{"private":true,"workspaces":["packages/*","!packages/b","packages/b"]}"#,
    )
    .unwrap();
    fs::write(
        ws.join("packages/a/package.json"),
        r#"{"name":"a","version":"1.0.0","dependencies":{"warpspec":"0.2.1"}}"#,
    )
    .unwrap();
    fs::write(
        ws.join("packages/b/package.json"),
        r#"{"name":"b","version":"1.0.0","dependencies":{"warpspec":"0.2.1"}}"#,
    )
    .unwrap();
    let owner = owner_of(&at(&bin_dir), &env_with(Vec::new()));
    assert_eq!(
        owner,
        Owner::Npm(NpmScope::Workspace {
            root: ws.clone(),
            target: WorkspaceTarget::Ambiguous {
                includes_root: false,
                members: vec!["a".to_owned(), "b".to_owned()],
            },
        })
    );
    let v = Version::parse("v0.3.0").unwrap();
    assert_eq!(
        owner.upgrade_command(Wanted::Tag(&v)),
        format!(
            "npm --prefix {} install --workspace=<member> warpspec@0.3.0 (members: a, b)",
            quote_arg(&ws.to_string_lossy(), cfg!(windows))
        )
    );
}

/// Only an install nobody manages is replaced outright. Cargo's needs `--force`, and the rest
/// are never touched
#[test]
fn only_a_standalone_install_is_replaced_without_force() {
    let cargo = Owner::Cargo {
        root: PathBuf::from("/home/u/.cargo"),
    };
    for (owner, replace) in [
        (Owner::Standalone, Replace::Yes),
        (cargo, Replace::Forced),
        (Owner::Homebrew, Replace::Never),
        (Owner::Nix, Replace::Never),
        (Owner::Npm(NpmScope::Npx), Replace::Never),
    ] {
        assert_eq!(owner.replace(), replace, "{owner:?}");
    }
}
