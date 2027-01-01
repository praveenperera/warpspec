//! The command that upgrades an install its owner manages, quoted for the user's shell

use super::{
    REPO,
    owner::{Manifest, NpmScope, Owner},
    version::Version,
    workspace::WorkspaceTarget,
};
use std::path::Path;

/// The release an upgrade asks for
#[derive(Clone, Copy)]
pub(super) enum Wanted<'a> {
    Latest,
    Tag(&'a Version),
}

impl Owner {
    /// The command that installs `wanted` where this install is
    pub(super) fn upgrade_command(&self, wanted: Wanted<'_>) -> String {
        self.upgrade_command_for(wanted, cfg!(windows))
    }

    fn upgrade_command_for(&self, wanted: Wanted<'_>, windows: bool) -> String {
        let quote = |path: &Path| quote_arg(&path.to_string_lossy(), windows);
        let npm_spec = match wanted {
            Wanted::Latest => "warpspec@latest".to_owned(),
            Wanted::Tag(v) => format!("warpspec@{v}"),
        };
        match self {
            Self::Standalone => match wanted {
                Wanted::Latest => "warpspec upgrade".to_owned(),
                Wanted::Tag(v) => format!("warpspec upgrade --version {}", v.tag()),
            },
            Self::Homebrew => "brew upgrade warpspec".to_owned(),
            Self::Nix => "the Nix profile or configuration that installed it".to_owned(),
            // --root names this install, as CARGO_INSTALL_ROOT or install.root could send a
            // bare `cargo install` elsewhere
            // from crates.io, where every release from FIRST_ON_CRATES_IO on is published (a
            // version without an operator installs exactly that version), else from the tag
            Self::Cargo { root } => {
                let source = match wanted {
                    Wanted::Latest => String::new(),
                    Wanted::Tag(v) if v.on_crates_io() => format!(" --version {v}"),
                    Wanted::Tag(v) => format!(" --git https://github.com/{REPO} --tag {}", v.tag()),
                };
                format!(
                    "cargo install --locked --force --root {}{source} warpspec",
                    quote(root)
                )
            }
            // --prefix names this install's prefix, which `npm install -g` alone may not
            Self::Npm(NpmScope::Global { prefix }) => {
                format!("npm install -g --prefix {} {npm_spec}", quote(prefix))
            }
            // --prefix targets the project without `cd ... &&`, which Windows PowerShell 5.1
            // rejects and cmd.exe refuses for UNC paths
            Self::Npm(NpmScope::Local { project, manifest }) => {
                let flags = match manifest {
                    Manifest::PackageJson => "",
                    Manifest::Absent => " --no-save --package-lock=false",
                };
                format!("npm --prefix {} install{flags} {npm_spec}", quote(project))
            }
            Self::Npm(NpmScope::Workspace { root, target }) => match target {
                WorkspaceTarget::Member(member) => format!(
                    "npm --prefix {} install --workspace={} {npm_spec}",
                    quote(root),
                    quote(Path::new(member))
                ),
                WorkspaceTarget::Ambiguous {
                    includes_root,
                    members,
                } => {
                    let base = format!(
                        "npm --prefix {} install --workspace=<member> {npm_spec}",
                        quote(root)
                    );
                    if members.is_empty() {
                        base
                    } else if *includes_root {
                        format!(
                            "{base} (workspace root and members: {})",
                            members.join(", ")
                        )
                    } else {
                        format!("{base} (members: {})", members.join(", "))
                    }
                }
                WorkspaceTarget::Unresolved {
                    includes_root,
                    members,
                    patterns,
                } => {
                    let mut known = Vec::new();
                    if *includes_root {
                        known.push("the workspace root".to_owned());
                    }
                    known.extend(members.iter().cloned());
                    let found = if known.is_empty() {
                        String::new()
                    } else {
                        format!("; it is declared by {} and maybe others", known.join(", "))
                    };
                    format!(
                        "npm --prefix {} install --workspace=<member> {npm_spec} (warpspec could not read the workspace patterns {}, so it cannot tell which members declare warpspec{found})",
                        quote(root),
                        patterns.join(", ")
                    )
                }
            },
            Self::Npm(NpmScope::Npx) => format!("npx {npm_spec}"),
        }
    }
}

/// `text` as one shell argument: bare when it holds only characters no shell treats specially,
/// else quoted (single quotes on Unix, double quotes on Windows, whose paths cannot hold `"`)
pub(super) fn quote_arg(text: &str, windows: bool) -> String {
    let text = if windows {
        plain_windows_path(text)
    } else {
        text.to_owned()
    };
    let safe = !text.is_empty()
        && text.chars().all(|c| {
            c.is_ascii_alphanumeric() || "/._-+:,@%".contains(c) || (windows && c == '\\')
        });
    if safe {
        text
    } else if windows {
        format!("\"{text}\"")
    } else {
        format!("'{}'", text.replace('\'', r"'\''"))
    }
}

/// A canonical Windows path without the verbatim prefix, which cmd and PowerShell need not
/// see: `\\?\UNC\server\share` is the network path `\\server\share`, and `\\?\C:\x` is `C:\x`
fn plain_windows_path(text: &str) -> String {
    if let Some(unc) = text.strip_prefix(r"\\?\UNC\") {
        format!(r"\\{unc}")
    } else {
        text.strip_prefix(r"\\?\").unwrap_or(text).to_owned()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;

    /// Each owner's command installs the asked-for release where the install is
    #[cfg(unix)]
    #[test]
    fn upgrade_commands_name_the_install() {
        let pkg = "warpspec";
        // releases before crates.io build from their tag
        let git = "--git https://github.com/praveenperera/warpspec";
        let rc = Version::parse("v0.3.0-rc.1").unwrap();
        let cases = [
            (
                Owner::Standalone,
                "warpspec upgrade".to_owned(),
                "warpspec upgrade --version v0.3.0-rc.1".to_owned(),
            ),
            (
                Owner::Homebrew,
                "brew upgrade warpspec".to_owned(),
                "brew upgrade warpspec".to_owned(),
            ),
            (
                Owner::Nix,
                "the Nix profile or configuration that installed it".to_owned(),
                "the Nix profile or configuration that installed it".to_owned(),
            ),
            (
                Owner::Cargo {
                    root: PathBuf::from("/home/u/.cargo"),
                },
                format!("cargo install --locked --force --root /home/u/.cargo {pkg}"),
                format!(
                    "cargo install --locked --force --root /home/u/.cargo {git} --tag v0.3.0-rc.1 {pkg}"
                ),
            ),
            (
                Owner::Cargo {
                    root: PathBuf::from("/opt/my tools/it's"),
                },
                format!("cargo install --locked --force --root '/opt/my tools/it'\\''s' {pkg}"),
                format!(
                    "cargo install --locked --force --root '/opt/my tools/it'\\''s' {git} --tag v0.3.0-rc.1 {pkg}"
                ),
            ),
            (
                Owner::Npm(NpmScope::Global {
                    prefix: PathBuf::from("/opt/npm"),
                }),
                "npm install -g --prefix /opt/npm warpspec@latest".to_owned(),
                "npm install -g --prefix /opt/npm warpspec@0.3.0-rc.1".to_owned(),
            ),
            (
                Owner::Npm(NpmScope::Local {
                    project: PathBuf::from("/srv/app"),
                    manifest: Manifest::PackageJson,
                }),
                "npm --prefix /srv/app install warpspec@latest".to_owned(),
                "npm --prefix /srv/app install warpspec@0.3.0-rc.1".to_owned(),
            ),
            (
                Owner::Npm(NpmScope::Local {
                    project: PathBuf::from("/srv/bare"),
                    manifest: Manifest::Absent,
                }),
                "npm --prefix /srv/bare install --no-save --package-lock=false warpspec@latest"
                    .to_owned(),
                "npm --prefix /srv/bare install --no-save --package-lock=false warpspec@0.3.0-rc.1"
                    .to_owned(),
            ),
            (
                Owner::Npm(NpmScope::Npx),
                "npx warpspec@latest".to_owned(),
                "npx warpspec@0.3.0-rc.1".to_owned(),
            ),
        ];
        for (owner, latest, tagged) in cases {
            assert_eq!(owner.upgrade_command(Wanted::Latest), latest, "{owner:?}");
            assert_eq!(owner.upgrade_command(Wanted::Tag(&rc)), tagged, "{owner:?}");
        }
        let cargo = Owner::Cargo {
            root: PathBuf::from("/home/u/.cargo"),
        };
        for (tag, source) in [
            ("v0.3.0", format!("{git} --tag v0.3.0")),
            ("v0.3.1-rc.1", format!("{git} --tag v0.3.1-rc.1")),
            ("v0.3.1", "--version 0.3.1".to_owned()),
            ("v0.4.0-rc.1", "--version 0.4.0-rc.1".to_owned()),
        ] {
            let v = Version::parse(tag).unwrap();
            assert_eq!(
                cargo.upgrade_command(Wanted::Tag(&v)),
                format!("cargo install --locked --force --root /home/u/.cargo {source} {pkg}"),
                "{tag}"
            );
        }
    }

    /// Canonical Windows paths lose their verbatim prefix but keep their root: a network share
    /// stays a UNC path, and each path stays one argument
    #[test]
    fn windows_paths_keep_their_root() {
        let win = |p| quote_arg(p, true);
        assert_eq!(win(r"\\?\UNC\server\share\tools"), r"\\server\share\tools");
        assert_eq!(
            win(r"\\?\UNC\server\my share\tools"),
            r#""\\server\my share\tools""#
        );
        assert_eq!(
            win(r"\\?\C:\Program Files\npm"),
            r#""C:\Program Files\npm""#
        );
        assert_eq!(win(r"\\?\C:\npm"), r"C:\npm");
        assert_eq!(win(r"\\server\share"), r"\\server\share");
        // Unix paths are never rewritten
        assert_eq!(quote_arg("/srv/a b", false), "'/srv/a b'");
        assert_eq!(quote_arg(r"\\?\UNC\x", false), r"'\\?\UNC\x'");
    }

    /// Windows npm upgrade commands avoid shell chaining (`&&`), so Windows PowerShell 5.1,
    /// PowerShell 7 and cmd.exe all parse them for local projects, workspaces, spaces and UNC paths
    #[test]
    fn windows_npm_upgrade_commands_are_powershell_5_1_safe() {
        let v = Version::parse("v0.3.0").unwrap();
        let cases = [
            (
                Owner::Npm(NpmScope::Local {
                    project: PathBuf::from(r"\\?\C:\Users\dev\my app"),
                    manifest: Manifest::PackageJson,
                }),
                Wanted::Latest,
                r#"npm --prefix "C:\Users\dev\my app" install warpspec@latest"#,
            ),
            (
                Owner::Npm(NpmScope::Local {
                    project: PathBuf::from(r"\\?\UNC\server\my share\bare"),
                    manifest: Manifest::Absent,
                }),
                Wanted::Tag(&v),
                r#"npm --prefix "\\server\my share\bare" install --no-save --package-lock=false warpspec@0.3.0"#,
            ),
            (
                Owner::Npm(NpmScope::Workspace {
                    root: PathBuf::from(r"\\?\C:\work\mono repo"),
                    target: WorkspaceTarget::Member("@acme/tool".to_owned()),
                }),
                Wanted::Tag(&v),
                r#"npm --prefix "C:\work\mono repo" install --workspace=@acme/tool warpspec@0.3.0"#,
            ),
            (
                Owner::Npm(NpmScope::Workspace {
                    root: PathBuf::from(r"\\?\UNC\server\share\mono"),
                    target: WorkspaceTarget::Ambiguous {
                        includes_root: true,
                        members: vec!["@acme/tool".to_owned(), "other".to_owned()],
                    },
                }),
                Wanted::Latest,
                r"npm --prefix \\server\share\mono install --workspace=<member> warpspec@latest (workspace root and members: @acme/tool, other)",
            ),
        ];
        for (owner, wanted, expected) in cases {
            let cmd = owner.upgrade_command_for(wanted, true);
            assert!(!cmd.contains("&&"), "unexpected shell chain in {cmd}");
            assert_eq!(cmd, expected);
        }
    }
}
