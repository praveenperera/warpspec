//! `warpspec upgrade`: replaces this warpspec with a GitHub release's binary
//!
//! The archive is the one `.github/workflows/release.yml` uploads for this binary's target, and
//! nothing is extracted or replaced until its SHA-256 matches the release's `SHA256SUMS.txt`.
//! The new binary is written beside the old one and renamed over it, so a failed upgrade leaves
//! the old command working. An install a package manager owns (Homebrew, Nix, cargo, npm) is
//! left to it
//!
//! `WARPSPEC_UPGRADE_API` and `WARPSPEC_UPGRADE_DOWNLOAD` point the release lookup and the
//! downloads at a mirror; with either set, plain HTTP is allowed, which the tests use to serve
//! a release from a local server
//!
//! [`run`] is the command. In the order it uses them:
//!
//! - `owner` finds the install and who owns it, `workspace` and `glob` which npm workspace
//!   member declares it, and `command` what the owner's own upgrade command is
//! - `version` parses and orders versions
//! - `release` looks a release up, downloads it and checks it, in a `private_dir`
//! - `replace` locks the install and moves the new binary into place, through `platform` for
//!   what differs by operating system and `backup_swap` where a rename cannot replace a running
//!   executable

#[cfg(any(not(unix), test))]
mod backup_swap;
mod command;
mod glob;
mod owner;
mod platform;
mod private_dir;
mod release;
mod replace;
mod version;
mod workspace;

use crate::download;
use clap::Args;
use command::Wanted;
use owner::{Install, Replace};
use release::{Source, Target, reported_version};
use replace::{InstallLock, Staged, Staging, SwapError, remove_stale_staging};
use std::{cmp::Ordering, process::ExitCode};
use version::Version;

/// The repository whose releases hold the binaries
const REPO: &str = "praveenperera/warpspec";

const BIN: &str = "warpspec";

#[derive(Args)]
pub struct UpgradeArgs {
    /// Check for a newer release without downloading or replacing anything
    #[arg(long)]
    check: bool,
    /// Install a specific release tag, e.g. v0.3.0
    #[arg(long = "version", value_name = "TAG")]
    tag: Option<String>,
    /// Skip confirmation prompts before replacing warpspec
    #[arg(long, short = 'y')]
    yes: bool,
    /// Replace a binary in cargo's bin directory anyway, leaving cargo's install record stale
    #[arg(long)]
    force: bool,
    /// Print the line earlier upgraders and installers require of a new release
    #[arg(long, hide = true)]
    print_generator: bool,
}

/// What `upgrade --print-generator` prints. The `upgrade` command and the install scripts of
/// v0.3.0 to v0.4.0 run it on a downloaded release and refuse to install one that prints
/// anything else
const GENERATOR_MARKER: &str = "generator: builtin";

/// Whether the installed version needs replacing
#[derive(Debug, PartialEq, Eq)]
enum Status {
    UpToDate,
    Available,
    /// The installed version is newer than the latest release, as a build from master is
    Ahead,
}

fn status(installed: &Version, release: &Version) -> Status {
    match installed.cmp(release) {
        Ordering::Less => Status::Available,
        Ordering::Equal => Status::UpToDate,
        Ordering::Greater => Status::Ahead,
    }
}

pub fn run(args: &UpgradeArgs) -> ExitCode {
    match upgrade(args, &mut download::Terminal) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("warpspec: {e}");
            ExitCode::from(1)
        }
    }
}

fn upgrade(args: &UpgradeArgs, prompt: &mut impl download::Prompt) -> Result<(), String> {
    if args.print_generator {
        println!("{GENERATOR_MARKER}");
        return Ok(());
    }
    let installed = Version::parse(env!("CARGO_PKG_VERSION")).expect("the crate version parses");
    let install = Install::locate()?;
    let requested = args.tag.as_deref().map(Version::requested).transpose()?;
    let asked = requested.as_ref().map_or(Wanted::Latest, Wanted::Tag);
    let replace = install.owner.replace();
    let blocked = match replace {
        Replace::Yes => false,
        Replace::Forced => !args.force,
        Replace::Never => true,
    };
    if blocked && !args.check {
        let mut msg = format!(
            "{} is managed by {}; upgrade it with: {}",
            install.exe.display(),
            install.owner.name(),
            install.owner.upgrade_command(asked)
        );
        if replace == Replace::Forced {
            msg.push_str(" (or pass --force to replace it anyway)");
        }
        return Err(msg);
    }
    let target = Target::current().ok_or_else(|| {
        "no release binary is built for this platform; build with: cargo install --locked warpspec".to_owned()
    })?;

    let source = Source::from_env();
    let scratch = private_dir::scratch_dir()?;
    let wanted = match &requested {
        Some(v) => v.clone(),
        None => source.latest(&scratch)?,
    };
    let state = status(&installed, &wanted);

    if args.check {
        if requested.is_some() {
            source.require_release(&wanted, &scratch)?;
        }
        match state {
            Status::UpToDate => println!("warpspec {installed} is up to date"),
            Status::Ahead => {
                println!(
                    "warpspec {installed} is newer than release {}",
                    wanted.tag()
                )
            }
            Status::Available => {
                println!(
                    "warpspec {} is available (installed: {installed})",
                    wanted.tag()
                );
                // the tag the check named, or the latest a bare upgrade looks up
                println!("upgrade with: {}", install.owner.upgrade_command(asked));
            }
        }
        return Ok(());
    }
    // only the latest release is skipped when not newer; a named tag is installed as asked,
    // which is why an interrupted `--version TAG` upgrade is finished by repeating it, not by a
    // bare upgrade that may find nothing newer
    if requested.is_none() && state != Status::Available {
        println!(
            "warpspec {installed} is up to date (latest release {})",
            wanted.tag()
        );
        return Ok(());
    }

    if !args.yes
        && download::interactive()
        && !prompt.confirm(&format!(
            "Replace warpspec {installed} in {} with {}?",
            install.dir.display(),
            wanted.tag()
        ))
    {
        return Err("upgrade cancelled".to_owned());
    }

    let new_bin = source.fetch_binary(&wanted, target, &scratch)?;
    // one upgrade at a time per install, so two never interleave their renames
    let lock = InstallLock::acquire(&install.dir)?;
    // another upgrade may have installed a release at or past this one while this one waited
    // or downloaded, and a bare upgrade never moves the install back; a named tag still does
    if requested.is_none()
        && let Some(now) = reported_version(&install.exe)
        && now >= wanted
    {
        println!(
            "warpspec {now} is up to date (latest release {}); another upgrade installed it",
            wanted.tag()
        );
        return Ok(());
    }
    // the new binary is written in a directory of this upgrade's own beside the old one, so
    // moving it into place is a rename
    let staging = Staging::create(&lock, &install.dir)?;
    Staged::write(&staging, &new_bin, &install.exe)?
        .install()
        .map_err(SwapError::into_message)?;
    // only now that a working binary is in place can what earlier upgrades kept go
    remove_stale_staging(&lock, &install.dir, &install.exe, &staging);
    drop(staging);
    eprintln!(
        "warpspec: upgraded {installed} to {} in {}",
        wanted.tag(),
        install.dir.display()
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_a_newer_release_is_available() {
        let v = |s| Version::parse(s).unwrap();
        assert_eq!(status(&v("0.2.1"), &v("0.3.0")), Status::Available);
        assert_eq!(status(&v("0.3.0"), &v("0.3.0")), Status::UpToDate);
        assert_eq!(status(&v("0.4.0"), &v("0.3.0")), Status::Ahead);
    }
}
