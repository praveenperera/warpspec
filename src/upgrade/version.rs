//! Release versions, parsed strictly and ordered as semver orders them

use std::{cmp::Ordering, fmt};

/// The oldest release this command installs, its prereleases included
pub(super) const OLDEST_INSTALLABLE: (u64, u64, u64) = (0, 3, 0);

/// One dot-separated part of a prerelease, ordered as semver orders them: numbers below names
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum PreIdent {
    Num(u64),
    Name(String),
}

/// A release version, `MAJOR.MINOR.PATCH` with an optional `-PRERELEASE`
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Version {
    core: (u64, u64, u64),
    pre: Vec<PreIdent>,
    text: String,
}

/// The first release published to crates.io; `cargo install` builds older ones from their tag
pub(super) const FIRST_ON_CRATES_IO: (u64, u64, u64) = (0, 3, 1);

impl Version {
    /// Whether crates.io has this release: every release from [`FIRST_ON_CRATES_IO`] on, which
    /// a prerelease of that version comes before
    pub(super) fn on_crates_io(&self) -> bool {
        self.core > FIRST_ON_CRATES_IO || (self.core == FIRST_ON_CRATES_IO && self.pre.is_empty())
    }

    /// The release a `--version TAG` names, refusing one too old to install
    pub(super) fn requested(tag: &str) -> Result<Self, String> {
        let version = Self::parse(tag)?;
        if version.core < OLDEST_INSTALLABLE {
            let (major, minor, patch) = OLDEST_INSTALLABLE;
            return Err(format!(
                "warpspec {} is too old to install; the oldest supported release is v{major}.{minor}.{patch}",
                version.tag()
            ));
        }
        Ok(version)
    }

    /// Parses `v?MAJOR.MINOR.PATCH(-PRERELEASE)?` strictly: numbers without leading zeros and
    /// prerelease identifiers of `[0-9A-Za-z-]`. Build metadata is refused, as dropping it
    /// would fetch another release than the tag named
    pub(super) fn parse(text: &str) -> Result<Self, String> {
        let bad = || format!("{text:?} is not a version such as 0.3.0, v0.3.0 or v0.3.0-rc.1");
        let bare = text.strip_prefix('v').unwrap_or(text);
        let (core, pre) = bare
            .split_once('-')
            .map_or((bare, None), |(c, p)| (c, Some(p)));
        let number = |n: &str| {
            let digits = !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit());
            let leading_zero = n.len() > 1 && n.starts_with('0');
            (digits && !leading_zero)
                .then(|| n.parse::<u64>().ok())
                .flatten()
        };
        let nums: Vec<u64> = core
            .split('.')
            .map(|n| number(n).ok_or_else(bad))
            .collect::<Result<_, _>>()?;
        let [major, minor, patch] = nums[..] else {
            return Err(bad());
        };
        let pre = match pre {
            None => Vec::new(),
            Some(p) => p
                .split('.')
                .map(|id| {
                    let allowed = |b: u8| b.is_ascii_alphanumeric() || b == b'-';
                    if id.is_empty() || !id.bytes().all(allowed) {
                        Err(bad())
                    } else if id.bytes().all(|b| b.is_ascii_digit()) {
                        number(id).map(PreIdent::Num).ok_or_else(bad)
                    } else {
                        Ok(PreIdent::Name(id.to_owned()))
                    }
                })
                .collect::<Result<_, _>>()?,
        };
        Ok(Self {
            core: (major, minor, patch),
            pre,
            text: bare.to_owned(),
        })
    }

    /// The release tag naming this version
    pub(super) fn tag(&self) -> String {
        format!("v{}", self.text)
    }
}

impl Ord for Version {
    fn cmp(&self, other: &Self) -> Ordering {
        self.core.cmp(&other.core).then_with(|| {
            // a prerelease comes before its release
            match (self.pre.is_empty(), other.pre.is_empty()) {
                (true, true) => Ordering::Equal,
                (true, false) => Ordering::Greater,
                (false, true) => Ordering::Less,
                (false, false) => self.pre.cmp(&other.pre),
            }
        })
    }
}

impl PartialOrd for Version {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl fmt::Display for Version {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn versions_order_as_semver() {
        let v = |s| Version::parse(s).unwrap();
        assert!(v("0.2.1") < v("v0.3.0"));
        assert!(v("0.3.0-rc.1") < v("0.3.0"));
        assert!(v("0.3.0-rc.2") < v("0.3.0-rc.10"));
        assert!(v("0.3.0-alpha") < v("0.3.0-beta"));
        assert!(v("0.3.0-rc.1") < v("0.3.0-rc.1.x"));
        assert_eq!(v("v1.2.3"), v("1.2.3"));
        assert_eq!(v("1.2.3").tag(), "v1.2.3");
        for bad in [
            "",
            "1.2",
            "1.2.3.4",
            "v1.x.3",
            "1.2.3-",
            "1.2.3-a..b",
            "1.2.3+build.1",
            "99.0.0-rc/name",
            "1.2.3 ",
            " 1.2.3",
            "01.2.3",
            "1.+2.3",
            "1.2.3-rc.01",
            "1.2.3-\"x",
            "vv1.2.3",
        ] {
            assert!(Version::parse(bad).is_err(), "{bad} parsed");
        }
    }

    /// A tag names a release from v0.3.0 on, its prereleases included
    #[test]
    fn requested_releases_start_at_the_oldest_supported() {
        for old in ["v0.1.0", "0.2.1", "v0.2.99", "v0.2.99-rc.1"] {
            let err = Version::requested(old).unwrap_err();
            assert!(err.contains("is too old to install"), "{old}: {err}");
            assert!(err.contains("v0.3.0"), "{old}: {err}");
        }
        for new in ["v0.3.0-rc.1", "v0.3.0", "1.0.0"] {
            let version = Version::requested(new).unwrap();
            assert_eq!(version, Version::parse(new).unwrap(), "{new}");
        }
    }
}
