//! Shared Java system-property rules for `TLCGet("-D<name>")` and action composition (`\cdot`).
//!
//! `-D` properties and the `tlc2.tool.impl.Tool.cdot` toggle are resolved only through
//! [`JvmProperties`], so every engine has the same policy.

use std::collections::BTreeMap;

/// The Java property that makes TLC evaluate action composition (`Tool.CDOT_KEY`).
const CDOT_PROPERTY: &str = "tlc2.tool.impl.Tool.cdot";

/// The Java property TLC reads to discover custom `ITLCOverrides` classes
/// (`SpecProcessor.processModuleOverrides`).
pub const OVERRIDES_PROPERTY: &str = "tlc2.overrides.TLCOverrides";

/// The Java system properties of warpspec's native profile (`warpspec check` / `tlc` / `gen`),
/// where `\cdot` is enabled as if TLC were started with `-Dtlc2.tool.impl.Tool.cdot=true`.
const NATIVE_PROFILE: &[(&str, &str)] = &[(CDOT_PROPERTY, "true")];

/// Prefixes of Java system properties owned by the JVM itself: the JVM populates them at
/// startup and overwrites or mutates many of them regardless of `-D<name>=VALUE` on the
/// command line, so reading one through `TLCGet("-D...")` without Java cannot trust either a
/// default or a CLI `-D` override.
const JVM_OWNED_PREFIXES: &[&str] = &[
    "java.", "javax.", "jdk.", "sun.", "com.sun.", "os.", "user.", "file.", "path.", "line.",
    "native.", "stdin.", "stdout.", "stderr.", "jvmci.", "awt.",
];

/// Prefixes of properties owned by TLC, SANY or their runtime utilities: TLC itself may set
/// some as it runs (for example under `-simulate`), so an absent value is unknown without TLC.
const TLC_OWNED_PREFIXES: &[&str] = &["tlc2.", "tla2sany.", "util."];

/// Whether `name` is a JVM-owned system property whose effective runtime value the JVM sets or
/// overrides itself regardless of `-D<name>=VALUE`.
fn is_jvm_owned_property(name: &str) -> bool {
    JVM_OWNED_PREFIXES.iter().any(|p| name.starts_with(p))
}

/// How the JVM and TLC treat a system property read through `TLCGet("-D<name>")`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PropertyPolicy {
    /// Owned by the JVM: effective value is determined by the JVM and cannot be trusted from
    /// CLI `-D` overrides or synthesized when absent.
    JvmOwned,
    /// `tlc2.tool.impl.Tool.cdot`: controlled by `-D`, defaulting to `"true"` under
    /// [`JvmProfile::Native`] and unset under [`JvmProfile::Java`].
    Cdot,
    /// Other TLC / SANY / util property: uses an explicit `-D` value when given, refused when
    /// absent because TLC may set it at run time.
    TlcOwned,
    /// User-defined property: uses the last `-D` value when given, else returns the bare key.
    User,
}

impl PropertyPolicy {
    fn of(name: &str) -> Self {
        if name == CDOT_PROPERTY {
            Self::Cdot
        } else if is_jvm_owned_property(name) {
            Self::JvmOwned
        } else if TLC_OWNED_PREFIXES.iter().any(|p| name.starts_with(p)) {
            Self::TlcOwned
        } else {
            Self::User
        }
    }
}

/// Outcome of resolving `TLCGet("-D...")` without a JVM.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JvmPropertyError {
    /// `TLCGet("-D")`: Java's `System.getProperty("", "-D")` throws `IllegalArgumentException`
    /// (`key can't be empty`), which TLC reports as an evaluation error.
    EmptyKey,
    /// Property whose effective value depends on a JVM or TLC runtime default warpspec cannot
    /// synthesize soundly without Java.
    Unsupported(String),
}

/// Which Java system-property defaults apply when `TLCGet("-D<name>")` or `\cdot` runs.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum JvmProfile {
    /// Native warpspec invocation (`check`, `tlc`, `gen`): applies `NATIVE_PROFILE` (`cdot=true`).
    #[default]
    Native,
    /// Explicit `warpspec java` invocation: only properties passed on the `java` command line
    /// are set, matching `java -cp tla2tools.jar tlc2.TLC` (where `cdot` is unset by default).
    Java,
}

/// The Java system properties of the TLC run, as `TLCGet("-D<name>")` reads them: those a
/// `java` command line set (`warpspec java -Dname=value`), else `NATIVE_PROFILE` under
/// [`JvmProfile::Native`], else none, for which TLC answers the key itself.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct JvmProperties {
    profile: JvmProfile,
    given: BTreeMap<String, String>,
}

impl JvmProperties {
    /// Properties for a `warpspec java` invocation (no implicit `cdot=true`)
    pub fn java() -> Self {
        Self {
            profile: JvmProfile::Java,
            given: BTreeMap::new(),
        }
    }

    /// Sets `name` to `value`, replacing any value given before; ignores JVM-owned properties
    /// whose effective value the JVM sets or overrides itself
    pub fn set(&mut self, name: &str, value: &str) {
        if is_jvm_owned_property(name) {
            return;
        }
        self.given.insert(name.to_string(), value.to_string());
    }

    /// The value of property `name`, if one was given
    pub fn get(&self, name: &str) -> Option<&str> {
        self.given.get(name).map(String::as_str)
    }

    /// Whether the command line sets flag `name` to true, as Java's `Boolean.getBoolean` reads it
    pub fn sets(&self, name: &str) -> bool {
        self.get(name)
            .is_some_and(|v| v.eq_ignore_ascii_case("true"))
    }

    /// The properties in name order
    pub fn iter(&self) -> impl Iterator<Item = (&str, &str)> {
        self.given.iter().map(|(n, v)| (n.as_str(), v.as_str()))
    }

    /// Properties with explicit `profile` and map of given `name -> value` pairs.
    pub fn from_parts(profile: JvmProfile, given: BTreeMap<String, String>) -> Self {
        Self { profile, given }
    }

    /// The properties of `NAME=VALUE` pairs under `profile`, the last value of a name winning.
    pub fn parse<'s>(
        profile: JvmProfile,
        pairs: impl IntoIterator<Item = &'s str>,
    ) -> Result<Self, String> {
        let mut given = BTreeMap::new();
        for pair in pairs {
            let (name, value) = pair
                .split_once('=')
                .ok_or_else(|| format!("--jvm-property {pair}: expected NAME=VALUE"))?;
            given.insert(name.to_string(), value.to_string());
        }
        Ok(Self { profile, given })
    }

    /// Resolves `TLCGet(key)` for a `-D` key: `System.getProperty(name, key)`, which raises for
    /// an empty name and answers `key` for a user property the JVM does not have.
    pub fn get_tlc(&self, key: &str) -> Result<String, JvmPropertyError> {
        let name = key.strip_prefix("-D").unwrap_or(key);
        if name.is_empty() {
            return Err(JvmPropertyError::EmptyKey);
        }
        match PropertyPolicy::of(name) {
            PropertyPolicy::JvmOwned => Err(JvmPropertyError::Unsupported(format!(
                "TLCGet(\"{key}\") reads a Java system property the JVM owns, whose effective value warpspec cannot know without Java (the JVM sets or overrides it regardless of -D{name})"
            ))),
            PropertyPolicy::Cdot => {
                let value =
                    self.given
                        .get(name)
                        .map(String::as_str)
                        .or_else(|| match self.profile {
                            JvmProfile::Native => NATIVE_PROFILE
                                .iter()
                                .find(|(n, _)| *n == name)
                                .map(|(_, v)| *v),
                            JvmProfile::Java => None,
                        });
                Ok(value.unwrap_or(key).to_string())
            }
            PropertyPolicy::TlcOwned => match self.given.get(name) {
                Some(v) => Ok(v.clone()),
                None => Err(JvmPropertyError::Unsupported(format!(
                    "TLCGet(\"{key}\") reads a Java system property TLC may set itself, whose value warpspec cannot know without Java; set it with -D{name}=VALUE"
                ))),
            },
            PropertyPolicy::User => match self.given.get(name) {
                Some(v) => Ok(v.clone()),
                None => Ok(key.to_string()),
            },
        }
    }

    /// Why TLC would refuse `\cdot` under these properties (`Boolean.getBoolean`, which takes
    /// only `true` in any case), or `None` when `\cdot` is enabled.
    pub fn cdot_disabled(&self) -> Option<String> {
        match (self.profile, self.given.get(CDOT_PROPERTY)) {
            (_, Some(v)) if v.eq_ignore_ascii_case("true") => None,
            (_, Some(v)) => Some(format!("the command line sets it to {v:?}")),
            (JvmProfile::Native, None) => None,
            (JvmProfile::Java, None) => Some("the Java command line did not set it".into()),
        }
    }

    /// The explicit index when it adds custom classes or disables the default index
    pub fn custom_override_index(&self) -> Option<&str> {
        let value = self.given.get(OVERRIDES_PROPERTY)?;
        let sep = if cfg!(windows) { ';' } else { ':' };
        let mut classes = value.split(sep).filter(|s| !s.is_empty()).peekable();
        (classes.peek().is_none() || classes.any(|name| name != OVERRIDES_PROPERTY))
            .then_some(value)
    }
}

/// Java's Random stream used by TLC's RandomEnumerableValues, independent of walk choices
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EnumerableRandom(u64);

impl EnumerableRandom {
    const MULTIPLIER: u64 = 0x5deece66d;

    /// Start at the original seed, before the simulator advances its separate aril
    pub fn new(seed: u64) -> Self {
        Self(seed ^ Self::MULTIPLIER)
    }

    fn next(&mut self, bits: u32) -> u64 {
        self.0 = self.0.wrapping_mul(Self::MULTIPLIER).wrapping_add(11) & ((1 << 48) - 1);
        self.0 >> (48 - bits)
    }

    /// Index selected by IntervalValue and SetEnumValue via floor(nextDouble() * size)
    pub fn index(&mut self, size: u64) -> u64 {
        let mantissa = (self.next(26) << 27) + self.next(27);
        scaled(mantissa, size)
    }
}

/// `floor(mantissa / 2^53 * size)`, in doubles as Java computes it. A size past 2^53, which only
/// a 64-bit check has, can round up to the next double, so the index is kept below it
fn scaled(mantissa: u64, size: u64) -> u64 {
    let index = ((mantissa as f64 / (1u64 << 53) as f64) * size as f64) as u64;
    index.min(size.saturating_sub(1))
}

impl Default for EnumerableRandom {
    fn default() -> Self {
        Self::new(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_draw_stays_inside_a_set_a_double_cannot_count() {
        const LAST: u64 = (1 << 53) - 1;
        assert_eq!(scaled(0, 6), 0);
        assert_eq!(scaled(LAST, 6), 5);
        assert_eq!(scaled(1 << 52, 1 << 31), 1 << 30);
        for size in [(1 << 54) + 3, i64::MAX as u64, u64::MAX] {
            let index = scaled(LAST, size);
            assert!(index < size && index > size / 2, "{index} of {size}");
        }
    }

    #[test]
    fn java_profile_and_set_ignore_jvm_owned_properties() {
        let mut props = JvmProperties::java();
        assert!(props.cdot_disabled().is_some());
        assert!(JvmProperties::default().cdot_disabled().is_none());

        props.set("java.version", "17");
        props.set("os.name", "fake");
        props.set("custom.key", "first");
        props.set("custom.key", "second");
        props.set(CDOT_PROPERTY, "true");

        assert_eq!(props.get("java.version"), None);
        assert_eq!(props.get("os.name"), None);
        assert_eq!(props.get("custom.key"), Some("second"));
        assert_eq!(props.cdot_disabled(), None);
        assert_eq!(
            props.iter().collect::<Vec<_>>(),
            vec![("custom.key", "second"), (CDOT_PROPERTY, "true")]
        );
    }
}
