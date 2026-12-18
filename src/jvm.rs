use std::collections::BTreeMap;
/// Which Java system-property defaults apply when `TLCGet("-Dname")` or `\cdot` runs
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum JvmProfile {
    /// Native warpspec commands (`check`, `tlc`, `gen`, `conform`): `\cdot` enabled by default
    #[default]
    Native,
    /// `warpspec java`: only `-D` properties passed on the `java` command line are set,
    /// matching plain `java -cp tla2tools.jar tlc2.TLC`
    Java,
}

/// Prefixes of Java system properties owned by the JVM itself: `-D` overrides on these keys
/// are overwritten or mutated by the JVM at startup and must never be trusted as effective
/// values for `TLCGet("-D...")`
const JVM_OWNED_PREFIXES: &[&str] = &[
    "java.", "javax.", "jdk.", "sun.", "com.sun.", "os.", "user.", "file.", "path.", "line.",
    "native.", "stdin.", "stdout.", "stderr.", "jvmci.", "awt.",
];

/// Whether `name` is a JVM-owned system property whose effective runtime value the JVM sets or
/// overrides itself regardless of `-D<name>=VALUE`
pub fn is_jvm_owned_property(name: &str) -> bool {
    JVM_OWNED_PREFIXES.iter().any(|p| name.starts_with(p))
}

/// The Java system properties a `java` command line sets (`-Dname=value`), which
/// `TLCGet("-Dname")` reads in TLC: by name, the last one given winning, as in Java, paired
/// with the [`JvmProfile`] selecting whether warpspec's native defaults apply. JVM-owned
/// properties are ignored as CLI overrides so the generator never treats a `-D` value as the
/// JVM's effective value
#[derive(Clone, Debug, Default, PartialEq, Eq)]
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

    /// The properties in name order
    pub fn iter(&self) -> impl Iterator<Item = (&str, &str)> {
        self.given.iter().map(|(n, v)| (n.as_str(), v.as_str()))
    }

    /// Converts into the shared semantic representation used by `warpspec-interp`.
    pub fn to_sema(&self) -> warpspec_interp::JvmProperties {
        let profile = match self.profile {
            JvmProfile::Native => warpspec_interp::JvmProfile::Native,
            JvmProfile::Java => warpspec_interp::JvmProfile::Java,
        };
        warpspec_interp::JvmProperties::from_parts(
            profile,
            self.iter()
                .map(|(k, v)| (k.to_owned(), v.to_owned()))
                .collect(),
        )
    }
}
