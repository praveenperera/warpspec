//! Required capability definitions and regression suites that must not be silently deleted

use std::path::Path;

use syn::Item;

use super::report::{Found, RuleKind};
use super::rules::{CapabilityRequirement, REQUIRED_CAPABILITIES};
use super::scan::parse;

pub(super) fn check_capabilities(root: &Path, found: &mut Found) {
    for req in REQUIRED_CAPABILITIES {
        let rule = RuleKind::MissingCapability { name: req.name };
        let path = root.join(req.file);
        if !path.is_file() {
            found.at_path(
                rule,
                Path::new(req.file),
                None,
                format!("required capability file is missing: {}", req.why),
            );
            continue;
        }
        if let Some((enum_name, variant_name)) = req.enum_variant {
            let Some((_, file)) = parse(root, &path, found) else {
                continue;
            };
            let present = has_enum_variant(&file.items, enum_name, variant_name);
            if !present {
                found.at_path(
                    rule,
                    Path::new(req.file),
                    None,
                    format!("missing `{enum_name}::{variant_name}`: {}", req.why),
                );
            }
        }
    }
}

fn has_enum_variant(items: &[Item], enum_name: &str, variant_name: &str) -> bool {
    items.iter().any(|item| match item {
        Item::Enum(e) if e.ident == enum_name => e.variants.iter().any(|v| v.ident == variant_name),
        Item::Mod(m) => m
            .content
            .as_ref()
            .is_some_and(|(_, inner)| has_enum_variant(inner, enum_name, variant_name)),
        _ => false,
    })
}

/// Keeps `CapabilityRequirement` referenced when inspected from tests
#[allow(dead_code)]
pub(super) const fn _req_count() -> usize {
    let _: &[CapabilityRequirement] = REQUIRED_CAPABILITIES;
    REQUIRED_CAPABILITIES.len()
}
