//! Local copies of the `STANDARD` modules, delegating built-in identity and proof-module
//! shadowing rules to [`warpspec_sema::shadow`].

use warpspec_syntax::SourceFile;

pub use warpspec_sema::shadow::Ignored;

use crate::bundled;

/// What the generator does with a module the spec loads, decided once from its source.
#[derive(Debug)]
pub enum Loaded {
    /// A module outside `STANDARD`, lowered from its source.
    Lowered,
    /// A `STANDARD` module with its built-in text (`warpspec_sema::same_module_text`).
    BuiltIn,
    /// A local proof module whose text differs from the built-in one but holds only theorems
    /// and non-shadowing definitions.
    Theorems,
    /// A local copy holding something TLC evaluates that the generator would ignore.
    Ignored(Ignored),
}

impl Loaded {
    /// How the generator treats `file`.
    pub fn of(file: &SourceFile) -> Self {
        match warpspec_sema::shadow::Loaded::of(file, bundled::evaluated_natively) {
            warpspec_sema::shadow::Loaded::Lowered => Self::Lowered,
            warpspec_sema::shadow::Loaded::BuiltIn => Self::BuiltIn,
            warpspec_sema::shadow::Loaded::Theorems => Self::Theorems,
            warpspec_sema::shadow::Loaded::Ignored(why) => Self::Ignored(why),
        }
    }
}
