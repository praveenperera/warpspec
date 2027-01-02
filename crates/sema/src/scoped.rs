//! Where a lowered definition was written: the module whose text defines it and its name
//! there, which a cfg override scoped `<-[M]` names

use warpspec_syntax::lower::{Def, Module};

/// The module and name the definition `d` of module `md` was written as
pub fn written_as(md: &Module, d: &Def) -> (String, String) {
    match &d.origin {
        Some(copied) => (copied.module.clone(), copied.name.clone()),
        None => (md.name.clone(), d.name.clone()),
    }
}
