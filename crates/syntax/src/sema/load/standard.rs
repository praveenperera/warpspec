//! The standard modules built into this crate, and their one parse per thread

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use crate::{ast, parser};

thread_local! {
    /// The parsed standard modules, which most specs extend, so that checking many specs
    /// parses each once
    static STANDARD_PARSED: RefCell<HashMap<Rc<str>, Rc<ast::Module>>> =
        RefCell::new(HashMap::new());
    /// Parsed in-memory library modules (such as CommunityModules), bounded so tests with
    /// generated libraries cannot grow memory without limit
    static LIBRARY_PARSED: RefCell<HashMap<Rc<str>, Rc<ast::Module>>> =
        RefCell::new(HashMap::new());
}

const MAX_LIBRARY_PARSED: usize = 256;

/// The standard modules of `tla2tools.jar`, which SANY finds when no directory has them
pub(crate) const STANDARD_MODULES: &[(&str, &str)] = &[
    ("Bags", include_str!("../../../stdlib/Bags.tla")),
    ("FiniteSets", include_str!("../../../stdlib/FiniteSets.tla")),
    ("Integers", include_str!("../../../stdlib/Integers.tla")),
    ("Json", include_str!("../../../stdlib/Json.tla")),
    ("Naturals", include_str!("../../../stdlib/Naturals.tla")),
    (
        "Randomization",
        include_str!("../../../stdlib/Randomization.tla"),
    ),
    ("RealTime", include_str!("../../../stdlib/RealTime.tla")),
    ("Reals", include_str!("../../../stdlib/Reals.tla")),
    ("Sequences", include_str!("../../../stdlib/Sequences.tla")),
    ("TLC", include_str!("../../../stdlib/TLC.tla")),
    ("TLCExt", include_str!("../../../stdlib/TLCExt.tla")),
    ("Toolbox", include_str!("../../../stdlib/Toolbox.tla")),
    ("_CBORTrace", include_str!("../../../stdlib/_CBORTrace.tla")),
    ("_DotTrace", include_str!("../../../stdlib/_DotTrace.tla")),
    ("_JsonTrace", include_str!("../../../stdlib/_JsonTrace.tla")),
    ("_Possible", include_str!("../../../stdlib/_Possible.tla")),
    (
        "_TLAPlusCounterExample",
        include_str!("../../../stdlib/_TLAPlusCounterExample.tla"),
    ),
    (
        "_TLCActionTrace",
        include_str!("../../../stdlib/_TLCActionTrace.tla"),
    ),
    ("_TLCTESpec", include_str!("../../../stdlib/_TLCTESpec.tla")),
    ("_TLCTrace", include_str!("../../../stdlib/_TLCTrace.tla")),
    (
        "_TLCTracePlain",
        include_str!("../../../stdlib/_TLCTracePlain.tla"),
    ),
];

/// The text of standard module `name` built into this crate, which SANY finds when no
/// directory has the module
pub fn standard_source(name: &str) -> Option<&'static str> {
    STANDARD_MODULES
        .iter()
        .find(|(standard, _)| *standard == name)
        .map(|&(_, src)| src)
}

/// Parses the embedded standard module `name`, whose text is `src`, once per thread
pub(super) fn parse_standard(
    name: &Rc<str>,
    src: &str,
) -> Result<Rc<ast::Module>, parser::ParseError> {
    if let Some(module) = STANDARD_PARSED.with_borrow(|parsed| parsed.get(name).cloned()) {
        return Ok(module);
    }
    let module = Rc::new(parser::parse_tree(src)?.module);
    STANDARD_PARSED.with_borrow_mut(|parsed| parsed.insert(name.clone(), module.clone()));
    Ok(module)
}

/// Parses an in-memory library module once per thread per distinct source text
pub(super) fn parse_library(text: &Rc<str>) -> Result<Rc<ast::Module>, parser::ParseError> {
    if let Some(module) = LIBRARY_PARSED.with_borrow(|parsed| parsed.get(text).cloned()) {
        return Ok(module);
    }
    let module = Rc::new(parser::parse_tree(text)?.module);
    LIBRARY_PARSED.with_borrow_mut(|parsed| {
        if parsed.len() < MAX_LIBRARY_PARSED {
            parsed.insert(text.clone(), module.clone());
        }
    });
    Ok(module)
}
