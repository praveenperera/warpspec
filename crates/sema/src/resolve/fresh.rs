//! The variables an ENABLED, WF or SF primes apart, by the scope the statement is written in

use crate::hir::OpId;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;
use warpspec_syntax::lower::{Ast, SiteId};

/// The variables an ENABLED stated in an instantiated module's definition primes as its own:
/// the substituted variables of the instances that enclose the statement, each named by its
/// substitution's definition (`I!__sub_x`) or, substituted implicitly, by its own name
pub type Scope = Rc<BTreeSet<String>>;

/// Where a definition is stated, as it decides which variables an ENABLED in it primes apart
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DefScope {
    /// In no instance that substitutes a variable
    Outside,
    /// In instances that substitute these variables
    Inside(Scope),
    /// In two loaded modules that define it alike, inside different instances, or in two
    /// definitions that share its tree inside different instances, which one namespace cannot
    /// tell apart, so an ENABLED in it or reaching it is refused
    Ambiguous,
}

impl DefScope {
    /// The variables of `f` a definition stated here primes apart too, none where it is
    /// stated outside every instance
    pub fn narrowed(&self, f: &BTreeSet<String>) -> Option<BTreeSet<String>> {
        match self {
            DefScope::Inside(s) => {
                let both: BTreeSet<String> = f.intersection(s).cloned().collect();
                (!both.is_empty()).then_some(both)
            }
            DefScope::Outside | DefScope::Ambiguous => None,
        }
    }
}

/// The variables the instances' ENABLEDs prime apart (see [`Scope`]), and the operators that
/// read them so
#[derive(Debug, Default)]
pub struct FreshScopes {
    /// Each such variable's slot in an ENABLED's witness, past the state's variables
    pub slots: HashMap<String, u32>,
    /// Each global operator's [`DefScope`], by its id's index
    pub ops: Vec<DefScope>,
    /// The scope of each ENABLED, WF and SF a definition stated inside an instance holds, by
    /// the node's site; an ENABLED not listed is stated outside every instance
    at: HashMap<SiteId, DefScope>,
    /// The operator an operator `h` is read as under an ENABLED priming apart the variables
    /// `f` of those `h`'s scope holds: `h`'s copy that reads them as its own, or `h` itself
    /// where none of the operators it reaches reads one
    pub special: HashMap<(OpId, BTreeSet<String>), OpId>,
}

impl FreshScopes {
    /// Fresh scopes with the variables' slots, each operator's scope and the copies that
    /// read them apart, before any ENABLED is placed
    pub fn new(
        slots: HashMap<String, u32>,
        ops: Vec<DefScope>,
        special: HashMap<(OpId, BTreeSet<String>), OpId>,
    ) -> Self {
        FreshScopes {
            slots,
            ops,
            at: HashMap::new(),
            special,
        }
    }

    /// Places the ENABLED, WF or SF `a` in a definition stated in `scope`; one node two
    /// definitions state in different scopes, as a shared copy of a tree does, is refused
    /// wherever it primes apart
    pub fn place(&mut self, a: &Ast, scope: &DefScope) {
        let Ast::Temporal(_, _, site) = a else {
            return;
        };
        self.at
            .entry(site.id())
            .and_modify(|was| {
                if was != scope {
                    *was = DefScope::Ambiguous;
                }
            })
            .or_insert_with(|| scope.clone());
    }

    /// The scope of the definition that states the ENABLED, WF or SF `a`, where it is placed
    pub fn scope_at(&self, a: &Ast) -> Option<&DefScope> {
        match a {
            Ast::Temporal(_, _, site) => self.at.get(&site.id()),
            _ => None,
        }
    }

    /// Whether `a` is an ENABLED, or a WF or SF whose ENABLED it implies
    pub fn primes_apart(a: &Ast) -> bool {
        matches!(a, Ast::Temporal("ENABLED" | "WF" | "SF", _, _))
    }
}
