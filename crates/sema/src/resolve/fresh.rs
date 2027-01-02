//! The variables an ENABLED, WF or SF primes apart, by the scope the statement is written in

use crate::hir::OpId;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;
use std::sync::Arc;
use warpspec_syntax::lower::{Ast, Def, Name, SiteId};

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
    /// The scope of each ENABLED, WF and SF a definition stated inside an instance holds, and
    /// of each application there that passes an operator to a parameter of [`Branched`], by the
    /// site of the node or of the applied name; one not listed is stated outside every instance
    at: HashMap<SiteId, DefScope>,
    /// The operator an operator `h` is read as under an ENABLED priming apart the variables
    /// `f` of those `h`'s scope holds: `h`'s copy that reads them as its own, or `h` itself
    /// where none of the operators it reaches reads one
    pub special: HashMap<(OpId, BTreeSet<String>), OpId>,
    /// The operator parameters each definition reads under an ENABLED it states
    pub(super) branched: Rc<Branched>,
}

/// The operator parameters read under an ENABLED, by the definition that takes them
///
/// TLC evaluates the body of an operator argument, or of a LET operator with parameters, in the
/// context of its use. Where an ENABLED stands between the two, it primes apart every variable
/// an instance substitutes in the module the body is written in. So each parameter listed here
/// is followed, past the ones its definition writes, by one that takes the argument as such an
/// ENABLED reads it
#[derive(Clone, Debug, Default)]
pub struct Branched {
    /// The positions of a global or LET definition's parameters, by the definition's address,
    /// which the loader keeps alive while it resolves
    params: HashMap<usize, Rc<[u32]>>,
    /// Those of each global operator, by its id's index
    ops: Vec<Rc<[u32]>>,
}

impl Branched {
    /// Lists the parameter at `position` of `d`, and tells whether it was not listed
    pub fn insert(&mut self, d: &Def, position: u32) -> bool {
        let listed = self.of(d);
        if listed.contains(&position) {
            return false;
        }
        let all: BTreeSet<u32> = listed.iter().copied().chain([position]).collect();
        self.params.insert(address(d), all.into_iter().collect());
        true
    }

    /// The arities of the parameters `d` takes: those it writes, then one for each listed
    pub fn arities(&self, d: &Def) -> Vec<u32> {
        let written = d.op_arity.iter().map(|&a| a as u32);
        let again = self.of(d);
        let again = again.iter().map(|&i| d.op_arity[i as usize] as u32);
        written.chain(again).collect()
    }

    /// Numbers the lists of the global operators, whose definitions are `defs`
    pub fn number(&mut self, defs: &[Arc<Def>]) {
        self.ops = defs.iter().map(|d| self.of(d)).collect();
    }

    /// The positions listed for global operator `id`, in order
    pub(super) fn of_op(&self, id: OpId) -> Rc<[u32]> {
        self.ops.get(id.index()).cloned().unwrap_or_default()
    }

    /// The positions listed for `d`, in order
    pub fn of(&self, d: &Def) -> Rc<[u32]> {
        self.params.get(&address(d)).cloned().unwrap_or_default()
    }
}

fn address(d: &Def) -> usize {
    std::ptr::from_ref(d).addr()
}

impl FreshScopes {
    /// Fresh scopes with the variables' slots, each operator's scope and the copies that
    /// read them apart, before any ENABLED is placed
    pub fn new(
        slots: HashMap<String, u32>,
        ops: Vec<DefScope>,
        special: HashMap<(OpId, BTreeSet<String>), OpId>,
        branched: Branched,
    ) -> Self {
        FreshScopes {
            slots,
            ops,
            at: HashMap::new(),
            special,
            branched: Rc::new(branched),
        }
    }

    /// The parameters the definitions read under an ENABLED
    pub fn branched(&self) -> &Branched {
        &self.branched
    }

    /// Places the ENABLED, WF or SF `a`, or the application `a` that passes an operator to a
    /// parameter of [`Branched`], in a definition stated in `scope`; one node two definitions
    /// state in different scopes, as a shared copy of a tree does, is refused wherever it
    /// primes apart
    pub fn place(&mut self, a: &Ast, scope: &DefScope) {
        let site = match a {
            Ast::Temporal(_, _, site) => site.id(),
            Ast::Apply(name, _) => name.site(),
            _ => return,
        };
        self.at
            .entry(site)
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

    /// The scope of the definition that states the application of `name`, where it is placed
    pub(super) fn scope_of(&self, name: &Name) -> Option<&DefScope> {
        self.at.get(&name.site())
    }

    /// Whether `a` is an ENABLED, or a WF or SF whose ENABLED it implies
    pub fn primes_apart(a: &Ast) -> bool {
        matches!(a, Ast::Temporal("ENABLED" | "WF" | "SF", _, _))
    }
}
