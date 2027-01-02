//! Which modules a module instantiates

use super::tree::{Ast, Module};
use super::walk::children;

impl Module {
    /// Every module name instantiated by this module, at top level or inside a `LET`
    pub fn instantiated_modules(&self) -> Vec<&str> {
        fn walk<'a>(a: &'a Ast, out: &mut Vec<&'a str>) {
            if let Ast::LetInstance(inst, _) = a {
                out.push(&inst.module);
            }
            for c in children(a) {
                walk(c, out);
            }
        }
        let mut out: Vec<&str> = self.instances.iter().map(|i| i.module.as_str()).collect();
        for d in &self.defs {
            walk(&d.body, &mut out);
        }
        for a in &self.assumes {
            walk(&a.expr, &mut out);
        }
        for i in &self.instances {
            for (_, e) in &i.subs {
                walk(e, &mut out);
            }
        }
        out
    }
}
