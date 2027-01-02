//! A module can hold several operators of one name, such as its own `K` beside the one a bare
//! INSTANCE copies in. SANY points each use at the declaration its own module reads, so a cfg
//! override of one leaves the uses of the others alone (TLC 2026.11.28). An override scoped to
//! a module reaches the copies of its definitions, whatever an INSTANCE passes them

use crate::support::{Tlc, assert_report, check, check_every_run, write_module, write_spec};

/// What TLC answers reading the operators of a case
enum Answer {
    /// They equal this expression of `x`
    Holds(&'static str),
    /// The cfg overrides an operator the named module does not declare (exit 151)
    Undeclared(&'static str),
    /// A value, which warpspec refuses to compute
    Refused,
}

/// A root module `M` with the definitions `root`, which INSTANCEs the modules `others`
struct Case {
    root: &'static str,
    others: &'static [(&'static str, &'static str)],
    /// The cfg's CONSTANT entries
    cfg: &'static str,
    /// What the invariant reads
    reads: &'static str,
    tlc: Answer,
}

impl Case {
    fn others(&self) -> Vec<(&'static str, String)> {
        (self.others.iter())
            .map(|(name, text)| (*name, format!("EXTENDS Naturals\n{text}")))
            .collect()
    }

    fn spec(&self, inv: &str) -> (String, String) {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\n{}\nInit == x = 0\n\
             Next == x' = IF x < 3 THEN x + 1 ELSE x\nInv == {inv}\n====\n",
            self.root
        );
        let cfg = format!(
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT {}\n",
            self.cfg
        );
        (tla, cfg)
    }

    /// Requires `want` of every backend and storage mode checking the invariant `inv`
    fn assert_every_run(&self, inv: &str, want: &Tlc) {
        let (tla, cfg) = self.spec(inv);
        let others = self.others();
        let others: Vec<(&str, &str)> = others.iter().map(|(n, t)| (*n, t.as_str())).collect();
        for (run, code, v) in check_every_run(&tla, &cfg, &others, &[]) {
            assert_report(&format!("{run:?} of {inv}"), code, v, want);
        }
    }

    /// Requires the interpreter to print what the operators are in every state, as a check
    /// that stops at no state does
    fn assert_prints(&self, is: &str) {
        let dir = tempfile::tempdir().expect("temp dir");
        for (name, text) in self.others() {
            write_module(dir.path(), name, &text);
        }
        let prints = |e: &str| {
            let (tla, cfg) = self.spec(&format!("PrintT({e})"));
            let (spec, conf) = write_spec(dir.path(), "M", &tla, &cfg);
            let (code, v) = check(&spec, &conf, "interp", &[]);
            let v = assert_report(&format!("the prints of {e}"), code, v, &PASSED);
            v["prints"].as_array().expect("the prints").clone()
        };
        let printed = prints(self.reads);
        assert_eq!(printed.len(), 4, "one for each state: {printed:?}");
        assert_eq!(printed, prints(is));
    }
}

/// Exit 0 over `x = 0`, 1, 2 and 3
const PASSED: Tlc = Tlc::Passed((4, 5, 4));

fn check_case(case: Case) {
    let reads = case.reads;
    match case.tlc {
        Answer::Holds(is) => {
            case.assert_every_run(&format!("{reads} = {is}"), &PASSED);
            case.assert_prints(is);
        }
        Answer::Undeclared(name) => {
            let why = format!(
                "In the configuration file, the identifier {name} does not appear in the \
                 specification."
            );
            case.assert_every_run(&format!("{reads} = {reads}"), &Tlc::Config(&why));
        }
        Answer::Refused => case.assert_every_run(&format!("{reads} = {reads}"), &Tlc::Refused),
    }
}

crate::support::case_tests! {
    /// The root's own operators beside those a bare INSTANCE copies in
    own_beside_copied, check_case;
    own_beside_copy_over_m => Case {
        root: "Ten(n) == n + 10\nK(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z",
        others: &[("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <-[M] Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 11, x + 10>>"),
    },
    reader_over_m => Case {
        root: "Ten(n) == n + 10\nK(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z",
        others: &[("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "Other <-[M] Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 10, x>>"),
    },
    own_beside_copy_over_z => Case {
        root: "Ten(n) == n + 10\nK(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z",
        others: &[("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <-[Z] Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 1, x>>"),
    },
    reader_over_z => Case {
        root: "Ten(n) == n + 10\nK(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z",
        others: &[("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "Other <-[Z] Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 1, x>>"),
    },
    bare_own_reader_over_m => Case {
        root: "Ten(n) == n + 10\nK(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z",
        others: &[("Z", "K(n) == n\nOther(n) == K(n) + 1\nUses(n) == K(n) + 2")],
        cfg: "K <-[M] Ten",
        reads: "<<Other(x), K(x), Uses(x)>>",
        tlc: Answer::Holds("<<x + 11, x + 10, x + 2>>"),
    },
    named_own_reader_over_m => Case {
        root: "Ten(n) == n + 10\nK(n) == n\nOther(n) == K(n) + 1\nJ == INSTANCE Z",
        others: &[("Z", "K(n) == n\nOther(n) == K(n) + 1\nUses(n) == K(n) + 2")],
        cfg: "K <-[M] Ten",
        reads: "<<Other(x), K(x), J!Uses(x)>>",
        tlc: Answer::Holds("<<x + 11, x + 10, x + 2>>"),
    },
    bare_own_reader_over_z => Case {
        root: "Ten(n) == n + 10\nK(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z",
        others: &[("Z", "K(n) == n\nOther(n) == K(n) + 1\nUses(n) == K(n) + 2")],
        cfg: "K <-[Z] Ten",
        reads: "<<Other(x), K(x), Uses(x)>>",
        tlc: Answer::Holds("<<x + 1, x, x + 12>>"),
    },
    named_own_reader_over_z => Case {
        root: "Ten(n) == n + 10\nK(n) == n\nOther(n) == K(n) + 1\nJ == INSTANCE Z",
        others: &[("Z", "K(n) == n\nOther(n) == K(n) + 1\nUses(n) == K(n) + 2")],
        cfg: "K <-[Z] Ten",
        reads: "<<Other(x), K(x), J!Uses(x)>>",
        tlc: Answer::Holds("<<x + 1, x, x + 12>>"),
    },
    bare_own_reader_over_root => Case {
        root: "Ten(n) == n + 10\nK(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z",
        others: &[("Z", "K(n) == n\nOther(n) == K(n) + 1\nUses(n) == K(n) + 2")],
        cfg: "K <- Ten",
        reads: "<<Other(x), K(x), Uses(x)>>",
        tlc: Answer::Holds("<<x + 11, x + 10, x + 2>>"),
    },
    named_own_reader_over_root => Case {
        root: "Ten(n) == n + 10\nK(n) == n\nOther(n) == K(n) + 1\nJ == INSTANCE Z",
        others: &[("Z", "K(n) == n\nOther(n) == K(n) + 1\nUses(n) == K(n) + 2")],
        cfg: "K <- Ten",
        reads: "<<Other(x), K(x), J!Uses(x)>>",
        tlc: Answer::Holds("<<x + 11, x + 10, x + 2>>"),
    },
}

crate::support::case_tests! {
    /// An INSTANCE of a module that holds its own operators beside copied ones
    nested, check_case;
    bare_nested_over_m => Case {
        root: "Ten(n) == n + 10\nINSTANCE W",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <-[M] Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 11, x + 10>>"),
    },
    bare_nested_reader_over_m => Case {
        root: "Ten(n) == n + 10\nINSTANCE W",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "Other <-[M] Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 10, x>>"),
    },
    bare_wrapped_reader_over_m => Case {
        root: "CONSTANT Most\nTen(n) == n + 10\nINSTANCE W",
        others: &[("W", "CONSTANT Most\nK(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "CONSTANT Most\nK(n) == n\nOther(n) == K(n) + 1")],
        cfg: "Most = 3 Other <-[M] Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 10, x>>"),
    },
    bare_nested_over_w => Case {
        root: "Ten(n) == n + 10\nINSTANCE W",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <-[W] Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 11, x + 10>>"),
    },
    bare_nested_reader_over_w => Case {
        root: "Ten(n) == n + 10\nINSTANCE W",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "Other <-[W] Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 10, x>>"),
    },
    bare_wrapped_reader_over_w => Case {
        root: "CONSTANT Most\nTen(n) == n + 10\nINSTANCE W",
        others: &[("W", "CONSTANT Most\nK(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "CONSTANT Most\nK(n) == n\nOther(n) == K(n) + 1")],
        cfg: "Most = 3 Other <-[W] Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 10, x>>"),
    },
    bare_nested_over_z => Case {
        root: "Ten(n) == n + 10\nINSTANCE W",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <-[Z] Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 1, x>>"),
    },
    bare_nested_reader_over_z => Case {
        root: "Ten(n) == n + 10\nINSTANCE W",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "Other <-[Z] Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 1, x>>"),
    },
    bare_wrapped_reader_over_z => Case {
        root: "CONSTANT Most\nTen(n) == n + 10\nINSTANCE W",
        others: &[("W", "CONSTANT Most\nK(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "CONSTANT Most\nK(n) == n\nOther(n) == K(n) + 1")],
        cfg: "Most = 3 Other <-[Z] Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 1, x>>"),
    },
    bare_unscoped => Case {
        root: "Ten(n) == n + 10\nK(n) == n\nINSTANCE W",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <- Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 1, x + 10>>"),
    },
    named_nested_over_m => Case {
        root: "Ten(n) == n + 10\nI == INSTANCE W",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <-[M] Ten",
        reads: "<<I!Other(x), I!K(x)>>",
        tlc: Answer::Undeclared("K"),
    },
    named_nested_reader_over_m => Case {
        root: "Ten(n) == n + 10\nI == INSTANCE W",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "Other <-[M] Ten",
        reads: "<<I!Other(x), I!K(x)>>",
        tlc: Answer::Undeclared("Other"),
    },
    named_wrapped_reader_over_m => Case {
        root: "CONSTANT Most\nTen(n) == n + 10\nI == INSTANCE W",
        others: &[("W", "CONSTANT Most\nK(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "CONSTANT Most\nK(n) == n\nOther(n) == K(n) + 1")],
        cfg: "Most = 3 Other <-[M] Ten",
        reads: "<<I!Other(x), I!K(x)>>",
        tlc: Answer::Undeclared("Other"),
    },
    named_nested_over_w => Case {
        root: "Ten(n) == n + 10\nI == INSTANCE W",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <-[W] Ten",
        reads: "<<I!Other(x), I!K(x)>>",
        tlc: Answer::Holds("<<x + 11, x + 10>>"),
    },
    named_nested_reader_over_w => Case {
        root: "Ten(n) == n + 10\nI == INSTANCE W",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "Other <-[W] Ten",
        reads: "<<I!Other(x), I!K(x)>>",
        tlc: Answer::Holds("<<x + 10, x>>"),
    },
    named_wrapped_reader_over_w => Case {
        root: "CONSTANT Most\nTen(n) == n + 10\nI == INSTANCE W",
        others: &[("W", "CONSTANT Most\nK(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "CONSTANT Most\nK(n) == n\nOther(n) == K(n) + 1")],
        cfg: "Most = 3 Other <-[W] Ten",
        reads: "<<I!Other(x), I!K(x)>>",
        tlc: Answer::Holds("<<x + 10, x>>"),
    },
    named_nested_over_z => Case {
        root: "Ten(n) == n + 10\nI == INSTANCE W",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <-[Z] Ten",
        reads: "<<I!Other(x), I!K(x)>>",
        tlc: Answer::Holds("<<x + 1, x>>"),
    },
    named_nested_reader_over_z => Case {
        root: "Ten(n) == n + 10\nI == INSTANCE W",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "Other <-[Z] Ten",
        reads: "<<I!Other(x), I!K(x)>>",
        tlc: Answer::Holds("<<x + 1, x>>"),
    },
    named_wrapped_reader_over_z => Case {
        root: "CONSTANT Most\nTen(n) == n + 10\nI == INSTANCE W",
        others: &[("W", "CONSTANT Most\nK(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "CONSTANT Most\nK(n) == n\nOther(n) == K(n) + 1")],
        cfg: "Most = 3 Other <-[Z] Ten",
        reads: "<<I!Other(x), I!K(x)>>",
        tlc: Answer::Holds("<<x + 1, x>>"),
    },
    named_unscoped => Case {
        root: "Ten(n) == n + 10\nK(n) == n\nI == INSTANCE W",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <- Ten",
        reads: "<<I!Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 1, x + 10>>"),
    },
}

crate::support::case_tests! {
    /// LOCAL definitions, which the loader renames apart, and a named INSTANCE in the module
    /// copied
    local_and_nested_named, check_case;
    local_copy_beside_own => Case {
        root: "Ten(n) == n + 10\nINSTANCE W\nINSTANCE Z",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1\nLOCAL INSTANCE Z"), ("Z", "Other(n) == n + 1")],
        cfg: "K <-[W] Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 11, x + 10>>"),
    },
    local_copy_beside_local => Case {
        root: "Ten(n) == n + 10\nK(n) == n\nOther(n) == K(n) + 1\nI == INSTANCE W",
        others: &[("W", "LOCAL Other(n) == n + 1\nUses(n) == Other(n) + 1\nLOCAL INSTANCE Z"), ("Z", "Other(n) == n + 1\nUses(n) == Other(n) + 1")],
        cfg: "K <- Ten",
        reads: "<<I!Uses(x), Other(x)>>",
        tlc: Answer::Holds("<<x + 2, x + 11>>"),
    },
    bare_local_over_m => Case {
        root: "Ten(n) == n + 10\nK(n) == n + 5\nINSTANCE W",
        others: &[("W", "LOCAL K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "LOCAL K(n) == n\nThird(n) == K(n) + 3")],
        cfg: "K <-[M] Ten",
        reads: "<<Other(x), Third(x), K(x)>>",
        tlc: Answer::Holds("<<x + 1, x + 3, x + 10>>"),
    },
    bare_holds_named_over_m => Case {
        root: "Ten(n) == n + 10\nINSTANCE W",
        others: &[("W", "K(n) == n\nH == INSTANCE Z\nOther(n) == K(n) + H!Other(n) + H!K(n)"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <-[M] Ten",
        reads: "<<Other(x), H!K(x)>>",
        tlc: Answer::Holds("<<3 * x + 11, x>>"),
    },
    bare_local_over_w => Case {
        root: "Ten(n) == n + 10\nK(n) == n + 5\nINSTANCE W",
        others: &[("W", "LOCAL K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "LOCAL K(n) == n\nThird(n) == K(n) + 3")],
        cfg: "K <-[W] Ten",
        reads: "<<Other(x), Third(x), K(x)>>",
        tlc: Answer::Holds("<<x + 11, x + 3, x + 5>>"),
    },
    bare_holds_named_over_w => Case {
        root: "Ten(n) == n + 10\nINSTANCE W",
        others: &[("W", "K(n) == n\nH == INSTANCE Z\nOther(n) == K(n) + H!Other(n) + H!K(n)"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <-[W] Ten",
        reads: "<<Other(x), H!K(x)>>",
        tlc: Answer::Holds("<<3 * x + 11, x>>"),
    },
    bare_local_over_z => Case {
        root: "Ten(n) == n + 10\nK(n) == n + 5\nINSTANCE W",
        others: &[("W", "LOCAL K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "LOCAL K(n) == n\nThird(n) == K(n) + 3")],
        cfg: "K <-[Z] Ten",
        reads: "<<Other(x), Third(x), K(x)>>",
        tlc: Answer::Holds("<<x + 1, x + 13, x + 5>>"),
    },
    bare_holds_named_over_z => Case {
        root: "Ten(n) == n + 10\nINSTANCE W",
        others: &[("W", "K(n) == n\nH == INSTANCE Z\nOther(n) == K(n) + H!Other(n) + H!K(n)"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <-[Z] Ten",
        reads: "<<Other(x), H!K(x)>>",
        tlc: Answer::Holds("<<3 * x + 21, x + 10>>"),
    },
    named_local_over_m => Case {
        root: "Ten(n) == n + 10\nK(n) == n + 5\nI == INSTANCE W",
        others: &[("W", "LOCAL K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "LOCAL K(n) == n\nThird(n) == K(n) + 3")],
        cfg: "K <-[M] Ten",
        reads: "<<I!Other(x), I!Third(x), K(x)>>",
        tlc: Answer::Holds("<<x + 1, x + 3, x + 10>>"),
    },
    named_holds_named_over_m => Case {
        root: "Ten(n) == n + 10\nI == INSTANCE W",
        others: &[("W", "K(n) == n\nH == INSTANCE Z\nOther(n) == K(n) + H!Other(n) + H!K(n)"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <-[M] Ten",
        reads: "<<I!Other(x), I!H!K(x)>>",
        tlc: Answer::Undeclared("K"),
    },
    named_local_over_w => Case {
        root: "Ten(n) == n + 10\nK(n) == n + 5\nI == INSTANCE W",
        others: &[("W", "LOCAL K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "LOCAL K(n) == n\nThird(n) == K(n) + 3")],
        cfg: "K <-[W] Ten",
        reads: "<<I!Other(x), I!Third(x), K(x)>>",
        tlc: Answer::Holds("<<x + 11, x + 3, x + 5>>"),
    },
    named_holds_named_over_w => Case {
        root: "Ten(n) == n + 10\nI == INSTANCE W",
        others: &[("W", "K(n) == n\nH == INSTANCE Z\nOther(n) == K(n) + H!Other(n) + H!K(n)"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <-[W] Ten",
        reads: "<<I!Other(x), I!H!K(x)>>",
        tlc: Answer::Holds("<<3 * x + 11, x>>"),
    },
    named_local_over_z => Case {
        root: "Ten(n) == n + 10\nK(n) == n + 5\nI == INSTANCE W",
        others: &[("W", "LOCAL K(n) == n\nOther(n) == K(n) + 1\nINSTANCE Z"), ("Z", "LOCAL K(n) == n\nThird(n) == K(n) + 3")],
        cfg: "K <-[Z] Ten",
        reads: "<<I!Other(x), I!Third(x), K(x)>>",
        tlc: Answer::Holds("<<x + 1, x + 13, x + 5>>"),
    },
    named_holds_named_over_z => Case {
        root: "Ten(n) == n + 10\nI == INSTANCE W",
        others: &[("W", "K(n) == n\nH == INSTANCE Z\nOther(n) == K(n) + H!Other(n) + H!K(n)"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <-[Z] Ten",
        reads: "<<I!Other(x), I!H!K(x)>>",
        tlc: Answer::Holds("<<3 * x + 21, x + 10>>"),
    },
}

crate::support::case_tests! {
    /// Several copies that read the same declared constant
    constant_readers, check_case;
    bare_nested_constant => Case {
        root: "CONSTANT Most\nINSTANCE W",
        others: &[("W", "CONSTANT Most\nOther(n) == n < Most\nINSTANCE Z"), ("Z", "CONSTANT Most\nOther(n) == n < Most")],
        cfg: "Most = 3",
        reads: "Other(x)",
        tlc: Answer::Holds("(x < 3)"),
    },
    bare_nested_constant_passed => Case {
        root: "CONSTANT Most\nINSTANCE W WITH Most <- Most",
        others: &[("W", "CONSTANT Most\nOther(n) == n < Most\nINSTANCE Z"), ("Z", "CONSTANT Most\nOther(n) == n < Most")],
        cfg: "Most = 3",
        reads: "Other(x)",
        tlc: Answer::Holds("(x < 3)"),
    },
    bare_nested_constant_two => Case {
        root: "CONSTANT Most\nINSTANCE W WITH Most <- 2",
        others: &[("W", "CONSTANT Most\nOther(n) == n < Most\nINSTANCE Z"), ("Z", "CONSTANT Most\nOther(n) == n < Most")],
        cfg: "Most = 3",
        reads: "Other(x)",
        tlc: Answer::Holds("(x < 2)"),
    },
    bare_nested_constant_with => Case {
        root: "CONSTANT Most\nINSTANCE W",
        others: &[("W", "CONSTANT Most\nOther(n) == n < Most\nINSTANCE Z WITH Most <- Most"), ("Z", "CONSTANT Most\nOther(n) == n < Most")],
        cfg: "Most = 3",
        reads: "Other(x)",
        tlc: Answer::Holds("(x < 3)"),
    },
    bare_nested_constant_with_passed => Case {
        root: "CONSTANT Most\nINSTANCE W WITH Most <- Most",
        others: &[("W", "CONSTANT Most\nOther(n) == n < Most\nINSTANCE Z WITH Most <- Most"), ("Z", "CONSTANT Most\nOther(n) == n < Most")],
        cfg: "Most = 3",
        reads: "Other(x)",
        tlc: Answer::Holds("(x < 3)"),
    },
    bare_nested_constant_with_two => Case {
        root: "CONSTANT Most\nINSTANCE W WITH Most <- 2",
        others: &[("W", "CONSTANT Most\nOther(n) == n < Most\nINSTANCE Z WITH Most <- Most"), ("Z", "CONSTANT Most\nOther(n) == n < Most")],
        cfg: "Most = 3",
        reads: "Other(x)",
        tlc: Answer::Holds("(x < 2)"),
    },
    named_nested_constant => Case {
        root: "CONSTANT Most\nI == INSTANCE W",
        others: &[("W", "CONSTANT Most\nOther(n) == n < Most\nINSTANCE Z"), ("Z", "CONSTANT Most\nOther(n) == n < Most")],
        cfg: "Most = 3",
        reads: "I!Other(x)",
        tlc: Answer::Holds("(x < 3)"),
    },
    named_nested_constant_passed => Case {
        root: "CONSTANT Most\nI == INSTANCE W WITH Most <- Most",
        others: &[("W", "CONSTANT Most\nOther(n) == n < Most\nINSTANCE Z"), ("Z", "CONSTANT Most\nOther(n) == n < Most")],
        cfg: "Most = 3",
        reads: "I!Other(x)",
        tlc: Answer::Holds("(x < 3)"),
    },
    named_nested_constant_two => Case {
        root: "CONSTANT Most\nI == INSTANCE W WITH Most <- 2",
        others: &[("W", "CONSTANT Most\nOther(n) == n < Most\nINSTANCE Z"), ("Z", "CONSTANT Most\nOther(n) == n < Most")],
        cfg: "Most = 3",
        reads: "I!Other(x)",
        tlc: Answer::Holds("(x < 2)"),
    },
    named_nested_constant_with => Case {
        root: "CONSTANT Most\nI == INSTANCE W",
        others: &[("W", "CONSTANT Most\nOther(n) == n < Most\nINSTANCE Z WITH Most <- Most"), ("Z", "CONSTANT Most\nOther(n) == n < Most")],
        cfg: "Most = 3",
        reads: "I!Other(x)",
        tlc: Answer::Holds("(x < 3)"),
    },
    named_nested_constant_with_passed => Case {
        root: "CONSTANT Most\nI == INSTANCE W WITH Most <- Most",
        others: &[("W", "CONSTANT Most\nOther(n) == n < Most\nINSTANCE Z WITH Most <- Most"), ("Z", "CONSTANT Most\nOther(n) == n < Most")],
        cfg: "Most = 3",
        reads: "I!Other(x)",
        tlc: Answer::Holds("(x < 3)"),
    },
    named_nested_constant_with_two => Case {
        root: "CONSTANT Most\nI == INSTANCE W WITH Most <- 2",
        others: &[("W", "CONSTANT Most\nOther(n) == n < Most\nINSTANCE Z WITH Most <- Most"), ("Z", "CONSTANT Most\nOther(n) == n < Most")],
        cfg: "Most = 3",
        reads: "I!Other(x)",
        tlc: Answer::Holds("(x < 2)"),
    },
    two_copies => Case {
        root: "CONSTANT Most\nINSTANCE W\nINSTANCE Z",
        others: &[("W", "CONSTANT Most\nOther(n) == n < Most"), ("Z", "CONSTANT Most\nOther(n) == n < Most")],
        cfg: "Most = 3",
        reads: "Other(x)",
        tlc: Answer::Holds("(x < 3)"),
    },
}

crate::support::case_tests! {
    /// Two INSTANCEs side by side
    side_by_side, check_case;
    two_copies_over_w => Case {
        root: "Ten(n) == n + 10\nINSTANCE W\nINSTANCE Z",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <-[W] Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 11, x + 10>>"),
    },
    two_copies_over_z => Case {
        root: "Ten(n) == n + 10\nINSTANCE W\nINSTANCE Z",
        others: &[("W", "K(n) == n\nOther(n) == K(n) + 1"), ("Z", "K(n) == n\nOther(n) == K(n) + 1")],
        cfg: "K <-[Z] Ten",
        reads: "<<Other(x), K(x)>>",
        tlc: Answer::Holds("<<x + 1, x>>"),
    },
}

crate::support::case_tests! {
    /// A parameterized INSTANCE of a module that holds two operators of one name is not
    /// expanded
    parameterized, check_case;
    parameterized_over_m => Case {
        root: "Ten(n) == n + 10\nI(c) == INSTANCE W",
        others: &[("W", "CONSTANT c\nK(n) == n\nOther(n) == K(n) + c\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1\nUses(n) == K(n) + 2")],
        cfg: "K <-[M] Ten",
        reads: "<<I(7)!Other(x), I(7)!Uses(x)>>",
        tlc: Answer::Undeclared("K"),
    },
    parameterized_over_w => Case {
        root: "Ten(n) == n + 10\nI(c) == INSTANCE W",
        others: &[("W", "CONSTANT c\nK(n) == n\nOther(n) == K(n) + c\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1\nUses(n) == K(n) + 2")],
        cfg: "K <-[W] Ten",
        reads: "<<I(7)!Other(x), I(7)!Uses(x)>>",
        tlc: Answer::Refused,
    },
    parameterized_over_z => Case {
        root: "Ten(n) == n + 10\nI(c) == INSTANCE W",
        others: &[("W", "CONSTANT c\nK(n) == n\nOther(n) == K(n) + c\nINSTANCE Z"), ("Z", "K(n) == n\nOther(n) == K(n) + 1\nUses(n) == K(n) + 2")],
        cfg: "K <-[Z] Ten",
        reads: "<<I(7)!Other(x), I(7)!Uses(x)>>",
        tlc: Answer::Refused,
    },
}

crate::support::case_tests! {
    /// A cfg value scoped to a module stands for the whole application, so what a parameterized
    /// INSTANCE passes along with its copies does not matter
    parameterized_value, check_case;
    constant => Case {
        root: "Q(k) == INSTANCE Z WITH c <- k",
        others: &[("Z", "CONSTANT c\nC == c + 1\nUse(n) == C + n")],
        cfg: "C = [Z]42",
        reads: "<<Q(7)!Use(x), Q(x)!C>>",
        tlc: Answer::Holds("<<x + 42, 42>>"),
    },
    model_value => Case {
        root: "Q(k) == INSTANCE Z WITH c <- k",
        others: &[("Z", "CONSTANT c\nC == c + 1\nUse(n) == <<C, n>>")],
        cfg: "C = [Z]mv",
        reads: "<<Q(7)!Use(x), Q(x)!Use(x)>>",
        tlc: Answer::Holds("<<Q(0)!Use(x), <<Q(3)!C, x>>>>"),
    },
    beside_the_roots_own => Case {
        root: "C == 7\nQ(k) == INSTANCE Z WITH c <- k",
        others: &[("Z", "CONSTANT c\nC == c + 1\nUse(n) == C + n")],
        cfg: "C = [Z]42",
        reads: "<<Q(7)!Use(x), C>>",
        tlc: Answer::Holds("<<x + 42, 7>>"),
    },
    the_roots_own => Case {
        root: "C == 7\nQ(k) == INSTANCE Z WITH c <- k",
        others: &[("Z", "CONSTANT c\nC == c + 1\nUse(n) == C + n")],
        cfg: "C = 42",
        reads: "<<Q(7)!Use(x), C>>",
        tlc: Answer::Holds("<<x + 8, 42>>"),
    },
    inside_a_let => Case {
        root: "Q(k) == INSTANCE Z WITH c <- k",
        others: &[("Z", "CONSTANT c\nC == c + 1\nUse(n) == LET D == C + n IN D")],
        cfg: "C = [Z]42",
        reads: "Q(7)!Use(x)",
        tlc: Answer::Holds("x + 42"),
    },
    operator => Case {
        root: "Q(k) == INSTANCE Z WITH c <- k",
        others: &[("Z", "CONSTANT c\nF(n) == c + n\nUse(n) == F(n) + c")],
        cfg: "F = [Z]42",
        reads: "<<Q(7)!Use(x), x>>",
        tlc: Answer::Holds("<<49, x>>"),
    },
    replaced_by_an_operator => Case {
        root: "Ten(n) == n + 10\nQ(k) == INSTANCE Z WITH c <- k",
        others: &[("Z", "CONSTANT c\nF(n) == c + n\nUse(n) == F(n) + c")],
        cfg: "F <-[Z] Ten",
        reads: "Q(7)!Use(x)",
        tlc: Answer::Refused,
    },
}

/// `None = [ScopedNone]none` reaches ScopedNone's `None` through a named instance and a
/// parameterized one, whose definitions read it too
#[test]
fn a_scoped_value_reaches_a_regression_specs_instances() {
    let tla = include_str!("../../specs/regress/ScopedValue.tla")
        .replace("MODULE ScopedValue", "MODULE M");
    let cfg = include_str!("../../specs/regress/ScopedValue.cfg");
    let inner = include_str!("../../specs/regress/ScopedNone.tla");
    let (_, body) = inner.split_once('\n').expect("the module's header");
    let body = body.trim_end().trim_end_matches('=');
    for (run, code, v) in check_every_run(&tla, cfg, &[("ScopedNone", body)], &[]) {
        assert_report(&format!("{run:?}"), code, v, &Tlc::Passed((11, 14, 8)));
    }
}
