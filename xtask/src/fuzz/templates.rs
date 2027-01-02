//! Adversarial spec families for `cargo xtask fuzz diff --template`, each aimed at a bug
//! class AGENTS.md names. They render straight to text, since they reach syntax the typed
//! generator ([`super::spec`]) never draws: model values under `SYMMETRY`, Rust keywords as
//! names, hostile strings and comments, primeless forks
//!
//! - `override`: `@@` and `:>` building functions over integer, string or (rarely) mixed key
//!   classes, compared with tuples, records and each other, read through `DOMAIN`, plus bag
//!   count overflow directly in `Next` and inside eager function constructors
//! - `symmetry`: `SYMMETRY` over model values with asymmetric invariants and an optional
//!   `CONSTRAINT`, whose names are half the time listed out of their text order, so the orbit
//!   member TLC keeps depends on TLC's own order of them, and a function a state holds that a
//!   `VIEW` leaves unbuilt
//! - `hostile-text`: identifiers that are Rust, CUDA or MSL keywords or generated helper
//!   names, strings and comments holding quotes, backslashes, comment and raw-string syntax and
//!   non-ASCII text, all reaching the generated code through `gen/src/text.rs`
//! - `module-overrides`: Java callbacks and root or scoped overrides across nested modules,
//!   local binders and implicit or explicit instance substitutions, symbol operators, LOCAL
//!   definitions beside a root override, equal bodies with separate prints, Java methods
//!   behind a replaced operator, scoped invariants, conflicting constant folds and operator
//!   tables with a repeated row or set on a definition, cfg fields replaced by Java
//!   methods, definitions another module wrote replaced by printing bodies, variables named
//!   like a loaded Java method, SPECIFICATION conjuncts replaced by Java methods or
//!   definitions, uses bound to TLCGet, scoped replacements of a Java method another `<-`
//!   names, a scalar value beside a table of the same name, a definition with a literal
//!   body passed through `INSTANCE ... WITH` to a Java fold or sort, and `UNCHANGED` across
//!   substituting `INSTANCE`, `LET`, label, and `ENABLED` indirection boundaries
//! - `multiplicity`: primeless `\E`, `\/`, `\A`, `IF` and `CASE` forks that make TLC generate
//!   one successor many times (often past 16), beside nested and multi-path `EXCEPT`s, and
//!   unbuilt unions walked with their repeats, held, assigned or converted by `TLCEval`
//! - `runtime-set-tuple`: tuples of runtime sets lengthened by `\o` and `Append`, so no
//!   tuple length is fixed by `Init`'s value
//! - `lazy-function`: `[t \in S |-> body]` with a failing body held in tuples, records,
//!   `DOMAIN` and operator arguments, which TLC leaves unforced, beside reads that force it
//!   and lambdas passed through a local instance's own imports, and a function whose body holds
//!   in two ways applied in `Init` or `Next`, in place or through a record set or a product
//! - `infinite-compare`: finite sets compared with `Nat`, `Int` and `Seq(Nat)`, which TLC
//!   fails on, beside comparisons TLC decides before reaching the infinite set
//! - `subseq`: `SubSeq` with bounds from the state, which TLC's Sequences module fails on
//!   outside the sequence, plus Java sequence predicates with state-dependent arguments, and
//!   operands of `SubSeq`, comparisons and arithmetic that are no integer, plus
//!   order-sensitive injectivity and errors in graph reachability
//! - `temporal`: temporal properties (`SPECIFICATION`, `INVARIANT`, `PROPERTY`) covering
//!   labeled vs unlabeled `[]P`, nested `[][](P)`, `[](~<>(P))`, `~<>(P)`, `[](~[]~(P))`,
//!   `<>[]P`, `[]<>P`, `P ~> Q`, `IF` and boolean absorption with undefined atoms and
//!   constant-folding temporal branches, nested `IF`s with temporal arms, `WF` and `SF` inside
//!   a property, constant quantifiers, constant parts that raise as TLC builds the tableau,
//!   including an operand a Boolean fold would short-circuit, written in place, behind a name
//!   or under a bound variable, labels, and `WF` and `SF` over an action whose `ENABLED`
//!   raises, beside `Next` and `Inv` evaluation errors, folded temporal properties alone or
//!   with a remaining action or liveness obligation, a property that folds to FALSE beside a
//!   misplaced action, the prints of the liveness step after a
//!   stop beside a printing ALIAS and POSTCONDITION and the replay of `Next`, a particle short
//!   circuit on states a step reaches under a VIEW, and a safety hit before another solution
//! - `tlcget-key`: `TLCGet` of an argument that is no string or nonnegative integer, constant
//!   or drawn from the state, in an invariant on a kept or a pruned successor, a CONSTRAINT,
//!   an ACTION_CONSTRAINT or `Init`, which TLC's `TLCGetEval` fails on, plus a POSTCONDITION
//!   that reads a register after writing it, startup register defaults, cached random
//!   values, disjunctions of register writes in Init, named writes and stop requests
//!   before a later invariant violation under `--continue`
//! - `set-quantifier`: competing faults and decisions in packed and sparse sets, and powerset
//!   and subset tests that walk an unbuilt union in TLC's raw order at any depth, and large
//!   products and record sets with an empty factor
//! - `runtime-class-set`: a filter over a state variable's set, which TLC builds where the set
//!   it holds is built and keeps lazy where it is not, joined with built and lazy sets under an
//!   `IF` a cfg constant or the state decides, with pure, failing or printing predicates, then
//!   enumerated in the same step or kept out of a `VIEW`
//! - `continued-deadlock`: an invariant fails before or at a deadlock under continuation
//! - `community-io`: file effects and errors in CommunityModules operators
//! - `statement-cache`: repeated reads of a definition that writes a CSV row
//! - `mixed-failures`: competing violations and evaluation errors during continuation
//! - `simulation-order`: successor order, random draws and traces in seeded walks
//! - `bitwise`: signed bit operations, masked shift distances and invalid arguments
//! - `bag-queries`: Java bag scans and lookups on valid bags, bad counts and non-functions
//! - `query-overflow`: Bitwise operands and bag totals at and just past TLC's integer limit
//! - `init-order`: late `Init` errors, checks on pruned states and `TLCEval` in `VIEW` and checks
//! - `pruned-action`: action property violations, false assertions and module errors on
//!   steps pruned by a state or action constraint
//! - `filter-fault`: nested filters forced by set operations and sequence callbacks,
//!   including a fault on a member other than the one queried
//! - `model-or-set`: a value that is a model value in some states and a set in others, under
//!   `\cup`, `\cap`, `\` and `UNION`, tested by `=`, `#`, `\in` and `\subseteq` in an invariant, a
//!   guard or an update
//! - `except-domain`: `EXCEPT` at a key of a function whose lazy domain has an empty part, where
//!   the run chooses the function or a tuple, record, function or set holds it
//! - `finite-sets`: `IsFiniteSet` of a set of functions, records, tuples, subsets or filtered
//!   members over an operand whose test fails, that is infinite or that is no set
//!
//! Each case is one module named [`MODULE`] and its cfg; a seed names one case on every platform

use std::collections::BTreeSet;
use std::fmt::Write as _;

use clap::ValueEnum;
use serde::Serialize;

use super::diff::Check;
use super::spec::{self, MODULE, Rng};

/// A nested module can inherit an earlier root import or introduce its own
fn nested_overrides(rng: &mut Rng) -> TextSpec {
    let mut features = BTreeSet::from(["nested_module"]);
    if rng.below(4) == 0 {
        let import = if rng.below(2) == 0 {
            features.insert("inherited_extends");
            "EXTENDS Naturals"
        } else {
            features.insert("inherited_instance");
            "INSTANCE Naturals"
        };
        let x = rng.range(2, 250);
        return TextSpec {
            module: format!(
                r#"---- MODULE {MODULE} ----
{import}
---- MODULE Z ----
LOCAL INSTANCE Naturals
InZ(v) == v \in Nat
====
Q == INSTANCE Z
VARIABLE x
Small == {{0, 1}}
Init == x = {x}
Next == UNCHANGED x
Inv == ~Q!InZ(x)
====
"#
            ),
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Nat <- Small\n".to_owned(),
            features,
        };
    }
    let (import, binder, argument, call) = match rng.below(4) {
        0 => {
            features.insert("formal_parameter");
            (
                "LOCAL INSTANCE Naturals",
                "F(Nat, v) == v \\in Nat",
                "I == INSTANCE Arg WITH Nat <- Nat",
                "F({v}, v) /\\ I!Has(v)",
            )
        }
        1 => {
            features.insert("instance_parameter");
            (
                "LOCAL INSTANCE Naturals",
                "P(Nat) == INSTANCE Arg WITH Nat <- Nat",
                "",
                "P(Nat)!Has(v)",
            )
        }
        k => {
            let import = if k == 2 {
                "EXTENDS Naturals"
            } else {
                "LOCAL INSTANCE Naturals"
            };
            let inst = if rng.below(2) == 0 {
                features.insert("implicit_substitution");
                "I == INSTANCE Arg"
            } else {
                features.insert("explicit_substitution");
                "I == INSTANCE Arg WITH Nat <- Nat"
            };
            (import, "", inst, "I!Has(v)")
        }
    };
    features.insert(if import.starts_with("EXTENDS") {
        "shared_import"
    } else {
        "local_import"
    });
    let root = if rng.below(2) == 0 {
        features.insert("missing_root");
        ""
    } else {
        features.insert("visible_root");
        "INSTANCE Naturals"
    };
    let polarity = if rng.below(2) == 0 {
        features.insert("negative_membership");
        "~"
    } else {
        features.insert("positive_membership");
        ""
    };
    let binding = if rng.below(2) == 0 {
        "Nat <- Small"
    } else {
        "Nat = {0, 1}"
    };
    let x = rng.range(2, 250);
    TextSpec {
        module: format!(
            r#"---- MODULE {MODULE} ----
---- MODULE Arg ----
CONSTANT Nat
Has(v) == v \in Nat
====
---- MODULE Z ----
{binder}
{import}
---- MODULE Inner ----
{argument}
Own(v) == {call}
====
J == INSTANCE Inner
InZ(v) == J!Own(v)
====
{root}
Q == INSTANCE Z
VARIABLE x
Small == {{0, 1}}
Init == x = {x}
Next == UNCHANGED x
Inv == {polarity}Q!InZ(x)
====
"#
        ),
        cfg: format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT {binding}\n"),
        features,
    }
}

/// A root whose one variable `x` starts where `init` says, with `defs` beside it and the inner
/// modules `inner` written before them, checked against the invariant `Inv`
fn startup_root(imports: &str, inner: &str, defs: &str, init: &str) -> String {
    format!(
        "---- MODULE {MODULE} ----\n{imports}{inner}VARIABLE x\n{defs}Init == {init}\n\
         Next == UNCHANGED x\n====\n"
    )
}

/// The cfg of [`startup_root`] with each of `constants` on its own `CONSTANT` line
fn startup_cfg(constants: &[String]) -> String {
    let mut cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n".to_owned();
    for c in constants {
        cfg.push_str(&format!("CONSTANT {c}\n"));
    }
    cfg
}

/// The declaration a use reaches decides what a cfg replacement or value changes, and how TLC
/// computes it at startup: symbol operators scoped to their standard module, LOCAL
/// definitions a root override must miss, equal bodies with their own prints, Java methods
/// behind a replaced operator their TLA+ body names, invariants whose scoped body hides an
/// action or holds while the written one does not, constant folds that disagree, and operator
/// tables with a repeated row
fn startup_overrides(rng: &mut Rng) -> TextSpec {
    let mut features = BTreeSet::new();
    let (module, constants) = match rng.below(11) {
        0 => {
            features.insert("infix_symbol");
            let (a, b) = (rng.range(1, 30), rng.range(1, 30));
            let scope = if rng.below(2) == 0 {
                features.insert("scoped_symbol");
                "[Naturals] "
            } else {
                features.insert("unscoped_symbol");
                ""
            };
            // Java installs addition after a value, so `+ = [Naturals] v` keeps the sum
            let binding = if rng.below(3) == 0 {
                format!("+ = [Naturals] {}", rng.range(1, 30))
            } else {
                format!("+ <- {scope}Left")
            };
            let want = *rng.pick(&[a, a + b]);
            let defs = format!("Left(p, q) == p\nInv == x = {want}\n");
            (
                startup_root("EXTENDS Naturals\n", "", &defs, &format!("x = {a} + {b}")),
                vec![binding],
            )
        }
        1 => {
            features.insert("prefix_symbol");
            let n = rng.range(1, 30);
            let scope = if rng.below(2) == 0 { "[Integers] " } else { "" };
            let want = *rng.pick(&[n, -n]);
            let defs = format!("Identity(a) == a\nInv == x = {want}\n");
            (
                startup_root("EXTENDS Integers\n", "", &defs, &format!("x = -{n}")),
                vec![format!("-. <- {scope}Identity")],
            )
        }
        2 => {
            features.insert("user_symbol");
            let v = rng.range(1, 30);
            let inner = "---- MODULE Z ----\na ++ b == b\nOut == 1 ++ 2\n====\nINSTANCE Z\n";
            let want = *rng.pick(&[v, 2]);
            let defs = format!("Inv == x = {want} /\\ Out = {want}\n");
            (
                startup_root(
                    "EXTENDS Naturals, TLC\n",
                    inner,
                    &defs,
                    "x = (PrintT(\"arg\") ++ 2)",
                ),
                vec![format!("++ = [{MODULE}] {v}")],
            )
        }
        k @ (3 | 4) => {
            // Z's own Foo prints once at startup, apart from the root's that the cfg replaces;
            // the renamed copy is read where Z writes it
            let (local, out_body, want) = if k == 3 {
                features.insert("renamed_local");
                let c = rng.range(1, 30);
                (c.to_string(), "Foo".to_owned(), c.to_string())
            } else {
                features.insert("equal_bodies");
                let c = rng.range(1, 30).to_string();
                ("PrintT(\"from_foo\")".to_owned(), c.clone(), c)
            };
            let v = rng.range(1, 30);
            let (inst, out) = if rng.below(2) == 0 {
                ("INSTANCE Z\n", "Out")
            } else {
                ("I == INSTANCE Z\n", "I!Out")
            };
            let inner = format!(
                "---- MODULE Z ----\nEXTENDS TLC\nLOCAL Foo == {local}\nOut == {out_body}\n====\n{inst}"
            );
            let root_foo = if k == 3 { "99" } else { local.as_str() };
            let defs =
                format!("Foo == {root_foo}\nInv == x = {v} /\\ {out} = {want} /\\ Foo = {v}\n");
            let scope = if rng.below(2) == 0 {
                format!("[{MODULE}] ")
            } else {
                String::new()
            };
            (
                startup_root("EXTENDS TLC\n", &inner, &defs, "x = Foo"),
                vec![format!("Foo = {scope}{v}")],
            )
        }
        5 => {
            features.insert("java_helper");
            // a nested module keeps the Len its enclosing module held at its opening dashes,
            // whichever way it imports Sequences itself, so the root's `Len <- Zero` reaches
            // it; declared before the root instantiates Sequences, its import is its own Len,
            // which stays Java's
            let import = if rng.below(2) == 0 {
                "EXTENDS Sequences"
            } else {
                "LOCAL INSTANCE Sequences"
            };
            let (imports, after) = if rng.below(2) == 0 {
                features.insert("inherited_helper");
                ("EXTENDS Sequences, Naturals\n", "")
            } else {
                features.insert("independent_helper");
                ("EXTENDS Naturals\n", "LOCAL INSTANCE Sequences\n")
            };
            let inner = format!(
                "---- MODULE Inner ----\n{import}\nL(s) == Len(s)\n\
                 Keep(s) == SelectSeq(s, LAMBDA e : TRUE)\n====\nI == INSTANCE Inner\n{after}"
            );
            let (a, b) = (rng.range(1, 9), rng.range(1, 9));
            let len = *rng.pick(&[0, 2]);
            let defs = format!(
                "Zero(s) == 0\nInv == /\\ Len(x) = 0\n       /\\ I!L(x) = {len}\n       \
                 /\\ SelectSeq(x, LAMBDA e : TRUE) = x\n       /\\ I!Keep(x) = x\n       \
                 /\\ Tail(x) = <<{b}>>\n"
            );
            (
                startup_root(imports, &inner, &defs, &format!("x = <<{a}, {b}>>")),
                vec!["Len <- Zero".to_owned()],
            )
        }
        6 => {
            features.insert("invariant_level");
            let defs = "Helper == x' = x\nInv == Helper /\\ x = 0\n";
            (
                startup_root("", "", defs, "x = 0"),
                vec![format!("Helper = [{MODULE}] TRUE")],
            )
        }
        k @ (7 | 8) => {
            let init = if k == 7 {
                features.insert("invariant_deferral");
                format!("x = {}", rng.range(0, 9))
            } else {
                features.insert("invariant_no_state");
                "x \\in {}".to_owned()
            };
            let binding = if rng.below(2) == 0 {
                format!("Inv <- [{MODULE}] TrueDef")
            } else {
                format!("Inv = [{MODULE}] TRUE")
            };
            (
                startup_root("", "", "TrueDef == TRUE\nInv == FALSE\n", &init),
                vec![binding],
            )
        }
        9 => {
            features.insert("conflicting_folds");
            let scope = if rng.below(2) == 0 {
                format!("[{MODULE}] ")
            } else {
                String::new()
            };
            let large = *rng.pick(&["TRUE", "FALSE"]);
            let defs = format!("Large == {large}\nAlias == 99\nInv == Alias /\\ ~Large\n");
            (
                startup_root("", "", &defs, "x = 0"),
                vec!["Alias <- Large".to_owned(), format!("Large = {scope}FALSE")],
            )
        }
        _ => {
            features.insert("first_table_row");
            let rows = rng.range(3, 40);
            let key = rng.range(0, rows - 1);
            let mut constants: Vec<String> = (0..rows).map(|i| format!("F({i}) = {i}")).collect();
            constants.push(format!("F({key}) = {}", rng.range(100, 999)));
            let defs = format!("CONSTANT F(_)\nInv == x = {key}\n");
            (
                startup_root("", "", &defs, &format!("x = F({key})")),
                constants,
            )
        }
    };
    TextSpec {
        module,
        cfg: startup_cfg(&constants),
        features,
    }
}

/// What a cfg binding reaches and how TLC applies it: SANY's scope of a nested module whose
/// own import may shadow an enclosing name, a replacement by a definition whose body runs
/// afresh at each use, an operator symbol keyed by its exact spelling or reached through a
/// named instance, a Java method put where another number of arguments is applied, a chain
/// of replacements whose arities disagree, an operator table on a definition, a cfg field a
/// Java method replaces, a replaced definition a module other than the root wrote, a
/// variable whose name TLC's table holds for a loaded Java method, a SPECIFICATION conjunct
/// replaced by a Java method or a definition, a use bound to TLCGet under another name, a
/// Java method a scoped `<-` replaces that another `<-` names, a scalar value beside an
/// operator table of the same name in either order, and a cfg field or SPECIFICATION conjunct
/// naming what TLC's table holds as a value: a standard module's Java method, over a value the
/// cfg gave its name or not, or an operator table, directly or through a `<-`; a cfg field
/// naming a theorem, which TLC's table lacks, or TRUE, which it holds; an INIT naming what
/// startup folded to a value; a SPECIFICATION conjunct that is a variable or a built-in value;
/// an operator table whose arity matters only where it is applied; and a CONSTRAINT over a
/// definition whose scoped binding another reference reads
fn binding_classes(rng: &mut Rng) -> TextSpec {
    let mut features = BTreeSet::new();
    let (module, constants) = match rng.below(21) {
        0 => {
            features.insert("inner_scope");
            let outer = *rng.pick(&["LOCAL INSTANCE Naturals\n", "INSTANCE Naturals\n", ""]);
            let inner = *rng.pick(&["EXTENDS Naturals\n", "LOCAL INSTANCE Naturals\n", ""]);
            let neg = *rng.pick(&["", "\\lnot "]);
            let z = format!(
                "---- MODULE Z ----\n{outer}---- MODULE Inner ----\n{inner}Has(v) == v \\in Nat\n\
                 ====\nI == INSTANCE Inner\nHasInZ(v) == I!Has(v)\n====\nINSTANCE Z\n"
            );
            let defs = format!("Small == {{0, 1}}\nInv == {neg}HasInZ(x)\n");
            (
                startup_root("EXTENDS Naturals\n", &z, &defs, "x = 200"),
                vec!["Nat <- Small".to_owned()],
            )
        }
        1 => {
            features.insert("direct_invocation");
            let init = *rng.pick(&["<<Foo, P, Foo>>", "<<P, Foo, Foo>>"]);
            let scope = if rng.below(2) == 0 {
                format!("[{MODULE}] ")
            } else {
                String::new()
            };
            // TLC's startup folds in declaration order, so which of the two comes first sets
            // how many times the replaced uses print
            let (printing, constant) = ("P == PrintT(\"p\")\n", "Foo == 1\n");
            let [first, second] = if rng.below(2) == 0 {
                [printing, constant]
            } else {
                [constant, printing]
            };
            let defs = format!("{first}{second}Inv == x = <<TRUE, TRUE, TRUE>>\n");
            (
                startup_root("EXTENDS TLC\n", "", &defs, &format!("x = {init}")),
                vec![format!("Foo <- {scope}P")],
            )
        }
        2 => {
            features.insert("exact_spelling");
            if rng.below(2) == 0 {
                // TLC looks a symbol up by SANY's canonical name and nothing else
                let key = *rng.pick(&["\\leq", "<=", "=<"]);
                let defs = "Le(a, b) == FALSE\nInv == x = FALSE\n";
                (
                    startup_root("EXTENDS Naturals\n", "", defs, "x = (1 \\leq 2)"),
                    vec![format!("{key} <- Le")],
                )
            } else {
                // `I! !!` names the copy, whose source body the scoped entry replaces
                features.insert("named_symbol");
                let n =
                    "---- MODULE N ----\na !! b == a\nUse(a, b) == a !! b\n====\nI == INSTANCE N\n";
                let scope = *rng.pick(&["[N] ", ""]);
                let defs = "Right(a, b) == b\nInv == x = <<2, 2>>\n";
                (
                    startup_root(
                        "EXTENDS Naturals\n",
                        n,
                        defs,
                        "x = <<I! !!(1, 2), I!Use(1, 2)>>",
                    ),
                    vec![format!("!! <- {scope}Right")],
                )
            }
        }
        3 => {
            features.insert("java_arity");
            let by = *rng.pick(&["EmptyBag", "Len", "SubSeq", "STRING"]);
            let z = "---- MODULE Z ----\nEXTENDS Naturals\nAdd(a, b) == a + b\n====\nINSTANCE Z\n";
            let init = if rng.below(3) == 0 {
                "x = 0"
            } else {
                "x = Add(PrintT(\"a\"), PrintT(\"b\"))"
            };
            (
                startup_root(
                    "EXTENDS Naturals, Bags, Sequences, TLC\n",
                    z,
                    "Inv == TRUE\n",
                    init,
                ),
                vec![format!("+ <- [Z] {by}")],
            )
        }
        4 => {
            features.insert("chained_arity");
            // TLC checks each replacement against the arity of the definition it reaches
            let r = *rng.pick(&["R == 1", "R(a, b) == a"]);
            let defs = format!("{r}\nG(a, b) == a\nF(a, b) == b\nInv == x = 0\n");
            (
                startup_root("", "", &defs, "x = 0"),
                vec!["G <- R".to_owned(), format!("F <- [{MODULE}] G")],
            )
        }
        5 => {
            features.insert("definition_table");
            // TLC applies the table where the definition is used, failing off its rows or on
            // another number of arguments
            let arg = rng.range(1, 3);
            let (f, used) = match rng.below(4) {
                0 => ("F == 0", "F".to_owned()),
                1 => ("F(a, b) == 0", format!("F({arg}, {arg})")),
                _ => ("F(a) == 0", format!("F({arg})")),
            };
            let defs = format!("{f}\nInv == x \\in {{0, 99}}\n");
            (
                startup_root("", "", &defs, &format!("x = {used}")),
                vec!["F(1) = 99".to_owned()],
            )
        }
        6 => {
            features.insert("cfg_method_value");
            // TLC holds a Java method as a value, so a cfg field it replaces at the root is
            // that value rather than an operator to evaluate
            let by = *rng.pick(&["EmptyBag", "Len", "STRING"]);
            let scope = if rng.below(4) == 0 {
                format!("[{MODULE}] ")
            } else {
                String::new()
            };
            (
                startup_root("EXTENDS Bags, Sequences\n", "", "Inv == x = 0\n", "x = 0"),
                vec![format!("Inv <- {scope}{by}")],
            )
        }
        7 => {
            features.insert("replaced_outside_root");
            // TLC computes a replaced definition another module wrote at startup in that
            // module's place too, so a printing replacement prints once more than for a
            // replaced root definition
            let p = *rng.pick(&["P == PrintT(\"p\")", "P == 2"]);
            let (z, inner, init, scope) = *rng.pick(&[
                (
                    true,
                    "---- MODULE N ----\nEXTENDS Z\nUse == Foo\n====\nINSTANCE N\n",
                    "Use",
                    "",
                ),
                (true, "INSTANCE Z\n", "Foo", ""),
                (true, "INSTANCE Z\n", "1", "[Z] "),
                (true, "I == INSTANCE Z\n", "I!Foo", "[Z] "),
                // a replaced root definition, which TLC computes nothing for at startup
                (false, "Foo == 1\n", "Foo", ""),
            ]);
            let z = if z {
                "---- MODULE Z ----\nFoo == 1\n====\n"
            } else {
                ""
            };
            (
                startup_root(
                    "EXTENDS TLC\n",
                    &format!("{z}{inner}"),
                    &format!("{p}\nInv == TRUE\n"),
                    &format!("x = {init}"),
                ),
                vec![format!("Foo <- {scope}P")],
            )
        }
        8 => {
            features.insert("spec_replaced_conjunct");
            // TLC reads a SPECIFICATION conjunct a `<-` replaced by a Java method as the
            // method value, which cannot be a spec, and one replaced by a definition as that
            // definition's body, never as the value startup gave the conjunct's own definition
            let by = *rng.pick(&["Nat", "STRING", "TLCFP", "Bar", "BarS"]);
            let scope = if rng.below(2) == 0 {
                format!("[{MODULE}] ")
            } else {
                String::new()
            };
            let init = *rng.pick(&["(x \\in {})", "Init"]);
            return TextSpec {
                module: format!(
                    "---- MODULE {MODULE} ----\nEXTENDS Naturals, TLC, TLCExt\nVARIABLE x\n\
                     Foo == FALSE\nBar == 1\nBarS == x = 0\nInit == x = 0\nNext == UNCHANGED x\n\
                     Spec == {init} /\\ Foo /\\ [][Next]_x\n====\n"
                ),
                cfg: format!("SPECIFICATION Spec\nCONSTANT Foo <- {scope}{by}\n"),
                features,
            };
        }
        9 => {
            features.insert("java_min_level");
            // a use bound to TLCGet reads the checker's state, whatever the use's own name
            let (init, next) = *rng.pick(&[
                ("Foo(\"level\") = 1", "UNCHANGED x"),
                ("x = 0 /\\ Foo(\"level\") = 1", "UNCHANGED x"),
                ("x = 0", "Foo(\"level\") = 1 /\\ UNCHANGED x"),
            ]);
            return TextSpec {
                module: format!(
                    "---- MODULE {MODULE} ----\nEXTENDS Naturals, TLC\nVARIABLE x\nFoo(a) == 7\n\
                     Inv == TRUE\nInit == {init}\nNext == {next}\n====\n"
                ),
                cfg: startup_cfg(&["Foo <- TLCGet".to_owned()]),
                features,
            };
        }
        10 => {
            features.insert("scoped_java_alias");
            // a scoped `<-` on a Java method's body leaves the method in TLC's root table,
            // which another `<-` naming it reads
            let mut constants = vec!["TLCFP <- [TLCExt] MyFP".to_owned()];
            if rng.below(4) != 0 {
                constants.push("Other <- TLCFP".to_owned());
            }
            let defs = "MyFP(a) == 999\nOther(a) == 0\n\
                        Inv == x = 0 /\\ TLCFP(1) = 999 /\\ Other(1) # 999\n";
            (
                startup_root("EXTENDS Integers, TLCExt\n", "", defs, "x = 0"),
                constants,
            )
        }
        11 => {
            features.insert("value_then_table");
            // TLC's cfg reader adds a row to an earlier value of the same name and fails on it,
            // while a value after every row wins
            let mut constants = vec!["F = 7".to_owned(), "F(1) = 99".to_owned()];
            if rng.below(2) == 0 {
                constants.reverse();
            }
            let defs = "F(a) == 0\nInv == x = 7\n";
            (startup_root("", "", defs, "x = F(1)"), constants)
        }
        13 => {
            features.insert("java_root_field");
            // TLC's table holds a loaded Java method by its bare name over the value the cfg
            // gave that name, which a cfg field naming it finds, while a use reads the value
            let (import, name, arity) = *rng.pick(&[
                ("Bags", "EmptyBag", 0),
                ("TLCExt", "Trace", 0),
                ("TLCExt", "TLCFP", 1),
            ]);
            let conjunct = if arity == 0 { name } else { "TRUE" };
            let valued = if rng.below(2) == 0 {
                format!("CONSTANT {name} = TRUE\n")
            } else {
                String::new()
            };
            return value_field(rng, import, "", name, conjunct, &valued, features);
        }
        14 => {
            features.insert("table_field");
            // TLC holds an operator table as a value, which a cfg field naming it, directly
            // or through a `<-`, finds in place of a definition
            let scoped = format!("CONSTANT H <- [{MODULE}] F\n");
            let (name, bind) = *rng.pick(&[
                ("F", ""),
                ("H", "CONSTANT H <- F\n"),
                ("H", scoped.as_str()),
            ]);
            let conjunct = if name == "H" { "H" } else { "TRUE" };
            let entries = format!("CONSTANT F(1) = 99\n{bind}");
            return value_field(
                rng,
                "TLC",
                "F(a) == 0\nH == TRUE\n",
                name,
                conjunct,
                &entries,
                features,
            );
        }
        15 => {
            features.insert("root_table_name");
            // TLC's root table holds no theorem but holds TRUE and the method a trace module
            // binds a root definition's name to
            let field = *rng.pick(&["INVARIANT", "PROPERTY", "CONSTRAINT"]);
            let (defs, name, replaced) = *rng.pick(&[
                ("THEOREM Thm == TRUE\nInv == TRUE\n", "Thm", false),
                ("Thm == TRUE\nInv == TRUE\n", "Thm", false),
                ("Inv == TRUE\n", "TRUE", false),
                ("Inv == TRUE\n", "Nat", true),
                ("Head == TRUE\nInv == TRUE\n", "Head", false),
            ]);
            let constants = if replaced {
                vec!["Nat <- TRUE".to_owned()]
            } else {
                Vec::new()
            };
            return TextSpec {
                module: startup_root("EXTENDS Naturals\n", "", defs, "x = 0"),
                cfg: format!("{}{field} {name}\n", startup_cfg(&constants)),
                features,
            };
        }
        16 => {
            features.insert("init_fold");
            // TLC's startup folds a constant-level definition to a value an INIT or NEXT cannot
            // name, but leaves a bare numeral, a `<-` replacement's written definition, one
            // whose computation fails and one a module-scoped binding sits on as written, and
            // reads INIT and NEXT only once startup has printed
            let (defs, init, next, entry) = *rng.pick(&[
                ("D == FALSE\n", "D", "Next", ""),
                ("D == {}\n", "D", "Next", ""),
                ("U == 1\n", "U", "Next", ""),
                ("CONSTANT K\nD == FALSE\n", "K", "Next", "K <- D"),
                ("CONSTANT K\nD == x = 0\n", "K", "Next", "K <- D"),
                ("D == FALSE\n", "D", "Next", "D = [M] TRUE"),
                ("Good == TRUE\nD == FALSE\n", "D", "Next", "D <- [M] Good"),
                ("N == FALSE\n", "Start", "N", "N = [M] TRUE"),
                ("D == 1 \\div 0\n", "D", "Next", ""),
                ("N == 1 \\div 0\n", "Start", "N", ""),
                ("P == PrintT(\"p\")\nD == TRUE\n", "D", "Next", ""),
            ]);
            if entry.contains("[M]") || defs.contains("div") || defs.contains("Print") {
                features.insert("init_after_startup");
            }
            let mut cfg = format!("INIT {init}\nNEXT {next}\nINVARIANT Inv\n");
            if !entry.is_empty() {
                let entry = entry.replace("[M]", &format!("[{MODULE}]"));
                cfg.push_str(&format!("CONSTANT {entry}\n"));
            }
            return TextSpec {
                module: format!(
                    "---- MODULE {MODULE} ----\nEXTENDS Integers, TLC\nVARIABLE x\n{defs}\
                     Start == x = 0\nInv == TRUE\nNext == UNCHANGED x\n====\n"
                ),
                cfg,
                features,
            };
        }
        17 => {
            features.insert("spec_builtin_conjunct");
            // TLC's occurrence lookup finds a variable, a built-in value or a Java method for
            // a conjunct, none of which can be a spec
            let conjunct = *rng.pick(&["x", "BOOLEAN", "STRING", "x = 0"]);
            let init = *rng.pick(&["x \\in {}", "x = 0"]);
            return TextSpec {
                module: format!(
                    "---- MODULE {MODULE} ----\nVARIABLE x\nInit == {init}\nNext == x' = x\n\
                     Spec == Init /\\ {conjunct} /\\ [][Next]_x\n====\n"
                ),
                cfg: "SPECIFICATION Spec\n".to_owned(),
                features,
            };
        }
        18 => {
            features.insert("table_arity");
            // TLC takes a table of any arity and fails only where another number of arguments
            // is applied, while a value replaces each application whole
            let (inv, binding) = *rng.pick(&[
                ("TRUE", "F(1, 2) = 3"),
                ("F(1) = 3", "F(1, 2) = 3"),
                ("F(1) = 3", "F(1) = 3"),
                ("F(1)", "F = TRUE"),
                ("F(1)", "F <- TRUE"),
            ]);
            let defs = format!("CONSTANT F(_)\nInv == {inv}\n");
            (
                startup_root("", "", &defs, "x = 0"),
                vec![binding.to_owned()],
            )
        }
        19 => {
            features.insert("constraint_scoped_binding");
            // TLC's processing of a CONSTRAINT or ACTION_CONSTRAINT stores it on the named
            // definition in the place of a scoped binding on its body, which another
            // reference then misses; an INVARIANT or VIEW leaves the binding
            let field = *rng.pick(&["CONSTRAINT", "ACTION_CONSTRAINT", "INVARIANT", "VIEW"]);
            let k = *rng.pick(&["x = 0 /\\ P", "x = 0"]);
            // a `_POSSIBLE` naming the definition reads the binding as another reference does
            let possible = if rng.below(2) == 0 {
                features.insert("constraint_possible");
                "_POSSIBLE P\n"
            } else {
                ""
            };
            return TextSpec {
                module: format!(
                    "---- MODULE {MODULE} ----\nEXTENDS Naturals\nVARIABLE x\nP == x = 0\n\
                     K == {k}\nNext == x' = (x + 1) % 3\n====\n"
                ),
                cfg: format!(
                    "INIT K\nNEXT Next\nCONSTANT P <- [{MODULE}] FALSE\n{field} P\n{possible}"
                ),
                features,
            };
        }
        20 => {
            features.insert("java_name_constant");
            // a declared constant named like a Java method TLC loads, by its trace modules or
            // a LOCAL INSTANCE, takes its cfg value where the spec reads it, while a cfg field
            // naming it reads the method in TLC's root table
            let (decl, init, entry) = *rng.pick(&[
                ("Head", "x = Head", "Head = 0"),
                ("Head(_)", "x = Head(1)", "Head(1) = 0"),
                ("Len", "x = Len", "Len = 0"),
                ("Nat", "x \\in Nat", "Nat = {0}"),
                ("Print", "x = Print", "Print = 0"),
            ]);
            let z = *rng.pick(&[
                "",
                "---- MODULE Z ----\nLOCAL INSTANCE Sequences\n====\nINSTANCE Z\n",
            ]);
            let inv = if decl == "Head" && rng.below(2) == 0 {
                "Inv == Head = Head\n"
            } else {
                "Inv == x = 0\n"
            };
            let defs = format!("CONSTANT {decl}\n{inv}");
            let module = startup_root("", z, &defs, init);
            if inv.contains("Head = Head") {
                // the root table's Head is the method, not the cfg's value
                return TextSpec {
                    module,
                    cfg: "INIT Init\nNEXT Next\nINVARIANT Head\nCONSTANT Head = TRUE\n".to_owned(),
                    features,
                };
            }
            (module, vec![entry.to_owned()])
        }
        _ => {
            features.insert("java_name_variable");
            // TLC reads its table's Java method where the spec names a variable of that name
            let (import, name, use_) = *rng.pick(&[
                ("Naturals", "Nat", "0 \\in Nat"),
                ("Sequences", "Len", "Len(<<1>>) = 1"),
            ]);
            let z = format!(
                "---- MODULE Z ----\nLOCAL INSTANCE {import}\nInZ == {use_}\n====\nINSTANCE Z\n\
                 VARIABLE {name}\n"
            );
            (
                startup_root("", &z, "Inv == InZ\n", &format!("x = 0 /\\ {name} = {{}}")),
                Vec::new(),
            )
        }
    };
    TextSpec {
        module,
        cfg: startup_cfg(&constants),
        features,
    }
}

/// A cfg field, or a conjunct of the SPECIFICATION, naming `name`, which the cfg's `entries`
/// leave TLC's table holding as a value, in a spec importing `import` with `defs`, whose
/// SPECIFICATION conjoins `conjunct`
fn value_field(
    rng: &mut Rng,
    import: &str,
    defs: &str,
    name: &str,
    conjunct: &str,
    entries: &str,
    features: BTreeSet<&'static str>,
) -> TextSpec {
    let init = *rng.pick(&["x = 0", "x \\in {}"]);
    let field = *rng.pick(&[
        "INVARIANT",
        "PROPERTY",
        "CONSTRAINT",
        "ACTION_CONSTRAINT",
        "INIT",
        "NEXT",
        "VIEW",
        "_POSSIBLE",
        "ALIAS",
        "POSTCONDITION",
        "SYMMETRY",
        "SPECIFICATION",
    ]);
    let fields = match field {
        "SPECIFICATION" if conjunct == name => "SPECIFICATION Spec\n".to_owned(),
        "SPECIFICATION" => format!("SPECIFICATION {name}\n"),
        "INIT" => format!("INIT {name}\nNEXT Next\n"),
        "NEXT" => format!("INIT Init\nNEXT {name}\n"),
        "ALIAS" => format!("INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS {name}\n"),
        _ => format!("INIT Init\nNEXT Next\n{field} {name}\n"),
    };
    TextSpec {
        module: format!(
            "---- MODULE {MODULE} ----\nEXTENDS Naturals, {import}\nVARIABLE x\n{defs}\
             Init == {init}\nNext == UNCHANGED x\nInv == x = 1\n\
             Spec == Init /\\ {conjunct} /\\ [][Next]_x\n====\n"
        ),
        cfg: format!("{fields}{entries}"),
        features,
    }
}

/// An operator an INSTANCE passes to a Java fold or sort. TLC gives the method the literal of a
/// definition whose body is a numeral or a string, which it refuses as no operator even where
/// it would never call one, however many instances pass the definition on
fn literal_operators(rng: &mut Rng) -> TextSpec {
    let (body, class) = *rng.pick(&[
        ("0", "literal_numeral"),
        ("\"s\"", "literal_string"),
        ("a", "literal_computed"),
        // TRUE is no literal node
        ("TRUE", "literal_boolean"),
    ]);
    let seq = *rng.pick(&["<<>>", "<<1>>"]);
    let set = if seq == "<<>>" { "{}" } else { "{1}" };
    let base = rng.range(0, 9);
    let (call, method) = match rng.below(4) {
        0 => (format!("FoldLeft(F, {base}, {seq})"), "literal_fold_left"),
        1 => (format!("FoldSet(F, {base}, {set})"), "literal_fold_set"),
        2 => (
            format!("FoldFunction(F, {base}, {seq})"),
            "literal_fold_function",
        ),
        _ => (format!("SortSeq({seq}, F)"), "literal_sort_seq"),
    };
    let (nested, module, constant, route) = if rng.chance(1, 2) {
        (
            "---- MODULE FuzzOuter ----\nCONSTANT H(_, _)\nK == INSTANCE FuzzFold WITH F <- H\n\
             R == K!R\n====\n",
            "FuzzOuter",
            "H",
            "literal_nested_instance",
        )
    } else {
        ("", "FuzzFold", "F", "literal_direct_instance")
    };
    TextSpec {
        module: format!(
            "---- MODULE {MODULE} ----\nEXTENDS Naturals\n\
             ---- MODULE FuzzFold ----\nEXTENDS TLC, Functions, SequencesExt, FiniteSetsExt\n\
             CONSTANT F(_, _)\nR == {call}\n====\n{nested}\
             VARIABLE x\nG(a, b) == {body}\nI == INSTANCE {module} WITH {constant} <- G\n\
             Init == x = 0\nNext == x = 0 /\\ x' = 1\nInv == x = 1 => I!R = I!R\n====\n"
        ),
        cfg: cfg(&[], &["Inv".into()], "", false),
        features: BTreeSet::from(["literal_operator", class, method, route]),
    }
}

/// `UNCHANGED` across substituting `INSTANCE`, `LET`, and label boundaries, directly in
/// `Next` and reached through `ENABLED` via `LET`, operator arguments, and `LAMBDA`
fn unchanged_boundary(rng: &mut Rng) -> TextSpec {
    let mut features = BTreeSet::from(["unchanged_boundary"]);
    let start = rng.range(0, 4);
    let step_to = start + 1;
    let target = match rng.below(5) {
        0 => {
            features.insert("unchanged_instance_tuple");
            "UNCHANGED I!vars"
        }
        1 => {
            features.insert("unchanged_instance_var");
            "UNCHANGED I!W"
        }
        2 => {
            features.insert("unchanged_let_tuple");
            "UNCHANGED (LET t == <<x>> IN t)"
        }
        3 => {
            features.insert("unchanged_label_tuple");
            "UNCHANGED (Lab :: <<x>>)"
        }
        _ => {
            features.insert("unchanged_let_var");
            "UNCHANGED (LET t == x IN t)"
        }
    };
    let (next, inv) = match rng.below(5) {
        0 => {
            features.insert("unchanged_direct");
            (target.to_owned(), format!("x >= {start}"))
        }
        1 => {
            features.insert("unchanged_preassigned");
            (
                format!("(Step({start}) \\/ x' = {step_to}) /\\ {target}"),
                format!("x >= {start}"),
            )
        }
        2 => {
            features.insert("unchanged_enabled_let");
            (
                format!("x < {step_to} /\\ x' = x + 1"),
                format!("LET B == {target} IN ENABLED B"),
            )
        }
        3 => {
            features.insert("unchanged_enabled_op");
            (
                format!("x < {step_to} /\\ x' = x + 1"),
                format!("K({target})"),
            )
        }
        _ => {
            features.insert("unchanged_enabled_lambda");
            let lam_target = target.replace("Lab ::", "Lab(n) ::");
            (
                format!("x < {step_to} /\\ x' = x + 1"),
                format!("KOp(LAMBDA n : {lam_target})"),
            )
        }
    };
    TextSpec {
        module: format!(
            r#"---- MODULE {MODULE} ----
EXTENDS Naturals
---- MODULE Leaf ----
VARIABLE v
W == v
vars == <<v>>
====
VARIABLE x
I == INSTANCE Leaf WITH v <- x
Step(n) == x' = n
K(A) == ENABLED A
KOp(Op(_)) == ENABLED Op(1)
Init == x = {start}
Next == {next}
Inv == {inv}
====
"#
        ),
        cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\n".to_owned(),
        features,
    }
}

/// An `ENABLED` or fairness stated in a module an `INSTANCE` copies, plain or parameterized,
/// over variables substituted by the same argument, expressions or names alike: it primes the
/// module's own variables, apart from each other and from what the argument reads
fn instance_enabled(rng: &mut Rng) -> TextSpec {
    let mut features = BTreeSet::from(["instance_enabled"]);
    let limit = rng.range(1, 4);
    let (instance, name, form) = *rng.pick(&[
        ("I == INSTANCE Leaf WITH c <- x, d <- x", "I", "apart_plain"),
        (
            "P(k) == INSTANCE Leaf WITH c <- k, d <- k",
            "P(x)",
            "apart_parameter",
        ),
        (
            "P(k) == INSTANCE Leaf WITH c <- k + 1, d <- x",
            "P(x)",
            "apart_expression",
        ),
        (
            "P(k) == INSTANCE Leaf WITH c <- k, d <- x",
            "P(1)",
            "apart_constant",
        ),
        ("P(c, d) == INSTANCE Leaf", "P(x, x)", "apart_implicit"),
        (
            "c == x\nd == x\nI == INSTANCE Leaf",
            "I",
            "apart_implicit_plain",
        ),
        (
            "P(F(_)) == INSTANCE Leaf WITH c <- F(x), d <- F(0)",
            "P(LAMBDA v : v + 1)",
            "apart_operator",
        ),
        (
            "P(k) == INSTANCE Middle WITH w <- k",
            "P(x)!J(x)",
            "apart_nested",
        ),
    ]);
    features.insert(form);
    let (use_of, place) = *rng.pick(&[
        ("CanStep", "apart_stated"),
        ("CanRead", "apart_unprimed_read"),
        ("CanSame", "apart_conflict"),
        ("ByArgument", "apart_operator_argument"),
        ("ByLet", "apart_let_operator"),
        ("LetPair", "apart_let_definition"),
        ("LetClash", "apart_let_conflict"),
        ("Again", "apart_nested_enabled"),
    ]);
    features.insert(place);
    let holds = format!("{name}!{use_of}");
    let mut fair = String::new();
    let (next, inv, property) = match rng.below(8) {
        0 => {
            features.insert("apart_guard");
            (
                format!("x < {limit} /\\ {holds} /\\ x' = x + 1"),
                "TRUE".to_owned(),
                None,
            )
        }
        1 => {
            features.insert("apart_negated");
            (
                format!("x < {limit} /\\ x' = x + 1"),
                format!("~{holds}"),
                None,
            )
        }
        2 => {
            features.insert("apart_let");
            (
                format!("x < {limit} /\\ x' = x + 1"),
                format!("LET now == {holds} IN now \\/ x # {limit}"),
                None,
            )
        }
        3 => {
            features.insert("apart_fairness");
            (
                format!("x < {limit} /\\ x' = x + 1"),
                "TRUE".to_owned(),
                Some(format!(
                    "{name}!{}",
                    rng.pick(&["Weak", "Strong", "Passed"])
                )),
            )
        }
        4 => {
            features.insert("apart_specification");
            fair = format!(" /\\ {name}!{}", rng.pick(&["Weak", "Strong", "Passed"]));
            (
                format!("x < {limit} /\\ x' = x + 1"),
                "TRUE".to_owned(),
                Some(format!("<>(x = {limit})")),
            )
        }
        5 => {
            // the action is enabled, and a step that reads the one argument twice never takes it
            features.insert("apart_step");
            fair = " /\\ WF_x(Next)".to_owned();
            (
                "x' = 1 - x".to_owned(),
                "TRUE".to_owned(),
                Some(format!("{name}!{}", rng.pick(&["Taken", "TakenAction"]))),
            )
        }
        6 => {
            // TLC counts the action a LET defines toward the level of a conjunct it keeps whole
            features.insert("apart_conjunct");
            fair = format!(" /\\ ~{name}!{}", rng.pick(&["Kept", "Never"]));
            (
                format!("x < {limit} /\\ x' = x + 1"),
                "TRUE".to_owned(),
                None,
            )
        }
        _ => {
            features.insert("apart_invariant");
            (format!("x < {limit} /\\ x' = x + 1"), holds, None)
        }
    };
    let (live, check) = match property {
        Some(p) => (format!("Live == {p}\n"), "PROPERTY Live\n"),
        None => (String::new(), ""),
    };
    TextSpec {
        module: format!(
            r#"---- MODULE {MODULE} ----
EXTENDS Naturals
---- MODULE Leaf ----
VARIABLES c, d
Step == c' = 1 /\ d' = 2
Same == c' = 1 /\ c' = 2
Set(v) == c' = v
Uses(A(_)) == ENABLED (A(1) /\ c' = 2)
CanStep == ENABLED Step
CanRead == ENABLED (c' = c /\ d' = c + 1 /\ c < 2)
CanSame == ENABLED Same
ByArgument == Uses(Set)
LetPair == LET S == Step  T == S IN ENABLED T
LetClash == LET S == c' = 1 IN ENABLED (S /\ c' = 2)
ByLet == LET S(v) == d' = v IN ENABLED (S(1) /\ c' = 2)
Again == ENABLED (c' = 1 /\ ENABLED (c' = 2 /\ d' = 3) /\ d' = 2)
Weak == WF_c(Step)
Strong == SF_<<c, d>>(Step)
Passed == LET F(A(_)) == WF_c(A(1) /\ d' = 2) IN F(Set)
Two(v, w) == ENABLED (v' = 1 /\ w' = 2)
Taken == SF_c(Two(c, d) /\ c' \in 0..1)
TakenAction == LET E(a) == ENABLED a IN SF_c(E(Step) /\ c' \in 0..1)
Kept == LET S == Step IN ~ENABLED S
Never == ~ENABLED Step
====
---- MODULE Middle ----
VARIABLE w
J(j) == INSTANCE Leaf WITH c <- w, d <- j
====
VARIABLE x
{instance}
Init == x = 0
Next == {next}
Inv == {inv}
Spec == Init /\ [][Next]_x{fair}
{live}====
"#
        ),
        cfg: format!("SPECIFICATION Spec\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n{check}"),
        features,
    }
}

/// A source wrapper and a Java fallback both have to see their configured helpers
fn module_overrides_spec(rng: &mut Rng) -> TextSpec {
    if rng.clone().below(16) == 3 {
        rng.next_u64();
        return literal_operators(rng);
    }
    if rng.clone().below(16) == 5 {
        rng.next_u64();
        return unchanged_boundary(rng);
    }
    if rng.clone().below(16) == 7 {
        rng.next_u64();
        return instance_enabled(rng);
    }
    match rng.below(4) {
        0 => return nested_overrides(rng),
        1 => return startup_overrides(rng),
        2 => return binding_classes(rng),
        _ => {}
    }
    let k = rng.range(1, 30);
    let arg = rng.range(1, 30);
    let op = if rng.below(2) == 0 { "+" } else { "*" };
    let expected = if op == "+" { k + arg } else { k * arg };
    let replace = if rng.below(2) == 0 {
        "ReplaceFirstSubSeq"
    } else {
        "ReplaceAllSubSeqs"
    };
    TextSpec {
        module: format!(
            r#"---- MODULE {MODULE} ----
EXTENDS Naturals, Randomization, Combinatorics, SequencesExt
---- MODULE FuzzArgument ----
CONSTANTS Op(_, _), K
Value == Op(K, {arg})
====
VARIABLE x
Draw(k, n, s) == {{{{}}}}
Empty(s) == {{}}
P(k, F(_, _)) == INSTANCE FuzzArgument WITH K <- k, Op <- F
Init == x = <<{arg}, {arg}>>
Next == x' = {replace}(<<0>>, <<{arg}>>, x)
Inv == /\ x = <<{arg}, {arg}>>
       /\ TestRandomSetOfSubsets(0, 0, {{}})[1] = 1
       /\ P(factorial, {op})!Value = {expected}
       /\ ReplaceAllSubSeqs("{arg}", "a", "aa") = "{arg}{arg}"
       /\ ReplaceFirstSubSeq("{k}", "b", "bb") = "{k}b"
====
"#
        ),
        cfg: format!(
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT factorial = [Combinatorics] {k}\nCONSTANT RandomSetOfSubsets <- Draw\nCONSTANT SubSeqs <- Empty\n"
        ),
        features: BTreeSet::from([
            "scoped_function",
            "callback_fallback",
            "configured_draw",
            "instance_operator",
        ]),
    }
}

/// Which generator `fuzz diff` draws its specs from
#[derive(
    Clone,
    Copy,
    Debug,
    Default,
    PartialEq,
    Eq,
    Hash,
    PartialOrd,
    Ord,
    Serialize,
    serde::Deserialize,
    ValueEnum,
)]
#[serde(rename_all = "kebab-case")]
pub enum Template {
    /// The typed random generator ([`super::spec::generate`])
    #[default]
    Random,
    Override,
    /// Configured module values, callbacks and operator parameters
    ModuleOverrides,
    Symmetry,
    HostileText,
    Multiplicity,
    RuntimeSetTuple,
    LazyFunction,
    /// Stored functions observed before or after state admission
    StoredFunction,
    MadeStrings,
    InfiniteCompare,
    Subseq,
    /// Sequence folds and nested SVG traces, requiring CommunityModules-deps.jar
    Community,
    Temporal,
    TlcgetKey,
    RuntimeClassSet,
    ContinuedDeadlock,
    CommunityIo,
    StatementCache,
    MixedFailures,
    SimulationOrder,
    SetQuantifier,
    /// Signed Bitwise operands, masked shift distances and argument errors
    Bitwise,
    /// Java bag scans and lookups on valid and invalid function graphs
    BagQueries,
    /// Bitwise operands and bag totals at the limit of TLC's integer range
    QueryOverflow,
    /// Late Init branches and checks on pruned states, with TLCEval and VIEW
    InitOrder,
    /// Action properties on steps rejected by state or action constraints
    PrunedAction,
    /// Faults forced by lazy sets and sequence callbacks
    FilterFault,
    /// Set operators and tests on a value that is a model value in some states
    ModelOrSet,
    /// Updates of a function whose lazy domain has an empty part
    ExceptDomain,
    /// Questions whether a set built from a failing test or from no set is finite
    FiniteSets,
}

/// Why a template skips a check before running it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SkipReason {
    pub why: &'static str,
    pub detail: &'static str,
}

const TEMPORAL_STRATUM: u64 = 3 << 62;
const WIDE_KEY: u64 = 1 << 63;
const FUNCTION_ONLY: u64 = 1 << 63;

impl Template {
    /// The adversarial families, without the random generator
    pub const ADVERSARIAL: [Template; 29] = [
        Template::Override,
        Template::ModuleOverrides,
        Template::Symmetry,
        Template::HostileText,
        Template::Multiplicity,
        Template::RuntimeSetTuple,
        Template::LazyFunction,
        Template::StoredFunction,
        Template::MadeStrings,
        Template::InfiniteCompare,
        Template::Subseq,
        Template::Temporal,
        Template::TlcgetKey,
        Template::RuntimeClassSet,
        Template::ContinuedDeadlock,
        Template::CommunityIo,
        Template::StatementCache,
        Template::MixedFailures,
        Template::SimulationOrder,
        Template::SetQuantifier,
        Template::Bitwise,
        Template::BagQueries,
        Template::QueryOverflow,
        Template::InitOrder,
        Template::PrunedAction,
        Template::FilterFault,
        Template::ModelOrSet,
        Template::ExceptDomain,
        Template::FiniteSets,
    ];

    pub fn label(self) -> &'static str {
        match self {
            Template::Random => "random",
            Template::ContinuedDeadlock => "continued-deadlock",
            Template::CommunityIo => "community-io",
            Template::StatementCache => "statement-cache",
            Template::MixedFailures => "mixed-failures",
            Template::SimulationOrder => "simulation-order",
            Template::Override => "override",
            Template::ModuleOverrides => "module-overrides",
            Template::Symmetry => "symmetry",
            Template::HostileText => "hostile-text",
            Template::Multiplicity => "multiplicity",
            Template::RuntimeSetTuple => "runtime-set-tuple",
            Template::LazyFunction => "lazy-function",
            Template::StoredFunction => "stored-function",
            Template::MadeStrings => "made-strings",
            Template::InfiniteCompare => "infinite-compare",
            Template::Subseq => "subseq",
            Template::Community => "community",
            Template::Temporal => "temporal",
            Template::TlcgetKey => "tlcget-key",
            Template::RuntimeClassSet => "runtime-class-set",
            Template::SetQuantifier => "set-quantifier",
            Template::Bitwise => "bitwise",
            Template::BagQueries => "bag-queries",
            Template::QueryOverflow => "query-overflow",
            Template::InitOrder => "init-order",
            Template::PrunedAction => "pruned-action",
            Template::FilterFault => "filter-fault",
            Template::ModelOrSet => "model-or-set",
            Template::ExceptDomain => "except-domain",
            Template::FiniteSets => "finite-sets",
        }
    }

    /// The checks whose TLC answer depends on TLC's random successor order, so TLC can answer
    /// them differently from run to run
    ///
    /// Under `-dfid` TLC takes successors in a random order, so which member of an orbit stands
    /// for it, and so an asymmetric invariant's verdict, changes between TLC's own runs
    pub fn random_tlc_order(self) -> &'static [Check] {
        match self {
            Template::Symmetry => &[Check::Dfid],
            Template::Random
            | Template::Override
            | Template::ModuleOverrides
            | Template::HostileText
            | Template::Multiplicity
            | Template::RuntimeSetTuple
            | Template::LazyFunction
            | Template::StoredFunction
            | Template::MadeStrings
            | Template::InfiniteCompare
            | Template::Subseq
            | Template::Community
            | Template::Temporal
            | Template::TlcgetKey
            | Template::ContinuedDeadlock
            | Template::CommunityIo
            | Template::StatementCache
            | Template::MixedFailures
            | Template::SimulationOrder
            | Template::SetQuantifier
            | Template::Bitwise
            | Template::BagQueries
            | Template::QueryOverflow
            | Template::InitOrder
            | Template::PrunedAction
            | Template::FilterFault
            | Template::ModelOrSet
            | Template::ExceptDomain
            | Template::FiniteSets
            | Template::RuntimeClassSet => &[],
        }
    }

    /// Why this template skips `check` before running it, if it does
    pub fn skip_reason(self, check: Check) -> Option<SkipReason> {
        if self.random_tlc_order().contains(&check) {
            Some(SkipReason {
                why: "random_tlc_order",
                detail: "TLC's -dfid explores successors in a random order, so SYMMETRY orbit representatives vary between runs",
            })
        } else if self == Template::MadeStrings && check.requires_compiler() {
            Some(SkipReason {
                why: "constructed_string_order",
                detail: "Compiled searches cannot order strings first constructed during the search as TLC does",
            })
        } else if self == Template::Temporal {
            match check {
                Check::Dfid => Some(SkipReason {
                    why: "unsupported_liveness_mode",
                    detail: "TLC's -dfid does not support checking liveness properties (tlaplus#548), and warpspec --dfid requires --skip-liveness",
                }),
                Check::Continue | Check::ContinueDeadlock | Check::ContinueTlc => {
                    Some(SkipReason {
                        why: "unsupported_liveness_mode",
                        detail: "warpspec --continue requires --skip-liveness for temporal properties, and TLC's -continue throws on safety-temporal properties",
                    })
                }
                _ => None,
            }
        } else {
            None
        }
    }

    /// The modes relevant to each family when no checks are named
    pub fn default_checks(self) -> Vec<Check> {
        use Check::*;
        match self {
            Self::StoredFunction => vec![
                Bfs,
                Jit,
                Interp,
                ColdAuto,
                Compact,
                Spill,
                Continue,
                ContinueTlc,
                Simulate,
                Dfid,
            ],
            Self::SimulationOrder => vec![Simulate, Generate],
            // check the compatibility CLI's exit code after a continued overflow
            Self::QueryOverflow => vec![ContinueTlc],
            Self::InitOrder => vec![
                Bfs,
                Jit,
                Interp,
                ColdAuto,
                Threads,
                ThreadsJit,
                ThreadsInterp,
            ],
            Self::PrunedAction => vec![
                Bfs,
                Jit,
                Interp,
                ColdAuto,
                Threads,
                ThreadsJit,
                ThreadsInterp,
                Compact,
                Spill,
            ],
            Self::ContinuedDeadlock => {
                vec![Bfs, Jit, Interp, ColdAuto, ContinueDeadlock, ContinueTlc]
            }
            Self::MixedFailures => vec![Bfs, Jit, Interp, ColdAuto, ContinueTlc],
            Self::CommunityIo | Self::StatementCache => vec![Bfs, Jit, Interp, ColdAuto],
            _ => Check::all()
                .into_iter()
                // the typed generator bounds its arithmetic; adversarial families deliberately overflow
                .filter(|c| *c != DefaultInts || self == Self::Random)
                .filter(|c| !matches!(c, Simulate | Generate | ContinueDeadlock | ContinueTlc))
                .collect(),
        }
    }

    /// Derive the recorded case seed without depending on campaign size or other results
    pub fn case_seed(self, campaign: u64, index: u64) -> u64 {
        let seed = spec::spec_seed(campaign, index);
        match self {
            // cycle the high two bits so every fourth case exercises a wide safety search
            Self::Temporal => (seed & !TEMPORAL_STRATUM) | (index << 62),
            Self::StoredFunction => (seed & !15) | (index & 15),
            Self::Override if index % 3 == 2 => seed & !FUNCTION_ONLY,
            Self::Override => seed | FUNCTION_ONLY,
            // reserve one in eight cases for a wide search on all three backends
            Self::InitOrder | Self::Multiplicity | Self::BagQueries => (seed & !7) | (index & 7),
            Self::TlcgetKey if index.is_multiple_of(4) => seed | WIDE_KEY,
            Self::TlcgetKey => {
                // cycle through the original groups independently of the wide cases.
                // the remainder selects the group and the high bit stays clear
                let count = KEY_FORMS.len() as u64;
                let original = index - index / 4 - 1;
                let form = (campaign % count + original) % count;
                seed % (WIDE_KEY / count) * count + form
            }
            _ => seed,
        }
    }

    /// Whether this recorded case seed selects a wide search
    pub(super) fn is_wide(self, seed: u64) -> bool {
        match self {
            Self::Temporal => seed & TEMPORAL_STRATUM == TEMPORAL_STRATUM,
            Self::TlcgetKey => seed & WIDE_KEY != 0,
            Self::InitOrder | Self::Multiplicity | Self::BagQueries => seed % 8 == 3,
            _ => false,
        }
    }

    /// The case `seed` names, or None for the random generator, whose specs are typed trees
    pub fn generate(self, seed: u64) -> Option<TextSpec> {
        let mut rng = Rng::new(seed);
        Some(match self {
            Template::Random => return None,
            Template::ContinuedDeadlock => continued_deadlock(&mut rng),
            Template::CommunityIo => community_io(&mut rng),
            Template::StatementCache => statement_cache(&mut rng),
            Template::MixedFailures => mixed_failures(&mut rng),
            Template::SimulationOrder => simulation_order(&mut rng),
            Template::Override if seed & FUNCTION_ONLY != 0 => {
                override_function(&mut rng, OverrideCase::FunctionOnly)
            }
            Template::Override => override_spec(&mut rng),
            Template::ModuleOverrides => module_overrides_spec(&mut rng),
            Template::Symmetry => symmetry_spec(&mut rng),
            Template::HostileText => hostile_spec(&mut rng),
            Template::Multiplicity if self.is_wide(seed) => argument_action(&mut rng, true),
            Template::Multiplicity if seed % 8 == 4 => argument_action(&mut rng, false),
            Template::Multiplicity => multiplicity_spec(&mut rng),
            Template::RuntimeSetTuple => runtime_set_tuple_spec(&mut rng),
            Template::LazyFunction => lazy_function_spec(&mut rng),
            Template::StoredFunction => stored_function(&mut rng, seed & 15),
            Template::MadeStrings => made_strings(&mut rng),
            Template::InfiniteCompare => infinite_compare_spec(&mut rng),
            Template::Subseq => subseq_spec(&mut rng),
            Template::Community => community_spec(&mut rng),
            Template::Temporal if self.is_wide(seed) => wide_temporal(&mut rng),
            Template::Temporal => temporal_spec(&mut rng),
            Template::TlcgetKey if self.is_wide(seed) => wide_tlcget(&mut rng),
            Template::TlcgetKey => {
                let form = KEY_FORMS[(seed % KEY_FORMS.len() as u64) as usize];
                let shape = *rng.pick(form);
                tlcget_key_spec(&mut rng, shape)
            }
            Template::RuntimeClassSet => runtime_class_set_spec(&mut rng),
            Template::SetQuantifier => set_quantifier_spec(&mut rng),
            Template::Bitwise => bitwise(&mut rng),
            Template::BagQueries if self.is_wide(seed) => malformed_bag(&mut rng),
            Template::BagQueries if seed % 8 == 4 => discarded_bag(&mut rng),
            Template::BagQueries => bag_queries(&mut rng),
            Template::QueryOverflow => query_overflow(&mut rng),
            Template::InitOrder if self.is_wide(seed) => wide_init(&mut rng),
            Template::InitOrder => init_order(&mut rng),
            Template::PrunedAction => pruned_action(&mut rng),
            Template::FilterFault => filter_fault(&mut rng),
            Template::ModelOrSet => model_or_set(&mut rng),
            Template::ExceptDomain => except_domain(&mut rng),
            Template::FiniteSets => finite_sets(&mut rng),
        })
    }
}

/// A generated module and cfg, with the features it exercises for the campaign's counts
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TextSpec {
    pub module: String,
    pub cfg: String,
    pub features: BTreeSet<&'static str>,
}

/// Picks `n` distinct items of `xs` in a random order
fn sample<'a, T>(rng: &mut Rng, xs: &'a [T], n: usize) -> Vec<&'a T> {
    let mut idx: Vec<usize> = (0..xs.len()).collect();
    for i in (1..idx.len()).rev() {
        let j = rng.below(i as u64 + 1) as usize;
        idx.swap(i, j);
    }
    idx.into_iter()
        .take(n.min(xs.len()))
        .map(|i| &xs[i])
        .collect()
}

/// Picks between `lo` and `hi` distinct items of `xs` in a random order
fn sample_between<'a, T>(rng: &mut Rng, xs: &'a [T], lo: i64, hi: i64) -> Vec<&'a T> {
    let n = rng.range(lo, hi) as usize;
    sample(rng, xs, n)
}

/// The module text around `body`: header, `EXTENDS`, and the closing line
fn wrap(preamble: &str, body: &str) -> String {
    format!(
        "---- MODULE {MODULE} ----\n{preamble}EXTENDS Integers, Sequences, FiniteSets, TLC\n{body}====\n"
    )
}

/// The cfg of a spec with `Init`, `Next` and these sections
fn cfg(constants: &[String], invariants: &[String], extra: &str, deadlock: bool) -> String {
    let mut o = String::new();
    if !constants.is_empty() {
        let _ = writeln!(o, "CONSTANTS {}", constants.join(" "));
    }
    o.push_str("INIT Init\nNEXT Next\n");
    for i in invariants {
        let _ = writeln!(o, "INVARIANT {i}");
    }
    o.push_str(extra);
    let _ = writeln!(
        o,
        "CHECK_DEADLOCK {}",
        if deadlock { "TRUE" } else { "FALSE" }
    );
    o
}

fn small_case(
    modules: &str,
    body: String,
    extra: &str,
    deadlock: bool,
    feature: &'static str,
) -> TextSpec {
    TextSpec {
        module: format!(
            "---- MODULE {MODULE} ----\nEXTENDS Integers, TLC{modules}\nVARIABLE x\n{body}\n====\n"
        ),
        cfg: cfg(&[], &[], extra, deadlock),
        features: BTreeSet::from([feature]),
    }
}

fn made_strings(rng: &mut Rng) -> TextSpec {
    let suffix = format!("\"{}\"", rng.range(1, 9999));
    let (operand, feature) = if rng.below(2) == 0 {
        (suffix.as_str(), "folded_names")
    } else {
        ("x", "dynamic_names")
    };
    small_case(
        ", Sequences",
        format!(
            r#"VARIABLES n, s
Init == n \in {{1, 2}} /\ x = {suffix} /\ s = {{}}
Off == n = 1 /\ n' = 3 /\ x' = "a" \o {operand} /\ s' = {{}}
On == n = 2 /\ n' = 4 /\ x' = "z" \o {operand} /\ s' = {{"z" \o {operand}, "a" \o {operand}}}
Take == n = 4 /\ n' = 5 /\ x' = (CHOOSE e \in s : TRUE) /\ UNCHANGED s
Next == Off \/ On \/ Take
Inv == n # 5 \/ x = "a" \o {suffix}"#
        ),
        "INVARIANT Inv\n",
        false,
        feature,
    )
}

fn bitwise(rng: &mut Rng) -> TextSpec {
    let mask = rng.range(2, 63);
    let (feature, next) = match rng.below(6) {
        0 => ("infix_error", "x & FALSE"),
        1 => ("shift_error", "shiftR(x, TRUE)"),
        2 => ("not_error", "Not(x = 0)"),
        _ => ("signed_bits", "(x | 1) ^^ Mask"),
    };
    small_case(
        ", Bitwise",
        format!(
            r"Mask == {mask}
Min == -2147483647 - 1
Init == x = 2 * Mask
Next == x' = {next}
Keep == (x & 1) = 0
Inv == /\ ((Min + x) ^^ 2147483647) = -x - 1
       /\ (x & 7) = x % 8 /\ ((-1) | x) = -1
       /\ Not(-x) = 0 /\ Not(x & 3) = <<0,0,1,0>>[(x % 4) + 1]
       /\ shiftR(x, 32) = x /\ shiftR(Min + x, -1) = 1
       /\ shiftR(Min + x, 33) = 1073741824 + (x \div 2)"
        ),
        "CONSTRAINT Keep\nINVARIANT Inv\n",
        false,
        feature,
    )
}

// use a modulus coprime to the 11 ordinary widths drawn from the same word
fn draw_boundary(rng: &mut Rng) -> bool {
    if matches!(rng.clone().below(13), 0 | 7) {
        rng.next_u64();
        true
    } else {
        false
    }
}

// exceed the compiled search's serial cutoff but fit five levels in 2^14 entries
fn wide_width(rng: &mut Rng) -> i64 {
    rng.range(3072, 3200)
}

// sustain several batches even when a compiled worker finishes the first one alone
fn layered_search(
    width: i64,
    modules: &str,
    body: &str,
    extra: &str,
    feature: &'static str,
) -> TextSpec {
    small_case(
        modules,
        format!(
            r"VARIABLE layer
Width == {width}
Move(i) == x' = 1 + ((x + i) % Width)
{body}
Init == layer = 0 /\ Start
Next == layer < 4 /\ layer' = layer + 1 /\ (\E i \in 1..16 : Step(i))"
        ),
        extra,
        false,
        feature,
    )
}

fn malformed_bag(rng: &mut Rng) -> TextSpec {
    layered_search(
        wide_width(rng),
        ", Bags",
        r"Start == x \in 1..Width
Step(i) == Move(i)
B == <<x, FALSE>>
Inv == ~IsABag(B) /\ BagToSet(B) = {1, 2}",
        "INVARIANT Inv\n",
        "malformed_bag_to_set",
    )
}

fn discarded_bag(rng: &mut Rng) -> TextSpec {
    let bound = rng.pick(&["x", "<<x>>", r#""s""#, r"{1}, j \in x"]);
    small_case(
        ", Sequences, Bags",
        format!(
            r"Init == x = 1
Next == x' = Head(<<1, BagToSet([i \in {bound} |-> 1])>>)"
        ),
        "",
        false,
        "non_set_bag_step",
    )
}

fn bag_queries(rng: &mut Rng) -> TextSpec {
    if draw_boundary(rng) {
        let (bound, domain) =
            *rng.pick(&[("0", "non_set"), ("Nat", "infinite"), ("1..3", "finite")]);
        let (use_bag, feature) = if rng.chance(1, 2) {
            ("BagToSet(B) = 1..3", "bag_to_set")
        } else {
            ("<<BagToSet(B), TRUE>>[2]", "discarded_bag_to_set")
        };
        let mut case = small_case(
            ", Bags",
            format!(
                r"Init == x = 1
B == [i \in {bound} |-> x]
Next == UNCHANGED x
Inv == {use_bag}"
            ),
            "INVARIANT Inv\n",
            false,
            feature,
        );
        case.features.insert(domain);
        return case;
    }
    let n = rng.range(2, 12);
    let (feature, next, check) = match rng.below(6) {
        0 => ("bad_total", "BagCardinality(<<N, x>>)", "~IsABag(<<N, x>>)"),
        1 => (
            "bad_count",
            "CopiesIn(2, <<x, FALSE>>)",
            "~IsABag(<<x, FALSE>>)",
        ),
        2 => ("non_function", "x + 1", "BagIn(1, x)"),
        3 => ("bad_member", "x + 1", "BagIn(x+1, <<1, FALSE>>)"),
        _ => (
            "bag_lookup",
            "CopiesIn(1, B)",
            r"BagIn(1, B) /\ CopiesIn(3, B) = 0",
        ),
    };
    small_case(
        ", Bags",
        format!(
            r"N == {n}
B == <<x + 1, N>>
Init == x = 0
Next == x < N /\ x' = {next}
Keep == IsABag(B) /\ BagCardinality(B) <= 2 * N
Inv == /\ {check}
       /\ ~IsABag(x) /\ ~IsABag(<<0, N>>) /\ IsABag(<<x>>) = (x > 0)
       /\ CopiesIn(1, <<x-1, FALSE>>) = x-1
       /\ BagIn(1, <<x-1, FALSE>>) = (x > 1)
       /\ BagCardinality(<<2147483647 - N, N>>) = 2147483647"
        ),
        "CONSTRAINT Keep\nINVARIANT Inv\n",
        false,
        feature,
    )
}

/// The same step reaches the largest signed integer or goes one past it
fn query_overflow(rng: &mut Rng) -> TextSpec {
    let n = rng.range(1, 63);
    let (module, feature, expr) = if rng.chance(1, 2) {
        (", Bags", "bag_boundary", "BagCardinality(<<room, x>>)")
    } else {
        (", Bitwise", "bitwise_boundary", "(room + x) & 1")
    };
    let overflow = rng.chance(1, 2);
    let start = n + i64::from(overflow);
    let mut spec = small_case(
        module,
        format!(
            r"room == 2147483647 - {n}
Init == x = {start}
Next == ({expr}) > 0 /\ UNCHANGED x"
        ),
        "",
        // otherwise TLC -continue reports a deadlock after the overflow instead of exit 255
        false,
        feature,
    );
    spec.features
        .insert(if overflow { "overflow" } else { "exact_fit" });
    spec
}

// unlike ENABLED in Init, overlapping choices also exercise compiled worker pools
fn wide_init(rng: &mut Rng) -> TextSpec {
    layered_search(
        wide_width(rng),
        "",
        r"Start == x \in 1..Width \/ x \in Width..(Width + 2)
Keep == x <= Width
Step(i) == Move(i)
Inv == x <= Width + 2",
        "CONSTRAINT Keep\nINVARIANT Inv\n",
        "wide_init",
    )
}

fn init_order(rng: &mut Rng) -> TextSpec {
    if draw_boundary(rng) {
        // more than one full worker window, without VIEW, symmetry or a time bound
        let n = rng.range(2048, 3072);
        let (feature, action) = *rng.pick(&[
            ("init_enabled", r"x' = x /\ L = 1"),
            ("init_prime", r"x' = x /\ L' = 1"),
            ("init_unchanged", r"UNCHANGED x /\ L' = 1"),
            ("init_composition", r"(x' = x) \cdot (x' = x /\ L' = 1)"),
            ("init_nested", r"x' = x /\ ENABLED (x' = x /\ L' = 1)"),
        ]);
        return small_case(
            "",
            format!(
                r#"L == TLCGet("level")
Init == x \in 1..{n} /\ ENABLED ({action})
Next == UNCHANGED x
Inv == x > 0"#
            ),
            "INVARIANT Inv\n",
            false,
            feature,
        );
    }
    let n = rng.range(2, 12);
    let (feature, init, check, config) = match rng.below(8) {
        0 => (
            "late_init",
            r"x \in 0..N \/ x = 1 \div 0",
            "x <= N",
            "INVARIANT Test",
        ),
        1 => (
            "eval_init",
            r"x \in 0..N \/ x = TLCEval(1 \div 0)",
            "x <= N",
            "INVARIANT Test",
        ),
        2 => (
            "pruned_invariant",
            r"x \in 0..N \/ x = 1 \div 0",
            r"TLCEval(1 \div (N-x)) >= 0",
            "INVARIANT Test",
        ),
        3 => (
            "pruned_property",
            r"x \in 0..N",
            r"1 \div (N-x) >= 0",
            "PROPERTY Test",
        ),
        4 => (
            "eval_invariant",
            r"x \in 0..N",
            r"TLCEval(1 \div (N-x)) >= 0",
            "INVARIANT Test",
        ),
        5 => (
            "pruned_before_late",
            r"x \in 0..N \/ x = 1 \div 0",
            "x < N",
            "INVARIANT Test",
        ),
        6 => (
            "eval_view_init",
            r"x \in 0..N",
            r"<<x, TLCEval(1 \div (N-1-x))>>",
            "VIEW Test",
        ),
        _ => (
            "eval_view_next",
            "x = 0",
            r"<<x, TLCEval(1 \div (N-1-x))>>",
            "VIEW Test",
        ),
    };
    small_case(
        "",
        format!(
            r"N == {n}
Init == {init}
Keep == x < N
Next == x' = x + 1
Test == {check}"
        ),
        &format!("CONSTRAINT Keep\n{config}\n"),
        false,
        feature,
    )
}

fn pruned_action(rng: &mut Rng) -> TextSpec {
    if rng.chance(1, 4) {
        let op = rng.pick(&[r"\cap", r"\"]);
        let prefix = rng.pick(&["", r"{1} \X ", r"{} \X "]);
        let keep = rng.pick(&["TRUE", "x = 0", r"y = {} /\ x = 0"]);
        return small_case(
            "",
            format!(
                r"VARIABLE y
Init == x = 0 /\ y = {{}}
Next == x = 0 /\ x' = 1 /\ y' = {prefix}((SUBSET {{0}}) {op} ({{0}} \X {{0}}))
Keep == {keep}
Inv == x = 0"
            ),
            rng.pick(&[
                "CONSTRAINT Keep\n",
                "CONSTRAINT Keep\nINVARIANT Inv\n",
                "ACTION_CONSTRAINT Keep\n",
            ]),
            false,
            "lazy_admission",
        );
    }
    let n = rng.range(1, 12);
    let (constraint, keep) = if rng.chance(1, 2) {
        ("CONSTRAINT", "x < N")
    } else {
        ("ACTION_CONSTRAINT", "x' < N")
    };
    let (feature, action) = rng.pick(&[
        ("pruned_assert", r#"Assert(x' < N, "pruned step")"#),
        ("pruned_module", r"1 \div (N-x') >= 0"),
        ("pruned_violation", "x' < N"),
    ]);
    small_case(
        "",
        format!(
            r"N == {n}
Init == x = 0
Next == x' = x + 1
Keep == {keep}
A == {action}
Prop == [][A]_x"
        ),
        &format!("{constraint} Keep\nPROPERTY Prop\n"),
        false,
        feature,
    )
}

/// Compare the fault of a callback with the same fault inside a filter it forces
fn filter_fault(rng: &mut Rng) -> TextSpec {
    let n = rng.range(1, 24);
    let (cause, predicate) = rng.pick(&[
        ("filter_assert", r#"Assert(i = x, "second element")"#),
        ("filter_module", r"1 \div (x+1-i) >= 0"),
    ]);
    // the JIT declines SortSeq and lazy products, so favor their comparable alternatives
    if rng.chance(1, 3) {
        let (feature, call) = if rng.chance(3, 4) {
            ("direct_select", "SelectSeq(<<x,x+1>>, Accept)")
        } else {
            (
                "direct_sort",
                "SortSeq(<<x+1,x>>, LAMBDA a,b : Accept(a+b-x))",
            )
        };
        let mut spec = small_case(
            ", Sequences",
            format!(
                r"Init == x = {n}
Accept(i) == {predicate}
Next == Len({call}) > 0 /\ UNCHANGED x"
            ),
            "",
            true,
            feature,
        );
        spec.features.insert(cause);
        return spec;
    }
    let (source, pairs) = if rng.chance(1, 4) {
        ("lazy_product", r"(x..(x+1)) \X {x}")
    } else {
        ("built_pairs", "{<<x,x>>, <<x+1,x>>}")
    };
    let (feature, force) = match rng.below(7) {
        // TLC builds both filters over a listed set before it tests membership of 1
        0 if rng.chance(1, 2) => {
            return small_case(
                "",
                format!(
                    r"Init == x = {n}
S == {{1, x + 5}}
Next == (1 \in {{p \in {{t \in S : t < 100}} : 1 \div (p - x - 5) < 9}}) /\ UNCHANGED x"
                ),
                "",
                true,
                "other_member_fault",
            );
        }
        0 => ("nested_filter", "Cardinality(Outer) > 0"),
        1 => ("filter_union", "Cardinality(UNION {Outer}) > 0"),
        2 => ("filter_cap", r"Cardinality(Outer \cap Pairs) > 0"),
        3 => ("filter_diff", r"Cardinality(Outer \ {<<x, x>>}) > 0"),
        4 => ("filter_select", "Len(SelectSeq(<<x,x+1>>, Test)) > 0"),
        5 => (
            "filter_sort",
            "Len(SortSeq(<<x+1,x>>, LAMBDA a,b : Test(a+b-x))) > 0",
        ),
        _ => ("filter_short_circuit", r"\E p \in Outer : p[1] = x"),
    };
    let mut spec = small_case(
        ", FiniteSets, Sequences",
        format!(
            r"Init == x = {n}
Pairs == {pairs}
Accept(i) == {predicate}
Inner == {{t \in Pairs : Accept(t[1])}}
Outer == {{p \in Inner : p[2] = x}}
Test(i) == <<i,x>> \in Outer
Next == ({force}) /\ UNCHANGED x"
        ),
        "",
        true,
        feature,
    );
    spec.features.extend([*cause, source]);
    spec
}

fn model_or_set(rng: &mut Rng) -> TextSpec {
    let top = rng.range(2, 4);
    let (a, b, c) = (rng.range(1, 3), rng.range(1, 4), rng.range(2, 5));
    let set = rng.pick(&[
        "IF x = 0 THEN None ELSE {x}",
        "IF x = 0 THEN None ELSE {x, x + 1}",
        "IF x = 0 THEN None ELSE 1..x",
        "IF x = 0 THEN None ELSE {x, None}",
        r"CASE x = 0 -> None [] x = 1 -> {1, 2} [] OTHER -> {3}",
    ]);
    let (made, value) = *rng.pick(&[
        ("mixed_cup", r"W \cup C"),
        ("mixed_cup_right", r"C \cup W"),
        ("mixed_cap", r"W \cap (C \cup {1})"),
        ("mixed_cap_right", r"(C \cup {1}) \cap W"),
        ("mixed_minus", r"W \ C"),
        ("mixed_minus_right", r"(C \cup {1}) \ W"),
        ("mixed_filter", r"{e \in W : e > 0}"),
        ("mixed_domain", r"DOMAIN [e \in (W \cup C) |-> 1]"),
        ("mixed_cap_both", r"(W \cup C) \cap (C \cup W)"),
        ("mixed_subset", "SUBSET W"),
        ("mixed_funcset", "[C -> W]"),
        ("mixed_flatten", "UNION {W, C}"),
        ("mixed_plain", "W"),
    ]);
    let (tested, test) = *rng.pick(&[
        ("mixed_eq", "V = T"),
        ("mixed_ne", "V # T"),
        ("mixed_in", "One \\in V"),
        ("mixed_among", r"V \in {T, {}, None}"),
        ("mixed_subseteq", r"V \subseteq T"),
        ("mixed_superset", r"T \subseteq V"),
    ]);
    // a set operator fails on the model value, which most cases leave to the guard
    let (guarded, guard) = match rng.chance(1, 8) {
        true => ("mixed_unguarded", "TRUE"),
        false => ("mixed_guarded", "x # 0"),
    };
    let (used, next, inv, deadlock) = *rng.pick(&[
        (
            "mixed_init",
            r"k < 2 /\ k' = k + 1 /\ x' \in 0..Top /\ UNCHANGED m",
            "TRUE",
            false,
        ),
        (
            "mixed_constraint",
            r"k < 3 /\ k' = k + 1 /\ x' \in 0..Top /\ UNCHANGED m",
            "TRUE",
            false,
        ),
        (
            "mixed_invariant",
            r"k < 3 /\ k' = k + 1 /\ x' \in 0..Top /\ UNCHANGED m",
            "Held => k # 2",
            false,
        ),
        (
            "mixed_deadlock",
            r"\/ k < 3 /\ k' = k + 1 /\ x' \in 0..Top /\ UNCHANGED m
        \/ k = 3 /\ (x = 0 \/ Held) /\ UNCHANGED <<x, k, m>>",
            "TRUE",
            true,
        ),
        (
            "mixed_update",
            r"k < 3 /\ k' = k + 1 /\ x' \in 0..Top /\ m' = IF Held THEN m + 1 ELSE m",
            "TRUE",
            false,
        ),
    ]);
    let init = match used {
        "mixed_init" => r" /\ Held",
        _ => "",
    };
    let constraint = match used {
        "mixed_constraint" => "CONSTRAINT Held\n",
        _ => "",
    };
    let mut spec = small_case(
        "",
        format!(
            r"CONSTANT None
VARIABLES k, m
Top == {top}
One == {a}
C == {{{c}}}
T == {{{b}, {c}}}
W == {set}
V == {value}
Held == {guard} /\ ({test})
Init == x \in 0..Top /\ k = 0 /\ m = 0{init}
Next == {next}
Inv == {inv}"
        ),
        &format!("CONSTANT None = None\nINVARIANT Inv\n{constraint}"),
        deadlock,
        made,
    );
    spec.features.extend([tested, guarded, used]);
    spec
}

fn except_domain(rng: &mut Rng) -> TextSpec {
    let top = rng.range(1, 4);
    let (a, b) = (rng.range(1, 3), rng.range(1, 4));
    let pairs = format!(r"({{{a}}} \X {{{b}}})");
    let (emptied, part) = match rng.below(4) {
        0 => ("empty_minus", format!(r"{pairs} \ {pairs}")),
        1 => ("empty_cap", format!(r"{pairs} \cap {{<<{b}, 9>>}}")),
        2 => ("empty_filter", format!(r"{{p \in {pairs} : p[1] > 9}}")),
        _ => ("no_empty_part", "{}".to_string()),
    };
    let (joined, domain) = *rng.pick(&[
        ("part_right", r"{A} \cup Part"),
        ("part_left", r"Part \cup {A}"),
        ("part_alone", "Part"),
    ]);
    let body = rng.pick(&["0", "x"]);
    let (held, holder, path, binds) = *rng.pick(&[
        ("held_plain", "F", "", ""),
        ("held_choice", "IF x = Top THEN F ELSE G", "", ""),
        (
            "held_case",
            "CASE x = Top -> F [] OTHER -> G",
            "",
            "",
        ),
        ("held_tuple", "<<F>>", "[1]", ""),
        ("held_chosen_part", "<<IF x = Top THEN F ELSE G>>", "[1]", ""),
        ("held_function", r"[k \in {1, 2} |-> F]", "[1]", ""),
        ("held_record", "[a |-> F]", ".a", ""),
        ("held_pair", "1 :> F", "[1]", ""),
        ("held_merge", "(2 :> G) @@ (1 :> F)", "[1]", ""),
        ("held_append", "Append(<<>>, F)", "[1]", ""),
        ("held_tail", "Tail(<<G, F>>)", "[1]", ""),
        ("held_member", "g", "", r"\A g \in {F} : "),
        ("held_part_member", "g", "[1]", r"\E g \in {<<F>>} : "),
        ("held_choose", r"CHOOSE g \in UNION {{F}} : TRUE", "", ""),
        ("held_let", "g", "[1]", "LET g == <<F>> IN "),
    ]);
    let key = match rng.below(5) {
        0 => a.to_string(),
        1 => (a + rng.range(1, 3)).to_string(),
        2 => format!("<<{a}, {b}>>"),
        3 => "x".to_string(),
        _ => "{1}".to_string(),
    };
    let (tested, test) = *rng.pick(&[
        ("read_key", r"[A] \in {0, 5, x}"),
        ("compared", " # <<99>>"),
    ]);
    let (used, next, inv) = *rng.pick(&[
        ("except_invariant", r"x < Top /\ x' = x + 1", r"x < Top \/ Test"),
        (
            "except_update",
            r"x < Top /\ x' = IF Test THEN x + 1 ELSE Top",
            "TRUE",
        ),
        ("except_guard", r"x < Top /\ Test /\ x' = x + 1", "TRUE"),
    ]);
    let mut spec = small_case(
        ", Sequences",
        format!(
            r"A == {a}
Top == {top}
Part == {part}
F == [s \in {domain} |-> {body}]
G == [s \in {{A}} |-> {body}]
Test == {binds}[{holder} EXCEPT !{path}[{key}] = 5]{path}{test}
Init == x = 0
Next == {next}
Inv == {inv}"
        ),
        "INVARIANT Inv\n",
        false,
        emptied,
    );
    spec.features.extend([joined, held, tested, used]);
    spec
}

fn finite_sets(rng: &mut Rng) -> TextSpec {
    let (top, k) = (rng.range(1, 4), rng.range(1, 9));
    let (over, operand) = *rng.pick(&[
        ("failing_test", r"{a \in SUBSET {x} : 1 \div 0 = 0}"),
        ("late_failing_test", r"{a \in SUBSET {x} : 1 \div (Top - x) >= 0}"),
        ("failing_cap", r"(SUBSET {x}) \cap ({x} \X {x})"),
        ("passing_test", r"{a \in SUBSET {x} : a = {}}"),
        ("no_members", r"{x} \ {x}"),
        ("infinite", "Nat"),
        ("interval", "1..x"),
        ("over_tuple", "<<K, x>>"),
        ("over_record", "[a |-> x]"),
        ("over_function", r"[i \in {5} |-> x]"),
        ("over_lazy_function", r"[i \in SUBSET {1} |-> x]"),
        ("over_number", "x"),
    ]);
    let (asked, set) = *rng.pick(&[
        ("function_domain", "[S -> {x}]"),
        ("function_range", "[{K} -> S]"),
        ("infinite_range", "[S -> Nat]"),
        ("infinite_domain", "[Nat -> S]"),
        ("product_left", r"S \X {x}"),
        ("product_right", r"{x} \X S"),
        ("record_field", "[a : {x}, b : S]"),
        ("subsets", "SUBSET S"),
        ("filtered", r"{i \in S : TRUE}"),
        ("twice_filtered", r"{j \in {i \in S : TRUE} : TRUE}"),
        ("joined", r"S \cup {K}"),
        ("removed", r"S \ {K}"),
        ("removed_from", r"Nat \ S"),
        ("flattened", "UNION {S, S}"),
        ("operand", "S"),
    ]);
    let (used, next, inv) = *rng.pick(&[
        (
            "finite_invariant",
            r"x < Top /\ x' = x + 1",
            r"x < Top \/ Finite",
        ),
        (
            "infinite_invariant",
            r"x < Top /\ x' = x + 1",
            r"x < Top \/ ~Finite",
        ),
        (
            "finite_update",
            r"x < Top /\ x' = IF Finite THEN x + 1 ELSE Top",
            "TRUE",
        ),
    ]);
    let mut spec = small_case(
        ", FiniteSets",
        format!(
            r"K == {k}
Top == {top}
S == {operand}
Finite == IsFiniteSet({set})
Init == x = 0
Next == {next}
Inv == {inv}"
        ),
        "INVARIANT Inv\n",
        false,
        over,
    );
    spec.features.extend([asked, used]);
    spec
}

fn continued_deadlock(rng: &mut Rng) -> TextSpec {
    if rng.clone().below(8) == 2 {
        // the only route to the deadlock starts at a state the invariant excludes
        rng.next_u64();
        let step = rng.range(2, 32);
        let inv = rng.pick(&["x # 2", "x < 2"]);
        return small_case(
            "",
            format!(
                r"Init == x = 0
Next == \/ x < 2 /\ x' = x + 1
        \/ x = 2 /\ x' = x + {step}
Inv == {inv}"
            ),
            "INVARIANT Inv\n",
            true,
            "expand_violation",
        );
    }
    let end = rng.range(2, 12);
    let bad = rng.range(1, end);
    small_case(
        "",
        format!(
            "Init == x = 0\nNext == x < {end} /\\ x' = x + 1\nInv == x # {bad}\nBound == x \\in 0..{end}"
        ),
        "INVARIANT Bound\nINVARIANT Inv\n",
        true,
        "continued_deadlock",
    )
}

fn community_io(rng: &mut Rng) -> TextSpec {
    let n = rng.range(1, 999);
    let (module, effect, feature) = match rng.below(15) {
        14 => (
            "CSV",
            format!(r#"CSVWrite("%1$s", <<{{{n}, "a"}}>>, "effects.csv")"#),
            "csv_comparison",
        ),
        13 => (
            "CSV",
            format!(
                r#"[a |-> 0] = [a |-> 0] /\ CSVWriteRecord([k |-> ([z |-> {n}, a |-> 2] :> 0)], ",", FALSE, "effects.csv")"#
            ),
            "csv_record_key",
        ),
        12 => (
            "IOUtils",
            format!(r#"IOEnvExec([K |-> {{{n}, "a"}}], <<"touch", "ran">>).exitValue = 0"#),
            "environment_comparison",
        ),
        11 => {
            return small_case(
                ", IOUtils, Json",
                format!(
                    r#"ASSUME IOExec(<<"sh", "-c", "ln -s target.json link.json">>).exitValue = 0
Init == x = 0
Next == UNCHANGED x
Post == TLCGet("distinct") = 1 /\ JsonSerialize("target.json", <<{n}>>) /\ JsonDeserialize("link.json") = <<{n}>>"#
                ),
                "POSTCONDITION Post\n",
                false,
                "dangling_link",
            );
        }
        10 => {
            return small_case(
                ", IOUtils, Json",
                format!(
                    r#"ASSUME IOExec(<<"sh", "-c", "echo '[0]' > state.json && ln -f state.json link.json">>).exitValue = 0
Init == x = 0
Next == UNCHANGED x
Post == TLCGet("distinct") = 1 /\ JsonSerialize("state.json", <<{n}>>) /\ JsonDeserialize("link.json") = <<{n}>>"#
                ),
                "POSTCONDITION Post\n",
                false,
                "hard_link",
            );
        }
        9 => {
            return small_case(
                ", IOUtils, Json",
                format!(
                    r#"ASSUME IOExec(<<"sh", "-c", "touch state.json && chmod 200 state.json">>).exitValue = 0
Init == x = 0
Next == UNCHANGED x
Post == TLCGet("distinct") = 1 /\ JsonSerialize("state.json", <<{n}>>) /\ JsonDeserialize("state.json") = <<{n}>>"#
                ),
                "POSTCONDITION Post\n",
                false,
                "write_only",
            );
        }
        8 => {
            return small_case(
                ", CSV, Json",
                format!(
                    r#"Init == x = 0
Next == UNCHANGED x
Post == TLCGet("distinct") = 1 /\ JsonSerialize("sub/a.json", <<{n}>>) /\ CSVRecords("sub") = 0"#
                ),
                "POSTCONDITION Post\n",
                false,
                "pending_directory",
            );
        }
        7 => {
            // the decoder normalizes the domain, EXCEPT keeps it, and @@ builds a new one; a
            // lookup walks insertion order below 32 keys and searches TLC's order above, and a
            // set's sort starts from the order it holds its members in
            let value = rng.range(1, 23);
            if rng.chance(1, 8) {
                let tuples = rng.range(7, 8);
                let start = if tuples == 8 { 8 } else { 0 };
                let mut bytes = format!("217,128,232,152,{}", 24 + tuples);
                for j in (start..24).chain(0..start) {
                    let _ = write!(bytes, ",130,162,97,97,{j},97,98,0,0");
                }
                for j in 1..=tuples {
                    let _ = write!(bytes, ",130,129,{j},{j}");
                }
                return small_case(
                    ", CBOR",
                    format!(
                        r"Init == x \in {{0,1}}
Next == UNCHANGED x
Inv == x # 0 \/ FromCBOR(<<{bytes}>>)[<<x+1>>] = 1"
                    ),
                    "INVARIANT Inv\n",
                    false,
                    "cbor_lookup",
                );
            }
            let comparison = match rng.range(0, 19) {
                0 => format!(r"FromCBOR(<<217,1,2,130>> \o F(0) \o F({value})) = {{}}"),
                1 => format!("FromCBOR(F({value}))[<<1>>] = {value}"),
                2 => "([FromCBOR(F(0)) EXCEPT ![<<1>>] = x] @@ <<>>) = <<>>".into(),
                3 => "(([a |-> 1, b |-> 2] :> x @@ <<1>> :> 0) @@ <<>>) # <<>>".into(),
                4 => "([a |-> 1, b |-> 2] :> 0 @@ <<1>> :> 0)[<<x+1>>] = 1".into(),
                5 => "(IF x=0 THEN FromCBOR(F(0)) ELSE ([a |-> 1, b |-> 2] :> 0 @@ <<1>> :> 0))[<<1>>] = 1".into(),
                6 => format!(
                    r"[k \in {{<<j>> : j \in 1..11}} \cup {{(5 :> j @@ 6 :> 0) : j \in 1..11}} \cup {{<<j, 0, 0>> : j \in 1..11}} |-> 0][<<{value}, 0, 0>>] = x"
                ),
                7 => "(IF x = 0 THEN <<[a |-> 1, b |-> 2] :> 0 @@ <<1>> :> 0>> ELSE <<FromCBOR(F(0))>>)[1][<<1>>] = 1".into(),
                8 => "{[a |-> x], <<x, 0>>} # {}".into(),
                9 => "{<<x, 0>>, [a |-> x]} # {}".into(),
                // equal functions TLC holds apart, one per branch of a set
                10 => r"(CHOOSE f \in (IF x = 0 THEN {FromCBOR(F(0))} ELSE {[a |-> 1, b |-> 2] :> 0 @@ <<1>> :> 0}) : TRUE)[<<1>>] = 1".into(),
                11 => r"(CHOOSE f \in (IF x = 0 THEN {[a |-> 1, b |-> 2] :> 0 @@ <<1>> :> 0} ELSE {FromCBOR(F(0))}) : TRUE)[<<1>>] = 1".into(),
                // a function a runtime value may be keeps the order it was built in
                13 => r"(CHOOSE f \in {(<<>> :> x @@ [a |-> 1, b |-> 2] :> x) @@ (<<1>> :> x)} : TRUE)[<<1>>] = x".into(),
                // an IF between equal functions TLC holds apart keeps each arm's
                14 => r"Append(<<0>>, IF x = 0 THEN (<<>> :> x @@ [a |-> 1, b |-> 2] :> x) @@ (<<1>> :> x) ELSE FromCBOR(<<217,128,232,131,130,128,0,130,162,97,97,1,97,98,2,0,130,129,1,0>>))[2][<<1>>] = 0".into(),
                // a listed set inside another compares as TLC sorts it
                15 => r#"Cardinality({1..1, {1, "a"}}) = 2"#.into(),
                16 => r#"IsInjective(<<{1, "a"}, {1}>>)"#.into(),
                // set equality compares the members it pairs up, even one with itself, and
                // only when the sizes agree
                17 => r#"{{x, "a"}} = {{x, "a"}}"#.into(),
                18 => r#"LET s == {{x, "a"}} IN s # {}"#.into(),
                _ => r"[k \in {[a |-> 1, b |-> 2], <<1>>} |-> x] = <<>>".into(),
            };
            return small_case(
                ", CBOR, Sequences, FiniteSets, Functions",
                format!(
                    r"Init == x = 0
Next == UNCHANGED x
F(i) == <<217,128,232,130,130,162,97,97,1,97,98,2,0,130,129,1,i>>
Inv == x # 0 \/ {comparison}"
                ),
                "INVARIANT Inv\n",
                false,
                "cbor_domain",
            );
        }
        6 => {
            // vary the first incomparable pair across the TimSort boundary
            let len = rng.range(31, 33);
            let mut bytes = (0..len)
                .map(|i| if i < 24 { i } else { i + 8 })
                .collect::<Vec<_>>();
            bytes[rng.range(1, len - 1) as usize] = 245;
            let items = bytes
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(",");
            return small_case(
                ", CBOR",
                format!(
                    "Init == x = 0\nNext == UNCHANGED x\nInv == FromCBOR(<<217,1,2,152,{len},{items}>>) = {{}}"
                ),
                "INVARIANT Inv\n",
                false,
                "cbor_mixed_set",
            );
        }
        0 => (
            "Json",
            format!(
                r#"JsonSerialize("effects.json", <<{n}>>) /\ JsonDeserialize("effects.json") = <<{n}>>"#
            ),
            "json",
        ),
        1 => (
            "CSV",
            format!(r#"CSVWrite("%s", <<{n}>>, "effects.csv")"#),
            "csv",
        ),
        2 => (
            "CSV",
            format!(r#"CSVWriteRecord([a |-> {n}], ",", TRUE, "effects.csv")"#),
            "csv_record",
        ),
        3 => (
            "CBOR",
            format!(
                r#"CBORSerialize("effects.cbor", {n}) /\ CBORDeserialize("effects.cbor") = {n}"#
            ),
            "cbor",
        ),
        4 => (
            "IOUtils",
            format!(r#"IOExec(<<"printf", "{n}">>).stdout = "{n}""#),
            "io_exec",
        ),
        _ => (
            "IOUtils",
            format!(
                r#"Serialize("{n}", "effects.txt", [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"WRITE", "CREATE">>]).exitValue = 0"#
            ),
            "io_utils",
        ),
    };
    small_case(
        &format!(", {module}"),
        format!("ASSUME {effect}\nInit == x = 0\nNext == UNCHANGED x"),
        "",
        false,
        feature,
    )
}

fn statement_cache(rng: &mut Rng) -> TextSpec {
    let n = rng.range(1, 999);
    let (statement, feature) = if rng.below(2) == 0 {
        ("ASSUME W /\\ W", "memoized_write")
    } else {
        (
            r#"ASSUME CSVWrite("%s", <<"assume">>, "effects.csv") /\ W"#,
            "startup_order",
        )
    };
    small_case(
        ", CSV",
        format!(
            r#"W == CSVWrite("%s", <<{n}>>, "effects.csv")
{statement}
Init == W /\ x = 0
Next == W /\ UNCHANGED x"#
        ),
        "",
        false,
        feature,
    )
}

fn mixed_failures(rng: &mut Rng) -> TextSpec {
    if rng.below(8) == 0 {
        let (modules, body) = match rng.below(13) {
            0 => (
                ", FiniteSets",
                r"Init == x = {[a : {1}, b : {2}]}
Next == x' = x \cup {{[a |-> 1, b |-> 2]}}
Inv == Cardinality(x) = 1",
            ),
            1 => (
                ", Bags",
                r#"Init == x = ToString(("0" :> 1) (+) ("0" :> 2))
Next == x' = x
Inv == x = "(\"0\" :> 3)""#,
            ),
            2 => (
                ", Sequences, SequencesExt",
                r"Init == x = Len(ToString(10 + 10)) - 2
Next == x' = Len(SetToSeq([a : {ToString(50 + 50), ToString(10 + 10)}])[1].a)
Inv == x \in {0, 2}",
            ),
            3 => (
                "",
                r"Init == x = 0
Next == UNCHANGED x
Inv == [UNION {1..0} -> Int] = {<<>>} /\ 1 \in UNION ({Int} \cup SUBSET {1})",
            ),
            4 => (
                ", Sequences",
                r"Init == x = 0
Next == x' = SubSeq(<<Seq({1, TRUE})>>, 2, 2)
Inv == TRUE",
            ),
            5 => (
                ", Sequences, FiniteSets",
                r"Init == x = 0
Next == x' = 1 \/ x' = Cardinality(UNION {Seq({})})
Inv == TRUE",
            ),
            6 => (
                ", FiniteSets",
                r"Init == x \in 1..3
Next == UNCHANGED x
Inv == x = 1 \/ Cardinality((1..65536) \X (1..65536)) = -1",
            ),
            7 => (
                ", Bags",
                r"ASSUME PrintT((1 :> 2) (-) (2 :> 3))
Init == x = BagCardinality((1 :> 2) (-) (1 :> 1))
Next == UNCHANGED x
Inv == x = 1",
            ),
            8 => (
                "",
                r#"Init == x \in [f : 0..64]
Next == UNCHANGED x
Inv == ToString(x) # """#,
            ),
            9 => (
                ", FiniteSets",
                r#"ASSUME IsFiniteSet(Print(1, {1, "a"}))
Init == x = 0
Next == UNCHANGED x
Inv == TRUE"#,
            ),
            10 => (
                "",
                r#"Init == x = 0
Next == PrintT(<<{x, "a"}>>) /\ UNCHANGED x
Inv == TRUE"#,
            ),
            11 => (
                ", FiniteSets, Functions",
                r"VARIABLE y
F == {g \in [{1} -> {(20 :> x @@ 30 :> 1 @@ 10 :> TRUE)}] : TRUE}
Init == x = 1 /\ y = 0
Next == /\ \E g \in F : Cardinality({g[1], (10 :> FALSE @@ 20 :> 1 @@ 30 :> 1)}) = 2
        /\ \E h \in F : ~IsInjective(h[1])
        /\ UNCHANGED <<x, y>>
Inv == TRUE",
            ),
            _ => (
                "",
                r#"C == << (<<2>> :> 1) @@ (<<1>> :> 2), {1, "a"} >>
Init == x = ToString(C[1])
Next == x' = x
Inv == x = "(<<2>> :> 1 @@ <<1>> :> 2)""#,
            ),
        };
        return small_case(
            modules,
            body.into(),
            "INVARIANT Inv\n",
            false,
            "value_order",
        );
    }
    if rng.below(6) == 0 {
        let (constants, test, assignments) = match rng.below(5) {
            0 => ("", r#"LET S == {1, "a"} IN Cardinality(S) = 2"#, ""),
            1 => ("", r#"Cardinality({2, 1, "a"}) = 3"#, ""),
            2 => ("", "Cardinality({Nat, STRING}) = 2", ""),
            3 => (
                "CONSTANTS m1, m2",
                r"m2 \in {UNION {Nat}, m1, m2}",
                "CONSTANTS m1 = m1 m2 = m2\n",
            ),
            _ => (
                "CONSTANTS m1, m2",
                r"m2 \in {SUBSET Nat, m1, m2}",
                "CONSTANTS m1 = m1 m2 = m2\n",
            ),
        };
        return small_case(
            ", FiniteSets",
            format!("{constants}\nInit == x = 0\nNext == x' = x\nInv == {test}"),
            &format!("{assignments}INVARIANT Inv\n"),
            false,
            "mixed_set_comparisons",
        );
    }
    if rng.below(5) == 0 {
        let bad = rng.range(1, 4);
        return small_case(
            "",
            format!(
                r#"Init == x = 0
Next == PrintT(x) /\ Assert(x # {bad}, "stop") /\ x' = x + 1"#
            ),
            "",
            rng.below(2) == 0,
            "expansion_replay",
        );
    }
    let end = rng.range(2, 10);
    let bad = rng.range(1, end);
    let (later, extra, feature) = match rng.below(4) {
        0 => (
            r#"x < 1 \/ 1 \div (x - x) = 0"#,
            "INVARIANT Later\n",
            "evaluation",
        ),
        1 => (
            r#"x < 1 \/ x + 2147483647 > 0"#,
            "INVARIANT Later\n",
            "overflow",
        ),
        2 => ("[][x' < 2]_x", "PROPERTY Later\n", "action_property"),
        _ => (
            "TLCGet(\"distinct\") = 0",
            "_POSSIBLE Seen\nPOSTCONDITION Later\n",
            "postcondition",
        ),
    };
    small_case(
        "",
        format!(
            "Init == x = 0\nNext == x < {end} /\\ x' = x + 1\nBound == x \\in 0..{end}\nInv == x # {bad}\nSeen == x = {end}\nLater == {later}"
        ),
        &format!("INVARIANT Bound\nINVARIANT Inv\n{extra}"),
        true,
        feature,
    )
}

fn simulation_order(rng: &mut Rng) -> TextSpec {
    let n = rng.range(1, 99);
    let m = n + 1;
    let (next, extra, feature) = match rng.below(7) {
        0 => (
            format!("x' \\in {n}..{m}"),
            "INVARIANT First\nINVARIANT Second\n",
            "successor_order",
        ),
        1 => (
            format!("x' = RandomElement({{{n}, {m}}})"),
            "INVARIANT Second\n",
            "random_element",
        ),
        2 => (
            format!("x = 0 /\\ x' = {n}"),
            "PROPERTY Live\n",
            "live_deadlock",
        ),
        3 => (format!("x = 0 /\\ x' = {n}"), "", "walk_deadlock"),
        4 => (format!("x' = (x + 1) % {m}"), "", "bounded_walk"),
        _ => (
            format!("x' = IF x = 0 THEN {n} ELSE {m}"),
            "INVARIANT First\n",
            "ordered_trace",
        ),
    };
    small_case(
        "",
        format!(
            "Init == x = 0\nNext == {next}\nFirst == x # {m}\nSecond == x # {n}\nLive == <> (x = {m})"
        ),
        extra,
        true,
        feature,
    )
}

/// The key class of an `override` case's function
#[derive(Clone, Copy, PartialEq, Eq)]
enum KeyClass {
    Int,
    Str,
    /// An integer and a string key in one domain, which TLC cannot compare and so fails on
    Mixed,
}

fn override_spec(rng: &mut Rng) -> TextSpec {
    if draw_boundary(rng) {
        let (feature, key, update, expected) = *rng.pick(&[
            (
                "alternating_update",
                r#""b""#,
                r#"[v EXCEPT !["a"]["b"] = @ + 1]"#,
                "x",
            ),
            (
                "missing_outer",
                r#""b""#,
                r#"[v EXCEPT !["absent"][0] = 1]"#,
                "0",
            ),
            ("model_key", "m", r#"[v EXCEPT !["a"][m] = @ + 1]"#, "x"),
        ]);
        let body = format!(
            r#"CONSTANT m
VARIABLES x, v
Init == x = 0 /\ v = [a |-> ({key} :> 0)]
Next == x < 3 /\ x' = x + 1
        /\ v' = IF x % 2 = 0 THEN ("a" :> ({update}).a)
                ELSE [a |-> ({update})["a"]]
Inv == DOMAIN v = {{"a"}} /\ v.a[{key}] = {expected}
"#
        );
        return TextSpec {
            module: wrap("", &body),
            cfg: cfg(&["m = m".into()], &["Inv".into()], "", false),
            features: BTreeSet::from(["override", feature]),
        };
    }
    if rng.chance(1, 12) {
        let (feature, init_n, inv) = match rng.below(6) {
            0 => (
                "compound_domain",
                "n = 0",
                r#"~((<<1>> :> n) = (<<"a">> :> 1))"#,
            ),
            1 => ("override_membership", "n = 0", r"~(f \in {1 :> n})"),
            2 => ("override_print", "n = 0", "PrintT(f)"),
            3 => ("override_self", "n = 0", "f = f"),
            4 => (
                "override_copy",
                "n = 0",
                r#"LET p == "a1" :> 1 @@ "z1" :> 2 IN PrintT(p) /\ ToString(p) = "[a1 |-> 1, z1 |-> 2]""#,
            ),
            _ => (
                "override_branch_order",
                "n \\in {0, 1}",
                r"LET g == ([a |-> 1] :> 1) @@ (<<>> :> 2) IN IF n = 0 THEN DOMAIN g /= {} ELSE g[[i \in 1..0 |-> 0]] = 2",
            ),
        };
        let body = format!(
            "VARIABLE n\nPrior == [z1 |-> 0, a1 |-> 0]\nf == ([a |-> 1] :> n) @@ (<<1, 2>> :> 1)\nInit == {init_n}\nNext == n' = n\nInv == {inv}\n"
        );
        return TextSpec {
            module: wrap("", &body),
            cfg: cfg(&[], &["Inv".into()], "", false),
            features: BTreeSet::from(["override", feature]),
        };
    }
    override_function(rng, OverrideCase::Extended)
}

enum OverrideCase {
    FunctionOnly,
    Extended,
}

fn override_function(rng: &mut Rng, case: OverrideCase) -> TextSpec {
    let mut features = BTreeSet::from(["override"]);
    let class = match case {
        OverrideCase::FunctionOnly => {
            features.insert("function_only");
            *rng.pick(&[KeyClass::Int, KeyClass::Str])
        }
        OverrideCase::Extended => match rng.below(16) {
            0 => KeyClass::Mixed,
            1..=7 => KeyClass::Str,
            _ => KeyClass::Int,
        },
    };
    let keys: Vec<String> = match class {
        KeyClass::Int => (1..=rng.range(2, 3)).map(|k| k.to_string()).collect(),
        KeyClass::Str => sample_between(rng, &["\"a\"", "\"b\"", "\"c\""], 2, 3)
            .into_iter()
            .map(|s| s.to_string())
            .collect(),
        KeyClass::Mixed => vec!["1".into(), "\"a\"".into()],
    };
    features.insert(match class {
        KeyClass::Int => "int_keys",
        KeyClass::Str => "string_keys",
        KeyClass::Mixed => "mixed_keys",
    });
    let v = rng.range(1, 2);
    let (k0, k1) = (&keys[0], &keys[1]);
    let init = match rng.below(3) {
        0 => format!("({k0} :> 0)"),
        1 => format!("[k \\in {{{k0}, {k1}}} |-> 0]"),
        _ => format!("({k0} :> 0) @@ ({k1} :> 1)"),
    };
    let step = |rng: &mut Rng| match rng.below(3) {
        0 => "/\\ UNCHANGED n".to_string(),
        d => format!("/\\ n' = (n + {d}) % 3"),
    };
    let pool: Vec<(&str, String)> = vec![
        (
            "override_left",
            "\\E k \\in Keys, x \\in Vals : f' = (k :> x) @@ f".into(),
        ),
        (
            "override_right",
            "\\E k \\in Keys, x \\in Vals : f' = f @@ (k :> x)".into(),
        ),
        (
            "domain_drop",
            "\\E k \\in DOMAIN f : /\\ Cardinality(DOMAIN f) > 1\n                         /\\ f' = [j \\in DOMAIN f \\ {k} |-> f[j]]".into(),
        ),
        (
            "except",
            format!("\\E k \\in DOMAIN f : f' = [f EXCEPT ![k] = (@ + 1) % {}]", v + 1),
        ),
        (
            "override_swap",
            "\\E a, b \\in DOMAIN f : f' = (a :> f[b]) @@ (b :> f[a]) @@ f".into(),
        ),
        (
            "override_merge",
            format!("f' = f @@ (({k1} :> {v}) @@ ({k0} :> 0))"),
        ),
    ];
    let n_actions = rng.range(2, 4) as usize;
    let mut body = String::new();
    let _ = writeln!(body, "VARIABLES f, n");
    let _ = writeln!(body, "vars == <<f, n>>");
    let _ = writeln!(body, "Keys == {{{}}}", keys.join(", "));
    let _ = writeln!(body, "Vals == 0..{v}");
    let _ = writeln!(body, "Init == /\\ f = {init}\n        /\\ n = 0");
    let mut names = Vec::new();
    for (i, (feature, text)) in sample(rng, &pool, n_actions).into_iter().enumerate() {
        features.insert(feature);
        let name = format!("A{}", i + 1);
        let _ = writeln!(
            body,
            "{name} == /\\ {text}\n{}{}",
            " ".repeat(name.len() + 4),
            step(rng)
        );
        names.push(name);
    }
    if class == KeyClass::Int
        && !features.contains("domain_drop")
        && features.contains("override_merge")
    {
        features.insert("domain_gap");
        let _ = writeln!(
            body,
            "Gap == /\\ f' = [k \\in DOMAIN f \\ {{1}} |-> f[k]] /\\ UNCHANGED n"
        );
        names.push("Gap".into());
    }
    let _ = writeln!(body, "Next == {}", names.join(" \\/ "));
    let _ = writeln!(
        body,
        "TypeOK == /\\ DOMAIN f \\subseteq Keys\n          /\\ \\A k \\in DOMAIN f : f[k] \\in Vals\n          /\\ n \\in 0..2"
    );
    // invariants that hold and ones that may fail, each comparing differently built functions
    let mut invs: Vec<(&str, String)> = vec![
        (
            "override_commutes",
            "\\A k \\in Keys, x \\in Vals : ((k :> x) @@ f = f @@ (k :> x)) = (k \\notin DOMAIN f \\/ f[k] = x)".into(),
        ),
        (
            "domain_card",
            format!("Cardinality(DOMAIN f) <= {}", rng.range(1, keys.len() as i64)),
        ),
        ("empty_override", "f @@ <<>> = f /\\ <<>> @@ f = f".into()),
        (
            "value_sum",
            format!("\\A k \\in DOMAIN f : f[k] + n < {}", rng.range(2, 4)),
        ),
    ];
    match class {
        KeyClass::Int => {
            invs.push((
                "tuple_eq",
                "(DOMAIN f = 1..2) => (f = <<f[1], f[2]>>)".into(),
            ));
            invs.push((
                "tuple_ne",
                format!("f # <<{}, {}>>", rng.range(0, v), rng.range(0, v)),
            ));
        }
        KeyClass::Str => {
            let (a, b) = (k0.trim_matches('"'), k1.trim_matches('"'));
            invs.push((
                "record_eq",
                format!("(DOMAIN f = {{{k0}, {k1}}}) => (f = [{a} |-> f[{k0}], {b} |-> f[{k1}]])"),
            ));
            invs.push((
                "record_ne",
                format!(
                    "f # [{a} |-> {}, {b} |-> {}]",
                    rng.range(0, v),
                    rng.range(0, v)
                ),
            ));
        }
        KeyClass::Mixed => {
            invs.push(("mixed_eq", format!("f # ({k1} :> 0)")));
        }
    }
    let mut cfg_invs = vec!["TypeOK".to_string()];
    if class == KeyClass::Int
        && keys.len() == 2
        && !features.contains("domain_drop")
        && !features.contains("domain_gap")
    {
        features.insert("sequence_domain");
        let _ = writeln!(body, "Length == Len(f) = Cardinality(DOMAIN f)");
        cfg_invs.push("Length".into());
    }
    let extra_check = match rng.below(16) {
        _ if matches!(case, OverrideCase::FunctionOnly) => None,
        0 => Some((
            "nested_bags",
            "---- MODULE Bags ----\nIsABag(B) == FALSE\n====\nINSTANCE Bags",
            "~IsABag(<<1>>)",
        )),
        1 => Some(("bare_bags", "INSTANCE Bags", "~IsABag(1)")),
        2 => Some((
            "bag_lookup",
            "INSTANCE Bags",
            "BagIn(1, <<n>>) = (n > 0) /\\ CopiesIn(1, <<n>>) = n",
        )),
        3 => Some((
            "bag_total",
            "INSTANCE Bags",
            "BagCardinality(<<n + 1>> (+) <<1>>) = n + 2",
        )),
        // isolate the exception in Next so a random invariant cannot mask it
        op @ (4 | 5) => {
            let (feature, expr) = if op == 4 {
                (
                    "bag_sum_overflow",
                    "DOMAIN (<<2147483647 - n>> (+) <<1>>) = {1}",
                )
            } else {
                (
                    "bag_total_overflow",
                    "BagCardinality(<<2147483647 - n, 1>>) = 0",
                )
            };
            let mut features = BTreeSet::from([feature]);
            let condition = if rng.chance(1, 2) {
                features.insert("wrapped_bag_overflow");
                format!(r"DOMAIN [k \in {{1}} |-> {expr}] = {{1}}")
            } else {
                expr.into()
            };
            let body = format!(
                "INSTANCE Bags\nVARIABLES n\nInit == n = 0\nNext == n' = n /\\ {condition}\n"
            );
            return TextSpec {
                module: wrap("", &body),
                cfg: cfg(&[], &[], "", false),
                features,
            };
        }
        6 => Some((
            "bag_subsets",
            "INSTANCE Bags",
            r#"Cardinality(SubBag([a \in {"S"} |-> n + 1])) = n + 2"#,
        )),
        7 => Some(("evaluated_assert", "", r#"TLCEval(Assert(n < 2, "limit"))"#)),
        8 => Some((
            "recursive_assert",
            r#"F[i \in BOOLEAN] == IF i THEN Assert(n < 2, "limit") ELSE F[~i]"#,
            r#"F = [i \in BOOLEAN |-> TRUE]"#,
        )),
        9 => Some((
            "rebound_bag",
            "INSTANCE Bags\nPickBag(b) == LET v == b IN CHOOSE m \\in {v} : TRUE",
            "BagCardinality(PickBag(SetToBag({1})) (+) SetToBag({2})) = 2",
        )),
        10 => Some((
            "bag_union_copy",
            "INSTANCE Bags",
            "BagUnion({(1 :> FALSE), (2 :> 1)}) = <<FALSE, 1>>",
        )),
        11 => Some((
            "bag_image_copy",
            "INSTANCE Bags\nIdentity(k) == k",
            "BagOfAll(Identity, (1 :> FALSE)) = <<FALSE>>",
        )),
        op @ 12..=15 if class == KeyClass::Int => {
            let (feature, expr) = match op {
                12 if keys.len() == 3 && v == 1 => (
                    "singleton_membership",
                    r"IF {0} \in (IF n = 0 THEN {{n, TRUE}} ELSE {{1}}) THEN 1 ELSE 0",
                ),
                13 if keys.len() == 3 && v == 1 => (
                    "selected_bag_overflow",
                    "BagCardinality(IF n = 0 THEN <<2147483647, 1, UNION {Nat}>> ELSE <<1>>)",
                ),
                14 if keys.len() == 3 && v == 1 => {
                    ("permutation_sort", "IsFiniteSet(Permutations({n, TRUE}))")
                }
                15 if keys.len() == 3 && v == 1 => {
                    ("subseq_diagnostic", "SubSeq(<<UNION {Nat}>>, 2, 2)")
                }
                12 if keys.len() == 3 && v == 2 => (
                    "guarded_membership",
                    r"IF {1} \in (IF n = 0 THEN {{1}, {n, TRUE}} ELSE {{1}}) THEN 1 ELSE 0",
                ),
                13 if keys.len() == 3 && v == 2 => {
                    ("bad_bag_count", "CopiesIn(1, <<FALSE, UNION {Nat}>>)")
                }
                14 if keys.len() == 3 && v == 2 => match rng.below(8) {
                    0 => ("unsorted_argument", "Len({n, TRUE})"),
                    1 => ("copied_set_count", "BagOfAll(MapKey, <<{n, TRUE}>>)"),
                    2 => (
                        "filtered_union_argument",
                        r"Len(UNION {y \in (SUBSET {1}) \cup {{TRUE, FALSE}} : y = {1} \/ n = 1})",
                    ),
                    3 => (
                        "permutation_subset",
                        "IsFiniteSet(Permutations(SUBSET {1, TRUE}))",
                    ),
                    4 => ("cup_diagnostic", r"Len((SUBSET {1}) \cup {TRUE})"),
                    5 => ("union_sort", r"Len(UNION ((SUBSET {1}) \cup {{TRUE}}))"),
                    6 => ("function_diagnostic", r"Len([k \in UNION {Nat} |-> k])"),
                    _ => ("filter_diagnostic", r"Len({k \in UNION {Nat} : k = n})"),
                },
                15 if keys.len() == 3 && v == 2 => (
                    "selected_bag_diagnostic",
                    "BagCardinality(IF n = 0 THEN UNION {Nat} ELSE (1 :> 1))",
                ),
                12 if v == 1 => (
                    "bag_subset_missing",
                    r"IF (1 :> 0) \sqsubseteq EmptyBag THEN 1 ELSE 0",
                ),
                12 => ("bag_union_cast", "BagUnion({(1 :> FALSE), (1 :> TRUE)})"),
                13 if v == 1 => (
                    "bag_image_order",
                    "BagOfAll(MapKey, BagOfAll(Neg, <<2147483647, 1, FALSE>>))",
                ),
                13 => ("bag_image_cast", "BagOfAll(MapKey, <<FALSE, 1>>)"),
                14 if v == 1 => (
                    "nested_cardinality",
                    "Cardinality(IF n = 0 THEN {{n}, {TRUE}} ELSE {{1}})",
                ),
                14 => (
                    "selected_cardinality",
                    "Cardinality(IF n = 0 THEN {0, TRUE} ELSE SUBSET {1})",
                ),
                15 if v == 1 => ("bag_diagnostic", "BagCardinality(UNION {Nat})"),
                _ => (
                    "selected_bag",
                    "IF IsABag(SetToBag(IF n = 0 THEN {n, TRUE} ELSE 1..n)) THEN 1 ELSE 0",
                ),
            };
            let body = format!(
                "INSTANCE Bags\nVARIABLE n\nMapKey(k) == k % 1\nNeg(k) == -k\nInit == n = 0\nNext == n' = {expr}\n"
            );
            return TextSpec {
                module: wrap("", &body),
                cfg: cfg(&[], &[], "", false),
                features: BTreeSet::from([feature]),
            };
        }
        _ => None,
    };
    if let Some((feature, module, predicate)) = extra_check {
        features.insert(feature);
        let _ = writeln!(body, "{module}\nBagCheck == n >= 0 /\\ {predicate}");
        cfg_invs.push("BagCheck".into());
    }
    for (i, (feature, text)) in sample_between(rng, &invs, 1, 3).into_iter().enumerate() {
        features.insert(feature);
        let name = format!("Inv{}", i + 1);
        let _ = writeln!(body, "{name} == {text}");
        cfg_invs.push(name);
    }
    TextSpec {
        module: wrap("", &body),
        cfg: cfg(&[], &cfg_invs, "", rng.chance(1, 4)),
        features,
    }
}

/// Model value names; several pairs whose text order is not their listing order
const SYM_NAMES: &[&str] = &["zb", "ya", "m1", "b2", "a9", "q", "p1", "p2", "p3"];

/// A function a symmetric state holds, whose body holds in two ways. Fingerprinting or
/// permuting the whole state builds it, so an action through it steps once, but a VIEW that
/// leaves it out can keep it unbuilt, so TLC steps once for each way
fn symmetric_unbuilt_function(rng: &mut Rng) -> TextSpec {
    let end = rng.range(1, 5);
    let (value, read) = if rng.chance(1, 3) {
        (" = TRUE", "unbuilt_value_read")
    } else {
        ("", "unbuilt_predicate")
    };
    let (view, extra, class) = *rng.pick(&[
        ("x", "VIEW View\n", "unbuilt_view_without_model"),
        ("<<a, x>>", "VIEW View\n", "unbuilt_view_with_model"),
        ("<<a, x>>", "", "unbuilt_without_view"),
    ]);
    let body = format!(
        r"CONSTANTS p1, p2
VARIABLES a, f, x
Perms == Permutations({{p1, p2}})
Init == a \in {{p1, p2}} /\ x = 0 /\ f = [S \in SUBSET {{1}} |-> TRUE \/ TRUE]
Next == x < {end} /\ f[{{}}]{value} /\ x' = x + 1 /\ UNCHANGED <<a, f>>
View == {view}
"
    );
    TextSpec {
        module: wrap("", &body),
        cfg: cfg(
            &["p1 = p1".into(), "p2 = p2".into()],
            &[],
            &format!("SYMMETRY Perms\n{extra}"),
            false,
        ),
        features: BTreeSet::from(["symmetry", "unbuilt_function", read, class]),
    }
}

/// `SYMMETRY` over two sets of model values: independent ones, ones that share a member and
/// ones a permutation moves together. The state holds sets, functions, sequences and pairs that
/// relate no two sets, and relations and functions that do, under asymmetric invariants
fn factored_symmetry_spec(rng: &mut Rng) -> TextSpec {
    let mut features = BTreeSet::from(["symmetry", "factored_symmetry"]);
    let na = rng.range(2, 3) as usize;
    let nb = rng.range(2, 3) as usize;
    let a_names: Vec<String> = (1..=na).map(|i| format!("a{i}")).collect();
    let b_names: Vec<String> = (1..=nb).map(|i| format!("b{i}")).collect();
    let all_names: Vec<String> = if rng.chance(1, 2) {
        // TLC orders model values as they are declared, so this interleaves the two sets
        features.insert("interleaved_factors");
        let mut out = Vec::with_capacity(na + nb);
        for i in 0..na.max(nb) {
            if let Some(a) = a_names.get(i) {
                out.push(a.clone());
            }
            if let Some(b) = b_names.get(i) {
                out.push(b.clone());
            }
        }
        out
    } else {
        a_names.iter().chain(&b_names).cloned().collect()
    };
    let a_set = format!("{{{}}}", a_names.join(", "));
    let b_set = format!("{{{}}}", b_names.join(", "));
    let mut body = String::new();
    let _ = writeln!(body, "CONSTANTS {}", all_names.join(", "));
    let _ = writeln!(body, "A == {a_set}");
    let _ = writeln!(body, "B == {b_set}");
    let _ = writeln!(body, "S == A \\cup B");
    let perms = match rng.below(5) {
        0 => {
            features.insert("overlapping_factors");
            "Permutations(A) \\cup Permutations(B \\cup {a1})"
        }
        1 => {
            features.insert("linked_factors");
            "Permutations(A) \\cup {(a1 :> a2) @@ (a2 :> a1) @@ (b1 :> b2) @@ (b2 :> b1)}"
        }
        _ => "Permutations(A) \\cup Permutations(B)",
    };
    let _ = writeln!(body, "Perms == {perms}");
    let mut cfg_invs = Vec::new();
    match rng.below(5) {
        0 => {
            features.insert("separable_set");
            body.push_str(
                "VARIABLE s\nInit == s = {}\nNext == \\E v \\in S \\ s : s' = s \\cup {v}\n",
            );
            let _ = writeln!(body, "Asym == ~(a1 \\in s /\\ b1 \\in s)");
            cfg_invs.push("Asym".into());
        }
        1 => {
            features.insert("separable_fun_and_tuple");
            body.push_str(
                "VARIABLES f, p\n\
                 Init == f = [v \\in S |-> FALSE] /\\ p = <<a1, b1>>\n\
                 Next == \\E a \\in A, b \\in B : f' = [f EXCEPT ![a] = TRUE, ![b] = TRUE] /\\ p' = <<a, b>>\n",
            );
            let _ = writeln!(body, "Asym == ~(f[a1] /\\ p = <<a1, b1>>)");
            cfg_invs.push("Asym".into());
        }
        2 => {
            features.insert("separable_sequence");
            body.push_str(
                "VARIABLES q, p\n\
                 Init == q = <<>> /\\ p \\in A \\X B\n\
                 Next == Len(q) < 2 /\\ \\E v \\in S, a \\in A : q' = Append(q, v) /\\ p' = <<a, p[2]>>\n",
            );
            let _ = writeln!(body, "Asym == ~(Len(q) = 2 /\\ p = <<a2, b2>>)");
            cfg_invs.push("Asym".into());
        }
        3 => {
            features.insert("coupled_relation");
            body.push_str(
                "VARIABLE r\n\
                 Init == r = {}\n\
                 Next == Cardinality(r) < 3 /\\ \\E x \\in A \\X B : x \\notin r /\\ r' = r \\cup {x}\n",
            );
        }
        _ => {
            features.insert("coupled_function");
            body.push_str(
                "VARIABLE f\n\
                 Init == f = [a \\in A |-> b1]\n\
                 Next == \\E a \\in A, b \\in B : f' = [f EXCEPT ![a] = b]\n",
            );
        }
    }
    let constants: Vec<String> = all_names.iter().map(|m| format!("{m} = {m}")).collect();
    TextSpec {
        module: wrap("", &body),
        cfg: cfg(&constants, &cfg_invs, "SYMMETRY Perms\n", false),
        features,
    }
}

fn symmetry_spec(rng: &mut Rng) -> TextSpec {
    if rng.clone().below(20) == 7 {
        rng.next_u64();
        return symmetric_unbuilt_function(rng);
    }
    if rng.clone().below(20) == 11 {
        rng.next_u64();
        return factored_symmetry_spec(rng);
    }
    let mut features = BTreeSet::from(["symmetry"]);
    // preserve the original random stream for seeds that still select the hand-off model
    if rng.clone().chance(1, 5) {
        features.extend(["interned_queue", "asymmetric_invariant"]);
        let entry = if rng.chance(1, 2) {
            "(p1 :> 0) @@ (p2 :> FALSE)"
        } else {
            "p :> <<0, FALSE>>"
        };
        let first = rng.range(1, 2);
        let limit = rng.range(0, 2);
        let body = format!(
            r"CONSTANTS p1, p2
VARIABLE q
vars == <<q>>
P == {{p1, p2}}
Perms == Permutations(P)
Entry(p) == {entry}
Init == q = <<>>
Next == Len(q) < {limit} /\ \E p \in P : q' = Append(q, <<<<Entry(p)>>>>)
TypeOK == q \in Seq(Seq(Seq({{Entry(p) : p \in P}})))
First == q = <<>> \/ Head(q) = <<<<Entry(p{first})>>>>
"
        );
        return TextSpec {
            module: wrap("", &body),
            cfg: cfg(
                &["p1 = p1".into(), "p2 = p2".into()],
                &["TypeOK".into(), "First".into()],
                "SYMMETRY Perms\n",
                false,
            ),
            features,
        };
    }
    let n = rng.range(2, 3) as usize;
    let names: Vec<&str> = if rng.chance(1, 2) {
        ["p1", "p2", "p3"][..n].to_vec()
    } else {
        sample(rng, &SYM_NAMES[..6], n)
            .into_iter()
            .copied()
            .collect()
    };
    let mut sorted = names.clone();
    sorted.sort_unstable();
    if sorted != names {
        // TLC orders model values as the cfg lists them, not by their text
        features.insert("unordered_names");
    }
    let k = rng.range(2, 4);
    let give = rng.chance(1, 2);
    let mut body = String::new();
    let _ = writeln!(body, "CONSTANTS {}, NoOne", names.join(", "));
    let _ = writeln!(body, "Procs == {{{}}}", names.join(", "));
    let _ = writeln!(body, "VARIABLES pc, owner, cnt");
    let _ = writeln!(body, "vars == <<pc, owner, cnt>>");
    body.push_str(
        "Init == /\\ pc = [p \\in Procs |-> 0]\n        /\\ owner = NoOne\n        /\\ cnt = 0\n",
    );
    body.push_str(
        "Want(p) == /\\ pc[p] = 0\n           /\\ pc' = [pc EXCEPT ![p] = 1]\n           /\\ UNCHANGED <<owner, cnt>>\n",
    );
    let _ = writeln!(
        body,
        "Enter(p) == /\\ pc[p] = 1\n            /\\ owner = NoOne\n            /\\ pc' = [pc EXCEPT ![p] = 2]\n            /\\ owner' = p\n            /\\ cnt' = (cnt + 1) % {k}"
    );
    body.push_str(
        "Exit(p) == /\\ pc[p] = 2\n           /\\ pc' = [pc EXCEPT ![p] = 0]\n           /\\ owner' = NoOne\n           /\\ UNCHANGED cnt\n",
    );
    let mut next = vec!["Want(p)", "Enter(p)", "Exit(p)"];
    if give {
        features.insert("handoff");
        body.push_str(
            "Give(p) == /\\ owner = p\n           /\\ \\E other \\in Procs \\ {p} : /\\ pc[other] = 1\n                                         /\\ owner' = other\n                                         /\\ pc' = [pc EXCEPT ![p] = 0, ![other] = 2]\n           /\\ UNCHANGED cnt\n",
        );
        next.push("Give(p)");
    }
    let _ = writeln!(body, "Next == \\E p \\in Procs : {}", next.join(" \\/ "));
    body.push_str("Perms == Permutations(Procs)\n");
    body.push_str(
        "TypeOK == /\\ pc \\in [Procs -> 0..2]\n          /\\ owner \\in Procs \\cup {NoOne}\n",
    );
    let _ = writeln!(body, "          /\\ cnt \\in 0..{}", k - 1);
    body.push_str("Mutex == \\A u, w \\in Procs : u # w => ~(pc[u] = 2 /\\ pc[w] = 2)\n");
    let pick = |rng: &mut Rng| *rng.pick(&names);
    let mut cfg_invs = vec!["TypeOK".to_string(), "Mutex".to_string()];
    for i in 0..rng.range(1, 3) {
        let (a, b) = (pick(rng), pick(rng));
        let text = match rng.below(4) {
            0 => format!("owner # {a} \\/ cnt # {}", rng.range(0, k - 1)),
            1 => format!("pc[{a}] # 2 \\/ pc[{b}] # 1"),
            2 => format!(
                "~(pc[{a}] = {} /\\ pc[{b}] = {})",
                rng.range(0, 2),
                rng.range(0, 2)
            ),
            _ => format!(
                "owner \\in {{NoOne, {a}}} \\/ cnt < {}",
                rng.range(1, k - 1)
            ),
        };
        let name = format!("Asym{}", i + 1);
        let _ = writeln!(body, "{name} == {text}");
        cfg_invs.push(name);
    }
    features.insert("asymmetric_invariant");
    let mut extra = String::from("SYMMETRY Perms\n");
    if rng.chance(1, 3) {
        features.insert("view_with_symmetry");
        let view_expr = match rng.below(3) {
            0 => "cnt".to_string(),
            1 => format!("IF owner = {} THEN cnt ELSE cnt + 1", names[0]),
            _ => "<<owner, cnt>>".to_string(),
        };
        let _ = writeln!(body, "View == {view_expr}");
        extra.push_str("VIEW View\n");
    }
    if rng.chance(1, 2) {
        features.insert("constraint");
        let text = if rng.chance(1, 2) {
            format!("cnt < {}", rng.range(1, k - 1))
        } else {
            format!(
                "Cardinality({{p \\in Procs : pc[p] # 0}}) <= {}",
                rng.range(1, n as i64)
            )
        };
        let _ = writeln!(body, "Bound == {text}");
        extra.push_str("CONSTRAINT Bound\n");
    }
    // the cfg lists the model values in the module's order, as TLC interns them in
    let mut constants: Vec<String> = names.iter().map(|m| format!("{m} = {m}")).collect();
    constants.push("NoOne = NoOne".into());
    TextSpec {
        module: wrap("", &body),
        cfg: cfg(&constants, &cfg_invs, &extra, rng.chance(1, 3)),
        features,
    }
}

/// Valid TLA+ identifiers that are Rust, CUDA or MSL keywords, prelude or generated names
const HOSTILE_IDENTS: &[&str] = &[
    "fn",
    "impl",
    "self",
    "Self",
    "crate",
    "super",
    "match",
    "loop",
    "mut",
    "ref",
    "move",
    "type",
    "struct",
    "enum",
    "trait",
    "where",
    "async",
    "await",
    "dyn",
    "unsafe",
    "static",
    "const",
    "pub",
    "mod",
    "use",
    "as",
    "break",
    "continue",
    "return",
    "yield",
    "box",
    "u32",
    "i64",
    "usize",
    "Vec",
    "Some",
    "None",
    "Ok",
    "Err",
    "std",
    "core",
    "alloc",
    "state",
    "out",
    "next",
    "model",
    "kernel",
    "device",
    "thread",
    "float",
    "int",
    "char",
    "unsigned",
    "goto",
    "register",
    "sizeof",
    "r",
    "br",
    "sp_build_9_9",
    "sp_keep_8",
    "x__",
    "_x",
    "W",
    "INIT",
];

/// TLA+ string literals, as written in the module, holding quotes, backslashes, comment,
/// raw-string, format and doc syntax, escapes and non-ASCII text
const HOSTILE_STRINGS: &[&str] = &[
    r#""a\"b""#,
    r#""back\\slash""#,
    r#""*/""#,
    r#""/*""#,
    r#""(*""#,
    r#""*)""#,
    r#""\\*""#,
    r##""r#\"x\"#""##,
    r#""'c'""#,
    r#""{}""#,
    r#""{0}""#,
    r#""%s""#,
    r#""tab\there""#,
    r#""nl\nx""#,
    r#""é""#,
    r#""日本""#,
    r#""🙂""#,
    r#""$x""#,
    r#""fn main() {}""#,
    r##""\"#""##,
    r#""""#,
    r#"" ""#,
    r#""\\""#,
    r#""sp_build_9_9(""#,
    r#""/// doc""#,
    r##""#[cfg(test)]""##,
    r#""<<1>>""#,
    r#""[a |-> 1]""#,
];

/// Comment text that would end or open a Rust comment or string if copied into one
const HOSTILE_COMMENTS: &[&str] = &[
    "*/ /* \" r#\"x\"# '\\''",
    "é 日本 🙂 \\u{0}",
    "sp_build_9_9(x, y) sp_keep_8(z) fn main() {}",
    "\" unterminated",
    "#[cfg(test)] /// doc //! inner",
];

fn hostile_spec(rng: &mut Rng) -> TextSpec {
    let mut features = BTreeSet::from(["hostile_text"]);
    // variables a, b, c, d; the string set S, an action parameter p, two actions and two
    // record fields
    let ids: Vec<&str> = sample(rng, HOSTILE_IDENTS, 10)
        .into_iter()
        .copied()
        .collect();
    let [a, b, c, d, set, p, act1, act2, f1, f2] = ids[..] else {
        unreachable!("ten distinct names")
    };
    let strs: Vec<&str> = sample_between(rng, HOSTILE_STRINGS, 3, 4)
        .into_iter()
        .copied()
        .collect();
    if strs.iter().any(|s| !s.is_ascii()) {
        features.insert("non_ascii");
    }
    if strs.iter().any(|s| s.contains('\\')) {
        features.insert("escapes");
    }
    let len = rng.range(1, 2);
    let mut preamble = String::new();
    let _ = writeln!(preamble, "\\* {}", rng.pick(HOSTILE_COMMENTS));
    let _ = writeln!(
        preamble,
        "(* {} (* nested *) *)",
        rng.pick(HOSTILE_COMMENTS)
    );
    let s = |i: usize| strs[i % strs.len()];
    let mut body = String::new();
    let _ = writeln!(body, "VARIABLES {a}, {b}, {c}, {d}");
    let _ = writeln!(body, "vars == <<{a}, {b}, {c}, {d}>>");
    let _ = writeln!(body, "{set} == {{{}}}", strs.join(", "));
    let _ = writeln!(
        body,
        "Init == /\\ {a} = {}\n        /\\ {b} = <<>>\n        /\\ {c} = [{f1} |-> 0, {f2} |-> {}]\n        /\\ {d} = [k \\in {set} |-> 0]",
        s(0),
        s(1)
    );
    let _ = writeln!(
        body,
        "{act1}({p}) == /\\ Len({b}) < {len}\n    /\\ {b}' = Append({b}, {p})\n    /\\ {a}' = {p}\n    /\\ {d}' = [{d} EXCEPT ![{p}] = (@ + 1) % 2]\n    /\\ UNCHANGED {c}"
    );
    let _ = writeln!(
        body,
        "{act2} == /\\ {b} # <<>>\n    /\\ {b}' = Tail({b})\n    /\\ {c}' = [{c} EXCEPT !.{f1} = (@ + 1) % 3, !.{f2} = IF {a} = {} THEN {} ELSE {a}]\n    /\\ UNCHANGED <<{a}, {d}>>",
        s(1),
        s(2)
    );
    let _ = writeln!(body, "\\* {}", rng.pick(HOSTILE_COMMENTS));
    let _ = writeln!(
        body,
        "Next == (\\E {p} \\in {set} : {act1}({p})) \\/ {act2}"
    );
    let _ = writeln!(
        body,
        "TypeOK == /\\ {a} \\in {set}\n          /\\ Len({b}) <= {len}\n          /\\ \\A i \\in DOMAIN {b} : {b}[i] \\in {set}\n          /\\ {c}.{f1} \\in 0..2\n          /\\ {c}.{f2} \\in {set}\n          /\\ {d} \\in [{set} -> 0..1]"
    );
    let mut cfg_invs = vec!["TypeOK".to_string()];
    let invs = [
        format!("~({a} = {} /\\ Len({b}) = {len})", s(rng.below(4) as usize)),
        format!("{c}.{f1} < 2 \\/ {c}.{f2} # {}", s(rng.below(4) as usize)),
        format!("{d}[{}] + {d}[{}] < 2", s(0), s(rng.below(4) as usize)),
        format!(
            "\\A i \\in DOMAIN {b} : {b}[i] # {}",
            s(rng.below(4) as usize)
        ),
    ];
    for (i, text) in sample_between(rng, &invs, 1, 2).into_iter().enumerate() {
        let name = format!("Inv{}", i + 1);
        let _ = writeln!(body, "{name} == {text}");
        cfg_invs.push(name);
    }
    TextSpec {
        module: wrap(&preamble, &body),
        cfg: cfg(&[], &cfg_invs, "", false),
        features,
    }
}

fn fork_width(rng: &mut Rng) -> i64 {
    let bits = i64::from(warpspec_abi::packed::MULT_MAX.ilog2()) + 1;
    rng.range(bits - 1, bits + 1)
}

fn argument_action(rng: &mut Rng, wide: bool) -> TextSpec {
    // demanding the value first must not reopen either alternative as an action
    if wide {
        return layered_search(
            wide_width(rng),
            "",
            r"Start == x \in 1..Width
Q(t) == t
P(d, i) == (d = TRUE) /\ ((d /\ Move(i)) \/ (Q(d) /\ Move(i+1)))
Step(i) == P(x >= 0 \/ x >= 0, i)",
            "",
            "argument_paths",
        );
    }
    let (feature, alternative) = *rng.pick(&[
        ("argument_assert", r#"Assert(FALSE, "unreachable")"#),
        ("argument_print", "PrintT(x)"),
    ]);
    let limit = rng.range(2, 6);
    small_case(
        "",
        format!(
            r"Q(t) == t
P(d) == (d = TRUE) /\ ((d /\ x' = x+1) \/ (Q(d) /\ x' = x+2))
Init == x = 0
Next == x <= {limit} /\ P(x >= 0 \/ {alternative})"
        ),
        "",
        false,
        feature,
    )
}

fn multiplicity_spec(rng: &mut Rng) -> TextSpec {
    if draw_boundary(rng) {
        let width = fork_width(rng);
        // an invariant error stops even -continue on the first of the wide fork's copies
        let (feature, choice, next, inv) = *rng.pick(&[
            (
                "packed_successor",
                r"(TRUE \/ TRUE)",
                r"x = 0 /\ Fork /\ x' \in {1, 2}",
                r"1 \div (1 - x) > 0",
            ),
            (
                "packed_disabled",
                r"(i < Width /\ (i <= 3 \/ i > 3 \/ i <= 3))",
                r"x = 0 /\ x' = 1 /\ Fork",
                "x = 0",
            ),
            (
                "packed_enabled",
                r"(TRUE \/ TRUE)",
                r"x < 2 /\ x' = x + 1",
                r"x < 2 \/ ~ENABLED (Fork /\ x' = 1)",
            ),
            (
                "packed_after",
                r"(TRUE \/ TRUE)",
                r"x < 2 /\ x' = x + 1",
                r"ENABLED (x' = 1 /\ Fork)",
            ),
        ]);
        return small_case(
            "",
            format!(
                r"Width == {width}
Fork == \A i \in 1..Width : {choice}
Init == x = 0
Next == {next}
Inv == {inv}"
            ),
            "INVARIANT Inv\n",
            false,
            feature,
        );
    }
    let mut features = BTreeSet::from(["multiplicity"]);
    if rng.chance(1, 8) {
        // fingerprinting normalizes a state's enumerations and keeps a lazy union lazy, and a
        // union a record or set literal holds, or one a step just chose, is not yet
        // fingerprinted, so each walks its repeats as built. `u' \subseteq U` assigns `u`
        // wherever its left side names the variable, through an alias, a label, a LET
        // definition or an operator parameter, and listing `SUBSET U` builds the shared union
        // in place, so a later walk of `U` meets each member once
        let (feature, defs, init, next) = *rng.pick(&[
            (
                "held_lazy_union",
                "",
                r"u = P \cup P /\ x = {}",
                r"UNCHANGED u /\ x' \in u",
            ),
            (
                "held_union_receiver",
                "",
                r"u = P \cup P /\ x = {}",
                r"UNCHANGED u /\ x' \in u \cup {{1}}",
            ),
            (
                "held_built_union",
                "",
                r"u = {{1, 2}, {2, 3}} /\ x = 1",
                r"UNCHANGED u /\ x' \in (UNION u) \cup {1}",
            ),
            (
                "held_field_union",
                "",
                r"u = {} /\ x = {}",
                r"UNCHANGED u /\ x' \in [a |-> P \cup P].a",
            ),
            (
                "held_chosen_union",
                "",
                r"u = {} /\ x = {}",
                r"u' \in {P \cup P} /\ x' \in u'",
            ),
            (
                "assigned_subseteq_direct",
                "U == P \\cup P\n",
                r"u = {} /\ x = {}",
                r"(u' \subseteq U /\ u' = {} /\ UNCHANGED x) \/ (x = {} /\ x' \in U /\ UNCHANGED u)",
            ),
            (
                "assigned_subseteq_alias",
                "U == P \\cup P\nAlias == u'\n",
                r"u = {} /\ x = {}",
                r"(Alias \subseteq U /\ u' = {} /\ UNCHANGED x) \/ (x = {} /\ x' \in U /\ UNCHANGED u)",
            ),
            (
                "assigned_subseteq_label",
                "U == P \\cup P\n",
                r"u = {} /\ x = {}",
                r"((L:: u') \subseteq U /\ u' = {} /\ UNCHANGED x) \/ (x = {} /\ x' \in U /\ UNCHANGED u)",
            ),
            (
                "assigned_subseteq_let",
                "U == P \\cup P\n",
                r"u = {} /\ x = {}",
                r"((LET t == u' IN t \subseteq U) /\ u' = {} /\ UNCHANGED x) \/ (x = {} /\ x' \in U /\ UNCHANGED u)",
            ),
            (
                "assigned_subseteq_param",
                "U == P \\cup P\nPut(a) == a \\subseteq U\n",
                r"u = {} /\ x = {}",
                r"(Put(u') /\ u' = {} /\ UNCHANGED x) \/ (x = {} /\ x' \in U /\ UNCHANGED u)",
            ),
            (
                "assigned_subseteq_init_alias",
                "U == P \\cup P\nAlias == u\n",
                r"x = {} /\ Alias \subseteq U /\ u = {}",
                r"x' \in U /\ UNCHANGED u",
            ),
            // `TLCEval` of a constant expression is computed once and normalized, and of one
            // that reads the state is converted afresh, keeping the union's repeats
            (
                "tlceval_constant_union",
                "",
                r"u = {} /\ x = {}",
                r"UNCHANGED u /\ x' \in TLCEval(P \cup P) \cup TLCEval(P \cup P)",
            ),
            (
                "tlceval_state_union",
                "",
                r"u = 1..2 /\ x = {}",
                r"UNCHANGED u /\ x' \in TLCEval((SUBSET u) \cup (SUBSET u)) \cup {{3}}",
            ),
        ]);
        features.insert(feature);
        return TextSpec {
            module: wrap(
                "",
                &format!(
                    "VARIABLES u, x\nP == SUBSET {{1, 2}}\n{defs}Init == {init}\nNext == {next}\n"
                ),
            ),
            cfg: cfg(&[], &[], "", false),
            features,
        };
    }
    if rng.chance(1, 5) {
        let (feature, init, set) = rng.pick(&[
            ("bare_union", "0", "UNION {0..1, 1..2}"),
            ("mixed_union", "0", "UNION {{0,1}, 1..2}"),
            ("named_union", "0", "UNION {A,B}"),
            ("compound_union", "0", r"(UNION {{0,1},{1,2}}) \cup {1}"),
            ("compound_named_union", "0", r"(UNION {A,B}) \cup {1}"),
            (
                "compound_mixed_union",
                "0",
                r"(UNION {{0,1},1..2}) \cup {1}",
            ),
            ("operator_union", "0", "U(1)"),
            (
                "conditional_union",
                "0",
                "(IF x = 0 THEN UNION {0..1,1..2} ELSE {0})",
            ),
            ("operator_cup", "<<1,1>>", "S(1)"),
        ]);
        features.insert(feature);
        return TextSpec {
            module: wrap(
                "",
                &format!(
                    r"VARIABLE x
A == {{0,1}}
B == {{1,2}}
U(k) == UNION {{0..k,k..2}}
S(k) == {{<<k,k>>}} \cup ((k..k) \X (k..k))
Init == x = {init}
Next == x' \in {set}
"
                ),
            ),
            cfg: cfg(&[], &[], "", true),
            features,
        };
    }
    let n = rng.range(2, 3);
    let k = rng.range(3, 4);
    // a fork's copies, often past 16, kept small enough that TLC lists them quickly
    let wide = |rng: &mut Rng| -> i64 {
        if rng.chance(2, 3) {
            rng.range(17, 40)
        } else {
            rng.range(2, 16)
        }
    };
    let mut body = String::new();
    let _ = writeln!(body, "VARIABLES x, f");
    let _ = writeln!(body, "vars == <<x, f>>");
    let _ = writeln!(
        body,
        "Init == /\\ x = 0\n        /\\ f = [i \\in 1..{n} |-> 0]"
    );
    let mut names = Vec::new();
    for i in 0..rng.range(2, 4) {
        let mut conj: Vec<String> = Vec::new();
        for _ in 0..rng.range(1, 2) {
            let (fork, feature) = match rng.below(6) {
                0 => (format!("\\E a \\in 1..{} : TRUE", wide(rng)), "exists_fork"),
                1 => (
                    format!(
                        "\\E a \\in 1..{}, b \\in 1..{} : a + b > x",
                        wide(rng),
                        rng.range(2, 9)
                    ),
                    "state_fork",
                ),
                2 => ("TRUE \\/ TRUE \\/ x # 99".to_string(), "or_fork"),
                3 => (
                    format!("\\A j \\in 1..{} : (TRUE \\/ TRUE)", rng.range(2, 6)),
                    "forall_fork",
                ),
                4 => (
                    format!(
                        "IF x > {} THEN \\E a \\in 1..{} : TRUE ELSE TRUE",
                        rng.range(0, k - 1),
                        wide(rng)
                    ),
                    "if_fork",
                ),
                _ => (
                    format!(
                        "CASE x = 0 -> \\E a \\in 1..{} : TRUE [] x = 1 -> (TRUE \\/ TRUE) [] OTHER -> TRUE",
                        wide(rng)
                    ),
                    "case_fork",
                ),
            };
            features.insert(feature);
            conj.push(format!("({fork})"));
        }
        let (update, feature) = match rng.below(6) {
            0 => (format!("x' = (x + 1) % {k} /\\ UNCHANGED f"), "step"),
            1 => (
                format!(
                    "\\E i \\in 1..{n} : f' = [f EXCEPT ![i] = IF @ < 2 THEN @ + 1 ELSE 0] /\\ UNCHANGED x"
                ),
                "except",
            ),
            2 => (
                format!("f' = [f EXCEPT ![1] = (x + @) % 3, ![{n}] = 1] /\\ UNCHANGED x"),
                "multi_except",
            ),
            3 => ("x' = x /\\ f' = f".to_string(), "self_loop"),
            4 => {
                let expr = rng.pick(&[
                    "2147483647 + (x + 1)",
                    "(-2147483647 - 1) \\div (-1)",
                    "2^63",
                    "100000 * (x + 100000)",
                ]);
                (format!("x' = {expr} /\\ UNCHANGED f"), "integer_overflow")
            }
            _ => (
                format!("(x' = (x + 1) % {k} \\/ x' = (x + 1) % {k}) /\\ UNCHANGED f"),
                "duplicate_branch",
            ),
        };
        features.insert(feature);
        conj.push(update);
        let name = format!("A{}", i + 1);
        let _ = writeln!(body, "{name} == {}", conj.join(" /\\ "));
        names.push(name);
    }
    let _ = writeln!(body, "Next == {}", names.join(" \\/ "));
    let _ = writeln!(
        body,
        "TypeOK == x \\in 0..{} /\\ f \\in [1..{n} -> 0..2]",
        k - 1
    );
    let _ = writeln!(
        body,
        "Inv == ~(x = {} /\\ f[1] = {})",
        rng.range(0, k - 1),
        rng.range(0, 2)
    );
    let invs = if rng.chance(1, 2) {
        vec!["TypeOK".into(), "Inv".into()]
    } else {
        vec!["TypeOK".into()]
    };
    TextSpec {
        module: wrap("", &body),
        cfg: cfg(&[], &invs, "", false),
        features,
    }
}

/// The members a `runtime-set-tuple` case's sets draw from
#[derive(Clone, Copy, PartialEq, Eq)]
enum SetElems {
    Bool,
    Int,
}

/// A set expression over `x` and `t` whose members are all of `elems`
fn runtime_set(rng: &mut Rng, elems: SetElems) -> String {
    match elems {
        SetElems::Bool => (*rng.pick(&[
            "{TRUE}",
            "{FALSE}",
            "{x > 0}",
            "{}",
            "BOOLEAN",
            "t[1] \\cup {x = 0}",
            "t[Len(t)] \\ {TRUE}",
        ]))
        .to_string(),
        SetElems::Int => (*rng.pick(&[
            "{x}",
            "{x, (x + 1) % 3}",
            "0..x",
            "{}",
            "t[Len(t)] \\cup {x}",
            "t[1] \\ {x}",
            "{y \\in 0..2 : y # x}",
        ]))
        .to_string(),
    }
}

/// Tuples of runtime sets lengthened by `\o` and `Append` (#450), whose length the
/// generated model must not fix from `Init`'s tuple
fn runtime_set_tuple_spec(rng: &mut Rng) -> TextSpec {
    if draw_boundary(rng) {
        let inv = rng.pick(&[
            r#"x \in {"ab"}"#,
            r#""ab" \in {x}"#,
            r#"x \in {<<"a","b">>}"#,
        ]);
        return small_case(
            "",
            format!(
                r#"Init == x = <<"a","b">>
Next == UNCHANGED x
Inv == {inv}"#
            ),
            "INVARIANT Inv\n",
            false,
            "tuple_string_membership",
        );
    }
    let mut features = BTreeSet::from(["runtime_set_tuple"]);
    if rng.chance(1, 5) {
        // a nested sequence makes the outer tuple intern its packed sets
        features.extend(["append", "int_sets", "interned_set"]);
        let last = rng.pick(&[65, 70, 127, 128, 129]);
        let remove = rng.pick(&["{}", "{1, 64}", "{65}", "s"]);
        let body = format!(
            r"VARIABLES q, s
vars == <<q, s>>
Init == q = <<>> /\ s = {{1, 64, 65, {last}}}
Next == Len(q) < 2 /\ q' = Append(q, <<s>>) /\ s' = s \ {remove}
TypeOK == q \in Seq(Seq(SUBSET (1..{last}))) /\ s \in SUBSET (1..{last})
Inv == Len(q) < 2 \/ q[2][1] = {{}}
"
        );
        return TextSpec {
            module: wrap("", &body),
            cfg: cfg(&[], &["TypeOK".into(), "Inv".into()], "", false),
            features,
        };
    }
    let elems = if rng.chance(1, 2) {
        SetElems::Bool
    } else {
        features.insert("int_sets");
        SetElems::Int
    };
    let (universe, first) = match elems {
        SetElems::Bool => ("BOOLEAN", *rng.pick(&["{TRUE}", "{FALSE}", "{}"])),
        SetElems::Int => ("0..2", *rng.pick(&["{0}", "{1, 2}", "{}"])),
    };
    let k = rng.range(2, 3);
    let m = rng.range(2, 3);
    let mut body = String::new();
    let _ = writeln!(body, "VARIABLES x, t");
    let _ = writeln!(body, "vars == <<x, t>>");
    let _ = writeln!(body, "Init == x = 0 /\\ t = <<{first}>>");
    let mut names = Vec::new();
    // one action always lengthens the tuple, so every case reaches the bug class
    let lengthen = rng.below(2);
    for i in 0..rng.range(2, 4) {
        let pick = if i == 0 { lengthen } else { rng.below(5) };
        let (action, feature) = match pick {
            0 => (
                format!(
                    "Len(t) < {m} /\\ t' = Append(t, {}) /\\ x' = (x + 1) % {k}",
                    runtime_set(rng, elems)
                ),
                "append",
            ),
            1 => (
                format!(
                    "Len(t) < {m} /\\ t' = t \\o <<{}, {}>> /\\ UNCHANGED x",
                    runtime_set(rng, elems),
                    runtime_set(rng, elems)
                ),
                "concat",
            ),
            2 => (
                "Len(t) > 1 /\\ t' = Tail(t) /\\ UNCHANGED x".to_string(),
                "tail",
            ),
            3 => (
                format!(
                    "t' = [t EXCEPT ![1] = @ \\cup ({})] /\\ UNCHANGED x",
                    runtime_set(rng, elems)
                ),
                "except_union",
            ),
            _ => (format!("x' = (x + 1) % {k} /\\ UNCHANGED t"), "step"),
        };
        features.insert(feature);
        let name = format!("A{}", i + 1);
        let _ = writeln!(body, "{name} == {action}");
        names.push(name);
    }
    let _ = writeln!(body, "Next == {}", names.join(" \\/ "));
    let _ = writeln!(
        body,
        "TypeOK == x \\in 0..{} /\\ t \\in Seq(SUBSET {universe})",
        k - 1
    );
    let (inv, feature) = match rng.below(4) {
        0 => (format!("Len(t) <= {}", rng.range(1, m + 1)), "len_bound"),
        1 => (
            format!(
                "\\A i \\in 1..Len(t) : Cardinality(t[i]) <= {}",
                rng.range(1, 2)
            ),
            "cardinality",
        ),
        2 => (format!("t # <<{first}, {first}>>"), "tuple_ne"),
        _ => (
            format!("{{}} \\notin {{t[i] : i \\in DOMAIN t}} \\/ Len(t) < {m}"),
            "image",
        ),
    };
    features.insert(feature);
    let _ = writeln!(body, "Inv == {inv}");
    TextSpec {
        module: wrap("", &body),
        cfg: cfg(&[], &["TypeOK".into(), "Inv".into()], "", false),
        features,
    }
}

/// A body that fails whenever TLC evaluates it
const LAZY_ERRORS: [&str; 3] = ["(1 :> 1)[2]", "CHOOSE y \\in {} : TRUE", "<<>>[1]"];

fn stored_function(rng: &mut Rng, case: u64) -> TextSpec {
    let key = rng.range(1, 1000);
    let limit = rng.range(2, 5);
    let (extra, observation, feature) = match case {
        0 | 8 => ("", "f[{}] <= n", "stored_lookup"),
        1 => (
            "CONSTRAINT Keep\n",
            r"[f EXCEPT ![m] = 5] = f",
            "pruned_function",
        ),
        2 | 10 => ("", r"{} \in DOMAIN f", "stored_domain"),
        3 => ("VIEW ViewKey\n", "n # 1", "continued_function"),
        4 | 12 => ("", "n # 1", "stored_witness"),
        5 => (
            "ACTION_CONSTRAINT Step\n",
            r"[f EXCEPT ![m] = 5] = f",
            "pruned_action_function",
        ),
        6 | 14 => ("", r"f[{}] <= n /\ {} \in DOMAIN f", "stored_lookup_domain"),
        7 => (
            "VIEW ViewKey\nCONSTRAINT Keep\n",
            "n < 1",
            "hidden_function",
        ),
        9 => ("", r"[f EXCEPT ![m] = 5] = f", "walk_function"),
        11 => ("CONSTRAINT Keep\n", "f[{}] = 0", "pruned_lookup"),
        13 => (
            "ACTION_CONSTRAINT Step\n",
            "f[{}] = 0",
            "pruned_action_lookup",
        ),
        _ => ("", r"n = 0 \/ f[{}] = n - 1", "stored_entry"),
    };
    let body = format!(
        r"CONSTANT m
VARIABLES f, n
Init == n = 0 /\ f = [s \in SUBSET {{{key}}} |-> 0]
Next == n < {limit} /\ n' = n + 1 /\ f' = [s \in SUBSET {{{key}}} |-> n]
ViewKey == n
Keep == n < 1
Step == n' < 1
Inv == {observation}
"
    );
    TextSpec {
        module: wrap("", &body),
        cfg: cfg(&["m = m".into()], &["Inv".into()], extra, false),
        features: BTreeSet::from([feature]),
    }
}

/// Lambda functions `[t \in S |-> body]` whose body fails, held in tuples, records,
/// `DOMAIN` and operator arguments that TLC never forces (#457), beside ones it does
fn lazy_function_spec(rng: &mut Rng) -> TextSpec {
    // preserve the random stream for the existing families
    match rng.clone().below(32) {
        0 => {
            return small_case(
                ", Sequences",
                r#"Variant(tag, val) == [t \in {tag} |-> val]
Get(tag, v, d) == IF tag \in DOMAIN v THEN v[tag] ELSE d
V == Get("A", Variant("B", CASE FALSE -> <<1>>), <<1,2,3>>)
Init == x = LET r[t \in {V}] == Len(t) IN r[<<1,2,3>>]
Next == UNCHANGED x"#
                    .into(),
                "",
                true,
                "let_function_domain",
            );
        }
        2 => {
            return small_case(
                "",
                r"Init == [i \in {1} |-> x = i][1]
Next == UNCHANGED x"
                    .into(),
                "",
                true,
                "applied_init",
            );
        }
        3 => {
            let hi = rng.range(2, 4);
            let cut = rng.range(1, hi);
            let (body, check_deadlock) = match rng.below(5) {
                0 => (
                    format!(
                        "Init == x = 0\nNext == x < {hi} /\\ (IF x < {cut} THEN [i \\in 0..{hi} |-> x' = i + 1 \\/ x' = i + 2] ELSE [i \\in 0..{hi} |-> x' = {hi}])[x]"
                    ),
                    false,
                ),
                1 => (
                    format!(
                        "Apply(f, a) == f[a]\nInit == x = 0\nNext == x < {hi} /\\ Apply([i \\in 0..{hi} |-> x' = i + 1 \\/ x' = i + 2], x)"
                    ),
                    false,
                ),
                2 => {
                    let dom = *rng.pick(&["1..2", "{1, 2}", "SUBSET {1}"]);
                    let key = if dom == "SUBSET {1}" { "{}" } else { "1" };
                    (
                        format!(
                            "G == [s \\in {dom} |-> TRUE \\/ TRUE]\nInit == x = 0\nNext == G[{key}] /\\ x' = x"
                        ),
                        true,
                    )
                }
                3 => {
                    if rng.below(2) == 0 {
                        (
                            "G == [s \\in 1..2 |-> [t \\in SUBSET {1} |-> TRUE \\/ TRUE]]\nInit == x = 0\nNext == G[1][{}] /\\ x' = x".into(),
                            true,
                        )
                    } else {
                        (
                            "F == [S \\in SUBSET {1, 2} |-> TRUE \\/ TRUE]\nInit == x = 0\nNext == x = 0 /\\ F[{1}] /\\ x' = 1".into(),
                            false,
                        )
                    }
                }
                _ => {
                    let dom = *rng.pick(&["{0, 1}", "SUBSET {1}"]);
                    let (key, rhs) = if dom == "SUBSET {1}" {
                        ("{}", "x = 0 \\/ x = 1")
                    } else {
                        ("0", "x = i")
                    };
                    (
                        format!(
                            "Apply(f) == f[{key}] /\\ f[{key}]\nInit == Apply([i \\in {dom} |-> {rhs}])\nNext == UNCHANGED x"
                        ),
                        true,
                    )
                }
            };
            return small_case("", body, "", check_deadlock, "applied_action");
        }
        4 | 5 => {
            rng.next_u64();
            return kept_lazy(rng);
        }
        6 | 7 => {
            // walking the updated domain must still enumerate both copies of each key
            rng.next_u64();
            let n = rng.range(1, 3);
            let key = rng.pick(&["{}", "{1}"]);
            return small_case(
                "",
                format!(
                    r"P == SUBSET (1..{n})
Init == x = {{}}
Next == x' \in DOMAIN [[t \in P \cup P |-> 1] EXCEPT ![{key}] = 2]"
                ),
                "",
                true,
                "lazy_union_except",
            );
        }
        _ => {}
    }
    let mut features = BTreeSet::from(["lazy_function"]);
    if rng.chance(1, 12) {
        features.insert("function_forms");
        let (state, predicate) =
            if rng.chance(1, 3) {
                (r"VARIABLES x, h
Init == x \in {0, 1} /\ h = {}
Next == x' = x /\ h' = IF h = {} THEN {h} ELSE h",
             rng.pick(&[
                r#"x = 1 \/ (LET s == IF x = 0 THEN {1, "a"} ELSE {2} IN Len(<<{s, h}>>) = 1)"#,
                r"x = 1 \/ ~((IF x = 0 THEN [i \in 2..2 |-> 0] ELSE h) = (m :> 0))",
                r"x = 1 \/ ~([a |-> 0] = (IF x = 0 THEN [i \in 1..0 |-> i] ELSE h))",
             ]))
            } else {
                (
                    r#"VARIABLES x
Init == x \in {0, 1}
Next == UNCHANGED x
F(y) == CHOOSE f \in [{"a"} -> {y}] : TRUE
Bad(y) == ([a |-> 0] :> y) @@ (<<0, 0>> :> y)"#,
                    rng.pick(&[
                        "~((IF x = 0 THEN <<0>> ELSE <<1>>) = (m :> 0))",
                        r"~((IF x = 0 THEN [i \in 2..2 |-> 0] ELSE [i \in 2..2 |-> 1]) = (m :> 0))",
                        "~((IF x = 0 THEN F(0) ELSE F(1)) = <<0, 1>>)",
                        "Len(<< DOMAIN Bad(x) >>) = 1",
                        "Len(<< DOMAIN (IF x = 0 THEN Bad(0) ELSE <<1>>) >>) = 1",
                        "DOMAIN Bad(x) # {}",
                    ]),
                )
            };
        return TextSpec {
            module: format!(
                "---- MODULE {MODULE} ----\nEXTENDS Integers, Sequences, TLC\nCONSTANTS m\n{state}\nInv == {predicate}\n====\n"
            ),
            cfg: cfg(&["m = m".into()], &["Inv".into()], "", false),
            features,
        };
    }
    if rng.chance(1, 12) {
        features.insert("unlisted_membership");
        let predicate = rng.pick(&[
            r"\E S \in {{SUBSET Nat}} : m1 \in S",
            r"\E S \in {{UNION {Nat}}} : m1 \in S",
            r"\E S \in {{{SUBSET Nat}}} : {m1} \in S",
            r"m1 \in {SUBSET Nat : i \in {1}}",
            r"m1 \in ({SUBSET Nat} \cup {})",
            r"m1 \in UNION {{SUBSET Nat}}",
            r"\E S \in {{m1, m2}} : F \in S",
            r"\E S \in {{m1}} : F \in S",
            r"\E S \in {{<<1, m1>>, <<1, m2>>}} : <<1, F>> \in S",
            r"m1 \in ({m1, m2} \cup {F})",
            r"F \in ({m1} \cup {m2})",
            r"F \in UNION {{m1}, {m2}}",
            r"F \in Range(<<m1, m2>>)",
            r"<<F>> \in AllSubSeqs(<<m1>>)",
            r"LET S == {m1,m2} IN (F \in S) \/ (F \in S)",
            r"AntiFunction(<<m1, F>>)[m1] = 1",
            r"~((F :> m1) \in Permutations({m1}))",
            r"~(((m1 :> F) @@ (m2 :> m1)) \in Permutations({m1, m2}))",
            r"IsInjective((1 :> m1) @@ (2 :> F))",
        ]);
        return TextSpec {
            module: format!(
                r"---- MODULE {MODULE} ----
EXTENDS Naturals, FiniteSets, TLC, Functions, SequencesExt
CONSTANTS m1, m2
VARIABLE x
F == [n \in Nat |-> n]
Init == x = 0
Next == x = 0 /\ x' = IF ({predicate}) THEN 1 ELSE 2
====
"
            ),
            cfg: cfg(&["m1 = m1".into(), "m2 = m2".into()], &[], "", false),
            features,
        };
    }
    if rng.chance(1, 8) {
        features.insert("lambda_sort");
        let first = rng.chance(1, 2);
        let n = if first { 2 } else { *rng.pick(&[1, 2, 22]) };
        let mut models: Vec<_> = (1..=n).map(|i| format!("m{i}")).collect();
        let constants = models
            .iter()
            .map(|m| format!("{m} = {m}"))
            .collect::<Vec<_>>();
        let names = models.join(", ");
        models.reverse();
        let prefix = models.join(", ");
        let action = if first {
            features.insert("asymmetric_literal");
            rng.pick(&[
                r"m2 \in {F, m1, m2} /\ x' = 1",
                r"m2 \in {UNION {Nat}, m1, m2} /\ x' = 1",
                r"m2 \in {SUBSET Nat, m1, m2} /\ x' = 1",
                r"m1 \in UNION {{F, m1, m2}} /\ x' = 1",
                r"\E S \in {{m1, m2}} : Cardinality(S) = 2 /\ F \in S /\ x' = 1",
                r"\E S \in {{m1, m2}} : Cardinality(S) = 2 /\ m1 \in (S \cup {F}) /\ x' = 1",
                r"\E S \in {{F, m1, m2}} : x' = Cardinality(S) /\ m2 \in S",
                "x' = {F, m1, m2}",
            ])
            .to_string()
        } else {
            format!("x' = Cardinality({{{prefix}, F}})")
        };
        let body = format!(
            "CONSTANTS {names}\nVARIABLE x\nF == [n \\in Nat |-> n]\nInit == x = 0\nNext == x = 0 /\\ {action}\n"
        );
        return TextSpec {
            module: wrap("", &body),
            cfg: cfg(&constants, &[], "", false),
            features,
        };
    }
    let k = rng.range(2, 4);
    let err = *rng.pick(&LAZY_ERRORS);
    let f = format!("[t \\in BOOLEAN |-> {err}]");
    let sel = rng.range(0, 1);
    // safe only at `sel`, so applying it there forces one body
    let g = format!("[t \\in 0..1 |-> IF t = {sel} THEN x + 1 ELSE {err}]");
    let mut body = String::new();
    let _ = writeln!(body, "VARIABLE x");
    let _ = writeln!(body, "Pick(v, p) == v");
    let _ = writeln!(body, "Init == x = 0");
    // an integer that is `x + 1` when TLC leaves the failing body unforced
    let lazy_int = |rng: &mut Rng, features: &mut BTreeSet<&'static str>| -> String {
        let (e, feature) = match rng.below(8) {
            0 => (format!("<<x + 1, {f}>>[1]"), "tuple_pick"),
            1 => (format!("[a |-> x + 1, b |-> {f}][\"a\"]"), "record_bracket"),
            2 => (format!("Pick(x + 1, {f})"), "op_arg"),
            3 => (format!("<<x, {g}>>[2][{sel}]"), "lazy_apply"),
            4 => (format!("[a |-> x + 1, b |-> {f}].a"), "record_dot"),
            5 => (
                r"IF x < 0 THEN (((1073741824 + x) * 1073741824) * (-8)) \div (-1) ELSE x + 1"
                    .to_string(),
                "guarded_div",
            ),
            6 => (
                r"Append([i \in 1..2 |-> i], x + 1)[3]".into(),
                "lazy_sequence",
            ),
            _ => (
                format!("IF x = {} THEN {f}[TRUE] ELSE x + 1", rng.range(1, k)),
                "forced_late",
            ),
        };
        features.insert(feature);
        e
    };
    let mut names = Vec::new();
    for i in 0..rng.range(1, 3) {
        let action = if rng.chance(1, 4) {
            features.insert("set_choice");
            format!("x < {k} /\\ x' \\in [a |-> {{x + 1}}, b |-> {f}][\"a\"]")
        } else {
            format!("x < {k} /\\ x' = {}", lazy_int(rng, &mut features))
        };
        let name = format!("A{}", i + 1);
        let _ = writeln!(body, "{name} == {action}");
        names.push(name);
    }
    let _ = writeln!(body, "Next == {}", names.join(" \\/ "));
    let (inv, feature) = match rng.below(6) {
        0 => (format!("DOMAIN <<x, {f}>>[2] = BOOLEAN"), "domain"),
        1 => (
            format!("x \\in DOMAIN <<{f}, [i \\in 0..{k} |-> i]>>[2]"),
            "domain_other",
        ),
        2 => (
            format!("{} <= {k} + 1", lazy_int(rng, &mut features)),
            "inv_lazy",
        ),
        3 => (
            r#"([a |-> [i \in {1, "k"} |-> x]])["a"] \in [{1} -> {x}]"#.into(),
            "lazy_mixed_domain",
        ),
        4 => (
            r#"<<DOMAIN [i \in {x, "k"} |-> i], x>>[2] = x"#.into(),
            "domain_in_target",
        ),
        _ => (format!("x # {}", rng.range(1, k + 1)), "plain"),
    };
    features.insert(feature);
    let _ = writeln!(body, "Inv == {inv}");
    // exercise the binding chain of a startup file writer without touching files
    let imports = if rng.chance(1, 4) {
        features.insert("let_instance_import");
        let _ = writeln!(
            body,
            "ASSUME LET W == INSTANCE FuzzWrapper IN W!Plus({k}) = {}",
            k + 1
        );
        "---- MODULE FuzzApply ----
EXTENDS Integers
CONSTANT Offset
Apply(op(_), v) == op(v) + Offset
====
---- MODULE FuzzWrapper ----
Base == 1
LOCAL INSTANCE FuzzApply WITH Offset <- Base
Plus(n) == Apply(LAMBDA z: z, n)
====
"
    } else {
        ""
    };
    TextSpec {
        module: wrap("", &body) + imports,
        cfg: cfg(&[], &["Inv".into()], "", false),
        features,
    }
}

/// A function whose body holds in two ways, applied by `Init` or by an action. TLC steps once
/// for each way while it keeps the function unbuilt and once where it built it, which depends
/// on the domain, the construct the function comes through and which predicate applies it. A
/// read for its value steps once either way
fn kept_lazy(rng: &mut Rng) -> TextSpec {
    let (domain, key, class) = *rng.pick(&[
        (r"S \in SUBSET {1}", "{}", "kept_over_powerset"),
        (r"i \in 1..2", "1", "kept_over_interval"),
        (r"i \in {1, 2}", "2", "kept_over_list"),
    ]);
    let f = format!(r"[{domain} |-> TRUE \/ TRUE]");
    let (held, source) = match rng.below(8) {
        0 => (f, "kept_literal"),
        1 => (format!("(LET g == {f} IN g)"), "kept_let"),
        2 => (
            format!(r"(CHOOSE r \in [a : {{{f}}}, b : {{0}}] : TRUE).a"),
            "kept_record_set",
        ),
        3 => (
            format!(r"(CHOOSE t \in {{{f}}} \X {{0}} : TRUE)[1]"),
            "kept_product",
        ),
        4 => (format!(r"(CHOOSE g \in {{{f}}} : TRUE)"), "kept_chosen"),
        5 => (format!("[a |-> {f}, b |-> 0].a"), "kept_record"),
        6 => (format!("<<{f}>>[1]"), "kept_tuple"),
        _ => (format!("(IF TRUE THEN {f} ELSE <<TRUE>>)"), "kept_branch"),
    };
    let (value, read) = if rng.chance(1, 4) {
        (" = TRUE", "kept_value_read")
    } else {
        ("", "kept_predicate")
    };
    let end = rng.range(1, 6);
    let applied = format!("{held}[{key}]{value}");
    let (init, step, place) = if rng.chance(1, 2) {
        (
            format!(r"{applied} /\ x = 0"),
            String::new(),
            "kept_in_init",
        )
    } else {
        ("x = 0".into(), format!(r"{applied} /\ "), "kept_in_next")
    };
    let mut case = small_case(
        "",
        format!("Init == {init}\nNext == x < {end} /\\ {step}x' = x + 1"),
        "",
        false,
        "kept_lazy",
    );
    case.features.extend([class, source, read, place]);
    case
}

/// Finite sets compared with `Nat`, `Int` and `Seq(Nat)`, which TLC cannot compare and so
/// fails on, beside comparisons it decides before reaching them (#458), and a set of
/// functions over one, which TLC sizes without listing it, as none of them is empty
fn infinite_compare_spec(rng: &mut Rng) -> TextSpec {
    let mut features = BTreeSet::from(["infinite_compare"]);
    let k = rng.range(1, 3);
    let seqs = rng.chance(1, 3);
    let (inits, inf, lit) = if seqs {
        features.insert("seq_sets");
        ("{{<<0>>}, {<<1>>}}", "Seq(Nat)", "{<<0>>}")
    } else {
        (
            *rng.pick(&["{{0}, {1}}", "{{0}}", "{{}, {1}}"]),
            *rng.pick(&["Nat", "Int"]),
            *rng.pick(&["{0}", "{2}", "{}"]),
        )
    };
    let mut body = String::new();
    let _ = writeln!(body, "VARIABLES x, s");
    let _ = writeln!(body, "Init == x = 0 /\\ s \\in {inits}");
    let (cmp, feature) = match rng.below(10) {
        0 => (format!("s = {inf}"), "eq_inf"),
        1 => (format!("s # {inf}"), "ne_inf"),
        2 => (format!("s \\in {{{inf}, {lit}}}"), "member_inf_first"),
        3 => (format!("s \\in {{{lit}, {inf}}}"), "member_inf_last"),
        4 => (format!("s \\notin {{{inf}, {lit}}}"), "notin_inf"),
        5 => (format!("{{}} \\in {{{inf}, {lit}}}"), "empty_member"),
        6 => (format!("{{{inf}, {{}}}} = {{{{}}}}"), "set_of_inf"),
        7 => ("<<x>> \\notin {Seq(Nat), {<<1>>}}".to_string(), "tuple_seq"),
        8 => (format!("Cardinality([{inf} -> {{x}}]) = 1"), "fcn_set_card"),
        _ => (
            if seqs {
                "\\A e \\in s : e \\in Seq(Nat)".to_string()
            } else {
                format!("s \\subseteq {inf}")
            },
            "decided",
        ),
    };
    features.insert(feature);
    let cmp = if rng.chance(1, 3) {
        features.insert("guarded");
        format!("(x >= {} => {cmp})", rng.range(1, k))
    } else {
        cmp
    };
    let grow = if seqs {
        "UNCHANGED s"
    } else {
        features.insert("grow");
        "s' = s \\cup {x}"
    };
    let in_next = rng.chance(1, 3);
    let guard = if in_next {
        features.insert("in_next");
        format!("({cmp} \\/ TRUE) /\\ ")
    } else {
        String::new()
    };
    let _ = writeln!(
        body,
        "Next == {guard}x < {k} /\\ x' = x + 1 /\\ {}",
        if rng.chance(1, 2) {
            grow
        } else {
            "UNCHANGED s"
        }
    );
    let mut invs = Vec::new();
    if !seqs && rng.chance(1, 2) {
        features.insert("typed");
        let _ = writeln!(body, "TypeOK == s \\in SUBSET 0..{k}");
        invs.push("TypeOK".to_string());
    }
    if !in_next {
        let _ = writeln!(body, "Inv == {cmp}");
        invs.push("Inv".to_string());
    }
    TextSpec {
        module: wrap("", &body),
        cfg: cfg(&[], &invs, "", false),
        features,
    }
}

/// A `SubSeq` bound drawn from the state, so it can fall outside the sequence
fn subseq_bound(rng: &mut Rng) -> &'static str {
    rng.pick(&["0", "1", "2", "3", "Len(q)", "Len(q) + 1", "x"])
}

/// An operand that is no integer. `SubSeq` and the comparisons raise their module's error,
/// which exits 255 in an action, arithmetic and intervals raise a Java error, which exits 75,
/// and so does either in an invariant or in an entry of a function TLC builds
fn operand_class(rng: &mut Rng) -> TextSpec {
    let bad = *rng.pick(&["(x = 0)", "\"a\"", "<<x>>"]);
    let (test, class) = if rng.chance(1, 3) {
        let (from, to, class) = *rng.pick(&[
            (bad, "1", "subseq_operand_from"),
            ("1", bad, "subseq_operand_to"),
            // the third argument is tested before reversed bounds give the empty sequence
            ("5", bad, "subseq_operand_reversed"),
            ("\"a\"", "(x = 0)", "subseq_operand_both"),
        ]);
        (format!("SubSeq(<<x>>, {from}, {to}) = <<x>>"), class)
    } else if rng.chance(2, 3) {
        let (op, class) = *rng.pick(&[
            ("<", "operand_lt"),
            ("<=", "operand_le"),
            (">", "operand_gt"),
            (">=", "operand_ge"),
        ]);
        let test = if rng.chance(1, 2) {
            format!("x {op} {bad}")
        } else {
            format!("{bad} {op} x")
        };
        (test, class)
    } else {
        let test = *rng.pick(&["x + # = 0", "# - x = 0", "x * # = 0", r"x \in 0..#"]);
        (test.replace('#', bad), "operand_arithmetic")
    };
    let end = rng.range(2, 5);
    let at = rng.range(0, end - 1);
    let (body, extra, place) = match rng.below(4) {
        0 => (
            format!("Next == x' = (x + 1) % {end}\nInv == x = {at} => {test}"),
            "INVARIANT Inv\n",
            "operand_in_invariant",
        ),
        1 => (
            format!(
                "Next == x' = (x + 1) % {end} /\\ (x = {at} => \
                 [i \\in {{1, 2}} |-> IF i = 2 THEN {test} ELSE TRUE] = <<TRUE, TRUE>>)"
            ),
            "",
            "operand_in_built_function",
        ),
        _ => (
            format!("Next == x' = (x + 1) % {end} /\\ (x = {at} => {test})"),
            "",
            "operand_in_action",
        ),
    };
    let mut case = small_case(
        ", Sequences",
        format!("Init == x = 0\n{body}"),
        extra,
        false,
        "operand_class",
    );
    case.features.extend([class, place]);
    case
}

/// `SubSeq` with bounds from the state, which TLC's Sequences module fails on outside the
/// sequence, in `Init`, actions and invariants (#460)
fn subseq_spec(rng: &mut Rng) -> TextSpec {
    match rng.clone().below(32) {
        0 => {
            return small_case(
                ", Sequences, SequencesExt",
                "Op(a) == 1\nInit == x = RemoveFirstMatch(<<>>, Op)\nNext == UNCHANGED x".into(),
                "",
                true,
                "literal_operator",
            );
        }
        2 => {
            return small_case(
                ", Sequences",
                r#"Init == x = <<Len("😀"), Tail("a😀"), SubSeq("😀", 1, 2)>>
Next == UNCHANGED x
Inv == x = <<2, "😀", "😀">>"#
                    .into(),
                "INVARIANT Inv\n",
                true,
                "utf16_units",
            );
        }
        4 | 5 => {
            rng.next_u64();
            return operand_class(rng);
        }
        6..=8 => {
            let (modules, call, feature) = *rng.pick(&[
                (
                    ", Functions",
                    r#"~IsInjective([i \in {1,2,3} |-> IF i=3 THEN "a" ELSE x])"#,
                    "injectivity_sort",
                ),
                (
                    ", Functions",
                    r#"~IsInjective("b":>x @@ "c":>x @@ "a":>"x")"#,
                    "injectivity_merge_order",
                ),
                (
                    ", Functions",
                    "IsInjective(IF x=0 THEN [a : {x}, b : {1}] ELSE [a : {x}, b : {x}])",
                    "injectivity_record_set",
                ),
                (
                    ", SequencesExt",
                    r#"IsPrefix(IF x=0 THEN "a" ELSE <<1>>, IF x=0 THEN "ab" ELSE <<1,2>>)"#,
                    "prefix_operand_kind",
                ),
                (
                    ", Graphs",
                    r"AreConnectedIn(x,x,[i \in {1,2} |-> {x}])",
                    "graph_argument",
                ),
                (
                    ", Graphs",
                    r#"~AreConnectedIn(0,1,[node |-> 0..2, edge |-> {<<2,"a">>}])"#,
                    "graph_endpoint",
                ),
                (
                    ", UndirectedGraphs",
                    r#"~AreConnectedIn(0,1,[node |-> 0..2, edge |-> {{"a"}}])"#,
                    "undirected_endpoint",
                ),
            ]);
            return small_case(
                modules,
                format!("Init == x = 0\nNext == ({call}) /\\ x' = 1 - x"),
                "",
                true,
                feature,
            );
        }
        _ => {}
    }
    let mut features = BTreeSet::from(["subseq"]);
    if rng.chance(1, 6) {
        features.insert("sequence_predicate");
        let call = rng.pick(&[
            "IsPrefix(<<1>>, x) = (Len(x) > 0)",
            "Contains(x, 2) = (Len(x) >= 2)",
            r#"Contains(<<Len(x), "later">>, Len(x))"#,
            r#"~IsPrefix(<<Len(x), 1>>, <<5, "later">>)"#,
            "IsPrefix([a |-> x], x)",
            "Contains([a |-> x], 1)",
        ]);
        return TextSpec {
            module: format!(
                r"---- MODULE {MODULE} ----
EXTENDS Naturals, Sequences, SequencesExt
VARIABLE x
Init == x = <<>>
Next == IF Len(x) < 3 THEN x' = Append(x, Len(x)+1) ELSE x' = x
Inv == {call}
====
"
            ),
            cfg: cfg(&[], &["Inv".into()], "", false),
            features,
        };
    }
    if rng.chance(1, 6) {
        features.insert("subsequence_argument");
        let argument = rng.pick(&[
            "[a |-> 1]",
            "FALSE",
            "{}",
            "<<1, 1>>",
            "<<>>",
            r#"<<1, "a">>"#,
        ]);
        return TextSpec {
            module: format!(
                "---- MODULE {MODULE} ----\nEXTENDS SequencesExt\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == AllSubSeqs({argument}) /= {{}}\n====\n"
            ),
            cfg: cfg(&[], &["Inv".into()], "", false),
            features,
        };
    }
    if rng.chance(1, 5) {
        features.insert("empty_tuple_enum");
        let bound = rng.pick(&["0", "x", "x - x", "Len(logs[2]) + x"]);
        let seq = rng.pick(&["logs[1]", "[i \\in 1..Len(logs[1]) |-> i]"]);
        let body = format!(
            r"VARIABLES logs, x
Init == logs = [i \in 1..2 |-> <<>>] /\ x = 0
Next == UNCHANGED logs /\ x' = 1 - x
TypeOK == logs \in [1..2 -> {{<<>>}}] /\ x \in 0..1
Inv == SubSeq({seq}, 1, {bound}) = <<>>
"
        );
        return TextSpec {
            module: wrap("", &body),
            cfg: cfg(&[], &["TypeOK".into(), "Inv".into()], "", false),
            features,
        };
    }
    let k = rng.range(2, 3);
    let m = rng.range(2, 3);
    let sub = |rng: &mut Rng| -> String {
        format!("SubSeq(q, {}, {})", subseq_bound(rng), subseq_bound(rng))
    };
    let mut body = String::new();
    let _ = writeln!(body, "VARIABLES x, q");
    let inits = *rng.pick(&["{<<>>, <<1>>}", "{<<1, 2>>}", "{<<0>>, <<1, 2>>}"]);
    let init_check = if rng.chance(1, 4) {
        features.insert("subseq_init");
        format!(" /\\ Len({}) >= 0", sub(rng))
    } else {
        String::new()
    };
    let _ = writeln!(body, "Init == x = 0 /\\ q \\in {inits}{init_check}");
    let mut names = Vec::new();
    for i in 0..rng.range(2, 3) {
        let (action, feature) = match rng.below(3) {
            0 => (
                format!("Len(q) < {m} /\\ q' = Append(q, x) /\\ x' = (x + 1) % {k}"),
                "append",
            ),
            1 => (format!("q' = {} /\\ UNCHANGED x", sub(rng)), "subseq_next"),
            _ => (
                format!("Len(q) > 0 /\\ q' = Tail(q) /\\ x' = (x + 1) % {k}"),
                "tail",
            ),
        };
        features.insert(feature);
        let name = format!("A{}", i + 1);
        let _ = writeln!(body, "{name} == {action}");
        names.push(name);
    }
    let _ = writeln!(body, "Next == {}", names.join(" \\/ "));
    let (inv, feature) = match rng.below(3) {
        0 => (
            format!("Len({}) <= {}", sub(rng), rng.range(1, m)),
            "subseq_inv",
        ),
        1 => (format!("{} # <<1, 2>>", sub(rng)), "subseq_ne"),
        _ => (format!("Len(q) <= {m}"), "plain"),
    };
    features.insert(feature);
    let _ = writeln!(body, "Inv == {inv}");
    let alias = if rng.chance(1, 4) {
        features.insert("trace_string_order");
        body.push_str(
            r#"Show == [x |-> x, q |-> q, names |-> {"z" \o ToString(x), ToString(q)}, rec |-> [zeta |-> x, alpha |-> q]]
"#,
        );
        "ALIAS Show\n"
    } else {
        ""
    };
    TextSpec {
        module: wrap("", &body),
        cfg: cfg(&[], &["Inv".into()], alias, false),
        features,
    }
}

/// Java folds require a sequence domain; SVG serialization interns children before parents
fn community_spec(rng: &mut Rng) -> TextSpec {
    let (op, args) = rng.pick(&[
        ("FoldLeft", "0, F"),
        ("FoldRight", "F, 0"),
        ("FoldLeftDomain", "0, F"),
        ("FoldRightDomain", "F, 0"),
    ]);
    let (lo, feature) = if rng.chance(1, 2) {
        (1, "nested_svg")
    } else {
        (2, "non_sequence_fold")
    };
    let offset = rng.range(10, 99);
    let module = format!(
        r#"---- MODULE {MODULE} ----
EXTENDS Naturals, TLC, SVG, SequencesExt
VARIABLES x
Init == x = 3
Next == x' = IF x = 4 THEN 3 ELSE 4
F == [i \in {lo}..x |-> i]
Inv == x \in 3..4 /\ {op}(LAMBDA a, b : a + b, {args}) < 10
C == SVGElem("b", <<>>, <<>>, "")
Show == [x |-> x, parent |-> SVGElemToString(SVGElem("g", <<>>, <<C>>, "")),
         label |-> ToString(x + {offset}),
         names |-> {{SVGElemToString(C), ToString(x + {offset})}}]
====
"#
    );
    TextSpec {
        module,
        cfg: cfg(&[], &["Inv".into()], "ALIAS Show\n", false),
        features: BTreeSet::from([*op, feature]),
    }
}

// read the final counts after expanding a wide frontier without serializing
// the search on a register. Several parents may claim the same successor
fn wide_tlcget(rng: &mut Rng) -> TextSpec {
    let width = wide_width(rng);
    let targets = rng.range(1, width);
    let distinct = 4 * width + targets;
    let mut case = layered_search(
        width,
        "",
        &format!(
            r#"Start == x \in 1..Width
Step(i) == IF layer < 3 THEN Move(i) ELSE x' = 1 + ((x + i) % {targets})
Inv == x \in 1..Width /\ (layer = 4 => x <= {targets})
Post == TLCGet("level") = 0 /\ TLCGet("stats").initial = {width}
        /\ TLCGet("stats").distinct = {distinct}"#
        ),
        "INVARIANT Inv\nPOSTCONDITION Post\n",
        "tlcget_key",
    );
    case.features.insert("wide_stats");
    case
}

#[derive(Clone, Copy)]
enum KeyShape {
    Recovery,
    StartupReplay,
    PendingDependency,
    RepeatedTarget,
    SplitLevel,
    SubstitutedInvariant,
    Overflow,
    FailingSubstitution,
    RegisterSubstitution,
    Replay,
    Quit,
    InitBranches,
    StartupWrite,
    GuardedExit,
    DefaultRead,
    PostRegister,
    CachedExit,
    DirectExit,
    InvalidKey,
}

// cover startup, replay and register effects even in a short campaign. Invalid keys
// get several draws because both the type and the read site vary independently
const KEY_FORMS: &[&[KeyShape]] = {
    use KeyShape::*;
    &[
        &[Recovery],
        &[StartupReplay],
        &[PendingDependency],
        &[RepeatedTarget],
        &[SplitLevel, SubstitutedInvariant],
        &[Overflow],
        &[FailingSubstitution, RegisterSubstitution],
        &[Replay],
        &[Quit],
        &[InitBranches],
        &[StartupWrite, DirectExit],
        &[GuardedExit],
        &[DefaultRead, PostRegister],
        &[CachedExit],
        &[InvalidKey],
        &[InvalidKey],
        &[InvalidKey],
    ]
};

/// `TLCGet` of an argument that is no string or nonnegative integer, a constant or a value
/// drawn from the state, read where the state reaches `x = at`: in an invariant on a kept or
/// a pruned successor, a CONSTRAINT, an ACTION_CONSTRAINT or `Init`. TLC's `TLCGetEval` fails
/// on it with its core EvalException before it reads any register
fn tlcget_key_spec(rng: &mut Rng, shape: KeyShape) -> TextSpec {
    let mut features = BTreeSet::from(["tlcget_key"]);
    use KeyShape::*;
    match shape {
        SplitLevel => {
            // the empty state's level belongs to the argument, not to later uses of L
            features.insert("split_level");
            let next = rng.pick(&["Step(L)", r"\E i \in {L} : Step(i)"]);
            let body = format!(
                r#"VARIABLE x
L == TLCGet("level")
Init == x = 0
Step(v) == x' = v
Next == {next}
Inv == L = 1
"#
            );
            return TextSpec {
                module: wrap("", &body),
                cfg: cfg(&[], &["Inv".into()], "", false),
                features,
            };
        }
        PendingDependency | RepeatedTarget | SubstitutedInvariant => {
            let (feature, defs, invariants) = match shape {
                PendingDependency => (
                    "pending_dependency",
                    "F == 1\nA == PrintT(\"A\")\nG == A",
                    vec![],
                ),
                RepeatedTarget => ("repeated_target", "G == PrintT(\"A\")\nF == 1", vec![]),
                _ => (
                    "substituted_invariant",
                    "E == INSTANCE TLCExt\nG == E!TLCGetOrDefault(1, 0)\nF == 0\nASSUME TLCSet(1, 1)\nInv == F = 1",
                    vec!["Inv".to_string()],
                ),
            };
            features.insert(feature);
            let body = format!("VARIABLE x\n{defs}\nInit == x = 0\nNext == UNCHANGED x\n");
            return TextSpec {
                module: wrap("", &body),
                cfg: cfg(&["F <- G".into()], &invariants, "", false),
                features,
            };
        }
        FailingSubstitution => {
            // TLC drops a failure computing a constant-level substitution at startup and keeps
            // no value, so the error is raised only where C is used
            let used = rng.chance(1, 2);
            features.insert(if used {
                "failing_substitution_used"
            } else {
                "failing_substitution_unused"
            });
            let init = if used { r"x = 0 /\ C" } else { "x = 0" };
            let body = format!(
                r#"CONSTANTS C
VARIABLE x
D == PrintT("d") /\ 1 \div 0 = 1
Init == {init}
Next == x' = (x + 1) % 2
"#
            );
            return TextSpec {
                module: wrap("", &body),
                cfg: cfg(&["C <- D".into()], &[], "", false),
                features,
            };
        }
        RegisterSubstitution => {
            // reusing D's startup value instead of running C leaves 2 in the register
            let (key, feature) = *rng.pick(&[
                ("1", "numeric_substitution"),
                (r#""s:d""#, "named_substitution"),
            ]);
            features.insert(feature);
            let body = format!(
                r"CONSTANTS C
VARIABLE x
D == TLCSet({key}, 1)
Init == x = 0
Next == TLCSet({key}, 2) /\ C /\ x' = TLCGet({key})
Inv == x # 2
"
            );
            return TextSpec {
                module: wrap("", &body),
                cfg: cfg(&["C <- D".into()], &["Inv".into()], "", false),
                features,
            };
        }
        Overflow => {
            features.insert("overflow_before_exit");
            return TextSpec {
                module: wrap(
                    "",
                    r#"VARIABLE x
Init == x = 2147483647
Next == \/ x' = x + 1
        \/ TLCSet("exit", TRUE) /\ x' = x
"#,
                ),
                cfg: cfg(&[], &[], "", true),
                features,
            };
        }
        Replay => {
            // a trace walk changes the register before TLC expands the failed parent again
            let write = r"TLCSet(1, TLCGet(1) + 1) /\ ";
            let (init, next, feature) = *rng.pick(&[
                (write, "", "replay_init_register"),
                ("", write, "replay_next_register"),
            ]);
            features.insert(feature);
            let n = rng.range(2, 8);
            let body = format!(
                r#"VARIABLE x
ASSUME TLCSet(1, 0)
Init == {init}x = 0
A == x = 0 /\ {next}x' = 1
B == x = 1 /\ TLCGet(1) = 1 /\ x' = {n}
C == x = 1 /\ TLCGet(1) > 1 /\ x' = {n} + 1
D == x = 1 /\ Assert(FALSE, "stop") /\ x' = x
Next == A \/ B \/ C \/ D
"#
            );
            return TextSpec {
                module: wrap("", &body),
                cfg: cfg(&[], &[], "", true),
                features,
            };
        }
        Recovery => {
            features.insert("recovery_register");
            let limit = rng.range(2, 4);
            let body = format!(
                r#"VARIABLE x
ASSUME TLCSet(1, 0)
Init == x = 0
Next == IF x = 0 THEN x' \in 1..{limit} /\ (x' = 1 \/ Assert(TLCGet(1) = 0, "late"))
        ELSE x = 1 /\ TLCSet(1, 1) /\ x' = {limit} + 1
Inv == x <= {limit}
"#
            );
            return TextSpec {
                module: wrap("", &body),
                cfg: cfg(&[], &["Inv".into()], "", false),
                features,
            };
        }
        Quit => {
            // -continue can reach Quit even after Early fails. Only FALSE
            // permits the search to reach Late
            let (stop, feature, invariants) = *rng.pick(&[
                ("TRUE", "quit_before_late", &["Quit", "Late"][..]),
                ("FALSE", "no_quit_before_late", &["Quit", "Late"][..]),
                ("TRUE", "early_then_quit", &["Early", "Quit", "Late"][..]),
            ]);
            features.insert(feature);
            let body = format!(
                r#"VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 6
Early == x # 1
Quit == x # 2 \/ TLCSet("exit", {stop})
Late == x # 4
"#
            );
            return TextSpec {
                module: wrap("", &body),
                cfg: cfg(
                    &[],
                    &invariants.iter().map(|i| i.to_string()).collect::<Vec<_>>(),
                    "",
                    false,
                ),
                features,
            };
        }
        InitBranches => {
            // only the named write folds to TRUE before Init. Numeric writes
            // keep both initial branches, so TLC generates three states vs two
            let (key, feature) = *rng.pick(&[
                ("1", "numeric_init_branches"),
                (r#""s:d""#, "named_init_branches"),
            ]);
            features.insert(feature);
            let body = format!(
                r"VARIABLE x
Write == TLCSet({key}, 3) \/ TLCSet({key}, 4)
Init == Write /\ x = 0
Next == UNCHANGED x
"
            );
            return TextSpec {
                module: wrap("", &body),
                cfg: cfg(&[], &[], "", false),
                features,
            };
        }
        StartupReplay => {
            // the draw partitions six emissions between Init and Next. Only the
            // split changes, so even different draws give the same total and depth
            let (op, feature) =
                *rng.pick(&[("=", "startup_replay"), ("#", "startup_replay_inverse")]);
            features.insert(feature);
            let body = format!(
                r#"VARIABLE x
Pick == RandomElement(1..5)
Init == \E i \in 1..Pick : x = 0
Next == \E j \in (Pick + 1)..6 : UNCHANGED x
Post == TLCGet("stats").initial {op} Pick
"#
            );
            return TextSpec {
                module: wrap("", &body),
                cfg: cfg(&[], &[], "POSTCONDITION Post\n", false),
                features,
            };
        }
        StartupWrite | GuardedExit => {
            let (feature, setup) = if matches!(shape, GuardedExit) {
                ("guarded_exit", r#"ASSUME TRUE \/ TLCSet("exit", TRUE)"#)
            } else {
                *rng.pick(&[
                    (
                        "startup_named",
                        r#"Dropped == TLCSet("s:k", 3)
ASSUME Dropped /\ TLCGet("s:k") = 3"#,
                    ),
                    ("assume_exit", r#"ASSUME TLCSet("exit", TRUE)"#),
                ])
            };
            features.insert(feature);
            let body = format!("VARIABLE x\n{setup}\nInit == x = 0\nNext == UNCHANGED x\n");
            return TextSpec {
                module: wrap("", &body),
                cfg: cfg(&[], &[], "", false),
                features,
            };
        }
        DefaultRead => {
            let (read, substitutions) = if rng.chance(1, 2) {
                features.insert("substituted_default");
                ("F", vec!["F <- A".to_string()])
            } else {
                features.insert("startup_default");
                ("A", vec![])
            };
            let expected = rng.below(2);
            let body = format!(
                "VARIABLE x\nE == INSTANCE TLCExt\nA == E!TLCGetOrDefault(1, 0)\nF == 0\n\
             ASSUME TLCSet(1, 1)\nASSUME {read} = {expected}\nInit == x = 0\nNext == UNCHANGED x\n"
            );
            return TextSpec {
                module: wrap("", &body),
                cfg: cfg(&substitutions, &[], "", false),
                features,
            };
        }
        PostRegister => {
            features.insert("post_register");
            let expected = if rng.below(2) == 0 { 3 } else { 5 };
            let body = format!(
                r"VARIABLE x
ASSUME TLCSet(1, 3)
Init == x = 0
Next == UNCHANGED x
Post == TLCSet(1, 5) /\ TLCGet(1) = {expected}
"
            );
            return TextSpec {
                module: wrap("", &body),
                cfg: cfg(&[], &[], "POSTCONDITION Post\n", false),
                features,
            };
        }
        CachedExit | DirectExit => {
            let m = rng.range(2, 4);
            // a cached stop precedes the checker, a direct call stops the next dequeue
            let (pre, guard, site) = if matches!(shape, CachedExit) {
                (
                    r#"Stop == TLCSet("exit", TRUE)
ASSUME Stop"#,
                    "TRUE",
                    "cached_exit",
                )
            } else {
                *rng.pick(&[
                    (r#"ASSUME TLCSet("exit", TRUE)"#, "TRUE", "assume_exit"),
                    ("", r#"TLCSet("exit", TRUE)"#, "next_exit"),
                ])
            };
            features.insert(site);
            let body = format!(
                "VARIABLE x\n{pre}\nInit == x = 0\nNext == x < {m} /\\ x' \\in {{x+1,x+2}} /\\ ({guard})\n"
            );
            return TextSpec {
                module: wrap("", &body),
                cfg: cfg(&[], &[], "", false),
                features,
            };
        }
        InvalidKey => {}
    }
    let m = rng.range(2, 4);
    let at = rng.range(1, m - 1);
    let (key, key_feature) = match rng.below(7) {
        0 => ("TRUE".to_string(), "key_bool"),
        1 => ("<<1>>".to_string(), "key_tuple"),
        2 => ("-1".to_string(), "key_negative"),
        3 => ("{}".to_string(), "key_set"),
        4 => (format!("(x = {at})"), "key_state_bool"),
        5 => ("{x}".to_string(), "key_state_set"),
        _ => ("[a |-> x]".to_string(), "key_state_record"),
    };
    features.insert(key_feature);
    let read = format!("x # {at} \\/ TLCGet({key}) = 0");
    let next = format!("x' = (x + 1) % {m}");
    let mut body = String::from("VARIABLE x\n");
    let mut invariants = Vec::new();
    let mut extra = String::new();
    let site = match rng.below(5) {
        0 => {
            let _ = writeln!(body, "Init == x = 0\nNext == {next}\nInv == {read}");
            invariants.push("Inv".to_string());
            "inv_kept"
        }
        1 => {
            let _ = writeln!(
                body,
                "Init == x = 0\nNext == {next}\nKeep == x < {at}\nInv == {read}"
            );
            invariants.push("Inv".to_string());
            extra.push_str("CONSTRAINT Keep\n");
            "inv_pruned"
        }
        2 => {
            let _ = writeln!(body, "Init == x = 0\nNext == {next}\nKeep == {read}");
            extra.push_str("CONSTRAINT Keep\n");
            "constraint"
        }
        3 => {
            let _ = writeln!(body, "Init == x = 0\nNext == {next}\nAct == {read}");
            extra.push_str("ACTION_CONSTRAINT Act\n");
            "action_constraint"
        }
        _ => {
            let _ = writeln!(
                body,
                "Init == x \\in 0..{} /\\ ({read})\nNext == {next}",
                m - 1
            );
            "init"
        }
    };
    features.insert(site);
    TextSpec {
        module: wrap("", &body),
        cfg: cfg(&[], &invariants, &extra, false),
        features,
    }
}

/// A filter over state variable `s`, a set of pairs, joined with built and lazy sets and
/// assigned back to `s`. TLC builds the filter where `s` holds a built set and keeps a lazy
/// `SetPredValue` where it holds an unbuilt one (the initial `{<<0, 0>>} \cup ...` or a
/// product), which agree only for a predicate that raises no error and prints nothing, and
/// which merge into a union or keep its repeats as the run decides. A sparse record set
/// instead tests a filter whose predicate can only read a field after a tag guard
fn runtime_class_set_spec(rng: &mut Rng) -> TextSpec {
    let mut features = BTreeSet::from(["runtime_class_set"]);
    if rng.chance(1, 12) {
        features.insert("raw_set_entries");
        let receiver = rng.pick(&[
            r"{x,x,x,x,x,x}",
            r"{1 : i \in 1..x}",
            r"(LET S == {x,x,x,x,x,x,x,x,x,x,x} IN S)",
        ]);
        let operation = rng.pick(&[r"\cup {2,3,4,5,6}", r"\cap {1,8}", r"\ {2}"]);
        return TextSpec {
            module: wrap(
                "",
                &format!(
                    r"VARIABLES x, t
Init == x \in {{8,12}} /\ t = {{}}
Next == (x = 8 /\ t' = ({receiver} {operation}) /\ FALSE /\ x' = x) \/ UNCHANGED <<x,t>>
"
                ),
            ),
            cfg: cfg(&[], &[], "", false),
            features,
        };
    }
    if rng.chance(1, 20) {
        features.insert("empty_interval_record");
        return TextSpec {
            module: wrap(
                "",
                r"VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == [i \in 2..1 |-> x] \notin [a: {0}]
",
            ),
            cfg: cfg(&[], &["Inv".into()], "", true),
            features,
        };
    }
    if rng.chance(1, 10) {
        features.insert("function_membership");
        // a set of functions asks its domain about the function's keys, which a record
        // there stops on and a tuple there does not
        let test = rng.pick(&[
            r"<<1, 2>> \in ({[a |-> 1]} \cup {[a |-> 2]})",
            r"[a |-> 1] \in ({<<1, 2>>} \cup {<<2, 3>>})",
            r"<<1, 2>> \in {[a |-> i] : i \in {1, 2}}",
            r"(<<y, 2>> :> 1) \in [{[a |-> 1]} -> {1}]",
            r"([a |-> y] :> 1) \in [{<<0, 2>>} -> {1}]",
            r"(<<y, 2>> :> 1) \in [{[a |-> y]} -> {1}]",
            r"([a |-> y] :> 1) \in [{<<y, 2>>} -> {1}]",
        ]);
        return TextSpec {
            module: wrap(
                "",
                &format!(
                    "VARIABLE x\nInit == \\E y \\in {{0, 1}} : x = ({test})\nNext == UNCHANGED x\n"
                ),
            ),
            cfg: cfg(&[], &[], "", false),
            features,
        };
    }
    if rng.chance(1, 10) {
        features.insert("arena_comparison");
        // `s` is held in the compiled models' interned arena, which may meet a comparison TLC
        // never makes, on a key whose domain bit is masked or on what a failed CHOOSE leaves;
        // a function against a string is TLC's error whichever is the receiver
        let (next, inv) = rng.pick(&[
            (
                r"s' = {s}",
                r"[(<<1, 0>> :> 5) EXCEPT ![<<x, s>>] = 6] = (<<1, 0>> :> 5)",
            ),
            (r"s' = s \cup {(x :> 1)}", r#"\A f \in s : f # "a""#),
            (
                r"s' = s \cup {(x :> 1)}",
                r"x = 2 => (CHOOSE f \in s : f \in Nat) = 0",
            ),
            (
                r"s' = s \cup {((x + 1) :> 1)}",
                r"\A f \in s : \A k \in DOMAIN f : [f EXCEPT ![k] = 2][k] = 2",
            ),
        ]);
        return TextSpec {
            module: wrap(
                "",
                &format!(
                    "VARIABLE x, s\nInit == x \\in {{0, 2}} /\\ s = {{}}\nNext == x < 4 /\\ x' = x + 1 /\\ {next}\nInv == {inv}\n"
                ),
            ),
            cfg: cfg(&[], &["Inv".to_string()], "", false),
            features,
        };
    }
    if rng.chance(1, 10) {
        // a lazy `\cap`, `\` or filter of a union that repeats members walks the union's
        // repeats: a LET definition is computed at each use, while a shared definition is
        // walked as built once a use such as Cardinality or an equality builds it in place,
        // and a union taken out of a value built in the step is walked as that value holds it
        let (def, set, guard, feature) = match rng.below(4) {
            0 => ("", "LET V == P \\cup P IN ", "TRUE", "narrow_let"),
            1 => ("U == P \\cup P\n", "", "{} \\in U", "narrow_shared_walked"),
            2 => (
                "U == P \\cup P\n",
                "",
                *rng.pick(&["Cardinality(U) = 4", "U = U"]),
                "narrow_shared_built",
            ),
            _ => ("", "", "TRUE", "narrow_taken"),
        };
        let v = if set.is_empty() { "U" } else { "V" };
        let narrowed = if feature == "narrow_taken" {
            rng.pick(&[
                "CHOOSE c \\in {P \\cup P} : TRUE",
                "[a |-> P \\cup P].a",
                "<<P \\cup P>>[1]",
                "[[a |-> {}] EXCEPT !.a = P \\cup P].a",
                "DOMAIN [t \\in P \\cup P |-> 1]",
                "DOMAIN [[t \\in P \\cup P |-> 1] EXCEPT ![{}] = 2]",
            ])
            .to_string()
        } else {
            rng.pick(&[
                format!("{v} \\cap P"),
                format!("P \\cap {v}"),
                format!("{v} \\ {{{{3}}}}"),
                format!("{{y \\in {v} : TRUE}}"),
                format!("{{y \\in {v} : 1 \\in y}}"),
                v.to_string(),
            ])
            .clone()
        };
        features.insert(feature);
        return TextSpec {
            module: wrap(
                "",
                &format!(
                    "VARIABLE s\nP == SUBSET {{1, 2}}\n{def}Init == s = {{}} /\\ {guard}\nNext == {set}s' \\in ({narrowed})\n"
                ),
            ),
            cfg: cfg(&[], &[], "", false),
            features,
        };
    }
    let steps = rng.range(2, 4);
    let (init, init_feature) = match rng.below(4) {
        0 => ("{}", "init_empty"),
        1 => ("{<<0, 1>>, <<1, 0>>}", "init_enum"),
        2 => ("{<<0, 0>>} \\cup ({1} \\X (0..1))", "init_lazy_cup"),
        _ => ("(0..1) \\X {0}", "init_product"),
    };
    features.insert(init_feature);
    let (pred, pred_feature) = match rng.below(6) {
        0 | 1 => (format!("p[1] >= n - {}", rng.range(0, 1)), "pred_pure"),
        2 => ("p[2] # n".to_string(), "pred_pure"),
        3 => ("6 \\div (p[1] - 1) > 0".to_string(), "pred_error"),
        4 => ("<<1>>[p[2] + 1] = 1".to_string(), "pred_error"),
        _ => ("PrintT(p) /\\ p[1] < n".to_string(), "pred_print"),
    };
    features.insert(pred_feature);
    let filter = format!("{{p \\in s : {pred}}}");
    let flag = rng.chance(1, 2);
    let (rhs, rhs_feature) = match rng.below(8) {
        0 => (format!("{filter} \\cup {{<<n, n>>}}"), "filter_cup"),
        1 => (
            format!("(IF Flag THEN {filter} ELSE s) \\cup {{<<n, 0>>}}"),
            "if_const",
        ),
        2 => (
            format!("(IF n % 2 = 0 THEN {filter} ELSE s) \\cup {{<<n, 1>>}}"),
            "if_state",
        ),
        3 => (
            format!("({filter} \\cup {{<<n, n>>}}) \\cap ((0..4) \\X (0..1))"),
            "filter_cap",
        ),
        4 => (
            format!("({filter} \\cup {{<<n, 0>>}}) \\ {{<<0, 0>>}}"),
            "filter_diff",
        ),
        5 => (
            format!("{filter} \\cup ({{n}} \\X {{0, 1}})"),
            "filter_cup_lazy",
        ),
        6 => (format!(r"UNION {{{filter}, {{<<n, 1>>}}}}"), "filter_union"),
        _ => (filter.clone(), "filter_alone"),
    };
    features.insert(rhs_feature);
    let (later, later_feature) = match rng.below(8) {
        0 => ("\\E q \\in s' : t' = q[1]", "later_exists"),
        1 => ("t' \\in {q[2] : q \\in s'}", "later_map"),
        2 => ("t' = Cardinality(s') % 5", "later_count"),
        3 => (r"\E q \in SUBSET s' : t' = 0", "later_subset"),
        4 => (r"s' \subseteq s' /\ t' = 0", "later_subseteq"),
        5 => (r"\E q \in s' \X {1} : t' = 0", "later_product"),
        6 => (
            r"s' \in SUBSET ((0..4) \X (0..4)) /\ t' = 0",
            "later_member",
        ),
        _ => ("t' = t", "later_none"),
    };
    features.insert(later_feature);
    let mut extra = String::new();
    if rng.chance(1, 4) {
        features.insert("view");
        extra.push_str("VIEW View\n");
    }
    if rng.chance(1, 8) {
        let id = rng.range(1, 9);
        let key = if rng.chance(1, 2) { "ack" } else { "id" };
        let body = format!(
            r#"VARIABLE s
Init == s = {{[id |-> 0], [id |-> {id}, ack |-> TRUE]}}
Next == \E p \in s :
          \/ "{key}" \in DOMAIN p /\ s' = s \ {{p}}
          \/ "{key}" \notin DOMAIN p /\ s' = s
TypeOK == s \subseteq ([id : Nat] \cup [id : Nat, ack : BOOLEAN])
Inv == \A p \in s : ("ack" \in DOMAIN p) = (p.id # 0)
"#
        );
        return TextSpec {
            module: wrap("", &body),
            cfg: cfg(&[], &["TypeOK".into(), "Inv".into()], "", false),
            features: BTreeSet::from(["runtime_class_set", "variant_domain"]),
        };
    }
    // draw after the other choices so seeds outside this case keep their original spec
    if rng.chance(1, 8) {
        let low = rng.range(0, 3);
        let key = rng.range(1, 4);
        let body = format!(
            r#"CONSTANTS Keys
VARIABLE s
Choices == {{{key}}}
Init == s = {{[tag |-> "open", low |-> {low}]}}
Next == \E p \in s :
          /\ p \in s
          /\ p.tag = "open"
          /\ s' = {{[tag |-> "done", data |-> {{i \in Keys : i > p.low}}, count |-> 1]}}
TypeOK == s \subseteq ([tag : {{"open"}}, low : 0..3] \cup
                      [tag : {{"done"}}, data : SUBSET (1..4), count : Nat])
Inv == \A p \in s : ("low" \in DOMAIN p) = (p.tag = "open")
"#
        );
        return TextSpec {
            module: wrap("", &body),
            cfg: cfg(
                &["Keys <- Choices".into()],
                &["TypeOK".into(), "Inv".into()],
                "",
                false,
            ),
            features: BTreeSet::from(["runtime_class_set", "guarded_filter"]),
        };
    }
    if rng.chance(1, 5) {
        let (set, op, feature) = *rng.pick(&[
            ("F", r"C \subseteq C", "constant_filter"),
            ("SUBSET F", r"\E q \in C : TRUE", "constant_filter"),
            (r"F \X {1}", r"C \subseteq C", "constant_filter"),
            (
                r"{x \in SUBSET F : TRUE}",
                "Cardinality(C) = 1",
                "filter_subset",
            ),
            (
                r"{x \in F \X {1} : TRUE}",
                r"C \subseteq C",
                "filter_product",
            ),
            (
                "SUBSET F",
                r"\E q \in (C \cup {}) : TRUE",
                "cup_empty_right",
            ),
            (
                r"F \cup {<<0,1>>}",
                r"Cardinality({} \cup C) = 1",
                "cup_empty_left",
            ),
        ]);
        let (defs, op, view, feature) = if feature == "constant_filter" && rng.chance(1, 2) {
            (
                format!("VARIABLES s, n\nView == n\nInit == n = 0 /\\ s = {set}"),
                r"s' = s /\ \E q \in s : TRUE",
                "VIEW View\n",
                "carried_filter",
            )
        } else {
            (
                format!("VARIABLE n\nC == {set}\nInit == n = 0"),
                op,
                "",
                feature,
            )
        };
        let body = format!(
            r"F == {{p \in (0..1) \X (0..1) : 6 \div p[1] > 0}}
{defs}
Next == n = 0 /\ n' = 1 /\ {op}
"
        );
        return TextSpec {
            module: wrap("", &body),
            cfg: cfg(&[], &[], view, false),
            features: BTreeSet::from(["runtime_class_set", feature]),
        };
    }
    let lazy_family = rng.chance(1, 4);
    // an indirect set may have lost its source, but the same compiled test
    // must still accept a member and reject a nonmember without raising
    if rng.chance(1, 3) {
        let receiver = rng.pick(&[
            "C",
            "D",
            "Wrap(C)",
            "<<C>>[1]",
            "[a |-> C].a",
            r"(C \cup {})",
            r"({} \cup C)",
        ]);
        let body = format!(
            r"VARIABLE n
C == Nat \X {{1}}
Wrap(S) == S
Mem(x, S) == x \in S
Init == n = 0
Next == LET D == C IN
        /\ n <= {steps}
        /\ Mem(<<n, 1 + n \div {steps}>>, {receiver})
        /\ n' = n + 1
Inv == n <= {steps}
"
        );
        return TextSpec {
            module: wrap("", &body),
            cfg: cfg(&[], &["Inv".into()], "", false),
            features: BTreeSet::from(["runtime_class_set", "indirect_member"]),
        };
    }
    let mut body = String::new();
    let _ = writeln!(body, "CONSTANTS Flag\nVARIABLES s, n, t");
    let _ = writeln!(body, "View == <<n, t>>");
    let _ = writeln!(body, "Init == s = {init} /\\ n = 0 /\\ t = 0");
    let _ = writeln!(
        body,
        "Next == /\\ n < {steps}\n        /\\ n' = n + 1\n        /\\ s' = {rhs}\n        /\\ {later}"
    );
    let _ = writeln!(
        body,
        "TypeOK == s \\subseteq (0..4) \\X (0..4) /\\ n \\in 0..4 /\\ t \\in 0..4"
    );
    if lazy_family {
        features.insert("lazy_family");
        body.push_str(r"          /\ {{0}} \in {p \in SUBSET SUBSET (0..n) : IF p = {} THEN 1 \div 0 = 0 ELSE UNION p = {0}}
");
    }
    TextSpec {
        module: wrap("", &body),
        cfg: cfg(
            &[format!("Flag = {}", if flag { "TRUE" } else { "FALSE" })],
            &["TypeOK".to_string()],
            &extra,
            false,
        ),
        features,
    }
}

/// A product or record set with an empty factor, which is empty wherever that factor stands and
/// too large to list without it. TLC tests a member's parts in order up to the empty factor, so
/// one of another kind fails only when it comes first
fn empty_factor(rng: &mut Rng) -> TextSpec {
    let wide = rng.range(3000, 4095);
    let n = rng.range(3, 4);
    let empty_at = rng.range(0, n - 1);
    let place = if empty_at == 0 {
        "empty_factor_first"
    } else {
        "empty_factor_late"
    };
    let factors: Vec<String> = (0..n)
        .map(|i| {
            if i == empty_at {
                "{}".into()
            } else {
                format!("(0..{wide})")
            }
        })
        .collect();
    let odd = rng.chance(1, 2).then(|| rng.range(0, n - 1));
    let parts: Vec<&str> = (0..n)
        .map(|i| if odd == Some(i) { "(x = 0)" } else { "x" })
        .collect();
    let names = ["a", "b", "c", "d"];
    let fields = |sep: &str, xs: &[&str]| {
        let xs = names.iter().zip(xs).map(|(n, x)| format!("{n} {sep} {x}"));
        format!("[{}]", xs.collect::<Vec<_>>().join(", "))
    };
    let of: Vec<&str> = factors.iter().map(String::as_str).collect();
    let (test, shape) = match rng.below(3) {
        0 => (
            format!(r"<<{}>> \notin ({})", parts.join(", "), of.join(r" \X ")),
            "empty_product_member",
        ),
        1 => (
            format!(r"{} \notin {}", fields("|->", &parts), fields(":", &of)),
            "empty_record_member",
        ),
        _ => (
            format!("Cardinality({}) = 0", fields(":", &of)),
            "empty_record_count",
        ),
    };
    let end = rng.range(2, 4);
    let mut case = small_case(
        ", FiniteSets",
        format!("Init == x = 0\nNext == x' = (x + 1) % {end}\nInv == {test}"),
        "INVARIANT Inv\n",
        false,
        "empty_factor",
    );
    case.features.extend([place, shape]);
    if odd.is_some() && shape != "empty_record_count" {
        case.features.insert("empty_factor_odd_part");
    }
    case
}

/// The first bound advances before the second, so swapping them changes which event wins
fn set_quantifier_spec(rng: &mut Rng) -> TextSpec {
    if rng.clone().below(16) == 2 {
        // the primed set must retain the order of the lazy products until the witness search
        rng.next_u64();
        let n = rng.range(1, 9);
        let good = r"((0..0) \X (0..0))";
        let bad = format!(r"(({n}..{n}) \X ({n}..{n}))");
        let (left, right) = if rng.chance(1, 2) {
            (good, bad.as_str())
        } else {
            (bad.as_str(), good)
        };
        return TextSpec {
            module: wrap(
                "",
                &format!(
                    r"VARIABLES s, x
Init == s = {{}} /\ x = <<0,0>>
Next == UNCHANGED <<s,x>>
Inv == ENABLED (s' = ({left} \cup {right}) /\ x' \in s'
                /\ IF x' = <<0,0>> THEN TRUE ELSE <<TRUE>>[5])
"
                ),
            ),
            cfg: cfg(&[], &["Inv".into()], "", true),
            features: BTreeSet::from(["enabled_primed_union"]),
        };
    }
    if rng.clone().chance(1, 16) {
        let bound = rng.pick(&[
            r"\E <<a,b>> \in {F} : TRUE",
            r"{<<a,b>> \in {F} : a > 0} = {F}",
            r"[<<a,b>> \in {F} |-> a] = (F :> F[1])",
            r"(CHOOSE <<a,b>> \in {F} : a > 0) = F",
            r"{a : <<a,b>> \in {F}} = {F[1]}",
        ]);
        return small_case(
            "",
            format!(
                r"Init == x = 0
F == [i \in 1..2 |-> (x % 2) + i]
Next == ({bound}) /\ x' = (x+1)%3"
            ),
            "",
            true,
            "tuple_binder",
        );
    }
    if rng.clone().below(16) == 3 {
        rng.next_u64();
        return empty_factor(rng);
    }
    let (width, storage) = if rng.chance(1, 2) {
        (200, "packed")
    } else {
        (10000, "sparse")
    };
    if rng.chance(1, 8) {
        let body = format!(
            r"VARIABLES s, f
F == [i \in SUBSET {{1}}, j \in {{1}} |-> 0]
Init == s = {{1, 2}} /\ f = <<>>
Next == /\ (\A x \in s : F[<<{{}}, 1, x>>] = 0) = TRUE
        /\ f' = <<F>> /\ UNCHANGED s
TypeOK == s \subseteq 1..{width}
"
        );
        return TextSpec {
            module: wrap("", &body),
            cfg: cfg(&[], &["TypeOK".into()], "", true),
            features: BTreeSet::from([storage, "lazy_before_store"]),
        };
    }
    if rng.chance(1, 8) {
        // a quantifier normalizes a union that repeats members, a subset test walks it in
        // TLC's order, and a record product tests a record's fields in lockstep by intern order
        let (dom, test, feature) = *rng.pick(&[
            (r"P \cup P", r"(P \cup P) \subseteq SUBSET {1, 2}", "repeat_domain"),
            (
                r"(P \cup P) \cap P",
                r"{y \in P \cup P : 1 \in y} \subseteq P",
                "narrowed_domain",
            ),
            (
                r"UNION {P \cup P, {}}",
                r#"\A r \in {[b |-> 1, c |-> 2]} : r \notin [a : {1}, b : {"bad"}]"#,
                "record_lockstep",
            ),
            (
                r"{y \in P \cup P : TRUE}",
                r#"{[b |-> 1, c |-> 2]} \subseteq ([b : {1}, c : {2}] \cup [a : {1}, b : {"bad"}])"#,
                "record_union",
            ),
        ]);
        let body = format!(
            "VARIABLE s\nP == SUBSET {{1, 2}}\nInit == s = {{}}\nNext == \\E y \\in {dom} : s' = y\nInv == {test}\n"
        );
        return TextSpec {
            module: wrap("", &body),
            cfg: cfg(&[], &["Inv".into()], "", false),
            features: BTreeSet::from([feature]),
        };
    }
    if rng.chance(1, 4) {
        // a powerset test walks an unbuilt union in TLC's raw order, left operand first, and
        // stops at the first member outside the base, so whether it reaches a member whose
        // comparison is an error depends on that order at any depth, while a quantifier over
        // the same union lists it normalized
        let m = *rng.pick(&[
            r#"{[zz1 |-> 2, zz3 |-> 0]} \cup [{"zz1", "zz2"} -> {"bad"}]"#,
            r#"[{"zz1", "zz2"} -> {"bad"}] \cup {[zz1 |-> 2, zz3 |-> 0]}"#,
        ]);
        let r = r#"{[zz1 |-> 2, zz2 |-> 0]} \cup [{"zz1", "zz2"} -> {1}]"#;
        let (defs, test, feature) = *rng.pick(&[
            ("", r"M \notin SUBSET T", "powerset_direct"),
            ("P == SUBSET T\n", r"M \notin P", "powerset_direct"),
            ("", r"~({M} \subseteq SUBSET T)", "powerset_family"),
            ("P == SUBSET T\n", r"~({M} \subseteq P)", "powerset_family"),
            ("", r"N \notin SUBSET R", "powerset_record_base"),
            (
                "",
                r"[k \in {1} |-> N] \notin [{1} -> SUBSET R]",
                "powerset_nested",
            ),
            ("", r"[a |-> M] \notin [a : SUBSET T]", "powerset_nested"),
            ("", r"M \notin (SUBSET T) \cup {{}}", "powerset_nested"),
            ("", r"<<M>> \notin (SUBSET T) \X {1}", "powerset_nested"),
            ("", r"N \subseteq R", "subseteq_raw_order"),
            ("", r"\A n \in N : n \in R", "quantifier_normalized"),
        ]);
        let body = format!(
            "VARIABLE s\nM == {m}\nN == {r}\nT == {{[zz1 |-> 1, zz2 |-> 0], [zz1 |-> 9, zz4 |-> 0]}}\n\
             R == [zz1 : {{1}}, zz2 : {{\"bad\"}}]\n{defs}Init == s = 0\nNext == UNCHANGED s\n\
             Inv == s = 1 \\/ {test}\n"
        );
        return TextSpec {
            module: wrap("", &body),
            cfg: cfg(&[], &["Inv".into()], "", false),
            features: BTreeSet::from([feature]),
        };
    }
    let k = rng.range(65, 150);
    let (first, second, order) = if rng.chance(1, 2) {
        ("x", "y", "decide_first")
    } else {
        ("y", "x", "fault_first")
    };
    let (op, decision, test) = if rng.chance(1, 2) {
        ("A", "FALSE", "0")
    } else {
        ("E", "TRUE", "1")
    };
    let body = format!(
        r"VARIABLE s
Init == s = {{1, {k}, 199}}
Next == UNCHANGED s
TypeOK == s \subseteq 1..{width}
Inv == \{op} x, y \in s : IF {first} = {k} THEN {decision} ELSE 1 \div ({k} - {second}) = {test}
"
    );
    TextSpec {
        module: wrap("", &body),
        cfg: cfg(&[], &["TypeOK".into(), "Inv".into()], "", true),
        features: BTreeSet::from([storage, order]),
    }
}

/// A PROPERTY that folds to FALSE beside one TLC cannot take, an action outside `<>[]` and
/// `[]<>`. TLC folds them all together first, so the folded one is violated on the first state
/// in either order, while an action no folding removes stops the check before any state
fn folded_beside_action(rng: &mut Rng) -> TextSpec {
    let end = rng.range(1, 6);
    let folded = *rng.pick(&[
        "IF FALSE THEN <>FALSE ELSE FALSE",
        "IF TRUE THEN FALSE ELSE <>(x = 1)",
        "IF FALSE THEN [](x < 1) ELSE FALSE",
        r"L :: ([](x >= 0) /\ FALSE)",
    ]);
    let (props, class) = *rng.pick(&[
        ("Other Folded", "action_before_folded"),
        ("Folded Other", "folded_before_action"),
        ("Folded", "folded_alone"),
        ("Other", "action_alone"),
        ("Other Taut", "action_beside_tautology"),
    ]);
    let body = format!(
        r"VARIABLE x
Init == x = 0
Next == x < {end} /\ x' = x + 1
Spec == Init /\ [][Next]_x
Folded == {folded}
Other == <><<x' = x + 1>>_x
Taut == IF TRUE THEN TRUE ELSE <>FALSE
"
    );
    TextSpec {
        module: wrap("", &body),
        cfg: format!("SPECIFICATION Spec\nPROPERTY {props}\nCHECK_DEADLOCK FALSE\n"),
        features: BTreeSet::from(["temporal", "folded_beside_action", class]),
    }
}

// full liveness graphs need serial expansion. These state and action properties
// instead complete several wide levels before a possible failure on the last one
fn wide_temporal(rng: &mut Rng) -> TextSpec {
    let width = wide_width(rng);
    let target = if rng.chance(1, 2) {
        rng.range(1, width)
    } else {
        width + 1
    };
    let (feature, property) = *rng.pick(&[
        ("wide_state", "[](layer = 4 => x # Target)"),
        ("wide_action", "[][layer' = 4 => x' # Target]_<<layer, x>>"),
    ]);
    let mut case = layered_search(
        width,
        "",
        &format!(
            r"Start == x \in 1..Width
Step(i) == Move(i)
Target == {target}
Prop == {property}"
        ),
        "PROPERTY Prop\n",
        feature,
    );
    case.features.insert("temporal");
    case
}

/// Temporal properties covering phase/classification parity (`L :: []P` vs `[]P`, `[][](P)`,
/// `[](~<>(P))`, `~<>(P)`, `[](~[]~(P))`, `<>[]P`, `[]<>P`, `P ~> Q`), constant-folding
/// `IF` branches and boolean absorption with undefined atoms, nested `IF`s with temporal
/// arms, fairness inside a property, constant quantifiers, constant parts that raise,
/// labels, particle short circuits, initial error traces, fairness subscript errors,
/// register order, equal sets with different representations, a constant operand that raises
/// where a Boolean fold would short-circuit it, written in place, behind a name or under a
/// bound variable, a step atom over a recursive function read in both arms of an `IF`, the
/// liveness step's prints after a stop beside a printing ALIAS and POSTCONDITION, a particle
/// short circuit on reached states under a VIEW, a safety hit before another solution, the
/// recovery a printing ALIAS interleaves with on a lasso, a safety hit and a liveness error,
/// and a printing Next a safety-temporal check runs again on a state it revisits, beside
/// `Next` and `Inv` evaluation errors
fn temporal_spec(rng: &mut Rng) -> TextSpec {
    if draw_boundary(rng) {
        let width = fork_width(rng);
        let fairness = rng.pick(&["WF", "SF"]);
        let action = rng.pick(&[r"Fork /\ x' = x + 1", r"x' = x + 1 /\ Fork"]);
        return TextSpec {
            module: wrap(
                "",
                &format!(
                    r"VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Fork == \A i \in 1..{width} : (TRUE \/ TRUE)
Step == x < 2 /\ {action}
Spec == Init /\ [][Next]_x /\ {fairness}_x(Step)
Live == <>(x = 2)
"
                ),
            ),
            cfg: "SPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n".into(),
            features: BTreeSet::from(["temporal", "packed_fairness"]),
        };
    }
    if rng.clone().below(24) == 5 {
        rng.next_u64();
        return folded_beside_action(rng);
    }
    if rng.clone().below(24) == 11 {
        rng.next_u64();
        let formula = rng.pick(&[
            "LET P(v) == <>(x = v) IN []Apply(P, 1)",
            "LET P(v) == x = v IN <>Apply(P, 1)",
            "LET P(v) == <>(x = v) IN <>Apply(P, 1)",
            "LET RECURSIVE P(_) P(v) == IF v = 0 THEN x = 1 ELSE P(v-1) IN <>Apply(P, 1)",
        ]);
        return TextSpec {
            module: wrap(
                "",
                &format!(
                    "VARIABLE x\nInit == x = 0\nNext == x' = 1\nApply(Op(_), v) == Op(v)\nProp == {formula}\n"
                ),
            ),
            cfg: "INIT Init\nNEXT Next\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n".into(),
            features: BTreeSet::from(["temporal", "higher_order_let"]),
        };
    }
    let mut features = BTreeSet::from(["temporal"]);
    if rng.chance(1, 6) {
        if rng.chance(1, 12) {
            // a fair counter cannot loop before its bound, even if the view repeats
            features.insert("view_cycle_closure");
            let modulus = rng.pick(&[1, 2, 3]);
            let property = rng.pick(&["<>[](x = 2)", "[]<>(x = 0)"]);
            let body = format!(
                r"VARIABLE x
Init == x = 0
Next == x' = IF x < 2 THEN x + 1 ELSE x
Spec == Init /\ [][Next]_x /\ WF_x(Next)
V == x % {modulus}
Prop == {property}
"
            );
            return TextSpec {
                module: wrap("", &body),
                cfg: "SPECIFICATION Spec\nVIEW V\nPROPERTY Prop\n".into(),
                features,
            };
        }
        if rng.chance(1, 2) {
            // keep these checks free of other failures that can stop the search first
            const BROKEN: &str = r#"x' = 1 \/ (PrintT("NEXT_ERR") /\ x' = 1 \div 0)"#;
            const REGISTER: &str = r"0 /\ TLCSet(1,0)";
            let (init, next, prop, view, feature) = *rng.pick(&[
                (REGISTER, "x' = 1", r#"<>[][IF x' = x THEN PrintT("stutter") ELSE (1 \div 0 = 0)]_x"#, false, "print_before_fault"),
                (REGISTER, "x' = 1", r#"<>[][IF x' = x THEN (PrintT("PRINT_A") /\ Assert(FALSE,"A")) ELSE (PrintT("PRINT_B") /\ Assert(FALSE,"B"))]_x"#, false, "printing_faults"),
                (REGISTER, "x' = 1", r"<>[][IF x' = x THEN (TLCSet(1,1) /\ (1 \div 0 = 0)) ELSE 1 \div 0 = 0]_x", false, "failing_writes"),
                (REGISTER, "x' = x", r"<>[][x' = x /\ PrintT(TLCGet(1)) /\ TLCSet(1,TLCGet(1)+1) /\ (1 \div 0 = 0)]_x", false, "retry_increment"),
                ("0", "x' = 1", r#"<>(Cardinality({x, "a"}) = 1)"#, false, "initial_method"),
                ("0", r"IF x = 0 THEN x' = 1 ELSE x' = 1 \div 0", "~<>(x = 0)", true, "view_safety_before_next"),
                ("0", "x' = 1", r"~<>(x = 0) /\ []<>(1 \div x = 0)", true, "view_safety_before_fault"),
                ("{2}", "x' = 2..2", r#"[][](ToString(x) = "{2}")"#, true, "view_set_representation"),
                ("0", BROKEN, r"(~<>(x = 0)) /\ ([]<>(1 \div x = 0))", false, "next_safety_first"),
                ("0", BROKEN, r"([]<>(1 \div x = 0)) /\ (~<>(x = 0))", false, "next_fault_first"),
                (
                    "0",
                    "x' = 1",
                    r"<>(x = 0) \/ <>(Bad = 1)",
                    false, "particle_short_circuit",
                ),
                ("0", "x' = 1", "WF_Bad(Off)", false, "disabled_weak_subscript"),
                ("0", "x' = 1", "WF_Bad(A)", false, "enabled_weak_subscript"),
                ("0", "x' = 1", "SF_Bad(Off)", false, "disabled_strong_subscript"),
                (
                    "0",
                    "x' = 1",
                    r"<>((CHOOSE i \in {x} : i # x) = 1)",
                    false, "initial_choose",
                ),
                ("0", "x' = 1", "<>([a |-> x].b = 1)", false, "initial_field"),
                ("0", "x' = 1", "<>(Bad = 1)", false, "initial_division"),
                (
                    "0",
                    "x' = 1",
                    "<>(Head(IF x = 0 THEN <<>> ELSE <<x>>) = 1)",
                    false, "initial_head",
                ),
                ("0", "x' = 1", r#"<>Assert(x # 0,"bad")"#, false, "initial_assert"),
                (
                    r"0 /\ TLCSet(1,0)",
                    "x' = 1",
                    r"<>[][IF x' = x THEN TLCSet(1,1) ELSE (TLCGet(1) = 1 \/ 1 \div 0 = 0)]_x",
                    false, "successor_register_order",
                ),
                (
                    "{2}",
                    "x' = 2..2",
                    r#"[][](ToString(x) = "{2}")"#,
                    false, "safety_set_representation",
                ),
                // building the tableau evaluates a constant operand a fold would skip (TLC
                // exits 255 before Init), but not one behind a name or a bound variable
                ("0", "x' = 1", r"<>(TRUE \/ 1 \div 0 = 0)", false, "short_circuit_constant_operand"),
                ("0", "x' = 1", "<>D", false, "short_circuit_named_operand"),
                (
                    "0",
                    "x' = 1",
                    r"<>(\A i \in {1} : TRUE \/ i \div 0 = 0)",
                    false, "short_circuit_bound_operand",
                ),
                // the liveness step after a stop prints after the trace, its ALIAS rows and the
                // POSTCONDITIONs' output, and before the replay of Next for its call stack
                (
                    "0",
                    r#"PrintT("NEXT") /\ x' = 1"#,
                    r#"<>[](PrintT(<<"LIVE", x>>))"#,
                    false, "stop_prints_after_finalizers",
                ),
                (
                    "0",
                    r#"PrintT("STEP") /\ IF x = 1 THEN PrintT("ERR") /\ x' = 1 \div 0 ELSE x' = 1"#,
                    r#"<>[](PrintT(<<"LIVE", x>>))"#,
                    false, "stop_prints_before_replay",
                ),
                // a particle that stops at a false literal leaves the rest untested on the
                // state a step reaches under a VIEW
                ("0", r"x' = (x + 1) % 3", r"<>(x = 1 /\ <>(x = 2))", true, "view_reached_short_circuit"),
                // TLC runs every solution of the liveness step before it reports a safety hit
                ("0", "x' = 1", r"(~<>(x = 0)) /\ (<>[](x = 1))", false, "safety_hit_then_solution"),
                // TLC recovers a counterexample's states between its ALIAS rows, prints a
                // safety hit's and a liveness error's trace with the same schedule and runs
                // Next again on a state its safety-temporal checker revisits
                (
                    "0",
                    r#"PrintT(<<"N", x>>) /\ x' = IF x < 3 THEN x + 1 ELSE 2"#,
                    "<>[](x = 2)",
                    false, "lasso_alias_recovery",
                ),
                (
                    "0",
                    r#"PrintT(<<"N", x>>) /\ x' = (x + 1) % 4"#,
                    r"(~<>(x = 2)) /\ (<>[](x = 1))",
                    false, "safety_hit_alias_recovery",
                ),
                (
                    "0",
                    r#"PrintT(<<"N", x>>) /\ x' = (x + 1) % 3"#,
                    r"[](x = 1 => [](x # 5))",
                    false, "safety_revisit_next",
                ),
                (
                    "0",
                    r#"PrintT(<<"N", x>>) /\ x' = (x + 1) % 3"#,
                    r"[]<>(1 \div (x - 2) = 0 \/ TRUE)",
                    false, "liveness_error_alias_recovery",
                ),
            ]);
            features.insert(feature);
            // a printing ALIAS and POSTCONDITION, the first beside a false invariant
            const FINALIZERS: &str = "Al == [x |-> x, p |-> PrintT(<<\"ALIAS\", x>>)]\n\
                                      Post == PrintT(<<\"POST\", TLCGet(\"stats\").distinct>>)\n";
            let (named, finalized) = match feature {
                "short_circuit_named_operand" => ("D == TRUE \\/ 1 \\div 0 = 0\n".into(), ""),
                "stop_prints_after_finalizers" => (
                    format!("Inv == x = 0\n{FINALIZERS}"),
                    "INVARIANT Inv\nALIAS Al\nPOSTCONDITION Post\n",
                ),
                "stop_prints_before_replay"
                | "lasso_alias_recovery"
                | "safety_hit_alias_recovery"
                | "liveness_error_alias_recovery" => {
                    (FINALIZERS.into(), "ALIAS Al\nPOSTCONDITION Post\n")
                }
                _ => (String::new(), ""),
            };
            let body = format!(
                r"VARIABLE x
Init == x = {init}
Next == {next}
V == x
A == x' = 1
Off == FALSE /\ A
Bad == 1 \div x
{named}Prop == {prop}
"
            );
            let view = if view { "VIEW V\n" } else { "" };
            return TextSpec {
                module: wrap("", &body),
                cfg: format!("INIT Init\nNEXT Next\nPROPERTY Prop\n{view}{finalized}"),
                features,
            };
        }
        let (startup, prop, feature) = *rng.pick(&[
            ("ASSUME FALSE", r"TRUE \/ <>(x = 1)", "fold_before_assume"),
            (
                "ASSUME FALSE",
                r"\A i \in {} : x = i",
                "empty_before_assume",
            ),
            ("ASSUME FALSE", "L :: [][x' = 0]_x", "action_before_assume"),
            ("", r"TRUE \/ <>(x = 1)", "fold_only"),
            (
                "",
                r"(TRUE \/ <>(x = 1)) /\ [][x' = 0]_x",
                "fold_with_action",
            ),
            (
                "",
                r"(TRUE \/ <>(x = 1)) /\ <>(x = 1)",
                "fold_with_liveness",
            ),
        ]);
        features.insert(feature);
        let spec = if rng.chance(1, 2) {
            features.insert("spec_let_next");
            r"LET LocalNext == Next IN Init /\ [][LocalNext]_x"
        } else {
            r"Init /\ [][Next]_x"
        };
        let body = format!(
            r"VARIABLE x
{startup}
Init == x = 0
Next == x' = 1
Spec == {spec}
Prop == {prop}
"
        );
        return TextSpec {
            module: wrap("", &body),
            cfg: "SPECIFICATION Spec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n".into(),
            features,
        };
    }
    let m = rng.range(3, 4);
    let mut body = String::new();
    let _ = writeln!(body, "VARIABLES x");
    let _ = writeln!(body, "vars == <<x>>");
    let _ = writeln!(body, "Init == x = 0");

    let (next, next_feat) = match rng.below(10) {
        0..=4 => (format!("x' = (x + 1) % {m}"), "next_cycle"),
        5..=6 => (format!("x' = (x + 1) % {m} \\/ x' = x"), "next_stutter"),
        7 => ("CASE x = 0 -> x' = 1".to_string(), "next_case_err"),
        8 => (
            format!("IF x = 1 THEN x' = 1 % 0 ELSE x' = (x + 1) % {m}"),
            "next_mod0_err",
        ),
        _ => (
            format!("IF x = 2 THEN x' = 1 \\div 0 ELSE x' = (x + 1) % {m}"),
            "next_div0_err",
        ),
    };
    features.insert(next_feat);
    let _ = writeln!(body, "Next == {next}");

    let weak = rng.chance(1, 3);

    let (inv, inv_feat) = match rng.below(10) {
        0..=5 => (format!("x < {}", m + 1), "inv_ok"),
        6..=7 => (
            "IF x = 2 THEN <<1>>[2] = 1 ELSE TRUE".to_string(),
            "inv_seq_oob",
        ),
        8 => ("IF x = 2 THEN 1 % 0 = 1 ELSE TRUE".to_string(), "inv_mod0"),
        _ => ("x # 2".to_string(), "inv_fail_late"),
    };
    features.insert(inv_feat);
    let _ = writeln!(body, "Inv == {inv}");

    let hit = if rng.chance(2, 3) { 1 } else { m };
    // a constant part TLC evaluates once as it builds the tableau, which raises there
    let raise = *rng.pick(&["1 \\div 0", "1 % 0", "<<1>>[2]"]);
    let (prop, prop_feat) = match rng.below(32) {
        0 => (format!("[](x # {hit})"), "box"),
        1 => (format!("L :: [](x # {hit})"), "labeled_box"),
        2 => (format!("[][](x # {hit})"), "nested_box"),
        3 => (format!("[](~<>(x = {hit}))"), "box_not_dia"),
        4 => (format!("~<>(x = {hit})"), "not_dia"),
        5 => (format!("[](~[]~(x = {hit}))"), "box_not_box_not"),
        6 => (format!("<>[] (x = {hit})"), "dia_box"),
        7 => (format!("[]<> (x = {hit})"), "box_dia"),
        8 => (format!("(x = 0) ~> (x = {hit})"), "leads_to"),
        9..=11 => {
            let (cond, cond_feat) = match rng.below(4) {
                0 => ("1 = x % x", "cond_mod_zero"),
                1 => ("<<1>>[2] = 1", "cond_seq_oob"),
                2 => ("<<x>>[2] = 1", "cond_state_seq_oob"),
                _ => ("x = 0", "cond_defined"),
            };
            features.insert(cond_feat);
            let (a, b, fold_feat) = if rng.chance(1, 2) {
                let (a, b) = *rng.pick(&[
                    ("<>FALSE", "FALSE"),
                    ("<>FALSE", "[]FALSE"),
                    ("[](TRUE ~> FALSE)", "<>FALSE"),
                    ("[]FALSE", "FALSE"),
                    ("[](TRUE ~> FALSE)", "[]FALSE"),
                ]);
                (a, b, "if_fold_false")
            } else {
                let (a, b) =
                    *rng.pick(&[("[]TRUE", "TRUE"), ("<>TRUE", "TRUE"), ("<>TRUE", "[]TRUE")]);
                (a, b, "if_fold_true")
            };
            let expr = format!("IF {cond} THEN {a} ELSE {b}");
            if rng.chance(1, 3) {
                features.insert("wrapped_if");
                (format!("[]({expr})"), fold_feat)
            } else {
                (expr, fold_feat)
            }
        }
        15 => {
            // the outer guard reads the state, so TLC builds both arms, the inner IF's
            // temporal arms included
            let (cond, cond_feat) = *rng.pick(&[
                ("<<x>>[2] = 1", "cond_state_seq_oob"),
                ("x = 1", "cond_defined"),
                ("1 = x % x", "cond_mod_zero"),
            ]);
            features.insert(cond_feat);
            (
                format!(
                    "IF x = 0 THEN (IF {cond} THEN [](x # {hit}) ELSE <>(x = {hit})) ELSE []<>(x = 0)"
                ),
                "nested_if_temporal",
            )
        }
        12..=13 => {
            // a step atom over a recursive function that reads the level below in both arms
            // of its IF, then raises outside h's domain and by a division by zero on the same
            // state, in either order: TLC reports the first that raises
            let (a, b) = if rng.chance(1, 2) {
                ("h[x]", "6 \\div x")
            } else {
                ("6 \\div x", "h[x]")
            };
            let n = rng.range(2, 6);
            let _ = writeln!(body, "h == [k \\in 1..{m} |-> k]");
            let _ = writeln!(
                body,
                "f[i \\in 0..{n}] == IF i = 0 THEN 0 ELSE IF x = i % {m} THEN f[i - 1] ELSE (f[i - 1] + {a} + {b}) % 7"
            );
            (
                format!("[][f[{n}]' \\in 0..6]_vars"),
                "step_recursion_both_arms",
            )
        }
        16 => {
            let atom = *rng.pick(&["<<x>>[2] = 1", "1 = x % x", "x = 0"]);
            (format!("({atom}) ~> (x = {hit})"), "leads_to_atom")
        }
        17..=18 => match rng.below(4) {
            0 => (
                format!("WF_vars(Next) => []<>(x = {hit})"),
                "wf_in_property",
            ),
            1 => (format!("SF_vars(Next) => <>(x = {hit})"), "sf_in_property"),
            2 => (
                format!("WF_<<x, {raise}>>(Next) => <>(x = {hit})"),
                "fair_raising_subscript",
            ),
            _ => (
                format!(
                    "\\A i \\in 0..{} : WF_vars(x = i /\\ Next) => <>(x = {hit})",
                    m - 1
                ),
                "wf_under_forall",
            ),
        },
        19..=20 => match rng.below(3) {
            0 => (
                format!("\\A i \\in 0..{} : (x = i) ~> (x = (i + 1) % {m})", m - 1),
                "const_forall",
            ),
            1 => (
                format!("\\E i \\in {hit}..{hit} : <>(x = i)"),
                "const_exists",
            ),
            _ => ("\\A i \\in {} : <>(x = i)".to_string(), "forall_empty"),
        },
        21..=23 => match rng.below(5) {
            0 => (format!("({raise} = 1) \\/ <>(x = {hit})"), "const_raise_or"),
            1 => (
                format!("[](x # {hit} \\/ {raise} = 1)"),
                "const_raise_in_box",
            ),
            2 => (
                format!("IF {raise} = 1 THEN [](x # {hit}) ELSE <>(x = {hit})"),
                "const_raise_guard",
            ),
            3 => (
                format!("<>(x = {hit} /\\ {raise} = 1)"),
                "const_raise_in_dia",
            ),
            _ => (
                format!("[]((x = {hit}) => ({raise} = 1 \\/ <>(x = 0)))"),
                "const_raise_under_box",
            ),
        },
        24..=26 => match rng.below(3) {
            0 => (format!("L :: <>(x = {hit})"), "labeled_dia"),
            1 => (
                format!("(A :: [](x # {hit})) /\\ (B :: <>(x = 0))"),
                "labeled_conjuncts",
            ),
            _ => (format!("L :: ((x = 0) ~> (x = {hit}))"), "labeled_leads_to"),
        },
        27 => (
            format!("[][x' = x]_vars /\\ <>(x = {hit})"),
            "mixed_step_eventuality",
        ),
        28 => (
            "<>(1 \\div 0 = 0)".to_string(),
            "assumption_before_property",
        ),
        29 => (
            r"[][\E i \in 1..(x' + 300) : i = 1 \/ 1 \div (i - 2) = 0]_x".to_string(),
            "step_range_quantifier",
        ),
        _ => {
            let (atom, atom_feat) = match rng.below(4) {
                0 => ("1 = x % x", "atom_mod_zero"),
                1 => ("<<x>>[2] = 1", "atom_state_seq_oob"),
                2 => ("<<1>>[2] = 1", "atom_seq_oob"),
                _ => ("x = 0", "atom_defined"),
            };
            features.insert(atom_feat);
            match rng.below(6) {
                0 => (format!("({atom}) /\\ <>FALSE"), "and_absorb_false"),
                1 => (format!("({atom}) \\/ <>TRUE"), "or_absorb_true"),
                2 => (
                    format!("({atom}) /\\ [](TRUE ~> FALSE)"),
                    "and_absorb_leads_false",
                ),
                3 => (format!("({atom}) \\/ []TRUE"), "or_absorb_box_true"),
                4 => (format!("[](({atom}) /\\ <>FALSE)"), "box_and_absorb_false"),
                _ => (format!("[](({atom}) \\/ <>TRUE)"), "box_or_absorb_true"),
            }
        }
    };
    features.insert(prop_feat);
    let _ = writeln!(body, "Prop == {prop}");

    // fairness over an action whose ENABLED raises on the one state its CASE has no arm for,
    // where Next may raise too: TLC's liveness step evaluates it on every state it expands,
    // one an error stopped included. Drawn last, so the draws before it are the seed's own
    let fairness = if prop_feat == "assumption_before_property" {
        " /\\ WF_vars(Next) /\\ SF_vars(Next) /\\ <>(<<1>>[2] = 0)".to_string()
    } else if weak {
        features.insert("weak_fairness");
        " /\\ WF_vars(Next)".to_string()
    } else {
        let raising = match rng.below(4) {
            0 => Some(("WF", "wf_raising_enabled")),
            1 => Some(("SF", "sf_raising_enabled")),
            _ => None,
        };
        match raising {
            Some((kind, feat)) => {
                features.insert(feat);
                let _ = writeln!(body, "Fair == CASE x # {} -> x' = 0", rng.range(1, 2));
                format!(" /\\ {kind}_vars(Fair)")
            }
            None => String::new(),
        }
    };
    // keep the established temporal mix, including its seed sequence, for ordinary cases
    let extra = match rng.below(32) {
        0 => {
            features.insert("numeric_init_conjunct");
            " /\\ 1"
        }
        1 => {
            features.insert("numeric_spec_constant");
            body.push_str("Number == 1 + 1\n");
            " /\\ Number"
        }
        2 => {
            features.insert("startup_draw_replay");
            body.push_str("Draw == RandomElement(1..1000)\nOther == RandomElement(1001..2000)\nChoice == RandomElement(SUBSET {1, 2})\nASSUME TLCSet(1, <<Draw, Other, Choice>>)\nAfter == TLCGet(1) = <<Draw, Other, Choice>>\n");
            ""
        }
        3 => {
            features.insert("fingerprint_product_bound");
            return TextSpec {
                module: wrap(
                    "",
                    "VARIABLE x\nInit == x = (1..1001) \\X (1..1000)\nNext == UNCHANGED x\n",
                ),
                cfg: "INIT Init\nNEXT Next\n".into(),
                features,
            };
        }
        4 => {
            features.insert("instance_draw_order");
            return TextSpec {
                module: wrap(
                    "",
                    "---- MODULE Picks ----\nCONSTANT K\nL == RandomElement(1..K)\n====\nVARIABLE x\nB == RandomElement(1..1000)\nI == INSTANCE Picks WITH K <- 1000\nC == RandomElement(1..1000)\nInit == x = <<B, I!L, C>>\nNext == UNCHANGED x\nInv == x = <<B, I!L, C>>\n",
                ),
                cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\n".into(),
                features,
            };
        }
        5 => {
            features.insert("random_element_domain");
            return TextSpec {
                module: wrap(
                    "",
                    "ASSUME\n  /\\ ToString(DOMAIN RandomElement([1..2 -> {0}])) = \"{1, 2}\"\n  /\\ ToString(DOMAIN (RandomElement([a: [1..2 -> {0}]])).a) = \"{1, 2}\"\n  /\\ ToString(RandomElement([b: {1}, a: {2}])) = \"[a |-> 2, b |-> 1]\"\n  /\\ ToString(DOMAIN RandomElement([1..2 -> {0}] \\cup [1..2 -> {1}])) = \"1..2\"\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n",
                ),
                cfg: "INIT Init\nNEXT Next\n".into(),
                features,
            };
        }
        6 => {
            features.insert("print_int_set_form");
            return TextSpec {
                module: wrap(
                    "",
                    "VARIABLE x\nInit == x = 0\nNext == x' = 1 - x /\\ PrintT(DOMAIN <<x, 2>>) /\\ PrintT(1..2) /\\ PrintT({1, 2})\n",
                ),
                cfg: "INIT Init\nNEXT Next\n".into(),
                features,
            };
        }
        7 => {
            features.insert("typeok_probe_init_print");
            return TextSpec {
                module: wrap(
                    "",
                    "VARIABLES x, y\nTypeOK == x \\in UNION {[1..n -> {1}] : n \\in 0..2} /\\ y \\in 0..1\nInit == x = <<1>> /\\ y = 0 /\\ PrintT(\"init_probe\")\nNext == y' = 1 - y /\\ UNCHANGED x\n",
                ),
                cfg: "INIT Init\nNEXT Next\nINVARIANT TypeOK\n".into(),
                features,
            };
        }
        _ => "",
    };
    let _ = writeln!(body, "Spec == Init /\\ [][Next]_vars{fairness}{extra}");
    let post = if features.contains("startup_draw_replay") {
        "POSTCONDITION After\n"
    } else {
        ""
    };

    TextSpec {
        module: wrap("", &body),
        cfg: format!(
            "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n{post}"
        ),
        features,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::HashMap;
    use std::path::PathBuf;
    use warpspec_syntax::cfg::{self, Constant};
    use warpspec_syntax::{Library, Snapshot};

    /// Preload the bundled module directories into an in-memory library in the same search order
    /// as `Library::new(dirs)`, so repeated SANY checks never re-stat or re-read those files.
    fn in_memory_library(dirs: &[PathBuf]) -> Library {
        let mut library = Library::with_path(Vec::new());
        for dir in dirs {
            let mut entries: Vec<_> = std::fs::read_dir(dir)
                .unwrap()
                .map(|entry| entry.unwrap().path())
                .filter(|path| path.extension().and_then(|e| e.to_str()) == Some("tla"))
                .collect();
            entries.sort();
            for path in entries {
                let stem = path.file_stem().unwrap().to_str().unwrap().to_owned();
                let text = std::fs::read_to_string(&path).unwrap();
                library = library.with_module(stem, text);
            }
        }
        library
    }

    enum CheckOutcome {
        SanyRejected(String),
        CfgError(String),
        Missing(Vec<String>),
    }

    struct CfgCheck<'a> {
        idx: usize,
        cfg: &'a str,
        values: bool,
    }

    struct ModuleGroup<'a> {
        module: &'a str,
        checks: Vec<CfgCheck<'a>>,
    }

    /// Check one unique module text and every `(cfg, values)` paired with it against SANY's
    /// resolved root scope in memory.
    fn check_module_group(group: &ModuleGroup<'_>, library: &Library) -> Vec<CheckOutcome> {
        let path = PathBuf::from(format!("{MODULE}.tla"));
        let checked =
            Snapshot::recorded(&path, [(path.as_path(), group.module.as_bytes())]).check(library);
        if !checked.accepted() {
            let msg = format!("SANY rejects\n{}\n{:?}", group.module, checked.errors());
            return (0..group.checks.len())
                .map(|_| CheckOutcome::SanyRejected(msg.clone()))
                .collect();
        }
        let spec = checked.spec().expect("an accepted spec resolves");
        let root = spec.root();
        let cfg_name = format!("{MODULE}.cfg");
        group
            .checks
            .iter()
            .map(|check| {
                let cfg = match cfg::parse(&cfg_name, check.cfg) {
                    Ok(cfg) => cfg,
                    Err(err) => return CheckOutcome::CfgError(format!("the cfg parses: {err:?}")),
                };
                let fields = [
                    &cfg.specification,
                    &cfg.init,
                    &cfg.next,
                    &cfg.symmetry,
                    &cfg.view,
                    &cfg.alias,
                ]
                .into_iter()
                .flatten()
                .chain(&cfg.invariants)
                .chain(&cfg.properties)
                .chain(&cfg.constraints)
                .chain(&cfg.action_constraints)
                .chain(&cfg.postconditions)
                .chain(&cfg.possible);
                let constants = cfg.constants.iter().filter_map(|k| match k {
                    // a built-in constant names no symbol of the root's scope
                    Constant::Replace { by, .. }
                        if matches!(by.as_str(), "STRING" | "BOOLEAN" | "TRUE" | "FALSE") =>
                    {
                        None
                    }
                    Constant::Replace { by, .. } => Some(by),
                    Constant::Value {
                        name, module: None, ..
                    }
                    | Constant::Point {
                        name, module: None, ..
                    } if check.values => Some(name),
                    Constant::Value { .. } | Constant::Point { .. } => None,
                });
                let missing = fields
                    // TLC's root table holds its built-in constants, which a cfg field may name
                    .filter(|n| !matches!(n.as_str(), "STRING" | "BOOLEAN" | "TRUE" | "FALSE"))
                    .chain(constants)
                    .filter(|n| root.symbol(n.as_str()).is_none())
                    .map(|n| n.as_str().to_owned())
                    .collect();
                CheckOutcome::Missing(missing)
            })
            .collect()
    }

    #[test]
    fn adversarial_campaigns_include_each_named_family_once() {
        let mut families = BTreeSet::new();
        for template in Template::ADVERSARIAL {
            assert!(families.insert(template), "duplicate {template:?}");
            assert_eq!(Template::from_str(template.label(), false), Ok(template));
        }
        let expected = Template::value_variants()
            .iter()
            .copied()
            .filter(|t| !matches!(t, Template::Random | Template::Community))
            .collect::<BTreeSet<_>>();
        assert_eq!(families, expected);
        assert_eq!(
            Template::QueryOverflow.default_checks(),
            [Check::ContinueTlc]
        );
    }

    #[test]
    fn a_seed_names_one_case_per_template() {
        for t in Template::ADVERSARIAL
            .into_iter()
            .chain([Template::Community])
        {
            let a = t.generate(7).unwrap();
            assert_eq!(a, t.generate(7).unwrap(), "{}", t.label());
            let distinct: BTreeSet<String> =
                (0..50).map(|s| t.generate(s).unwrap().module).collect();
            assert!(
                distinct.len() > 25,
                "{}: {} cases",
                t.label(),
                distinct.len()
            );
        }
        assert_eq!(Template::Random.generate(7), None);
    }

    #[test]
    fn ordinary_widths_survive_boundary_sampling() {
        for template in [Template::BagQueries, Template::InitOrder] {
            let widths: BTreeSet<u64> = (0..128)
                .filter_map(|seed| {
                    template
                        .generate(seed)
                        .unwrap()
                        .module
                        .lines()
                        .find_map(|line| line.strip_prefix("N == ").map(|n| n.parse().unwrap()))
                })
                .collect();
            assert_eq!(widths, (2..=12).collect(), "{template:?}");
        }
    }

    #[test]
    fn override_campaigns_keep_function_updates_and_extended_cases() {
        let template = Template::Override;
        for campaign in [0, 501, 7919, u64::MAX] {
            let mut functions = 0;
            for index in 0..25 {
                let seed = template.case_seed(campaign, index);
                let case = template.generate(seed).unwrap();
                if case.features.contains("function_only") {
                    functions += 1;
                    assert!(
                        case.features.contains("int_keys") || case.features.contains("string_keys")
                    );
                    assert!(case.module.contains("DOMAIN f"));
                    assert!(!case.module.contains("INSTANCE Bags"));
                }
            }
            assert_eq!(functions, 17);
        }
    }

    #[test]
    fn worker_campaigns_keep_wide_and_original_cases() {
        for (template, feature) in [
            (Template::InitOrder, "wide_init"),
            (Template::Multiplicity, "argument_paths"),
            (Template::BagQueries, "malformed_bag_to_set"),
        ] {
            let wide: Vec<_> = (0..25)
                .filter(|&index| {
                    let seed = template.case_seed(7919, index);
                    let case = template.generate(seed).unwrap();
                    assert_eq!(template.is_wide(seed), case.features.contains(feature));
                    template.is_wide(seed)
                })
                .collect();
            assert_eq!(wide, [3, 11, 19]);
        }
    }

    #[test]
    fn temporal_campaigns_include_wide_frontiers_at_fixed_indices() {
        for campaign in [42, 100, 15838, 31676, 55433, 10891816] {
            let wide: Vec<_> = (0..25)
                .filter(|&index| {
                    let seed = Template::Temporal.case_seed(campaign, index);
                    let case = Template::Temporal.generate(seed).unwrap();
                    case.features.contains("wide_state") || case.features.contains("wide_action")
                })
                .collect();
            assert_eq!(wide, [3, 7, 11, 15, 19, 23]);
        }
    }

    #[test]
    fn tlcget_campaigns_include_stateless_wide_searches_at_fixed_indices() {
        for campaign in [1, 7, 42, 100, 15838] {
            let template = Template::TlcgetKey;
            let wide: Vec<_> = (0..200)
                .filter(|&index| {
                    let case = template
                        .generate(template.case_seed(campaign, index))
                        .unwrap();
                    if !case.features.contains("wide_stats") {
                        return false;
                    }
                    assert!(case.module.contains(r#"TLCGet("stats").distinct"#));
                    assert!(!case.module.contains("TLCSet"));
                    true
                })
                .collect();
            assert_eq!(wide, (0..200).step_by(4).collect::<Vec<_>>());
            let nightly: BTreeSet<_> = (0..25)
                .flat_map(|index| {
                    template
                        .generate(template.case_seed(campaign, index))
                        .unwrap()
                        .features
                })
                .collect();
            for feature in ["recovery_register", "overflow_before_exit", "cached_exit"] {
                assert!(nightly.contains(feature), "{campaign}: missing {feature}");
            }
            assert!(nightly.iter().any(|feature| feature.starts_with("key_")));
        }
    }

    #[test]
    fn every_cfg_name_is_defined_in_its_module() {
        let modules = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../crates/modules");
        let library = in_memory_library(&[
            modules.join("CommunityModules"),
            modules.join("tlapm"),
            modules.join("tla2tools"),
        ]);
        let mut cases = Vec::new();
        for t in Template::ADVERSARIAL
            .into_iter()
            .chain([Template::Community])
        {
            for seed in 0..300 {
                let c = t.generate(seed).unwrap();
                // the module override cases give values to names the root may lack on purpose
                let values = t != Template::ModuleOverrides;
                cases.push((t, seed, c, values));
            }
        }
        let mut groups: Vec<ModuleGroup<'_>> = Vec::new();
        let mut by_module: HashMap<&str, usize> = HashMap::new();
        for (idx, (_, _, c, values)) in cases.iter().enumerate() {
            let group_id = *by_module.entry(c.module.as_str()).or_insert_with(|| {
                let id = groups.len();
                groups.push(ModuleGroup {
                    module: c.module.as_str(),
                    checks: Vec::new(),
                });
                id
            });
            groups[group_id].checks.push(CfgCheck {
                idx,
                cfg: c.cfg.as_str(),
                values: *values,
            });
        }
        use rayon::prelude::*;
        let group_outcomes: Vec<Vec<CheckOutcome>> = groups
            .par_iter()
            .map(|group| check_module_group(group, &library))
            .collect();
        let mut outcomes: Vec<Option<CheckOutcome>> = (0..cases.len()).map(|_| None).collect();
        for (group, results) in groups.iter().zip(group_outcomes) {
            for (check, outcome) in group.checks.iter().zip(results) {
                outcomes[check.idx] = Some(outcome);
            }
        }
        for ((t, seed, c, _), outcome) in cases.iter().zip(outcomes) {
            assert!(
                c.module.starts_with("---- MODULE Fuzz ----\n"),
                "{}",
                c.module
            );
            assert!(c.module.ends_with("====\n"), "{}", c.module);
            match outcome.expect("every generated case is checked") {
                CheckOutcome::SanyRejected(msg) | CheckOutcome::CfgError(msg) => panic!("{msg}"),
                CheckOutcome::Missing(missing) => assert!(
                    missing.is_empty(),
                    "{} seed {seed}: {missing:?} undefined\n{}\n{}",
                    t.label(),
                    c.module,
                    c.cfg
                ),
            }
        }
    }

    #[test]
    fn each_template_reaches_its_bug_class() {
        let features = |t: Template| -> BTreeSet<&'static str> {
            // the override cases also split on the key class, domain size and value range, and
            // the multiplicity cases pick one of many held or shared unions only one time in 8
            let seeds = match t {
                Template::Override => 8192,
                Template::ModuleOverrides
                | Template::Temporal
                | Template::TlcgetKey
                | Template::Multiplicity
                | Template::Symmetry
                | Template::LazyFunction
                | Template::Subseq
                | Template::RuntimeClassSet
                | Template::SetQuantifier => 2048,
                _ => 200,
            };
            (0..seeds)
                .flat_map(|s| t.generate(s).unwrap().features)
                .collect()
        };
        assert_eq!(
            features(Template::ModuleOverrides),
            BTreeSet::from([
                "scoped_function",
                "callback_fallback",
                "configured_draw",
                "instance_operator",
                "nested_module",
                "inherited_extends",
                "inherited_instance",
                "formal_parameter",
                "instance_parameter",
                "implicit_substitution",
                "explicit_substitution",
                "shared_import",
                "local_import",
                "missing_root",
                "visible_root",
                "negative_membership",
                "positive_membership",
                "infix_symbol",
                "scoped_symbol",
                "unscoped_symbol",
                "prefix_symbol",
                "user_symbol",
                "renamed_local",
                "equal_bodies",
                "java_helper",
                "inherited_helper",
                "independent_helper",
                "inner_scope",
                "direct_invocation",
                "exact_spelling",
                "named_symbol",
                "java_arity",
                "chained_arity",
                "definition_table",
                "cfg_method_value",
                "replaced_outside_root",
                "java_name_variable",
                "spec_replaced_conjunct",
                "java_root_field",
                "table_field",
                "java_min_level",
                "scoped_java_alias",
                "value_then_table",
                "invariant_level",
                "invariant_deferral",
                "invariant_no_state",
                "conflicting_folds",
                "first_table_row",
                "root_table_name",
                "init_fold",
                "spec_builtin_conjunct",
                "table_arity",
                "constraint_scoped_binding",
                "init_after_startup",
                "constraint_possible",
                "java_name_constant",
                "literal_operator",
                "literal_numeral",
                "literal_string",
                "literal_computed",
                "literal_boolean",
                "literal_fold_left",
                "literal_fold_set",
                "literal_fold_function",
                "literal_sort_seq",
                "literal_nested_instance",
                "literal_direct_instance",
                "instance_enabled",
                "apart_plain",
                "apart_parameter",
                "apart_expression",
                "apart_constant",
                "apart_implicit",
                "apart_implicit_plain",
                "apart_operator",
                "apart_nested",
                "apart_stated",
                "apart_unprimed_read",
                "apart_conflict",
                "apart_operator_argument",
                "apart_let_operator",
                "apart_let_definition",
                "apart_let_conflict",
                "apart_nested_enabled",
                "apart_guard",
                "apart_negated",
                "apart_let",
                "apart_fairness",
                "apart_specification",
                "apart_step",
                "apart_conjunct",
                "apart_invariant",
                "unchanged_boundary",
                "unchanged_instance_tuple",
                "unchanged_instance_var",
                "unchanged_let_tuple",
                "unchanged_label_tuple",
                "unchanged_let_var",
                "unchanged_direct",
                "unchanged_preassigned",
                "unchanged_enabled_let",
                "unchanged_enabled_op",
                "unchanged_enabled_lambda",
            ])
        );
        let o = features(Template::Override);
        for f in [
            "alternating_update",
            "model_key",
            "missing_outer",
            "compound_domain",
            "override_membership",
            "override_print",
            "override_self",
            "override_copy",
            "override_branch_order",
            "override_left",
            "override_right",
            "override_swap",
            "mixed_keys",
            "tuple_ne",
            "record_ne",
            "domain_drop",
            "domain_gap",
            "sequence_domain",
            "nested_bags",
            "bare_bags",
            "bag_lookup",
            "bag_total",
            "bag_sum_overflow",
            "bag_total_overflow",
            "wrapped_bag_overflow",
            "bag_subsets",
            "evaluated_assert",
            "recursive_assert",
            "rebound_bag",
            "bag_union_copy",
            "bag_image_copy",
            "bag_union_cast",
            "bag_image_cast",
            "bag_subset_missing",
            "bag_image_order",
            "nested_cardinality",
            "bag_diagnostic",
            "guarded_membership",
            "bad_bag_count",
            "selected_bag_diagnostic",
            "singleton_membership",
            "selected_bag_overflow",
            "permutation_sort",
            "subseq_diagnostic",
            "unsorted_argument",
            "copied_set_count",
            "filtered_union_argument",
            "permutation_subset",
            "cup_diagnostic",
            "union_sort",
            "function_diagnostic",
            "filter_diagnostic",
            "selected_cardinality",
            "selected_bag",
        ] {
            assert!(o.contains(f), "override never reaches {f}");
        }
        let s = features(Template::Symmetry);
        for f in [
            "interned_queue",
            "unordered_names",
            "constraint",
            "handoff",
            "asymmetric_invariant",
            "view_with_symmetry",
            "unbuilt_function",
            "unbuilt_value_read",
            "unbuilt_predicate",
            "unbuilt_view_without_model",
            "unbuilt_view_with_model",
            "unbuilt_without_view",
        ] {
            assert!(s.contains(f), "symmetry never reaches {f}");
        }
        let h = features(Template::HostileText);
        for f in ["non_ascii", "escapes"] {
            assert!(h.contains(f), "hostile-text never reaches {f}");
        }

        let m = features(Template::Multiplicity);
        for f in [
            "argument_paths",
            "argument_assert",
            "argument_print",
            "packed_successor",
            "packed_disabled",
            "packed_enabled",
            "packed_after",
            "bare_union",
            "mixed_union",
            "named_union",
            "compound_union",
            "compound_named_union",
            "compound_mixed_union",
            "operator_union",
            "conditional_union",
            "operator_cup",
            "exists_fork",
            "or_fork",
            "forall_fork",
            "if_fork",
            "case_fork",
            "multi_except",
            "duplicate_branch",
            "integer_overflow",
            "assigned_subseteq_direct",
            "assigned_subseteq_alias",
            "assigned_subseteq_label",
            "assigned_subseteq_let",
            "assigned_subseteq_param",
            "assigned_subseteq_init_alias",
            "tlceval_constant_union",
            "tlceval_state_union",
        ] {
            assert!(m.contains(f), "multiplicity never reaches {f}");
        }
        let cases = [
            (
                Template::MadeStrings,
                &["folded_names", "dynamic_names"][..],
            ),
            (
                Template::Bitwise,
                &["signed_bits", "infix_error", "shift_error", "not_error"][..],
            ),
            (
                Template::BagQueries,
                &[
                    "malformed_bag_to_set",
                    "non_set_bag_step",
                    "bag_to_set",
                    "discarded_bag_to_set",
                    "bag_lookup",
                    "bad_count",
                    "bad_total",
                    "bad_member",
                    "non_function",
                ][..],
            ),
            (
                Template::QueryOverflow,
                &["bitwise_boundary", "bag_boundary", "overflow", "exact_fit"][..],
            ),
            (
                Template::InitOrder,
                &[
                    "init_enabled",
                    "init_prime",
                    "init_nested",
                    "init_composition",
                    "init_unchanged",
                    "late_init",
                    "eval_init",
                    "pruned_invariant",
                    "pruned_property",
                    "eval_invariant",
                    "pruned_before_late",
                    "eval_view_init",
                    "eval_view_next",
                ][..],
            ),
            (
                Template::PrunedAction,
                &[
                    "pruned_assert",
                    "pruned_module",
                    "pruned_violation",
                    "lazy_admission",
                ][..],
            ),
            (
                Template::FilterFault,
                &[
                    "filter_assert",
                    "filter_module",
                    "direct_select",
                    "direct_sort",
                    "lazy_product",
                    "built_pairs",
                    "filter_cap",
                    "filter_union",
                    "filter_diff",
                    "filter_select",
                    "filter_sort",
                    "nested_filter",
                    "other_member_fault",
                    "filter_short_circuit",
                ][..],
            ),
            (
                Template::ModelOrSet,
                &[
                    "mixed_cup",
                    "mixed_cup_right",
                    "mixed_cap",
                    "mixed_cap_right",
                    "mixed_minus",
                    "mixed_minus_right",
                    "mixed_filter",
                    "mixed_domain",
                    "mixed_cap_both",
                    "mixed_subset",
                    "mixed_funcset",
                    "mixed_flatten",
                    "mixed_plain",
                    "mixed_eq",
                    "mixed_ne",
                    "mixed_in",
                    "mixed_among",
                    "mixed_subseteq",
                    "mixed_superset",
                    "mixed_guarded",
                    "mixed_unguarded",
                    "mixed_init",
                    "mixed_constraint",
                    "mixed_invariant",
                    "mixed_deadlock",
                    "mixed_update",
                ][..],
            ),
            (
                Template::FiniteSets,
                &[
                    "failing_test",
                    "late_failing_test",
                    "failing_cap",
                    "passing_test",
                    "no_members",
                    "infinite",
                    "interval",
                    "over_tuple",
                    "over_record",
                    "over_function",
                    "over_lazy_function",
                    "over_number",
                    "function_domain",
                    "function_range",
                    "infinite_range",
                    "infinite_domain",
                    "product_left",
                    "product_right",
                    "record_field",
                    "subsets",
                    "filtered",
                    "twice_filtered",
                    "joined",
                    "removed",
                    "removed_from",
                    "flattened",
                    "operand",
                    "finite_invariant",
                    "infinite_invariant",
                    "finite_update",
                ][..],
            ),
            (
                Template::ExceptDomain,
                &[
                    "empty_minus",
                    "empty_cap",
                    "empty_filter",
                    "no_empty_part",
                    "part_right",
                    "part_left",
                    "part_alone",
                    "held_plain",
                    "held_choice",
                    "held_case",
                    "held_tuple",
                    "held_chosen_part",
                    "held_function",
                    "held_record",
                    "held_pair",
                    "held_merge",
                    "held_append",
                    "held_tail",
                    "held_member",
                    "held_part_member",
                    "held_choose",
                    "held_let",
                    "read_key",
                    "compared",
                    "except_invariant",
                    "except_update",
                    "except_guard",
                ][..],
            ),
            (
                Template::ContinuedDeadlock,
                &["continued_deadlock", "expand_violation"][..],
            ),
            (
                Template::CommunityIo,
                &[
                    "csv",
                    "csv_record",
                    "csv_comparison",
                    "csv_record_key",
                    "environment_comparison",
                    "json",
                    "cbor",
                    "cbor_mixed_set",
                    "cbor_domain",
                    "cbor_lookup",
                    "write_only",
                    "pending_directory",
                    "hard_link",
                    "dangling_link",
                    "io_exec",
                    "io_utils",
                ][..],
            ),
            (
                Template::StatementCache,
                &["startup_order", "memoized_write"][..],
            ),
            (
                Template::MixedFailures,
                &[
                    "evaluation",
                    "overflow",
                    "action_property",
                    "postcondition",
                    "expansion_replay",
                ][..],
            ),
            (
                Template::SimulationOrder,
                &[
                    "random_element",
                    "successor_order",
                    "live_deadlock",
                    "walk_deadlock",
                    "bounded_walk",
                    "ordered_trace",
                ][..],
            ),
            (
                Template::Community,
                &[
                    "nested_svg",
                    "non_sequence_fold",
                    "FoldLeft",
                    "FoldLeftDomain",
                    "FoldRight",
                    "FoldRightDomain",
                ][..],
            ),
            (
                Template::RuntimeSetTuple,
                &[
                    "tuple_string_membership",
                    "append",
                    "concat",
                    "tail",
                    "except_union",
                    "interned_set",
                    "int_sets",
                    "len_bound",
                ][..],
            ),
            (
                Template::StoredFunction,
                &[
                    "pruned_function",
                    "pruned_action_function",
                    "continued_function",
                    "hidden_function",
                    "walk_function",
                    "stored_domain",
                    "stored_lookup",
                    "stored_witness",
                    "stored_lookup_domain",
                    "pruned_lookup",
                    "pruned_action_lookup",
                    "stored_entry",
                ][..],
            ),
            (
                Template::LazyFunction,
                &[
                    "tuple_pick",
                    "record_bracket",
                    "record_dot",
                    "op_arg",
                    "lazy_apply",
                    "lazy_sequence",
                    "lazy_mixed_domain",
                    "domain_in_target",
                    "let_function_domain",
                    "lazy_union_except",
                    "applied_init",
                    "lambda_sort",
                    "asymmetric_literal",
                    "unlisted_membership",
                    "function_forms",
                    "forced_late",
                    "guarded_div",
                    "domain",
                    "set_choice",
                    "let_instance_import",
                    "kept_lazy",
                    "kept_over_powerset",
                    "kept_over_interval",
                    "kept_over_list",
                    "kept_literal",
                    "kept_let",
                    "kept_record_set",
                    "kept_product",
                    "kept_chosen",
                    "kept_record",
                    "kept_tuple",
                    "kept_branch",
                    "kept_value_read",
                    "kept_predicate",
                    "kept_in_init",
                    "kept_in_next",
                ][..],
            ),
            (
                Template::InfiniteCompare,
                &[
                    "eq_inf",
                    "member_inf_first",
                    "member_inf_last",
                    "notin_inf",
                    "empty_member",
                    "set_of_inf",
                    "tuple_seq",
                    "fcn_set_card",
                    "seq_sets",
                    "typed",
                    "in_next",
                ][..],
            ),
            (
                Template::Subseq,
                &[
                    "subseq_init",
                    "literal_operator",
                    "utf16_units",
                    "subseq_next",
                    "subseq_inv",
                    "subseq_ne",
                    "empty_tuple_enum",
                    "sequence_predicate",
                    "operand_class",
                    "subseq_operand_from",
                    "subseq_operand_to",
                    "subseq_operand_reversed",
                    "subseq_operand_both",
                    "operand_lt",
                    "operand_le",
                    "operand_gt",
                    "operand_ge",
                    "operand_arithmetic",
                    "operand_in_invariant",
                    "operand_in_built_function",
                    "operand_in_action",
                ][..],
            ),
            (
                Template::Temporal,
                &[
                    "packed_fairness",
                    "print_before_fault",
                    "printing_faults",
                    "failing_writes",
                    "retry_increment",
                    "initial_method",
                    "view_safety_before_next",
                    "view_safety_before_fault",
                    "view_set_representation",
                    "next_safety_first",
                    "next_fault_first",
                    "particle_short_circuit",
                    "disabled_weak_subscript",
                    "enabled_weak_subscript",
                    "disabled_strong_subscript",
                    "initial_choose",
                    "initial_field",
                    "initial_division",
                    "initial_head",
                    "initial_assert",
                    "successor_register_order",
                    "safety_set_representation",
                    "short_circuit_constant_operand",
                    "short_circuit_named_operand",
                    "short_circuit_bound_operand",
                    "stop_prints_after_finalizers",
                    "stop_prints_before_replay",
                    "view_reached_short_circuit",
                    "view_cycle_closure",
                    "safety_hit_then_solution",
                    "lasso_alias_recovery",
                    "safety_hit_alias_recovery",
                    "liveness_error_alias_recovery",
                    "safety_revisit_next",
                    "fold_before_assume",
                    "empty_before_assume",
                    "action_before_assume",
                    "fold_only",
                    "fold_with_action",
                    "fold_with_liveness",
                    "box",
                    "numeric_init_conjunct",
                    "numeric_spec_constant",
                    "startup_draw_replay",
                    "fingerprint_product_bound",
                    "instance_draw_order",
                    "random_element_domain",
                    "print_int_set_form",
                    "typeok_probe_init_print",
                    "labeled_box",
                    "nested_box",
                    "box_not_dia",
                    "not_dia",
                    "box_not_box_not",
                    "dia_box",
                    "box_dia",
                    "leads_to",
                    "if_fold_false",
                    "if_fold_true",
                    "cond_mod_zero",
                    "cond_seq_oob",
                    "cond_state_seq_oob",
                    "and_absorb_false",
                    "or_absorb_true",
                    "next_case_err",
                    "next_mod0_err",
                    "inv_seq_oob",
                    "nested_if_temporal",
                    "step_recursion_both_arms",
                    "step_range_quantifier",
                    "leads_to_atom",
                    "wf_in_property",
                    "sf_in_property",
                    "fair_raising_subscript",
                    "wf_under_forall",
                    "const_forall",
                    "const_exists",
                    "forall_empty",
                    "const_raise_or",
                    "const_raise_in_box",
                    "const_raise_guard",
                    "const_raise_in_dia",
                    "const_raise_under_box",
                    "labeled_dia",
                    "labeled_conjuncts",
                    "labeled_leads_to",
                    "mixed_step_eventuality",
                    "assumption_before_property",
                    "wf_raising_enabled",
                    "sf_raising_enabled",
                    "folded_beside_action",
                    "higher_order_let",
                    "action_before_folded",
                    "folded_before_action",
                    "folded_alone",
                    "action_alone",
                    "action_beside_tautology",
                ][..],
            ),
            (
                Template::TlcgetKey,
                &[
                    "post_register",
                    "recovery_register",
                    "replay_init_register",
                    "replay_next_register",
                    "startup_default",
                    "substituted_default",
                    "pending_dependency",
                    "split_level",
                    "repeated_target",
                    "substituted_invariant",
                    "numeric_init_branches",
                    "named_init_branches",
                    "numeric_substitution",
                    "named_substitution",
                    "failing_substitution_used",
                    "failing_substitution_unused",
                    "quit_before_late",
                    "no_quit_before_late",
                    "early_then_quit",
                    "startup_named",
                    "startup_replay",
                    "startup_replay_inverse",
                    "assume_exit",
                    "guarded_exit",
                    "cached_exit",
                    "next_exit",
                    "key_bool",
                    "key_tuple",
                    "key_negative",
                    "key_set",
                    "key_state_bool",
                    "key_state_set",
                    "key_state_record",
                    "inv_kept",
                    "inv_pruned",
                    "constraint",
                    "action_constraint",
                    "init",
                ][..],
            ),
            (
                Template::SetQuantifier,
                &[
                    "packed",
                    "sparse",
                    "decide_first",
                    "fault_first",
                    "lazy_before_store",
                    "tuple_binder",
                    "enabled_primed_union",
                    "repeat_domain",
                    "narrowed_domain",
                    "record_lockstep",
                    "record_union",
                    "powerset_direct",
                    "powerset_family",
                    "powerset_record_base",
                    "powerset_nested",
                    "subseteq_raw_order",
                    "quantifier_normalized",
                    "empty_factor",
                    "empty_factor_first",
                    "empty_factor_late",
                    "empty_factor_odd_part",
                    "empty_product_member",
                    "empty_record_member",
                    "empty_record_count",
                ][..],
            ),
            (
                Template::RuntimeClassSet,
                &[
                    "raw_set_entries",
                    "empty_interval_record",
                    "arena_comparison",
                    "function_membership",
                    "narrow_let",
                    "narrow_shared_walked",
                    "narrow_shared_built",
                    "narrow_taken",
                    "variant_domain",
                    "guarded_filter",
                    "init_empty",
                    "init_enum",
                    "init_lazy_cup",
                    "init_product",
                    "pred_pure",
                    "pred_error",
                    "pred_print",
                    "filter_cup",
                    "if_const",
                    "if_state",
                    "filter_cap",
                    "filter_diff",
                    "filter_cup_lazy",
                    "filter_union",
                    "constant_filter",
                    "carried_filter",
                    "filter_subset",
                    "filter_product",
                    "cup_empty_right",
                    "cup_empty_left",
                    "indirect_member",
                    "filter_alone",
                    "later_exists",
                    "later_map",
                    "later_count",
                    "later_subset",
                    "later_subseteq",
                    "later_product",
                    "later_member",
                    "later_none",
                    "view",
                ][..],
            ),
        ];
        for (t, want) in cases {
            let got = features(t);
            for f in want {
                assert!(got.contains(f), "{} never reaches {f}", t.label());
            }
        }
        // a fork past 16 copies, which a 4-bit count would wrap
        assert!(
            (0..50).any(|s| {
                let text = Template::Multiplicity.generate(s).unwrap().module;
                (17..=40).any(|n| text.contains(&format!("1..{n} : TRUE")))
            }),
            "no fork past 16"
        );
    }

    #[test]
    fn model_values_never_collide_with_bound_names() {
        let bound = [
            "p", "u", "w", "other", "Procs", "NoOne", "Perms", "Bound", "pc", "owner", "cnt",
        ];
        for n in SYM_NAMES {
            assert!(!bound.contains(n), "{n}");
        }
    }

    #[test]
    fn hostile_names_never_collide_with_the_templates_own() {
        let own = ["Init", "Next", "TypeOK", "Inv1", "Inv2", "vars", "k", "i"];
        for n in HOSTILE_IDENTS {
            assert!(!own.contains(n), "{n}");
            assert!(n.chars().any(|c| c.is_ascii_alphabetic()), "{n}");
        }
        let strings: BTreeSet<&str> = HOSTILE_STRINGS.iter().copied().collect();
        assert_eq!(strings.len(), HOSTILE_STRINGS.len(), "a duplicated string");
    }

    #[test]
    fn temporal_skips_only_unsupported_liveness_modes() {
        for check in [
            Check::Bfs,
            Check::Threads,
            Check::Jit,
            Check::Compact,
            Check::Spill,
        ] {
            assert_eq!(
                Template::Temporal.skip_reason(check),
                None,
                "{}",
                check.label()
            );
        }
        for check in [Check::Continue, Check::Dfid] {
            let reason = Template::Temporal
                .skip_reason(check)
                .unwrap_or_else(|| panic!("expected skip for {}", check.label()));
            assert_eq!(reason.why, "unsupported_liveness_mode");
        }
    }
}
