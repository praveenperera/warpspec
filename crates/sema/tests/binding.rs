//! The cfg bound to a spec in TLC's order (`SpecProcessor.processSpec`), with the error TLC
//! reports for each misbinding, checked against TLC 2026.11 on the same spec and cfg

use std::sync::atomic::{AtomicUsize, Ordering};

use warpspec_sema::binding::{
    Binding, BodySource, BuiltinConstant, DeclKind, DeclSource, DeclarationBinding,
    InitialBindings, LoadedModules, LookupSite, PlanError, PlanRefusal, PlanValue, Source,
    SpecProcessor,
};
use warpspec_sema::cfg::{Value, from_config};
use warpspec_sema::overrides::JavaOverride;
use warpspec_syntax::{Library, cfg as syntax_cfg, check_file, tlc_loaded_modules};

static SEQ: AtomicUsize = AtomicUsize::new(0);

/// `F(t) == 4` in `M`, which `R` extends beside `TLC` and `Sequences`
const M_UNARY: &str = "---- MODULE M ----\nF(t) == 4\n====\n";

const R_UNARY: &str = "---- MODULE R ----
EXTENDS M, TLC, Sequences
VARIABLE x
CONSTANT C
I == INSTANCE Sequences
G == 9
H(t) == 7
U(t) == 6
Init == x = 0
Next == x' = x
====
";

/// `F == ...` at state level in `M`
const M_STATE: &str = "---- MODULE M ----\nVARIABLE x\nF == IF x = 0 THEN 4 ELSE 44\n====\n";

const R_STATE: &str = "---- MODULE R ----
EXTENDS M, TLC, Sequences
I == INSTANCE Sequences
H == IF x = 0 THEN 7 ELSE 77
U == IF x = 0 THEN 6 ELSE 66
K == 7
G == 1
Unary(t) == 7
Init == x = 0
Next == x' = x
====
";

/// Binds `cfg` (its CONSTANTS section) to the spec rooted at `R`
fn plan(m: &str, r: &str, constants: &str) -> Result<InitialBindings, PlanError> {
    let dir = std::env::temp_dir().join(format!(
        "warpspec-sema-binding-{}-{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("R.tla");
    std::fs::write(&path, r).unwrap();
    std::fs::write(dir.join("M.tla"), m).unwrap();
    let library = Library::default();
    let checked = check_file(&path, &library);
    let loaded = tlc_loaded_modules(&path, &library, false);
    let _ = std::fs::remove_dir_all(&dir);
    assert!(checked.accepted(), "{:?}", checked.errors());
    let sany = LoadedModules::of(&checked.spec().unwrap(), &loaded.unwrap()).unwrap();
    let text = format!("INIT Init\nNEXT Next\nCONSTANTS\n{constants}\n");
    let cfg = from_config(syntax_cfg::parse("R.cfg", &text).unwrap()).unwrap();
    SpecProcessor::plan(sany, &cfg.base, &cfg.scoped_values)
}

/// The binding the cfg set on the root declaration TLC's root table holds for `name`
fn declared<'p>(p: &'p InitialBindings, name: &str) -> &'p DeclarationBinding {
    match p.lookup(LookupSite::Root(name)).source {
        Source::Declaration(id) => p.declarations().at(id),
        other => panic!("{name} is bound by {other:?}, not a root declaration"),
    }
}

fn config_error(m: &str, r: &str, constants: &str) -> String {
    match plan(m, r, constants) {
        Err(PlanError::Config(msg)) => msg,
        other => panic!("{constants}: expected TLC's config error, got {other:?}"),
    }
}

const ARITY_G: &str =
    "The configuration file substitutes for F with G of different number of arguments.";

#[test]
fn replacements_are_checked_whether_or_not_the_spec_reads_them() {
    // TLC checks every module's scoped replacements against the definitions they name
    assert_eq!(config_error(M_UNARY, R_UNARY, "C = 1\nF <-[M] G"), ARITY_G);
    // the arity error of M's table comes before R's, which TLC reads later
    assert_eq!(
        config_error(M_UNARY, R_UNARY, "C = 1\nF <-[M] G\nF <-[R] H"),
        ARITY_G
    );
    // the last entry of one module's table is the one TLC keeps
    assert_eq!(
        config_error(M_UNARY, R_UNARY, "C = 1\nF <-[M] H\nF <-[M] G"),
        ARITY_G
    );
    // an unscoped replacement of the same name does not hide the scoped one
    assert_eq!(
        config_error(M_UNARY, R_UNARY, "C = 1\nF <-[M] G\nF <- H"),
        ARITY_G
    );
    // a module's matched names are checked before an unmatched one is reported
    assert_eq!(
        config_error(M_UNARY, R_UNARY, "C = 1\nBad <-[M] G\nF <-[M] G"),
        ARITY_G
    );
    // a Java method's body is replaced by name in its own standard module
    assert_eq!(
        config_error(M_STATE, R_STATE, "Len <-[Sequences] G"),
        "The configuration file substitutes for Len with G of different number of arguments."
    );
}

#[test]
fn tlc_reports_each_misbinding_with_its_own_message() {
    assert_eq!(
        config_error(M_UNARY, R_UNARY, "C = 1\nF <-[M] Bad"),
        "The configuration file substitutes for F with the undefined identifier Bad."
    );
    assert_eq!(
        config_error(M_UNARY, R_UNARY, "C = 1\nBad <-[M] H"),
        "In the configuration file, the identifier Bad does not appear in the specification."
    );
    // a module-scoped replacement names definitions only
    assert_eq!(
        config_error(M_UNARY, R_UNARY, "C <-[R] G\nC = 2"),
        "In the configuration file, the identifier C does not appear in the specification."
    );
    assert_eq!(
        config_error(M_UNARY, R_UNARY, "C = 1\nF <-[M] F"),
        "In the configuration file, the identifier F appears\non the right-hand side of a <- after already appearing on the\nleft-hand side of one."
    );
    assert_eq!(
        config_error(M_UNARY, R_UNARY, "C = 1\nH <- U\nG <- H"),
        "In the configuration file, the identifier H appears\non the right-hand side of a <- after already appearing on the\nleft-hand side of one."
    );
    // an unknown module is reported only once every known one checked out
    assert_eq!(
        config_error(M_UNARY, R_UNARY, "C = 1\nBad <-[Bad] G"),
        "In the configuration file, the module name Bad is not a module in the specification."
    );
    assert_eq!(
        config_error(
            M_UNARY,
            R_UNARY,
            "C = 1\nU = [Nowhere] 9\nF <-[M] Unknown\nX <-[Nowhere] G"
        ),
        "The configuration file substitutes for F with the undefined identifier Unknown."
    );
    // the owning module checks a declared constant's arity during startup
    assert_eq!(
        declared(&plan(M_UNARY, R_UNARY, "C <- H").unwrap(), "C").arity(),
        0
    );
    assert_eq!(
        config_error(M_UNARY, R_UNARY, "F <-[M] H"),
        "The constant parameter C is not assigned a value by the configuration file."
    );
}

/// The bodies the cfg's module-scoped entries set, as (module, name, source)
fn scoped(p: &InitialBindings) -> Vec<(String, String, BodySource)> {
    p.bodies()
        .iter()
        .filter(|(_, b)| b.source() != BodySource::Java)
        .map(|(_, b)| (b.module().to_string(), b.name().to_string(), b.source()))
        .collect()
}

#[test]
fn values_scoped_to_unknown_names_or_modules_bind_nothing() {
    let p = plan(M_STATE, R_STATE, "Bad = [Bad] 8\nBad = [M] 8").unwrap();
    assert!(scoped(&p).is_empty());
    assert_eq!(p.declarations().iter().count(), 0);
}

#[test]
fn the_last_module_in_sanys_order_wins_a_shared_body() {
    let p = plan(M_STATE, R_STATE, "F <-[M] TRUE\nF <-[R] H").unwrap();
    assert_eq!(
        scoped(&p),
        [("R".into(), "F".into(), BodySource::ScopedReplacement)]
    );
    let (_, b) = p
        .bodies()
        .iter()
        .find(|(_, b)| b.source() != BodySource::Java)
        .unwrap();
    let Binding::Definition(w) = b.binding() else {
        panic!("{b:?}")
    };
    assert_eq!(p.written().get(w).name(), "H");
}

#[test]
fn a_root_declaration_is_bound_apart_from_the_standard_body() {
    let p = plan(M_STATE, R_STATE, "Len <- Unary").unwrap();
    let d = declared(&p, "Len");
    assert_eq!(d.kind(), DeclKind::Definition);
    let Binding::Definition(w) = d.binding() else {
        panic!("{d:?}")
    };
    assert_eq!(p.written().get(w).name(), "Unary");
    // the body Sequences wrote, which `I!Len` reads, keeps its Java method
    let len = p
        .bodies()
        .iter()
        .find(|(_, b)| b.module() == "Sequences" && b.name() == "Len")
        .map(|(_, b)| b.binding());
    assert!(matches!(len, Some(Binding::Native(_))), "{len:?}");
}

#[test]
fn a_scoped_value_on_a_java_method_loses_to_the_method() {
    let p = plan(M_STATE, R_STATE, "Len = [Sequences] 8").unwrap();
    assert!(scoped(&p).is_empty());

    // bundled modules with Java overrides (`Bags`, `SequencesExt`, ...) are also overwritten by
    // `processModuleOverrides`, while a module-scoped `<-` still runs after Java overrides
    let r_bags = "---- MODULE R ----\nEXTENDS Bags\nVARIABLE x\nOverride(e, b) == TRUE\nInit == x = 1\nNext == x' = x\n====\n";
    let p = plan(M_STATE, r_bags, "BagIn = [Bags] TRUE").unwrap();
    assert!(scoped(&p).is_empty());
    let p = plan(M_STATE, r_bags, "BagIn <-[Bags] Override").unwrap();
    assert_eq!(
        scoped(&p),
        [("Bags".into(), "BagIn".into(), BodySource::ScopedReplacement)]
    );
}

#[test]
fn a_replacement_by_a_definition_whose_body_is_replaced_runs_only_at_state_level() {
    // TLC evaluates F's replacement H through H's written body: 7 for F, 6 for H
    let p = plan(M_STATE, R_STATE, "F <- H\nH <-[R] U").unwrap();
    let f = declared(&p, "F");
    let Binding::Definition(w) = f.binding() else {
        panic!("{f:?}")
    };
    assert_eq!(p.written().get(w).name(), "H");
    // at constant level TLC's startup casts the stored value and fails
    let refused = plan(M_STATE, R_STATE, "F <- K\nK <-[R] G");
    assert!(matches!(refused, Err(PlanError::Refusal(_))), "{refused:?}");
    let p = plan(M_UNARY, R_UNARY, "C = 1\nF <- H\nH <-[R] U").unwrap();
    assert_eq!(declared(&p, "F").arity(), 1);
}

#[test]
fn lookup_reads_the_declaration_before_the_body() {
    let m = "---- MODULE M ----\nVARIABLE x\nF == 4\n====\n";
    let p = plan(m, R_STATE, "F <-[M] H\nF = 3").unwrap();
    let root = declared(&p, "F");
    let Binding::Value(c) = root.binding() else {
        panic!("{root:?}")
    };
    assert_eq!(p.value(c), &PlanValue::Cfg(Value::Int(3)));
}

/// TLC holds `STRING` as the Java method `Strings.STRING()`, not as a value, so a `<-` of it
/// binds that method, on a root declaration and on a module's body alike (TLC 2026.11: a
/// replaced `F(a)` applied to an argument evaluates it, then fails, exit 75)
#[test]
fn string_on_the_right_of_a_replacement_is_a_java_method() {
    let p = plan(M_UNARY, R_UNARY, "C = 1\nU <- STRING\nF <-[M] STRING").unwrap();
    let u = declared(&p, "U");
    assert_eq!(u.binding(), Binding::Native(JavaOverride::Strings));
    assert_eq!(u.source(), DeclSource::Replacement);
    let f = p
        .bodies()
        .iter()
        .find(|(_, b)| b.module() == "M" && b.name() == "F")
        .map(|(_, b)| (b.source(), b.binding()));
    assert_eq!(
        f,
        Some((
            BodySource::ScopedReplacement,
            Binding::Native(JavaOverride::Strings)
        ))
    );
    // TRUE, FALSE and BOOLEAN stay values
    let p = plan(M_UNARY, R_UNARY, "C = 1\nG <- BOOLEAN").unwrap();
    let Binding::Value(c) = declared(&p, "G").binding() else {
        panic!("BOOLEAN binds a value")
    };
    assert_eq!(p.value(c), &PlanValue::Builtin(BuiltinConstant::Boolean));
}

/// TLC sets a table `F(a) = v` on a root definition as on a constant (TLC 2026.11:
/// `CONSTANT F(1) = 99` on `F(a) == 0` makes `F(1)` 99)
#[test]
fn a_table_binds_a_root_definition() {
    let p = plan(M_UNARY, R_UNARY, "C = 1\nH(1) = 99").unwrap();
    let h = declared(&p, "H");
    assert_eq!(h.kind(), DeclKind::Definition);
    let Binding::Table(t) = h.binding() else {
        panic!("{h:?}")
    };
    let table = p.table(t);
    assert_eq!((table.name.as_str(), table.arity), ("H", 1));
    assert_eq!(table.rows, vec![(vec![Value::Int(1)], Value::Int(99))]);
    // a value on the same name outranks the table, as it does on a constant
    let p = plan(M_UNARY, R_UNARY, "C = 1\nH(1) = 99\nH = 5").unwrap();
    assert!(matches!(declared(&p, "H").binding(), Binding::Value(_)));
}

/// TLC's table holds a loaded Java method by its bare name, which a variable of that name
/// then reads in its place: with `LOCAL INSTANCE Naturals` in `M` and `VARIABLE Nat` in `R`,
/// TLC 2026.11 fails in Init ("the identifier Nat is either undefined or not an operator",
/// exit 75), so the plan refuses the spec
#[test]
fn a_variable_named_like_a_loaded_java_method_is_refused() {
    let m = "---- MODULE M ----\nLOCAL INSTANCE Naturals\nInM == 0 \\in Nat\n====\n";
    let r = "---- MODULE R ----\nEXTENDS M\nVARIABLE Nat\nInit == Nat = 0\nNext == UNCHANGED Nat\n====\n";
    let refused = plan(m, r, "U = [Nowhere] 9").unwrap_err();
    assert_eq!(
        refused,
        PlanError::Refusal(PlanRefusal::VariableNamedLikeMethod {
            variable: "Nat".into(),
            module: "Naturals",
            method: "Nat",
        })
    );
    assert_eq!(
        refused.to_string(),
        "the variable Nat, whose name TLC's table holds for the Java method Naturals!Nat, which TLC reads in the variable's place"
    );
    let other = r.replace("Nat", "Count");
    assert!(plan(m, &other, "U = [Nowhere] 9").is_ok());
}

/// TLC computes a replaced definition of no arguments that a module other than the root
/// wrote at startup in that module's place, so the plan lists each such replacement,
/// however the cfg scopes it, and no replaced root definition or operator
#[test]
fn replacements_outside_the_root_are_listed_with_their_module() {
    let m = "---- MODULE M ----\nFoo == 1\nBar(t) == t\n====\n";
    let r = "---- MODULE R ----\nEXTENDS M\nVARIABLE x\nP == 2\nP1(t) == t\nG == 9\n\
             Init == x = 0\nNext == x' = x\n====\n";
    let outside = |constants: &str| -> Vec<(String, String, String)> {
        let p = plan(m, r, constants).unwrap();
        p.replaced_outside_root()
            .map(|(n, module, w)| {
                (
                    n.to_string(),
                    module.to_string(),
                    p.written().get(w).name().to_string(),
                )
            })
            .collect()
    };
    let foo = vec![("Foo".to_string(), "M".to_string(), "P".to_string())];
    for entry in ["Foo <- P", "Foo <- [M] P", "Foo <- [R] P"] {
        assert_eq!(outside(entry), foo, "{entry}");
    }
    for entry in ["G <- P", "Bar <- P1", "Foo = 3"] {
        assert_eq!(outside(entry), Vec::new(), "{entry}");
    }
}
