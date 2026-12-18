//! The cfg bound to a spec in TLC's order (`SpecProcessor.processSpec`), with the error TLC
//! reports for each misbinding, checked against TLC 2026.11 on the same spec and cfg

use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};

use warpspec_sema::binding::{
    Binding, BindingPlan, BodySource, DeclKind, OverrideKind, PlanError, PlanValue, SanyTables,
    SpecProcessor,
};
use warpspec_sema::cfg::{Value, from_config};
use warpspec_sema::scopes::Scopes;
use warpspec_sema::shadow::{JAVA_STANDARD, is_standard_module};
use warpspec_syntax::{Library, cfg as syntax_cfg, check_file, lower};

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
fn plan(m: &str, r: &str, constants: &str) -> Result<BindingPlan, PlanError> {
    let dir = std::env::temp_dir().join(format!(
        "warpspec-sema-binding-{}-{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("R.tla");
    std::fs::write(&path, r).unwrap();
    std::fs::write(dir.join("M.tla"), m).unwrap();
    let checked = check_file(&path, &Library::default());
    let _ = std::fs::remove_dir_all(&dir);
    assert!(checked.accepted(), "{:?}", checked.errors());
    let mut user = HashMap::new();
    let mut std = HashMap::new();
    for f in checked.sources() {
        let lowered = lower::lower(&f.module).map_err(|e| e.to_string());
        if is_standard_module(&f.name) {
            if let Ok(l) = lowered {
                std.insert(f.name.to_string(), (l, JAVA_STANDARD.contains(&&*f.name)));
            }
        } else {
            user.insert(f.name.to_string(), lowered);
        }
    }
    let scopes = Scopes::new(&user, &std, "R");
    let sany = SanyTables::of(&checked.spec().unwrap());
    let text = format!("INIT Init\nNEXT Next\nCONSTANTS\n{constants}\n");
    let cfg = from_config(syntax_cfg::parse("R.cfg", &text).unwrap()).unwrap();
    SpecProcessor::plan(&scopes, &sany, &cfg.base, &cfg.scoped_values)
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
    // a constant takes its replacement's arity once every table checked out
    assert_eq!(
        config_error(M_UNARY, R_UNARY, "C <- H"),
        "The configuration file substitutes for C with H of different number of arguments."
    );
    assert_eq!(
        config_error(M_UNARY, R_UNARY, "F <-[M] H"),
        "The constant parameter C is not assigned a value by the configuration file."
    );
}

#[test]
fn values_scoped_to_unknown_names_or_modules_bind_nothing() {
    let p = plan(M_STATE, R_STATE, "Bad = [Bad] 8\nBad = [M] 8").unwrap();
    assert!(p.scoped_winners().is_empty());
    assert_eq!(p.declarations().iter().count(), 0);
}

#[test]
fn the_last_module_in_sanys_order_wins_a_shared_body() {
    let p = plan(M_STATE, R_STATE, "F <-[M] TRUE\nF <-[R] H").unwrap();
    let winners = p.scoped_winners();
    assert_eq!(winners.len(), 1);
    let (body, entry) = &winners[0];
    assert_eq!(body.at.origin_module(), "M");
    assert_eq!(entry.module.as_deref(), Some("R"));
    assert_eq!(entry.kind, OverrideKind::Replace("H".into()));
    let b = p.bodies().get(body).unwrap();
    assert_eq!(b.source(), BodySource::ScopedReplacement);
    let Binding::Definition(w) = b.binding() else {
        panic!("{b:?}")
    };
    assert_eq!(p.written().get(w).name(), "H");
}

#[test]
fn a_root_declaration_is_bound_apart_from_the_standard_body() {
    let p = plan(M_STATE, R_STATE, "Len <- Unary").unwrap();
    let d = p.declarations().named("Len").unwrap();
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
    assert!(p.scoped_winners().is_empty());

    // bundled modules with Java overrides (`Bags`, `SequencesExt`, ...) are also overwritten by
    // `processModuleOverrides`, while a module-scoped `<-` still runs after Java overrides
    let r_bags = "---- MODULE R ----\nEXTENDS Bags\nVARIABLE x\nOverride(e, b) == TRUE\nInit == x = 1\nNext == x' = x\n====\n";
    let p = plan(M_STATE, r_bags, "BagIn = [Bags] TRUE").unwrap();
    assert!(p.scoped_winners().is_empty());
    let p = plan(M_STATE, r_bags, "BagIn <-[Bags] Override").unwrap();
    assert_eq!(p.scoped_winners().len(), 1);
}

#[test]
fn a_replacement_by_a_definition_whose_body_is_replaced_runs_only_at_state_level() {
    // TLC evaluates F's replacement H through H's written body: 7 for F, 6 for H
    let p = plan(M_STATE, R_STATE, "F <- H\nH <-[R] U").unwrap();
    let f = p.declarations().named("F").unwrap();
    let Binding::Definition(w) = f.binding() else {
        panic!("{f:?}")
    };
    assert_eq!(p.written().get(w).name(), "H");
    // at constant level TLC's startup casts the stored value and fails
    let refused = plan(M_STATE, R_STATE, "F <- K\nK <-[R] G");
    assert!(matches!(refused, Err(PlanError::Refusal(_))), "{refused:?}");
    let refused = plan(M_UNARY, R_UNARY, "C = 1\nF <- H\nH <-[R] U");
    assert!(matches!(refused, Err(PlanError::Refusal(_))), "{refused:?}");
}

#[test]
fn lookup_reads_the_declaration_before_the_body() {
    let m = "---- MODULE M ----\nVARIABLE x\nF == 4\n====\n";
    let p = plan(m, R_STATE, "F <-[M] H\nF = 3").unwrap();
    let root = p.declarations().named("F").unwrap();
    let Binding::Value(c) = root.binding() else {
        panic!("{root:?}")
    };
    assert_eq!(p.value(c), &PlanValue::Cfg(Value::Int(3)));
    assert!(matches!(
        p.startup().iter().find(|(n, _)| *n == "F"),
        Some((_, Binding::Value(_)))
    ));
}
