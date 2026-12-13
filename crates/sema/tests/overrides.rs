use std::collections::HashSet;

use warpspec_sema::cfg::Value;
use warpspec_sema::overrides::{
    ConfigBinding, EffectContext, JavaOverride as Java, OverrideClasses, OverrideEffect as Effect,
    OverrideRefusal as Refusal,
    OverrideResolution::{self, Native, Refused, ReplacedByCfg, SourceDefinition},
    OverrideSupport, Unsupported, resolve_override,
};
use warpspec_sema::{
    DeclId, JAVA_OVERRIDES, JAVA_STANDARD, JvmProfile, JvmProperties, Node, OverrideEntry,
    OverrideKind,
};
use warpspec_syntax::lower::{parse_module, spelling};
use warpspec_syntax::standard_source;

fn declaration(module: &str, name: &str) -> DeclId {
    DeclId {
        at: Node::Written(module.into()),
        name: name.into(),
    }
}

fn resolve(module: &str, name: &str, arity: usize) -> OverrideResolution {
    resolve_override(
        &declaration(module, name),
        arity,
        ConfigBinding::None,
        OverrideClasses::BuiltIn,
    )
}

#[test]
fn unique_canonical_keys_round_trip_and_cover_shared_tables() {
    let mut keys = HashSet::new();
    for &id in Java::ALL {
        let op = id.operator();
        assert!(keys.insert((op.module, op.name)), "{op:?}");
        assert_eq!(Java::lookup(op.module, op.name), Some(id));
        let expected = match id.support() {
            OverrideSupport::Refused(reason) => Refused(Refusal::Unsupported(reason)),
            _ if id.direct() => Native(id),
            _ => SourceDefinition,
        };
        assert_eq!(resolve(op.module, op.name, op.arity), expected, "{id:?}");
    }
    for &(module, names) in JAVA_OVERRIDES {
        for &name in names {
            assert!(keys.contains(&(module, name)), "{module}!{name}");
        }
    }
    for &id in Java::ALL {
        let op = id.operator();
        // the name-only table includes a register wrapper and omits two evaluation callbacks
        match id {
            Java::TlcGetAndSet => assert!(!id.direct()),
            Java::ReplaceFirstSubSeq | Java::ReplaceAllSubSeqs => assert!(id.direct()),
            _ => assert_eq!(
                warpspec_sema::is_java_override(op.module, op.name),
                id.direct(),
                "{id:?}"
            ),
        }
    }
    for &module in JAVA_STANDARD {
        assert!(
            Java::ALL
                .iter()
                .any(|id| id.standard() && id.operator().module == module)
        );
    }
}

#[test]
fn bundled_declarations_match_catalog_signatures() {
    let modules: HashSet<_> = Java::ALL.iter().map(|id| id.operator().module).collect();
    for module in modules {
        let Some(source) = warpspec_modules::source(module).or_else(|| standard_source(module))
        else {
            assert!(matches!(module, "AnySet" | "TransitiveClosure"), "{module}");
            continue;
        };
        let ops = Java::ALL
            .iter()
            .map(|id| id.operator())
            .filter(|op| op.module == module);
        let parsed = parse_module(module, source).unwrap();
        for op in ops {
            // these methods are only reached from other versions or local module copies
            if matches!(
                (module, op.name),
                ("Randomization", "RandomSubsetSet" | "RandomSetOfSubsetsSet")
            ) {
                continue;
            }
            let name = spelling(op.name).unwrap_or(op.name);
            if module == "Integers" && !matches!(name, "Int" | "-.") {
                // the Integers class also exports the methods inherited from Naturals
                assert!(!parsed.defs.iter().any(|d| d.name == name));
                let origin = Java::lookup("Naturals", name).unwrap();
                assert_eq!(op.arity, origin.operator().arity);
                assert_eq!(op.effect, origin.operator().effect);
                continue;
            }
            let def = parsed
                .defs
                .iter()
                .find(|d| d.name == name)
                .unwrap_or_else(|| panic!("{op:?}"));
            if (module, op.name) == ("Combinatorics", "factorial") {
                // factorial[n] defines a nullary function value, not the unary Java operator
                assert_eq!(def.params.len(), 0);
                assert_eq!(resolve(module, op.name, 0), SourceDefinition);
                assert_eq!(resolve(module, op.name, 1), Native(Java::Factorial));
                continue;
            }
            assert_eq!(def.params.len(), op.arity, "{op:?}");
        }
    }
}

#[test]
fn scoped_factorial_value_survives_the_unary_java_method() {
    let entry = OverrideEntry {
        module: Some("Combinatorics".into()),
        name: "factorial".into(),
        kind: OverrideKind::Value(Value::Int(7)),
        order: 0,
    };
    let target = declaration("Combinatorics", "factorial");
    let apply = |arity| resolve_override(&target, arity, (&entry).into(), OverrideClasses::BuiltIn);
    assert_eq!(apply(0), ReplacedByCfg);
    assert_eq!(apply(1), Native(Java::Factorial));
}

#[test]
fn origin_not_importer_or_unqualified_name_selects_java() {
    assert_eq!(resolve("Sequences", "Len", 1), Native(Java::Len));
    assert_eq!(resolve("Naturals", "<=", 2), Native(Java::NatLe));
    assert_eq!(resolve("Bags", "(+)", 2), Native(Java::BagCup));
    assert_eq!(resolve("User", "Len", 1), SourceDefinition);
    assert_eq!(resolve("User", "IOExec", 1), SourceDefinition);
    assert_eq!(resolve("IOUtils", "Other", 1), SourceDefinition);
    let copied = DeclId {
        name: "IOExec".into(),
        at: Node::Copied {
            by: "User".into(),
            from: "IOUtils".into(),
        },
    };
    assert_eq!(
        resolve_override(&copied, 1, ConfigBinding::None, OverrideClasses::BuiltIn),
        Native(Java::IoExec)
    );
    assert_eq!(resolve("Graphs", "SimplePath", 1), Native(Java::SimplePath));
    assert_eq!(
        resolve("UndirectedGraphs", "SimplePath", 1),
        Native(Java::UndirectedSimplePath)
    );
}

#[test]
fn source_wrappers_do_not_hide_replacements_of_their_helpers() {
    assert_eq!(resolve("Bitwise", "&", 2), SourceDefinition);
    assert_eq!(resolve("Bitwise", "And", 4), Native(Java::And));
    assert_eq!(
        resolve("Randomization", "TestRandomSetOfSubsets", 3),
        SourceDefinition
    );
    assert_eq!(
        resolve("Randomization", "RandomSetOfSubsets", 3),
        Native(Java::RandomSetOfSubsets)
    );
    assert_eq!(resolve("TLCExt", "TLCGetAndSet", 4), SourceDefinition);
    assert_eq!(
        resolve("TLCExt", "TLCGetOrDefault", 2),
        Native(Java::TlcGetOrDefault)
    );
}

#[test]
fn config_replacements_win_but_java_overwrites_scoped_values() {
    let target = declaration("CSV", "CSVWrite");
    let mut entry = OverrideEntry {
        module: None,
        name: target.name.clone(),
        kind: OverrideKind::Replace("Other".into()),
        order: 0,
    };
    let apply = |entry: &OverrideEntry, arity| {
        resolve_override(&target, arity, entry.into(), OverrideClasses::BuiltIn)
    };
    assert_eq!(apply(&entry, 3), ReplacedByCfg);
    entry.module = Some("CSV".into());
    assert_eq!(apply(&entry, 3), ReplacedByCfg);
    entry.kind = OverrideKind::Value(Value::Bool(false));
    assert_eq!(apply(&entry, 3), Native(Java::CsvWrite));
    assert_eq!(apply(&entry, 2), ReplacedByCfg);
    entry.module = None;
    assert_eq!(apply(&entry, 3), ReplacedByCfg);
    assert_eq!(
        resolve_override(
            &declaration("TLCExt", "TLCEvalDefinition"),
            1,
            ConfigBinding::Direct,
            OverrideClasses::BuiltIn
        ),
        ReplacedByCfg
    );
}

#[test]
fn class_discovery_is_a_run_wide_precondition() {
    let classes = |property| {
        OverrideClasses::detect(
            &JvmProperties::parse(JvmProfile::Java, [property]).unwrap(),
            None,
        )
    };
    assert_eq!(
        classes("tlc2.overrides.TLCOverrides=tlc2.overrides.TLCOverrides"),
        OverrideClasses::BuiltIn
    );
    assert_eq!(
        classes("tlc2.overrides.TLCOverrides="),
        OverrideClasses::CustomIndex
    );
    let custom = classes("tlc2.overrides.TLCOverrides=org.example.Other");
    let local = OverrideClasses::detect(
        &JvmProperties::default(),
        Some(&("User".into(), "User.class".into())),
    );
    for config in [ConfigBinding::None, ConfigBinding::Direct] {
        let op = declaration("User", "Unknown");
        assert_eq!(
            resolve_override(&op, 0, config, local),
            Refused(Refusal::LocalClass)
        );
        assert_eq!(
            resolve_override(&op, 0, config, custom),
            Refused(Refusal::CustomIndex)
        );
    }
}

#[test]
fn only_annotated_operator_methods_skip_mismatched_declarations() {
    assert_eq!(resolve("IOUtils", "IOExec", 2), SourceDefinition);
    assert_eq!(
        resolve("IOUtils", "Serialize", 2),
        Refused(Refusal::Arity(Java::Serialize))
    );
    assert_eq!(
        resolve("TLC", "Print", 1),
        Refused(Refusal::Arity(Java::Print))
    );
    assert_eq!(
        resolve("SequencesExt", "ReplaceAllSubSeqs", 3),
        Native(Java::ReplaceAllSubSeqs)
    );
}

#[test]
fn unsupported_java_never_runs_a_placeholder() {
    assert_eq!(
        resolve("FiniteSetsExt", "kSubset", 2),
        Refused(Refusal::Unsupported(Unsupported::JavaClass))
    );
    assert_eq!(
        resolve("TLCExt", "TLCEvalDefinition", 1),
        Refused(Refusal::Unsupported(Unsupported::DynamicDefinition))
    );
    assert_eq!(
        Java::AssertError.support(),
        OverrideSupport::Conditional(Unsupported::ExceptionText)
    );
    assert_eq!(
        Java::CausalOrder.support(),
        OverrideSupport::Conditional(Unsupported::HashOrder)
    );
}

#[test]
fn external_changes_are_never_classified_as_pure_or_read_only() {
    let writes = [
        Java::Print,
        Java::PrintT,
        Java::Serialize,
        Java::IoSerialize,
        Java::CsvWrite,
        Java::CsvWriteRecord,
        Java::JsonSerialize,
        Java::NdJsonSerialize,
        Java::CborSerialize,
        Java::TraceSerialize,
    ];
    let processes = [
        Java::IoExec,
        Java::IoEnvExec,
        Java::IoExecTemplate,
        Java::IoEnvExecTemplate,
    ];
    for &id in Java::ALL {
        let effect = id.operator().effect;
        let changes = writes.contains(&id) || processes.contains(&id);
        assert_eq!(
            effect.permitted(EffectContext::Withheld),
            !changes,
            "{id:?}"
        );
        assert_eq!(effect.permitted(EffectContext::Runtime), !changes, "{id:?}");
        assert!(effect.permitted(EffectContext::Startup), "{id:?}");
        assert!(
            effect.permitted(EffectContext::RuntimeWithEffects),
            "{id:?}"
        );
        assert_eq!(effect == Effect::Write, writes.contains(&id), "{id:?}");
        assert_eq!(effect == Effect::Process, processes.contains(&id), "{id:?}");
        assert_eq!(
            effect.requires_permission(),
            writes.contains(&id) || processes.contains(&id),
            "{id:?}"
        );
    }
    for (id, effect) in [
        (Java::Atoi, Effect::Pure),
        (Java::JavaTime, Effect::Read),
        (Java::IoEnv, Effect::Read),
        (Java::IoDeserialize, Effect::Read),
        (Java::TlcGet, Effect::Registers),
        (Java::TlcSet, Effect::Registers),
        (Java::Trace, Effect::State),
        (Java::FromCbor, Effect::State),
        (Java::TlcModelValue, Effect::Names),
        (Java::RandomElement, Effect::Random),
        (Java::RandomSubsetSet, Effect::Random),
    ] {
        assert_eq!(id.operator().effect, effect, "{id:?}");
    }
}
