use super::{CompilerEffect as C, GetKey, Replay, Uses};
use crate::hir::{BuiltinId as B, JavaNative as J};

#[test]
fn effect_plans_distinguish_reads_writes_and_native_permissions() {
    for (op, uses, replay, compiler) in [
        (
            B::TlcGet,
            GetKey::Other.reads(),
            Replay::ReadRegister,
            C::ReadRegister,
        ),
        (
            B::TlcSet,
            Uses::WRITES_REGISTERS,
            Replay::WriteRegister,
            C::WriteRegister,
        ),
        (B::Print, Uses::PRINTS, Replay::Effect, C::Print),
        (B::PrintT, Uses::PRINTS, Replay::Effect, C::Print),
        (B::RandomElement, Uses::DRAWS, Replay::Effect, C::Draw),
        (B::JavaTime, Uses::READS_HOST, Replay::Effect, C::Unknown),
        (B::Java(J::Trace), Uses::TRACE, Replay::Native, C::Unknown),
        (
            B::Java(J::CsvRead),
            Uses::READS_FILES,
            Replay::Native,
            C::Unknown,
        ),
        (
            B::Java(J::IoEnv),
            Uses::READS_HOST,
            Replay::Native,
            C::Unknown,
        ),
        (
            B::Java(J::CsvWrite),
            Uses::WRITES_HOST.with(Uses::PRINTS),
            Replay::Native,
            C::Unknown,
        ),
        (
            B::Java(J::TlcGetOrDefault),
            Uses::READS_REGISTERS,
            Replay::Native,
            C::Unknown,
        ),
        (
            B::Java(J::TlcModelValue),
            Uses::NAMES,
            Replay::Native,
            C::Unknown,
        ),
        (B::Len, Uses::NONE, Replay::Direct, C::Pure),
    ] {
        let f = op.facts();
        assert_eq!(
            (f.uses(), f.replay(), f.compiler()),
            (uses, replay, compiler),
            "{op:?}"
        );
        assert_eq!(f.observes_run(), op != B::Len);
        assert_eq!(f.early(), op == B::Len);
    }
}

#[test]
fn key_dependencies_distinguish_replay_at_the_same_level() {
    for (key, expected) in [
        ("level", Uses::LEVEL),
        ("action", Uses::ACTION),
        ("generated", Uses::COUNTERS),
        ("queue", Uses::COUNTERS),
        ("config", Uses::CONTEXT),
    ] {
        let reads = GetKey::literal(key).unwrap().reads();
        assert_eq!(reads, expected);
        assert!(reads.varies());
        assert!(B::TlcGet.facts().uses().any_of(reads));
    }
    assert!(!GetKey::Numbered.reads().varies());
    assert_eq!(GetKey::literal("all:named"), Some(GetKey::Other));
    assert_eq!(GetKey::literal("unknown"), None);
}

#[test]
fn lexical_reads_are_independent_of_runtime_effects_and_interning() {
    for (op, visible) in [
        (B::Print, [false, true]),
        (B::Assert, [true, false]),
        (B::Times, [false; 2]),
        (B::TlcSet, [false; 2]),
        (B::Plus, [true; 2]),
        (B::Java(J::BagIn), [true; 2]),
    ] {
        assert_eq!([0, 1].map(|i| op.facts().carries_level(i)), visible);
    }
    assert!(!B::ToString.facts().early());
    assert!(!B::ToString.facts().observes_run());
    assert!(B::DotDiGraph.facts().observes_run());
    assert!(B::Times.facts().early());
}
