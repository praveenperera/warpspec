//! Fixed seeds for lazy domains, primed witnesses and continuation past a violation

use warpspec_syntax::{cfg, parse};
use xtask::fuzz::{diff::Check, spec::MODULE, templates::Template};

fn render(template: Template, seed: u64, feature: &str, invariants: &[&str]) -> String {
    let case = template.generate(seed).unwrap();
    assert!(case.features.contains(feature), "{}", case.module);
    let module = parse(MODULE, &case.module).unwrap();
    assert_eq!(module.name.name.as_ref(), MODULE);
    let config = cfg::parse("Fuzz.cfg", &case.cfg).unwrap();
    assert_eq!(config.init.unwrap().as_str(), "Init");
    assert_eq!(config.next.unwrap().as_str(), "Next");
    assert_eq!(
        config
            .invariants
            .iter()
            .map(cfg::Name::as_str)
            .collect::<Vec<_>>(),
        invariants
    );
    case.module
}

#[test]
fn walks_the_lazy_domain_after_an_update() {
    let module = render(Template::LazyFunction, 16, "lazy_union_except", &[]);
    assert!(module.contains(r"Next == x' \in DOMAIN [[t \in P \cup P |-> 1] EXCEPT ![{}] = 2]"));
}

#[test]
fn primed_union_can_find_a_witness_or_reach_the_fault_first() {
    let family = Template::SetQuantifier;
    for check in [Check::Bfs, Check::Compact, Check::Spill] {
        assert!(family.default_checks().contains(&check));
    }
    for (seed, witness_first) in [(18, true), (87, false)] {
        let module = render(family, seed, "enabled_primed_union", &["Inv"]);
        assert!(module.contains("Inv == ENABLED (s' = ("));
        assert!(module.contains(r"/\ x' \in s'"));
        assert!(module.contains("IF x' = <<0,0>> THEN TRUE ELSE <<TRUE>>[5]"));
        assert_eq!(
            module.find("0..0").unwrap() < module.find(r"\cup").unwrap(),
            witness_first
        );
    }
}

#[test]
fn violating_state_has_a_successor_under_continuation() {
    let family = Template::ContinuedDeadlock;
    assert!(family.default_checks().contains(&Check::ContinueDeadlock));
    let module = render(family, 4, "expand_violation", &["Inv"]);
    assert!(module.contains(r"x < 2 /\ x' = x + 1"));
    assert!(module.contains(r"x = 2 /\ x' = x + "));
    assert!(module.contains("Inv == x < 2"));
}
