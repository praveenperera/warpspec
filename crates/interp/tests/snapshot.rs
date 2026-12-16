//! Startup runs once into a snapshot, and machines thawed from it evaluate the spec on concrete
//! states with exactly the effects their capability grants

use std::path::PathBuf;

use warpspec_interp::{
    EvalFailure, Limits, NoEffects, Options, Recorded, StartupOutcome, StartupSnapshot, StepAction,
    startup,
};
use warpspec_value::Value;

const SPEC: &str = r#"---- MODULE Snap ----
EXTENDS Naturals, TLC
VARIABLE x, y
K == CHOOSE n \in 1..3 : n = 2
Mark == PrintT("startup") /\ TLCSet(1, 7)
ASSUME Mark
Init == x = 0 /\ y = "a"
Inc == x < 2 /\ x' = x + K /\ UNCHANGED y
Flip == y' = (IF y = "a" THEN "b" ELSE "a") /\ UNCHANGED x
Next == Inc \/ Flip
Alias == [now |-> x, then |-> x', name |-> y]
Post == TLCGet(1) = 7
Noisy == PrintT(x)
====
"#;

const CFG: &str = "INIT Init\nNEXT Next\nALIAS Alias\nPOSTCONDITION Post\n";

/// A directory of its own for the spec, removed when the test ends
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn snapshot(test: &str) -> (Dir, StartupSnapshot) {
    let dir = std::env::temp_dir().join(format!(
        "warpspec_interp_snapshot_{}_{test}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("a spec directory");
    let dir = Dir(dir);
    let (spec, cfg) = (dir.0.join("Snap.tla"), dir.0.join("Snap.cfg"));
    std::fs::write(&spec, SPEC).expect("write the spec");
    std::fs::write(&cfg, CFG).expect("write the cfg");
    match startup(&spec, &cfg, &Options::default(), Limits::default()) {
        Ok(StartupOutcome::Ready(s)) => (dir, *s),
        Ok(StartupOutcome::Settled(v)) => panic!("startup settled the check: {v:?}"),
        Err(e) => panic!("startup stopped: {e:?}"),
    }
}

fn state(m: &warpspec_interp::ReferenceMachine<'_>, x: i64, y: &str) -> Vec<Value> {
    vec![Value::Int(x), Value::Str(m.interner().atom(y))]
}

#[test]
fn startup_runs_once_and_thawed_machines_start_where_the_search_starts() {
    let (_dir, snap) = snapshot("once");
    assert_eq!(snap.variables(), ["x", "y"]);
    // TLC prints as it computes Mark at startup and again as it checks the ASSUME
    // (TLC 2026.11.28), and nothing of startup runs again on a thawed machine
    let startup = vec!["\"startup\"".to_string()];
    assert_eq!(snap.prints(), [startup.clone(), startup]);

    for _ in 0..2 {
        let (steps, alias, post, prints) = snap
            .with_machine(Recorded, Limits::default(), |m| {
                let path = [state(m, 0, "a"), state(m, 2, "a"), state(m, 2, "b")];
                let steps = m.replay(&path).expect("the path replays");
                let plan = m.plan();
                let alias = plan.alias.as_ref().and_then(|a| a.op).expect("the ALIAS");
                let alias = m
                    .evaluate(alias, Some((&path[0], &path[1])))
                    .expect("the ALIAS evaluates");
                let post = plan.postconditions[0].op.expect("the POSTCONDITION");
                let post = m.evaluate(post, None).expect("the POSTCONDITION evaluates");
                (
                    steps,
                    alias.to_string(),
                    post == Value::Bool(true),
                    m.prints(),
                )
            })
            .expect("a machine thaws");

        let actions: Vec<&StepAction> = steps.iter().map(|s| &s.action).collect();
        assert_eq!(actions.len(), 3);
        assert_eq!(*actions[0], StepAction::Initial);
        let named = |a: &StepAction| match a {
            StepAction::Next { name, .. } => name.clone(),
            StepAction::Initial => panic!("a successor named Initial"),
        };
        // the operators TLC names these steps by (TLC 2026.11.28), as the check's report names
        // them
        assert_eq!(named(actions[1]), "Inc");
        assert_eq!(named(actions[2]), "Flip");
        assert_eq!(steps[1].state.text, "/\\ x = 2\n/\\ y = \"a\"");
        assert_eq!(steps[2].state.tla["y"], "\"b\"");
        assert_eq!(alias, "[now |-> 0, then |-> 2, name |-> \"a\"]");
        // the register startup set is the thawed machine's, with no startup print again
        assert!(post);
        assert!(prints.is_empty(), "{prints:?}");
    }
}

#[test]
fn a_path_no_behavior_takes_is_refused() {
    let (_dir, snap) = snapshot("refused");
    let refused = snap
        .with_machine(Recorded, Limits::default(), |m| {
            let bad_step = m.replay(&[state(m, 0, "a"), state(m, 1, "a")]);
            let bad_start = m.replay(&[state(m, 2, "a")]);
            (bad_step, bad_start)
        })
        .expect("a machine thaws");
    assert!(
        matches!(refused.0, Err(EvalFailure::Refused(_))),
        "{:?}",
        refused.0
    );
    assert!(
        matches!(refused.1, Err(EvalFailure::Refused(_))),
        "{:?}",
        refused.1
    );
}

#[test]
fn an_effect_free_machine_refuses_a_print_a_recorded_one_keeps_it() {
    let (_dir, snap) = snapshot("effects");
    let noisy = |m: &warpspec_interp::ReferenceMachine<'_>| {
        let op = m.program().op_named("Noisy").expect("Noisy");
        let s = state(m, 1, "a");
        let v = m.evaluate(op, Some((&s, &s)));
        (v.map(|v| v == Value::Bool(true)), m.prints())
    };
    let (free, free_prints) = snap
        .with_machine(NoEffects, Limits::default(), noisy)
        .expect("a machine thaws");
    assert!(matches!(free, Err(EvalFailure::Refused(_))), "{free:?}");
    assert!(free_prints.is_empty());
    let (kept, kept_prints) = snap
        .with_machine(Recorded, Limits::default(), noisy)
        .expect("a machine thaws");
    assert_eq!(kept, Ok(true));
    assert_eq!(kept_prints, [vec!["1".to_string()]]);
}

#[test]
fn snapshots_cross_threads() {
    fn shared<T: Send + Sync>() {}
    shared::<StartupSnapshot>();
}
