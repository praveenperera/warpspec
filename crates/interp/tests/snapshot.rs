//! Startup runs once into a snapshot, and machines thawed from it evaluate the spec on concrete
//! states with exactly the effects their capability grants

use std::path::PathBuf;

use warpspec_interp::{
    CapturedInputs, EvalFailure, Limits, NoEffects, Options, Recorded, StartupOutcome,
    StartupSnapshot, StepAction, Stop, Verdict, startup,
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

/// Runs startup once on the module `text`, named `name`, under the cfg `cfg`, in a
/// directory of the test's own
fn start(test: &str, name: &str, text: &str, cfg: &str) -> (Dir, Result<StartupOutcome, Stop>) {
    let dir = std::env::temp_dir().join(format!(
        "warpspec_interp_snapshot_{}_{test}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("a spec directory");
    let dir = Dir(dir);
    let (spec, conf) = (
        dir.0.join(format!("{name}.tla")),
        dir.0.join(format!("{name}.cfg")),
    );
    std::fs::write(&spec, text).expect("write the spec");
    std::fs::write(&conf, cfg).expect("write the cfg");
    let outcome = startup(&spec, &conf, &Options::default(), Limits::default());
    (dir, outcome)
}

fn ready(test: &str, name: &str, text: &str, cfg: &str) -> (Dir, StartupSnapshot) {
    match start(test, name, text, cfg) {
        (dir, Ok(StartupOutcome::Ready(s))) => (dir, *s),
        (_, Ok(StartupOutcome::Settled { verdict, .. })) => {
            panic!("startup settled the check: {verdict:?}")
        }
        (_, Err(e)) => panic!("startup stopped: {e:?}"),
    }
}

fn snapshot(test: &str) -> (Dir, StartupSnapshot) {
    ready(test, "Snap", SPEC, CFG)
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
            .with_machine(Recorded::default(), Limits::default(), |m| {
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
        .with_machine(Recorded::default(), Limits::default(), |m| {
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
        .with_machine(Recorded::default(), Limits::default(), noisy)
        .expect("a machine thaws");
    assert_eq!(kept, Ok(true));
    assert_eq!(kept_prints, [vec!["1".to_string()]]);
}

#[test]
fn snapshots_cross_threads() {
    fn shared<T: Send + Sync>() {}
    shared::<StartupSnapshot>();
}

const PLAIN_CFG: &str = "INIT Init\nNEXT Next\n";

/// TLC prints what an ASSUME prints before it finds the ASSUME false, and a startup that
/// settles keeps those lines
#[test]
fn a_settled_startup_keeps_what_it_printed() {
    let text = "---- MODULE Early ----\nEXTENDS TLC\nVARIABLE x\n\
                ASSUME PrintT(\"before\") /\\ FALSE\nInit == x = 0\nNext == x' = x\n====\n";
    match start("settled", "Early", text, PLAIN_CFG).1 {
        Ok(StartupOutcome::Settled {
            verdict: Verdict::Assumption { .. },
            prints,
            ..
        }) => assert_eq!(prints, [vec!["\"before\"".to_string()]]),
        Ok(StartupOutcome::Settled { verdict, .. }) => panic!("settled otherwise: {verdict:?}"),
        Ok(StartupOutcome::Ready(_)) => panic!("a false ASSUME let the search start"),
        Err(e) => panic!("startup stopped: {e:?}"),
    }
}

/// Neither a machine granted no effects nor one that records them reads a file: a recorded
/// one reads only the inputs its caller supplied, an environment here, and a definition
/// reading the state is computed on the step, not at startup
#[test]
fn a_machine_without_the_host_refuses_to_read_a_file() {
    let data = Dir(std::env::temp_dir().join(format!(
        "warpspec_interp_snapshot_{}_data",
        std::process::id()
    )));
    std::fs::create_dir_all(&data.0).expect("a data directory");
    let file = data.0.join("one.json");
    std::fs::write(&file, "[1]").expect("write the data");
    let text = format!(
        "---- MODULE Reads ----\nEXTENDS Naturals, Json\nVARIABLE x\nInit == x = 0\n\
         Next == x' = x\nRead == JsonDeserialize(\"{}\") = <<x + 1>>\n====\n",
        file.display()
    );
    let (_dir, snap) = ready("file", "Reads", &text, PLAIN_CFG);
    let read = |recorded: bool| {
        let eval = |m: &warpspec_interp::ReferenceMachine<'_>| {
            let op = m.program().op_named("Read").expect("Read");
            let s = [Value::Int(0)];
            m.evaluate(op, Some((&s, &s))).map(|v| v == Value::TRUE)
        };
        if recorded {
            let inputs = CapturedInputs::with_environment(vec![("K".into(), "v".into())]);
            snap.with_machine(Recorded::with_inputs(inputs), Limits::default(), eval)
        } else {
            snap.with_machine(NoEffects, Limits::default(), eval)
        }
        .expect("a machine")
    };
    for recorded in [false, true] {
        match read(recorded) {
            Err(EvalFailure::Refused(why)) => {
                assert!(why.contains("Json!JsonDeserialize"), "{why}");
                assert!(why.contains("may not read the host"), "{why}");
            }
            other => panic!("recorded {recorded}: {other:?}"),
        }
    }
}

/// TLCCache keeps what startup cached in the machine that cached it, so a snapshot of it is
/// refused rather than thawed with the cache empty, where a hit TLC takes would compute again
#[test]
fn a_startup_that_fills_tlc_cache_is_not_frozen() {
    let text = "---- MODULE Cached ----\nEXTENDS Naturals, TLC, TLCExt\nVARIABLE x\n\
                F(k) == TLCCache(k + 1, k)\nASSUME F(1) = 2\nInit == x = 0\n\
                Next == x' = x\n====\n";
    match start("cache", "Cached", text, PLAIN_CFG).1 {
        Err(Stop::Unsupported(why)) => assert!(why.contains("TLCCache"), "{why}"),
        Err(e) => panic!("stopped otherwise: {e:?}"),
        Ok(StartupOutcome::Ready(_)) => panic!("a filled TLCCache was frozen"),
        Ok(StartupOutcome::Settled { verdict, .. }) => panic!("settled: {verdict:?}"),
    }
}
