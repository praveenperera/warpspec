use super::*;
use std::collections::BTreeMap;
use std::sync::atomic::Ordering;
use color_eyre::eyre::Result;
use serde_json::json;
use crate::generated::{GenSink, InitReplay, InvFailure, OverflowAction, Spec};
use warpspec_trace::{Goal, Keep, reconstruct_goals};
use super::expand::{HostExpand, StopPolicy};


use crate::generated::{pruned_kept_trace, pruned_unshown, trace_deadinv, trace_deadlock, trace_diehard, trace_hanoi, trace_invdepths, trace_mcdieharder, trace_missionaries, trace_overflow, trace_pruned, trace_pruned_init, trace_rich, trace_samelevel, trace_twoinv, trace_values, trace_wideseq};

impl RenderOutcome {
    /// The trace of a run whose every state prints
    #[track_caller]
    pub(crate) fn shown(self) -> Rendered {
        match self {
            Self::Rendered(r) => r,
            Self::Unprintable(_) => panic!("a state that does not print"),
        }
    }
}

/// One state of a TLC counterexample: the action into it and each variable's value
#[derive(Debug)]
pub(crate) struct TlcState {
    pub action: String,
    pub vars: BTreeMap<String, String>,
}

/// How a TLC liveness counterexample closes its cycle
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum TlcLoop {
    /// `Back to state N: <A>`
    Back(usize, String),
    /// `State N: Stuttering`, the last state repeating forever
    Stuttering,
}

/// The text of the TLC log `log` under results/tlc
fn tlc_log(log: &str) -> String {
    let path = format!("{}/../../results/tlc/{log}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"))
}

/// The counterexample a single-worker TLC log prints
fn tlc_trace(log: &str) -> Vec<TlcState> {
    tlc_states(&tlc_log(log)).0
}

/// The liveness counterexample a single-worker TLC log prints, with how its cycle closes
pub(crate) fn tlc_lasso(log: &str) -> (Vec<TlcState>, TlcLoop) {
    let (states, back) = tlc_states(&tlc_log(log));
    (states, back.expect("a TLC liveness counterexample closes its cycle"))
}

/// The operator an action header names: TLC 1.8 and later add a split action's constant
/// arguments (`Acquire(Q)`), which TLC 1.7 and a trace's `action` leave off
fn bare(header: &str) -> String {
    op_name(header).to_string()
}

/// The states of a TLC counterexample, and the line that closes a liveness one's cycle
fn tlc_states(text: &str) -> (Vec<TlcState>, Option<TlcLoop>) {
    let mut out: Vec<TlcState> = Vec::new();
    let mut last: Option<String> = None;
    let mut on = false;
    let mut back = None;
    for line in text.lines() {
        if line.starts_with("Error: The behavior up to this point is:") || line.starts_with("Error: The following behavior constitutes a counter-example:") {
            on = true;
            continue;
        }

        if !on {
            continue;
        }

        // an error in Next follows its trace with where TLC was evaluating
        if line.starts_with(|c: char| c.is_ascii_digit()) || line.starts_with("Finished") || line.starts_with("Error:") {
            break;
        }

        if let Some(rest) = line.strip_prefix("Back to state ") {
            let (n, a) = rest.split_once(": <").unwrap();
            back = Some(TlcLoop::Back(n.parse().unwrap(), bare(a.split(" line ").next().unwrap().trim_end_matches('>'))));
            break;
        }

        if line.starts_with("State ") && line.ends_with(": Stuttering") {
            back = Some(TlcLoop::Stuttering);
            break;
        }

        if let Some(rest) = line.strip_prefix("State ") {
            let inner = rest.split_once('<').unwrap().1.trim_end_matches('>');
            let action = bare(inner.split(" line ").next().unwrap());
            out.push(TlcState { action, vars: BTreeMap::new() });
            last = None;
        } else if line.trim().is_empty() {
            last = None;
        } else if let Some((name, value)) = line.trim_start_matches("/\\ ").split_once(" = ")
            && (line.starts_with("/\\ ") || last.is_none())
        {
            out.last_mut().unwrap().vars.insert(name.to_string(), value.to_string());
            last = Some(name.to_string());
        } else {
            // TLC wraps a long value onto more lines
            let name = last.clone().expect("a value line before any variable");
            let v = out.last_mut().unwrap().vars.get_mut(&name).unwrap();
            v.push(' ');
            v.push_str(line.trim());
        }
    }

    (out, back)
}

/// TLA+ value text with set members, record fields and function pairs sorted, so two
/// printings of one value compare equal whatever order each chose
pub(crate) fn canon(text: &str) -> String {
    fn list(t: &[char], i: &mut usize, close: &str, sep: &str) -> Vec<String> {
        let mut xs = Vec::new();
        loop {
            skip(t, i);
            if at(t, *i, close) {
                *i += close.len();
                return xs;
            }

            xs.push(value(t, i));
            skip(t, i);
            if at(t, *i, sep) {
                *i += sep.len();
            }
        }
    }

    fn skip(t: &[char], i: &mut usize) {
        while *i < t.len() && t[*i].is_whitespace() {
            *i += 1;
        }
    }

    fn at(t: &[char], i: usize, s: &str) -> bool {
        s.chars().enumerate().all(|(k, c)| t.get(i + k) == Some(&c))
    }

    fn value(t: &[char], i: &mut usize) -> String {
        skip(t, i);
        if at(t, *i, "<<") {
            *i += 2;
            return format!("<<{}>>", list(t, i, ">>", ",").join(", "));
        }

        match t[*i] {
            '{' => {
                *i += 1;
                let mut xs = list(t, i, "}", ",");
                xs.sort();
                format!("{{{}}}", xs.join(", "))
            }
            '[' => {
                *i += 1;
                let mut xs = list(t, i, "]", ",");
                xs.sort();
                format!("[{}]", xs.join(", "))
            }
            '(' => {
                *i += 1;
                let mut xs = list(t, i, ")", "@@");
                xs.sort();
                format!("({})", xs.join(" @@ "))
            }
            _ => {
                let start = *i;
                if t[*i] == '"' {
                    // past the closing quote, which no backslash escapes
                    *i += 1;
                    while t[*i] != '"' {
                        *i += if t[*i] == '\\' { 2 } else { 1 };
                    }

                    *i += 1;
                } else {
                    while *i < t.len() && (t[*i].is_alphanumeric() || t[*i] == '_' || t[*i] == '-') {
                        *i += 1;
                    }
                }

                let atom: String = t[start..*i].iter().collect();
                // a record field or a function pair carries its value along
                skip(t, i);
                for arrow in ["|->", ":>"] {
                    if at(t, *i, arrow) {
                        *i += arrow.len();
                        return format!("{atom} {arrow} {}", value(t, i));
                    }
                }

                atom
            }
        }
    }

    let t: Vec<char> = text.chars().collect();
    let mut i = 0;
    value(&t, &mut i)
}

/// What a fixture's run stops on
enum Want {
    Invariant(&'static str),
    Deadlock,
    Overflow,
}

/// Every successor Next emits from a state, and whether one left the encoding
struct Kids<St> {
    kids: Vec<St>,
    overflowed: bool,
}

impl<St: Copy> GenSink<St> for Kids<St> {
    fn generated(&mut self) {}

    fn emit(&mut self, s: &St) {
        self.kids.push(*s);
    }

    fn overflow(&mut self) {
        self.overflowed = true;
    }

    fn pruned(&mut self, _: u32) {}
}

fn successors_of<P: Spec>(s: &P::St) -> (u32, Vec<P::St>) {
    let mut c = Kids { kids: Vec::new(), overflowed: false };
    let n = P::successors(s, false, &mut c);
    (n, c.kids)
}

fn fails<P: Spec>(s: &P::St, target: Target) -> bool {
    match target {
        Target::Invariant(_) | Target::KeptInvariant(_) | Target::PrunedInvariant(_) => P::invariants_hold(s) != 0,
        Target::Deadlock => successors_of::<P>(s).0 == 0,
        Target::Overflow => {
            let mut c = Kids { kids: Vec::new(), overflowed: false };
            P::successors(s, false, &mut c);
            c.overflowed
        }
        Target::Property(..) | Target::Atom(_) => unreachable!("no search looks for a property's state"),
    }
}

/// The least depth of a failing state, from a plain BFS that keeps no parents
fn failing_depth<P: Spec>(target: Target) -> usize {
    let mut seen = HashSet::new();
    let mut level: Vec<P::St> = P::init().iter().copied().filter(|s| seen.insert(P::fp(s))).collect();
    for d in 0.. {
        assert!(!level.is_empty(), "no failing state");
        if level.iter().any(|s| fails::<P>(s, target)) {
            return d;
        }

        level = level.iter().flat_map(|s| successors_of::<P>(s).1).filter(|t| seen.insert(P::fp(t))).collect();
    }

    unreachable!()
}

/// How many distinct states a BFS reaches up to and including the first failing depth
fn failing_states<P: Spec>(target: Target) -> usize {
    let mut seen = HashSet::new();
    let mut level: Vec<P::St> = P::init().iter().copied().filter(|s| seen.insert(P::fp(s))).collect();
    while !level.iter().any(|s| fails::<P>(s, target)) {
        level = level.iter().flat_map(|s| successors_of::<P>(s).1).filter(|t| seen.insert(P::fp(t))).collect();
    }

    seen.len()
}

/// Reconstructs the fixture's trace and checks it step by step against the model and
/// against TLC's counterexample in `log`; `same` when that is the only shortest path TLC's
/// order and ours can pick, so the states must match too
fn check<P: Spec>(want: Want, log: &str, same: bool) -> Path<P::St> {
    let target = match want {
        Want::Invariant(n) => Target::Invariant(1 + P::meta().invariant_names.iter().position(|x| *x == n).unwrap() as u32),
        Want::Deadlock => Target::Deadlock,
        Want::Overflow => Target::Overflow,
    };
    let path = reconstruct::<P>(target, PrunedChecks::Checked, 1, 1 << 20).unwrap();
    // the trace does not depend on how many threads search
    let par = reconstruct::<P>(target, PrunedChecks::Checked, 4, 1 << 20).unwrap();
    assert_eq!(path.slots, par.slots);
    assert!(path.states.iter().zip(&par.states).all(|(a, b)| a.as_ref() == b.as_ref()));
    assert_eq!(path.states.len(), path.slots.len() + 1);

    // (a) it starts in Init
    assert!(P::init().iter().any(|s| s.as_ref() == path.states[0].as_ref()));
    // (b) each step is a successor Next emits, built by the slot named for it
    for (i, w) in path.states.windows(2).enumerate() {
        assert!(successors_of::<P>(&w[0]).1.iter().any(|t| t.as_ref() == w[1].as_ref()), "step {} is no successor", i + 1);
        let mut built = false;
        P::traced_successors(&w[0], &mut |k, t| built |= k == path.slots[i] && t.as_ref() == w[1].as_ref());
        assert!(built, "slot {} does not build step {}", path.slots[i], i + 1);
    }

    // (c) only the last state fails, as the run reported
    let (last, rest) = path.states.split_last().unwrap();
    assert!(rest.iter().all(|s| !fails::<P>(s, target)));
    match target {
        Target::Invariant(code) | Target::KeptInvariant(code) | Target::PrunedInvariant(code) => assert_eq!(P::invariants_hold(last), code),
        Target::Deadlock => assert_eq!(successors_of::<P>(last).0, 0),
        Target::Overflow => assert!(fails::<P>(last, target)),
        Target::Property(..) | Target::Atom(_) => unreachable!("no search looks for a property's state"),
    }

    // (d) it is as long as the BFS depth of the first failure
    assert_eq!(path.states.len() - 1, failing_depth::<P>(target));

    // TLC's counterexample has the same length, actions and values
    let tlc = tlc_trace(log);
    assert_eq!(tlc.len(), path.states.len(), "TLC's trace length");
    for (i, (s, t)) in path.states.iter().zip(&tlc).enumerate() {
        let action = if i == 0 { "Initial predicate" } else { op_name(P::meta().slot_names[path.slots[i - 1] as usize]) };
        assert_eq!(action, t.action, "state {}", i + 1);
        assert_eq!(t.vars.len(), P::meta().var_names.len());
        if !same {
            continue;
        }

        for (j, name) in P::meta().var_names.iter().enumerate() {
            let mut ours = String::new();
            P::fmt_var(s, j, &mut ours).unwrap();
            assert_eq!(canon(&ours), canon(&t.vars[*name]), "state {} variable {name}", i + 1);
        }
    }

    let inv = match want {
        Want::Invariant(n) => Some(InvFailure::Violated(P::meta().invariant_names.iter().find(|x| **x == n).unwrap())),
        Want::Deadlock | Want::Overflow => None,
    };
    let r = render::<P>(&path, inv, PrunedChecks::Checked).unwrap().shown();
    assert_eq!(r.json["trace"].as_array().unwrap().len(), path.states.len());
    assert!(r.text.contains(&format!("State {}: <", path.states.len())));
    path
}

#[test]
fn diehard() {
    let _runtime = crate::rt::test_support::runtime_alone();
    let p = check::<trace_diehard::Params>(Want::Invariant("NotSolved"), "examples/diehard_diehard-w1.log", true);
    assert_eq!(p.states.len(), 7);
    let r = render::<trace_diehard::Params>(&p, Some(InvFailure::Violated("NotSolved")), PrunedChecks::Checked).unwrap().shown();
    assert!(r.text.starts_with(
        "Error: Invariant NotSolved is violated.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\n/\\ big = 0\n/\\ small = 0\n\nState 2: <FillBigJug>\n/\\ big = 5\n"
    ));
    assert!(r.text.ends_with("State 7: <BigToSmall>\n/\\ big = 4\n/\\ small = 3\n\n"));
    assert_eq!(r.json["trace"][6]["vars"], json!({"big": 4, "small": 3}));
    assert_eq!(r.json["violation"], json!({"kind": "invariant", "name": "NotSolved"}));
}

#[test]
fn mcdieharder() {
    let _runtime = crate::rt::test_support::runtime_alone();
    check::<trace_mcdieharder::Params>(Want::Invariant("NotSolved"), "examples/diehard_mcdieharder-w1.log", true);
}

#[test]
fn missionaries() {
    let _runtime = crate::rt::test_support::runtime_alone();
    // TLC walks SUBSET of the bank in another order, so it finds another crossing of the
    // same length
    let p = check::<trace_missionaries::Params>(Want::Invariant("Solution"), "examples/missionariesandcannibals_missionariesandcannibals-w1.log", false);
    assert_eq!(p.states.len(), 12);
}

#[test]
fn hanoi() {
    let _runtime = crate::rt::test_support::runtime_alone();
    let p = check::<trace_hanoi::Params>(Want::Invariant("NotSolved"), "examples/tower_of_hanoi_hanoi_toolbox_model_1_mc-w1.log", true);
    // 31 moves for 5 disks
    assert_eq!(p.states.len(), 32);
}

#[test]
fn deadlock() {
    let _runtime = crate::rt::test_support::runtime_alone();
    let p = check::<trace_deadlock::Params>(Want::Deadlock, "regress/trace_deadlock-w1.log", true);
    let r = render::<trace_deadlock::Params>(&p, None, PrunedChecks::Checked).unwrap().shown();
    assert!(r.text.starts_with("Error: Deadlock reached.\nError: The behavior up to this point is:\n"));
    assert_eq!(r.json["violation"], json!({"kind": "deadlock", "name": null}));
    assert_eq!(r.json["trace"][2]["action"], json!("Acquire"));
    assert_eq!(r.json["trace"][2]["call"], json!("Acquire(Q)"));
    assert_eq!(r.json["trace"][2]["vars"]["owner"], json!({"a": "P", "b": "Q"}));
}

#[test]
fn rich_multiword() {
    let _runtime = crate::rt::test_support::runtime_alone();
    type P = trace_rich::Params;
    const { assert!(trace_rich::W > 1) };
    let p = check::<P>(Want::Invariant("Safe"), "regress/trace_rich-w1.log", true);
    let last = p.states.last().unwrap();
    let var = |n: &str| P::decode_var(last, P::meta().var_names.iter().position(|x| *x == n).unwrap()).unwrap().to_json();
    assert_eq!(var("msgs"), json!([{"from": "p1", "val": 0}, {"from": "p2", "val": 1}]));
    assert_eq!(var("trail"), json!([{"n": 0, "who": "p1"}, {"n": 0, "who": "p2"}]));
    assert_eq!(var("hist"), json!({"p1": [0, 7], "p2": [1, 7], "p3": []}));
    assert_eq!(var("pair"), json!([0, "x"]));
    assert_eq!(var("info"), json!({"count": 2, "last": "p2", "ok": true}));
    assert_eq!(var("queue"), json!(["p1", "p2", "p3"]));
    assert_eq!(var("seen"), json!([true, false]));
    let mut text = String::new();
    P::fmt_var(last, P::meta().var_names.iter().position(|x| *x == "trail").unwrap(), &mut text).unwrap();
    // TLC prints `who` first, the field it interned first (regress/trace_rich-w1.log)
    assert_eq!(text, "<<[who |-> p1, n |-> 0], [who |-> p2, n |-> 0]>>");
}

#[test]
fn sequences_past_two_words_print_as_tlc() {
    let _runtime = crate::rt::test_support::runtime_alone();
    type P = trace_wideseq::Params;
    const { assert!(trace_wideseq::W >= 4) };
    let p = check::<P>(Want::Invariant("Bad"), "regress/trace_wideseq-w1.log", true);
    let last = p.states.last().unwrap();
    let s = P::meta().var_names.iter().position(|x| *x == "s").unwrap();
    let want: Vec<i64> = (4..=19).map(|i| 50 * i).collect();
    assert_eq!(P::decode_var(last, s).unwrap().to_json(), json!(want));
    let mut text = String::new();
    P::fmt_var(last, s, &mut text).unwrap();
    let items: Vec<String> = want.iter().map(i64::to_string).collect();
    assert_eq!(text, format!("<<{}>>", items.join(", ")));
}

#[test]
fn canon_sorts() {
    let _runtime = crate::rt::test_support::runtime_alone();
    assert_eq!(canon("{m1, c1}"), canon("{c1,  m1}"));
    assert_eq!(canon("[E |-> {m1, c2}, W |-> {}]"), canon("[W |-> {}, E |-> {c2, m1}]"));
    assert_ne!(canon("<<1, 2>>"), canon("<<2, 1>>"));
    assert_eq!(canon(r#"("ok" :> "a\"," @@ "node-1" :> 0)"#), r#"("node-1" :> 0 @@ "ok" :> "a\",")"#);
}

#[test]
fn values_print_as_tlc() {
    let _runtime = crate::rt::test_support::runtime_alone();
    type P = trace_values::Params;
    const { assert!(trace_values::W > 1) };
    let p = check::<P>(Want::Invariant("Inv"), "regress/trace_values-w1.log", true);
    let last = p.states.last().unwrap();
    let ix = |n: &str| P::meta().var_names.iter().position(|x| *x == n).unwrap();
    let text = |n: &str| {
        let mut t = String::new();
        P::fmt_var(last, ix(n), &mut t).unwrap();
        t
    };
    assert_eq!(text("str"), r#""say \"hi\"\n\\""#);
    assert_eq!(text("fn"), r#"("node-1" :> 0 @@ "ok" :> 0)"#);
    assert_eq!(text("sub"), "{{}, {a}}");
    assert_eq!(text("big"), "{1, 70}");
    let var = |n: &str| P::decode_var(last, ix(n)).unwrap().to_json();
    assert_eq!(var("str"), json!("say \"hi\"\n\\"));
    assert_eq!(var("fn"), json!({"node-1": 0, "ok": 0}));
    assert_eq!(var("sub"), json!([[], ["a"]]));
    assert_eq!(var("big"), json!([1, 70]));
}

/// `Val::write_tla` over `decode_var` writes what the model's own `fmt_var` writes, on
/// the first few thousand states a breadth-first search of the model reaches
fn text_matches_model<P: Spec>() {
    let mut seen = HashSet::new();
    let mut level: Vec<P::St> = P::init().to_vec();
    let mut checked = 0;
    while !level.is_empty() && checked < 5000 {
        let mut next = Vec::new();
        for s in &level {
            if !seen.insert(P::fp(s)) {
                continue;
            }
            for i in 0..P::meta().var_names.len() {
                let (mut want, mut got) = (String::new(), String::new());
                P::fmt_var(s, i, &mut want).unwrap();
                P::decode_var(s, i).unwrap().write_tla(&mut got);
                assert_eq!(got, want, "{} variable {}", P::meta().name, P::meta().var_names[i]);
            }
            checked += 1;
            next.extend(successors_of::<P>(s).1);
        }
        level = next;
    }
    assert!(checked > 1, "{}: only {checked} states", P::meta().name);
}

#[test]
fn val_text_matches_generated_text() {
    let _runtime = crate::rt::test_support::runtime_alone();
    text_matches_model::<trace_values::Params>();
    text_matches_model::<trace_rich::Params>();
    text_matches_model::<trace_hanoi::Params>();
    text_matches_model::<trace_wideseq::Params>();
}

#[test]
fn json_keys_stay_apart() {
    let _runtime = crate::rt::test_support::runtime_alone();
    let f = Val::Fun(vec![(Val::Model("p"), Val::Int(1)), (Val::Str("p"), Val::Int(2))]);
    assert_eq!(f.to_json(), json!([["p", 1], ["p", 2]]));
    let g = Val::Fun(vec![(Val::Model("p"), Val::Int(1)), (Val::Model("q"), Val::Int(2))]);
    assert_eq!(g.to_json(), json!({"p": 1, "q": 2}));
}

#[test]
fn trace_ends_in_pruned_successor() {
    let _runtime = crate::rt::test_support::runtime_alone();
    // TLC checks Inv on x = 4, which CONSTRAINT prunes, so its trace ends in a state the
    // search never keeps, printed from the slot's own values
    type P = trace_pruned::Params;
    let code = 1 + P::meta().invariant_names.iter().position(|x| *x == "Inv").unwrap() as u32;
    let path =
        reconstruct::<P>(Target::Invariant(code), PrunedChecks::Checked, 1, 1 << 20).unwrap();
    let par =
        reconstruct::<P>(Target::Invariant(code), PrunedChecks::Checked, 4, 1 << 20).unwrap();
    assert_eq!(path.slots, par.slots);
    assert_eq!(path.pruned, par.pruned);
    let Some(PrunedEnd::Successor { slot, .. }) = &path.pruned else {
        panic!(
            "the trace should end in a pruned successor, not {:?}",
            path.pruned
        );
    };
    assert_eq!(P::meta().slot_names[*slot as usize], "Up(2)");
    assert!(path.states.iter().all(|s| P::invariants_hold(s) == 0));

    let r = render::<P>(&path, Some(InvFailure::Violated("Inv")), PrunedChecks::Checked).unwrap().shown();
    let steps = r.json["trace"].as_array().unwrap();
    let tlc = tlc_trace("regress/trace_pruned-w1.log");
    assert_eq!(steps.len(), 3);
    assert_eq!(tlc.len(), steps.len());
    for (i, (step, t)) in steps.iter().zip(&tlc).enumerate() {
        assert_eq!(step["action"], t.action.as_str(), "state {}", i + 1);
        for name in P::meta().var_names {
            assert_eq!(
                canon(step["tla"][*name].as_str().unwrap()),
                canon(&t.vars[*name]),
                "state {} variable {name}",
                i + 1
            );
        }
    }
    assert_eq!(steps[2]["pruned"], true);
    assert_eq!(steps[2]["call"], "Up(2)");
    assert_eq!(steps[2]["vars"]["pair"], json!([2, 4]));
    assert_eq!(steps[2]["vars"]["r"], json!({"a": 4, "b": "hi"}));
    assert!(
        r.text.contains(
            "State 3: <Up>\n/\\ x = 4\n/\\ pair = {2, 4}\n/\\ r = [a |-> 4, b |-> \"hi\"]"
        ),
        "{}",
        r.text
    );
}

#[test]
fn trace_of_pruned_initial_state() {
    let _runtime = crate::rt::test_support::runtime_alone();
    // TLC checks Low on x = 3, an initial state CONSTRAINT prunes
    type P = trace_pruned_init::Params;
    let path =
        reconstruct::<P>(Target::Invariant(1), PrunedChecks::Checked, 1, 1 << 20).unwrap();
    assert!(path.states.is_empty());
    assert_eq!(path.pruned, Some(PrunedEnd::Init(0)));
    let r = render::<P>(&path, Some(InvFailure::Violated("Low")), PrunedChecks::Checked).unwrap().shown();
    let log = std::fs::read_to_string(format!(
        "{}/../../results/tlc/regress/trace_pruned_init-w1.log",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap();
    assert!(log.contains("Error: Invariant Low is violated by the initial state:\nx = 3\n"));
    assert_eq!(
        r.text,
        "Error: Invariant Low is violated by the initial state:\nx = 3\n\n"
    );
    assert_eq!(r.json["trace"][0]["vars"]["x"], json!(3));
}

#[test]
fn trace_ends_where_its_run_stopped() {
    let _runtime = crate::rt::test_support::runtime_alone();
    // Inv fails first on the pruned x = 3, which TLC reports, then on the kept x = 2, where
    // a run that skips pruned states stops instead
    type P = pruned_kept_trace::Params;
    let x = |s: &<P as Spec>::St| match P::decode_var(s, 0).unwrap() {
        Val::Int(x) => x,
        v => panic!("x is not an integer: {v:?}"),
    };
    let checked =
        reconstruct::<P>(Target::Invariant(1), PrunedChecks::Checked, 2, 1 << 20).unwrap();
    assert_eq!(checked.states.iter().map(x).collect::<Vec<_>>(), [0]);
    let Some(PrunedEnd::Successor { slot, .. }) = checked.pruned else {
        panic!(
            "the checked run's trace should end in the pruned x = 3, not {:?}",
            checked.pruned
        );
    };
    assert_eq!(P::meta().slot_names[slot as usize], "Jump");
    let r = render::<P>(&checked, Some(InvFailure::Violated("Inv")), PrunedChecks::Checked).unwrap().shown();
    assert!(r.text.ends_with("State 2: <Jump>\nx = 3\n\n"), "{}", r.text);

    let unchecked =
        reconstruct::<P>(Target::Invariant(1), PrunedChecks::Unchecked, 2, 1 << 20).unwrap();
    assert_eq!(
        unchecked.states.iter().map(x).collect::<Vec<_>>(),
        [0, 1, 2]
    );
    assert_eq!(unchecked.pruned, None);
}

#[test]
fn unprintable_pruned_value_costs_only_the_trace() {
    let _runtime = crate::rt::test_support::runtime_alone();
    // Inv fails on the pruned y = 2, whose vals is a set literal over x's 0..10000, which
    // the trace cannot print; the path is still found and the render says why it fails
    type P = pruned_unshown::Params;
    let code = 1 + P::meta().invariant_names.iter().position(|x| *x == "Inv").unwrap() as u32;
    let path =
        reconstruct::<P>(Target::Invariant(code), PrunedChecks::Checked, 1, 1 << 20).unwrap();
    assert_eq!(path.states.len(), 2);
    assert!(
        matches!(path.pruned, Some(PrunedEnd::Successor { .. })),
        "{:?}",
        path.pruned
    );
    let outcome = render::<P>(&path, Some(InvFailure::Violated("Inv")), PrunedChecks::Checked).unwrap();
    assert!(matches!(outcome, RenderOutcome::Unprintable(Unprintable { var: "vals" })));
}

#[test]
fn trace_to_reported_invariant() {
    let _runtime = crate::rt::test_support::runtime_alone();
    // TLC stops at x = 1 and reports B, though A (the lower code) fails at the same depth
    type P = trace_twoinv::Params;
    let p = check::<P>(Want::Invariant("B"), "regress/trace_twoinv-w1.log", true);
    assert_eq!(p.states.len(), 2);
    let a = reconstruct::<P>(Target::Invariant(1), PrunedChecks::Checked, 1, 16).unwrap();
    let x = |path: &Path<<P as Spec>::St>| P::decode_var(&path.states[1], 0).unwrap();
    assert_eq!(x(&a), Val::Int(2));
    assert_eq!(x(&p), Val::Int(1));
}

#[test]
fn one_search_traces_every_target() {
    let _runtime = crate::rt::test_support::runtime_alone();
    type P = trace_twoinv::Params;
    let both = reconstruct_all::<P>(&[Target::Invariant(2), Target::Invariant(1), Target::Deadlock], PrunedChecks::Checked, 2, 16);
    let x = |p: &Path<<P as Spec>::St>| P::decode_var(p.states.last().unwrap(), 0).unwrap();
    assert_eq!(x(both[0].as_ref().unwrap()), Val::Int(1));
    assert_eq!(x(both[1].as_ref().unwrap()), Val::Int(2));
    // TraceTwoInv never deadlocks, which leaves the others their paths
    let e = both[2].as_ref().unwrap_err().to_string();
    assert!(e.contains("without reaching the failure"), "{e}");
}

#[test]
fn overflow_in_next_traces_to_the_state_and_names_the_action() {
    let _runtime = crate::rt::test_support::runtime_alone();
    // TLC stops on a division by zero computing a successor of x = 2, after Inc twice
    type P = trace_overflow::Params;
    let p = check::<P>(Want::Overflow, "regress/trace_overflow-w1.log", true);
    assert_eq!(p.states.len(), 3);
    let r = render::<P>(&p, None, PrunedChecks::Checked).unwrap().shown();
    assert!(r.text.starts_with("Error: Evaluating action Div failed computing a successor of state 3.\nError: The behavior up to this point is:\nState 1: <Initial predicate>\nx = 0\n"), "{}", r.text);
    assert!(r.text.ends_with("State 3: <Inc>\nx = 2\n\n"), "{}", r.text);
    assert_eq!(r.json["violation"], json!({"kind": "evaluation error", "name": "Div", "raised": "module", "site": 0, "stage": "next"}));
    assert_eq!(r.json["trace"][2]["vars"], json!({"x": 2}));
}

#[test]
fn deadlock_outranks_a_deeper_invariant() {
    let _runtime = crate::rt::test_support::runtime_alone();
    // x = 1 deadlocks at depth 1 and x = 3 fails Inv at depth 2, both found expanding
    // depth 1; TLC expands x = 1 first, and the deadlock's trace is the shorter
    let p = check::<trace_deadinv::Params>(Want::Deadlock, "regress/dead_before_inv-w1.log", true);
    assert_eq!(p.states.len(), 2);
}

#[test]
fn shallower_invariant_failure_ends_the_trace() {
    let _runtime = crate::rt::test_support::runtime_alone();
    // Inv1 (code 1) fails at depth 3 and Inv2 (code 2) at depth 1: the run stops at depth
    // 1 on Inv2, and the trace for its code ends there
    type P = trace_invdepths::Params;
    let p = check::<P>(Want::Invariant("Inv2"), "regress/trace_inv_depths-w1.log", true);
    assert_eq!(p.states.len(), 2);
    // a trace for Inv1 alone would run to depth 3, which the run never reaches
    assert_eq!(reconstruct::<P>(Target::Invariant(1), PrunedChecks::Checked, 2, 64).unwrap().states.len(), 4);
}

#[test]
fn same_level_failure_across_workers() {
    let _runtime = crate::rt::test_support::runtime_alone();
    // level 60 spans two of the search's chunks; the invariant's trace goes through
    // a = 60 whatever the thread count
    let p = check::<trace_samelevel::Params>(Want::Invariant("Inv"), "regress/same_level-w1.log", true);
    assert_eq!(p.states.len(), 62);
}

#[test]
fn trace_limit() {
    let _runtime = crate::rt::test_support::runtime_alone();
    // hiding the trace must not lower the default search capacity
    assert_eq!(recovery_limit::<trace_deadlock::Params>(1 << 26), 1 << 26);
    type P = trace_deadlock::Params;
    // the deadlock is at depth 2, and its trace needs no state past it
    let kept = |limit| {
        reconstruct::<P>(Target::Deadlock, PrunedChecks::Checked, 2, limit)
            .map(|p| p.states.len())
    };
    let through = failing_states::<P>(Target::Deadlock);
    assert_eq!(kept(through as u64).unwrap(), 3);
    let e = kept(1).unwrap_err();
    assert!(matches!(e.downcast_ref::<SearchFailure>(), Some(SearchFailure::Limit(1))), "{e}");

    // an invariant fails in the level that passes the limit, which yields no trace
    type D = trace_diehard::Params;
    // NotSolved, the second invariant
    let target = Target::Invariant(2);
    let through = failing_states::<D>(target) as u64;
    assert_eq!(reconstruct::<D>(target, PrunedChecks::Checked, 2, through).unwrap().states.len(), 7);
    let e = reconstruct::<D>(target, PrunedChecks::Checked, 2, through - 1).unwrap_err().to_string();
    assert!(e.contains("--trace-limit"), "{e}");
}

#[test]
fn only_a_reached_fork_proves_the_action_exceeds_the_cap() {
    let _runtime = crate::rt::test_support::runtime_alone();
    let cap = u64::from(warpspec_abi::MULT_MAX);
    let fork = Some(warpspec_abi::FORK_SITE);
    assert!(Reach::Built.exceeds_cap(fork, cap));
    assert!(!Reach::Built.exceeds_cap(fork, cap + 1));
    assert!(!Reach::Built.exceeds_cap(None, cap));
    assert!(!Reach::Skipped.exceeds_cap(fork, cap));
    assert!(!Reach::Unknown.exceeds_cap(fork, cap));
}

/// A slot past the one a trace ends at is surely skipped only where both have names and
/// they differ; `NO_SLOT`, which names no action, may be in the same one
#[test]
fn reach_skips_only_a_later_slot_of_another_name() {
    let _runtime = crate::rt::test_support::runtime_alone();
    let names = ["A", "A", "B"];
    assert_eq!(Reach::of(&names, 0, 1), Reach::Built);
    assert_eq!(Reach::of(&names, 1, 1), Reach::Built);
    assert_eq!(Reach::of(&names, 1, 0), Reach::Unknown);
    assert_eq!(Reach::of(&names, 2, 0), Reach::Skipped);
    assert_eq!(Reach::of(&names, warpspec_abi::NO_SLOT, 0), Reach::Unknown);
    assert_eq!(Reach::of(&names, 5, 2), Reach::Unknown);
}

#[test]
fn first_inv_event_stops_checking_after_first_failure() {
    let _runtime = crate::rt::test_support::runtime_alone();
    use std::sync::atomic::AtomicU64;
    use crate::generated::{LiveMeta, ModelCode, SpecMeta};

    static INV_CHECKS: AtomicU64 = AtomicU64::new(0);
    struct WideFail;
    impl Spec for WideFail {
        const W: usize = 1;
        type St = [u64; 1];
        type Fp = u64;
        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "wide_fail",
                code: ModelCode::Generated(b"wide_fail"),
                check_deadlock: false,
                symmetry: false,
                init_generated: 1,
                init_error: None,
                view: false,
                invariant_names: &["Inv"],
                inv_one_code: false,
                dense_key_bits: 0,
                var_names: &["x"],
                slot_names: &["Step"],
                tlc_action_ids: &[],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[0]),
                pruned_checks: true,
                live: LiveMeta {
                    on: false,
                    state_atoms: 0,
                    step_atoms: 0,
                    atom_names: &[],
                    fair: &[],
                    init: &[],
                    action: &[],
                    checks: &[],
                    tableau: None,
                    solutions: &[],
                    safety_sinks: &[],
                },
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            &META
        }
        fn init() -> crate::generated::InitStates<Self::St> {
            static INIT: [[u64; 1]; 1] = [[0]];
            (&INIT).into()
        }
        fn load(w: &[u64]) -> Self::St {
            [w[0]]
        }
        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            if s[0] == 0 {
                for x in 1..=10_000u64 {
                    sink.generated();
                    sink.emit(&[x]);
                }
                10_000
            } else {
                0
            }
        }
        fn invariants_hold(s: &Self::St) -> u32 {
            INV_CHECKS.fetch_add(1, Ordering::Relaxed);
            u32::from(s[0] != 0)
        }
        fn fingerprint(s: &Self::St) -> u64 {
            s[0] + 1
        }
        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }
        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }
        fn narrow<V: crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }
        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp % cap
        }
        fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }
        fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }
        fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
            0
        }
        fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
            None
        }
        fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
            0
        }
        fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
            0
        }
        fn decode_var(_: &Self::St, _: usize) -> Result<Val> {
            unreachable!()
        }
        fn fmt_var(_: &Self::St, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }
        fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
            if s[0] == 0 {
                f(0, &[1]);
            }
        }
        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}
        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<Val> {
            unreachable!()
        }
        fn decode_init_pruned_var(_: usize, _: usize) -> Result<Val> {
            unreachable!()
        }
        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }
        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }
        fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
            None
        }
        fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<Val> {
            unreachable!()
        }
    }

    for limit in [None, Some(16), Some(100_000)] {
        INV_CHECKS.store(0, Ordering::Relaxed);
        let settled = first_inv_event::<WideFail>(PrunedChecks::Checked, 1, limit)
            .unwrap()
            .unwrap();
        assert_eq!(settled.first.code(), 1);
        // only Init (0) and the first failing successor (1) are checked, never the other 9,999
        assert_eq!(INV_CHECKS.load(Ordering::Relaxed), 2, "first_inv_event limit={limit:?}");
    }
    INV_CHECKS.store(0, Ordering::Relaxed);
    let path = reconstruct::<WideFail>(Target::Invariant(1), PrunedChecks::Checked, 1, 100_000)
        .unwrap();
    assert_eq!(path.states.len(), 2);
    assert_eq!(INV_CHECKS.load(Ordering::Relaxed), 2, "reconstruct single target");
}

#[test]
fn settle_past_limit_drops_host_register_snapshots() {
    let _runtime = crate::rt::test_support::runtime_alone();
    use crate::generated::{LiveMeta, ModelCode, SpecMeta};
    use crate::rt::RuntimeMeta;

    struct RegChain;
    impl Spec for RegChain {
        const W: usize = 1;
        type St = [u64; 1];
        type Fp = u64;
        fn meta() -> &'static SpecMeta {
            static RT: RuntimeMeta = RuntimeMeta {
                one_worker: true,
                prints: false,
                recovery: None,
                start: || {},
            };
            static META: SpecMeta = SpecMeta {
                name: "reg_chain",
                code: ModelCode::Generated(b"reg_chain"),
                check_deadlock: false,
                symmetry: false,
                init_generated: 1,
                init_error: None,
                view: false,
                invariant_names: &["Inv"],
                inv_one_code: false,
                dense_key_bits: 0,
                var_names: &["x"],
                slot_names: &["Step"],
                tlc_action_ids: &[],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[0]),
                pruned_checks: true,
                live: LiveMeta {
                    on: false,
                    state_atoms: 0,
                    step_atoms: 0,
                    atom_names: &[],
                    fair: &[],
                    init: &[],
                    action: &[],
                    checks: &[],
                    tableau: None,
                    solutions: &[],
                    safety_sinks: &[],
                },
                intern: None,
                runtime: Some(RT),
                labels_each_copy: true,
            };
            &META
        }
        fn init() -> crate::generated::InitStates<Self::St> {
            static INIT: [[u64; 1]; 1] = [[0]];
            (&INIT).into()
        }
        fn load(w: &[u64]) -> Self::St {
            [w[0]]
        }
        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            if s[0] < 64 {
                crate::rt::reg_set(true, 0, 1, s[0] as i64);
                sink.generated();
                sink.emit(&[s[0] + 1]);
                1
            } else {
                0
            }
        }
        fn invariants_hold(s: &Self::St) -> u32 {
            u32::from(s[0] == 64)
        }
        fn fingerprint(s: &Self::St) -> u64 {
            s[0] + 1
        }
        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }
        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }
        fn narrow<V: crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }
        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp % cap
        }
        fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }
        fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }
        fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
            0
        }
        fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
            None
        }
        fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
            0
        }
        fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
            0
        }
        fn decode_var(_: &Self::St, _: usize) -> Result<Val> {
            unreachable!()
        }
        fn fmt_var(_: &Self::St, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }
        fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
            if s[0] == 0 {
                f(0, &[1]);
            }
        }
        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}
        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<Val> {
            unreachable!()
        }
        fn decode_init_pruned_var(_: usize, _: usize) -> Result<Val> {
            unreachable!()
        }
        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }
        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }
        fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
            None
        }
        fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<Val> {
            unreachable!()
        }
    }

    let kept = |c: u32| c != 0;
    let goal = Goal::Invariant { kept: Some(&kept), pruned: None };
    let stop = StopPolicy::SingleInv { code: None, kept: true, kept_stops: true, pruned: true, limit: Some(1) };
    let mut x = HostExpand::<RegChain>::new(1, false, false, stop);
    let reached = reconstruct_goals(&mut x, &[goal], Keep::Settle(1))
        .unwrap()
        .pop()
        .unwrap()
        .unwrap();
    assert_eq!(reached.code, Some(1));
    assert!(reached.path.is_none());
    // Keep::Settle dropped paths past limit=1 and told HostExpand to keep only the frontier
    assert!(x.frontier);
    assert!(x.regs.len() <= 1, "expected <=1 frontier snapshot, got {}", x.regs.len());
}

#[test]
fn multi_chunk_view_does_not_miss_later_invariant_failure() {
    let _runtime = crate::rt::test_support::runtime_alone();
    use crate::generated::{LiveMeta, ModelCode, SpecMeta};

    // level 1 has 1,025 states (0..=1024), spanning two chunks when threads >= 2;
    // parent 0 (chunk 0) emits passing state 2000 with VIEW fp 5000, while parent 1024
    // (chunk 1) emits failing state 2001 with the same VIEW fp 5000 followed by genuine
    // failing state 2002 with fresh fp 5001; chunk 1 must not let the shadowed fp 5000
    // hit suppress or drop state 2002
    struct ViewCollision;
    impl Spec for ViewCollision {
        const W: usize = 1;
        type St = [u64; 1];
        type Fp = u64;
        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "view_collision",
                code: ModelCode::Generated(b"view_collision"),
                check_deadlock: false,
                symmetry: false,
                init_generated: 1,
                init_error: None,
                view: true,
                invariant_names: &["Inv"],
                inv_one_code: false,
                dense_key_bits: 0,
                var_names: &["x"],
                slot_names: &["Step"],
                tlc_action_ids: &[],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[0]),
                pruned_checks: true,
                live: LiveMeta {
                    on: false,
                    state_atoms: 0,
                    step_atoms: 0,
                    atom_names: &[],
                    fair: &[],
                    init: &[],
                    action: &[],
                    checks: &[],
                    tableau: None,
                    solutions: &[],
                    safety_sinks: &[],
                },
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            &META
        }
        fn init() -> crate::generated::InitStates<Self::St> {
            static INIT: [[u64; 1]; 1] = [[0]];
            (&INIT).into()
        }
        fn load(w: &[u64]) -> Self::St {
            [w[0]]
        }
        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            match s[0] {
                0 => {
                    for k in 1..=1025u64 {
                        sink.generated();
                        sink.emit(&[k]);
                    }
                    1025
                }
                1 => {
                    sink.generated();
                    sink.emit(&[2000]);
                    1
                }
                1025 => {
                    sink.generated();
                    sink.emit(&[2001]);
                    sink.generated();
                    sink.emit(&[2002]);
                    2
                }
                _ => 0,
            }
        }
        fn invariants_hold(s: &Self::St) -> u32 {
            u32::from(matches!(s[0], 2001 | 2002))
        }
        fn fingerprint(s: &Self::St) -> u64 {
            match s[0] {
                2000 | 2001 => 5000,
                2002 => 5001,
                x => x + 1,
            }
        }
        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }
        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }
        fn narrow<V: crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }
        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp % cap
        }
        fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }
        fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }
        fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
            0
        }
        fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
            None
        }
        fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
            0
        }
        fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
            0
        }
        fn decode_var(_: &Self::St, _: usize) -> Result<Val> {
            unreachable!()
        }
        fn fmt_var(_: &Self::St, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }
        fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
            match s[0] {
                0 => {
                    for k in 1..=1025u64 {
                        f(0, &[k]);
                    }
                }
                1 => f(0, &[2000]),
                1025 => {
                    f(0, &[2001]);
                    f(0, &[2002]);
                }
                _ => {}
            }
        }
        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}
        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<Val> {
            unreachable!()
        }
        fn decode_init_pruned_var(_: usize, _: usize) -> Result<Val> {
            unreachable!()
        }
        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }
        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }
        fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
            None
        }
        fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<Val> {
            unreachable!()
        }
    }

    for threads in [1, 2] {
        for limit in [None, Some(100_000)] {
            let settled = first_inv_event::<ViewCollision>(PrunedChecks::Checked, threads, limit)
                .unwrap()
                .unwrap_or_else(|| panic!("missed failure with threads={threads}, limit={limit:?}"));
            assert!(
                matches!(settled.first, FirstInv::Kept(1)),
                "threads={threads}, limit={limit:?}: {:?}",
                settled.first
            );
        }
        let path = reconstruct::<ViewCollision>(
            Target::Invariant(1),
            PrunedChecks::Checked,
            threads,
            100_000,
        )
        .unwrap_or_else(|e| panic!("reconstruct failed with threads={threads}: {e}"));
        assert_eq!(path.states, vec![[0], [1025], [2002]], "threads={threads}");
    }
}
