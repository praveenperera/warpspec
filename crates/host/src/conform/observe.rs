//! Project values from the model's checked decoder into the shared log matcher

use crate::trace::Val;
pub use warpspec_abi::wire::observe::*;

impl From<Val> for Actual {
    fn from(value: Val) -> Self {
        match value {
            Val::Int(n) => Self::Int(n),
            Val::Bool(b) => Self::Bool(b),
            Val::Str(s) | Val::Model(s) => Self::Text(s.to_owned()),
            Val::Seq(xs) => Self::Seq(xs.into_iter().map(Self::from).collect()),
            Val::Set(xs) => Self::Set(xs.into_iter().map(Self::from).collect()),
            Val::Rec(xs) => Self::Rec(xs.into_iter().map(|(k,v)| (k.to_owned(), v.into())).collect()),
            Val::Fun(xs) => Self::Fun(xs.into_iter().map(|(k,v)| (k.into(), v.into())).collect()),
        }
    }
}

#[cfg(test)]
mod tests {
    use serde_json::{Value, json};

    use super::*;

    const VARS: &[&str] = &["x", "msgs", "state"];
    const SLOTS: &[&str] = &["Send(p1,0)", "Send(p2,0)", "Recv"];

    trait MatchDecoded {
        fn matches_decoded(&self, v: &Val) -> bool;
    }

    impl MatchDecoded for Observed {
        fn matches_decoded(&self, v: &Val) -> bool {
            self.matches(&v.clone().into())
        }
    }

    fn obs(v: Value) -> Observed {
        Observed::parse(&v).expect("the value parses")
    }

    #[test]
    fn values_match_their_json_forms() {
        let fun = Val::Fun(vec![(Val::Model("k1"), Val::Int(1)), (Val::Model("k2"), Val::Model("NoVal"))]);
        // every decoded value matches the JSON the trace writes for it
        let all = [
            Val::Int(-3),
            Val::Bool(true),
            Val::Str("a"),
            Val::Model("m"),
            Val::Seq(vec![Val::Int(1), Val::Int(2)]),
            Val::Set(vec![Val::Int(2), Val::Int(1)]),
            Val::Rec(vec![("a", Val::Int(1)), ("b", Val::Bool(false))]),
            fun.clone(),
            Val::Fun(vec![(Val::Int(1), Val::Str("x"))]),
        ];
        for v in &all {
            assert!(obs(v.to_json()).matches_decoded(v), "{v:?}");
        }
        assert!(obs(json!({"k1": 1, "k2": "NoVal"})).matches_decoded(&fun));
        assert!(!obs(json!({"k1": 1, "k2": "v1"})).matches_decoded(&fun));
        assert!(!obs(json!({"k1": 1})).matches_decoded(&fun));
        // a set is any order and ignores duplicates; a sequence keeps its order
        let set = Val::Set(vec![Val::Int(1), Val::Int(2)]);
        assert!(obs(json!([2, 1, 2])).matches_decoded(&set));
        assert!(!obs(json!([1])).matches_decoded(&set));
        let seq = Val::Seq(vec![Val::Int(1), Val::Int(2)]);
        assert!(!obs(json!([2, 1])).matches_decoded(&seq));
        // the ITF tags pin the kind
        assert!(!obs(json!({"#set": [1, 2]})).matches_decoded(&seq));
        assert!(obs(json!({"#set": [2, 1]})).matches_decoded(&set));
        assert!(!obs(json!({"#tup": [1, 2]})).matches_decoded(&set));
        assert!(obs(json!({"#map": [[{"#tup": [1, 2]}, true]]})).matches_decoded(&Val::Fun(vec![(seq.clone(), Val::Bool(true))])));
        assert!(obs(json!({"#bigint": "-7"})).matches_decoded(&Val::Int(-7)));
        assert!(Observed::parse(&json!(1.5)).is_err());
        assert!(Observed::parse(&json!({"#map": [[1, 2], [1, 3]]})).is_err());

        // a function whose keys an object cannot hold is written as an array of pairs, and a
        // `#` key that is no tag is a key
        let tuple_keys = Val::Fun(vec![(seq.clone(), Val::Int(3))]);
        let hash_key = Val::Fun(vec![(Val::Str("#owner"), Val::Int(1))]);
        for v in [&tuple_keys, &hash_key] {
            assert!(obs(v.to_json()).matches_decoded(v), "{v:?} as {}", v.to_json());
        }

        // one observed entry never stands for two keys that print alike
        let twins = Val::Fun(vec![(Val::Model("a"), Val::Int(0)), (Val::Str("a"), Val::Int(0))]);
        assert!(!obs(json!({"a": 0, "b": 0})).matches_decoded(&twins));
        assert!(!obs(json!({"#map": [["a", 0], ["b", 0]]})).matches_decoded(&twins));
        assert!(obs(json!({"#map": [["a", 0], ["a", 0]]})).matches_decoded(&twins));
        assert!(obs(json!([["a", 0], ["a", 0]])).matches_decoded(&twins));

        // equal nested sets, objects and maps are one element whatever their order
        let nested = Val::Set(vec![Val::Set(vec![Val::Int(1), Val::Int(2)])]);
        assert!(obs(json!({"#set": [{"#set": [1, 2]}, {"#set": [2, 1]}]})).matches_decoded(&nested));
        let recs = Val::Set(vec![Val::Rec(vec![("a", Val::Int(1)), ("b", Val::Int(2))])]);
        assert!(obs(json!([{"a": 1, "b": 2}, {"b": 2, "a": 1}])).matches_decoded(&recs));
    }

    #[test]
    fn a_tag_holding_what_it_does_not_take_is_a_function_key() {
        // `check --json` writes `"#set" :> 123` as `{"#set": 123}`
        let fun = Val::Fun(vec![(Val::Str("#set"), Val::Int(123))]);
        assert!(obs(json!({"#set": 123})).matches_decoded(&fun));
        assert!(obs(json!({"#bigint": 7})).matches_decoded(&Val::Fun(vec![(Val::Str("#bigint"), Val::Int(7))])));
        assert!(obs(json!({"#tup": {"a": 1}})).matches_decoded(&Val::Fun(vec![(Val::Str("#tup"), Val::Rec(vec![("a", Val::Int(1))]))])));
        // with an array it is still the Informal Trace Format's set
        assert!(obs(json!({"#set": [1, 2]})).matches_decoded(&Val::Set(vec![Val::Int(2), Val::Int(1)])));
        assert!(!obs(json!({"#set": [1, 2]})).matches_decoded(&Val::Fun(vec![(Val::Str("#set"), Val::Seq(vec![Val::Int(1), Val::Int(2)]))])));
    }

    #[test]
    fn repeats_in_a_set_are_judged_by_the_spec_elements() {
        let one = Val::Set(vec![Val::Set(vec![Val::Int(1), Val::Int(2)])]);
        // both arrays are the set {1, 2}
        assert!(obs(json!([[1, 2], [2, 1]])).matches_decoded(&one));
        assert!(obs(json!({"#set": [[1, 2], [2, 1]]})).matches_decoded(&one));
        assert!(obs(json!([[1, 2]])).matches_decoded(&one));
        // every element of each must match one of the other
        assert!(!obs(json!([[1, 2], [1, 3]])).matches_decoded(&one));
        let two = Val::Set(vec![Val::Set(vec![Val::Int(1), Val::Int(2)]), Val::Set(vec![Val::Int(3)])]);
        assert!(!obs(json!([[1, 2], [2, 1]])).matches_decoded(&two));
        assert!(obs(json!([[3], [2, 1], [1, 2]])).matches_decoded(&two));
    }

    #[test]
    fn lines_resolve_against_the_spec_names() {
        let raw = RawLog::parse("{\"x\": 1, \"action\": \"Send\"}\n\n{\"state\": {\"x\": 2}}\n{\"msgs\": [], \"action\": \"Recv\"}\n").expect("parses");
        // with a variable named `state`, an envelope is a flat line
        let flat = raw.resolve(VARS, SLOTS).expect("resolves");
        assert_eq!(flat.steps[1].vars[0].var, 2);
        let vars = &["x", "msgs"];
        let log = raw.resolve(vars, SLOTS).expect("resolves");
        assert_eq!(log.steps.len(), 3);
        assert_eq!(log.steps[0].line, 1);
        assert_eq!(log.steps[0].action.as_ref().map(|a| a.slots.clone()), Some(vec![0, 1]));
        assert_eq!(log.steps[1].line, 3);
        assert_eq!(log.steps[1].vars[0].var, 0);
        assert_eq!(log.steps[2].action.as_ref().map(|a| a.slots.clone()), Some(vec![2]));

        let bad = RawLog::parse("{\"x\": 1}\n{\"y\": 2}\n").expect("parses").resolve(vars, SLOTS).expect_err("y is unknown");
        assert_eq!(bad.line, Some(2));
        assert!(bad.message.contains("unknown variable y"), "{bad}");
        let bad = RawLog::parse("{\"x\": 1, \"action\": \"Nope\"}").expect("parses").resolve(vars, SLOTS).expect_err("Nope is unknown");
        assert!(bad.message.contains("Send, Recv"), "{bad}");
        let call = RawLog::parse("{\"action\": \"Send(p2,0)\"}").expect("parses").resolve(vars, SLOTS).expect("a call names its slot");
        assert_eq!(call.steps[0].action.as_ref().map(|a| a.slots.clone()), Some(vec![1]));

        assert_eq!(RawLog::parse("{\"x\": 1}\n[1]\n").expect_err("not an object").line, Some(2));
        assert_eq!(RawLog::parse("{\"x\": 1}\n\n{\"x\": \n").expect_err("malformed").line, Some(3));
        assert_eq!(RawLog::parse("\n\n").expect_err("empty").line, None);
    }

    #[test]
    fn json_array_logs_parse_compact_and_multiline() {
        let vars = &["x", "msgs"];
        let compact = RawLog::parse(r#"[{"x": 1, "action": "Send"}, {"state": {"x": 2}, "action": "Recv"}]"#)
            .expect("compact array parses");
        let log = compact.resolve(vars, SLOTS).expect("resolves");
        assert_eq!(log.steps.len(), 2);
        assert_eq!(log.steps[0].line, 1);
        assert_eq!(log.steps[0].vars[0].var, 0);
        assert_eq!(log.steps[0].action.as_ref().map(|a| a.slots.clone()), Some(vec![0, 1]));
        assert_eq!(log.steps[1].line, 2);
        assert_eq!(log.steps[1].vars[0].var, 0);
        assert_eq!(log.steps[1].action.as_ref().map(|a| a.slots.clone()), Some(vec![2]));

        let pretty = RawLog::parse(
            "  [\n  {\n    \"x\": 0\n  },\n  {\n    \"x\": 1,\n    \"msgs\": []\n  }\n]\n",
        )
        .expect("multiline array parses");
        let log = pretty.resolve(vars, SLOTS).expect("resolves");
        assert_eq!(log.steps.len(), 2);
        assert_eq!(log.steps[0].line, 1);
        assert_eq!(log.steps[1].line, 2);
        assert_eq!(log.steps[1].vars.len(), 2);

        // empty array, non-object element, and malformed array all report clear errors
        assert_eq!(RawLog::parse("[]").expect_err("empty array").line, None);
        assert_eq!(RawLog::parse("  [  \n ] ").expect_err("empty whitespace array").line, None);
        let non_obj = RawLog::parse(r#"[{"x": 1}, 42]"#).expect_err("non-object element");
        assert_eq!(non_obj.line, Some(2));
        assert!(non_obj.message.contains("expected a JSON object, found a number"), "{non_obj}");
        let bad_syntax = RawLog::parse("[\n  {\"x\": 1},\n  {\"x\": }\n]").expect_err("malformed array");
        assert_eq!(bad_syntax.line, Some(3));
        assert!(bad_syntax.message.contains("malformed JSON"), "{bad_syntax}");
    }

    #[test]
    fn envelope_ignores_extra_metadata_while_flat_rejects_unknown_keys() {
        let vars = &["x", "msgs"];
        // envelope allows timestamps, trace IDs, step numbers, and null action
        let raw = RawLog::parse(
            r#"[
                {"state": {"x": 1}, "timestamp": "2026-01-01T00:00:00Z", "trace_id": "abc", "action": null},
                {"state": {"x": 2, "msgs": []}, "action": "Send", "step": 1}
            ]"#,
        )
        .expect("parses");
        let log = raw.resolve(vars, SLOTS).expect("envelope metadata ignored");
        assert_eq!(log.steps.len(), 2);
        assert!(log.steps[0].action.is_none());
        assert!(log.steps[0].vars[0].value.matches_decoded(&Val::Int(1)));
        assert_eq!(log.steps[1].action.as_ref().map(|a| a.name.as_str()), Some("Send"));
        assert!(log.steps[1].vars[0].value.matches_decoded(&Val::Int(2)));

        // top-level spec variable or mistyped `Action` on an envelope is rejected
        let misplaced = RawLog::parse(r#"{"state": {"x": 1}, "x": 999}"#)
            .expect("parses")
            .resolve(vars, SLOTS)
            .expect_err("spec variable outside state is rejected");
        assert!(misplaced.message.contains("outside \"state\""), "{misplaced}");
        let bad_action_case = RawLog::parse(r#"{"state": {"x": 1}, "Action": "Send"}"#)
            .expect("parses")
            .resolve(vars, SLOTS)
            .expect_err("mistyped Action is rejected");
        assert!(bad_action_case.message.contains("use \"action\""), "{bad_action_case}");

        // unknown variable inside envelope's `state` is still rejected
        let bad_env = RawLog::parse(r#"{"state": {"y": 1}, "timestamp": 123}"#)
            .expect("parses")
            .resolve(vars, SLOTS)
            .expect_err("y is unknown inside state");
        assert!(bad_env.message.contains("unknown variable y"), "{bad_env}");

        // non-object `state` when spec has no variable `state` is rejected as flat
        let bad_state = RawLog::parse(r#"{"state": 1, "x": 2}"#)
            .expect("parses")
            .resolve(vars, SLOTS)
            .expect_err("non-object state is not an envelope");
        assert!(bad_state.message.contains("unknown variable state"), "{bad_state}");

        // flat observation rejects extra non-spec keys (catches typos)
        let bad_flat = RawLog::parse(r#"{"x": 1, "timestamp": 123}"#)
            .expect("parses")
            .resolve(vars, SLOTS)
            .expect_err("flat rejects unknown keys");
        assert!(bad_flat.message.contains("unknown variable timestamp"), "{bad_flat}");

        // flat observation accepts `"action": null` when spec has no variable named `action`
        let null_act = RawLog::parse(r#"{"x": 1, "action": null}"#)
            .expect("parses")
            .resolve(vars, SLOTS)
            .expect("null action is ignored");
        assert!(null_act.steps[0].action.is_none());

        // when spec has a variable named `action`, `"action": null` is still rejected as a variable value
        let vars_with_action = &["x", "action"];
        let err = RawLog::parse(r#"{"x": 1, "action": null}"#)
            .expect("parses")
            .resolve(vars_with_action, SLOTS)
            .expect_err("null is not a TLA+ value for variable action");
        assert!(err.message.contains("variable action: null is no TLA+ value"), "{err}");
    }
}
