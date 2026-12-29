//! End-to-end PlusCal translation tests for `return;` and `call ...; return;` expanded from
//! macros, including when a `procedure null()` exists or the enclosing procedure is renamed

use warpspec_pcal::ast::{AstPrinter, CallReturn, Meta, Return, Stmt};
use warpspec_pcal::{Params, join_lines, perform_translation, split_lines};

fn translate(src: &str) -> Result<String, warpspec_pcal::PcalError> {
    let mut params = Params::default();
    let t = perform_translation(&split_lines(src), &mut params)?;
    Ok(join_lines(&t.lines))
}

#[test]
fn macro_return_targets_enclosing_procedure_not_procedure_null() {
    let src = r#"---- MODULE PcalEarlyRet ----
EXTENDS Naturals, Sequences
(* --algorithm Test {
variables x = 0;

macro EarlyRet() {
  x := x + 1;
  return;
}

procedure null()
variable null_local = 999;
{
  n1: x := null_local;
      return;
}

procedure Foo()
variable foo_local = 1;
{
  f1: EarlyRet();
  f2: x := 500;
      return;
}

{
  m1: call Foo();
}
} *)
====
"#;

    let out = translate(src).expect("macro return inside procedure Foo must translate");
    // exact match with pinned pcal.trans 1.12 checksums and f1 transition
    assert!(
        out.contains(
            r#"\* BEGIN TRANSLATION (chksum(pcal) = "e2a20c79" /\ chksum(tla) = "4a82cde3")"#
        ),
        "unexpected checksum line:\n{out}"
    );
    assert!(
        out.contains(
            "f1 == /\\ pc = \"f1\"\n      /\\ x' = x + 1\n      /\\ pc' = Head(stack).pc\n      /\\ foo_local' = Head(stack).foo_local\n      /\\ stack' = Tail(stack)\n      /\\ UNCHANGED null_local"
        ),
        "f1 must restore foo_local and leave null_local unchanged:\n{out}"
    );
}

#[test]
fn macro_call_return_targets_enclosing_procedure_not_procedure_null() {
    let src = r#"---- MODULE PcalMacroCallRet ----
EXTENDS Naturals, Sequences
(* --algorithm Test {
variables x = 0;

macro CallRet(a) {
  call Bar(a);
  return;
}

procedure null()
variable null_local = 999;
{
  n1: x := null_local;
      return;
}

procedure Bar(v)
variable bar_local = 10;
{
  b1: x := x + bar_local + v;
      return;
}

procedure Foo()
variable foo_local = 1;
{
  f1: CallRet(5);
  f2: x := 500;
      return;
}

{
  m1: call Foo();
}
} *)
====
"#;

    let out = translate(src).expect("macro call+return inside procedure Foo must translate");
    assert!(
        out.contains(
            "f1 == /\\ pc = \"f1\"\n      /\\ /\\ foo_local' = Head(stack).foo_local\n         /\\ stack' = << [ procedure |->  \"Bar\",\n                          pc        |->  Head(stack).pc,\n                          bar_local |->  bar_local,\n                          v         |->  v ] >>\n                      \\o Tail(stack)\n         /\\ v' = 5\n      /\\ bar_local' = 10\n      /\\ pc' = \"b1\"\n      /\\ UNCHANGED << x, null_local >>"
        ),
        "f1 must restore foo_local, preserve Head(stack).pc, and leave null_local unchanged:\n{out}"
    );
}

#[test]
fn macro_self_tail_call_return_skips_stack_frame_swap() {
    let src = r#"---- MODULE PcalMacroSelfTailCall ----
EXTENDS Naturals, Sequences
(* --algorithm Test {
variables x = 0;

macro TailRec(n) {
  call Foo(n);
  return;
}

procedure Foo(k)
variable foo_local = 1;
{
  f1: if (k = 0) {
        return;
      } else {
        x := x + k;
        TailRec(k - 1);
      };
}

{
  m1: call Foo(2);
}
} *)
====
"#;

    let out = translate(src).expect("self-recursive macro call+return must translate");
    // self tail-call updates parameters and local defaults without popping/re-pushing stack
    assert!(
        out.contains("k' = k - 1")
            && out.contains("foo_local' = 1")
            && out.contains("pc' = \"f1\"")
            && out.contains("stack' = stack"),
        "self tail-call must keep stack unchanged:\n{out}"
    );
}

#[test]
fn macro_return_and_call_return_restore_disambiguated_locals() {
    let src = r#"---- MODULE PcalDisambigLocals ----
EXTENDS Naturals, Sequences
(* --algorithm Test {
variables x = 0;

macro EarlyRet() {
  x := x + 1;
  return;
}

macro CallRet() {
  call Bar();
  return;
}

procedure null()
variable t = 999;
{
  n1: x := t;
      return;
}

procedure Bar()
variable t = 10;
{
  b1: x := x + t;
      return;
}

procedure Foo()
variable t = 1;
{
  f1: if (x = 0) {
        EarlyRet();
      } else {
        CallRet();
      };
  f2: return;
}

{
  m1: call Foo();
}
} *)
====
"#;

    let out = translate(src).expect("macro returns with disambiguated locals must translate");
    // `null`'s local `t` is disambiguated to `t_`, `Bar`'s to `t_B`, and `Foo` keeps `t`;
    // both macro returns inside `Foo` must restore `t` and keep `null`'s `t_` unchanged
    let f1_section = out
        .split("f1 ==")
        .nth(1)
        .and_then(|s| s.split("f2 ==").next())
        .expect("f1 definition present");
    assert!(
        f1_section.contains("t' = Head(stack).t")
            && f1_section.contains("procedure |->  \"Bar\"")
            && f1_section.contains("t_' = t_")
            && !f1_section.contains("t_' = Head(stack).t_"),
        "f1 must restore Foo's local t and leave null's disambiguated t_ unchanged:\n{f1_section}"
    );
}

#[test]
fn macro_return_outside_procedure_fails_translation() {
    let early_ret = r#"---- MODULE PcalOutsideRet ----
(* --algorithm Test {
variables x = 0;
macro EarlyRet() { return; }
{
  m1: EarlyRet();
}
} *)
====
"#;
    let err = translate(early_ret).unwrap_err();
    assert!(
        err.message.contains("return statement not in a procedure"),
        "unexpected error: {}",
        err.message
    );

    let call_ret = r#"---- MODULE PcalOutsideCallRet ----
(* --algorithm Test {
variables x = 0;
macro CallRet() { call Bar(); return; }
procedure Bar() { b1: x := 1; return; }
{
  m1: CallRet();
}
} *)
====
"#;
    let err = translate(call_ret).unwrap_err();
    assert!(
        err.message.contains("`return' statement following `call'")
            && err.message.contains("not in a procedure"),
        "unexpected error: {}",
        err.message
    );
}

#[test]
fn ast_printer_formats_none_procedure_as_null() {
    let params = Params::default();
    let ret = Stmt::Return(Return {
        meta: Meta::default(),
        from: None,
    });
    assert_eq!(
        AstPrinter::print_node(&params, &ret),
        r#"[type |-> "return", from |-> "null"]"#
    );

    let call_ret = Stmt::CallReturn(CallReturn {
        meta: Meta::default(),
        from: None,
        to: "Bar".to_string(),
        args: Vec::new(),
    });
    assert!(
        AstPrinter::print_node(&params, &call_ret).contains(r#"from     |-> "null","#),
        "CallReturn with from: None must print null"
    );
}
