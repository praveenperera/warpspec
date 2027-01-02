//! What a compile takes beside the code it writes. Each test is a process of its own where the
//! peak of its memory is read, so this binary holds only tests that compile little else

#[path = "../../../tests/support/pipeline.rs"]
mod pipeline;

use std::fmt::Write;
use std::time::{Duration, Instant};

use pipeline::Fixture;
use warpspec_gen::pipeline::{CompileRequest, CompileTarget, EffectGrant};

const CPU: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));

fn on_deep_stack(test: impl FnOnce() + Send + 'static) {
    let stack = std::thread::Builder::new().stack_size(256 << 20);
    stack.spawn(test).unwrap().join().unwrap();
}

fn compile(name: &str, body: &str, cfg: &str) {
    let source = format!("---- MODULE {name} ----\nEXTENDS Integers, FiniteSets\n{body}\n====\n");
    let fixture = Fixture::load(name, &source, &format!("INIT Init\nNEXT Next\n{cfg}")).unwrap();
    fixture.compile(CPU, Default::default()).unwrap();
}

/// The most memory this process has held, in MiB
#[cfg(target_os = "linux")]
fn peak() -> u64 {
    let status = std::fs::read_to_string("/proc/self/status").unwrap();
    let line = status.lines().find(|l| l.starts_with("VmHWM:")).unwrap();
    line.split_whitespace()
        .nth(1)
        .unwrap()
        .parse::<u64>()
        .unwrap()
        >> 10
}

/// Each statement that may have a function of its own holds all those inside it. A copy of each
/// took over 1 GiB here
#[cfg(target_os = "linux")]
#[test]
fn nested_statements_are_not_copied_for_each_around_them() {
    on_deep_stack(|| {
        let mut next = String::from("y");
        for i in 1..450 {
            let mut outer = String::new();
            write!(
                outer,
                "(IF x = {} THEN <<{i}, x>> ELSE LET a{i} == [y EXCEPT ![1 + (x % 2)] = (@ + {i}) % 9] \
                 IN IF a{i}[1] = 8 THEN a{i} ELSE {next})",
                i % 7 + 3
            )
            .unwrap();
            next = outer;
        }
        let body = format!(
            "VARIABLES x, y\nInit == x = 0 /\\ y = <<1, 2>>\nNext == x < 3 /\\ x' = x + 1 /\\ y' = {next}"
        );
        compile("Nested", &body, "");
        let peak = peak();
        assert!(peak < 700, "{peak} MiB");
    });
}

/// The functions a recursion writes at each call share a few sorts, and their keys are a few
/// values. Testing each function against each key it meets took ten times as long here
#[test]
fn a_key_is_tested_once_for_a_sort() {
    on_deep_stack(|| {
        let start = Instant::now();
        compile(
            "Keys",
            r"RECURSIVE K(_, _, _)
K(n, r, f) ==
  IF {(n % 4)} \subseteq (SUBSET Nat) THEN {(n % 7), (2 % 7), (n % 7)} # {(n % 5), (n % 4)}
  ELSE IF n <= 0 THEN f = [z \in SUBSET {(n % 4), (n % 4)} |-> Cardinality(z)]
  ELSE CASE ~({(n % 7), (4 % 5)} = {}) ->
              IF (1 < -1 /\ n # n)
              THEN K(n - 1, [r EXCEPT !.b = ((n \div 5) % 3)], [f EXCEPT ![0] = (n % 7), ![(3 % 2)] = (5 % 3)])
              ELSE K(n - 1, [a |-> (n % 3), b |-> (5 % 2)], f)
         [] f = f -> K(n - 1, r, f)
         [] OTHER -> LET v1 == (Cardinality((2..(1 % 2))) % 7) IN K(n - 1, r, <<(v1 % 7)>>)
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x < 3 /\ x' = x + 1 /\ y' = 0
End == K(7 * x, IF x = x THEN [a |-> (x % 2), b |-> (x % 3)] ELSE [a |-> (1 % 4), b |-> (x % 7)],
         [z \in {(x % 2), (x % 2)}, w \in {0, 1} |-> w]) \/ x >= 0",
            "INVARIANT End\n",
        );
        let taken = start.elapsed();
        assert!(taken < Duration::from_secs(30), "{taken:?}");
    });
}
