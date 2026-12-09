---- MODULE A1 ----
EXTENDS Naturals, TLC
(* --algorithm A1
variables x \in {1, 2}, f = [i \in 1..2 |-> 0];
begin
a: f[1] := x + 1;
b: with y \in {3, 4} do x := y end with;
end algorithm *)
====
