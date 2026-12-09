---- MODULE MP2 ----
EXTENDS Naturals, TLC
(* --algorithm MP2
variables x = 0;

fair process P \in {"a", "b"}
begin
  p1: x := x + 1;
  p2:+ skip;
end process

fair+ process Q = "q"
variable w;
begin
  q1: x := 0;
end process

process R = "r"
begin
  r1: skip;
end process
end algorithm *)
====
