---- MODULE MP3 ----
EXTENDS Naturals
(* --algorithm MP3
variables x = 0;
process Worker \in {"w1", "w2"}
variable local = 0;
begin
  w1: local := x;
  w2:- x := local + 1;
  w3: x := 0;
end process
end algorithm *)
====
