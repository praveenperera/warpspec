---- MODULE MP4 ----
EXTENDS Naturals
(* --algorithm MP4
variables x = 0;
process Inc \in 1..2
begin
  i: while TRUE do x := x + 1 end while;
end process
process Reset = 0
begin
  r: while TRUE do await x > 3; x := 0 end while;
end process
end algorithm *)
====
