------------------------------- MODULE Renamed -------------------------------
EXTENDS Naturals
(* --algorithm Renamed
variables total = 0;
procedure A(n) variable t = 0; begin a1: t := n; a2: total := total + t; return; end procedure;
procedure B(n) variable t = 1; begin b1: t := n * 2; b2: total := total + t; return; end procedure;
process Q \in 1..2
variable t = 5;
begin
  q1: call A(t);
  q2: call B(t);
end process;
end algorithm *)
=============================================================================
