------------------------------ MODULE UniFeatures ------------------------------
EXTENDS Naturals, Sequences, TLC

CONSTANT N

(* --algorithm UniFeatures
variables x = 0, y \in 1..N, f = [i \in 1..N |-> 0], r = [a |-> 1, b |-> <<>>],
          q;

define
  Sum(s) == IF s = <<>> THEN 0 ELSE Head(s)
  Inv == x \in Nat
end define;

begin
  Start:
    while x < N do
      if x = 0 then
        f[1] := y;
      elsif x = 1 then
        r.b := Append(r.b, x) || x := x + 1;
        goto Done;
      else
        skip;
      end if;
  Step:
      x := x + 1;
      print <<x, y>>;
      assert x <= N;
    end while;
  Finish:
    with i \in 1..N, j = i + 1 do
      f[i] := j;
    end with;
    either q := 1 or q := 2 end either;
end algorithm *)

=============================================================================
