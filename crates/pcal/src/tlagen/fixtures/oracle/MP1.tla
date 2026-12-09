---- MODULE MP1 ----
EXTENDS Naturals, Sequences, TLC
(* --algorithm MP1
variables x = 0, f = [i \in 1..3 |-> 0], r = [a |-> 1, b |-> 2];

procedure Inc(n = 1)
  variable tmp = 0;
begin
  i1: tmp := x + n;
  i2: x := tmp;
      return;
end procedure

process P \in 1..2
  variable y \in {1, 2}, z = self;
begin
  p1: f[self] := y || r.a := z;
  p2: await x < 10;
      if x > 5 then
        x := x + 1;
      else
        print x;
      end if;
  p3: call Inc(2);
end process

process Q = 3
begin
  q1: either x := 1 or f[1] := 2 || f[2] := 3 end either;
  q2: assert x > 0;
      with v = x + 1 do
        r.b := v;
        x := v
      end with;
end process
end algorithm *)
====
