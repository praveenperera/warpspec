---- MODULE T5 ----
EXTENDS Naturals, Sequences
(* --algorithm T5
variables x = 0, q = 0;
macro Ret() begin return; end macro;
procedure Inc(n = 0)
variable t = 1, x1 = 2;
begin
  I1: t := n + 1 || x := t;
  I2: if t > 2 then Ret(); else call Dbl(t) ; return ; end if;
end procedure;
procedure Dbl(m = 0)
variable t = 0;
begin
  D1: t := m * 2;
      with v \in {1, 2} do
        if v = 1 then q := v || x := t; call Inc(v); goto D2; else skip; end if;
      end with;
  D2: either q := 1; return; or call Inc(q); D3: q := 2; return; end either;
end procedure;
process p1 = 1
variable t = 3;
begin
  t: t := t + 1;
  P2: call Inc(t);
  q: while TRUE do
      x := q;
      if x > 3 then goto Done; end if;
    end while;
end process;
process q \in {2, 3}
variable n = 0, I1 = 0;
begin
  Q1: n := n + 1 || q := 2 || I1 := 1;
  Q2: if n < 2 then call Dbl(n); Q3: n := 0; else n := 5; end if;
end process;
end algorithm *)
\* BEGIN TRANSLATION
\* END TRANSLATION
====
