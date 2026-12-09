---- MODULE T1 ----
EXTENDS Naturals, Sequences
(* --algorithm T1
variables x = 0, y = 0;
procedure P(a = 1)
variable b = 2;
begin
P1: if a > 0 then y := 1 || x := 2; return;
    else return;
    end if;
end procedure;
begin
A: if x = 0 then call P(3); else y := 2 || x := 1; end if;
B: while x < 3 do
     x := x + 1;
     if y = 0 then y := 1; else goto B; end if;
   end while;
C: either x := 1; or y := 1; C2: x := 0; end either;
D: if x > 1 then D1: skip; else x := 5; end if;
end algorithm *)
\* BEGIN TRANSLATION
\* END TRANSLATION
====
