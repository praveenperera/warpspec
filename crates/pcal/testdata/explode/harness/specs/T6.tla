---- MODULE T6 ----
EXTENDS Naturals, Sequences
(* --algorithm T6
variables x = 0, y = 0;
procedure F(a = 0)
begin
  F1: y := a || x := 1;
      call F(a - 1);
      return;
  F2: x := 2;
      call F(y) ; return;
end procedure;
begin
  W: while TRUE do
       if x > 1 then y := 2 || x := 0; else x := x + 1; end if;
     end while;
     skip;
     if y > 0 then y := 1 || x := 1; end if;
end algorithm *)
\* BEGIN TRANSLATION
\* END TRANSLATION
====
