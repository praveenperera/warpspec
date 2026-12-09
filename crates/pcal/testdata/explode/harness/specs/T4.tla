---- MODULE T4 ----
EXTENDS Naturals
(* --algorithm T4
variables x = 0, y = 0, z = 0, w = 0;
begin
L: while TRUE do
  if x = 0 then y := 1 || x := 2; else x := 1; end if;
  either z := 1; or w := 2 || z := 3; end either;
  end while;
end algorithm *)
\* BEGIN TRANSLATION
\* END TRANSLATION
====
