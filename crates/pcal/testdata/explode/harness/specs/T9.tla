---- MODULE T9 ----
EXTENDS Naturals, Sequences
(* --algorithm T9
variables q = 0;
procedure q(n = 0)
begin
  Q1: q := n;
      return;
end procedure;
process a = 1
begin
  A1: call q(1);
end process;
process b = 2
variable z = 0;
begin
  B1: z := 1;
end process;
end algorithm *)
\* BEGIN TRANSLATION
\* END TRANSLATION
====
