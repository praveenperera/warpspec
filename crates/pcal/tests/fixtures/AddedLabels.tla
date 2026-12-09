----------------------------- MODULE AddedLabels -----------------------------
EXTENDS Naturals
PlusCal options (-label, -labelRoot Step)
(* --algorithm AddedLabels
variables x = 0;
procedure Inc() begin
  x := x + 1;
  return;
end procedure;
begin
  call Inc();
  while x < 2 do
    call Inc();
  end while;
end algorithm *)
=============================================================================
