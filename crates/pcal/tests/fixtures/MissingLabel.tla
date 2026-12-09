----------------------------- MODULE MissingLabel -----------------------------
(* --algorithm MissingLabel
variables x = 0;
process P \in {1, 2}
begin
  a: x := x + 1;
     x := x + 2;
end process;
end algorithm *)
=============================================================================
