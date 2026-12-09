---------------------------- MODULE OptionsInFile ----------------------------
EXTENDS Naturals
PlusCal options (-termination, sf)

(***************************************************************************
--algorithm OptionsInFile
  variable n = 0;
  process P \in 1..2
  begin
    a: n := n + 1;
    b: n := n - 1;
  end process;
end algorithm
***************************************************************************)
\* BEGIN TRANSLATION (chksum(pcal) = "00000000" /\ chksum(tla) = "00000000")
VARIABLES stale
\* END TRANSLATION

=============================================================================
