---- MODULE PostNamedExec ----
\* an ASSUME runs a process and keeps its exit value in a named register, which the
\* POSTCONDITION reads: TLC runs the process once
EXTENDS TLC, IOUtils
VARIABLE x
Init == x = 0
Next == UNCHANGED x
ASSUME TLCSet("s:run", IOExec(<<"sh", "-c", "echo ran >> runs.txt">>).exitValue)
Post == TLCGet("all:named")["s:run"] = <<0>>
====
