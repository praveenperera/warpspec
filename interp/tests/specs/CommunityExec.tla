---- MODULE CommunityExec ----
EXTENDS Integers, Sequences, TLC, IOUtils
VARIABLE x
\* processes in ASSUMEs, which TLC runs once each at startup; the spec names exitValue,
\* stdout and stderr in the Java's order, so the whole record prints as TLC prints it
ASSUME PrintT(IOExec(<<"sh", "-c", "exit 4">>).exitValue)
ASSUME PrintT(LET r == IOEnvExec([WS_A |-> 1], <<"sh", "-c", "printf %s \"$HOME\"">>) IN r.exitValue = 0 /\ r.stdout = IOEnv.HOME)
ASSUME PrintT(IOExec(<<"echo", "hi">>))
ASSUME PrintT(IOEnvExec([WS_A |-> "v", WS_N |-> 2], <<"sh", "-c", "echo $WS_A$WS_N">>).stdout)
ASSUME PrintT(IOExec(<<"sh", "-c", "echo err >&2">>).stderr)
ASSUME PrintT(IOExecTemplate(<<"echo", "%1$s-%2$s">>, <<"a", "7">>).stdout)
ASSUME PrintT(IOEnvExecTemplate([WS_B |-> "b"], <<"sh", "-c", "echo $WS_B%1$s">>, <<"x">>).stdout)
Init == x = 0
Next == UNCHANGED x
====
