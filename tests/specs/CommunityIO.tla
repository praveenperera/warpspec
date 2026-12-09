---- MODULE CommunityIO ----
\* IOUtils, CSV, Randomization and TLCExt at startup, each value checked against TLC v1.8.0
\* with CommunityModules; run in a directory of its own, since the files land there
EXTENDS Integers, Sequences, FiniteSets, TLC, TLCExt, IOUtils, CSV, Randomization
VARIABLE x

Out == "out.csv"
Txt == "note.txt"
TxtOpts == [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"WRITE", "CREATE", "TRUNCATE_EXISTING">>]

ASSUME CSVRecords(Out) = 0 /\ CSVRead(<<"a", "b">>, "#", Out) = <<>>
ASSUME CSVWrite("%1$s#%2$s", <<1, "x">>, Out)
ASSUME CSVWriteRecord([b |-> {2, 1}, a |-> 7], "#", TRUE, Out)
ASSUME CSVRecords(Out) = 3
ASSUME LET r == CSVRead(<<"a", "b">>, "#", Out) IN
         /\ Len(r) = 3 /\ r[1].a = "1" /\ r[1].b = "\"x\"" /\ r[2].a = "b" /\ r[2].b = "a"
         /\ r[3].a = "{1, 2}" /\ r[3].b = "7"
ASSUME PrintT(CSVRead(<<"a", "b">>, "#", Out))
ASSUME LET r == IOExec(<<"sh", "-c", "echo hi; echo err >&2; exit 3">>) IN
         r = [exitValue |-> 3, stdout |-> "hi\n", stderr |-> "err\n"]
ASSUME IOEnvExec([WS_A |-> "va", WS_B |-> {1}], <<"sh", "-c", "printf '%s|%s' \"$WS_A\" \"$WS_B\"">>).stdout = "va|{1}"
ASSUME IOExecTemplate(<<"sh", "-c", "printf %1$s-%2$s", "%2$s">>, <<"p", "q">>).stdout = "p-q"
ASSUME IOEnvExecTemplate([WS_C |-> "c"], <<"sh", "-c", "printf %1$s$WS_C">>, <<"z">>).stdout = "zc"
ASSUME IOExec(<<"sh", "-c", "pwd">>).exitValue = 0
ASSUME IOExec(<<"sh", "-c", "ls *.csv; cat out.csv">>).stdout = "out.csv\n1#\"x\"\nb#a\n{1, 2}#7\n"
ASSUME Serialize("hello\n", Txt, TxtOpts) = [exitValue |-> 0, stdout |-> "Finish writing to the file with success!", stderr |-> ""]
ASSUME Serialize("he", Txt, [TxtOpts EXCEPT !.openOptions = <<"WRITE">>]).exitValue = 0
ASSUME Deserialize(Txt, TxtOpts) = [exitValue |-> 0, stdout |-> "hello\n", stderr |-> ""]
ASSUME Serialize("more", Txt, [TxtOpts EXCEPT !.openOptions = <<"APPEND">>]).exitValue = 0
ASSUME Deserialize(Txt, TxtOpts).stdout = "hello\nmore"
ASSUME Serialize("x", Txt, [TxtOpts EXCEPT !.openOptions = <<"CREATE_NEW">>])
         = [exitValue |-> 1, stdout |-> "", stderr |-> "Serialize error writing to the file: java.nio.file.FileAlreadyExistsException: note.txt"]
ASSUME Serialize("x", "none.txt", [TxtOpts EXCEPT !.openOptions = <<"WRITE">>])
         = [exitValue |-> 1, stdout |-> "", stderr |-> "Serialize error writing to the file: java.nio.file.NoSuchFileException: none.txt"]
ASSUME Serialize("x", Txt, [TxtOpts EXCEPT !.openOptions = <<"BOGUS">>]).stderr
         = "Serialize error writing to the file: java.lang.IllegalArgumentException: No enum constant java.nio.file.StandardOpenOption.BOGUS"
ASSUME Deserialize("none.txt", TxtOpts)
         = [exitValue |-> 1, stdout |-> "", stderr |-> "Deserialize error reading from the file: java.nio.file.NoSuchFileException: none.txt"]
Pick == RandomSubset(2, 1 .. 5)
ASSUME Cardinality(Pick) = 2 /\ Pick \subseteq 1 .. 5 /\ Pick = Pick
ASSUME RandomSubset(9, {1, 2}) = {1, 2} /\ RandomSubset(0, {1, 2}) = {}
ASSUME \A T \in RandomSetOfSubsets(4, 2, 1 .. 4) : T \subseteq 1 .. 4
ASSUME Cardinality(RandomSetOfSubsets(4, 2, 1 .. 4)) \in 1 .. 4
ASSUME RandomSetOfSubsets(3, 0, 1 .. 4) = {{}} /\ RandomSetOfSubsets(3, 4, 1 .. 4) = {1 .. 4}
ASSUME LET t == TestRandomSetOfSubsets(3, 2, 1 .. 4) IN Len(t) = 5 /\ \A i \in 1 .. 5 : t[i] \in 1 .. 3
ASSUME TLCModelValue("mv") = TLCModelValue("mv") /\ ToString(TLCModelValue("mv")) = "mv"
ASSUME TLCGetOrDefault(5, "d") = "d" /\ TLCSet(5, 1) /\ TLCGetOrDefault(5, "d") = 1 /\ TLCGetOrDefault("x", 2) = 2

Init == x = Cardinality(Pick)
Next == UNCHANGED x
====
