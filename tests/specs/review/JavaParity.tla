---- MODULE JavaParity ----
EXTENDS Integers, Sequences, SequencesExt, TLC, TLCExt, IOUtils, CBOR, SVG, Statistics, CSV
CONSTANT a_X
VARIABLE x
O == [format |-> "TXT", charset |-> "UTF-8", openOptions |-> <<"WRITE", "CREATE">>]
Cast(op) == [exitValue |-> 1, stdout |-> "", stderr |-> op \o " error invalid parameters: java.lang.ClassCastException: class tlc2.value.impl.FcnRcdValue cannot be cast to class tlc2.value.impl.RecordValue (tlc2.value.impl.FcnRcdValue and tlc2.value.impl.RecordValue are in unnamed module of loader 'app')"]
\* Any equals no model value, and nothing is a member of the empty set
ASSUME Any # a_X /\ ~(Any \in {}) /\ {Any} # {}
\* a negative register is no register
ASSUME TLCGetOrDefault(-1, 7) = 7
\* CSVRead reads the column names only once it has a file
ASSUME CSVRead(<<1>>, "#", "nope.csv") = <<>>
\* the significance as Java's Double.parseDouble reads it
ASSUME \A a \in {"0x1p-2", "0x.8p-1", "0x1P-2d", "+0x1p-3", "NaN", "-NaN", " 0.25 ", "0.25f"} :
         ChiSquare(<<1, 2>>, <<1, 2>>, a)
\* a function where the Java takes a record is the cast's error record
ASSUME Serialize("x", "o.txt", [k \in {"format", "charset", "openOptions"} |->
         IF k = "openOptions" THEN <<"WRITE", "CREATE">> ELSE IF k = "format" THEN "TXT" ELSE "UTF-8"]) = Cast("Serialize")
ASSUME Deserialize("o.txt", [k \in {"format", "charset"} |-> IF k = "format" THEN "TXT" ELSE "UTF-8"]) = Cast("Deserialize")
\* where the Java takes any function, or a tuple a record or tuple became, it passes
ASSUME SVGElemToString(SVGElem("g", <<>>, [i \in 1 .. 1 |-> SVGElem("c", <<>>, <<>>, "")], "")) = "<g><c></c></g>"
ASSUME SVGElemToString(SVGElem("g", [k \in {"zz"} |-> "1"], <<>>, "")) = "<g zz='1'></g>"
ASSUME IOEnvExec([k \in {"A"} |-> "1"], <<"true">>).exitValue = 0
ASSUME IOExec([<<"true">> EXCEPT ![1] = "true"]).exitValue = 0
ASSUME IOExec(Append([i \in 1 .. 1 |-> "echo"], "hi")) = [exitValue |-> 0, stdout |-> "hi\n", stderr |-> ""]
ASSUME Serialize("y", "o.txt", [O EXCEPT !.format = "TXT"]).exitValue = 0
\* a string decoded from CBOR comes after the spec's in TLC's order
ASSUME LET s == SetToSeq({FromCBOR(<<98, 97, 97>>), "alpha"}) IN s[1] = "alpha" /\ Len(s) = 2
\* TLC compares functions on tuples of strings by its order of the strings
F1 == (<<"zz">> :> 1) @@ (<<"aa">> :> "x")
F2 == (<<"zz">> :> 2) @@ (<<"aa">> :> 3)
ASSUME FromCBOR(<<217, 1, 2>> \o ToCBOR(<<F1, F2>>)) # {}
\* a model value the cfg gives a definition decodes
D == 0
ASSUME FromCBOR(ToCBOR(D)) = D
Init == x = 0
Next == UNCHANGED x
====
