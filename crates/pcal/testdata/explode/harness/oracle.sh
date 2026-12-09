#!/bin/sh
# Writes the oracle fixture of one PlusCal spec: pcal.trans's parsed AST and what its
# symbol table, PcalFixIDs, PcalTranslate and PcalTLAGen made of it.
# usage: oracle.sh Spec.tla out.oracle   (translates a copy, never the spec itself)
# env: TLA2TOOLS_JAR (the oracle tla2tools.jar), JAVAC (a JDK 17+ javac),
#      FORCE_OMIT_PC=1 (run with ParseAlgorithm.omitPC forced on)
set -eu
h=$(cd "$(dirname "$0")" && pwd)
jar=${TLA2TOOLS_JAR:?set TLA2TOOLS_JAR to tla2tools.jar}
classes="$h/classes"
if [ ! -d "$classes" ]; then
  "${JAVAC:-javac}" -nowarn -cp "$jar" -d "$classes" "$h"/*.java
fi
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
cp "$1" "$d/"
o=$(realpath -m "$2")
(cd "$d" && ORACLE="$o" java -Xmx256m -cp "$classes:$jar" pcal.trans -nocfg "$(basename "$1")" >/dev/null 2>&1) || true
