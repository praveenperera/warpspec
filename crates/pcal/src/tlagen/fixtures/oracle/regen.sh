#!/usr/bin/env bash
# Regenerates the tlagen test fixtures with pcal.trans 1.12: for each spec, the exploded AST,
# symbol table and parser flags as Rust (Emit.java) and the translated lines (.expected)
# usage: regen.sh [path/to/tla2tools.jar]
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
jar=${1:-${TLA2TOOLS_JAR:-$HOME/code/tla-gpu-model-checker/tools/tla2tools.jar}}
work=$(mktemp -d "$here/.work.XXXXXX")
trap 'rm -rf "$work"' EXIT

# spec, fixture name, expected-file suffix, pcal.trans options
run() {
    local spec=$1 name=$2 suffix=$3
    shift 3
    cp "$here/$spec.tla" "$work/$spec.tla"
    (cd "$work" && java -cp "$jar" pcal.trans -nocfg "$@" "$spec.tla" >/dev/null)
    (cd "$here" && java -cp "$jar" Emit.java "$spec.tla" "$name" "$@") >"$here/../$name.rs"
    awk '/^\\\* BEGIN TRANSLATION/{f=1;next} /^\\\* END TRANSLATION/{f=0} f' "$work/$spec.tla" \
        >"$here/../$name$suffix.expected"
}

run A1 a1 ""
run A1 a1 _wf_termination -wf -termination
run MP1 mp1 ""
run MP2 mp2 _wf_termination -wf -termination
run MP3 mp3 _wfnext_nodone -wfNext -noDoneDisjunct
run MP4 mp4 _wf -wf
run MP5 mp5 ""
run U2 u2 _sf -sf
run U3 u3 _wf -wf
