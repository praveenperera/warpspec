#!/usr/bin/env bash
set -euo pipefail

fetch() {
  git init -q "$1"
  git -C "$1" fetch -q --depth 1 "https://github.com/$2" "$3"
  git -C "$1" checkout -q FETCH_HEAD
}
fetch corpus/examples tlaplus/Examples 286420be198d38e1b61c5d55b6d7a912b6386642
# specs such as CCF's live in submodules of the corpus
git -C corpus/examples submodule update -q --init --depth 1
fetch third_party/CommunityModules tlaplus/CommunityModules cbf7a667423a3768aa3c87fe622faf7db1baa2e7
fetch tools/tlapm-src tlaplus/tlapm 8759f9cb99d3b52d2ba8b7b904b9fd73438f5de0
ln -s tlapm-src/library tools/tlapm-lib
