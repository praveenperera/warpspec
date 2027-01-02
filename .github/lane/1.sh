set +e
S=361fca72cec32bd7e3a8cf3b69d4d6a6d505ec82 K=1 OF=8
mkdir -p lane-out; export JDK_JAVA_OPTIONS="-XX:TieredStopAtLevel=1 -XX:ParallelGCThreads=1"
t() { local s=$SECONDS e=0; "${@:2}" > "lane-out/$1.txt" 2>&1 || e=$?; echo "$1 exit $e in $((SECONDS-s)) s" | tee -a lane-out/times.txt; return $e; }
curl -fsSL --retry 3 -o tools/CommunityModules-deps.jar https://github.com/tlaplus/CommunityModules/releases/download/202612012002/CommunityModules-deps-202612012002.jar
echo "8271a0f6aeba89b4491c597a19ddf9c08e38405455d767af622d887892f4d71d  tools/CommunityModules-deps.jar" | sha256sum -c - || exit 1
t xtask cargo build --locked --manifest-path xtask/Cargo.toml || { tail -40 lane-out/xtask.txt; exit 1; }
cp xtask/target/debug/xtask /tmp/xtask
git worktree add -q --detach /tmp/candidate "$S" || exit 1
t build /tmp/xtask --root /tmp/candidate verify kept-answers build --out "$PWD/lane-out/build" || { tail -40 lane-out/build.txt; exit 1; }
mv lane-out/build /tmp/build; cp /tmp/build/built.json lane-out/; git status --short | head
t check timeout 2700 /tmp/xtask verify kept-answers check --scope full --shard "$K/$OF" --commit "$S" --build /tmp/build --jobs 4 --evidence "lane-out/evidence.$K.json"
tail -n 5 lane-out/check.txt | cut -c1-300
[ -s "lane-out/evidence.$K.json" ]
