mkdir -p lane-out; out=$PWD/lane-out; export CARGO_TARGET_DIR=/tmp/target
git worktree add -q --detach /tmp/build HEAD
while read -r w; do
  [ $SECONDS -le 2700 ] || { echo "$w not started"; continue; }
  c=${w%-*}; flag=; dir=debug; [ "${w##*-}" = dev ] || { flag=--release; dir=release; }
  if git -C /tmp/build checkout -q -f "$c" && (cd /tmp/build && cargo build --locked $flag --bin warpspec < /dev/null) > "/tmp/$w.log" 2>&1 &&
    strip -o "$out/$w" "/tmp/target/$dir/warpspec" && "$out/$w" --version; then echo "$w built at $((SECONDS / 60)) min"
  else tail -n 40 "/tmp/$w.log" > "$out/$w.failed"; rm -f "$out/$w"; echo "$w does not build"; fi
done <<'LIST'
b39af46df9e0e0a10669a37d814b275ca23a0306-dev
8537bbc37baa6e4b78cb3d40a0560f0918bedc65-dev
75ddc40599c1c9c03d0cd6cabc0ace0671b9ac55-dev
0c1572dc5f8ef8daab2a6610ba4ee0748b5597b0-dev
LIST
