#!/bin/sh
# Build everything, compile the README's code, and cross-check against an independent simulator.
set -eu
cd "$(dirname "$0")/.."
mkdir -p out
if grep -rnE '\b(sorry|native_decide|axiom)\b' ElectroLean --include='*.lean'; then
  echo "unexpected escape hatch in the library" >&2; exit 1
fi
lake build
awk '/^```lean$/{p=1;next} /^```$/{p=0} p' README.md > out/Readme.lean
# The rest is independent, so it runs together.
(lake lean out/Readme.lean > out/readme.log 2>&1) & readme=$!
python3 -B scripts/selftest.py > out/selftest.log 2>&1 & selftest=$!
lake lean scripts/Export.lean > out/export.log 2>&1 || { cat out/export.log; exit 1; }
# The README's drawings must show the circuits that Lean found.
(lake lean scripts/Draw.lean > out/draw.log 2>&1 && diff -rq docs/circuits out/draw >> out/draw.log) & draw=$!
python3 scripts/crosscheck.py random > out/random.log 2>&1 & random=$!
python3 scripts/crosscheck.py designs > out/designs.log 2>&1 & designs=$!
python3 scripts/crosscheck.py power > out/power.log 2>&1 & power=$!
failed=0
wait $readme || { cat out/readme.log; failed=1; }
wait $selftest || { cat out/selftest.log; failed=1; }
wait $draw || { cat out/draw.log; echo "drawings differ: cp out/draw/* docs/circuits/"; failed=1; }
wait $random || failed=1
wait $designs || failed=1
wait $power || failed=1
cat out/random.log
grep -v '^ ' out/designs.log out/power.log | sed 's/^[^:]*://'
[ $failed = 0 ] || { echo "CHECKS FAILED" >&2; exit 1; }
echo "all checks passed"
