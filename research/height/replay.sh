#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
math=$(cd "${ABC_MATHLIB:?Set ABC_MATHLIB to the pinned Mathlib checkout}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test "$(git hash-object ../wronskian/FermatRows.lean)" = 6940a2fd8b165bb5605cfc030372aade4c2b2846
test "$(git hash-object ../wronskian/Layers.lean)" = 936504bb43a92b9e4fe14830989691ffd67e0f86
test "$(git hash-object ../wronskian/OrderBound.lean)" = eb0c2d9e0c6131584a4545060e0a7fb7a06054ff
test "$(git hash-object ../wronskian/Thin.lean)" = d798d01b557fdd1f6ad3186796f1267201bb14bf
test "$(git hash-object ../wronskian/Peel.lean)" = c7b7fd43e4898bc763046b2e6d24d7f980643c74
test "$(git hash-object ../wronskian/ExactSpan.lean)" = ab5397f4e5185454531a9a8fcddb665db32c4e74
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp lean-toolchain *.lean ../wronskian/{FermatRows,Layers,OrderBound,Thin,Peel,ExactSpan}.lean "$tmp"
cd "$tmp"
# Parent Layers lacks a report for pow_gt. Add only a print command to this temporary copy.
printf "\n#print axioms Tier0.FermatRows.pow_gt\n" >> Layers.lean
lean --version | grep -F 819816b2e0a3bf405af45ae5c7af2491d8f5bee6
export LEAN_PATH="$tmp:$math/.lake/build/lib/lean"
for l in "$math"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$l"; done
for m in FermatRows Layers OrderBound Thin Gap Range Sharp Obstruction Window Exact Separation Pade PadeBounds PadeGap Peel ExactSpan Realize Dyadic SmoothBudget FirstOrder Neighbor Bands SharpSupport Spectrum SecondThreshold ParityWitness Superpoly TwoScales; do
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" 2>&1 | tee "$m.log"
done
python3 - <<'PY'
from pathlib import Path
import re
allowed = {'propext','Classical.choice','Quot.sound'}
seen = set()
for file in Path('.').glob('*.lean'):
    text=file.read_text()
    if re.search(r'\b(sorry|admit|native_decide|axiom|constant|unsafe)\b',re.sub(r'/-(?:.|\n)*?-/', '', text)):
        raise SystemExit('proof escape '+str(file))
    expected = set(re.findall(r'^theorem (\w+)',text,re.M))
    actual = set()
    for line in file.with_suffix('.log').read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
        if not m or not set(m[2].split(", ")) <= allowed:
            raise SystemExit(line)
        actual.add(m[1].split('.')[-1])
        seen.add(m[1])
    if expected != actual or not actual:
        raise SystemExit((file,expected ^ actual))
if len(seen) != 122:
    raise SystemExit('wrong total')
print('PASS',len(seen),'named axiom audits')
PY
python3 "$src/check.py" > normal
python3 -O "$src/check.py" > optimized
cmp normal optimized
cat normal
