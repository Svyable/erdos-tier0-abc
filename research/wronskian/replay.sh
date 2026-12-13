#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
math=$(cd "${ABC_MATHLIB:?set ABC_MATHLIB to a cached Mathlib v4.33.1 checkout}" && pwd)
test "$(git -C "$math" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test "$(git hash-object ../../Tier0/Rad.lean)" = cae7af9b93ecfb668a8e94e857fefaf42f5a153f
test "$(git hash-object ../../Tier0/Abc.lean)" = 058e618ef16ef81581eeecff8494a8ef9b0fade7
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir -p "$tmp/Tier0"
cp lean-toolchain *.lean "$tmp"
# Two mechanical compatibility changes to a temporary copy of the parent.
sed 's/Mathlib.Basic.Real.Basic/Mathlib.Data.Real.Basic/' ../../Tier0/Rad.lean > "$tmp/Tier0/Rad.lean"
sed '/    apply Finset.prod_le_prod$/a\    · intro i _; omega' ../../Tier0/Abc.lean > "$tmp/Tier0/Abc.lean"
cd "$tmp"
lean --version | tee version
grep -Fq '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' version
export LEAN_PATH="$tmp:$math/.lake/build/lib/lean"
for l in "$math"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$l"; done
# Some partial caches lack just these modules. Rebuild them in the
# temporary directory without writing into the Mathlib checkout.
for m in Mathlib/Data/Nat/Prime/Factorial Mathlib/Data/Nat/Choose/Dvd Mathlib/NumberTheory/Primorial; do
  if [[ ! -e "$math/.lake/build/lib/lean/$m.olean" ]]; then
    if [[ ! -d "$tmp/Mathlib" ]]; then cp -as "$math/.lake/build/lib/lean/Mathlib" "$tmp/"; fi
    mkdir -p "$tmp/$(dirname "$m")"
    (cd "$math" && lean -o "$tmp/$m.olean" "$m.lean")
  fi
done
python3 - <<'PY'
from pathlib import Path
import re
for file in [*Path('.').glob('*.lean'), *Path('Tier0').glob('*.lean')]:
    source = re.sub(r'/-(?:.|\n)*?-/', '', file.read_text())
    source = re.sub(r'--.*', '', source)
    if re.search(r'\b(sorry|admit|native_decide|axiom|constant|unsafe)\b', source):
        raise SystemExit(f'forbidden token in {file}')
PY
for m in Tier0/Rad Tier0/Abc FermatRows Peel ExactSpan Ceiling Layers OrderBound Thin Budget Adaptive Universal Denominator WronskianDen PrimeCoordinate CoordinateBudget PastenGrowth TwoSites SharpGrowth PrimeSpacing HeightFloor RadicalLift RadicalSaving PowerCriterion; do
  echo "Checking $m"
  lean -DwarningAsError=true -o "$m.olean" "$m.lean" 2>&1 | tee "$m.log"
done
python3 - <<'PY'
from pathlib import Path
import re
allowed = {'propext','Classical.choice','Quot.sound'}
seen = set()
for file in [*Path('.').glob('*.lean'), *Path('Tier0').glob('*.lean')]:
    expected = {s.split()[-1].split('.')[-1] for s in file.read_text().splitlines()
                if s.startswith('#print axioms ')}
    actual = set()
    for line in file.with_suffix('.log').read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
        if not m or not set(m[2].split(', ')) <= allowed:
            raise SystemExit(line)
        actual.add(m[1].split('.')[-1])
        seen.add(m[1])
    if expected != actual or not actual:
        raise SystemExit((file, expected ^ actual))
if len(seen) != 115:
    raise SystemExit(f'unexpected report count {len(seen)}')
print('PASS',len(seen),'standard-only axiom reports')
PY
python3 "$src/check.py" > normal
python3 -O "$src/check.py" > optimized
diff -u normal optimized
cat normal
