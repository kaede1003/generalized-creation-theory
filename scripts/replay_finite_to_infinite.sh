#!/usr/bin/env bash
set -euo pipefail

export ELAN_HOME="${ELAN_HOME:-/workspace/.gct-elan}"
export PATH="$ELAN_HOME/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH

repo=$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)
revision=$(git -C "$repo" rev-parse --verify --end-of-options "${1:-HEAD}^{commit}")
scratch=$(mktemp -d /tmp/gct-finite-to-infinite.XXXXXXXX)
checkout="$scratch/source"
printf 'Replaying %s in %s\n' "$revision" "$scratch"

mkdir "$checkout"
git -C "$repo" archive "$revision" | tar -xf - -C "$checkout"
test ! -e "$checkout/.lake"
mkdir "$checkout/.lake"
cp -a --reflink=auto "$repo/.lake/packages" "$checkout/.lake/packages"
cd "$checkout"
test ! -e .lake/build
lean --version
test "$(lean --githash)" = 6caaee842e9495688c1567e78c0e68dbb96942aa

python3 -E - "$scratch" <<'PY'
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

scratch = Path(sys.argv[1])
packages = json.loads(Path('lake-manifest.json').read_text())['packages']
for package in packages:
    git = ['git', '-C', str(Path('.lake/packages') / package['name'])]
    assert subprocess.check_output(git + ['rev-parse', 'HEAD'], text=True).strip() == package['rev'], package['name']
    assert not subprocess.check_output(git + ['status', '--porcelain', '--untracked-files=no']), package['name']
print(f'Checked {len(packages)} locked dependency checkouts.')

modules = sorted([Path('GCT.lean'), Path('Examples.lean'),
                  *Path('GCT').rglob('*.lean'), *Path('Examples').rglob('*.lean')])
(scratch / 'modules.txt').write_text(''.join(f'{path}\n' for path in modules))
configs = ['lean-toolchain', 'lakefile.lean', 'lake-manifest.json', 'LEAN_POLICY.md',
           'scripts/check_lean_policy.py', '.github/workflows/lean-ci.yml']
(scratch / 'sources.txt').write_text((scratch / 'modules.txt').read_text() + '\n'.join(configs) + '\n')

for package, expected, assertions in (('L1', 1, 6), ('L2', 2, 7), ('L3', 1, 2)):
    log, = Path('ResearchLogs').glob(f'*-WP-{package}-*.md')
    source = log.read_bytes()
    inputs = re.findall(rb'^```lean\n(.*?)^```\n', source, re.M | re.S)
    digests = re.findall(r'输入 SHA-256 为 `([0-9a-f]{64})`', source.decode())
    assert len(inputs) == len(digests) == expected, (package, len(inputs))
    assert sum(len(re.findall(rb'^(?:example|theorem)\b', code, re.M)) for code in inputs) == assertions, package
    for number, (acceptance, digest) in enumerate(zip(inputs, digests), 1):
        assert hashlib.sha256(acceptance).hexdigest() == digest, (package, number)
        (scratch / f'{package}-acceptance-{number}.lean').write_bytes(acceptance)
print('Checked hashes of 4 Lean inputs with 15 acceptance assertions.')
PY

xargs -r sha256sum < "$scratch/sources.txt" > "$scratch/sources-before.sha256"
python3 -E scripts/check_lean_policy.py --emit-audit "$scratch/Audit.lean"
lake --no-cache build > "$scratch/build.log" 2>&1 || { tail -n 40 "$scratch/build.log"; exit 1; }
tail -n 2 "$scratch/build.log"

for input in "$scratch"/L?-acceptance-*.lean; do
  log="${input%.lean}.log"
  lake env lean --stdin -DwarningAsError=true < "$input" > "$log" 2>&1 || {
    cat "$log"
    exit 1
  }
  printf 'Passed %s.\n' "$(basename "$input")"
done

printf 'Running full project foundation audit.\n'
lake env lean --root="$scratch" -DwarningAsError=true "$scratch/Audit.lean" > "$scratch/audit.log" 2>&1 || {
  tail -n 40 "$scratch/audit.log"
  exit 1
}
rg 'Checked foundations' "$scratch/audit.log"

python3 -E - "$scratch/modules.txt" <<'PY'
from pathlib import Path
import sys

expected = {path.removesuffix('.lean') for path in Path(sys.argv[1]).read_text().splitlines()}
root = Path('.lake/build/lib/lean')
actual = {str(path.relative_to(root).with_suffix('')) for path in root.rglob('*.olean')}
assert expected == actual, (sorted(expected - actual), sorted(actual - expected))
print(f'Regenerated all {len(actual)} project modules from source.')
PY
sha256sum --check --quiet "$scratch/sources-before.sha256"
printf 'Source and configuration digests unchanged.\n'
