#!/usr/bin/env bash
set -euo pipefail

if printenv ELAN_HOME >/dev/null; then
  export PATH="$ELAN_HOME/bin:$PATH"
elif [[ -x /workspace/.gct-elan/bin/lean ]]; then
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
fi
unset LEAN_PATH LEAN_SRC_PATH

repo=$(git -C "$(dirname "$0")/.." rev-parse --show-toplevel)
requested=HEAD
if [[ $# -gt 0 ]]; then
  requested=$1
fi
revision=$(git -C "$repo" rev-parse --verify --end-of-options "$requested^{tree}")
scratch=$(mktemp -d /tmp/gct-feedback-replay.XXXXXXXX)
checkout="$scratch/source"
printf 'Replaying %s in %s\n' "$revision" "$scratch"

mkdir -p "$checkout/.lake"
git -C "$repo" archive "$revision" | tar -xf - -C "$checkout"
cp -a --reflink=auto "$repo/.lake/packages" "$checkout/.lake/packages"
cd "$checkout"
test ! -e .lake/build
test "$(lean --githash)" = 6caaee842e9495688c1567e78c0e68dbb96942aa
lean --version

python3 -E - "$scratch" <<'PY'
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

scratch = Path(sys.argv[1])
packages = json.loads(Path('lake-manifest.json').read_text())['packages']
for package in packages:
    cmd = ['git', '-C', str(Path('.lake/packages') / package['name'])]
    if subprocess.check_output(cmd + ['rev-parse', 'HEAD'], text=True).strip() != package['rev']:
        raise ValueError(f'Unexpected dependency revision: {package["name"]}')
    if subprocess.check_output(cmd + ['status', '--porcelain', '--untracked-files=no']):
        raise ValueError(f'Modified dependency: {package["name"]}')
print(f'Checked {len(packages)} locked dependency checkouts.')

for package, expected_files, expected_examples in (('F1', 4, 18), ('F2', 1, 7), ('F3', 1, 6)):
    log, = Path('ResearchLogs').glob(f'*-WP-{package}-*.md')
    source = log.read_text()
    inputs = re.findall(r'^\x60{3}lean\n(.*?)^\x60{3}\n', source, re.M | re.S)
    digests = re.findall(r'输入 SHA-256 为 \x60([0-9a-f]{64})\x60', source)
    examples = sum(len(re.findall(r'^example\b', item, re.M)) for item in inputs)
    if len(inputs) != expected_files or len(digests) != expected_files or examples != expected_examples:
        raise ValueError(f'{package} acceptance inputs differ from the recorded count')
    for number, (item, digest) in enumerate(zip(inputs, digests), 1):
        encoded = item.encode()
        if sha256(encoded).hexdigest() != digest:
            raise ValueError(f'{package} acceptance input {number} digest changed')
        (scratch / f'{package}-acceptance-{number}.lean').write_bytes(encoded)
    print(f'Checked {package}: {expected_files} fixed inputs and {examples} assertions.')
PY

git -C "$repo" ls-tree -r --name-only "$revision" |
  grep -E '^(GCT|Examples)(/.*)?\.lean$' > "$scratch/modules.txt"
{
  cat "$scratch/modules.txt"
  printf '%s\n' lean-toolchain lakefile.lean lake-manifest.json LEAN_POLICY.md scripts/check_lean_policy.py \
    scripts/replay_feedback_validation.py scripts/replay_feedback_round.sh .github/workflows/lean-ci.yml
} | xargs sha256sum > "$scratch/source.sha256"

python3 -E scripts/check_lean_policy.py --emit-audit "$scratch/PolicyAudit.lean"
sed -n '/^import /p' "$scratch/PolicyAudit.lean" > "$scratch/Audit.lean"
cat >> "$scratch/Audit.lean" <<'LEAN'

open Lean

run_cmd do
  let env ← getEnv
  let moduleNames := env.allImportedModuleNames
  let declarations := env.const2ModIdx.toArray.filterMap fun (name, index) =>
    let origin := moduleNames[index.toNat]!
    if (`GCT).isPrefixOf origin || (`Examples).isPrefixOf origin then some name else none
  if declarations.isEmpty then
    throwError "No project declarations found"
  -- Reuse the kernel traversal's visited set to check the union of all dependencies.
  let audit : CollectAxioms.M Unit := declarations.forM CollectAxioms.collect
  let (_, state) := (audit.run env).run {}
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for dep in state.axioms do
    unless allowed.contains dep do
      throwError m!"Unexpected project dependency {dep}"
  logInfo m!"Checked foundations of {declarations.size} project declarations."
LEAN
if ! lake --no-cache build > "$scratch/build.log" 2>&1; then
  tail -n 40 "$scratch/build.log"
  exit 1
fi
tail -n 2 "$scratch/build.log"

for input in "$scratch"/F?-acceptance-*.lean; do
  log="$scratch/$(basename "$input" .lean).log"
  if ! lake env lean --stdin -DwarningAsError=true < "$input" > "$log" 2>&1; then
    cat "$log"
    exit 1
  fi
  printf 'Passed %s.\n' "$(basename "$input")"
done

if ! lake env lean --root="$scratch" -DwarningAsError=true "$scratch/Audit.lean" > "$scratch/audit.log" 2>&1; then
  tail -n 40 "$scratch/audit.log"
  exit 1
fi
grep 'Checked foundations' "$scratch/audit.log"

python3 -E - "$scratch/modules.txt" <<'PY'
from pathlib import Path
import sys

expected = {path.removesuffix('.lean') for path in Path(sys.argv[1]).read_text().splitlines()}
root = Path('.lake/build/lib/lean')
actual = {str(path.relative_to(root).with_suffix('')) for path in root.rglob('*.olean')}
if expected != actual:
    raise ValueError((sorted(expected - actual), sorted(actual - expected)))
print(f'Regenerated all {len(actual)} project modules from source.')
PY

sha256sum --check --quiet "$scratch/source.sha256"
python3 -E scripts/replay_feedback_validation.py
