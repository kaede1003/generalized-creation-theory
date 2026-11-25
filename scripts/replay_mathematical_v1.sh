#!/usr/bin/env bash
set -euo pipefail

replay_inputs() {
  local scratch=$1 file report
  python3 -E - "$scratch" <<'PY'
from pathlib import Path
import re
import sys

scratch = Path(sys.argv[1])
inputs = scratch / 'acceptance'
inputs.mkdir(exist_ok=True)
logs = (
    ('T101', 'WP-11-BASELINE-101', 2), ('T107', 'WP-11-BASELINE-107', 3),
    ('T109', 'WP-S1-SNAPSHOT-FORK', 1), ('T110', 'WP-S2-DATED-SNAPSHOT', 2),
    ('T111', 'WP-S3-PROBABILISTIC-FORK', 2), ('T112', 'WP-S4-HIERARCHICAL-FEEDBACK', 1),
    ('T113', 'WP-U1-OBSERVATION-COUPLING', 1), ('T114', 'WP-U2-CONTROLLED-COUPLING', 1),
    ('T115', 'WP-I1-DETERMINISTIC-TRACE', 1), ('T116', 'WP-I2-INTEGRATED-GENERATION', 1),
    ('T117', 'WP-I3-INTEGRATED-HISTORY', 1), ('T118', 'WP-P1-MECHANISM-COMPARISON', 2),
)
proof_count = guard_count = 0
for group, suffix, expected in logs:
    source = Path(f'ResearchLogs/2026-11-25-{suffix}.md').read_bytes()
    blocks = re.findall(rb'^```lean\n(.*?)^```\n', source, re.M | re.S)
    assert len(blocks) == expected, (group, len(blocks))
    for block_number, code in enumerate(blocks, 1):
        (inputs / f'{group}-{block_number}.lean').write_bytes(code)
        proof_count += len(re.findall(rb'^(?:example|theorem)\b', code, re.M))
        guard_count += len(re.findall(rb'^#guard\b', code, re.M))
    if group == 'T118':
        exact, = re.findall(rb'^```python\n(.*?)^```\n', source, re.M | re.S)
        (inputs / 'T118-exact.py').write_bytes(exact)
assert (proof_count, guard_count) == (74, 6), (proof_count, guard_count)
report = Path('docs/FOUNDATION_REPORT.md').read_bytes()
detectors, = re.findall(rb"^  lake env lean --stdin -DwarningAsError=true <<'LEAN'\n(.*?)^LEAN\n", report, re.M | re.S)
assert len(re.findall(rb'^#guard\b', detectors, re.M)) == 8
(inputs / 'detectors.lean').write_bytes(detectors)
print('Prepared 18 Lean acceptance inputs and the detector input.')
PY
  for file in "$scratch"/acceptance/*.lean; do
    report="$scratch/acceptance/$(basename "$file" .lean).log"
    if ! lake env lean --stdin -DwarningAsError=true < "$file" > "$report" 2>&1; then
      cat "$report"
      return 1
    fi
    printf 'Passed %s\n' "$(basename "$file")"
  done
  cat "$scratch/acceptance/detectors.log"
  python3 -E "$scratch/acceptance/T118-exact.py"
  printf 'Replayed 74 Lean assertions, 6 additional guards, 8 detector groups, and the T118 exact tables.\n'
}

main() {
  local repo scratch checkout inputs_pid audit_status=0 inputs_status=0
  local frozen=a7e9394350273ebf0b386aecd7bdeb4fcdaeddc1
  export ELAN_HOME="${ELAN_HOME:-/workspace/.gct-elan}"
  export PATH="$ELAN_HOME/bin:$PATH"
  unset LEAN_PATH LEAN_SRC_PATH
  repo=$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)
  scratch=$(mktemp -d /tmp/gct-mathematical-v1.XXXXXXXX)
  checkout="$scratch/source"
  printf 'Frozen revision %s, replay directory %s\n' "$frozen" "$scratch"
  mkdir "$checkout"
  git -C "$repo" archive "$frozen" | tar -xf - -C "$checkout"
  test ! -e "$checkout/.lake"
  mkdir "$checkout/.lake"
  cp -a --reflink=auto "$repo/.lake/packages" "$checkout/.lake/packages"
  cd "$checkout"
  test ! -e .lake/build
  lean --version
  test "$(lean --githash)" = 6caaee842e9495688c1567e78c0e68dbb96942aa
  python3 -E - "$scratch" <<'PY'
from pathlib import Path
import json
import subprocess
import sys

scratch = Path(sys.argv[1])
packages = json.loads(Path('lake-manifest.json').read_text())['packages']
assert len(packages) == 9
for package in packages:
    git = ['git', '-C', str(Path('.lake/packages') / package['name'])]
    assert subprocess.check_output(git + ['rev-parse', 'HEAD'], text=True).strip() == package['rev'], package['name']
    assert not subprocess.check_output(git + ['status', '--porcelain', '--untracked-files=no'], text=True), package['name']
print(f'Verified {len(packages)} pinned dependency trees.')
sources = sorted([Path('GCT.lean'), Path('Examples.lean'),
                  *Path('GCT').rglob('*.lean'), *Path('Examples').rglob('*.lean')])
assert len(sources) == 289, len(sources)
(scratch / 'project-sources.txt').write_text(''.join(f'{path}\n' for path in sources))
configs = ['lean-toolchain', 'lake-manifest.json', 'lakefile.lean', 'LEAN_POLICY.md',
           'scripts/check_lean_policy.py', '.github/workflows/lean-ci.yml']
(scratch / 'frozen-files.txt').write_text((scratch / 'project-sources.txt').read_text() + '\n'.join(configs) + '\n')
PY
  xargs -r sha256sum < "$scratch/frozen-files.txt" > "$scratch/frozen-before.sha256"
  python3 scripts/check_lean_policy.py --emit-audit "$scratch/Audit.lean"
  lake --no-cache build > "$scratch/build.log" 2>&1 || { tail -n 35 "$scratch/build.log"; return 1; }
  tail -n 2 "$scratch/build.log"
  replay_inputs "$scratch" &
  inputs_pid=$!
  printf 'Starting full project foundation audit\n'
  lake env lean --root="$scratch" -DwarningAsError=true "$scratch/Audit.lean" > "$scratch/audit.log" 2>&1 || audit_status=$?
  wait "$inputs_pid" || inputs_status=$?
  if (( audit_status != 0 )); then
    tail -n 35 "$scratch/audit.log"
    return "$audit_status"
  fi
  if (( inputs_status != 0 )); then
    return "$inputs_status"
  fi
  rg 'Checked foundations' "$scratch/audit.log"
  python3 -E - "$scratch/project-sources.txt" <<'PY'
from pathlib import Path
import sys

expected = {path.removesuffix('.lean') for path in Path(sys.argv[1]).read_text().splitlines()}
root = Path('.lake/build/lib/lean')
actual = {str(path.relative_to(root).with_suffix('')) for path in root.rglob('*.olean')}
assert expected == actual, (sorted(expected - actual), sorted(actual - expected))
print(f'Regenerated all {len(actual)} project modules.')
PY
  sha256sum --check --quiet "$scratch/frozen-before.sha256"
  printf 'Verified frozen source and configuration digests after rebuild.\n'
}

if [[ "${BASH_SOURCE[0]}" == "$0" ]]; then
  main "$@"
fi
