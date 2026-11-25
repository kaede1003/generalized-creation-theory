#!/usr/bin/env bash
set -euo pipefail

export ELAN_HOME="${ELAN_HOME:-/workspace/.gct-elan}"
export PATH="$ELAN_HOME/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH

repo=$(git -C "$(dirname "${BASH_SOURCE[0]}")/.." rev-parse --show-toplevel)
tree=$(git -C "$repo" rev-parse --verify --end-of-options "${1:-HEAD}^{tree}")
scratch=$(mktemp -d /tmp/gct-conditional-common.XXXXXXXX)
checkout="$scratch/source"
printf 'Replaying source tree %s in %s\n' "$tree" "$scratch"

mkdir "$checkout"
git -C "$repo" archive "$tree" | tar -xf - -C "$checkout"
test ! -e "$checkout/.lake"
mkdir "$checkout/.lake"
cp -a --reflink=auto "$repo/.lake/packages" "$checkout/.lake/packages"
cd "$checkout"
test ! -e .lake/build
lean --version
test "$(lean --githash)" = 6caaee842e9495688c1567e78c0e68dbb96942aa

python3 -E - "$scratch" "${@:2}" <<'PY'
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

scratch = Path(sys.argv[1])
packages = json.loads(Path("lake-manifest.json").read_text())["packages"]
for package in packages:
    git = ["git", "-C", str(Path(".lake/packages") / package["name"])]
    assert subprocess.check_output(git + ["rev-parse", "HEAD"], text=True).strip() == package["rev"], package["name"]
    assert not subprocess.check_output(git + ["status", "--porcelain", "--untracked-files=no"]), package["name"]
print(f"Checked {len(packages)} locked dependency checkouts.")

modules = sorted([Path("GCT.lean"), Path("Examples.lean"),
                  *Path("GCT").rglob("*.lean"), *Path("Examples").rglob("*.lean")])
(scratch / "modules.txt").write_text("".join(f"{path}\n" for path in modules))
configs = ["lean-toolchain", "lakefile.lean", "lake-manifest.json", "LEAN_POLICY.md",
           "scripts/check_lean_policy.py", "scripts/replay_conditional_common_generation.sh",
           ".github/workflows/lean-ci.yml"]
(scratch / "sources.txt").write_text((scratch / "modules.txt").read_text() + "\n".join(configs) + "\n")

package_ids = sys.argv[2:] or ["C1", "C2", "C3"]
for package in package_ids:
    assert re.fullmatch(r"[A-Z][0-9]+", package), package
    log, = Path("ResearchLogs").glob(f"*-WP-{package}-*.md")
    source = log.read_bytes()
    inputs = re.findall(rb"^```lean\n(.*?)^```\n", source, re.M | re.S)
    digests = re.findall(rb"`([0-9a-f]{64})`", source)
    assert len(inputs) == len(digests) and inputs, (package, len(inputs), len(digests))
    assertions = 0
    for number, (acceptance, digest) in enumerate(zip(inputs, digests), 1):
        assert hashlib.sha256(acceptance).hexdigest().encode() == digest, (package, number)
        assertions += len(re.findall(rb"^(?:example|theorem)\b", acceptance, re.M))
        (scratch / f"{package}-acceptance-{number}.lean").write_bytes(acceptance)
    assert assertions > 0, package
    print(f"Checked {len(inputs)} {package} inputs with {assertions} assertions.")
PY

xargs -r sha256sum < "$scratch/sources.txt" > "$scratch/sources-before.sha256"
python3 -E scripts/check_lean_policy.py --emit-audit "$scratch/Audit.lean"
lake --no-cache build > "$scratch/build.log" 2>&1 || { tail -n 40 "$scratch/build.log"; exit 1; }
tail -n 4 "$scratch/build.log"

for input in "$scratch"/*-acceptance-*.lean; do
  log="${input%.lean}.log"
  lake env lean --stdin -DwarningAsError=true < "$input" > "$log" 2>&1 || {
    cat "$log"
    exit 1
  }
  printf 'Passed %s.\n' "$(basename "$input")"
done

lake env lean --root="$scratch" -DwarningAsError=true "$scratch/Audit.lean" > "$scratch/audit.log" 2>&1 || {
  tail -n 40 "$scratch/audit.log"
  exit 1
}
rg 'Checked foundations' "$scratch/audit.log"

python3 -E - "$scratch/modules.txt" <<'PY'
from pathlib import Path
import sys

expected = {path.removesuffix(".lean") for path in Path(sys.argv[1]).read_text().splitlines()}
root = Path(".lake/build/lib/lean")
actual = {str(path.relative_to(root).with_suffix("")) for path in root.rglob("*.olean")}
assert expected == actual, (sorted(expected - actual), sorted(actual - expected))
print(f"Regenerated all {len(actual)} project modules from source.")
PY
sha256sum --check --quiet "$scratch/sources-before.sha256"
printf 'Source and configuration digests unchanged.\n'
