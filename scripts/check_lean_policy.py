#!/usr/bin/env python3
"""Check repository Lean sources and generate the independent kernel audit."""
import argparse
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {".git", ".lake", "__pycache__"}
FORBIDDEN = ("axiom", "sorry", "native_decide", "admit")
VALID_MODULE = re.compile(r"[A-Z][A-Za-z0-9_]*(?:\.[A-Z][A-Za-z0-9_]*)*")
ALLOWED_ROOTS = {"VerifiedIdent", "Examples"}

AUDIT = """
open Lean

run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut inspected := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    let mod := modules[idx.toNat]!
    if (`VerifiedIdent).isPrefixOf mod || (`Examples).isPrefixOf mod then
      let deps ← collectAxioms decl
      for dep in deps do
        unless allowed.contains dep do
          throwError m!"{decl} depends on disallowed foundation {dep}"
      if let some (.thmInfo _) := env.find? decl then
        logInfo m!"{decl}: standard foundations {deps.toList}"
      inspected := inspected + 1
  if inspected == 0 then
    throwError "No project declarations found by the dependency audit."
  logInfo m!"Checked foundations of {inspected} project declarations."
"""


def check() -> list[str]:
    paths = []
    for base, dirs, filenames in os.walk(ROOT):
        dirs[:] = [name for name in dirs if name not in EXCLUDED]
        paths.extend(Path(base, name) for name in filenames if name.endswith(".lean"))
    modules: list[str] = []
    errors = []
    for path in sorted(paths):
        rel = path.relative_to(ROOT)
        for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
            for token in FORBIDDEN:
                if token in line:
                    errors.append(f"{rel}:{i}: forbidden spelling {token}")
        if rel.as_posix() == "lakefile.lean":
            continue
        name = ".".join(rel.with_suffix("").parts)
        if not VALID_MODULE.fullmatch(name) or name.split(".")[0] not in ALLOWED_ROOTS:
            errors.append(f"{rel}: Lean modules must be in {sorted(ALLOWED_ROOTS)}")
        else:
            modules.append(name)
    if not ALLOWED_ROOTS <= set(modules):
        errors.append(f"Missing required root Lean module(s): {sorted(ALLOWED_ROOTS - set(modules))}")
    if errors:
        sys.exit("\n".join(errors))
    print(f"Lean spelling policy passed: {len(paths)} files, {len(modules)} modules.")
    return modules


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit-audit", type=Path)
    args = parser.parse_args()
    modules = check()
    if args.emit_audit:
        imports = ["import Lean.Util.CollectAxioms", *[f"import {module}" for module in modules]]
        args.emit_audit.write_text("\n".join(imports) + "\n" + AUDIT, encoding="utf-8")


if __name__ == "__main__":
    main()
