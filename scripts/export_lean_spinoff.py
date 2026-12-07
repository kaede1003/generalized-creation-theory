#!/usr/bin/env python3
"""Export de-shelled, dependency-closed Lean 4 mathematical libraries from GCT.

Supports two verified profiles:
  - causal-bounds: 30 self-contained modules (partial identification, mediation
    sharp bounds, proxy calibration, multi-arm / transcript exclusion bounds).
  - full: 111 modules spanning CausalBounds, ProbabilisticCoupling, and
    SystemIdentifiability.

Optionally exports dependency-compatible Examples modules as well, rewrites the
root `GCT` namespace to a clean target namespace (default: `VerifiedIdent`),
generates Lake / CI / policy-audit scaffolding, copies matching exact-arithmetic
Python calculators, and verifies import closure and policy compliance.
"""

from __future__ import annotations

import argparse
from collections import defaultdict, deque
from pathlib import Path
import re
import shutil
import stat
import sys


REPO_ROOT = Path(__file__).resolve().parents[1]
FORBIDDEN_TOKENS = ("axiom", "sorry", "native_decide", "admit")

CAUSAL_SEEDS = [
    "GCT.Causality.TwoStageFeedback",
    "GCT.Causality.TwoStageFeedbackSharpness",
    "GCT.Causality.FeedbackProxyCalibration",
    "GCT.Causality.FeedbackRobustInterval",
    "GCT.Causality.MatchedFeedback",
    "GCT.Causality.JointExclusionBounds",
    "GCT.Causality.ThreeArmExclusion",
    "GCT.Causality.RefinedMediator",
    "GCT.Causality.HistoryCouplingBudget",
    "GCT.Causality.HistoryRecordingBudget",
    "GCT.Causality.PairedOutcomeNoise",
    "GCT.Causality.CrossoverCarryover",
    "GCT.Causality.TranscriptOverlapBudget",
    "GCT.Causality.CleanTranscriptResponse",
    "GCT.Causality.TranscriptResponseRange",
    "GCT.Causality.AuditedResetOverlap",
    "GCT.Causality.MonotoneInputIdentification",
    "GCT.Causality.IntervalInputIdentification",
]

COUPLING_SEEDS = [
    "GCT.Branching.ObservationCoupling",
    "GCT.Branching.ControlledObservationCoupling",
    "GCT.Branching.ProjectiveInitialLaw",
    "GCT.Branching.ProjectiveTransition",
    "GCT.Branching.ProjectiveTrajectory",
    "GCT.Branching.CountableTrace",
    "GCT.Branching.InfiniteTrace",
    "GCT.Branching.SnapshotCompactness",
    "GCT.Branching.JointRecordIdentifiability",
    "GCT.Branching.JointRecordForest",
    "GCT.Branching.ObservationDiscrimination",
    "GCT.Branching.ObservationBayesRisk",
    "GCT.Branching.ObservationBayesRiskCoarsening",
    "GCT.Branching.ObservationBayesRiskChannel",
    "GCT.Branching.ObservationChannelContraction",
    "GCT.Entropy.ConditionalBrier",
    "GCT.Entropy.Categorical",
]

SYSID_SEEDS = [
    "GCT.Causality.AutonomousTrace",
    "GCT.Causality.BinaryHorizonRoot",
    "GCT.Causality.BinaryHorizonReadout",
    "GCT.Causality.FiniteHistoryRank",
    "GCT.Branching.SharedReunion",
    "GCT.Hierarchy.FiniteDistinguisher",
    "GCT.Hierarchy.RelationalDecision",
    "GCT.Hierarchy.RelationalLimit",
    "GCT.Branching.ProbabilityDecision",
    "GCT.Branching.FluxProbabilityDecision",
    "GCT.Causality.FiniteReturnStability",
    "GCT.Causality.BinaryWordIdentification",
    "GCT.Causality.BinaryBiasIdentification",
    "GCT.Causality.UniformBinaryIdentification",
]


def parse_imports() -> tuple[dict[str, set[str]], dict[str, Path]]:
    imports: dict[str, set[str]] = defaultdict(set)
    paths: dict[str, Path] = {}
    for folder in ("GCT", "Examples"):
        for path in sorted((REPO_ROOT / folder).rglob("*.lean")):
            mod = ".".join(path.relative_to(REPO_ROOT).with_suffix("").parts)
            paths[mod] = path
            for line in path.read_text(encoding="utf-8").splitlines():
                m = re.match(r"^\s*import\s+((?:GCT|Examples)(?:\.[A-Za-z0-9_]+)*)", line)
                if m:
                    imports[mod].add(m.group(1))
    return imports, paths


def transitive_closure(seeds: list[str], imports: dict[str, set[str]]) -> set[str]:
    seen: set[str] = set()
    queue: deque[str] = deque(seeds)
    while queue:
        mod = queue.popleft()
        if mod in seen:
            continue
        seen.add(mod)
        for dep in imports.get(mod, ()):
            if dep not in seen:
                queue.append(dep)
    return seen


def compatible_examples(core_modules: set[str], imports: dict[str, set[str]], paths: dict[str, Path]) -> list[str]:
    candidates = [m for m in sorted(paths) if m.startswith("Examples.") and m != "Examples.Smoke"]
    selected: list[str] = []
    for mod in candidates:
        deps = transitive_closure([mod], imports) - {mod}
        if all(d in core_modules or (d.startswith("Examples.") and d != "Examples.Smoke") for d in deps):
            # Ensure every Example dependency is itself closed inside core_modules + Examples.
            if all((transitive_closure([d], imports) - {d}) <= (core_modules | set(candidates)) for d in deps):
                selected.append(mod)
    # Fixed-point prune in case an example depended on an excluded example.
    selected_set = set(selected)
    changed = True
    while changed:
        changed = False
        for mod in list(selected_set):
            deps = imports.get(mod, set())
            if not deps <= (core_modules | selected_set):
                selected_set.remove(mod)
                changed = True
    return sorted(selected_set)


def rewrite_lean_source(content: str, namespace: str) -> str:
    return re.sub(r"\bGCT\b", namespace, content)


def rename_module(mod: str, namespace: str) -> str:
    if mod == "GCT":
        return namespace
    if mod.startswith("GCT."):
        return namespace + mod[3:]
    return mod


def write_text(path: Path, content: str, executable: bool = False) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(content, encoding="utf-8")
    if executable:
        path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


def render_lakefile(pkg_name: str, namespace: str, include_examples: bool) -> str:
    lines = [
        "import Lake",
        "open Lake DSL",
        "",
        f"package {pkg_name} where",
        "  leanOptions := #[⟨`warningAsError, true⟩]",
        "",
        "require mathlib from git",
        '  "https://github.com/leanprover-community/mathlib4.git" @ "c44e0c8ee63ca166450922a373c7409c5d26b00b"',
        "",
        "@[default_target]",
        f"lean_lib {namespace} where",
        f"  globs := #[.andSubmodules `{namespace}]",
    ]
    if include_examples:
        lines.extend([
            "",
            "@[default_target]",
            "lean_lib Examples where",
            "  globs := #[.andSubmodules `Examples]",
        ])
    return "\n".join(lines) + "\n"


def render_policy_checker(namespace: str, include_examples: bool) -> str:
    roots = f'{{"{namespace}", "Examples"}}' if include_examples else f'{{"{namespace}"}}'
    prefix_cond = (
        f"(`{namespace}).isPrefixOf mod || (`Examples).isPrefixOf mod"
        if include_examples
        else f"(`{namespace}).isPrefixOf mod"
    )
    return f'''#!/usr/bin/env python3
"""Check repository Lean sources and generate the independent kernel audit."""
import argparse
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
EXCLUDED = {{".git", ".lake", "__pycache__"}}
FORBIDDEN = ("axiom", "sorry", "native_decide", "admit")
VALID_MODULE = re.compile(r"[A-Z][A-Za-z0-9_]*(?:\\.[A-Z][A-Za-z0-9_]*)*")
ALLOWED_ROOTS = {roots}

AUDIT = """
open Lean

run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut inspected := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    let mod := modules[idx.toNat]!
    if {prefix_cond} then
      let deps ← collectAxioms decl
      for dep in deps do
        unless allowed.contains dep do
          throwError m!"{{decl}} depends on disallowed foundation {{dep}}"
      if let some (.thmInfo _) := env.find? decl then
        logInfo m!"{{decl}}: standard foundations {{deps.toList}}"
      inspected := inspected + 1
  if inspected == 0 then
    throwError "No project declarations found by the dependency audit."
  logInfo m!"Checked foundations of {{inspected}} project declarations."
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
                    errors.append(f"{{rel}}:{{i}}: forbidden spelling {{token}}")
        if rel.as_posix() == "lakefile.lean":
            continue
        name = ".".join(rel.with_suffix("").parts)
        if not VALID_MODULE.fullmatch(name) or name.split(".")[0] not in ALLOWED_ROOTS:
            errors.append(f"{{rel}}: Lean modules must be in {{sorted(ALLOWED_ROOTS)}}")
        else:
            modules.append(name)
    if not ALLOWED_ROOTS <= set(modules):
        errors.append(f"Missing required root Lean module(s): {{sorted(ALLOWED_ROOTS - set(modules))}}")
    if errors:
        sys.exit("\\n".join(errors))
    print(f"Lean spelling policy passed: {{len(paths)}} files, {{len(modules)}} modules.")
    return modules


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit-audit", type=Path)
    args = parser.parse_args()
    modules = check()
    if args.emit_audit:
        imports = ["import Lean.Util.CollectAxioms", *[f"import {{module}}" for module in modules]]
        args.emit_audit.write_text("\\n".join(imports) + "\\n" + AUDIT, encoding="utf-8")


if __name__ == "__main__":
    main()
'''


def render_ci_workflow(namespace: str) -> str:
    return f"""name: Lean CI

on:
  push:
  pull_request:

permissions:
  contents: read

jobs:
  compile-and-audit:
    runs-on: ubuntu-24.04
    timeout-minutes: 35
    steps:
      - uses: actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683 # v4.2.2
        with:
          persist-credentials: false
      - name: Check source policy
        run: python3 scripts/check_lean_policy.py --emit-audit "$RUNNER_TEMP/{namespace}Audit.lean"
      - name: Install pinned Lean toolchain
        shell: bash
        run: |
          set -euo pipefail
          curl -fsSL https://github.com/leanprover/elan/releases/download/v4.1.2/elan-x86_64-unknown-linux-gnu.tar.gz -o "$RUNNER_TEMP/elan.tar.gz"
          echo "f81c2e48c1588d4612cd2c8851947898a45ac8d72748a07dff3a5694f1cf589b  $RUNNER_TEMP/elan.tar.gz" | sha256sum -c -
          tar -xzf "$RUNNER_TEMP/elan.tar.gz" -C "$RUNNER_TEMP" elan-init
          "$RUNNER_TEMP/elan-init" -y --default-toolchain none
          echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
          "$HOME/.elan/bin/elan" toolchain install "$(cat lean-toolchain)"
      - name: Print Lean version and fetch Mathlib cache
        run: |
          lean --version
          lake exe cache get Mathlib.Data.Nat.Basic Mathlib.Analysis.SpecialFunctions.BinaryEntropy \\
            Mathlib.Probability.ProbabilityMassFunction.Constructions Mathlib.Probability.Distributions.Geometric \\
            Mathlib.Probability.Kernel.IonescuTulcea.Traj
          git diff --exit-code -- lake-manifest.json
      - name: Compile and audit all project declarations
        run: |
          lake build
          lake env lean --root="$RUNNER_TEMP" -DwarningAsError=true "$RUNNER_TEMP/{namespace}Audit.lean"
          git diff --exit-code -- lake-manifest.json
"""


def render_readme(
    namespace: str,
    profile: str,
    core_count: int,
    core_loc: int,
    example_count: int,
    barrels: list[tuple[str, str, int]],
    cli_scripts: list[tuple[str, str]],
) -> str:
    barrel_rows = "\n".join(
        f"| `{namespace}.{bname}` | {count} | {desc} |" for bname, desc, count in barrels
    )
    cli_lines = "\n".join(f"- `scripts/{name}`: {desc}" for name, desc in cli_scripts)
    example_note = (
        f" and **{example_count} worked example/counterexample modules** under `Examples/`"
        if example_count
        else ""
    )
    return f"""# {namespace}

Formally verified Lean 4 theorems for **causal partial identification**, **probabilistic Markov-kernel coupling**, and **hidden-state system identifiability**, paired with exact-arithmetic Python verifiers.

- **Export profile**: `{profile}` ({core_count} core Lean modules, {core_loc:,} LOC{example_note})
- **Pinned toolchain**: Lean `4.19.0` + Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`
- **Verification discipline**: `-DwarningAsError=true`, zero unfinished proofs, zero custom foundations (audited strictly to `propext`, `Classical.choice`, `Quot.sound`).

## Library Entrypoints

| Barrel Module | Direct Seed Modules | Scope |
| --- | ---: | --- |
{barrel_rows}

## Exact-Arithmetic CLI Calculators

{cli_lines}

## Build & Kernel Audit

```bash
python3 -E scripts/check_lean_policy.py --emit-audit /tmp/{namespace}Audit.lean
lake build
lake env lean --root=/tmp -DwarningAsError=true /tmp/{namespace}Audit.lean
```

## Provenance & Archive

Extracted mechanically via `scripts/export_lean_spinoff.py` from the archived GCT v1.0 research phase, isolating pure mathematical theorems and synthetic counterexamples without domain-specific narrative or private logs. The complete historical archive (all 340 original Lean modules, 189 research logs, and closeout report `docs/FINAL_CLOSEOUT.md`) is preserved on branch `archive/gct-v1` and tag `v1.0-gct-archive`.
"""


def verify_export(output_dir: Path, namespace: str, expected_modules: set[str]) -> None:
    lean_files = sorted(
        p for p in output_dir.rglob("*.lean") if ".lake" not in p.parts and ".git" not in p.parts
    )
    exported_mods = set()
    for p in lean_files:
        rel = p.relative_to(output_dir)
        if rel.as_posix() == "lakefile.lean":
            continue
        exported_mods.add(".".join(rel.with_suffix("").parts))

    missing = expected_modules - exported_mods
    if missing:
        raise RuntimeError(f"Missing expected exported modules: {sorted(missing)}")

    for p in lean_files:
        rel = p.relative_to(output_dir)
        text = p.read_text(encoding="utf-8")
        for i, line in enumerate(text.splitlines(), 1):
            for token in FORBIDDEN_TOKENS:
                if token in line:
                    raise RuntimeError(f"{rel}:{i}: forbidden token {token}")
            if re.search(r"\bGCT\b", line):
                raise RuntimeError(f"{rel}:{i}: residual GCT identifier: {line}")
            m = re.match(r"^\s*import\s+([A-Za-z0-9_.]+)", line)
            if m:
                target = m.group(1)
                root = target.split(".")[0]
                if root in {namespace, "Examples"} and target not in exported_mods:
                    raise RuntimeError(f"{rel}:{i}: unresolved internal import {target}")


def main() -> None:
    parser = argparse.ArgumentParser(description="Export de-shelled Lean 4 library from GCT.")
    parser.add_argument("--profile", choices=("causal-bounds", "full"), default="full")
    parser.add_argument("--namespace", default="VerifiedIdent")
    parser.add_argument("--include-examples", action="store_true")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--force", action="store_true", help="Overwrite existing output directory.")
    args = parser.parse_args()

    if not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", args.namespace):
        sys.exit("--namespace must be a valid capitalized Lean identifier (e.g. VerifiedIdent).")

    output_dir: Path = args.output.resolve()
    if output_dir.exists():
        if not args.force:
            sys.exit(f"Output directory already exists: {output_dir} (pass --force to overwrite)")
        shutil.rmtree(output_dir)
    output_dir.mkdir(parents=True, exist_ok=True)

    imports, paths = parse_imports()

    if args.profile == "causal-bounds":
        seeds = list(CAUSAL_SEEDS)
        barrels = [
            (
                "CausalBounds",
                "Two-stage mediation sharp bounds, Rogan-Gladen proxy calibration, "
                "multi-arm/transcript exclusion bounds, monotone/interval input identification.",
                len(CAUSAL_SEEDS),
            ),
        ]
        barrel_seed_map = {"CausalBounds": CAUSAL_SEEDS}
        cli_map = [
            ("check_mediator_exclusion.py", "check_mediator_exclusion.py",
             "Exact rational minimum exclusion-violating mass for binary multi-arm mediator tables."),
            ("check_transcript_tv.py", "check_transcript_tv.py",
             "Exact total-variation and output-gap bounds for normalized probability boxes."),
        ]
    else:
        seeds = CAUSAL_SEEDS + COUPLING_SEEDS + SYSID_SEEDS
        barrels = [
            (
                "CausalBounds",
                "Two-stage mediation sharp bounds, proxy misclassification calibration, "
                "multi-arm/transcript exclusion bounds, monotone/interval input identification.",
                len(CAUSAL_SEEDS),
            ),
            (
                "ProbabilisticCoupling",
                "Finite & controlled Markov-kernel couplings, projective initial laws & "
                "trajectories, joint-record forest identifiability, Bayes risk channel contraction.",
                len(COUPLING_SEEDS),
            ),
            (
                "SystemIdentifiability",
                "Minimal finite autonomous trace realization, finite-history horizon rank bounds, "
                "pairwise/shared reunion, relational & probabilistic refinement decision procedures.",
                len(SYSID_SEEDS),
            ),
        ]
        barrel_seed_map = {
            "CausalBounds": CAUSAL_SEEDS,
            "ProbabilisticCoupling": COUPLING_SEEDS,
            "SystemIdentifiability": SYSID_SEEDS,
        }
        cli_map = [
            ("check_mediator_exclusion.py", "check_mediator_exclusion.py",
             "Exact rational minimum exclusion-violating mass for binary multi-arm mediator tables."),
            ("check_transcript_tv.py", "check_transcript_tv.py",
             "Exact total-variation and output-gap bounds for normalized probability boxes."),
            ("check_gct_autonomous_trace.py", "check_autonomous_trace.py",
             "Exact minimum deterministic autonomous state count (lasso transient + period) from finite traces."),
        ]

    core_modules = sorted(transitive_closure(seeds, imports))
    example_modules = (
        compatible_examples(set(core_modules), imports, paths) if args.include_examples else []
    )

    core_loc = 0
    expected_exported: set[str] = {args.namespace}

    # Export core Lean modules.
    for mod in core_modules:
        src = paths[mod]
        rewritten = rewrite_lean_source(src.read_text(encoding="utf-8"), args.namespace)
        core_loc += len(rewritten.splitlines())
        new_mod = rename_module(mod, args.namespace)
        expected_exported.add(new_mod)
        dst = output_dir / Path(*new_mod.split(".")).with_suffix(".lean")
        write_text(dst, rewritten)

    # Write suite barrel modules.
    barrel_mod_names: list[str] = []
    for bname, bseeds in barrel_seed_map.items():
        bmod = f"{args.namespace}.{bname}"
        barrel_mod_names.append(bmod)
        expected_exported.add(bmod)
        body = "\n".join(f"import {rename_module(m, args.namespace)}" for m in sorted(bseeds)) + "\n"
        write_text(output_dir / args.namespace / f"{bname}.lean", body)

    # Write root namespace module.
    root_imports = [rename_module(m, args.namespace) for m in core_modules] + barrel_mod_names
    write_text(
        output_dir / f"{args.namespace}.lean",
        "\n".join(f"import {m}" for m in root_imports) + "\n",
    )

    # Optionally export compatible Examples modules.
    if args.include_examples:
        expected_exported.add("Examples")
        for mod in example_modules:
            src = paths[mod]
            rewritten = rewrite_lean_source(src.read_text(encoding="utf-8"), args.namespace)
            expected_exported.add(mod)
            dst = output_dir / Path(*mod.split(".")).with_suffix(".lean")
            write_text(dst, rewritten)
        write_text(
            output_dir / "Examples.lean",
            "\n".join(f"import {m}" for m in example_modules) + "\n",
        )

    # Copy pinned toolchain and update package name in lake-manifest.json.
    pkg_name = args.namespace.lower()
    shutil.copy2(REPO_ROOT / "lean-toolchain", output_dir / "lean-toolchain")
    manifest_text = (REPO_ROOT / "lake-manifest.json").read_text(encoding="utf-8")
    updated_manifest = re.sub(
        r'("name"\s*:\s*)"gct"',
        rf'\1"{pkg_name}"',
        manifest_text,
        count=1,
    )
    write_text(output_dir / "lake-manifest.json", updated_manifest)

    # Write Lake config, .gitignore, policy checker, CI workflow, and README.
    write_text(
        output_dir / "lakefile.lean",
        render_lakefile(pkg_name, args.namespace, args.include_examples),
    )
    write_text(output_dir / ".gitignore", ".lake/\nbuild/\n__pycache__/\n*.pyc\n")
    write_text(
        output_dir / "scripts" / "check_lean_policy.py",
        render_policy_checker(args.namespace, args.include_examples),
        executable=True,
    )
    write_text(
        output_dir / ".github" / "workflows" / "lean-ci.yml",
        render_ci_workflow(args.namespace),
    )

    # Copy Python CLI calculators.
    cli_readme_entries: list[tuple[str, str]] = []
    for src_name, dst_name, desc in cli_map:
        src_path = REPO_ROOT / "scripts" / src_name
        dst_path = output_dir / "scripts" / dst_name
        shutil.copy2(src_path, dst_path)
        dst_path.chmod(dst_path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
        cli_readme_entries.append((dst_name, desc))

    write_text(
        output_dir / "README.md",
        render_readme(
            args.namespace,
            args.profile,
            len(core_modules),
            core_loc,
            len(example_modules),
            barrels,
            cli_readme_entries,
        ),
    )

    # Run static integrity and import-closure verification.
    verify_export(output_dir, args.namespace, expected_exported)

    print(
        f"Exported {args.namespace} ({args.profile}) to {output_dir}: "
        f"{len(core_modules)} core modules ({core_loc} LOC), "
        f"{len(barrel_mod_names)} barrel modules, "
        f"{len(example_modules)} example modules, "
        f"{len(cli_map)} Python CLI tools. All checks passed."
    )


if __name__ == "__main__":
    main()
