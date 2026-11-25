#!/usr/bin/env python3
"""Recompile the three identified historical proof packages in temporary directories."""

import argparse
import hashlib
from io import BytesIO
import json
import os
from pathlib import Path
import re
import stat
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile


ROOT = Path(__file__).resolve().parents[1]
LEAN_COMMIT = "6caaee842e9495688c1567e78c0e68dbb96942aa"
PACKAGES = (
    ("LEG-01", "Universe_Strict_Lean_Verification", "Generalized",
     "ad3a22f7d6f84e3192c1cd62cef66d5bd583868a062241dcb4d49d51fed5f0a0"),
    ("LEG-02", "Universe_Research_Revision", "Extensions",
     "c52ef8a60205ec7e448f9e9758a920479f5d4ab25a74098b346707952078b458"),
    ("LEG-03", "Universe_Universal_Input_Time_Verification", "Time",
     "300430265ce10c01824670c04341da60a0a8182e71c094093a0148c739acedc2"),
)
FORBIDDEN = re.compile(r"axiom|sorry|admit|native_decide|\bunsafe\b")
AUDIT = """
open Lean

run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let kernel := env.toKernelEnv
  let auditedModules : List Name := [MODULE_NAMES]
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut constants := 0
  let mut compilerNames := 0
  let mut unsafeConstants := 0
  for (decl, idx) in env.const2ModIdx.toArray do
    let mod := modules[idx.toNat]!
    if auditedModules.contains mod then
      seen := seen.insert mod
      let some info := kernel.find? decl | do
        compilerNames := compilerNames + 1
        continue
      if info.isUnsafe then
        unsafeConstants := unsafeConstants + 1
        continue
      if let .axiomInfo _ := info then
        throwError m!"{decl} is a local axiom"
      let deps ← collectAxioms decl
      for dep in deps do
        unless allowed.contains dep do
          throwError m!"{decl} depends on disallowed foundation {dep}"
      if let .thmInfo _ := info then
        logInfo m!"THEOREM {decl}: {deps.toList}"
      constants := constants + 1
  logInfo m!"CONSTANTS {constants} UNSAFE {unsafeConstants} COMPILER_NAMES {compilerNames}"
  for mod in auditedModules do
    logInfo m!"MODULE {mod}: {seen.contains mod}"
"""


# Independent fixtures for concrete models and removed hypotheses.
WITNESSES = {
    "LEG-01": """import Generalized

namespace LegacyLeg01Check

open UniverseFormal

private abbrev State := Bool × Bool
private def fine : State → Bool := Prod.fst
private def coarse : State → Bool := fun state => !state.1
private def incompatible : State → Bool := Prod.snd

theorem realized_factorization :
    ∃ drop : Image fine → Image coarse, Compatible coarse fine drop ∧
      ∀ other : Image fine → Image coarse, Compatible coarse fine other → other = drop := by
  have refines : FiberRefinement coarse fine := by
    intro first second same
    exact congrArg Bool.not same
  obtain ⟨drop, agrees⟩ := (factorsThrough_iff_fiberRefinement coarse fine).2 refines
  exact ⟨drop, agrees, fun _ other => compatible_unique other agrees⟩

theorem refinement_collision_blocks_factorization :
    ¬ FactorsThrough incompatible fine := by
  intro factors
  have refines : FiberRefinement incompatible fine := by
    intro first second same
    exact (factorsThrough_iff_fiberRefinement incompatible fine).1 factors same
  have impossible : (false : Bool) = true :=
    refines (x := (false, false)) (x' := (false, true)) rfl
  cases impossible

private def lawful (state : State) : Prop := state.1 = false

open HypothesisAudit.Actuality in
theorem one_law_allows_one_or_many :
    ∃ one many : State → Prop,
      Compatible lawful (false, false) one ∧ Compatible lawful (false, false) many ∧
        ¬ ParallelActual one ∧ ParallelActual many :=
  same_law_supports_one_and_many_actuality_models lawful
    (false, false) (false, true) rfl rfl (by decide)

open HypothesisAudit.Branching in
theorem overwrite_can_merge :
    ¬ NoMerging Overwrite := by
  intro separates
  have impossible : (false : Bool) = true := separates false true false false rfl
  cases impossible

end LegacyLeg01Check
""",
    "LEG-02": """import Extensions

namespace LegacyReplay

open ResearchRevision.Feedback

private def copyCommand (_state command : Bool) : Bool := command

private def alwaysFalse (_time : Nat) (_state : Bool) : Bool := false

private def changeAtTwo (time : Nat) (_state : Bool) : Bool := decide (2 ≤ time)

theorem schedules_agree_through_two (initial : Bool) :
    ∀ time : Nat, time ≤ 2 →
      ScheduledRun copyCommand alwaysFalse initial time = ScheduledRun copyCommand changeAtTwo initial time := by
  apply scheduled_run_agrees_through_horizon copyCommand alwaysFalse changeAtTwo initial 2
  intro time early state
  change false = decide (2 ≤ time)
  simp [Nat.not_le_of_gt early]

theorem schedule_agreement_cannot_extend_to_three :
    ¬ PoliciesAgreeBefore alwaysFalse changeAtTwo 3 ∧
      ScheduledRun copyCommand alwaysFalse false 3 ≠ ScheduledRun copyCommand changeAtTwo false 3 := by
  constructor
  · intro agree
    have impossible : false = true := agree 2 (by decide) false
    cases impossible
  · decide

end LegacyReplay
""",
    "LEG-03": """import Time

namespace LegacyReplay

open ResearchTime.Reparametrization

private def duplicatePosition (position : Nat × Bool) : Nat := position.1

private def zeroFlag (position : Nat) : Bool := decide (position = 0)

theorem duplicated_positions_keep_paired_readings (reading : Nat) (value : Bool) :
    Correlation (reparam duplicatePosition id) (reparam duplicatePosition zeroFlag) reading value ↔
      Correlation id zeroFlag reading value :=
  correlation_reparam_iff_of_surjective duplicatePosition surjective_parameter_map_can_duplicate_positions.1
    id zeroFlag reading value

theorem duplicated_positions_keep_paired_law (position : Nat × Bool) :
    reparam duplicatePosition zeroFlag position = true ↔ reparam duplicatePosition id position = 0 :=
  (relational_law_iff_after_surjective_reparam duplicatePosition
    surjective_parameter_map_can_duplicate_positions.1 id zeroFlag
    (fun reading value => value = true ↔ reading = 0)).mp
    (fun reading => by simp [zeroFlag]) position

private def firstOnly (_ : Unit) : Bool := false

theorem omitted_position_can_remove_a_paired_reading :
    Correlation id Bool.not true false ∧
      ¬ Correlation (reparam firstOnly id) (reparam firstOnly Bool.not) true false := by
  refine ⟨⟨true, rfl, rfl⟩, ?_⟩
  intro present
  rcases present with ⟨position, found, _⟩
  change false = true at found
  cases found

end LegacyReplay
""",
}


def output(*command, **kwargs):
    return subprocess.check_output(command, text=True, **kwargs).strip()


def read_archives(archive):
    with archive.open("rb") as handle:
        data = handle.read(1_235_174)
    recovered = {}
    for identifier, wrapper, namespace, digest in reversed(PACKAGES):
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"{identifier}: unexpected archive digest")
        with ZipFile(BytesIO(data)) as package:
            names = package.namelist()
            if len(set(names)) != len(names) or package.testzip() is not None:
                raise ValueError(f"{identifier}: duplicate or damaged ZIP member")
            for member in package.infolist():
                parts = member.filename.removesuffix("/").split("/")
                kind = stat.S_IFMT(member.external_attr >> 16)
                if (parts[0] != wrapper or any(p in {"", ".", ".."} for p in parts)
                        or "\\" in member.filename or member.flag_bits & 1
                        or kind not in {0, stat.S_IFREG, stat.S_IFDIR}):
                    raise ValueError(f"{identifier}: invalid ZIP member {member.filename}")
            prefix = f"{wrapper}/"
            source_pattern = re.compile(fr"{namespace}(?:/[A-Z][A-Za-z0-9_]*)?\.lean")
            sources = {
                Path(name.removeprefix(prefix)).with_suffix("").as_posix().replace("/", "."):
                    package.read(name)
                for name in names if source_pattern.fullmatch(name.removeprefix(prefix))
            }
            evidence = json.loads(package.read(prefix + "evidence/full/verification.json"))
            recovered[identifier] = namespace, sources, evidence
            if identifier == "LEG-03":
                data = package.read(prefix + "basis/Universe_Research_Revision.zip")
            elif identifier == "LEG-02":
                data = package.read(prefix + "basis/Universe_Strict_Lean_Verification.zip")
            else:
                historical_lock = json.loads(package.read(prefix + "lake-manifest.json"))["packages"]
    return recovered, historical_lock


def dependency_paths(dependencies):
    current = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    if current != dependencies:
        raise ValueError("The installed dependency lock must match the historical lock")
    paths = []
    for dep in dependencies:
        package = ROOT / ".lake" / "packages" / dep["name"]
        if (output("git", "-C", package, "rev-parse", "HEAD") != dep["rev"]
                or output("git", "-C", package, "status", "--porcelain", "-uno")):
            raise ValueError(f"Dependency checkout differs from lock: {dep['name']}")
        paths.append(str(package / ".lake" / "build" / "lib" / "lean"))
    return paths


def replay(identifier, package, lean, dependency_libs, scratch):
    namespace, sources, evidence = package
    if len(sources) != {"LEG-01": 15, "LEG-02": 3, "LEG-03": 4}[identifier]:
        raise ValueError(f"{identifier}: unexpected number of source modules")
    print(f"{identifier}: compiling {len(sources)} modules", flush=True)
    source_root = scratch / identifier / "src"
    artifacts = scratch / identifier / "lib"
    env = os.environ.copy()
    env.pop("LEAN_SRC_PATH", None)
    env["LEAN_PATH"] = os.pathsep.join([str(artifacts), *dependency_libs])
    command = [lean, f"--root={source_root}", "-DwarningAsError=true"]
    pending = {}
    for module, content in sources.items():
        source = source_root.joinpath(*module.split(".")).with_suffix(".lean")
        code = content.decode("utf-8")
        if FORBIDDEN.search(code):
            raise ValueError(f"{module}: forbidden Lean spelling")
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_bytes(content)
        imports = re.findall(r"(?m)^import (\S+)[ \t]*\r?$", code)
        pending[module] = source, set(imports) & sources.keys()
    while pending:
        ready = sorted(module for module, (_, imports) in pending.items()
                       if imports.isdisjoint(pending))
        if not ready:
            raise ValueError(f"{identifier}: cyclic proof imports")
        for module in ready:
            source, _ = pending.pop(module)
            target = artifacts.joinpath(*module.split(".")).with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            subprocess.run([*command, "-o", target, source], env=env, check=True)

    audit = source_root / "Audit.lean"
    imports = ["import Lean.Elab.Command", "import Lean.Util.CollectAxioms",
               *(f"import {mod}" for mod in sources)]
    modules = ", ".join(f"`{mod}" for mod in sources)
    audit.write_text("\n".join(imports) + "\n" + AUDIT.replace("MODULE_NAMES", modules), encoding="utf-8")
    audit_run = subprocess.run([*command, audit], env=env, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if audit_run.returncode != 0:
        raise ValueError(f"{identifier}: audit command failed\n{audit_run.stdout}")
    log = audit_run.stdout
    counts = re.findall(r"\bCONSTANTS (\d+) UNSAFE (\d+) COMPILER_NAMES (\d+)", log)
    populated = dict(re.findall(r"\bMODULE ([\w.]+): (true|false)", log))
    expected_modules = {name: str(name != namespace).lower() for name in sources}
    if len(counts) != 1 or int(counts[0][0]) == 0 or populated != expected_modules:
        raise ValueError(f"{identifier}: incomplete audit scope: {populated}")
    found = {
        name: {dep.strip() for dep in deps.split(",")} if deps else set()
        for name, deps in re.findall(r"\bTHEOREM (\S+): \[([^\]]*)\]", log)
    }
    indexed = {row["name"]: set(row["axioms"]) for row in evidence["theorems"]}
    discrepancies = sorted(name for name, deps in indexed.items() if found.get(name) != deps)
    if discrepancies:
        raise ValueError(f"{identifier}: historical dependency mismatches: {discrepancies}")
    constants, unsafe_constants, compiler_names = counts[0]
    print(f"{identifier}: {constants} safe kernel declarations, {unsafe_constants} unsafe compiler constants, "
          f"{compiler_names} compiler-only names, "
          f"{len(found)} theorem constants, "
          f"{len(indexed)} indexed dependency sets match, "
          f"{sum(not deps for deps in indexed.values())} indexed theorems use no axioms", flush=True)
    witnesses = source_root / "Witnesses.lean"
    witnesses.write_text(WITNESSES[identifier], encoding="utf-8")
    subprocess.run([*command, witnesses], env=env, check=True)
    print(f"{identifier}: independent positive and boundary witnesses passed", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path, help="original Universe_Universal_Input_Time_Verification.zip")
    args = parser.parse_args()
    lean = Path(output("lean", "--print-prefix")) / "bin" / "lean"
    version = output(lean, "--version")
    if output(lean, "--githash") != LEAN_COMMIT:
        raise ValueError("Use the locked Lean 4.19.0 toolchain")
    print(version, flush=True)
    archives, historical_lock = read_archives(args.archive)
    libraries = dependency_paths(historical_lock)
    with TemporaryDirectory(prefix="gct-legacy-") as scratch:
        for identifier, _, _, _ in PACKAGES:
            dependencies = [] if identifier == "LEG-03" else libraries
            replay(identifier, archives[identifier], lean, dependencies, Path(scratch))


if __name__ == "__main__":
    main()
