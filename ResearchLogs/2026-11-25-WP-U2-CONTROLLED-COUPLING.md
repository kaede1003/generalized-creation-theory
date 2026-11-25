# WP-U2 有限受控规律的共同转移（GCT-T114）

从 `main` 的 `e654b36d82ea1512bc36eba2b0cbfa74959338b2` 接续。T113 的对象是两个给定有限分布。本包考察两套已经给定的局部生成规律何时能在合法共同状态上运行，并保持各自的演化规律。[T113 共同源态分布](2026-11-25-WP-U1-OBSERVATION-COUPLING.md) · [首版验收范围](../docs/MATHEMATICAL_CORE.md)

## 每条受控转移的相容条件

设 `L`、`R` 是有限状态域，`p : L → O` 与 `q : R → O` 给出共同读数。取合法共同状态 `(l,r)` 满足 `p(l)=q(r)`，对同一指令 `a`，局部模型分别给出归一化后继分布 `Kₗ(a,l)`、`Kᵣ(a,r)`。共同转移的取值域是所有合法共同状态，要求左右投影等于所给局部转移。

`exists_controlled_observation_coupling_iff` 逐行检验每个共同读数在两个局部后继分布中的概率。存在具有所需边缘的共同转移，当且仅当两侧在每条指令和每个合法起点处的下一共同读数同分布。充分方向把 T113 应用于每个转移行，将概率限制到合法共同状态。必要方向将同一共同转移分别经左右投影再取共同读数，两条路径在每个联合状态上读数相同。状态域有限，指令类型与共同读数类型均可更一般，共同读数须可判等。若要运行模型，另需一个合法初态，或用 T113 核对指定初始边缘能否组成合法联合分布。[共同转移定理](../GCT/Branching/ControlledObservationCoupling.lean)

## 轨迹和多层边界

`trace_probability_eq_of_transition_projection` 证明每一步的完整状态边缘相同，使共同转移可以沿任意预定指令词重现每侧的轨迹律。每侧可用自己的读出映射，固定一条指令与读数组成的记录。逐层求和时，下一局部态决定后续记录的概率，因而每步只需用该局部态的边缘质量。此结论适用于从合法共同初态开始的有限记录。若动作由联合隐藏状态另行选择，需为控制策略给出条件。[概率轨迹定义](../GCT/Branching/ProbabilisticProjection.lean) · [公开历史控制](../GCT/Causality/ProbabilisticFeedback.lean)

布尔实例以 `(共同位, 私有位)` 与一个共同位分别作为左右状态。指令为假或真时，两边共同位为真的概率各为 `1/4` 或 `3/4`。左边还把指令写入私有位。从显式合法初态依次发出假、真指令，左边后继依次为 `(true,false)` 和 `(false,true)` 的概率是 `1/16`。左状态确定整个共同状态，因而这也是相应共同路径的概率。替换右边后继规律，使第一条假指令的真值概率变成 `3/4`，原初态仍然合法，该行的边缘冲突排除了共同转移。[受控正反例](../Examples/ControlledObservationCoupling.lean)

三组局部成对律分别要求公平二值变量满足 `X=Y`、`Y=Z`、`X≠Z`。每个单坐标重叠都给真假各 `1/2`，所有重叠边缘一致。若存在一个共同三元分布，三个约束都要以概率一成立，但任意三元组至少违反其中一项。逐状态核对后所有联合状态的质量只能为零，和归一化冲突。这个反例限定了两层拼合向多层推广的范围。[三层反例](../Examples/TripleObservationCoupling.lean)

## 隔离复验

独立对照使用三状态和二状态的不同载体。同一个共同转移对所有合法起点保留各侧完整状态轨迹。例中的一组合法状态没有任何正概率入边，仍可另行选作初态。分别从两层核对指定的两步记录，概率均为 `3/16`。修改仅在另一个起点用到的转移后，尽管两个局部模型在选定起点的每个单步指令上仍同分布，整个合法域已无法定义共同转移。还单独验证了合法域为空时存在量词的退化边界，故运行见证必须另外标明初态。

以下命令从首次加入本日志的提交提取源码和独立验收文件。Lean 固定为 `4.19.0`，Mathlib 锁定到 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。已有锁定依赖的云工作区可直接复验。依赖审计聚焦三个新增模块。

隔离检出核对九个固定依赖，从空构建目录编译 280 个项目模块。首轮依赖审计定位到初态示例的可执行编译产物，其中出现 Lean 编译器擦除证明用的 `lcProof`。初态定义本身没有逻辑公理依赖。将该定义设为 `noncomputable` 后，使用最终源码树 `c34adb4d2588d25219a62a39a3b34437fc524f20` 的文件在同一隔离检出重编该模块和聚合入口。最终 281 个 Lean 文件通过规范检查，三个新增模块的 60 项声明通过依赖审计，四项独立验收通过警告即错误的编译，并分别核对了传递依赖。最终版本的源码摘要在重编前后相同，源码和构建配置与交付提交一致。

### 重放命令

```bash
(
set -euo pipefail
export ELAN_HOME=/workspace/.gct-elan
export PATH="$ELAN_HOME/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH
repo=$(git rev-parse --show-toplevel)
log=ResearchLogs/2026-11-25-WP-U2-CONTROLLED-COUPLING.md
revision=$(git log --diff-filter=A -1 --format=%H -- "$log")
scratch=$(mktemp -d /tmp/gct-u2-clean.XXXXXXXX)
checkout="$scratch/source"
mkdir "$checkout"
git archive "$revision" | tar -xf - -C "$checkout"
test ! -e "$checkout/.lake"
mkdir "$checkout/.lake"
cp -a --reflink=auto "$repo/.lake/packages" "$checkout/.lake/packages"
cd "$checkout"
test ! -e .lake/build
lean --version
test "$(lean --githash)" = 6caaee842e9495688c1567e78c0e68dbb96942aa
python3 - "$scratch" "$log" <<'PY'
from pathlib import Path
import json
import re
import subprocess
import sys
from scripts.check_lean_policy import AUDIT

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
assert len(sources) == 280, len(sources)
(scratch / 'project-sources.txt').write_text(''.join(f'{path}\n' for path in sources))
modules = ('GCT.Branching.ControlledObservationCoupling', 'Examples.ControlledObservationCoupling',
           'Examples.TripleObservationCoupling')
imports = ['import Lean.Util.CollectAxioms', *[f'import {module}' for module in modules]]
focus = AUDIT.replace('(`GCT).isPrefixOf mod || (`Examples).isPrefixOf mod',
                       ' || '.join(f'mod == `{module}' for module in modules))
assert focus != AUDIT
(scratch / 'Audit.lean').write_text('\n'.join(imports) + '\n' + focus)
source = Path(sys.argv[2]).read_bytes()
acceptance, = re.findall(rb'^```lean\n(.*?)^```\n', source, re.M | re.S)
(scratch / 'Acceptance.lean').write_bytes(acceptance)
PY
xargs -r sha256sum < "$scratch/project-sources.txt" > "$scratch/project-before.sha256"
python3 scripts/check_lean_policy.py
lake --no-cache build > "$scratch/build.log" 2>&1 || { tail -n 35 "$scratch/build.log"; exit 1; }
tail -n 2 "$scratch/build.log"
lake env lean --root="$scratch" -DwarningAsError=true "$scratch/Audit.lean" > "$scratch/audit.log"
rg 'Checked foundations' "$scratch/audit.log"
python3 - "$scratch/project-sources.txt" <<'PY'
from pathlib import Path
import sys
expected = {path.removesuffix('.lean') for path in Path(sys.argv[1]).read_text().splitlines()}
root = Path('.lake/build/lib/lean')
actual = {str(path.relative_to(root).with_suffix('')) for path in root.rglob('*.olean')}
assert expected == actual, (sorted(expected - actual), sorted(actual - expected))
print(f'Regenerated {len(actual)} project modules.')
PY
lake env lean --stdin -DwarningAsError=true < "$scratch/Acceptance.lean"
sha256sum --check --quiet "$scratch/project-before.sha256"
)
```

### 独立验收输入

```lean
import GCT.Branching.ControlledObservationCoupling
import GCT.Causality.BinaryReturn
import GCT.Causality.ProbabilisticFeedback

namespace WP11Acceptance.U2

open GCT.Branching GCT.Causality GCT.Entropy

private noncomputable def leftRead (state : Fin 3) : Bool := state.val == 2
private noncomputable def rightRead : Bool → Bool := id

private noncomputable def leftState (reading : Bool) : Fin 3 := if reading then 2 else 0

private noncomputable def rightKernel (command start : Bool) : BinaryLaw :=
  binaryDistribution (if command = start then 1 / 4 else 3 / 4)
    (by split <;> norm_num) (by split <;> norm_num)

private noncomputable def leftKernel (command : Bool) (start : Fin 3) :
    Distribution (Finset.univ : Finset (Fin 3)) :=
  pushforwardDistribution (rightKernel command (leftRead start)) leftState Finset.univ
    (fun _ _ => Finset.mem_univ _)

private theorem reading_map_left_state : leftRead ∘ leftState = rightRead := by
  funext reading
  cases reading <;> rfl

private theorem left_reading_probability (command : Bool) (start : Fin 3) (reading : Bool) :
    readingProbability (leftKernel command start) leftRead reading =
      readingProbability (rightKernel command (leftRead start)) rightRead reading := by
  simp only [leftKernel, reading_probability_pushforward, reading_map_left_state]

private theorem left_middle_has_zero_mass (command : Bool) (start : Fin 3) : (leftKernel command start).mass 1 = 0 := by
  change readingProbability (rightKernel command (leftRead start)) leftState (1 : Fin 3) = 0
  norm_num [readingProbability, Finset.sum_filter, Fintype.sum_bool, leftState, Fin.ext_iff]

private theorem trace_step_id {S : Type} [Fintype S] [DecidableEq S]
    (kernel : Bool → S → Distribution (Finset.univ : Finset S)) (command : Bool)
    (start finish : S) (tail : List (Bool × S)) :
    traceProbability kernel id start ((command, finish) :: tail) =
      (kernel command start).mass finish * traceProbability kernel id finish tail := by
  simp only [traceProbability, Finset.sum_filter, id_eq]
  rw [Finset.sum_eq_single_of_mem finish (Finset.mem_univ finish)]
  · rw [if_pos rfl]
  · intro other _ different
    rw [if_neg different]

private theorem left_path :
    traceProbability leftKernel id (1 : Fin 3) [(true, 2), (false, 0)] = 3 / 16 := by
  rw [trace_step_id, trace_step_id, traceProbability]
  norm_num [leftKernel, rightKernel, leftRead, leftState, pushforwardDistribution, readingProbability,
    Finset.sum_filter, Fintype.sum_bool, binaryDistribution, Fin.ext_iff]

private theorem right_path : traceProbability rightKernel id false [(true, true), (false, false)] = 3 / 16 := by
  norm_num [traceProbability, rightKernel, readingProbability, Finset.sum_filter, Fintype.sum_bool, binaryDistribution]

private abbrev Pairing := CompatibleState leftRead rightRead
private abbrev JointKernel := Bool → Pairing → Distribution (Finset.univ : Finset Pairing)

private noncomputable def middle : Pairing := ⟨(1, false), rfl⟩

private def marginalRows (left : Bool → Fin 3 → Distribution (Finset.univ : Finset (Fin 3)))
    (joint : JointKernel) : Prop :=
  (∀ action start next, readingProbability (joint action start) (fun state => state.val.1) next =
    (left action start.val.1).mass next) ∧
  (∀ action start next, readingProbability (joint action start) (fun state => state.val.2) next =
    (rightKernel action start.val.2).mass next)

private theorem joint_exists : ∃ joint : JointKernel, marginalRows leftKernel joint := by
  apply (exists_controlled_observation_coupling_iff leftKernel rightKernel leftRead rightRead).mpr
  intro command start reading
  rw [left_reading_probability]
  rw [show leftRead start.val.1 = start.val.2 from start.property]

theorem admissible_middle_pair_and_projected_paths :
    ∃ joint : JointKernel,
      (∀ command start, (joint command start).mass middle = 0) ∧
      (∀ start (trace : List (Bool × Fin 3)),
        traceProbability joint (fun state => state.val.1) start trace =
          traceProbability leftKernel id start.val.1 trace) ∧
      ∀ start (trace : List (Bool × Bool)),
        traceProbability joint (fun state => state.val.2) start trace =
          traceProbability rightKernel id start.val.2 trace := by
  obtain ⟨joint, leftRows, rightRows⟩ := joint_exists
  refine ⟨joint, ?_, ?_, ?_⟩
  · intro command start
    have zeroRow : readingProbability (joint command start) (fun state => state.val.1) (1 : Fin 3) = 0 :=
      (leftRows command start 1).trans (left_middle_has_zero_mass command start.val.1)
    have bound : (joint command start).mass middle ≤
        readingProbability (joint command start) (fun state => state.val.1) (1 : Fin 3) := by
      unfold readingProbability
      apply Finset.single_le_sum
      · intro state _
        exact (joint command start).nonnegative state (Finset.mem_univ _)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    exact le_antisymm (bound.trans_eq zeroRow) ((joint command start).nonnegative middle (Finset.mem_univ _))
  · intro start trace
    exact trace_probability_eq_of_transition_projection joint leftKernel (fun state => state.val.1) leftRows id start trace
  · intro start trace
    exact trace_probability_eq_of_transition_projection joint rightKernel (fun state => state.val.2) rightRows id start trace

theorem two_step_projection_with_zero_incoming_start :
    ∃ joint : JointKernel,
      traceProbability joint (fun state => state.val.1) middle [(true, 2), (false, 0)] = 3 / 16 ∧
      traceProbability joint (fun state => state.val.2) middle [(true, true), (false, false)] = 3 / 16 := by
  obtain ⟨joint, _, left, right⟩ := admissible_middle_pair_and_projected_paths
  exact ⟨joint, (left middle _).trans left_path, (right middle _).trans right_path⟩

private noncomputable def badLeftKernel (command : Bool) (start : Fin 3) :
    Distribution (Finset.univ : Finset (Fin 3)) :=
  if start = 1 then pointDistribution 2 else leftKernel command start

theorem matching_at_one_start_does_not_make_a_global_kernel :
    (∀ command reading, readingProbability (badLeftKernel command 0) leftRead reading =
      readingProbability (rightKernel command false) rightRead reading) ∧
    ¬ (∃ joint : JointKernel, marginalRows badLeftKernel joint) := by
  constructor
  · intro command reading
    rw [badLeftKernel, if_neg (by decide : (0 : Fin 3) ≠ 1), left_reading_probability]
    rfl
  · intro existsJoint
    have equal := (exists_controlled_observation_coupling_iff badLeftKernel rightKernel leftRead rightRead).mp
      existsJoint false middle true
    change readingProbability (pointDistribution (2 : Fin 3)) leftRead true =
      readingProbability (rightKernel false false) rightRead true at equal
    rw [point_distribution_reading_probability] at equal
    norm_num [leftRead, rightRead, readingProbability, Finset.sum_filter, Fintype.sum_bool, rightKernel,
      binaryDistribution] at equal

private abbrev EmptyPairing := CompatibleState (fun _ : Fin 3 => false) (fun _ : Bool => true)

theorem empty_compatible_domain_has_vacuous_kernel :
    (∃ joint : Bool → EmptyPairing → Distribution (Finset.univ : Finset EmptyPairing),
      (∀ command start next, readingProbability (joint command start) (fun state => state.val.1) next =
        (leftKernel command start.val.1).mass next) ∧
      ∀ command start next, readingProbability (joint command start) (fun state => state.val.2) next =
        (rightKernel command start.val.2).mass next) ∧
    ¬ Nonempty EmptyPairing := by
  constructor
  · apply (exists_controlled_observation_coupling_iff leftKernel rightKernel
      (fun _ : Fin 3 => false) (fun _ : Bool => true)).mpr
    intro _ start _
    exact (Bool.false_ne_true start.property).elim
  · rintro ⟨start⟩
    exact Bool.false_ne_true start.property

end WP11Acceptance.U2
```
