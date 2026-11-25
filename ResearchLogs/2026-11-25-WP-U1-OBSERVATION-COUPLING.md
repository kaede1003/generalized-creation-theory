# WP-U1 有限层级的共同源态分布（GCT-T113）

从 `main` 的 `e21410ed9f34457e96bdbc7e89000a373d3e85a8` 接续。在章程十个基础模块上列明数学首版的验收问题。T110 检验一个给定源态模型中多项读数的联合可达性，本包从分别给定的有限概率分布反向检验共同源态是否存在。[核心问题与验收范围](../docs/MATHEMATICAL_CORE.md) · [总研究路线](../ROADMAP.md) · [多尺度快照](2026-11-25-WP-S2-DATED-SNAPSHOT.md)

## 相容判据

两个有限状态域 `A`、`B` 上各有一个归一化分布 `μ`、`ν`。指定共同读数映射 `p : A → O` 和 `q : B → O`。一个合法共同分布以 `μ` 和 `ν` 为边缘，并给所有 `p(a)≠q(b)` 的状态对零概率。

`exists_observation_coupling_iff_reading_probabilities_agree` 证明，合法共同分布存在，恰当两层对每个共同读数赋予相同的概率。此处共同读数类型只需可判等，有限性来自两个源状态域。共同读数类型有限时，`exists_observation_coupling_iff_pushforward_eq` 等价地比较两边完整的推前分布。[Lean 定理](../GCT/Branching/ObservationCoupling.lean)

必要性来自沿联合分布的两个投影求和。读数不匹配的联合状态质量为零，两边因此给共同读数相同概率。充分性使用共同读数 `o` 的质量 `m(o)`。当 `p(a)=q(b)=o` 且 `m(o)>0` 时，联合质量取 `μ(a)ν(b)/m(o)`。不匹配处和零概率纤维中质量为零。零质量纤维内每个边缘状态质量均为零，因为它是非负项，且至多等于纤维总质量。逐个求和得到两个指定边缘，左边缘求和即可得归一化。证明复用 `Distribution`、`readingProbability` 与 `pushforwardDistribution`。[概率读出接口](../GCT/Branching/ObservationLaw.lean)

## 正例和边界

| 对照 | 验证结果 |
| --- | --- |
| 共享一位及各层的私有位 | 每层对自己的两个位赋均匀概率，共同位总匹配。将两个私有位设为相同或独立采样，两种联合律的层级边缘都相同。私有位相等的事件概率分别为 `1` 和 `1/2`。 |
| 同支持而共同读数质量冲突 | 两个布尔分布对真假均赋正概率，真值概率分别为 `1/4` 和 `3/4`。两侧取恒等读出，因共同读数分布不一致而不存在合法联合分布。 |
| 非空的零质量纤维 | 两边都是集中在假的分布，真值纤维各有一个状态但总质量为零。共同分布照常存在。 |

联合分布存在性和唯一性各自需要条件。共同读数分布相同保证可实现，正例中的私有位相关性仍不能由边缘恢复。WP-U2 将相容判据应用于给定局部转移行，检查共同指令下的动态闭合和边缘轨迹。此处的对象是指定有限模型中的概率律，现实解释需要与可测量的状态和控制相接。[Lean 正反例](../Examples/ObservationCoupling.lean) · [概率轨迹接口](../GCT/Branching/ProbabilisticProjection.lean)

## 隔离复验

独立复验使用四状态和五状态的不同边缘载体。两层都给读数 `0`、`1`、`2` 质量 `1/2`、`1/2`、`0` 时存在合法联合分布。零质量标签 `2` 在两层均有状态，左侧对应联合行的质量均为零。将右侧质量改为 `1/4`、`3/4`、`0` 后，两侧正概率读数集合仍相等，但联合分布不存在。另以自然数类型作为共同读数，检验逐读数判据可用于无限标签类型。

在已有锁定 Lean 和依赖检出的云工作区，以下命令从首次加入本日志的提交提取源码并复验。Lean 版本为 `4.19.0`，Mathlib 锁定到 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。依赖白名单审计聚焦新增的两个模块，原有模块及锁文件的证明源码沿用已验收版本。

从源码树 `4316ea025bc8b4e1b27d94d069a75ab73aa41119` 生成临时检出。九个锁定依赖的版本和受跟踪源码通过核对。278 个 Lean 文件通过规范检查，277 个项目模块从空构建目录重编译。两个新增模块的 39 项声明通过专项依赖审计。四项独立验收在同一隔离树中通过警告即错误的编译，其传递逻辑依赖均在白名单内。复验前后源码摘要相同，交付提交的 Lean 文件和构建配置与复验树一致。[上一包隔离复验](2026-11-25-WP-S4-HIERARCHICAL-FEEDBACK.md)

### 重放命令

```bash
(
set -euo pipefail
export ELAN_HOME=/workspace/.gct-elan
export PATH="$ELAN_HOME/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH
repo=$(git rev-parse --show-toplevel)
log=ResearchLogs/2026-11-25-WP-U1-OBSERVATION-COUPLING.md
revision=$(git log --diff-filter=A -1 --format=%H -- "$log")
scratch=$(mktemp -d /tmp/gct-u1-clean.XXXXXXXX)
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
assert len(sources) == 277, len(sources)
(scratch / 'project-sources.txt').write_text(''.join(f'{path}\n' for path in sources))
modules = ('GCT.Branching.ObservationCoupling', 'Examples.ObservationCoupling')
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
import GCT.Branching.ObservationCoupling

namespace WP11Acceptance.U1

open GCT.Branching GCT.Entropy
open scoped BigOperators

private noncomputable def left : Distribution (Finset.univ : Finset (Fin 4)) where
  mass state := if state.val = 0 then 1 / 8 else if state.val = 1 then 3 / 8 else if state.val = 2 then 1 / 2 else 0
  nonnegative _ _ := by split_ifs <;> norm_num
  normalized := by norm_num [Fin.sum_univ_succ]

private noncomputable def rightLaw (groupMass : ℝ) (nonnegative : 0 ≤ groupMass) (bounded : groupMass ≤ 1) :
    Distribution (Finset.univ : Finset (Fin 5)) where
  mass state := if state.val < 2 then groupMass / 2 else if state.val = 2 then 1 - groupMass else 0
  nonnegative _ _ := by
    split_ifs
    · positivity
    · exact sub_nonneg.mpr bounded
    · exact le_rfl
  normalized := by
    norm_num [Fin.sum_univ_succ]
    ring

private noncomputable def read {size : ℕ} (state : Fin size) : Fin 3 :=
  if state.val < 2 then 0 else if state.val = 2 then 1 else 2

private noncomputable def matched : Distribution (Finset.univ : Finset (Fin 5)) :=
  rightLaw (1 / 2) (by norm_num) (by norm_num)

private noncomputable def mismatch : Distribution (Finset.univ : Finset (Fin 5)) :=
  rightLaw (1 / 4) (by norm_num) (by norm_num)

private theorem left_group (reading : Fin 3) :
    readingProbability left read reading = if reading.val < 2 then 1 / 2 else 0 := by
  unfold readingProbability
  fin_cases reading
  · change (∑ state ∈ Finset.univ with read state = 0, left.mass state) = 1 / 2
    rw [show (Finset.univ.filter (fun state : Fin 4 => read state = 0)) = {0, 1} by decide]
    rw [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1} : Finset (Fin 4))), Finset.sum_singleton]
    change (1 / 8 : ℝ) + 3 / 8 = 1 / 2
    norm_num
  · change (∑ state ∈ Finset.univ with read state = 1, left.mass state) = 1 / 2
    rw [show (Finset.univ.filter (fun state : Fin 4 => read state = 1)) = {2} by decide, Finset.sum_singleton]
    rfl
  · change (∑ state ∈ Finset.univ with read state = 2, left.mass state) = 0
    rw [show (Finset.univ.filter (fun state : Fin 4 => read state = 2)) = {3} by decide, Finset.sum_singleton]
    rfl

private theorem right_group (groupMass : ℝ) (nonnegative : 0 ≤ groupMass) (bounded : groupMass ≤ 1)
    (reading : Fin 3) :
    readingProbability (rightLaw groupMass nonnegative bounded) read reading =
      if reading.val = 0 then groupMass else if reading.val = 1 then 1 - groupMass else 0 := by
  unfold readingProbability
  fin_cases reading
  · change (∑ state ∈ Finset.univ with read state = 0, (rightLaw groupMass nonnegative bounded).mass state) = groupMass
    rw [show (Finset.univ.filter (fun state : Fin 5 => read state = 0)) = {0, 1} by decide]
    rw [Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1} : Finset (Fin 5))), Finset.sum_singleton]
    change groupMass / 2 + groupMass / 2 = groupMass
    ring
  · change (∑ state ∈ Finset.univ with read state = 1, (rightLaw groupMass nonnegative bounded).mass state) = 1 - groupMass
    rw [show (Finset.univ.filter (fun state : Fin 5 => read state = 1)) = {2} by decide, Finset.sum_singleton]
    rfl
  · change (∑ state ∈ Finset.univ with read state = 2, (rightLaw groupMass nonnegative bounded).mass state) = 0
    rw [show (Finset.univ.filter (fun state : Fin 5 => read state = 2)) = {3, 4} by decide]
    rw [Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))), Finset.sum_singleton]
    change (0 : ℝ) + 0 = 0
    exact add_zero _

theorem unequal_carriers_have_compatible_coupling :
    ∃ joint : Distribution (Finset.univ : Finset (Fin 4 × Fin 5)),
      (∀ a, readingProbability joint Prod.fst a = left.mass a) ∧
      (∀ b, readingProbability joint Prod.snd b = matched.mass b) ∧
      (∀ a b, read a ≠ read b → joint.mass (a, b) = 0) := by
  apply (exists_observation_coupling_iff_pushforward_eq left matched read read).mpr
  apply distribution_eq_of_mass
  funext reading
  change readingProbability left read reading = readingProbability matched read reading
  rw [left_group]
  unfold matched
  rw [right_group]
  fin_cases reading <;> norm_num

theorem realized_zero_fiber_has_no_joint_mass
    (joint : Distribution (Finset.univ : Finset (Fin 4 × Fin 5)))
    (leftMarginal : ∀ a, readingProbability joint Prod.fst a = left.mass a) :
    read (3 : Fin 4) = (2 : Fin 3) ∧ read (4 : Fin 5) = (2 : Fin 3) ∧
    readingProbability left read 2 = 0 ∧ readingProbability matched read 2 = 0 ∧
    ∀ b : Fin 5, joint.mass (3, b) = 0 := by
  refine ⟨rfl, rfl, by rw [left_group]; rfl, by unfold matched; rw [right_group]; rfl, ?_⟩
  intro b
  have zeroRow : readingProbability joint Prod.fst (3 : Fin 4) = 0 := leftMarginal 3
  have term : joint.mass (3, b) ≤ readingProbability joint Prod.fst 3 := by
    unfold readingProbability
    apply Finset.single_le_sum
    · intro pair _
      exact joint.nonnegative pair (Finset.mem_univ _)
    · simp
  exact le_antisymm (term.trans_eq zeroRow) (joint.nonnegative _ (Finset.mem_univ _))

theorem same_positive_readouts_can_fail_coupling :
    (∀ reading : Fin 3, 0 < readingProbability left read reading ↔
      0 < readingProbability mismatch read reading) ∧
    ¬ (∃ joint : Distribution (Finset.univ : Finset (Fin 4 × Fin 5)),
      (∀ a, readingProbability joint Prod.fst a = left.mass a) ∧
      (∀ b, readingProbability joint Prod.snd b = mismatch.mass b) ∧
      (∀ a b, read a ≠ read b → joint.mass (a, b) = 0)) := by
  constructor
  · intro reading
    rw [left_group]
    unfold mismatch
    rw [right_group]
    fin_cases reading <;> norm_num
  · intro coupling
    have group := (exists_observation_coupling_iff_reading_probabilities_agree left mismatch read read).mp coupling 0
    rw [left_group] at group
    unfold mismatch at group
    rw [right_group] at group
    norm_num at group

theorem infinite_overlap_type_needs_no_finite_instance :
    ∃ joint : Distribution (Finset.univ : Finset (Fin 4 × Fin 5)),
      (∀ a, readingProbability joint Prod.fst a = left.mass a) ∧
      (∀ b, readingProbability joint Prod.snd b = matched.mass b) ∧
      (∀ a b, (read a).val ≠ (read b).val → joint.mass (a, b) = 0) := by
  apply (exists_observation_coupling_iff_reading_probabilities_agree
    left matched (fun a => (read a).val) (fun b => (read b).val)).mpr
  intro reading
  have aligned := (exists_observation_coupling_iff_pushforward_eq left matched read read).mp
    unequal_carriers_have_compatible_coupling
  have projected := congrArg (fun law => readingProbability law Fin.val reading) aligned
  simpa only [reading_probability_pushforward, Function.comp_apply] using projected

end WP11Acceptance.U1
```
