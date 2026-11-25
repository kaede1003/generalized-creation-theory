# WP-I2 同一合法域上的两种生成过程（GCT-T116）

从 `main` 的 `12a45858e7683e80dcbcc12bc00bf9d6b13ee300` 接续。本包把 T114 的受控轨迹投影和 T115 的确定性点质量转移接到原有的八状态模型。一个状态由可见位 `x`、记忆位 `m` 和标签 `t` 组成。左层观察 `(x,m)`，右层观察 `(m,t)`，两层共享 `m`。[原八状态模型](../Examples/Integrated.lean) · [共同转移](2026-11-25-WP-U2-CONTROLLED-COUPLING.md) · [确定性轨迹](2026-11-25-WP-I1-DETERMINISTIC-TRACE.md)

## 同一生成规则下的两种模式

定义一个给定指令时产生实际写入位的二值分布。对每次转移，按该分布选位 `b`，然后沿原动作把 `(x,m,t)` 更新为 `(m,b,t)`。确定模式给指令值质量 `1`，随机模式给指令值质量 `3/4`、反值质量 `1/4`。两种模式使用同一个合法域和同一个状态更新函数。[共同生成模型](../Examples/IntegratedGeneration.lean)

左层可只用自己的状态把 `(x,m)` 更新成 `(m,b)`，右层可只用自己的状态把 `(m,t)` 更新成 `(b,t)`。双方使用同一个写入位分布。把联合转移行分别投影到两层，逐项得到相应的局部转移行。T114 因此给出固定指令下任意有限记录的逐层轨迹概率。生成实例中的共享记忆把两层约束到同一合法状态，使共同建模产生可核对的限制。[精确轨迹投影](../GCT/Branching/ControlledObservationCoupling.lean)

## 精确对照和失败边界

| 对照 | 验证结果 |
| --- | --- |
| 同一初态与指令词 | 从 `(false,false,true)` 依次发出 `true`、`false` 指令，左层记录 `(false,true)`、`(true,false)` 的确定模式概率为 `1`。随机模式两次正确写入各重 `3/4`，联合投影及局部模型对该记录都给出 `9/16`。 |
| 标签守恒 | `t` 在确定更新中保持。随机更新的每个正概率后继也保持它，因此其 `0`、`1` 数值化在任意有限指令词后保持期望。 |
| 静态相容性 | 任意左右读数存在共同状态，当且仅当它们的记忆位一致。左层请求 `(false,true)`、右层请求 `(false,true)` 时，两项分别可达，但它们对 `m` 的要求相反，因此无法联合实现。 |
| 动态相容性 | 在初态和真指令下，只把右层写入规律改为假指令的规律。左层与右层对下一个共同记忆位为真分别赋予 `3/4` 与 `1/4`。T114 排除保持双方局部边缘的共同转移。 |

发生冲突的层级记录各自仍合法，共同模型据此排除了一种逐层看来允许的结果。`t` 是这个有限模型中的不变量。它的数值化提供了守恒谓词和有限随机期望的具体见证。[动态和静态反例](../Examples/IntegratedGenerationBoundary.lean) · [原标签守恒](../Examples/Integrated.lean) · [正概率后继至期望守恒](../GCT/Energy/ExpectedInvariant.lean)

## 隔离复验

独立验收改用初态 `(true,true,false)` 和指令词 `[false,true,false]`。两个完整的局部记录在确定模式中概率为 `1`，在随机模式中概率均为 `27/64`，与共同模型投影一致。只读取可见位时，记录为 `[true,false,true]`，概率为 `9/16`。这条记录只约束前两次写入，末次写入尚未到达可见位。另比较两个仅标签不同的起点。任意给定指令至写入分布映射下，两者全部左层轨迹概率相同。在随机模式下读取右层，存在一条记录的概率分别为 `3/4` 和 `0`。

以下命令从首次加入本日志的提交提取源码和独立验收输入。Lean 固定为 `4.19.0`，Mathlib 固定到 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。已有锁定依赖的云工作区可直接复验。依赖审计聚焦两个新增模块。

从源码树 `82aac4614f3a111e6a47fa308f66fca8192c519b` 建立隔离检出，核对九个固定依赖版本及受跟踪源码。285 个 Lean 文件通过规范检查，284 个项目模块从空构建目录重编译。两个新增模块的 64 项声明通过依赖审计。四项独立验收在同一隔离树通过警告即错误的编译及逐项传递依赖核对。源码摘要在复验前后相同，交付提交的 Lean 文件和构建配置与隔离树一致。

### 重放命令

```bash
(
set -euo pipefail
export ELAN_HOME=/workspace/.gct-elan
export PATH="$ELAN_HOME/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH
repo=$(git rev-parse --show-toplevel)
log=ResearchLogs/2026-11-25-WP-I2-INTEGRATED-GENERATION.md
revision=$(git log --diff-filter=A -1 --format=%H -- "$log")
scratch=$(mktemp -d /tmp/gct-i2-clean.XXXXXXXX)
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
assert len(sources) == 284, len(sources)
(scratch / 'project-sources.txt').write_text(''.join(f'{path}\n' for path in sources))
modules = ('Examples.IntegratedGeneration', 'Examples.IntegratedGenerationBoundary')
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
import Examples.IntegratedGeneration

namespace WP11Acceptance.I2

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.Integrated (model)
open GCT.Examples.IntegratedGeneration

private noncomputable def untagged : model.State := ⟨(true, true, false), True.intro⟩
private noncomputable def tagged : model.State := ⟨(true, true, true), True.intro⟩

private noncomputable def leftTrail : List (Bool × (Bool × Bool)) :=
  [(false, (true, false)), (true, (false, true)), (false, (true, false))]

private noncomputable def rightTrail : List (Bool × (Bool × Bool)) :=
  [(false, (false, false)), (true, (true, false)), (false, (false, false))]

private theorem trace_step_id (kernel : Bool → (Bool × Bool) → Distribution (Finset.univ : Finset (Bool × Bool)))
    (command : Bool) (start finish : Bool × Bool) (tail : List (Bool × (Bool × Bool))) :
    traceProbability kernel id start ((command, finish) :: tail) =
      (kernel command start).mass finish * traceProbability kernel id finish tail := by
  simp only [traceProbability, Finset.sum_filter, id_eq]
  rw [Finset.sum_eq_single_of_mem finish (Finset.mem_univ finish)]
  · rw [if_pos rfl]
  · intro other _ different
    rw [if_neg different]

private theorem deterministic_left_value :
    traceProbability (leftTransition pointDistribution) id (leftView untagged) leftTrail = 1 := by
  rw [leftTrail, trace_step_id, trace_step_id, trace_step_id, traceProbability]
  norm_num [leftTransition, pushforwardDistribution, readingProbability, Finset.sum_filter,
    Fintype.sum_bool, leftView, untagged]

private theorem deterministic_right_value :
    traceProbability (rightTransition pointDistribution) id (rightView untagged) rightTrail = 1 := by
  rw [rightTrail, trace_step_id, trace_step_id, trace_step_id, traceProbability]
  norm_num [rightTransition, pushforwardDistribution, readingProbability, Finset.sum_filter,
    Fintype.sum_bool, rightView, untagged]

private theorem stochastic_left_value :
    traceProbability (leftTransition noisyCommand) id (leftView untagged) leftTrail = 27 / 64 := by
  rw [leftTrail, trace_step_id, trace_step_id, trace_step_id, traceProbability]
  norm_num [leftTransition, pushforwardDistribution, readingProbability, Finset.sum_filter,
    Fintype.sum_bool, leftView, untagged, noisyCommand, binaryDistribution]

private theorem stochastic_right_value :
    traceProbability (rightTransition noisyCommand) id (rightView untagged) rightTrail = 27 / 64 := by
  rw [rightTrail, trace_step_id, trace_step_id, trace_step_id, traceProbability]
  norm_num [rightTransition, pushforwardDistribution, readingProbability, Finset.sum_filter,
    Fintype.sum_bool, rightView, untagged, noisyCommand, binaryDistribution]

theorem both_projections_on_varying_three_commands :
    traceProbability (deterministicTransition model) leftView untagged leftTrail = 1 ∧
    traceProbability (deterministicTransition model) rightView untagged rightTrail = 1 ∧
    traceProbability stochasticTransition leftView untagged leftTrail = 27 / 64 ∧
    traceProbability stochasticTransition rightView untagged rightTrail = 27 / 64 := by
  have detLeft := trace_probability_left_projection pointDistribution id untagged leftTrail
  have detRight := trace_probability_right_projection pointDistribution id untagged rightTrail
  rw [generation_transition_point_eq_deterministic] at detLeft detRight
  exact ⟨detLeft.trans deterministic_left_value, detRight.trans deterministic_right_value,
    (trace_probability_left_projection noisyCommand id untagged leftTrail).trans stochastic_left_value,
    (trace_probability_right_projection noisyCommand id untagged rightTrail).trans stochastic_right_value⟩

theorem all_left_trails_hide_the_tag (actuator : Bool → BinaryLaw) (trace : List (Bool × (Bool × Bool))) :
    traceProbability (generationTransition actuator) leftView untagged trace =
      traceProbability (generationTransition actuator) leftView tagged trace :=
  (trace_probability_left_projection actuator id untagged trace).trans
    (trace_probability_left_projection actuator id tagged trace).symm

theorem right_trail_tests_the_hidden_tag :
    traceProbability stochasticTransition rightView untagged [(false, (false, false))] = 3 / 4 ∧
    traceProbability stochasticTransition rightView tagged [(false, (false, false))] = 0 := by
  constructor
  · refine (trace_probability_right_projection noisyCommand id untagged _).trans ?_
    rw [trace_step_id, traceProbability]
    norm_num [rightTransition, pushforwardDistribution, readingProbability, Finset.sum_filter,
      Fintype.sum_bool, rightView, untagged, noisyCommand, binaryDistribution]
  · refine (trace_probability_right_projection noisyCommand id tagged _).trans ?_
    rw [trace_step_id, traceProbability]
    norm_num [rightTransition, pushforwardDistribution, readingProbability, Finset.sum_filter,
      Fintype.sum_bool, rightView, tagged, noisyCommand, binaryDistribution]

theorem visible_probability_leaves_last_memory_unfixed :
    traceProbability stochasticTransition (Prod.fst ∘ leftView) untagged
      [(false, true), (true, false), (false, true)] = 9 / 16 := by
  refine (trace_probability_left_projection noisyCommand Prod.fst untagged _).trans ?_
  norm_num [traceProbability, leftTransition, pushforwardDistribution, readingProbability, Finset.sum_filter,
    Fintype.sum_bool, Fintype.sum_prod_type, leftView, untagged, noisyCommand, binaryDistribution]

end WP11Acceptance.I2
```
