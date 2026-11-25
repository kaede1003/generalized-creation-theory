# WP-I3 同一历史的内部钟、信息与合法分叉（GCT-T117）

从 `main` 的 `515a1efd4f88f30abb8f92365dbfbfc16abc8f6f` 接续。沿用 T116 的八状态模型和两个局部读出。状态写作 `(x,m,t)`，每步把旧记忆移到可见位，再将实际写入位置为新记忆，标签保持。初态为 `(false,false,true)`。随机模式用 `3/4` 的概率写入指令值，首次指令固定为真。钟、预测、反馈和分叉在这组合法历史中比较。[八状态生成模型](../Examples/IntegratedGeneration.lean) · [T116 复验](2026-11-25-WP-I2-INTEGRATED-GENERATION.md)

## 同一首步的四项检验

**内部钟。** 合法记录中的一步延伸使历史长度增加一。给定任意长度 `n` 的指令词，在随机模式下重现完整确定性路径的概率为 `(3/4)^n`。指令词 `[true,false,false]` 先写入真，再清空记忆，第三步回到初态。相应随机路径概率为 `27/64`。初态和第三步的完整状态相同，历史长度分别为 `0`、`3`，所以当前状态值无法唯一恢复所定义的历史钟。[内部钟和快照](../Examples/IntegratedHistory.lean)

**条件信息。** 第一个可见位固定为假，实际写入的记忆位以 `3/4` 的概率为真。下一个可见位就是这个记忆位。只给第一步可见位时有二值不确定性，给两位后下一可见位的条件分布为点质量。使用自然对数计量的条件熵从二值熵 `h(3/4)` 降为 `0`。[信息见证](../Examples/IntegratedInformation.lean) · [有限条件熵](../GCT/Entropy/Categorical.lean)

**反馈控制。** 决策者固定第一条真指令，第二步可按已经看到的历史选择指令。两类策略都用同一事件 `m₂=m₁` 评分。读取记忆的策略将第二条指令设为第一记忆位，在指定噪声下以 `3/4` 保留它。只读取可见历史时，首次记录只有一种可见结果。若在该记录上以概率 `q` 选择真，记忆保留概率为 `3/8+q/4`，至多 `5/8`，固定选真达到此界。[反馈对照](../Examples/IntegratedFeedback.lean) · [轨迹控制权重](../GCT/Causality/ProbabilisticFeedback.lean)

**快照分叉。** 首次真指令后，选实际记忆为真的合法快照，其到达概率为 `3/4`。从该快照开始的两个续支分别令第二条指令为真和假，并使用相同的最终指令。两边的第二步可见位都为真，到第三步时读真概率分别为 `3/4` 和 `1/4`。如果从两个首步结果中取记忆值相反的左右读出，就无法拼成一个合法快照。这里的分叉比较共享前缀后的两种续支。改变共享指令可以改变后续读数。[分支和不相容拼接](../Examples/IntegratedHistory.lean) · [原线独立条件](../docs/SNAPSHOT_BRANCHING.md)

## 隔离复验

独立验收检查首步写入反值的随机路径。该路径概率为 `1/4`，返回同一个完整状态，合法时钟仍从 `0` 推进到 `1`。还核对把首指令改为假时的二值熵对称性、投影掉记忆后两种历史给出同一个公共指令分布，以及固定假和公平抽样的粗读出策略分别取得 `3/8`、`1/2`。另验证合用左右当前读出能唯一确定完整合法态。[共同生成和标签遮蔽验收](2026-11-25-WP-I2-INTEGRATED-GENERATION.md)

以下命令从首次加入本日志的提交提取源码和验收输入。Lean 固定为 `4.19.0`，Mathlib 锁定到 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。已有锁定依赖的云工作区可直接重放。依赖审计聚焦三个新增模块。

从源码树 `5e891d03037885da1cfe2460f09c180340685910` 建立隔离检出，核对九个固定依赖版本及受跟踪源码。288 个 Lean 文件通过规范检查，287 个项目模块从空构建目录重编译。三个新增模块的 81 项声明通过依赖审计。五项验收在同一隔离树通过警告即错误的编译，并分别核对了传递依赖。复验前后源码摘要一致，交付提交的 Lean 文件和构建配置与隔离树一致。

### 重放命令

```bash
(
set -euo pipefail
export ELAN_HOME=/workspace/.gct-elan
export PATH="$ELAN_HOME/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH
repo=$(git rev-parse --show-toplevel)
log=ResearchLogs/2026-11-25-WP-I3-INTEGRATED-HISTORY.md
revision=$(git log --diff-filter=A -1 --format=%H -- "$log")
scratch=$(mktemp -d /tmp/gct-i3-clean.XXXXXXXX)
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
assert len(sources) == 287, len(sources)
(scratch / 'project-sources.txt').write_text(''.join(f'{path}\n' for path in sources))
modules = ('Examples.IntegratedHistory', 'Examples.IntegratedInformation',
           'Examples.IntegratedFeedback')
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

### 验收输入

```lean
import Examples.IntegratedHistory
import Examples.IntegratedFeedback
import Examples.IntegratedInformation

namespace WP11Acceptance.I3

open GCT.Branching GCT.Causality GCT.Entropy
open scoped BigOperators
open GCT.Examples.Integrated (model)
open GCT.Examples.IntegratedGeneration
open GCT.Examples.IntegratedGenerationBoundary (initial)

private theorem one_step_return_probability :
    traceProbability stochasticTransition id initial [(true, initial)] = 1 / 4 := by
  rw [trace_probability_singleton, stochasticTransition, generationTransition, reading_probability_pushforward]
  have stays : model.act false initial = initial := rfl
  have changes : model.act true initial ≠ initial := by
    intro same
    have impossible : true = false := congrArg (fun state : model.State => state.val.2.1) same
    cases impossible
  rw [readingProbability, Finset.sum_filter, Fintype.sum_bool]
  simp only [Function.comp_apply, id_eq, if_neg changes, if_pos stays, zero_add]
  change (1 : ℝ) - 3 / 4 = 1 / 4
  norm_num

private noncomputable def memory (state : model.State) : Bool := state.val.2.1

private theorem false_first_memory_mass (bit : Bool) :
    readingProbability (stochasticTransition false initial) memory bit = (noisyCommand false).mass bit := by
  rw [stochasticTransition, generationTransition, reading_probability_pushforward]
  change readingProbability (noisyCommand false) id bit = (noisyCommand false).mass bit
  simp [readingProbability, Finset.sum_filter]

private theorem noisy_command_entropy_symmetric :
    categoricalEntropy (noisyCommand false) = categoricalEntropy (noisyCommand true) := by
  rw [categoricalEntropy, categoricalEntropy, Fintype.sum_bool, Fintype.sum_bool]
  change Real.negMulLog (1 / 4) + Real.negMulLog (1 - 1 / 4) =
    Real.negMulLog (3 / 4) + Real.negMulLog (1 - 3 / 4)
  rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num, add_comm]

open GCT.Examples.IntegratedHistory
  (LegalHistory initialHistory historyState historyTick history_tick_strict_extension)

private noncomputable def returnAtOne : LegalHistory :=
  ⟨[(true, initial)], by rw [one_step_return_probability]; norm_num⟩

theorem legal_noisy_occurrence_repeats_full_state_at_tick_one :
    historyState initialHistory = historyState returnAtOne ∧
    historyTick initialHistory = 0 ∧ historyTick returnAtOne = 1 ∧
    historyTick initialHistory < historyTick returnAtOne := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact history_tick_strict_extension initialHistory returnAtOne (true, initial) rfl

open GCT.Examples.IntegratedInformation
  (next_visible_law visibleOnlyEntropy visible_only_entropy_eq_binary_entropy)

theorem reversed_first_command_keeps_visible_entropy (secondCommand : Bool) :
    pushforwardDistribution (stochasticTransition false initial) model.observe Finset.univ
        (fun _ _ => Finset.mem_univ _) = pointDistribution false ∧
    categoricalEntropy (mixture (stochasticTransition false initial)
        (fun state => pushforwardDistribution (stochasticTransition secondCommand state)
          model.observe Finset.univ (fun _ _ => Finset.mem_univ _))) = visibleOnlyEntropy := by
  refine ⟨next_visible_law false initial, ?_⟩
  have law :
      mixture (stochasticTransition false initial) (fun state => pushforwardDistribution
        (stochasticTransition secondCommand state) model.observe Finset.univ (fun _ _ => Finset.mem_univ _)) =
        noisyCommand false := by
    apply distribution_eq_of_mass
    funext bit
    calc
      _ = ∑ state, (stochasticTransition false initial).mass state * (pointDistribution (memory state)).mass bit := by
        simp only [mixture, next_visible_law, memory]
      _ = readingProbability (stochasticTransition false initial) memory bit := by
        rw [readingProbability, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro state _
        by_cases same : memory state = bit
        · rw [if_pos same, same, point_distribution_mass_self, mul_one]
        · rw [if_neg same, point_distribution_mass_of_ne _ _ (Ne.symm same), mul_zero]
      _ = _ := false_first_memory_mass bit
  rw [law, noisy_command_entropy_symmetric, visible_only_entropy_eq_binary_entropy, categoricalEntropy,
    Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rfl

open GCT.Examples.IntegratedFeedback
  (VisibleHistory coarsePolicyOnLeft retentionProbability coarse_policy_retention_probability memoryPolicy)

theorem visible_policy_erases_memory_but_rich_policy_sees_it (policy : VisibleHistory → BinaryLaw) :
    coarsePolicyOnLeft policy [(true, (false, false))] =
      coarsePolicyOnLeft policy [(true, (false, true))] ∧
    memoryPolicy [(true, (false, false))] ≠ memoryPolicy [(true, (false, true))] := by
  refine ⟨rfl, ?_⟩
  intro equal
  have same := congrArg (fun law : BinaryLaw => law.mass true) equal
  change (pointDistribution false).mass true = (pointDistribution true).mass true at same
  norm_num [point_distribution_mass_of_ne false true (by decide)] at same

theorem coarse_policies_opposite_or_fair_score :
    retentionProbability (coarsePolicyOnLeft (fun _ => pointDistribution false)) = 3 / 8 ∧
    retentionProbability (coarsePolicyOnLeft (fun _ => binaryDistribution (1 / 2)
      (by norm_num) (by norm_num))) = 1 / 2 := by
  rw [coarse_policy_retention_probability, coarse_policy_retention_probability]
  norm_num [point_distribution_mass_of_ne false true (by decide), binaryDistribution]

theorem both_views_recover_the_legal_state :
    Function.Injective (fun state : model.State => (leftView state, rightView state)) := by
  intro first second agree
  apply Subtype.ext
  exact Prod.ext
    (congrArg (fun views : (Bool × Bool) × (Bool × Bool) => views.1.1) agree)
    (Prod.ext (congrArg (fun views : (Bool × Bool) × (Bool × Bool) => views.1.2) agree)
      (congrArg (fun views : (Bool × Bool) × (Bool × Bool) => views.2.2) agree))

end WP11Acceptance.I3
```
