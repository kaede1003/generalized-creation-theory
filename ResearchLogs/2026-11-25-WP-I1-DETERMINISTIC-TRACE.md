# WP-I1 共用确定性与概率轨迹接口（GCT-T115）

从 `main` 的 `07f5a78539c55ad1e68a511bf9d502bf4e9bde82` 接续。T114 处理随机共同转移及边缘轨迹。本包把已经定义的确定性生成模型接入同一个轨迹概率接口，以便后续用共同的合法域、观测和约束比较确定性及随机演化。[共同转移](2026-11-25-WP-U2-CONTROLLED-COUPLING.md) · [数学首版验收范围](../docs/MATHEMATICAL_CORE.md)

## 对应定理

给定 `SourceModel` 的有限合法状态域、合法初态 `s`、读出映射 `observe` 和有限指令词。`deterministicTrace` 依次执行动作，用每步完成后的状态记录 `(指令, 读数)`。它的指令投影就是给定的指令词。`deterministicTransition` 将每步后继设为一个点质量分布，概率全部落在同一确定后继上。[合法态和动作](../GCT/SourceState/Basic.lean) · [点质量分布](../GCT/Causality/ProbabilisticFeedback.lean)

`trace_probability_deterministic_transition` 证明，对给定轨迹先取出其指令词，从 `s` 生成确定记录。原轨迹概率严格等于两条记录相等的指示值，匹配时为 `1`，不匹配为 `0`。逐步证明只需核对确定后继的读数。读数匹配时，点质量求和保留这一个后继的后续轨迹概率。读数不匹配时，所有可求和的后继质量都为零。空轨迹的概率为 `1`。定义与命题适用于任意指令类型及可判等读数，有限性用在合法状态上的归一化核。[确定性轨迹定理](../GCT/Branching/DeterministicTrace.lean) · [概率轨迹定义](../GCT/Branching/ProbabilisticProjection.lean)

## 正例和边界

| 对照 | 验证结果 |
| --- | --- |
| 合法态上的两次翻转 | 两次发出真指令，记录读数先真后假。保持相同指令和末项，把记录首个读数改成假，概率由 `1` 变为 `0`。 |
| 可见的随机更新 | 一次公平随机位读作真的概率为 `1/2`。在同一固定指令下，两轮依次读真、假的概率为 `1/4`。 |
| 相同初始读数和相同完整终态 | 独立三状态对照从两个同读数起点出发，两步后汇合。两次运行的首个读数分别为 `8`、`5`。请求同一条首读数为 `8` 的记录时，概率分别为 `1`、`0`。 |
| 随机选择指令 | 同一确定转移对匹配的指定单步记录给出概率 `1`。把指令的选择也纳入记录，并在两指令间公平抽样时，该记录的概率为 `1/2`。 |

前三项分别检验完整记录、可见转移随机性及终点观测的局限。最后一项使用公开历史控制的权重定理，区分给定指令与抽取指令两种比较。后续 WP-I2 复用八状态共享记忆模型，在同一个合法域上同时比较两种生成过程和各层投影。[Lean 正反例](../Examples/DeterministicTrace.lean) · [反馈轨迹权重](../GCT/Causality/ProbabilisticFeedback.lean) · [八状态模型](../Examples/Integrated.lean)

## 隔离复验

独立输入取原始状态 `Fin 4`，只允许前三个状态，观测类型为自然数。除汇合及随机性的对照外，还验证了第四个原始状态无法进入合法域以及空轨迹的质量。六项验收用同一固定 Lean 版本编译，逐项检查传递依赖。以下命令从首次加入本日志的提交提取源码与独立验收输入。Lean `4.19.0` 和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` 由工作区已有的锁定环境供给。依赖审计聚焦两项新增模块。

从源码树 `1a6dfbcb00b01019a66b464d92e6b32190a2eab6` 建立临时检出，核对九个固定依赖版本及受跟踪源码。283 个 Lean 文件通过规范检查，282 个项目模块从空构建目录重编译。两个新增模块的 35 项声明通过依赖审计。六项独立验收在同一隔离树通过警告即错误的编译及逐项传递依赖核对。复验前后源码摘要一致，交付提交与隔离树的 Lean 文件及构建配置一致。

### 重放命令

```bash
(
set -euo pipefail
export ELAN_HOME=/workspace/.gct-elan
export PATH="$ELAN_HOME/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH
repo=$(git rev-parse --show-toplevel)
log=ResearchLogs/2026-11-25-WP-I1-DETERMINISTIC-TRACE.md
revision=$(git log --diff-filter=A -1 --format=%H -- "$log")
scratch=$(mktemp -d /tmp/gct-i1-clean.XXXXXXXX)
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
assert len(sources) == 282, len(sources)
(scratch / 'project-sources.txt').write_text(''.join(f'{path}\n' for path in sources))
modules = ('GCT.Branching.DeterministicTrace', 'Examples.DeterministicTrace')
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
import GCT.Branching.DeterministicTrace
import GCT.Causality.BinaryReturn
import GCT.Generator.Basic

namespace WP11Acceptance.I1

open GCT GCT.Branching GCT.Causality

private noncomputable def model : SourceModel (Fin 4) Bool Nat where
  admissible state := state.val < 3
  act command state :=
    if command then ⟨0, by decide⟩
    else if state.val.val = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩
  observe state := if state.val.val = 1 then 8 else 5

private noncomputable instance : Fintype model.State := Fintype.ofFinite _

private noncomputable def first : model.State := ⟨0, by change 0 < 3; decide⟩
private noncomputable def second : model.State := ⟨2, by change 2 < 3; decide⟩

theorem raw_state_three_is_excluded : ¬ model.admissible (3 : Fin 4) := by change ¬ 3 < 3; decide

theorem unit_probability_iff_matches (start : model.State) (trace : List (Bool × Nat)) :
    traceProbability (deterministicTransition model) model.observe start trace = 1 ↔
      deterministicTrace model model.observe start (trace.map Prod.fst) = trace := by
  rw [trace_probability_deterministic_transition]
  by_cases sameTrace : deterministicTrace model model.observe start (trace.map Prod.fst) = trace
  · simp [sameTrace]
  · norm_num [sameTrace]

theorem empty_trail_has_unit_probability (start : model.State) :
    traceProbability (deterministicTransition model) model.observe start [] = 1 :=
  (unit_probability_iff_matches start []).mpr rfl

theorem same_initial_reading_and_endpoint_can_hide_a_different_trail :
    model.observe first = model.observe second ∧
    model.run [false, true] first = model.run [false, true] second ∧
    traceProbability (deterministicTransition model) model.observe first [(false, 8), (true, 5)] = 1 ∧
    traceProbability (deterministicTransition model) model.observe second [(false, 8), (true, 5)] = 0 := by
  refine ⟨rfl, rfl, (unit_probability_iff_matches first [(false, 8), (true, 5)]).mpr rfl, ?_⟩
  have mismatched : deterministicTrace model model.observe second
      ([(false, 8), (true, 5)].map Prod.fst) ≠ [(false, 8), (true, 5)] := by
    change [(false, 5), (true, 5)] ≠ [(false, 8), (true, 5)]
    decide
  rw [trace_probability_deterministic_transition, if_neg mismatched]

private noncomputable def fairCoin : BinaryLaw := binaryDistribution (1 / 2) (by norm_num) (by norm_num)

theorem a_public_random_command_changes_the_joint_trail_weight :
    traceProbability (deterministicTransition model) model.observe first [(false, 8)] = 1 ∧
    feedbackTraceProbability (deterministicTransition model) model.observe (fun _ _ => fairCoin)
      [] first [(false, 8)] = 1 / 2 := by
  have prescribed := (unit_probability_iff_matches first [(false, 8)]).mpr rfl
  refine ⟨prescribed, ?_⟩
  rw [public_feedback_trace_probability_eq_weight_mul, prescribed]
  norm_num [policyTraceWeight, fairCoin, binaryDistribution]

theorem a_nonpoint_row_has_fractional_weight_with_fixed_command :
    traceProbability (fun (_ : Unit) (_ : Bool) => fairCoin) id false [((), true)] = 1 / 2 := by
  rw [trace_probability_singleton, readingProbability, Finset.sum_filter, Fintype.sum_bool]
  change (1 / 2 : ℝ) + 0 = 1 / 2
  norm_num

end WP11Acceptance.I1
```
