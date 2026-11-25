# WP-P1 同一可见记录下的机制对照（GCT-T118）

从 `main` 的 `97ba95c5b8d20aa6b4c46f913c708fb6c7ebb3a6` 接续。此前的共同模型明确了合法域、时间顺序与共享记忆。本包在同一合成基准上比较两种不同机制，核对普通读数、独立设值及更完整的记录分别能区分什么。[共同生成](2026-11-25-WP-I2-INTEGRATED-GENERATION.md) · [同一历史的反馈与分叉](2026-11-25-WP-I3-INTEGRATED-HISTORY.md)

## 固定的协议与竞争机制

初态是 `(false,false,true)`，公开两步指令是 `[true,false]`。第一步统一使用共同模型，令 `x₁=false`，以 `3/4` 概率写入首记忆位 `m₁=true`。普通运行保存实际记忆。干预运行在第一步之后、第二步之前单独设置实际记忆为假或真。可见位、标签及两步公开指令保持各自的值。

共同记忆模型使用第二步的原有更新，令第二可见位 `x₂` 等于干预之后的实际记忆位。直通模型用公开首指令的原有写入分布重新抽取 `x₂`，该抽样独立于实际记忆和第二次记忆写入。两边使用相同的第一步分布。丰富记录还可读出用于第二步的实际记忆。[机制定义与完整分布](../Examples/IntegratedMechanism.lean)

## 两步完整概率表

记录顺序为 `(假,假)`、`(假,真)`、`(真,假)`、`(真,真)`。协议固定第一步可见位为假，表中保留了第一位为真的两个零概率格。

| 条件 | 共同记忆模型 | 直通模型 |
| --- | --- | --- |
| 自然运行 | `(1/4,3/4,0,0)` | `(1/4,3/4,0,0)` |
| 首步后设置实际记忆为假 | `(1,0,0,0)` | `(1/4,3/4,0,0)` |
| 首步后设置实际记忆为真 | `(0,1,0,0)` | `(1/4,3/4,0,0)` |

如果自然运行时还能同时读取第一记忆位，事件 `m₁=x₂` 的概率在共同记忆模型中为 `1`，在直通模型中为 `5/8`。只有自然可见记录时，双方同分布。进一步用同一读出处理这些记录仍同分布。下方有理数复算还加入一个旁路。若直通备选能读取设值请求并在干预时直接输出请求位，它也能复现共同记忆模型的两步可见表。这项干预比较依赖设值请求和实际状态的隔离。[Lean 判别边界](../Examples/IntegratedMechanismBoundary.lean)

## 预定排除规则

使用重新初始化的完整试次，固定首步后的设值为假。评分事件为 `x₂=true`。在协议成立时，出现一次该事件就排除精确的共同记忆模型。在指定直通模型下，`n` 次独立试次均未出现该事件的概率为 `(1/4)^n`。预先取 `n=5` 时，该概率为 `1/1024`，低于 `0.001`。五次均未出现时，按预定显著性水平统计拒绝该直通模型。每个试次须记录初态、两步指令、实际设值和两步读数。出现 `x₁=true` 会使任一指定模型的第一步预测失效。若无法核验独立设值、读出或试次重复条件，按实际可用接口解释数据。[有限观测判别](../GCT/Branching/ObservationDiscrimination.lean) · [独立完整样本](../GCT/Entropy/IndependentSamples.lean)

## 小规模精确复算

下列代码遍历实际写入位、独立重抽位与所有可见记录，使用有理数核对三个条件的完整表、自然运行的联合事件及预定排除阈值。

```python
from fractions import Fraction
from itertools import product

bits = (False, True)
records = tuple(product(bits, repeat=2))
initial = (False, False, True)
first_command, second_command = True, False


def write_mass(command, output):
    return Fraction(3, 4) if command == output else Fraction(1, 4)


def update(state, written):
    return (state[1], written, state[2])


def visible_law(mechanism, forced_memory):
    law = dict.fromkeys(records, Fraction())
    joint_agreement = Fraction()
    for first_write, second_write in product(bits, repeat=2):
        first_state = update(initial, first_write)
        first_visible, first_memory, first_tag = first_state
        if forced_memory is not None:
            first_memory = forced_memory
        middle = (first_visible, first_memory, first_tag)
        source_next = update(middle, second_write)
        outer_weight = write_mass(first_command, first_write) * write_mass(second_command, second_write)
        if mechanism == 'common' or (mechanism == 'bypass' and forced_memory is not None):
            visible_rows = ((source_next[0], Fraction(1)),)
        else:
            visible_rows = tuple((x2, write_mass(first_command, x2)) for x2 in bits)
        for x2, weight in visible_rows:
            law[first_visible, x2] += outer_weight * weight
            if first_memory == x2:
                joint_agreement += outer_weight * weight
    assert sum(law.values()) == 1
    return tuple(law[record] for record in records), joint_agreement


natural = (Fraction(1, 4), Fraction(3, 4), Fraction(), Fraction())
zero_visible = (Fraction(1), Fraction(), Fraction(), Fraction())
one_visible = (Fraction(), Fraction(1), Fraction(), Fraction())
expected = {None: natural, False: zero_visible, True: one_visible}
for memory, common_expected in expected.items():
    common_law, _ = visible_law('common', memory)
    direct_law, _ = visible_law('direct', memory)
    bypass_law, _ = visible_law('bypass', memory)
    assert common_law == common_expected == bypass_law
    assert direct_law == natural
    print(memory, 'common', tuple(map(str, common_law)), 'direct', tuple(map(str, direct_law)))
assert visible_law('common', None)[1] == 1
assert visible_law('direct', None)[1] == Fraction(5, 8)
miss = (1 - natural[1]) ** 5
assert miss == Fraction(1, 1024) and miss < Fraction(1, 1000)
print('Natural memory-visibility agreement: common 1, direct 5/8')
print(f'Five independent false-override runs, direct chance of no true endpoint: {miss}')
```

## 公开资料的对应范围

复查了作者公开的 Transparent Psi Project 数据格局及固定版本的 11 个文件。记录含参与者猜测、电脑生成的目标位置和是否匹配等字段，缺少 WP-P1 的中间实际记忆设值、同初态重置及两步端点接口。FMI 规范给出了仿真组件状态保存和设回的方法，相关条文提供的是标准接口。STEP 与 Norton–Gino 的文献页面在本工作区返回 `403`，保留为书目线索。已核对的资料未提供与此合成协议相匹配的观测数据。现实机制线此前记录的测量缺口继续适用。[Transparent Psi 数据字段](https://github.com/kekecsz/Transparent_psi_RR_materials/blob/b7439f424eb57583eda885b21d3152b2eddca73b/TPP_Statistical_analysis_script_FINAL.R#L38-L65) · [固定公开数据](https://github.com/kekecsz/transparent-psi-results/tree/04870cdc348660a53bff4e8e7b1da572160bcb99/live_data) · [FMI 状态规范](https://github.com/modelica/fmi-standard/blob/b8778deaf5b746ba4a2f6c155d53f8a33eebbd33/docs/2_2_common_mechanisms.adoc#L420-L438) · [先前公开证据范围](2026-11-25-WP-S4-HIERARCHICAL-FEEDBACK.md#公开证据复核)

## 隔离复验

独立验收直接读取两类完整可见律。在设真条件下，等先验最优误判率为 `3/8`。若只保留第一可见位，在该条件下也只能得到相同的点分布，等先验平均误判率为 `1/2`。另验证了在另一状态上单独设置记忆仍保持可见位和标签、直通转移对实际记忆设值不变，以及有限全假批次在直通模型下始终有正概率。检查包括零试次的边界。[等权决策定理](../GCT/Branching/ObservationBayesRisk.lean)

以下命令从首次加入本日志的提交取回源码、Lean 验收输入与有理数脚本。Lean 固定为 `4.19.0`，Mathlib 固定到 `c44e0c8ee63ca166450922a373c7409c5d26b00b`。已有锁定依赖的云工作区可直接重放。依赖审计聚焦两个新增模块。

从源码树 `3656dc7ec23f4a71e82b76cc36bf324ac19c0426` 建立隔离检出，核对九个固定依赖版本及受跟踪源码。290 个 Lean 文件通过规范检查，289 个项目模块从空构建目录重编译。两个新增模块的 37 项声明通过依赖审计。七项独立验收在同一隔离树通过警告即错误的编译和逐项传递依赖核对，有理数脚本重跑结果一致。复验前后源码摘要相同，交付提交的 Lean 文件及构建配置与复验树一致。

### 重放命令

```bash
(
set -euo pipefail
export ELAN_HOME=/workspace/.gct-elan
export PATH="$ELAN_HOME/bin:$PATH"
unset LEAN_PATH LEAN_SRC_PATH
repo=$(git rev-parse --show-toplevel)
log=ResearchLogs/2026-11-25-WP-P1-MECHANISM-COMPARISON.md
revision=$(git log --diff-filter=A -1 --format=%H -- "$log")
scratch=$(mktemp -d /tmp/gct-p1-clean.XXXXXXXX)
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
assert len(sources) == 289, len(sources)
(scratch / 'project-sources.txt').write_text(''.join(f'{path}\n' for path in sources))
modules = ('Examples.IntegratedMechanism', 'Examples.IntegratedMechanismBoundary')
imports = ['import Lean.Util.CollectAxioms', *[f'import {module}' for module in modules]]
focus = AUDIT.replace('(`GCT).isPrefixOf mod || (`Examples).isPrefixOf mod',
                       ' || '.join(f'mod == `{module}' for module in modules))
assert focus != AUDIT
(scratch / 'Audit.lean').write_text('\n'.join(imports) + '\n' + focus)
source = Path(sys.argv[2]).read_bytes()
primary, boundary = re.findall(rb'^```lean\n(.*?)^```\n', source, re.M | re.S)
exact, = re.findall(rb'^```python\n(.*?)^```\n', source, re.M | re.S)
(scratch / 'Acceptance.lean').write_bytes(primary)
(scratch / 'BoundaryCheck.lean').write_bytes(boundary)
(scratch / 'exact.py').write_bytes(exact)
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
lake env lean --stdin -DwarningAsError=true < "$scratch/BoundaryCheck.lean"
python3 "$scratch/exact.py"
sha256sum --check --quiet "$scratch/project-before.sha256"
)
```

### 独立验收输入

```lean
import Examples.IntegratedMechanism
import GCT.Branching.ObservationBayesRiskCoarsening
import GCT.Causality.BinaryWordCalibrationRow

namespace WP11Acceptance.P1

open GCT.Branching GCT.Causality GCT.Entropy
open GCT.Examples.Integrated (model)
open GCT.Examples.IntegratedMechanism
open GCT.Examples.IntegratedGeneration (noisyCommand noisy_command_match_mass)

private noncomputable def pairLaw (law : BinaryLaw) : Distribution (Finset.univ : Finset (Bool × Bool)) :=
  pushforwardDistribution law (fun bit => (false, bit)) Finset.univ (fun _ _ => Finset.mem_univ _)

private theorem pair_law_atom (law : BinaryLaw) (first second : Bool) :
    (pairLaw law).mass (first, second) = if first = false then law.mass second else 0 := by
  change readingProbability law (fun bit => (false, bit)) (first, second) = _
  cases first <;> cases second <;> simp [readingProbability, Finset.sum_filter, Fintype.sum_bool]

private theorem pair_law_tv (first second : BinaryLaw) :
    totalVariation (pairLaw first) (pairLaw second) = totalVariation first second := by
  apply (total_variation_pushforward_eq_iff_no_opposite_likelihood first second
    (fun bit : Bool => (false, bit)) Finset.univ (fun _ _ => Finset.mem_univ _)).mpr
  intro left _ right _ same prefersSecond prefersFirst
  have equal : left = right := congrArg Prod.snd same
  subst right
  exact lt_asymm prefersSecond prefersFirst

private theorem pair_law_first_is_point (law : BinaryLaw) :
    pushforwardDistribution (pairLaw law) Prod.fst Finset.univ (fun _ _ => Finset.mem_univ _) =
      pointDistribution false := by
  apply distribution_eq_of_mass
  funext reading
  change readingProbability (pairLaw law) Prod.fst reading = (pointDistribution false).mass reading
  rw [pairLaw, reading_probability_pushforward]
  cases reading
  · rw [point_distribution_mass_self]
    simpa [readingProbability, Fintype.sum_bool] using law.normalized
  · rw [point_distribution_mass_of_ne false true (by decide)]
    simp [readingProbability]

private theorem true_arm_risk_at_pair_laws :
    averageDecisionError (pairLaw (pointDistribution true)) (pairLaw (noisyCommand true))
      (likelihoodDecision (pairLaw (pointDistribution true)) (pairLaw (noisyCommand true))) = 3 / 8 := by
  rw [optimal_likelihood_decision_error_eq, pair_law_tv, binary_law_total_variation_eq_abs_true_mass_sub,
    point_distribution_mass_self, noisy_command_match_mass]
  rw [abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ) - 3 / 4)]
  norm_num

private theorem shared_true_law :
    sharedLowLaw (some true) = pairLaw (pointDistribution true) := by
  apply distribution_eq_of_mass
  funext record
  rcases record with ⟨first, second⟩
  rw [(clamped_low_record_probabilities true first second).1, pair_law_atom]
  cases first <;> cases second <;> norm_num

private theorem direct_true_law :
    directLowLaw (some true) = pairLaw (noisyCommand true) := by
  apply distribution_eq_of_mass
  funext record
  rcases record with ⟨first, second⟩
  rw [(clamped_low_record_probabilities true first second).2, pair_law_atom]
  cases first <;> cases second <;> norm_num [noisyCommand, binaryDistribution]

theorem true_clamp_complete_visible_pair_risk :
    averageDecisionError (sharedLowLaw (some true)) (directLowLaw (some true))
      (likelihoodDecision (sharedLowLaw (some true)) (directLowLaw (some true))) = 3 / 8 := by
  rw [shared_true_law, direct_true_law, true_arm_risk_at_pair_laws]

theorem true_clamp_first_visible_bit_loses_distinction
    (decision : Bool → Distribution (Finset.univ : Finset Bool)) :
    let shared := pushforwardDistribution (sharedLowLaw (some true)) Prod.fst Finset.univ
      (fun _ _ => Finset.mem_univ _)
    let direct := pushforwardDistribution (directLowLaw (some true)) Prod.fst Finset.univ
      (fun _ _ => Finset.mem_univ _)
    shared = pointDistribution false ∧ direct = pointDistribution false ∧
      averageDecisionError shared direct decision = 1 / 2 := by
  dsimp only
  rw [shared_true_law, direct_true_law, pair_law_first_is_point, pair_law_first_is_point]
  exact ⟨rfl, rfl, average_decision_error_same_law _ _⟩

theorem natural_complete_visible_pair_is_indistinguishable
    (decision : Bool × Bool → Distribution (Finset.univ : Finset Bool)) :
    averageDecisionError (sharedLowLaw none) (directLowLaw none) decision = 1 / 2 := by
  rw [ordinary_low_laws_agree, average_decision_error_same_law]

theorem override_changes_actual_memory_on_a_distinct_tagged_state :
    let start : model.State := ⟨(true, false, false), True.intro⟩
    let changed := overwriteMemory (some true) start
    changed.val.1 = start.val.1 ∧ changed.val.2.1 = true ∧
      changed.val.2.2 = start.val.2.2 ∧ changed ≠ start := by
  dsimp only
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro equal
  have impossible : true = false := congrArg (fun s : model.State => s.val.2.1) equal
  cases impossible

theorem specified_direct_second_ignores_actual_memory_overwrite (state : model.State) (bit : Bool) :
    directSecond (overwriteMemory (some bit) state) = directSecond state := rfl

end WP11Acceptance.P1
```

```lean
import Examples.IntegratedMechanismBoundary

namespace WP11Acceptance.P1

open GCT.Branching GCT.Entropy
open GCT.Examples.IntegratedMechanism (sharedLowLaw directLowLaw)
open GCT.Examples.IntegratedMechanismBoundary

theorem any_finite_all_false_batch_has_positive_direct_probability (count : ℕ) :
    0 < predicateProbability (independentSamples (secondVisibleLaw (directLowLaw (some false))) count)
      (fun batch => batch = fun _ => false) := by
  rw [false_arm_direct_law_all_false_probability]
  positivity

theorem empty_batch_is_a_vacuous_negative_result :
    predicateProbability (independentSamples (secondVisibleLaw (sharedLowLaw (some false))) 0)
      (fun batch => ∃ trial : Fin 0, batch trial = true) = 0 ∧
    predicateProbability (independentSamples (secondVisibleLaw (directLowLaw (some false))) 0)
      (fun batch => batch = fun _ => false) = 1 := by
  rw [false_arm_shared_law_any_true_probability_zero, false_arm_direct_law_all_false_probability, pow_zero]
  exact ⟨rfl, rfl⟩

end WP11Acceptance.P1
```
