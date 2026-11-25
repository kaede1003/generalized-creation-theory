# WP-S3 随机分叉与原线轨迹律（GCT-T111）

从 `main` 的 `8bdb264a88a4cfcf6a7ef88725ea38ec70d62045` 接续。设联合状态有限，每条转移概率行非负且归一。一个完整指令含原线和分支两部分。给定指令序列时，比较分支选择不同的两次运行，在原线初始读数及每步原线指令相同的情况下，考察各条原线读数序列的概率。[三阶段交付](../docs/SNAPSHOT_BRANCHING.md) · [T109 确定性独立性](2026-11-25-WP-S1-SNAPSHOT-FORK.md) · [T110 带日期的快照](2026-11-25-WP-S2-DATED-SNAPSHOT.md)

## 从单步概率到整个原线轨迹

`same_next_reading_probabilities_iff_projected_trace_probabilities` 给出充要条件。任意两条完整指令只要投影到相同原线指令，且当前联合状态给出同一原线读数，其下一原线读数的概率分布就须相同。这个条件恰等价于保持所有有限原线记录的概率，记录包括原线指令和每步读数。取单步序列可反推必要性。单步条件允许在读数的每个原像中选一个代表，用相同的后续概率将整段递推化为逐步比较；无法实现的读数对应空和。[概率投影定理](../GCT/Branching/ProbabilisticProjection.lean)

该等式按两个指定的完整指令序列计算，允许原线指令在不同位置变化。只要两次比较的原线序列逐步相同，结论就适用。它比较的是所选原线读数的概率律。若控制器会根据分支的隐藏状态临时选择原线指令，需要另行核对控制策略和采样规则。[固定指令和反馈的区别](../GCT/Causality/ProbabilisticFeedback.lean)

## 联合读数、延迟回传和采样

| 对照 | Lean 验证结果 |
| --- | --- |
| 共享公平位与独立公平位 | 两种分支指令分别选择共享一位与独立两位。两条线的边缘都公平，固定原线指令后，任意匹配记录的原线轨迹概率相同。若同次读取两条线，两位相等的概率分别为 `1` 和 `1/2`。 |
| 延迟回传 | 从 `(false,false)` 出发，只改变第一次分支指令。两次第一步原线均读到公平位的分布。第二步的完整指令相同，原线读取上一步存下的分支位，两步都读到真的概率分别为 `1/4` 和 `1/2`。那两个有相同原线读数的中间状态均以正概率到达，并在同一指令下给出不同的下一原线读数律。 |
| 原线指令逐步变化 | 独立验收让原线指令为 `[false,true]`，两次运行使用不同分支指令，原线记录为 `[true,false]`。逐步真值概率按原线指令由 `1/4` 变为 `3/4`。一般定理保证同原线起点读数的这两条轨迹概率相同，直接核算都为 `1/16`。 |

对只访问原线的观察者，第一组模型在这些允许的指令与原线记录上等价。独立复验也用同律判别定理核对了单次原线读数的判别误差。两种假设等先验时，任意随机决策的平均误判率都是 `1/2`。增加同次读取两条线的权限后，两位是否相等即给出区分事件。共同随机源可让两条线的同期读数相关，同时从分支指令到原线读数的判据仍成立。整批使用独立试次时可以借用已有的有限样本判别结果。多次读取同一试次仍须按实际联合律计算。[联合读数正例](../Examples/ProbabilisticForkObservation.lean) · [延迟回传反例](../Examples/ProbabilisticForkBoundary.lean) · [有限样本与依赖边界](2026-11-25-WP-A9-OBSERVATION-DISCRIMINATION.md)

## 隔离复验

本轮从待交付源码树生成临时检出，复制锁定依赖的编译产物，从空项目构建目录重新生成项目模块，再复验 T109、T110 和 T111 的独立输入。Lean 固定为 `4.19.0`（`6caaee842e9495688c1567e78c0e68dbb96942aa`），Mathlib 固定为 `c44e0c8ee63ca166450922a373c7409c5d26b00b`，其余依赖见锁文件。以下命令从首次加入本日志的提交提取可重放的源码，并按相同方法复验。云工作区需已有锁定依赖与工具链。可用 `GCT_SNAPSHOT_REPLAY_REV` 指定待复验的完整提交号。

共核对九个依赖检出的版本和受跟踪源码。词面规范检查覆盖 274 个 Lean 文件，273 个项目模块从空目录重编译，4,261 项声明通过依赖白名单审计。此次新增与修改模块另通过 55 项专项依赖检查。五组独立验收输入通过编译，含 16 项断言。复验前后的项目源摘要一致。复验源码树 `407f47649cf7f17f34c7c2c4ad938a985200ba03` 的 Lean 文件与构建配置和交付提交一致。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  unset LEAN_PATH LEAN_SRC_PATH
  repo=$(git rev-parse --show-toplevel)
  log=ResearchLogs/2026-11-25-WP-S3-PROBABILISTIC-FORK.md
  revision=${GCT_SNAPSHOT_REPLAY_REV:-$(git log --diff-filter=A -1 --format=%H -- "$log")}
  test -n "$revision"
  scratch=$(mktemp -d /tmp/gct-snapshot-replay.XXXXXXXX)
  printf 'Replay commit %s in %s\n' "$revision" "$scratch"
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
  python3 - "$scratch" <<'PY'
from pathlib import Path
import json
import re
import subprocess
import sys

scratch = Path(sys.argv[1])
packages = json.loads(Path('lake-manifest.json').read_text())['packages']
assert len(packages) == 9
for package in packages:
    git = ['git', '-C', str(Path('.lake/packages') / package['name'])]
    assert subprocess.check_output(git + ['rev-parse', 'HEAD'], text=True).strip() == package['rev'], package['name']
    assert not subprocess.check_output(git + ['status', '--porcelain', '--untracked-files=no'], text=True), package['name']
sources = sorted([Path('GCT.lean'), Path('Examples.lean'),
                  *Path('GCT').rglob('*.lean'), *Path('Examples').rglob('*.lean')])
(scratch / 'project-sources.txt').write_text(''.join(f'{path}\n' for path in sources))
assert len(sources) == 273, len(sources)
rows = [int(row.split('|')[1].strip().removeprefix('GCT-T'))
        for row in Path('THEOREM_REGISTER.md').read_text().splitlines()
        if row.startswith('| GCT-T') and '| 已验收（本地' in row]
assert rows == list(range(11, 108)) + [109, 110, 111], rows
logs = [('T109', 'WP-S1-SNAPSHOT-FORK', 1),
        ('T110', 'WP-S2-DATED-SNAPSHOT', 2),
        ('T111', 'WP-S3-PROBABILISTIC-FORK', 2)]
for stage, name, expected in logs:
    source = Path(f'ResearchLogs/2026-11-25-{name}.md').read_bytes()
    blocks = re.findall(rb'^```lean\n(.*?)^```\n', source, re.M | re.S)
    assert len(blocks) == expected, (stage, len(blocks), expected)
    for number, code in enumerate(blocks, 1):
        (scratch / f'{stage}-{number}.lean').write_bytes(code)
PY
  xargs -r sha256sum < "$scratch/project-sources.txt" > "$scratch/project-before.sha256"
  python3 scripts/check_lean_policy.py --emit-audit "$scratch/Audit.lean"
  lake --no-cache build
  lake env lean --root="$scratch" -DwarningAsError=true "$scratch/Audit.lean" > "$scratch/audit.log" || {
    tail -n 30 "$scratch/audit.log"
    exit 1
  }
  rg 'Checked foundations' "$scratch/audit.log"
  for block in T109-1 T110-1 T110-2 T111-1 T111-2; do
    lake env lean --stdin -DwarningAsError=true < "$scratch/$block.lean"
    printf '%s independent acceptance passed\n' "$block"
  done
  sha256sum --check --quiet "$scratch/project-before.sha256"
  python3 - "$scratch/project-sources.txt" <<'PY'
from pathlib import Path
import sys
expected = {path.removesuffix('.lean') for path in Path(sys.argv[1]).read_text().splitlines()}
root = Path('.lake/build/lib/lean')
actual = {str(path.relative_to(root).with_suffix('')) for path in root.rglob('*.olean')}
assert expected == actual, (sorted(expected - actual), sorted(actual - expected))
print(f'Regenerated {len(actual)} project modules.')
PY
)
```

### T111 独立验收输入

```lean
import GCT.Causality.BinaryReturn
import Examples.ProbabilisticForkBoundary

namespace WP11Acceptance.T111

open GCT.Branching GCT.Causality GCT.Entropy
open scoped BigOperators

private abbrev State := Bool × Bool
private abbrev Command := Bool × Bool

private noncomputable def originalLaw (own : Bool) : BinaryLaw :=
  if own then binaryDistribution (3 / 4) (by norm_num) (by norm_num)
  else binaryDistribution (1 / 4) (by norm_num) (by norm_num)

private noncomputable def kernel (command : Command) (_ : State) :
    Distribution (Finset.univ : Finset State) :=
  pushforwardDistribution (originalLaw command.1) (fun bit => (bit, command.2)) Finset.univ
    (fun _ _ => Finset.mem_univ _)

theorem varying_own_commands_same_two_step_probability (left right : State) (same : left.1 = right.1) :
    let first : List (Command × Bool) := [((false, false), true), ((true, true), false)]
    let second : List (Command × Bool) := [((false, true), true), ((true, false), false)]
    traceProbability kernel Prod.fst left first = 1 / 16 ∧
      traceProbability kernel Prod.fst right second = 1 / 16 := by
  intro first second
  have agree := (same_next_reading_probabilities_iff_projected_trace_probabilities kernel Prod.fst Prod.fst).mp
    (by
      intro command other sameCommand _ _ _ reading
      simp only [kernel, reading_probability_pushforward]
      change readingProbability (originalLaw command.1) id reading =
        readingProbability (originalLaw other.1) id reading
      rw [sameCommand])
    left right same first second (by rfl)
  have firstValue : traceProbability kernel Prod.fst left first = 1 / 16 := by
    dsimp only [first]
    norm_num [traceProbability, kernel, pushforwardDistribution, readingProbability, Finset.sum_filter,
      Fintype.sum_bool, Fintype.sum_prod_type, originalLaw, binaryDistribution]
  exact ⟨firstValue, agree.symm.trans firstValue⟩

open GCT.Examples.ProbabilisticForkBoundary
  (feedbackTransition originalReadout reachable_equal_original_states_have_different_next_probabilities)

theorem delayed_kernel_violates_projected_step_agreement :
    ¬ (∀ command other : Unit × Bool, command.1 = other.1 →
      ∀ first second, originalReadout first = originalReadout second → ∀ reading,
        readingProbability (feedbackTransition command first) originalReadout reading =
          readingProbability (feedbackTransition other second) originalReadout reading) := by
  intro stable
  obtain ⟨sameOriginal, _, _, firstValue, secondValue⟩ :=
    reachable_equal_original_states_have_different_next_probabilities
  have same := stable ((), false) ((), false) rfl (true, false) (true, true) sameOriginal true
  rw [firstValue, secondValue] at same
  norm_num at same

theorem delayed_kernel_violates_projected_trace_agreement :
    ¬ (∀ first second, originalReadout first = originalReadout second →
      ∀ trace other : List ((Unit × Bool) × Bool),
        trace.map (fun entry => (entry.1.1, entry.2)) = other.map (fun entry => (entry.1.1, entry.2)) →
        traceProbability feedbackTransition originalReadout first trace =
          traceProbability feedbackTransition originalReadout second other) :=
  mt (same_next_reading_probabilities_iff_projected_trace_probabilities
    feedbackTransition originalReadout Prod.fst).mpr delayed_kernel_violates_projected_step_agreement

end WP11Acceptance.T111
```

```lean
import Examples.ProbabilisticForkObservation
import GCT.Branching.ObservationBayesRisk
import GCT.Branching.ObservationDiscrimination

namespace WP11Acceptance.T111

open GCT.Branching GCT.Entropy GCT.Examples.ProbabilisticForkObservation

theorem original_only_equal_prior_error (start : State)
    (decision : Bool → Distribution (Finset.univ : Finset Bool)) :
    averageDecisionError (observedLaw (transition ((), false) start) Prod.fst)
      (observedLaw (transition ((), true) start) Prod.fst) decision = 1 / 2 := by
  have same : observedLaw (transition ((), false) start) Prod.fst =
      observedLaw (transition ((), true) start) Prod.fst := by
    apply distribution_eq_of_mass
    funext reading
    exact (each_marginal_fair start false reading).1.trans (each_marginal_fair start true reading).1.symm
  rw [same]
  exact average_decision_error_same_law _ _

end WP11Acceptance.T111
```
