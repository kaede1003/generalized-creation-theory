# WP-A9 有限观测的重复判别（GCT-T102）

从 `main` 的 `2933184eee649c771852bc002b387ac9428ebdda` 接续。固定两套有限候选观测律 `P,Q`。隐藏分支类型和权重可以不同，判别输入只取实际可记录的完整读数。`observedLaw` 把两个候选模型的权重各自推到同一可见读出类型上，其相等判据直接对应 T044 的所有事件概率相等。[观测推前与判别](../GCT/Branching/ObservationDiscrimination.lean) · [T056 成对观测](2026-11-25-WP-A9-PAIRED.md)

## 中点判别和误差保证

先指定一个事件 `A`，使 `p=P(A)<q=Q(A)`。独立同分布抽取 `N>0` 条完整观测，计算 `A` 的经验频率 `f`。当 `f≥(p+q)/2` 时选 `Q`，其余情况选 `P`。频率恰等于阈值时归到 `Q`，因此 `P` 下的误判事件包括等号。[频率定义与中点规则](../GCT/Branching/ObservationDiscrimination.lean)

事件指示量的均值为候选概率 `r`。独立抽样下频率的方差恰为 `r(1−r)/N`。任一类误判都需要频率与该候选概率相差至少 `(q−p)/2`，故两类误判分别满足

| 实际观测律 | 错误事件 | 概率上界 |
| --- | --- | --- |
| `P` | 选 `Q` | `4p(1−p)/(N(q−p)²)` |
| `Q` | 选 `P` | `4q(1−q)/(N(q−p)²)` |

不同的有限归一化观测律一定在至少一个单点事件上有 `P(A)<Q(A)`。固定这个事件后，给任何正误判容差都存在一个正样本量，使两类误判同时低于或等于容差。若两候选观测律一致，按同一个独立抽样方案得到的批次分布也一致。此时用任意相同的随机决策规则，两类误判率之和恒为一，其中至少一类不低于 `1/2`。[指示量方差](../GCT/Entropy/EventSampling.lean) · [含等号的 Chebyshev 界](../GCT/Entropy/FiniteChebyshev.lean) · [可区分性](../GCT/Branching/ObservationDistinguishability.lean)

## 观测对照与失败边界

沿用 T056 的两个同边缘模型。第一种观测由两个独立公平位组成，第二种把同一个公平位记录两次。选「两位相等」为事件，其概率分别为 `1/2` 和 `1`。16 个独立观测对上以 `3/4` 为阈值，第一种模型的误判率至多为 `1/4`，第二种恰为零。独立性要求作用于不同观测对之间，同一个观测对内可以相关。[16 对的数值对照](../Examples/ObservationDiscrimination.lean)

删除跨观测独立性时，在第一种模型下抽取一个完整观测对并复制到全批。每个位置的完整边缘分布与独立抽取时一致，频率却始终等于单次事件指示量。任何正批次大小的该规则误判率都恰为 `1/2`，比 16 条独立观测的上界高。另一个对照中的两套隐藏分支权重不同，产生的可见观测对分布相同，已验证任意正样本量和随机判别都满足误判率之和为一。[复制批次反例](../Examples/ObservationDiscriminationBoundary.lean) · [隐藏权重差异与观测等价](../Examples/ObservationDiscrimination.lean)

这些是指定抽样规则的数学预测。若用于实证对照，事件、阈值、样本量和缺失处理应在采集前固定，观测协议还需明确配对、批次重置及独立性依据。现实解释仍需额外给出可区分的预测及独立观测。[应用范围](../docs/APPLICATION_CATALOG.md)

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。固定工具链独立复核了事件概率、精确方差、同分布下的随机判别及复制批次的完整边缘分布。含三个真位的四位样本验证了频率等于 `3/4` 时选择高概率候选。

全库构建通过。源码检查覆盖 248 个 Lean 文件和 247 个模块。专项审计覆盖 56 项声明，全库审计覆盖 3,935 项声明，均符合基础依赖白名单。九个相关 Lean 文件在核验前后的摘要一致。

```bash
(
  set -euo pipefail
  audit_dir=$(mktemp -d /tmp/gct-observation-discrimination-audit.XXXXXXXX)
  lake --no-cache build GCT.Branching.ObservationDiscrimination GCT.Branching.ObservationDistinguishability \
    Examples.ObservationDiscrimination Examples.ObservationDiscriminationBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --check
)
```
