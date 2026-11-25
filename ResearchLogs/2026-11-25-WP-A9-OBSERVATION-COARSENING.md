# WP-A9 读出粗化与最优判别的保持（GCT-T104）

从 `main` 的 `bc3983061fd9d089d714db8fa68f75f3ecef6edf` 接续。给定共同有限记录载体上的两个观测分布 `P,Q`，模型等权且每次错判计一。用一个确定性函数 `g` 把完整记录 `x` 映为粗读数 `y`，再分别推前 `P,Q`。粗载体覆盖每条完整记录的读出，允许含空组。完整记录可以是一整个批次。[T103 完整观测风险](2026-11-25-WP-A9-OBSERVATION-BAYES-RISK.md) · [粗化定理](../GCT/Branching/ObservationBayesRiskCoarsening.lean)

## 等号条件与精确损失

任一粗域随机规则 `D` 的误判率等于在细域用 `D∘g` 的误判率。因此粗域最低风险至少为细域最低风险。两者相等，当且仅当同一个粗读数内不存在分别满足 `P(x)>Q(x)` 与 `P(z)<Q(z)` 的两条记录。必要性来自 T103 的取等条件。若一组同时存在相反的严格比较，同一条粗域规则须同时把两个候选的选择概率置零，与归一化冲突。反向可构造确定规则，只要该组有一条 `Q` 严格占优的记录就选 `Q`，其余情况选 `P`。没有相反严格比较时，此规则能实现细域最低风险。[读出风险与等号判据](../GCT/Branching/ObservationBayesRiskCoarsening.lean)

令 `A_y=∑_{g(x)=y} max(P(x)−Q(x),0)`、`B_y=∑_{g(x)=y} max(Q(x)−P(x),0)`。该组推前后的重叠质量等于组内原有的点对点重叠质量加上 `min(A_y,B_y)`。因此，总变差的损失为 `∑_y min(A_y,B_y)`，最优平均误判率的增加量为这一总和的一半。概率相等的记录和空组都贡献零。[精确损失公式](../GCT/Branching/ObservationBayesRiskLoss.lean)

独立 Lean 复核将推前复合与总变差单调性合用。两阶段粗化的最终风险若等于细域风险，中间风险也相等。后一步确定性粗化无法恢复前一步已经损失的判别信息。[推前复合](../GCT/Branching/ObservationLaw.lean) · [单调性](../GCT/Branching/ObservationBayesRiskCoarsening.lean)

## 读出模型与边界

| 对照 | 验证结果 |
| --- | --- |
| 合并同向或平局 | 三值模型为 `P=(1/2,1/2,0)`、`Q=(0,1/2,1/2)`。把记录 `0,1` 合并，将记录 `2` 单列。粗化前后最优风险保持为 `1/4`。细域中选择第二模型的固定平局处理会区分 `0,1`，故该特定最优规则无法仅从粗读数得到。 |
| 合并相反比较 | `P=(1/2,1/2,0)`、`Q=(0,1/4,3/4)`，合并记录 `1,2`。二者的概率差分别为 `1/4` 与 `−3/4`，可抵消差为 `1/4`，最优风险由 `1/8` 升至 `1/4`。独立复核在粗载体增加一个未出现的标签，损失仍为 `1/8`。 |
| 一位汇总足以保留判别 | 比较独立公平位组成的观测对与重复同一公平位组成的观测对，独立抽取 `N≥0` 对。若粗读数只记「是否所有观测对的两个值都相等」，同组内没有相反严格比较，最优风险仍为 `2^{−(N+1)}`。 |
| 第一位汇总丢失判别 | 对同一模型对，保留每个观测对的第一位。两个模型给出的完整第一位序列同分布，任何共享随机规则的平均误判率为 `1/2`。当 `N>0` 时严格高于完整成对读数的最优风险。 |

这个判据针对指定模型对、等模型权重、同等误判代价与指定粗读出。若改变模型权重，应重新比较按先验加权的记录概率。恢复原始记录、区分更多候选或把结论用于现实解释，各自还需要额外的测量与证据。[三值模型](../Examples/ObservationBayesRiskCoarsening.lean) · [成对模型](../Examples/PairedObservationBayesRiskCoarsening.lean) · [应用范围](../docs/APPLICATION_CATALOG.md)

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。独立审查从共享规则和概率差分组两条路径复核了同一风险结论，核对了空组、平局与成对观测的边界。成对实例复用 T103 的两项记录质量引理。

全库构建通过。源码检查覆盖 255 个 Lean 文件和 254 个模块，专项审计覆盖 61 项声明，全库审计覆盖 4,036 项声明，均符合基础依赖白名单。七个相关 Lean 文件在核验前后的摘要一致。

```bash
(
  set -euo pipefail
  audit_dir=$(mktemp -d /tmp/gct-observation-coarsening-audit.XXXXXXXX)
  lake --no-cache build GCT.Branching.ObservationBayesRiskCoarsening GCT.Branching.ObservationBayesRiskLoss \
    Examples.ObservationBayesRiskCoarsening Examples.PairedObservationBayesRiskCoarsening
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --check
)
```
