# WP-A9 固定样本的最优平均误判率（GCT-T103）

从 `main` 的 `8e17ee7060e5b5d4afcec1622bc0aa6b87ae60dc` 接续。T102 给出了对选定事件逐次抽样的中点误判上界。本轮直接比较两个已知的完整观测分布 `P,Q`，给候选模型相同先验权重，每次错判计一、正确计零。可见记录的有限载体可包含整个批次，批次分布允许依赖结构。所有候选必须共享同一条仅根据记录作出的决策规则。[T102 有限样本判别](2026-11-25-WP-A9-OBSERVATION-DISCRIMINATION.md) · [等权风险](../GCT/Branching/ObservationBayesRisk.lean)

## 最优风险及取等条件

记 `t(x)` 为在记录 `x` 下选择 `Q` 的条件概率。平均误判率为 `∑[P(x)t(x)+Q(x)(1−t(x))]/2`。每项括号内的最小值为 `min(P(x),Q(x))`，可用逐记录的似然比较同时达到。由总变差与两律的重叠质量关系，最低值为

\[
R^*(P,Q)=\tfrac12\sum_x\min(P(x),Q(x))=\tfrac{1-\mathrm{TV}(P,Q)}2.
\]

所有达到下界的随机规则都遵循严格比较。`P(x)>Q(x)` 时只选 `P`，`Q(x)>P(x)` 时只选 `Q`。相等时可按任意概率选择，两者同时为零时也无额外限制。独立三值对照 `P=(1/2,1/4,1/4)`、`Q=(1/4,1/2,1/4)` 验证了第三个记录的共同质量为 `1/4` 时，可任意随机化并保持最优风险 `3/8`。[风险与取等判据](../GCT/Branching/ObservationBayesRisk.lean) · [总变差和重叠](../GCT/Entropy/TotalVariationOverlap.lean)

## 模型与边界

| 对照 | 验证结果 |
| --- | --- |
| 观测同分布 | 任意共享随机规则的平均误判率恰为 `1/2`。 |
| 正支持相离 | 最优风险为零，当且仅当每条记录在至少一个候选模型下的质量为零。两个相反的布尔点分布达到零。 |
| 部分重叠的成对读数 | 第一模型的单对读数是独立公平位，第二模型重复同一个公平位。对每个 `N≥0`，`N` 条独立完整观测对的共有质量为 `2^{−N}`，最优平均误判率为 `2^{−(N+1)}`。 |
| 单次三值观测与指定事件的中点规则 | `P=(1/2,1/2,0)`，`Q=(0,1/4,3/4)`。事件 `{1,2}` 的概率为 `1/2,1`，以 `3/4` 为阈值时平均误判率 `1/4`。保留完整记录做比较，能识别记录 `1` 和 `2` 对不同模型的支持，风险为 `1/8`。 |

成对模型的重叠计算逐项只计所有使两位相等的记录，用独立乘积求和得到精确值。单对观测时正支持部分重合，零次观测时两种空批次的分布相同。这些结果描述等权平均风险。独立验收也核对了先验不等的边界，观测同分布时若第二候选先验为 `3/4`，恒选第二候选的加权风险为 `1/4`。[任意样本量实例](../Examples/ObservationBayesRisk.lean) · [中点、同分布与相离对照](../Examples/ObservationBayesRiskBoundary.lean)

完整观测分布仍由模型及采样协议确定。现实解释需要可区分的预测、独立记录及对误判代价和模型先验的约定。[应用范围](../docs/APPLICATION_CATALOG.md)

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。独立核对了局部风险、正质量平局、任意规则的相同观测律边界、支持相离和先验不等的反例。

全库构建通过。源码检查覆盖 251 个 Lean 文件和 250 个模块。专项 49 项声明与全库 3,984 项声明均通过逻辑依赖审计。五个相关 Lean 文件在核验前后的摘要一致。

```bash
(
  set -euo pipefail
  audit_dir=$(mktemp -d /tmp/gct-observation-bayes-risk-audit.XXXXXXXX)
  lake --no-cache build GCT.Branching.ObservationBayesRisk \
    Examples.ObservationBayesRisk Examples.ObservationBayesRiskBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --check
)
```
