# WP-A9 共享随机读出的最紧统一收缩界（GCT-T106）

从 `main` 的 `91c6acf37976bc1b6eababcb81cf523efb36eb66` 接续。输入载体是非空有限集合 `X`，输出载体是有限集合 `Y`。固定通道 `K` 把每个输入 `x` 映到 `Y` 上的归一化概率律 `K_x`。任意两个候选输入律 `P,Q` 共用同一个 `K`，输出律记为 `PK,QK`。T105 已给出指定候选对的精确损失，本轮计算只依赖通道的统一上界。[共享读出的精确损失](2026-11-25-WP-A9-OBSERVATION-CHANNEL.md)

## 通道系数与判别界

令 `η(K) = max_{x,z∈X} TV(K_x,K_z)`，即 Dobrushin 收缩系数。有限性保证最大值可以达到。Lean 已证明以下结论。

```text
0 ≤ η(K) ≤ 1
TV(PK,QK) ≤ η(K) TV(P,Q)
R*(PK,QK) ≥ (1 − η(K) TV(P,Q)) / 2
```

`R*` 为两个已知候选等权、错判代价为一时的最优平均误判率。`η(K)` 是对所有 `P,Q` 都成立的最小非负系数。若 `η(K)>0`，可选择两行达到最大值，在对应输入点上各集中全部质量。两输入律的总变差为 `1`，两输出律的总变差恰为 `η(K)`。单元素载体的系数为零，非负条件规定了此时「最小系数」的含义。[统一界、最小性及误判率](../GCT/Branching/ObservationChannelContraction.lean)

证明把非零的 `P−Q` 写成正负部分归一化后的两个概率律之差，再乘以 `TV(P,Q)`。将这两个律独立配对，它们经通道后得到的总变差受配对行距离的期望约束。每对行的距离至多为 `η(K)`，从而给出上界。所有归一化、比较与求和都在声明的载体上完成。原有全类型有符号差分引理保留原签名，供此前的有限回传模块使用。[有符号差分](../GCT/Entropy/SignedDifference.lean) · [混合律距离界](../GCT/Entropy/MixtureVariation.lean)

## 正例和边界

`η(K)<1` 当且仅当每一对输入行都有一个共同的正概率输出。证明用两行总变差等于一减去逐输出重叠质量，再在有限行对上取最大值。不同的行对可以使用不同的输出作为见证。[严格收缩判据](../GCT/Branching/ObservationChannelContraction.lean)

| 对照 | Lean 验证结果 |
| --- | --- |
| 二值对称翻转 | 翻转概率 `0<ε≤1/2` 时，精确系数为 `1−2ε`，相反点输入达到上界。`ε=1/2` 时系数为零。 |
| 相邻重叠且图连通 | 三行分别固定输出假、输出公平位、固定输出真。中间行连接两个端点，但端点彼此相离，系数仍为 `1`。 |
| 逐对重叠且没有共同输出 | 三个输入和三个输出使用同一组标签。每个输入各以 `1/2` 输出两个不同于自身的标签。任意两行有重叠，每个输出有一行给它零质量。系数严格小于 `1`，独立 Lean 核算得精确值 `1/2`。 |

另用自然数输入载体 `{0,1}` 核对范围。两条载体内通道行都固定输出假，载体外的行固定输出真，系数仍为零。独立验收也直接检查了单元素载体的最小非负系数。该界只约束输出距离的上限，恢复源态或先验的稳定性还需要下界。把通道用于真实观测还须另行校验两候选是否共用所给测量机制及其概率预测。[二值取等](../Examples/ObservationChannelContraction.lean) · [三行反例](../Examples/ObservationChannelContractionBoundary.lean) · [已知通道的分布识别](2026-11-25-WP-08-FINITE-RETURN.md)

去掉共用通道的前提时，T105 的反例取完全相同的输入律，输入总变差为零。两候选各用一条固定输出通道，输出总变差为一，超过任何有限系数乘以输入总变差所得的界。[更换通道的反例](../Examples/ObservationBayesRiskChannelBoundary.lean)

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。全库构建通过。源码检查覆盖 263 个 Lean 文件和 262 个模块。专项审计覆盖新增和修改模块中的 55 项声明，全库审计覆盖 4,138 项声明，均符合基础依赖白名单。七个相关 Lean 文件在核验前后的摘要一致。

从已配置工具链与依赖的仓库根运行。

```bash
(
  set -euo pipefail
  audit_dir=$(mktemp -d /tmp/gct-observation-contraction-audit.XXXXXXXX)
  lake --no-cache build GCT.Branching.ObservationChannelContraction \
    Examples.ObservationChannelContraction Examples.ObservationChannelContractionBoundary
  lake --no-cache build
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --check
)
```
