# WP-A9 共享随机读出与最优判别（GCT-T105）

从 `main` 的 `6080fb674a2e0e3be4b7e84847deb1bbd5eb4b1f` 接续。两个已知候选在同一个有限输入载体上给出观测律 `P,Q`，模型等权且每次错判计一。两者共用一个有限随机通道 `K`。每个输入 `x` 的通道行 `K(y|x)` 对声明的输出载体非负且归一化。分别经过该通道的观测律为 `PK,QK`。[等权最优风险](2026-11-25-WP-A9-OBSERVATION-BAYES-RISK.md) · [确定性读出](2026-11-25-WP-A9-OBSERVATION-COARSENING.md)

## 保持条件与精确损失

对每个输出 `y`，在有限输入载体上计算两个方向到达的概率差。

```text
A_y = ∑_x max(P(x) − Q(x), 0) K(y|x)
B_y = ∑_x max(Q(x) − P(x), 0) K(y|x)
TV(P,Q) − TV(PK,QK) = ∑_y min(A_y,B_y)
R*(PK,QK) − R*(P,Q) = ½ ∑_y min(A_y,B_y)
```

最优平均误判率只会上升或保持。保持当且仅当对每个输出，至多一个方向的严格概率差能以正概率到达该处。平局、零概率通道路径和不可达输出都贡献零。判据针对指定的候选对和等权误判风险。要从输出恢复原始记录或源态，还须验证相应的恢复条件。[等号条件和两项损失公式](../GCT/Branching/ObservationBayesRiskChannel.lean) · [源态恢复条件](../docs/MINIMAL_SOURCE_STATE.md)

证明先在输入与输出的乘积载体上构造联合律 `P(x)K(y|x)` 和 `Q(x)K(y|x)`。共享通道的行归一化使联合律之间的总变差保持不变。随后用 T104 的第二坐标投影，按输出分组，两侧严格概率差分别累加到 `A_y,B_y`。在 Lean 中，投影与混合的质量逐点等式只使用声明的有限输出载体。若该载体是全类型，两种构造的 `Distribution` 也相等。[联合律与投影](../GCT/Branching/JointObservationLaw.lean)

## 正例、反例与独立复核

| 对照 | Lean 验证结果 |
| --- | --- |
| 随机读出保留判别 | 比较两个独立公平位与同一个公平位重复两次。输出记两位是否相等，再附加一个独立公平位。每条输入都有两个各以 `1/2` 出现的输出，最优平均误判率保持为 `1/4`。将通道改为确定性输出相等标志时，验证了对应混合律与确定性推前一致。 |
| 共同噪声损害判别 | 两个候选各在一个不同的布尔值上集中全部质量。共享对称翻转通道的翻转概率为 `0<ε≤1/2`，两个方向的严格概率差都能到达同一个输出，最优平均误判率从 `0` 升至 `ε`。 |
| 去掉共享通道 | 候选输入律完全相同，两条通道分别总是输出不同的布尔值。输入的最优平均误判率为 `1/2`，输出的最优平均误判率为 `0`。 |

独立复核取 `ε=1/4`，直接在 Lean 中算得两个输出各有 `1/4` 的可抵消概率差。总变差减小 `1/2`，最优误判率增加 `1/4`。另在仅含 `false` 的输出载体上使用常值为 `1` 的合法通道行，验证投影和混合在未列出的 `true` 上可分别为 `0` 与 `1`。该反例核对了投影桥接定理的适用范围。实际观测应用须另行校验共享测量条件与两个候选给出的预测。[成对实例](../Examples/PairedObservationBayesRiskChannel.lean) · [通道反例](../Examples/ObservationBayesRiskChannelBoundary.lean) · [经验范围](../docs/APPLICATION_CATALOG.md)

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。全库构建通过。源码检查覆盖 259 个 Lean 文件和 258 个模块。新增四个模块的专项审计覆盖 49 项声明，全库审计覆盖 4,085 项声明，均符合基础依赖白名单。六个相关 Lean 文件在核验前后的摘要一致。

从已配置工具链及依赖的仓库根运行。

```bash
(
  set -euo pipefail
  audit_dir=$(mktemp -d /tmp/gct-observation-channel-audit.XXXXXXXX)
  lake --no-cache build GCT.Branching.JointObservationLaw GCT.Branching.ObservationBayesRiskChannel \
    Examples.PairedObservationBayesRiskChannel Examples.ObservationBayesRiskChannelBoundary
  lake --no-cache build
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --check
)
```
