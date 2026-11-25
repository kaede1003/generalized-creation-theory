# WP-08 固定有限回传的稳定恢复（GCT-T107）

从 `main` 的 `9e1328c01f18f857d7750873c3b15638887b311a` 接续。输入和输出都使用完整的有限类型，固定通道 `K` 的每行是归一化输出概率律。先验 `P` 通过加权混合得到输出律 `PK`。T078 给出输出律能够唯一识别先验的零核判据，T106 给出通道对输出距离的最紧上界。本轮证明识别先验时，距离还有统一的正下界。[有限回传识别](2026-11-25-WP-08-FINITE-RETURN.md) · [统一收缩界](2026-11-25-WP-A9-OBSERVATION-CONTRACTION.md)

## 何时能稳定恢复

以下条件等价。

1. `P ↦ PK` 在合法先验上是单射。
2. 存在一个 `C>0`，使任意先验 `P,Q` 都满足 `TV(P,Q) ≤ C·TV(PK,QK)`。
3. 存在一个 `λ>0`，使任意先验 `P,Q` 都满足 `λ·TV(P,Q) ≤ TV(PK,QK)`。

对非空输入类型，可与 T106 合用得到 `λ·TV(P,Q) ≤ TV(PK,QK) ≤ η(K)·TV(P,Q)`。比较的是完整观测律，`C` 和 `λ` 可以依赖固定通道。给定一个真实先验与一个拟合先验，`C` 乘两者输出律的总变差就是先验误差的上界。[等价判据及证明](../GCT/Causality/FiniteReturnStability.lean) · [Dobrushin 上界](../GCT/Branching/ObservationChannelContraction.lean)

## 如何验证一个逆向常数

通道也线性作用于有符号输入权重。通道行归一化保证了总权重保持，故任何被消去的权重方向都自动是零和的。识别先验时，该线性映射的核为零，并可取一个线性左逆 `L`。令 `e_y` 是输出标签 `y` 的单位向量。每个 `y` 都满足 `∑_x |L(e_y)(x)| ≤ C` 时，`C` 就是一个可用的放大界。证明把输出概率差展开到单位向量上，用三角不等式控制左逆作用后的绝对值总和，然后在两边除以二。存在性证明用 `1 + ∑_y ∑_x |L(e_y)(x)|` 作为正上界。给定具体左逆时可以用更紧的列界。[通道线性化](../GCT/Causality/FiniteReturn.lean) · [列和不等式](../GCT/Realization/LinearFactorization.lean) · [左逆证书](../GCT/Causality/FiniteReturnStability.lean)

左逆允许有符号权重，恢复结论适用于实际能由该通道产生的输出律。现实应用须另行验证通道标定与固定条件。将理论界换成抽样误差保证还需要额外的采样模型。[应用范围](../docs/APPLICATION_CATALOG.md)

## 检验实例与失败见证

| 对照 | Lean 验证结果 |
| --- | --- |
| 严格收缩且可稳定恢复 | 对称二值翻转的概率为 `0<ε<1/2` 时，任意先验对的距离恰好缩为原距离的 `1−2ε`。恢复放大因子恰为 `1/(1−2ε)`。取 `ε=1/4` 时，两个因子分别为 `1/2` 和 `2`。 |
| 合法先验的完全碰撞 | 三条二值通道行输出真的概率分别为 `1/4,1/2,3/4`。中间状态的点先验与两个端点的等权混合先验有总变差 `1`，两者输出都是真概率 `1/2`。行内概率全正且三行两两不同，仍没有任何有限逆向界。 |
| 任意不可见方向 | 给定一个被固定通道消去的非零零和方向，取其正负部分分别归一化。内核证明这一对合法先验的总变差恰为 `1`，且两者的输出分布相同。 |

独立复核将三状态例的有符号权重 `(1,−2,1)` 代入一般失效定理，并用二值正例复验两种稳定性等价。另用 `L(u)(b) = (3u(b)−u(¬b))/2` 对翻转概率 `1/4` 构造具体证书，在 Lean 中核对 `L` 为左逆且两列绝对值和均为 `2`。[取等实例](../Examples/FiniteReturnStability.lean) · [反例](../Examples/FiniteReturnStabilityBoundary.lean)

独立 Lean 验收还检查了通道依赖性。对任意候选上界 `C>0`，取 `1−2ε = 1/(2(C+1))`。这个翻转通道仍识别全部先验，但对两个点输入，`C·TV(PK,QK)` 严格小于 `TV(P,Q)=1`。因此在所有可识别通道上无法共用一个有限放大界。[二值距离公式](../Examples/FiniteReturnStability.lean)

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。全库构建通过。源码检查覆盖 266 个 Lean 文件和 265 个模块。专项审计覆盖新增及修改模块中的 35 项声明，全库审计覆盖 4,155 项声明，均符合基础依赖白名单。八个相关 Lean 文件在核验前后的摘要一致。

从已配置工具链与依赖的仓库根运行。

```bash
(
  set -euo pipefail
  audit_dir=$(mktemp -d /tmp/gct-finite-return-stability-audit.XXXXXXXX)
  lake --no-cache build GCT.Causality.FiniteReturnStability GCT.Causality.ReturnScore \
    Examples.FiniteReturnStability Examples.FiniteReturnStabilityBoundary
  lake --no-cache build
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --check
)
```
