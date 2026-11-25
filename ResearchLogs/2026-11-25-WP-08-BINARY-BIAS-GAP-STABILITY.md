# WP-08 由偏置间隔控制类质量误差放大（GCT-T093）

## 规格

从 `main` 的 `a8e2670843b64ee05034836abe69bb37f4469110` 接续。固定已知二值通道和有限隐藏状态域，按各自的归一化先验抽取并保留一个状态，再用同一通道作 `m` 次条件独立读取。令 `d` 为通道的不同条件真值概率个数，`γ>0` 是不同偏置之差的绝对值下界，`δ` 是两组完整读数分布的总变差。目标是给出只依赖 `γ` 和 `d` 的类质量误差放大因子。[总变差到类质量](2026-11-25-WP-08-BINARY-WORD-STABILITY.md)

## 定理与边界

`bias_product_abs_coeff_sum_le_two_pow` 先界定选择多项式的分子。乘上 `t−b` 时，新系数由相邻旧系数线性组合；对每项取绝对值并求和，使绝对系数和至多乘以 `1+|b|`。偏置属于 `[0,1]`，每步至多乘以 `2`，故 `d−1` 个线性因子的分子绝对系数和至多为 `2^(d−1)`。[系数递推](../GCT/Causality/BiasProductCoefficientBound.lean)

`bias_selector_coefficient_sum_le_gap` 对目标偏置 `bⱼ` 的归一化分母 `∏_{i≠j}(bⱼ−bᵢ)` 取绝对值。每个因子的绝对值至少为 `γ`，故分母至少为 `γ^(d−1)`。目标选择多项式的绝对系数和于是至多为 `(2/γ)^(d−1)`。这一代数估计只要求目标偏置与其他偏置的差满足间隔下界。[间隔估计](../GCT/Causality/BiasSeparation.lean)

`abs_binary_bias_prior_mass_sub_le_word_total_variation_of_gap` 用这一因子替换 GCT-T092 的绝对系数和。若 `m+1≥d`，每个偏置类的总质量误差至多为 `δ(2/γ)^(d−1)`。多状态共享偏置时，原通道先按实际偏置聚合。单一偏置类的因子为一，归一化已经确定该类的总质量。[显式稳定性](../GCT/Causality/BinaryBiasGapStability.lean)

正例使用偏置 `0` 与 `1/2`、间隔 `1/2`，分别从两个点先验读取一次。总变差为 `1/2`，目标偏置类质量差为 `1`。T092 的目标系数因子是 `2`，恰好给出质量差；本轮只用间隔和偏置数给出的因子是 `4`，质量误差上界为 `2`。[上界有余量的实例](../Examples/BinaryBiasGapStability.lean)

对每个 `0<γ≤1`，以偏置 `0` 与 `γ` 构造两个点先验。一次读取的总变差恰为 `γ`，偏置 `0` 的类质量差恰为一。由此，适用于这组间隔为 `γ` 的模型的放大因子至少为 `1/γ`，验证了两个偏置、一次读取时的反比量级。[两偏置下界](../Examples/BinaryBiasGapStabilityBoundary.lean)

误差界采用同一已知通道和完整模型分布。校准误差和由有限样本产生的总变差估计各需额外分析。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。显式上界的验收文件先因模块缺失而失败，实现后通过。独立复核覆盖单一偏置类和任意正间隔参数的零次读取、三状态共享两种偏置时的一次读取，以及局部系数界中两个非目标偏置重合的情形。下列命令重跑目标模块、全库构建和依赖审计。

全库构建通过。源码规则检查覆盖 210 个文件、209 个模块，依赖审计通过全部 3,462 项本项目声明。系数界、显式稳定性和间隔下界仅使用允许的标准基础 `propext`、`Classical.choice`、`Quot.sound`。审计前后的八个新增或更新的 Lean 文件哈希一致。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-binary-bias-gap-stability-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.BinaryBiasGapStability Examples.BinaryBiasGapStability \
    Examples.BinaryBiasGapStabilityBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

按登记名称复核资料目录、共享目录、临时工作目录和 Git 跟踪清单，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-GAP-STABILITY.md` 定位本轮提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若取得历史原包，恢复 WP-00。其余情况下，先在 WP-11 按固定工具链隔离复现已验收的 83 项主命题，纳入 T084 至 T093 的结果。再验证多偏置条件下间隔指数 `d−1` 是否必须，可从以 `γ` 为步长的等距偏置与交错二项式权重入手。
