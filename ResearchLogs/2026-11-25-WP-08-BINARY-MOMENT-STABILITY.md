# WP-08 已知偏置上的矩反演稳定性（GCT-T091）

## 规格

从 `main` 的 `2daa1b8b8c53a68c800ad8c45ba9c248e307fa6b` 接续。固定一个有限状态域和已知的二值通道。在同一通道上比较两个归一化先验。偏置是给定隐藏状态的真值概率。把相同偏置的状态聚合，令 `d` 为不同偏置个数，记两先验的第 `k` 阶偏置矩为 `Mₖ` 和 `M'ₖ`。目标是用 `k<d` 时的矩误差控制每个偏置类总概率的误差。[完整分布的识别阈值](2026-11-25-WP-08-UNIFORM-BINARY-IDENTIFICATION.md)

## 定理与边界

对两两不同的偏置 `bᵢ`，`biasSelectorPolynomial` 给每个目标偏置 `bⱼ` 构造拉格朗日多项式 `Lⱼ(t)=∏_{i≠j}(t−bᵢ)/(bⱼ−bᵢ)`。其次数低于 `d`，在目标处取一，在其余偏置上取零。若 `cⱼₖ` 是该多项式的第 `k` 项系数，`binary_prior_mass_sub_eq_sum_moment_differences` 把目标质量差精确写成 `∑_{k<d} cⱼₖ(Mₖ−M'ₖ)`。[插值多项式](../GCT/Causality/BiasSelectorPolynomial.lean) · [精确重建](../GCT/Causality/BinaryMomentReconstruction.lean)

若各项矩误差 `|Mₖ−M'ₖ|` 均不超过 `ε`，三角不等式给出目标类质量误差不超过 `ε∑_{k<d}|cⱼₖ|`。`abs_binary_bias_prior_mass_sub_le_moment_error` 将这条界作用到偏置类上。即使通道中多个状态共享一个偏置，原先验与按偏置聚合后的先验也给出同一组矩。零阶矩由归一化固定，差值为零。[稳定性定理](../GCT/Causality/BinaryMomentStability.lean)

正例固定偏置 `0` 和 `1/2`。偏置 `1/2` 的多项式是 `2t`，系数绝对值和为 `2`。两点先验使一阶矩误差为 `1/2`、目标类质量误差为 `1`，因此取到等号。[取等正例](../Examples/BinaryMomentStability.lean)

反例对任意 `ε>0` 在同一通道上令两个偏置为 `0` 与 `min(ε,1)`，分别选择集中于两状态的先验。两偏置仍然不同。所有正阶矩误差均不超过 `ε`，零阶矩相等，一个偏置类的质量误差却恰为一。因此允许偏置任意接近时，任何有限的通道无关线性误差系数都会失效。[近偏置反例](../Examples/BinaryMomentStabilityBoundary.lean)

结论采用已知共同校准和给定的矩误差界。有限样本的矩估计和校准偏置本身的误差各需额外模型。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。两个稳定性判据的验收文件先因模块缺失而失败，实现后通过。独立复核将定理应用于三状态两偏置的聚合通道，验证单偏置的系数和为一，并验证偏置两两不同时零矩误差推出先验相等。下列命令重跑目标模块、全库构建和依赖审计。

全库构建通过。源码规则检查覆盖 200 个文件、199 个模块，依赖审计通过全部 3,414 项本项目声明。精确重建、误差界、取等实例和近偏置反例仅使用允许的标准基础 `propext`、`Classical.choice`、`Quot.sound`。审计前后的七个新增或更新的 Lean 文件哈希一致。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-binary-moment-stability-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.BinaryMomentStability Examples.BinaryMomentStability \
    Examples.BinaryMomentStabilityBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

按登记名称复核资料目录、共享目录、临时工作目录和 Git 跟踪清单，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-BINARY-MOMENT-STABILITY.md` 定位本轮提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若取得历史原包，恢复 WP-00。其余情况下，验证两完整词分布间的总变差如何控制每个全真前缀事件的概率差。用该界统一控制读取长度以内的矩误差，再代入本轮类质量稳定性定理。
