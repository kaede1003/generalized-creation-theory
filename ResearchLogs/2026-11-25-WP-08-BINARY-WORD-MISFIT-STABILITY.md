# WP-08 通道校准误差下的参考类质量恢复（GCT-T096）

## 规格

从 `main` 的 `6049bd7b175e7ccdec9c654efc6e1ce73386e482` 接续。两个有限二值通道使用对齐的状态。参考先验 `p` 通过参考通道产生完整读数分布，拟合先验 `q` 通过拟合通道产生另一分布。两边都先抽取并保留一个隐藏状态，再作 `m` 次条件独立读取。令 `D` 为这两个完整分布的总变差，`e(x)` 为状态 `x` 上的真值概率误差绝对值，`d` 为参考通道的不同偏置个数。目标是比较 `p` 与 `q` 在参考偏置类中的总质量。[校准误差的正向传播](2026-11-25-WP-08-BINARY-WORD-CALIBRATION.md)

## 定理与边界

先用拟合先验 `q` 通过参考通道生成可比较的读数分布。总变差三角不等式将两个参考通道分布的距离控制在 `D+E_q[1−(1−e(x))^m]` 以内。第一项是拟合分布与参考分布的差，第二项来自 T095 共享拟合先验 `q` 的校准界。[总变差三角不等式](../GCT/Entropy/TotalVariationTriangle.lean)

当 `m+1≥d` 时，`abs_reference_binary_bias_prior_mass_sub_le_fit_add_calibration` 将这两个误差之和乘以目标类拉格朗日多项式的绝对系数和，给出参考类质量误差界。若所有状态的校准误差至多为 `ε≤1`，参考偏置彼此至少相隔 `γ>0`，另一定理给出显式上界 `(D+1−(1−ε)^m)(2/γ)^(d−1)`。它对两个先验都按参考偏置聚合。拟合通道的行可以合并或分开，无需单独对其做反演。[加权界与显式界](../GCT/Causality/BinaryWordMisfitStability.lean)

一次读取的正例使用参考偏置 `(0,1)` 和拟合偏置 `(0,3/4)`。两个先验在第二个状态上的质量分别为 `1/2` 和 `3/4`，参考和拟合读数的真值概率为 `1/2` 和 `9/16`。故拟合误差为 `1/16`，拟合先验下的校准修正为 `(3/4)(1/4)=3/16`。参考偏置 `1` 的选择多项式为 `t`，绝对系数和为 `1`。两项误差之和正好给出该类质量误差 `1/4`。[两项非零的取等正例](../Examples/BinaryWordMisfitStability.lean)

保持上述通道并把拟合先验的第二状态概率改为 `2/3`，则一次读取的完整分布相同，参考类质量仍差 `1/6`，表明校准项不可省略。另用同一个确定性参考通道和两个不同的点先验，校准误差为零，但每个正长度的拟合分布总变差与所选参考类质量误差都为 `1`，表明拟合误差项也不可省略。[两项误差的反例](../Examples/BinaryWordMisfitStabilityBoundary.lean)

单次完整读数的总变差等于两模型一阶矩差的绝对值，即使状态类型和通道不同。此前同通道的接口仍可用，并由这个更一般的结论推出。此处比较的是给定完整模型分布，可将采样误差和优化残差另行转成 `D` 的上界。[单次读取恒等式](../GCT/Causality/BinaryWordTotalVariation.lean)

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。两项主定理的验收文件先因模块缺失而失败，实现后通过。独立复核了零拟合误差时加权界取等，以及拟合通道合并为一个偏置而参考通道仍有两个类的实例。也重新核对了不同状态类型及不同 Lean 宇宙下的单次读取恒等式。下列命令重跑目标模块、全库构建和依赖审计。

全库构建通过。源码规则检查覆盖 224 个文件、223 个模块，依赖审计通过全部 3,647 项本项目声明。总变差三角不等式、单次读取恒等式、两项质量恢复界与取等例仅使用允许的标准基础 `propext`、`Classical.choice`、`Quot.sound`。审计前后的七个新增或更新的 Lean 文件哈希一致。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-binary-word-misfit-stability-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.BinaryWordMisfitStability Examples.BinaryWordMisfitStability \
    Examples.BinaryWordMisfitStabilityBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean LEAN_POLICY.md \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

按登记名称复核资料目录、共享目录、临时工作目录和 Git 跟踪清单，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-BINARY-WORD-MISFIT-STABILITY.md` 定位本轮提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若取得历史原包，恢复 WP-00。其余情况下，研究用完整读数序列的独立样本估计偏置矩。每份样本重新抽取一个隐藏状态，同份样本内保留该状态并作条件独立读取。先核验以全真前缀频率估计对应矩的无偏性和方差，再研究联合置信界。
