# WP-08 偏置校准误差向完整读数分布传播（GCT-T095）

## 规格

从 `main` 的 `a077e8b3d31c069f5633919fd6f249b51cceb696` 接续。两个有限二值通道使用已对齐的状态和同一先验。先抽取并保留一个状态，再在各自通道中作 `m` 次条件独立读取。记状态 `x` 的两个真值概率之差的绝对值为 `e(x)`。目标是由 `e(x)` 控制两组完整有序读数分布的总变差。[总变差到类质量稳定性](2026-11-25-WP-08-BINARY-WORD-STABILITY.md)

## 定理与边界

对同一有限载体上的两个归一化分布 `p,q`，`total_variation_eq_one_sub_sum_min_mass` 将总变差写成 `1−∑ min(p,q)`。对任一状态，单次二值读取的总变差恰为 `e(x)`。由于概率非负，多次读取时每条序列的逐点最小概率至少为逐坐标最小概率之积。对所有序列求和后得到重叠至少为 `(1−e(x))^m`，所以条件联合分布的总变差至多为 `1−(1−e(x))^m`。[总变差与重叠](../GCT/Entropy/TotalVariationOverlap.lean) · [条件通道界](../GCT/Causality/BinaryWordCalibrationRow.lean)

`total_variation_mixture_le_expectation` 通过三角不等式把同先验混合后的总变差控制在逐状态总变差的先验平均以内。因而完整读数分布也满足 `E[1−(1−e(x))^m]` 的上界。若所有 `e(x)≤ε≤1`，`binary_word_calibration_total_variation_le_of_bias_error` 给出 `1−(1−ε)^m`。用 Bernoulli 不等式进一步得到 `mε`。零次读取时两界都为零。[完整读数分布界](../GCT/Causality/BinaryWordCalibration.lean)

取等正例只有一个状态，先验固定，两侧的偏置为 `0` 和 `ε∈[0,1]`。偏置为零的一侧只产生全假的序列，另一侧产生该序列的概率是 `(1−ε)^m`，所以总变差恰为 `1−(1−ε)^m`，对任意读取长度成立。当 `ε=1/4` 且 `m=2` 时，总变差为 `7/16`。[取等正例](../Examples/BinaryWordCalibration.lean)

反例保持同一个确定性二值通道，分别选取集中在假状态和真状态的先验。所有逐状态校准误差都为零。任何正长度的完整读数分布仍分别集中于全假和全真序列，总变差恰为一。由此，校准误差上界本身无法控制先验差异产生的变化。[先验变化反例](../Examples/BinaryWordCalibrationBoundary.lean)

本结论比较两个给定模型的完整分布，要求共同先验和已对齐的状态。估计校准误差与读数分布的采样误差各需要额外证据。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）及 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。统一校准误差界的验收文件先因模块缺失而失败，实现后通过。独立复核检查零次读取、误差 `0` 与 `1`，以及只有零权重状态改变时任意长度总变差为零。另核对等权先验下只改变一行的实例，其两次读取的加权上界为 `3/8`。下列命令重跑目标模块、全库构建和依赖审计。

全库构建通过。源码规则检查覆盖 220 个文件、219 个模块，依赖审计通过全部 3,564 项本项目声明。重叠式、混合界、条件通道界和完整读数分布界仅使用允许的标准基础 `propext`、`Classical.choice`、`Quot.sound`。审计前后的七个新增或更新的 Lean 文件哈希一致。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-binary-word-calibration-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.BinaryWordCalibration Examples.BinaryWordCalibration \
    Examples.BinaryWordCalibrationBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean LEAN_POLICY.md \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

按登记名称复核资料目录、共享目录、临时工作目录和 Git 跟踪清单，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-BINARY-WORD-CALIBRATION.md` 定位本轮提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若取得历史原包，恢复 WP-00。其余情况下，研究参考通道与拟合通道有校准误差时，如何用三角不等式合并完整分布误差与通道误差，再应用固定参考通道的偏置类恢复界。需要明确聚合所依据的是哪一个通道的偏置类。
