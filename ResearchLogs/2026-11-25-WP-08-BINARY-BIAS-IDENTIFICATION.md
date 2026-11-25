# WP-08 重合偏置的类质量识别（GCT-T088）

## 规格

从 `main` 的 `f5c28779672a1ff02b50b5b5538a4dea54b38980` 接续。固定一个已知二值通道和有限高层状态域。按未知先验抽取并保留一个状态，用同一通道作 `m` 次条件独立读取。令 `b(x)` 为状态 `x` 的条件真值概率。对每个实际出现的真值概率 `p`，它的类质量是所有满足 `b(x) = p` 的状态的先验质量之和。目标是由完整联合读数分布确定各类质量。[整个先验的识别阈值](2026-11-25-WP-08-BINARY-WORD-IDENTIFICATION.md)

## 定理与边界

`binaryBiases` 取通道在整个状态域上的偏置有限像，包含先验总质量为零的类。`binaryBiasPrior` 将先验推送到该类索引类型，`binary_bias_prior_mass` 给出每个类的精确求和公式。类通道在索引 `p` 上的条件真值概率就是 `p`，因此类通道的偏置映射为单射。[类索引和聚合](../GCT/Causality/BinaryBiasClasses.lean)

`binary_word_return_eq_bias_class_return` 证明，按高层先验混合读取，与先聚合类质量再按类通道混合，产生同一完整分布。类内概率重新分配只要保持总质量，任何有限长度的读数分布都相同。[分解](../GCT/Causality/BinaryBiasClasses.lean) · [不变性](../GCT/Causality/BinaryBiasIdentification.lean)

`binary_word_return_identifies_bias_prior_iff` 证明，`m` 次读取识别各类质量，恰当实际出现的不同偏置个数 `d` 满足 `d ≤ m+1`。充分性将 GCT-T087 应用于具有两两不同偏置的类通道。必要性使用偏置类映射的满射性，每个类可选取一个代表状态，从而任意类先验都能提升为高层先验。少于阈值时，类通道中同分布的不同类先验可提升为实际反例。[阈值定理](../GCT/Causality/BinaryBiasIdentification.lean) · [满射推送](../GCT/Branching/SurjectivePushforward.lean)

偏置为 `1/4,1/4,3/4` 的三状态通道有两个类，最少一次读取即可识别两类质量。前两个点先验不同，但其类分布相同，任意长度的返回也相同。第一个与第三个状态的点先验归于不同类，零次读取看不出区别。[重合偏置正例](../Examples/BinaryBiasIdentification.lean)

偏置为 `1/8,3/8,5/8,7/8` 的四状态例子独立检验了非零长度的次数下界。已有两组先验给出相同的两次返回。它们在偏置 `1/8` 的类质量分别是 `1/4` 和 `0`，所以两次读取不足以恢复类质量。三次读取能区分这组先验。[次数不足反例](../Examples/BinaryBiasIdentificationBoundary.lean)

非空状态域至少有一个偏置类，最少读取次数为 `d−1`。单一偏置类的总质量由归一化决定，零次读取就够。类数为零时没有归一化先验。结论针对固定通道的所有先验和完整读数分布。有限样本估计、校准未知、近似偏置重合的影响需要各自的额外分析。

## 复现

固定 Lean `4.19.0`（`6caaee842e94`）和 Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`。阈值定理和同类分布不变性的验收文件先因模块缺失而失败，实现后通过。独立复核覆盖空状态域、四状态常数通道的零次读取、四状态共享两个端点偏置 `0,1` 时的精确一次读取阈值，以及三次读取区分四个不同偏置的实例。下列命令重跑目标模块、全库构建和依赖审计。

全库构建通过。源码规则检查覆盖 184 个文件、183 个模块，依赖审计通过全部 3,218 项本项目声明。主定理、分解、满射提升和正反例仅使用允许的标准基础 `propext`、`Classical.choice`、`Quot.sound`。审计前后的七个新增或更新的 Lean 文件哈希一致。

```bash
(
  set -euo pipefail
  export ELAN_HOME=/workspace/.gct-elan
  export PATH="$ELAN_HOME/bin:$PATH"
  audit_dir=$(mktemp -d /tmp/gct-binary-bias-audit.XXXXXXXX)
  trap 'rm -rf "$audit_dir"' EXIT
  lake --no-cache build GCT.Causality.BinaryBiasIdentification Examples.BinaryBiasIdentification \
    Examples.BinaryBiasIdentificationBoundary
  python3 scripts/check_lean_policy.py --emit-audit "$audit_dir/Audit.lean"
  lake --no-cache build
  lake env lean --root="$audit_dir" -DwarningAsError=true "$audit_dir/Audit.lean"
  git diff --exit-code HEAD -- lean-toolchain lake-manifest.json lakefile.lean \
    scripts/check_lean_policy.py .github/workflows/lean-ci.yml
  git diff --check
)
```

按登记名称复核资料目录、共享目录、临时工作目录和 Git 跟踪清单，三份历史原包仍缺。可用 `git log -1 --format=%H -- ResearchLogs/2026-11-25-WP-08-BINARY-BIAS-IDENTIFICATION.md` 定位本轮提交。[历史材料](../docs/LEGACY_IMPORT.md)

## 接续

若取得历史原包，恢复 WP-00。其余情况下，研究两个候选模型可以有不同偏置集合时的识别条件。先将两个模型嵌入实际偏置并集，在共同的有限索引上按并集大小核验完整读数分布与加权偏置分布的相等性。
